/-!
# `PolySatBK` Three-Pillar Soundness, Conditional `PolyRAM` & `allLAPP` Monotonicity
# (`PolySatSoundnessAndAllLAPP.lean` — Sprint 23 Track 23C, Candidate 101 / `s8s10-cdd101`)

Standalone, `Init`-only, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4.24.0
formalization mechanizing TWO landmark theoretical results from Sprint 22 (Tracks 22A & 22B):

## Part 1: Three-Pillar `PolySatBK` Saturation Soundness & Conditional `PolyRAM` Theorem
1. **Concrete Pure-$F^+$ History DAG (`SatDAG`) & Compressed `PushTerm` DAG (`PushDAG`)**:
   - Canonical dyadic stream points `CanonPoint`, exact strict total order `cpLt` / `cpLe`,
     and `mkCanon` canonicalization unifying complemented `1^∞` stack semantics.
   - Total bijective order-automorphism semantics `act` / `actDir` on acyclic compressed
     Pure-$F^+$ history DAGs (`id | bshift | cat | rev | lift | pow`), including exact
     two-sided inverses, `POWER` exponent folding, and generalized `ThompsonShift`.
   - Compressed `PushTerm` DAGs (`empty | lit | cat | pow`) with exact $O(1)$ length metadata,
     `PushTransport(L, X, Y, R)` algebraic closure (`REFL`, `SYM`, `COMPOSE`, `POW`,
     `CONJUGATE_POW`), and `PushApart` witness soundness.
2. **Three-Pillar Relational Saturation State (`SatState`) & Soundness (`polysat_sound`)**:
   - **Pillar 1 (`Apart` / `BBoxDisjoint` / `Ext` / `LoopBBox` / `PieceMismatch`)**: exact
     separation soundness (`act D u p0 ≠ act D v p0`).
   - **Pillar 2 (`GroupEq` / `PointEq` / `Transport(L, X, Y, R)` / `PushTransport` /
     `ThompsonShift` / `POWER`)**: exact weighted congruence closure soundness.
   - **Pillar 3 (Causal `Piece(r, dirRev, sIn, popId) → (sOut, pushId)`)**: exact piecewise
     DPDA transitions over `PushDAG` (base generators, `cat` right/left prefix absorption,
     `rev`, `invert`, `lift`, laminar `pow` orbit jumps, and bridge into Pillar 1 & Pillar 2).
   - **`polysat_sound`**: zero false positives AND zero false negatives (`Decided true → SemANN`
     and `Decided false → SemCOMM`), plus `polysat_no_contradiction`.
3. **Conditional `PolyRAM` Theorem (`polysat_conditional_polyram`)**:
   - Operational deterministic zero-randomness zero-unfolding worklist transition system
     `SatWorklistTrace` with monotone table potentials and explicit `Nat` RAM cost accounting.
   - Proves that for any finite reduction trace of size $N = n + u \ge 1$ with
     `B_total ≤ c1 * N ^ a` and `|OverlapStates| ≤ c2 * N ^ b`, all collisions are decided
     with 0 errors in strictly polynomial RAM time
     `totalRamOps ≤ (k_q + k_p * c1 + k_o * c2) * N ^ (max a b + 1)`.

## Part 2: Track 22A's Exact `allLAPP` vs `allAPP` Polarity-Inversion Theorem
1. **Abstract 10-Tag Front-Propagation Transition System (`Tag10`, `Step10`, `Trace10`)**:
   - Captures all 10 S8S10 tags (`lam`, `lapp`, `nfrcPos`, `eraPos`, `dupPos`, `app`, `frc`,
     `nfrcNeg`, `eraNeg`, `dupNeg`), `FrontCopyFanHistory` suffix-anchored words (`FcApart`),
     `allLAPP` demand-delayed `lapp >< dupNeg`, and `allAPP` polarity-inverting `dupPos >< app`.
2. **Positive Theorem (`no_apart_on_ann_when_no_dup_app`, `[机证]`)**:
   - Along any trace with `dupAppCount tr = 0`, front histories stay strictly monotone
     (zero polarity flips, zero `rev` cancellations), `Front.split_forever` (`FcApart`)
     transfers unconditionally to dyadic `BBox.Disjoint` (`Apart`), and `Apart` NEVER
     collides with semantic `ANN`.
3. **Negative Separation Witness (`single_dup_app_enables_apart_on_ann`, `[机证]` + `[证伪]`)**:
   - Minimal concrete trace in the EXACT same 10-tag transition system with `dupAppCount tr = 1`
     (a single `dupPos >< app` polarity flip + bidirectional `rev` cancellation) reaching a live
     `(dupPos, dupNeg)` collision where `FcApart` holds YET semantic `ANN` holds — formally
     mechanizing Track 22A's `L_C2^4` discovery!
-/

namespace S8S10.PolySatSoundnessAndAllLAPP

/-! ============================================================================
    PART 1 — Three-Pillar `PolySatBK` Saturation Soundness & Conditional `PolyRAM`
    ============================================================================ -/

/-! ### 1.1 Canonical Dyadic Stream Points (`CanonPoint`) & Exact Strict Total Order -/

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
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hslot hstk; subst hslot; subst hstk; rfl

instance : DecidableEq CanonPoint := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then
      isTrue (CanonPoint.ext hs hk)
    else
      isFalse (fun h => hk (congrArg CanonPoint.stk h))
  else
    isFalse (fun h => hs (congrArg CanonPoint.slot h))

/-- Construct a `CanonPoint` from any `(slot, bits)` by canonicalizing trailing `1`s. -/
def mkCanon (s : Nat) (bs : List Bool) : CanonPoint :=
  ⟨s, stripOnes bs, stripOnes_idem bs⟩

/-- Standard Pure-$F^+$ base point `p0 = (0, ε)` ($\Psi = 1$). -/
def p0 : CanonPoint := ⟨0, [], rfl⟩

/-- Exact strict lexicographic order on canonical complemented bitstrings (`[]` = `1^∞`, max). -/
def stkLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => true
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | false :: xs, false :: ys => stkLt xs ys
  | true :: xs, true :: ys => stkLt xs ys

@[simp] theorem stkLt_cons_nil (b : Bool) (xs : List Bool) : stkLt (b :: xs) [] = true := by
  cases b <;> rfl

theorem stkLt_irrefl (s : List Bool) : stkLt s s = false := by
  induction s with
  | nil => rfl
  | cons b rest ih => cases b <;> exact ih

theorem stkLt_asymm {a b : List Bool} (h : stkLt a b = true) : stkLt b a = false := by
  induction a generalizing b with
  | nil => cases b <;> simp [stkLt] at h
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases x <;> cases y <;> simp [stkLt] at h ⊢
      · exact ih h
      · exact ih h

theorem stkLt_trans {a b c : List Bool}
    (hab : stkLt a b = true) (hbc : stkLt b c = true) : stkLt a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> simp [stkLt] at hab
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> simp [stkLt] at hbc
    | cons y ys =>
      cases c with
      | nil => exact stkLt_cons_nil x xs
      | cons z zs =>
        cases x <;> cases y <;> cases z <;> simp [stkLt] at hab hbc ⊢
        · exact ih hab hbc
        · exact ih hab hbc

theorem stkLt_trichotomy (a b : List Bool) :
    stkLt a b = true ∨ a = b ∨ stkLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y ys => exact Or.inr (Or.inr (stkLt_cons_nil y ys))
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inl (stkLt_cons_nil x xs)
    | cons y ys =>
      cases x <;> cases y
      · rcases ih ys with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · rcases ih ys with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)

/-- Exact strict total order on `CanonPoint` matching dyadic order $\Psi(p) < \Psi(q)$. -/
def cpLt (p q : CanonPoint) : Bool :=
  decide (p.slot < q.slot) || (decide (p.slot = q.slot) && stkLt p.stk q.stk)

/-- Exact non-strict total order on `CanonPoint` matching $\Psi(p) \le \Psi(q)$. -/
def cpLe (p q : CanonPoint) : Bool :=
  decide (p = q) || cpLt p q

theorem cpLt_irrefl (p : CanonPoint) : cpLt p p = false := by
  simp [cpLt, stkLt_irrefl]

theorem cpLt_asymm {p q : CanonPoint} (h : cpLt p q = true) : cpLt q p = false := by
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [cpLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with hlt | ⟨heq, hstk⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (stkLt_asymm hstk)⟩

theorem cpLt_ne {p q : CanonPoint} (h : cpLt p q = true) : p ≠ q := by
  intro heq; subst heq; rw [cpLt_irrefl] at h; cases h

theorem cpLt_trans {p q r : CanonPoint}
    (hpq : cpLt p q = true) (hqr : cpLt q r = true) : cpLt p r = true := by
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
  rcases hpq with h1 | ⟨e1, s1⟩
  · rcases hqr with h2 | ⟨e2, _⟩ <;> exact Or.inl (by omega)
  · rcases hqr with h2 | ⟨e2, s2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, stkLt_trans s1 s2⟩

theorem cpLt_trichotomy (p q : CanonPoint) :
    cpLt p q = true ∨ p = q ∨ cpLt q p = true := by
  by_cases hlt : p.slot < q.slot
  · exact Or.inl (by simp [cpLt, hlt])
  · by_cases hgt : q.slot < p.slot
    · exact Or.inr (Or.inr (by simp [cpLt, hgt]))
    · have heq : p.slot = q.slot := by omega
      rcases stkLt_trichotomy p.stk q.stk with hs | hs | hs
      · exact Or.inl (by simp [cpLt, heq, hs])
      · exact Or.inr (Or.inl (CanonPoint.ext heq hs))
      · exact Or.inr (Or.inr (by simp [cpLt, heq, hs]))

theorem cpLe_refl (p : CanonPoint) : cpLe p p = true := by simp [cpLe]

theorem cpLe_of_lt {p q : CanonPoint} (h : cpLt p q = true) : cpLe p q = true := by
  simp [cpLe, h]

theorem cpLe_iff {p q : CanonPoint} : cpLe p q = true ↔ p = q ∨ cpLt p q = true := by
  simp [cpLe]

theorem cpLe_trans {p q r : CanonPoint}
    (hpq : cpLe p q = true) (hqr : cpLe q r = true) : cpLe p r = true := by
  rw [cpLe_iff] at hpq hqr ⊢
  rcases hpq with rfl | h1
  · exact hqr
  · rcases hqr with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (cpLt_trans h1 h2)

theorem cpLe_antisymm {p q : CanonPoint}
    (hpq : cpLe p q = true) (hqp : cpLe q p = true) : p = q := by
  rw [cpLe_iff] at hpq hqp
  rcases hpq with rfl | h1
  · rfl
  · rcases hqp with rfl | h2
    · rfl
    · rw [cpLt_asymm h1] at h2; cases h2

theorem cpLt_of_lt_of_le {p q r : CanonPoint}
    (hpq : cpLt p q = true) (hqr : cpLe q r = true) : cpLt p r = true := by
  rw [cpLe_iff] at hqr
  rcases hqr with rfl | h2
  · exact hpq
  · exact cpLt_trans hpq h2

theorem cpLt_of_le_of_lt {p q r : CanonPoint}
    (hpq : cpLe p q = true) (hqr : cpLt q r = true) : cpLt p r = true := by
  rw [cpLe_iff] at hpq
  rcases hpq with rfl | h1
  · exact hqr
  · exact cpLt_trans h1 hqr

/-! ### 1.2 Exact Pure-$F^+$ Generators, Bijections, and Compressed History DAG (`SatDAG`) -/

/-- Exact action of Thompson-$F$ generator $x_m$ on `CanonPoint`. -/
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

/-- Exact action of inverse Thompson-$F$ generator $x_m^{-1}$ on `CanonPoint`. -/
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

theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · have hfwd : evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepFwd, hlt]
    rw [hfwd]; simp [evalStepBwd, hlt]
  · by_cases heq : s = m
    · subst heq
      cases stk with
      | nil =>
        have hfwd : evalStepFwd s ⟨s, [], hcan⟩ = ⟨s + 1, [], rfl⟩ := by simp [evalStepFwd]
        rw [hfwd]
        have h1 : ¬ s + 1 < s := by omega
        simp [evalStepBwd, h1]
      | cons b rest =>
        cases b with
        | false =>
          have hfwd : evalStepFwd s ⟨s, false :: rest, hcan⟩ = ⟨s, rest, canon_of_cons_false hcan⟩ := by
            simp [evalStepFwd]
          rw [hfwd]; simp [evalStepBwd]
        | true =>
          have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs =>
            have hfwd : evalStepFwd s ⟨s, true :: c :: cs, hcan⟩ =
                ⟨s + 1, c :: cs, (canon_of_cons_true hcan).2⟩ := by simp [evalStepFwd]
            rw [hfwd]
            have h1 : ¬ s + 1 < s := by omega
            simp [evalStepBwd, h1]
    · have hfwd : evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
        simp [evalStepFwd, hlt, heq]
      rw [hfwd]
      have h1 : ¬ s + 1 < m := by omega
      have h2 : ¬ s + 1 = m := by omega
      have h4 : s + 1 - 1 = s := by omega
      simp [evalStepBwd, h1, h2, heq, h4]

theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · have hbwd : evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepBwd, hlt]
    rw [hbwd]; simp [evalStepFwd, hlt]
  · by_cases heq : s = m
    · subst heq
      have hbwd : evalStepBwd s ⟨s, stk, hcan⟩ = ⟨s, false :: stk, canon_cons_false hcan⟩ := by
        simp [evalStepBwd]
      rw [hbwd]; simp [evalStepFwd]
    · by_cases hsucc : s = m + 1
      · subst hsucc
        have h1 : ¬ m + 1 < m := by omega
        cases stk with
        | nil =>
          have hbwd : evalStepBwd m ⟨m + 1, [], hcan⟩ = ⟨m, [], rfl⟩ := by
            simp [evalStepBwd, h1]
          rw [hbwd]; simp [evalStepFwd]
        | cons b rest =>
          have hbwd : evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
              ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
            simp [evalStepBwd, h1]
          rw [hbwd]; simp [evalStepFwd]
      · have hbwd : evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalStepBwd, hlt, heq, hsucc]
        rw [hbwd]
        have h1 : ¬ s - 1 < m := by omega
        have h2 : ¬ s - 1 = m := by omega
        have h3 : s - 1 + 1 = s := by omega
        simp [evalStepFwd, h1, h2, h3]

theorem evalStepFwd_cpLt (m : Nat) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalStepFwd m p) (evalStepFwd m q) = true := by
  rcases p with ⟨sp, stkp, cp⟩
  rcases q with ⟨sq, stkq, cq⟩
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, hstk⟩
  · by_cases hpm : sp < m
    · by_cases hqm : sq < m
      · simp [evalStepFwd, hpm, hqm, cpLt, hlt]
      · by_cases hqeq : sq = m
        · subst hqeq
          cases stkq with
          | nil => simp [evalStepFwd, hpm, cpLt]; left; omega
          | cons b rest =>
            cases b with
            | false => simp [evalStepFwd, hpm, cpLt]
            | true => simp [evalStepFwd, hpm, cpLt]; left; omega
        · simp [evalStepFwd, hpm, hqm, hqeq, cpLt]; left; omega
    · by_cases hpeq : sp = m
      · subst hpeq
        have hqm : ¬ sq < sp := by omega
        have hqeq : ¬ sq = sp := by omega
        cases stkp with
        | nil => simp [evalStepFwd, hqm, hqeq, cpLt]; left; omega
        | cons b rest =>
          cases b <;> (simp [evalStepFwd, hqm, hqeq, cpLt]; left; omega)
      · have hqm : ¬ sq < m := by omega
        have hqeq : ¬ sq = m := by omega
        simp [evalStepFwd, hpm, hpeq, hqm, hqeq, cpLt]; left; omega
  · subst heq
    by_cases hpm : sp < m
    · simp [evalStepFwd, hpm, cpLt, hstk]
    · by_cases hpeq : sp = m
      · subst hpeq
        cases stkp with
        | nil => cases stkq <;> simp [stkLt] at hstk
        | cons bp rp =>
          cases stkq with
          | nil =>
            cases bp with
            | false => simp [evalStepFwd, cpLt]
            | true =>
              have hne := (canon_of_cons_true cp).1
              cases rp with
              | nil => exact absurd rfl hne
              | cons c cs => simp [evalStepFwd, cpLt, stkLt_cons_nil]
          | cons bq rq =>
            cases bp <;> cases bq
            · simp [stkLt] at hstk
              simp [evalStepFwd, cpLt, hstk]
            · simp [evalStepFwd, cpLt]
            · simp [stkLt] at hstk
            · simp [stkLt] at hstk
              simp [evalStepFwd, cpLt, hstk]
      · simp [evalStepFwd, hpm, hpeq, cpLt, hstk]

theorem evalStepBwd_cpLt (m : Nat) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalStepBwd m p) (evalStepBwd m q) = true := by
  rcases cpLt_trichotomy (evalStepBwd m p) (evalStepBwd m q) with hlt | heq | hgt
  · exact hlt
  · have hpq : p = q := by
      have := congrArg (evalStepFwd m) heq
      rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at this
      exact this
    exact absurd hpq (cpLt_ne h)
  · have hqp : cpLt q p = true := by
      have := evalStepFwd_cpLt m hgt
      rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at this
      exact this
    rw [cpLt_asymm h] at hqp
    cases hqp

/-- Exact `mkCanon` identities for `evalStepFwd` and `evalStepBwd` (Pillar 3 DPDA foundation). -/
theorem evalStepFwd_mkCanon_lt {m s : Nat} (h : s < m) (bs : List Bool) :
    evalStepFwd m (mkCanon s bs) = mkCanon s bs := by
  simp [mkCanon, evalStepFwd, h]

theorem evalStepFwd_mkCanon_gt {m s : Nat} (h : m < s) (bs : List Bool) :
    evalStepFwd m (mkCanon s bs) = mkCanon (s + 1) bs := by
  have h1 : ¬ s < m := by omega
  have h2 : ¬ s = m := by omega
  simp [mkCanon, evalStepFwd, h1, h2]

theorem evalStepFwd_mkCanon_eq_false (m : Nat) (bs : List Bool) :
    evalStepFwd m (mkCanon m (false :: bs)) = mkCanon m bs := by
  simp [mkCanon, evalStepFwd, stripOnes]

def consTrueCanon : List Bool → List Bool
  | [] => []
  | s => true :: s

theorem stripOnes_cons_true_eq (bs : List Bool) :
    stripOnes (true :: bs) = consTrueCanon (stripOnes bs) := rfl

theorem evalStepFwd_mkCanon_eq_true (m : Nat) (bs : List Bool) :
    evalStepFwd m (mkCanon m (true :: bs)) = mkCanon (m + 1) bs := by
  have aux : ∀ (s : List Bool)
      (hc1 : stripOnes (consTrueCanon s) = consTrueCanon s)
      (hc2 : stripOnes s = s),
      evalStepFwd m ⟨m, consTrueCanon s, hc1⟩ = ⟨m + 1, s, hc2⟩ := by
    intro s hc1 hc2
    cases s with
    | nil => simp [consTrueCanon, evalStepFwd]
    | cons c cs => simp [consTrueCanon, evalStepFwd]
  exact aux (stripOnes bs) (stripOnes_idem (true :: bs)) (stripOnes_idem bs)

theorem evalStepBwd_mkCanon_lt {m s : Nat} (h : s < m) (bs : List Bool) :
    evalStepBwd m (mkCanon s bs) = mkCanon s bs := by
  simp [mkCanon, evalStepBwd, h]

theorem evalStepBwd_mkCanon_eq (m : Nat) (bs : List Bool) :
    evalStepBwd m (mkCanon m bs) = mkCanon m (false :: bs) := by
  simp [mkCanon, evalStepBwd, stripOnes]

theorem evalStepBwd_mkCanon_succ (m : Nat) (bs : List Bool) :
    evalStepBwd m (mkCanon (m + 1) bs) = mkCanon m (true :: bs) := by
  have aux : ∀ (s : List Bool)
      (hc2 : stripOnes s = s)
      (hc1 : stripOnes (consTrueCanon s) = consTrueCanon s),
      evalStepBwd m ⟨m + 1, s, hc2⟩ = ⟨m, consTrueCanon s, hc1⟩ := by
    intro s hc2 hc1
    have h1 : ¬ m + 1 < m := by omega
    cases s with
    | nil => simp [consTrueCanon, evalStepBwd, h1]
    | cons c cs => simp [consTrueCanon, evalStepBwd, h1]
  exact aux (stripOnes bs) (stripOnes_idem bs) (stripOnes_idem (true :: bs))

theorem evalStepBwd_mkCanon_gt {m s : Nat} (h : m + 1 < s) (bs : List Bool) :
    evalStepBwd m (mkCanon s bs) = mkCanon (s - 1) bs := by
  have h1 : ¬ s < m := by omega
  have h2 : ¬ s = m := by omega
  have h3 : ¬ s = m + 1 := by omega
  simp [mkCanon, evalStepBwd, h1, h2, h3]

/-- Self-contained `Init`-only function iteration (`f^k x`). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

/-- Iterated `evalStepFwd` / `evalStepBwd` (`bshift m k towardsB`). -/
def evalBShift (m k : Nat) (towardsB : Bool) (p : CanonPoint) : CanonPoint :=
  if towardsB then iter (evalStepBwd m) k p
  else iter (evalStepFwd m) k p

theorem iter_succ_outer {α : Type} (f : α → α) :
    ∀ k x, iter f (k + 1) x = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ_outer f k (f x)

theorem iter_inv {α : Type} {f g : α → α} (hinv : ∀ x, g (f x) = x) :
    ∀ k x, iter g k (iter f k x) = x
  | 0, _ => rfl
  | k + 1, x => by
    change iter g (k + 1) (iter f k (f x)) = x
    rw [iter_succ_outer, iter_inv hinv k (f x), hinv]

theorem iter_add {α : Type} (f : α → α) :
    ∀ a b x, iter f (a + b) x = iter f b (iter f a x)
  | 0, _, _ => by simp [iter]
  | a + 1, b, x => by
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    exact iter_add f a b (f x)

theorem iter_cpLt {f : CanonPoint → CanonPoint}
    (hf : ∀ {x y}, cpLt x y = true → cpLt (f x) (f y) = true) :
    ∀ k {x y}, cpLt x y = true → cpLt (iter f k x) (iter f k y) = true
  | 0, _, _, h => h
  | k + 1, _, _, h => iter_cpLt hf k (hf h)

theorem evalBShift_inv (m k : Nat) (tb : Bool) (p : CanonPoint) :
    evalBShift m k (!tb) (evalBShift m k tb p) = p := by
  cases tb <;> simp [evalBShift]
  · exact iter_inv (evalStepBwd_evalStepFwd m) k p
  · exact iter_inv (evalStepFwd_evalStepBwd m) k p

theorem evalBShift_cpLt (m k : Nat) (tb : Bool) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalBShift m k tb p) (evalBShift m k tb q) = true := by
  cases tb <;> simp [evalBShift]
  · exact iter_cpLt (evalStepFwd_cpLt m) k h
  · exact iter_cpLt (evalStepBwd_cpLt m) k h

/-- Compressed Pure-$F^+$ History DAG node (`SatNode` in `PolySatBK`). -/
inductive DagNode where
  | id
  | bshift (m k : Nat) (towardsB : Bool)
  | cat (l r : Nat)
  | rev (c : Nat)
  | lift (c d : Nat)
  | pow (base exp : Nat)
  deriving DecidableEq, Repr

/-- Acyclic compressed Pure-$F^+$ History DAG `D`. -/
structure SatDAG where
  nodes : List DagNode
  deriving Repr

/-- Exact directional evaluation of node `u` in `SatDAG D` (`dirRev = false` forward, `true` inverse). -/
def evalDagDir (D : SatDAG) (dirRev : Bool) (u : Nat) (p : CanonPoint) : CanonPoint :=
  match D.nodes[u]? with
  | none => p
  | some .id => p
  | some (.bshift m k towardsB) =>
    evalBShift m k (xor towardsB dirRev) p
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then
      if dirRev then
        evalDagDir D true l (evalDagDir D true r p)
      else
        evalDagDir D false r (evalDagDir D false l p)
    else p
  | some (.rev c) =>
    if _ : c < u then
      evalDagDir D (!dirRev) c p
    else p
  | some (.lift c d) =>
    if _ : c < u then
      if p.slot < d then p
      else
        let q := evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩
        ⟨q.slot + d, q.stk, q.canon⟩
    else p
  | some (.pow b e) =>
    if _ : b < u then
      iter (evalDagDir D dirRev b) e p
    else p
termination_by u

/-- Forward action of compressed DAG node `u` on `CanonPoint p`. -/
def act (D : SatDAG) (u : Nat) (p : CanonPoint) : CanonPoint :=
  evalDagDir D false u p

theorem evalDagDir_inv (D : SatDAG) (u : Nat) (dirRev : Bool) (p : CanonPoint) :
    evalDagDir D (!dirRev) u (evalDagDir D dirRev u p) = p := by
  rw [evalDagDir]
  cases hnd : D.nodes[u]? with
  | none =>
    rw [evalDagDir]; simp [hnd]
  | some nd =>
    cases nd with
    | id =>
      rw [evalDagDir]; simp [hnd]
    | bshift m k tb =>
      rw [evalDagDir]; simp only [hnd]
      cases tb <;> cases dirRev
      · exact evalBShift_inv m k false p
      · exact evalBShift_inv m k true p
      · exact evalBShift_inv m k true p
      · exact evalBShift_inv m k false p
    | cat l r =>
      by_cases hlt : l < u ∧ r < u
      · have h1 := hlt.1
        have h2 := hlt.2
        cases dirRev with
        | false =>
          have hstep : evalDagDir D false u p = evalDagDir D false r (evalDagDir D false l p) := by
            rw [evalDagDir]; simp [hnd, hlt]
          dsimp only
          rw [dif_pos hlt]
          simp only [Bool.not_false, ↓reduceIte]
          rw [hstep]
          have hr := evalDagDir_inv D r false (evalDagDir D false l p)
          have hl := evalDagDir_inv D l false p
          simp only [Bool.not_false] at hr hl
          rw [hr, hl]
        | true =>
          have hstep : evalDagDir D true u p = evalDagDir D true l (evalDagDir D true r p) := by
            rw [evalDagDir]; simp [hnd, hlt]
          dsimp only
          rw [dif_pos hlt]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hstep]
          have hl := evalDagDir_inv D l true (evalDagDir D true r p)
          have hr := evalDagDir_inv D r true p
          simp only [Bool.not_true] at hl hr
          rw [hl, hr]
      · have hstep : evalDagDir D dirRev u p = p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp [hlt, hstep]
    | rev c =>
      by_cases hlt : c < u
      · have hstep : evalDagDir D dirRev u p = evalDagDir D (!dirRev) c p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp only [hlt, ↓reduceDIte, Bool.not_not]
        rw [hstep]
        have hc := evalDagDir_inv D c (!dirRev) p
        simp only [Bool.not_not] at hc
        exact hc
      · have hstep : evalDagDir D dirRev u p = p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp [hlt, hstep]
    | lift c d =>
      by_cases hlt : c < u
      · by_cases hslot : p.slot < d
        · have hstep : evalDagDir D dirRev u p = p := by
            rw [evalDagDir]; simp [hnd, hlt, hslot]
          simp [hlt, hstep, hslot]
        · have hstep : evalDagDir D dirRev u p =
              let q := evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩
              ⟨q.slot + d, q.stk, q.canon⟩ := by
            rw [evalDagDir]; simp [hnd, hlt, hslot]
          simp only [hlt, ↓reduceDIte]
          rw [hstep]
          dsimp only
          have hge : ¬ (evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d < d := by omega
          simp only [hge, ↓reduceIte]
          have hinner :
              (⟨(evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
                (evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).stk,
                (evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ : CanonPoint) =
              evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩ :=
            CanonPoint.ext (Nat.add_sub_cancel _ _) rfl
          have hinv := evalDagDir_inv D c dirRev ⟨p.slot - d, p.stk, p.canon⟩
          have hres : evalDagDir D (!dirRev) c
              ⟨(evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
               (evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).stk,
               (evalDagDir D dirRev c ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ =
              ⟨p.slot - d, p.stk, p.canon⟩ := by
            rw [hinner, hinv]
          apply CanonPoint.ext
          · dsimp only
            rw [congrArg CanonPoint.slot hres]
            dsimp only
            omega
          · dsimp only
            exact congrArg CanonPoint.stk hres |>.trans rfl
      · have hstep : evalDagDir D dirRev u p = p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp [hlt, hstep]
    | pow b e =>
      by_cases hlt : b < u
      · have hstep : evalDagDir D dirRev u p = iter (evalDagDir D dirRev b) e p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp only [hlt, ↓reduceDIte]
        rw [hstep]
        exact iter_inv (fun x => evalDagDir_inv D b dirRev x) e p
      · have hstep : evalDagDir D dirRev u p = p := by
          rw [evalDagDir]; simp [hnd, hlt]
        simp [hlt, hstep]
termination_by u

theorem evalDagDir_cpLt (D : SatDAG) (u : Nat) (dirRev : Bool) {p q : CanonPoint}
    (hpq : cpLt p q = true) :
    cpLt (evalDagDir D dirRev u p) (evalDagDir D dirRev u q) = true := by
  rw [evalDagDir, evalDagDir]
  cases hnd : D.nodes[u]? with
  | none => exact hpq
  | some nd =>
    cases nd with
    | id => exact hpq
    | bshift m k tb => exact evalBShift_cpLt m k (xor tb dirRev) hpq
    | cat l r =>
      by_cases hlt : l < u ∧ r < u
      · have h1 := hlt.1
        have h2 := hlt.2
        cases dirRev with
        | false =>
          simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          exact evalDagDir_cpLt D r false (evalDagDir_cpLt D l false hpq)
        | true =>
          simp only [hlt, ↓reduceIte]
          exact evalDagDir_cpLt D l true (evalDagDir_cpLt D r true hpq)
      · simp [hlt, hpq]
    | rev c =>
      by_cases hlt : c < u
      · simp only [hlt, ↓reduceDIte]
        exact evalDagDir_cpLt D c (!dirRev) hpq
      · simp [hlt, hpq]
    | lift c d =>
      by_cases hlt : c < u
      · simp only [hlt, ↓reduceDIte]
        by_cases hp : p.slot < d
        · by_cases hq : q.slot < d
          · simp [hp, hq, hpq]
          · simp only [hp, hq, ↓reduceIte, cpLt, Bool.or_eq_true, decide_eq_true_eq]
            left; omega
        · have hq : ¬ q.slot < d := by
            simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq
            rcases hpq with h1 | ⟨h1, _⟩ <;> omega
          simp only [hp, hq, ↓reduceIte]
          have hshift : cpLt ⟨p.slot - d, p.stk, p.canon⟩ ⟨q.slot - d, q.stk, q.canon⟩ = true := by
            simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq ⊢
            rcases hpq with h1 | ⟨h1, hs⟩
            · left; omega
            · right; exact ⟨by omega, hs⟩
          have hres := evalDagDir_cpLt D c dirRev hshift
          simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hres ⊢
          rcases hres with h1 | ⟨h1, hs⟩
          · left; omega
          · right; exact ⟨by omega, hs⟩
      · simp [hlt, hpq]
    | pow b e =>
      by_cases hlt : b < u
      · simp only [hlt, ↓reduceDIte]
        exact iter_cpLt (fun h => evalDagDir_cpLt D b dirRev h) e hpq
      · simp [hlt, hpq]
termination_by u

theorem evalDagDir_inv_false (D : SatDAG) (u : Nat) (p : CanonPoint) :
    evalDagDir D true u (evalDagDir D false u p) = p :=
  evalDagDir_inv D u false p

theorem evalDagDir_inv_true (D : SatDAG) (u : Nat) (p : CanonPoint) :
    evalDagDir D false u (evalDagDir D true u p) = p :=
  evalDagDir_inv D u true p

theorem act_cpLt_iff (D : SatDAG) (u : Nat) (p q : CanonPoint) :
    cpLt (act D u p) (act D u q) = true ↔ cpLt p q = true := by
  constructor
  · intro h
    have := evalDagDir_cpLt D u true h
    unfold act at this
    rw [evalDagDir_inv_false, evalDagDir_inv_false] at this
    exact this
  · exact evalDagDir_cpLt D u false

theorem act_cpLe_iff (D : SatDAG) (u : Nat) (p q : CanonPoint) :
    cpLe (act D u p) (act D u q) = true ↔ cpLe p q = true := by
  rw [cpLe_iff, cpLe_iff, act_cpLt_iff]
  constructor
  · rintro (heq | hlt)
    · left
      have := congrArg (evalDagDir D true u) heq
      unfold act at this
      rw [evalDagDir_inv_false, evalDagDir_inv_false] at this
      exact this
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · exact Or.inr hlt

theorem act_injective (D : SatDAG) (u : Nat) {p q : CanonPoint}
    (h : act D u p = act D u q) : p = q := by
  have := congrArg (evalDagDir D true u) h
  unfold act at this
  rw [evalDagDir_inv_false, evalDagDir_inv_false] at this
  exact this

/-- Unfolding equations for well-formed acyclic nodes in `SatDAG`. -/
theorem act_id {D : SatDAG} {u : Nat} (h : D.nodes[u]? = some .id) (p : CanonPoint) :
    act D u p = p := by
  unfold act; rw [evalDagDir]; simp [h]

theorem act_bshift {D : SatDAG} {u m k : Nat} {tb : Bool}
    (h : D.nodes[u]? = some (.bshift m k tb)) (p : CanonPoint) :
    act D u p = evalBShift m k tb p := by
  unfold act; rw [evalDagDir]; simp [h]

theorem act_cat {D : SatDAG} {u l r : Nat}
    (h : D.nodes[u]? = some (.cat l r)) (hl : l < u) (hr : r < u) (p : CanonPoint) :
    act D u p = act D r (act D l p) := by
  unfold act; rw [evalDagDir]; simp [h, hl, hr]

theorem act_rev {D : SatDAG} {u c : Nat}
    (h : D.nodes[u]? = some (.rev c)) (hc : c < u) (p : CanonPoint) :
    act D u p = evalDagDir D true c p := by
  unfold act; rw [evalDagDir]; simp [h, hc]

theorem act_rev_right {D : SatDAG} {u c : Nat}
    (h : D.nodes[u]? = some (.rev c)) (hc : c < u) (p : CanonPoint) :
    act D u (act D c p) = p := by
  rw [act_rev h hc]; exact evalDagDir_inv D c false p

theorem act_rev_left {D : SatDAG} {u c : Nat}
    (h : D.nodes[u]? = some (.rev c)) (hc : c < u) (p : CanonPoint) :
    act D c (act D u p) = p := by
  rw [act_rev h hc]; exact evalDagDir_inv D c true p

theorem act_lift_below {D : SatDAG} {u c d : Nat}
    (h : D.nodes[u]? = some (.lift c d)) (hc : c < u) {p : CanonPoint} (hp : p.slot < d) :
    act D u p = p := by
  unfold act; rw [evalDagDir]; simp [h, hc, hp]

theorem act_lift_above {D : SatDAG} {u c d : Nat}
    (h : D.nodes[u]? = some (.lift c d)) (hc : c < u) {p : CanonPoint} (hp : d ≤ p.slot) :
    act D u p =
      let q := act D c ⟨p.slot - d, p.stk, p.canon⟩
      ⟨q.slot + d, q.stk, q.canon⟩ := by
  unfold act; rw [evalDagDir]
  have hnot : ¬ p.slot < d := by omega
  simp [h, hc, hnot]

theorem act_pow {D : SatDAG} {u b e : Nat}
    (h : D.nodes[u]? = some (.pow b e)) (hb : b < u) (p : CanonPoint) :
    act D u p = iter (act D b) e p := by
  unfold act; rw [evalDagDir]; simp [h, hb]

theorem act_pow_add {D : SatDAG} {u1 u2 ucat usum b e1 e2 : Nat}
    (h1 : D.nodes[u1]? = some (.pow b e1)) (hb1 : b < u1)
    (h2 : D.nodes[u2]? = some (.pow b e2)) (hb2 : b < u2)
    (hcat : D.nodes[ucat]? = some (.cat u1 u2)) (hl : u1 < ucat) (hr : u2 < ucat)
    (hsum : D.nodes[usum]? = some (.pow b (e1 + e2))) (hbs : b < usum)
    (p : CanonPoint) :
    act D ucat p = act D usum p := by
  rw [act_cat hcat hl hr, act_pow h1 hb1, act_pow h2 hb2, act_pow hsum hbs]
  exact (iter_add (act D b) e1 e2 p).symm

/-- Semantic support predicates for generalized `ThompsonShift` (`lo(A) ≥ ts(B)`). -/
def FixedBelow (D : SatDAG) (ts u : Nat) : Prop :=
  ∀ p : CanonPoint, p.slot < ts → act D u p = p

def PreservesGe (D : SatDAG) (ts u : Nat) : Prop :=
  ∀ p : CanonPoint, ts ≤ p.slot → ts ≤ (act D u p).slot

def ShiftsAbove (D : SatDAG) (ts sh u : Nat) : Prop :=
  (∀ p : CanonPoint, p.slot < ts → (act D u p).slot < ts + sh) ∧
  (∀ p : CanonPoint, ts ≤ p.slot → act D u p = ⟨p.slot + sh, p.stk, p.canon⟩)

/-- Generalized Thompson-$F$ Disjoint-Support Shift (`THOMPSON_SHIFT_GEN` in `PolySatBK`):
    if `A` fixes `< ts` and preserves `≥ ts`, and `B` shifts `≥ ts` by `+sh` while keeping
    `< ts` below `ts + sh`, then `A · B = B · lift(A, sh)` everywhere on `CanonPoint`! -/
theorem thompson_shift_sem {D : SatDAG} {uA uB uAB uLift uBA : Nat} {ts sh : Nat}
    (hAB : D.nodes[uAB]? = some (.cat uA uB)) (hl1 : uA < uAB) (hr1 : uB < uAB)
    (hLift : D.nodes[uLift]? = some (.lift uA sh)) (hcL : uA < uLift)
    (hBA : D.nodes[uBA]? = some (.cat uB uLift)) (hl2 : uB < uBA) (hr2 : uLift < uBA)
    (hFixA : FixedBelow D ts uA) (hPresA : PreservesGe D ts uA)
    (hShB : ShiftsAbove D ts sh uB) :
    ∀ p : CanonPoint, act D uAB p = act D uBA p := by
  intro p
  rw [act_cat hAB hl1 hr1, act_cat hBA hl2 hr2]
  by_cases hlt : p.slot < ts
  · rw [hFixA p hlt]
    have hBpLt : (act D uB p).slot < ts + sh := hShB.1 p hlt
    by_cases hsh : (act D uB p).slot < sh
    · rw [act_lift_below hLift hcL hsh]
    · rw [act_lift_above hLift hcL (by omega)]
      have hsubLt : (act D uB p).slot - sh < ts := by omega
      have hfix := hFixA ⟨(act D uB p).slot - sh, (act D uB p).stk, (act D uB p).canon⟩ hsubLt
      dsimp only
      rw [hfix]
      apply CanonPoint.ext
      · dsimp only; omega
      · rfl
  · have hge : ts ≤ p.slot := by omega
    have hAge : ts ≤ (act D uA p).slot := hPresA p hge
    rw [hShB.2 (act D uA p) hAge, hShB.2 p hge]
    have hshle : sh ≤ (⟨p.slot + sh, p.stk, p.canon⟩ : CanonPoint).slot := by
      dsimp only; omega
    rw [act_lift_above hLift hcL hshle]
    dsimp only
    have hsub : p.slot + sh - sh = p.slot := by omega
    have hpt : (⟨p.slot + sh - sh, p.stk, p.canon⟩ : CanonPoint) = p := CanonPoint.ext hsub rfl
    rw [hpt]

/-! ### 1.3 Compressed `PushTerm` DAG (`PushDAG`) & Zero-Slicing `PushTransport` -/

/-- Repeat a bitstring `e` times (`w^e`). -/
def repeatList (w : List Bool) : Nat → List Bool
  | 0 => []
  | e + 1 => w ++ repeatList w e

theorem repeatList_length (w : List Bool) (e : Nat) :
    (repeatList w e).length = e * w.length := by
  induction e with
  | zero => simp [repeatList]
  | succ e ih =>
    simp [repeatList, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatList_add (w : List Bool) (a b : Nat) :
    repeatList w (a + b) = repeatList w a ++ repeatList w b := by
  induction a with
  | zero => simp [repeatList]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp [repeatList, ih, List.append_assoc]

theorem repeatList_conjugate (u v : List Bool) (m : Nat) :
    repeatList (u ++ v) m ++ u = u ++ repeatList (v ++ u) m := by
  induction m with
  | zero => simp [repeatList]
  | succ m ih =>
    simp only [repeatList, List.append_assoc]
    rw [ih]

/-- Node in the compressed symbolic `PushTerm` DAG `P` (zero bitstring unfolding!). -/
inductive PushNode where
  | empty
  | lit (bits : List Bool)
  | cat (l r : Nat)
  | pow (base exp : Nat)
  deriving DecidableEq, Repr

structure PushDAG where
  nodes : List PushNode
  deriving Repr

/-- Exact bitstring semantics of compressed `PushDAG` node `u`. -/
def evalPush (P : PushDAG) (u : Nat) : List Bool :=
  match P.nodes[u]? with
  | none => []
  | some .empty => []
  | some (.lit bs) => bs
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then evalPush P l ++ evalPush P r else []
  | some (.pow b e) =>
    if _ : b < u then repeatList (evalPush P b) e else []
termination_by u

/-- Deterministic $O(1)$-per-node length metadata for `PushDAG` (no unfolding!). -/
def pushLen (P : PushDAG) (u : Nat) : Nat :=
  match P.nodes[u]? with
  | none => 0
  | some .empty => 0
  | some (.lit bs) => bs.length
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then pushLen P l + pushLen P r else 0
  | some (.pow b e) =>
    if _ : b < u then e * pushLen P b else 0
termination_by u

theorem pushLen_eq_length (P : PushDAG) (u : Nat) : pushLen P u = (evalPush P u).length := by
  rw [pushLen, evalPush]
  cases hnd : P.nodes[u]? with
  | none => rfl
  | some nd =>
    cases nd with
    | empty => rfl
    | lit bs => rfl
    | cat l r =>
      by_cases hlt : l < u ∧ r < u
      · have h1 := hlt.1
        have h2 := hlt.2
        simp [hlt, pushLen_eq_length P l, pushLen_eq_length P r]
      · simp [hlt]
    | pow b e =>
      by_cases hlt : b < u
      · simp [hlt, pushLen_eq_length P b, repeatList_length]
      · simp [hlt]
termination_by u

theorem evalPush_empty {P : PushDAG} {u : Nat} (h : P.nodes[u]? = some .empty) :
    evalPush P u = [] := by
  rw [evalPush]; simp [h]

theorem evalPush_lit {P : PushDAG} {u : Nat} {bs : List Bool} (h : P.nodes[u]? = some (.lit bs)) :
    evalPush P u = bs := by
  rw [evalPush]; simp [h]

theorem evalPush_cat {P : PushDAG} {u l r : Nat}
    (h : P.nodes[u]? = some (.cat l r)) (hl : l < u) (hr : r < u) :
    evalPush P u = evalPush P l ++ evalPush P r := by
  rw [evalPush]; simp [h, hl, hr]

theorem evalPush_pow {P : PushDAG} {u b e : Nat}
    (h : P.nodes[u]? = some (.pow b e)) (hb : b < u) :
    evalPush P u = repeatList (evalPush P b) e := by
  rw [evalPush]; simp [h, hb]

/-- Exact semantic `PushTransport(L, X, Y, R)` on `PushDAG P`: `L ++ X = Y ++ R`. -/
def PushTransportSem (P : PushDAG) (L X Y R : Nat) : Prop :=
  evalPush P L ++ evalPush P X = evalPush P Y ++ evalPush P R

/-- Exact semantic `PushApart(X, Y)` on `PushDAG P`: `evalPush P X ≠ evalPush P Y`. -/
def PushApartSem (P : PushDAG) (X Y : Nat) : Prop :=
  evalPush P X ≠ evalPush P Y

theorem pushTransport_compose_sem {P : PushDAG}
    {L X1 X2 Y1 Y2 M R uX uY : Nat}
    (h1 : PushTransportSem P L X1 Y1 M)
    (h2 : PushTransportSem P M X2 Y2 R)
    (hX : evalPush P uX = evalPush P X1 ++ evalPush P X2)
    (hY : evalPush P uY = evalPush P Y1 ++ evalPush P Y2) :
    PushTransportSem P L uX uY R := by
  unfold PushTransportSem at h1 h2 ⊢
  rw [hX, hY, ← List.append_assoc, h1, List.append_assoc, h2, ← List.append_assoc]

theorem pushTransport_pow_sem {P : PushDAG}
    {L X Y uX uY : Nat} (e : Nat)
    (h : PushTransportSem P L X Y L)
    (hX : evalPush P uX = repeatList (evalPush P X) e)
    (hY : evalPush P uY = repeatList (evalPush P Y) e) :
    PushTransportSem P L uX uY L := by
  unfold PushTransportSem at h ⊢
  rw [hX, hY]
  clear hX hY
  induction e with
  | zero => simp [repeatList]
  | succ e ih =>
    simp only [repeatList, ← List.append_assoc]
    rw [h, List.append_assoc, ih, ← List.append_assoc]

theorem pushApart_of_len_ne {P : PushDAG} {X Y : Nat}
    (h : pushLen P X ≠ pushLen P Y) : PushApartSem P X Y := by
  intro heq
  apply h
  rw [pushLen_eq_length, pushLen_eq_length, heq]

theorem pushApart_of_bit_witness {P : PushDAG} {X Y idx : Nat} {b1 b2 : Bool}
    (h1 : (evalPush P X)[idx]? = some b1)
    (h2 : (evalPush P Y)[idx]? = some b2)
    (hne : b1 ≠ b2) : PushApartSem P X Y := by
  intro heq
  rw [heq] at h1
  rw [h1] at h2
  injection h2 with hb
  exact hne hb

/-! ### 1.4 Dyadic Bounding Boxes (`BBox`) & Three-Pillar `SatState` -/

/-- Closed dyadic bounding box `[lo, hi]` (`lo ≤ hi`) on `CanonPoint`. -/
structure BBox where
  lo : CanonPoint
  hi : CanonPoint
  wf : cpLe lo hi = true
  deriving Repr

def BBox.mem (p : CanonPoint) (B : BBox) : Prop :=
  cpLe B.lo p = true ∧ cpLe p B.hi = true

def BBox.Sub (B1 B2 : BBox) : Prop :=
  cpLe B2.lo B1.lo = true ∧ cpLe B1.hi B2.hi = true

def BBox.Disjoint (B1 B2 : BBox) : Prop :=
  cpLt B1.hi B2.lo = true ∨ cpLt B2.hi B1.lo = true

def BBox.singleton (p : CanonPoint) : BBox :=
  ⟨p, p, cpLe_refl p⟩

def actBox (D : SatDAG) (u : Nat) (B : BBox) : BBox :=
  ⟨act D u B.lo, act D u B.hi, (act_cpLe_iff D u B.lo B.hi).mpr B.wf⟩

theorem mem_actBox_iff (D : SatDAG) (u : Nat) (B : BBox) (p : CanonPoint) :
    BBox.mem (act D u p) (actBox D u B) ↔ BBox.mem p B := by
  simp [BBox.mem, actBox, act_cpLe_iff]

theorem bbox_sub_mem {p : CanonPoint} {B1 B2 : BBox}
    (hsub : BBox.Sub B1 B2) (hmem : BBox.mem p B1) : BBox.mem p B2 :=
  ⟨cpLe_trans hsub.1 hmem.1, cpLe_trans hmem.2 hsub.2⟩

theorem bbox_disjoint_ne {p q : CanonPoint} {B1 B2 : BBox}
    (hdisj : BBox.Disjoint B1 B2) (hp : BBox.mem p B1) (hq : BBox.mem q B2) : p ≠ q := by
  intro heq; subst heq
  rcases hdisj with h12 | h21
  · have hlt : cpLt p p = true := cpLt_of_le_of_lt hp.2 (cpLt_of_lt_of_le h12 hq.1)
    rw [cpLt_irrefl] at hlt; cases hlt
  · have hlt : cpLt p p = true := cpLt_of_le_of_lt hq.2 (cpLt_of_lt_of_le h21 hp.1)
    rw [cpLt_irrefl] at hlt; cases hlt

theorem bbox_singleton_eq {p : CanonPoint} {B : BBox}
    (hmem : BBox.mem p B) (hsing : B.lo = B.hi) : p = B.lo := by
  have hle : cpLe p B.lo = true := hsing ▸ hmem.2
  exact cpLe_antisymm hle hmem.1

/-- Pillar 3 causal DPDA `Piece(r, dirRev, sIn, popId) → (sOut, pushId)` fact. -/
structure PieceFact where
  r : Nat
  dirRev : Bool
  sIn : Nat
  popId : Nat
  sOut : Nat
  pushId : Nat
  deriving DecidableEq, Repr

/-- Exact unconditional semantics of Pillar 3 `PieceFact` over `(D, P)` via `mkCanon`. -/
def PieceSem (D : SatDAG) (P : PushDAG) (pf : PieceFact) : Prop :=
  ∀ tail : List Bool,
    evalDagDir D pf.dirRev pf.r (mkCanon pf.sIn (evalPush P pf.popId ++ tail)) =
      mkCanon pf.sOut (evalPush P pf.pushId ++ tail)

/-- Exact semantic collision truth at base point `p0` (ANN vs COMM). -/
def SemANN (D : SatDAG) (u v : Nat) (p : CanonPoint) : Prop :=
  act D u p = act D v p

def SemCOMM (D : SatDAG) (u v : Nat) (p : CanonPoint) : Prop :=
  act D u p ≠ act D v p

/-- Exact semantic global group equality and `Transport(L, X, Y, R)` on `SatDAG D`. -/
def GroupEqSem (D : SatDAG) (u v : Nat) : Prop :=
  ∀ p : CanonPoint, act D u p = act D v p

def TransportSem (D : SatDAG) (L X Y R : Nat) : Prop :=
  ∀ p : CanonPoint, act D X (act D L p) = act D R (act D Y p)

/-- Three-valued deterministic saturation verdict (`Decided true` = `ANN`, `Decided false` = `COMM`). -/
inductive Verdict where
  | decided (isAnn : Bool)
  | undecided
  deriving DecidableEq, Repr

/-- Three-Pillar Relational Saturation State (`SatState`) over `(D : SatDAG, P : PushDAG)`. -/
structure SatState where
  -- Pillar 1: BBox enclosures & permanent separation (`Apart`)
  bboxes : List (Nat × BBox)
  aparts : List (Nat × Nat)
  -- Pillar 2: Weighted congruence closure (`GroupEq`, `PointEq`, `Transport`, `PushTransport`, `PushApart`)
  groupEqs : List (Nat × Nat)
  pointEqs : List (Nat × Nat)
  transports : List (Nat × Nat × Nat × Nat)
  pushTransports : List (Nat × Nat × Nat × Nat)
  pushAparts : List (Nat × Nat)
  -- Pillar 3: Causal DPDA `Piece` Horn relation
  pieces : List PieceFact
  deriving Repr

def SatState.empty : SatState :=
  ⟨[], [], [], [], [], [], [], []⟩

/-- Complete semantic soundness invariant for all three pillars of `SatState`. -/
structure SatState.Sound (D : SatDAG) (P : PushDAG) (st : SatState) : Prop where
  bbox_sound : ∀ u B, (u, B) ∈ st.bboxes → BBox.mem (act D u p0) B
  apart_sound : ∀ u v, (u, v) ∈ st.aparts → act D u p0 ≠ act D v p0
  groupEq_sound : ∀ u v, (u, v) ∈ st.groupEqs → GroupEqSem D u v
  pointEq_sound : ∀ u v, (u, v) ∈ st.pointEqs → act D u p0 = act D v p0
  transport_sound : ∀ L X Y R, (L, X, Y, R) ∈ st.transports → TransportSem D L X Y R
  pushTransport_sound : ∀ L X Y R, (L, X, Y, R) ∈ st.pushTransports → PushTransportSem P L X Y R
  pushApart_sound : ∀ X Y, (X, Y) ∈ st.pushAparts → PushApartSem P X Y
  piece_sound : ∀ pf, pf ∈ st.pieces → PieceSem D P pf

theorem SatState.empty_sound (D : SatDAG) (P : PushDAG) : SatState.empty.Sound D P where
  bbox_sound := by intro _ _ h; cases h
  apart_sound := by intro _ _ h; cases h
  groupEq_sound := by intro _ _ h; cases h
  pointEq_sound := by intro _ _ h; cases h
  transport_sound := by intro _ _ _ _ h; cases h
  pushTransport_sound := by intro _ _ _ _ h; cases h
  pushApart_sound := by intro _ _ h; cases h
  piece_sound := by intro _ h; cases h

/-- One-step Three-Pillar Relational Saturation derivation (`SatStep D P st st'`). -/
inductive SatStep (D : SatDAG) (P : PushDAG) : SatState → SatState → Prop where
  -- === PILLAR 1: BBox, Apart, Ext, LoopBBox, PieceMismatch ===
  | bbox_id {st u} (h : D.nodes[u]? = some .id) :
      SatStep D P st { st with bboxes := (u, BBox.singleton p0) :: st.bboxes }
  | bbox_step {st u l r B} (h : D.nodes[u]? = some (.cat l r)) (hl : l < u) (hr : r < u)
      (hB : (l, B) ∈ st.bboxes) :
      SatStep D P st { st with bboxes := (u, actBox D r B) :: st.bboxes }
  | bbox_weaken {st u B1 B2} (hB : (u, B1) ∈ st.bboxes) (hsub : BBox.Sub B1 B2) :
      SatStep D P st { st with bboxes := (u, B2) :: st.bboxes }
  | apart_bbox {st u v B1 B2} (h1 : (u, B1) ∈ st.bboxes) (h2 : (v, B2) ∈ st.bboxes)
      (hdisj : BBox.Disjoint B1 B2) :
      SatStep D P st { st with aparts := (u, v) :: st.aparts }
  | apart_symm {st u v} (h : (u, v) ∈ st.aparts) :
      SatStep D P st { st with aparts := (v, u) :: st.aparts }
  | apart_ext {st u1 u2 a b g1 g2}
      (h1 : D.nodes[u1]? = some (.cat a g1)) (ha1 : a < u1) (hg1 : g1 < u1)
      (h2 : D.nodes[u2]? = some (.cat b g2)) (hb2 : b < u2) (hg2 : g2 < u2)
      (hap : (a, b) ∈ st.aparts) (hgeq : (g1, g2) ∈ st.groupEqs) :
      SatStep D P st { st with aparts := (u1, u2) :: st.aparts }
  | apart_loop_bbox {st u v rv w B}
      (hrv : D.nodes[rv]? = some (.rev v)) (hv : v < rv)
      (hw : D.nodes[w]? = some (.cat u rv)) (huw : u < w) (hrvw : rv < w)
      (hB : (w, B) ∈ st.bboxes) (hnot : ¬ BBox.mem p0 B) :
      SatStep D P st { st with aparts := (u, v) :: st.aparts }
  | apart_piece_slot {st u v popU popV sU sV pushU pushV}
      (hpu : PieceFact.mk u false 0 popU sU pushU ∈ st.pieces)
      (hpv : PieceFact.mk v false 0 popV sV pushV ∈ st.pieces)
      (hpopU : stripOnes (evalPush P popU) = [])
      (hpopV : stripOnes (evalPush P popV) = [])
      (hne : sU ≠ sV) :
      SatStep D P st { st with aparts := (u, v) :: st.aparts }
  | apart_piece_push {st u v popU popV s pushU pushV}
      (hpu : PieceFact.mk u false 0 popU s pushU ∈ st.pieces)
      (hpv : PieceFact.mk v false 0 popV s pushV ∈ st.pieces)
      (hpopU : stripOnes (evalPush P popU) = [])
      (hpopV : stripOnes (evalPush P popV) = [])
      (hcanU : stripOnes (evalPush P pushU) = evalPush P pushU)
      (hcanV : stripOnes (evalPush P pushV) = evalPush P pushV)
      (hap : (pushU, pushV) ∈ st.pushAparts) :
      SatStep D P st { st with aparts := (u, v) :: st.aparts }

  -- === PILLAR 2: GroupEq, POWER, ThompsonShift, Transport, PushTransport, PointEq ===
  | grp_refl {st u} :
      SatStep D P st { st with groupEqs := (u, u) :: st.groupEqs }
  | grp_symm {st u v} (h : (u, v) ∈ st.groupEqs) :
      SatStep D P st { st with groupEqs := (v, u) :: st.groupEqs }
  | grp_trans {st u v w} (h1 : (u, v) ∈ st.groupEqs) (h2 : (v, w) ∈ st.groupEqs) :
      SatStep D P st { st with groupEqs := (u, w) :: st.groupEqs }
  | grp_cat_cong {st u1 u2 a1 b1 a2 b2}
      (h1 : D.nodes[u1]? = some (.cat a1 b1)) (ha1 : a1 < u1) (hb1 : b1 < u1)
      (h2 : D.nodes[u2]? = some (.cat a2 b2)) (ha2 : a2 < u2) (hb2 : b2 < u2)
      (ha : (a1, a2) ∈ st.groupEqs) (hb : (b1, b2) ∈ st.groupEqs) :
      SatStep D P st { st with groupEqs := (u1, u2) :: st.groupEqs }
  | grp_rev_inv_right {st u c rc uid}
      (hrc : D.nodes[rc]? = some (.rev c)) (hc : c < rc)
      (hu : D.nodes[u]? = some (.cat c rc)) (hl : c < u) (hr : rc < u)
      (hid : D.nodes[uid]? = some .id) :
      SatStep D P st { st with groupEqs := (u, uid) :: st.groupEqs }
  | grp_power_add {st u1 u2 ucat usum b e1 e2}
      (h1 : D.nodes[u1]? = some (.pow b e1)) (hb1 : b < u1)
      (h2 : D.nodes[u2]? = some (.pow b e2)) (hb2 : b < u2)
      (hcat : D.nodes[ucat]? = some (.cat u1 u2)) (hl : u1 < ucat) (hr : u2 < ucat)
      (hsum : D.nodes[usum]? = some (.pow b (e1 + e2))) (hbs : b < usum) :
      SatStep D P st { st with groupEqs := (ucat, usum) :: st.groupEqs }
  | grp_thompson_shift {st uA uB uAB uLift uBA ts sh}
      (hAB : D.nodes[uAB]? = some (.cat uA uB)) (hl1 : uA < uAB) (hr1 : uB < uAB)
      (hLift : D.nodes[uLift]? = some (.lift uA sh)) (hcL : uA < uLift)
      (hBA : D.nodes[uBA]? = some (.cat uB uLift)) (hl2 : uB < uBA) (hr2 : uLift < uBA)
      (hFixA : FixedBelow D ts uA) (hPresA : PreservesGe D ts uA)
      (hShB : ShiftsAbove D ts sh uB) :
      SatStep D P st { st with groupEqs := (uAB, uBA) :: st.groupEqs }
  | transport_intro {st uLX uYR L X Y R}
      (h1 : D.nodes[uLX]? = some (.cat L X)) (hl1 : L < uLX) (hx1 : X < uLX)
      (h2 : D.nodes[uYR]? = some (.cat Y R)) (hy2 : Y < uYR) (hr2 : R < uYR)
      (hgeq : (uLX, uYR) ∈ st.groupEqs) :
      SatStep D P st { st with transports := (L, X, Y, R) :: st.transports }
  | transport_compose {st L X1 X2 Y1 Y2 M R uX uY}
      (h1 : (L, X1, Y1, M) ∈ st.transports)
      (h2 : (M, X2, Y2, R) ∈ st.transports)
      (hX : D.nodes[uX]? = some (.cat X1 X2)) (hx1 : X1 < uX) (hx2 : X2 < uX)
      (hY : D.nodes[uY]? = some (.cat Y1 Y2)) (hy1 : Y1 < uY) (hy2 : Y2 < uY) :
      SatStep D P st { st with transports := (L, uX, uY, R) :: st.transports }
  | transport_pow {st L X Y uX uY e}
      (h : (L, X, Y, L) ∈ st.transports)
      (hX : D.nodes[uX]? = some (.pow X e)) (hx : X < uX)
      (hY : D.nodes[uY]? = some (.pow Y e)) (hy : Y < uY) :
      SatStep D P st { st with transports := (L, uX, uY, L) :: st.transports }
  | transport_to_grp {st L X Y R}
      (ht : (L, X, Y, R) ∈ st.transports)
      (hL : D.nodes[L]? = some .id) (hR : D.nodes[R]? = some .id) :
      SatStep D P st { st with groupEqs := (X, Y) :: st.groupEqs }
  | pushTransport_refl {st emptyId X} (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pushTransports := (emptyId, X, X, emptyId) :: st.pushTransports }
  | pushTransport_compose {st L X1 X2 Y1 Y2 M R uX uY}
      (h1 : (L, X1, Y1, M) ∈ st.pushTransports)
      (h2 : (M, X2, Y2, R) ∈ st.pushTransports)
      (hX : P.nodes[uX]? = some (.cat X1 X2)) (hx1 : X1 < uX) (hx2 : X2 < uX)
      (hY : P.nodes[uY]? = some (.cat Y1 Y2)) (hy1 : Y1 < uY) (hy2 : Y2 < uY) :
      SatStep D P st { st with pushTransports := (L, uX, uY, R) :: st.pushTransports }
  | pushTransport_pow {st L X Y uX uY e}
      (h : (L, X, Y, L) ∈ st.pushTransports)
      (hX : P.nodes[uX]? = some (.pow X e)) (hx : X < uX)
      (hY : P.nodes[uY]? = some (.pow Y e)) (hy : Y < uY) :
      SatStep D P st { st with pushTransports := (L, uX, uY, L) :: st.pushTransports }
  | pushTransport_conjugate_pow {st U V uUV uVU uPowUV uPowVU m}
      (hUV : P.nodes[uUV]? = some (.cat U V)) (hu1 : U < uUV) (hv1 : V < uUV)
      (hVU : P.nodes[uVU]? = some (.cat V U)) (hv2 : V < uVU) (hu2 : U < uVU)
      (hp1 : P.nodes[uPowUV]? = some (.pow uUV m)) (h1 : uUV < uPowUV)
      (hp2 : P.nodes[uPowVU]? = some (.pow uVU m)) (h2 : uVU < uPowVU) :
      SatStep D P st { st with pushTransports := (uPowUV, U, U, uPowVU) :: st.pushTransports }
  | pushApart_len {st X Y} (hne : pushLen P X ≠ pushLen P Y) :
      SatStep D P st { st with pushAparts := (X, Y) :: st.pushAparts }
  | pushApart_witness {st : SatState} {X Y idx : Nat} {b1 b2 : Bool}
      (h1 : (evalPush P X)[idx]? = some b1)
      (h2 : (evalPush P Y)[idx]? = some b2) (hne : b1 ≠ b2) :
      SatStep D P st { st with pushAparts := (X, Y) :: st.pushAparts }
  | pt_of_grp {st u v} (h : (u, v) ∈ st.groupEqs) :
      SatStep D P st { st with pointEqs := (u, v) :: st.pointEqs }
  | pt_refl {st u} :
      SatStep D P st { st with pointEqs := (u, u) :: st.pointEqs }
  | pt_symm {st u v} (h : (u, v) ∈ st.pointEqs) :
      SatStep D P st { st with pointEqs := (v, u) :: st.pointEqs }
  | pt_trans {st u v w} (h1 : (u, v) ∈ st.pointEqs) (h2 : (v, w) ∈ st.pointEqs) :
      SatStep D P st { st with pointEqs := (u, w) :: st.pointEqs }
  | pt_right_cong {st u1 u2 a b g1 g2}
      (h1 : D.nodes[u1]? = some (.cat a g1)) (ha1 : a < u1) (hg1 : g1 < u1)
      (h2 : D.nodes[u2]? = some (.cat b g2)) (hb2 : b < u2) (hg2 : g2 < u2)
      (hpt : (a, b) ∈ st.pointEqs) (hgeq : (g1, g2) ∈ st.groupEqs) :
      SatStep D P st { st with pointEqs := (u1, u2) :: st.pointEqs }
  | pt_singleton_bbox {st u v B1 B2}
      (h1 : (u, B1) ∈ st.bboxes) (h2 : (v, B2) ∈ st.bboxes)
      (hs1 : B1.lo = B1.hi) (hs2 : B2.lo = B2.hi) (heq : B1.lo = B2.lo) :
      SatStep D P st { st with pointEqs := (u, v) :: st.pointEqs }
  | pt_of_piece_pushEq {st u v popU popV s pushU pushV emptyId}
      (hpu : PieceFact.mk u false 0 popU s pushU ∈ st.pieces)
      (hpv : PieceFact.mk v false 0 popV s pushV ∈ st.pieces)
      (hpopU : stripOnes (evalPush P popU) = [])
      (hpopV : stripOnes (evalPush P popV) = [])
      (he : P.nodes[emptyId]? = some .empty)
      (hpt : (emptyId, pushU, pushV, emptyId) ∈ st.pushTransports) :
      SatStep D P st { st with pointEqs := (u, v) :: st.pointEqs }

  -- === PILLAR 3: Causal DPDA Piecewise Transitions over PushDAG ===
  | piece_id {st u dirRev s emptyId}
      (hu : D.nodes[u]? = some .id) (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, dirRev, s, emptyId, s, emptyId⟩ :: st.pieces }
  | piece_bshift_fwd_lt {st u m s emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 false)) (hlt : s < m)
      (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, s, emptyId, s, emptyId⟩ :: st.pieces }
  | piece_bshift_fwd_eq_false {st u m litF emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 false))
      (hlf : P.nodes[litF]? = some (.lit [false])) (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, m, litF, m, emptyId⟩ :: st.pieces }
  | piece_bshift_fwd_eq_true {st u m litT emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 false))
      (hlt : P.nodes[litT]? = some (.lit [true])) (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, m, litT, m + 1, emptyId⟩ :: st.pieces }
  | piece_bshift_fwd_gt {st u m s emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 false)) (hgt : m < s)
      (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, s, emptyId, s + 1, emptyId⟩ :: st.pieces }
  | piece_bshift_bwd_lt {st u m s emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 true)) (hlt : s < m)
      (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, s, emptyId, s, emptyId⟩ :: st.pieces }
  | piece_bshift_bwd_eq {st u m emptyId litF}
      (hu : D.nodes[u]? = some (.bshift m 1 true))
      (he : P.nodes[emptyId]? = some .empty) (hlf : P.nodes[litF]? = some (.lit [false])) :
      SatStep D P st { st with pieces := ⟨u, false, m, emptyId, m, litF⟩ :: st.pieces }
  | piece_bshift_bwd_succ {st u m emptyId litT}
      (hu : D.nodes[u]? = some (.bshift m 1 true))
      (he : P.nodes[emptyId]? = some .empty) (hlt : P.nodes[litT]? = some (.lit [true])) :
      SatStep D P st { st with pieces := ⟨u, false, m + 1, emptyId, m, litT⟩ :: st.pieces }
  | piece_bshift_bwd_gt {st u m s emptyId}
      (hu : D.nodes[u]? = some (.bshift m 1 true)) (hgt : m + 1 < s)
      (he : P.nodes[emptyId]? = some .empty) :
      SatStep D P st { st with pieces := ⟨u, false, s, emptyId, s - 1, emptyId⟩ :: st.pieces }
  | piece_cat_absorb_right {st u a b s0 pop1 s1 push1 pop2 s2 push2 rem pushTot emptyId}
      (hu : D.nodes[u]? = some (.cat a b)) (ha : a < u) (hb : b < u)
      (h1 : PieceFact.mk a false s0 pop1 s1 push1 ∈ st.pieces)
      (h2 : PieceFact.mk b false s1 pop2 s2 push2 ∈ st.pieces)
      (he : P.nodes[emptyId]? = some .empty)
      (hmatch : (emptyId, push1, pop2, rem) ∈ st.pushTransports)
      (hcat : P.nodes[pushTot]? = some (.cat push2 rem)) (hlc : push2 < pushTot) (hrc : rem < pushTot) :
      SatStep D P st { st with pieces := ⟨u, false, s0, pop1, s2, pushTot⟩ :: st.pieces }
  | piece_cat_absorb_left {st u a b s0 pop1 s1 push1 pop2 s2 push2 need popTot emptyId}
      (hu : D.nodes[u]? = some (.cat a b)) (ha : a < u) (hb : b < u)
      (h1 : PieceFact.mk a false s0 pop1 s1 push1 ∈ st.pieces)
      (h2 : PieceFact.mk b false s1 pop2 s2 push2 ∈ st.pieces)
      (he : P.nodes[emptyId]? = some .empty)
      (hmatch : (emptyId, pop2, push1, need) ∈ st.pushTransports)
      (hcat : P.nodes[popTot]? = some (.cat pop1 need)) (hlc : pop1 < popTot) (hrc : need < popTot) :
      SatStep D P st { st with pieces := ⟨u, false, s0, popTot, s2, push2⟩ :: st.pieces }
  | piece_rev {st u c dirRev sIn popId sOut pushId}
      (hu : D.nodes[u]? = some (.rev c)) (hc : c < u)
      (h1 : PieceFact.mk c (!dirRev) sIn popId sOut pushId ∈ st.pieces) :
      SatStep D P st { st with pieces := ⟨u, dirRev, sIn, popId, sOut, pushId⟩ :: st.pieces }
  | piece_invert {st r dirRev sIn popId sOut pushId}
      (h1 : PieceFact.mk r dirRev sIn popId sOut pushId ∈ st.pieces) :
      SatStep D P st { st with pieces := ⟨r, !dirRev, sOut, pushId, sIn, popId⟩ :: st.pieces }
  | piece_lift_above {st u c d dirRev sIn popId sOut pushId}
      (hu : D.nodes[u]? = some (.lift c d)) (hc : c < u)
      (h1 : PieceFact.mk c dirRev sIn popId sOut pushId ∈ st.pieces) :
      SatStep D P st { st with pieces := ⟨u, dirRev, sIn + d, popId, sOut + d, pushId⟩ :: st.pieces }
  | piece_pow_orbit {st u b e s emptyId pushB pushPow}
      (hu : D.nodes[u]? = some (.pow b e)) (hb : b < u)
      (he : P.nodes[emptyId]? = some .empty)
      (h1 : PieceFact.mk b false s emptyId s pushB ∈ st.pieces)
      (hpow : P.nodes[pushPow]? = some (.pow pushB e)) (hpb : pushB < pushPow) :
      SatStep D P st { st with pieces := ⟨u, false, s, emptyId, s, pushPow⟩ :: st.pieces }

/-- Reflexive-transitive closure of `SatStep`. -/
inductive SatSteps (D : SatDAG) (P : PushDAG) : SatState → SatState → Prop where
  | refl (st : SatState) : SatSteps D P st st
  | tail {s1 s2 s3 : SatState} (h12 : SatSteps D P s1 s2) (h23 : SatStep D P s2 s3) :
      SatSteps D P s1 s3

/-- Helper: `Transport(L, X, Y, L)` iterated `e` times on `CanonPoint`. -/
theorem transport_pow_sem {D : SatDAG} {L X Y : Nat}
    (h : TransportSem D L X Y L) :
    ∀ e p, iter (act D X) e (act D L p) = act D L (iter (act D Y) e p)
  | 0, _ => rfl
  | e + 1, p => by
    change iter (act D X) e (act D X (act D L p)) =
      act D L (iter (act D Y) e (act D Y p))
    rw [h p]
    exact transport_pow_sem h e (act D Y p)

/-- Helper: laminar `Piece` orbit jump iterated `e` times (`LOCAL_TRANSPORT_POW`). -/
theorem piece_pow_orbit_sem {D : SatDAG} {P : PushDAG} {b s pushB : Nat}
    (hstep : ∀ tail, act D b (mkCanon s tail) = mkCanon s (evalPush P pushB ++ tail)) :
    ∀ e tail, iter (act D b) e (mkCanon s tail) =
      mkCanon s (repeatList (evalPush P pushB) e ++ tail)
  | 0, _ => rfl
  | e + 1, tail => by
    change iter (act D b) e (act D b (mkCanon s tail)) =
      mkCanon s ((evalPush P pushB ++ repeatList (evalPush P pushB) e) ++ tail)
    rw [hstep tail, piece_pow_orbit_sem hstep e (evalPush P pushB ++ tail)]
    have hcomm : repeatList (evalPush P pushB) e ++ evalPush P pushB =
        evalPush P pushB ++ repeatList (evalPush P pushB) e := by
      have h1 := repeatList_add (evalPush P pushB) e 1
      have h2 := repeatList_add (evalPush P pushB) 1 e
      have hadd : e + 1 = 1 + e := by omega
      rw [hadd] at h1
      have heq := h1.symm.trans h2
      simpa [repeatList] using heq
    rw [← List.append_assoc, hcomm, List.append_assoc]

/-- Helper: every single `SatStep` across all 3 pillars preserves `SatState.Sound`. -/
theorem satStep_preserves_sound {D : SatDAG} {P : PushDAG} {st st' : SatState}
    (hs : st.Sound D P) (hstep : SatStep D P st st') : st'.Sound D P := by
  cases hstep with
  | bbox_id h =>
    refine { hs with bbox_sound := ?_ }
    intro u B hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hB; subst hu hB
      rw [act_id h]
      exact ⟨cpLe_refl p0, cpLe_refl p0⟩
    · exact hs.bbox_sound u B htail
  | bbox_step h hl hr hB =>
    refine { hs with bbox_sound := ?_ }
    intro u' B' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hB'; subst hu hB'
      rw [act_cat h hl hr, mem_actBox_iff]
      exact hs.bbox_sound _ _ hB
    · exact hs.bbox_sound u' B' htail
  | bbox_weaken hB hsub =>
    refine { hs with bbox_sound := ?_ }
    intro u' B' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hB'; subst hu hB'
      exact bbox_sub_mem hsub (hs.bbox_sound _ _ hB)
    · exact hs.bbox_sound u' B' htail
  | apart_bbox h1 h2 hdisj =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      exact bbox_disjoint_ne hdisj (hs.bbox_sound _ _ h1) (hs.bbox_sound _ _ h2)
    · exact hs.apart_sound u' v' htail
  | apart_symm h =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      exact Ne.symm (hs.apart_sound _ _ h)
    · exact hs.apart_sound u' v' htail
  | apart_ext h1 ha1 hg1 h2 hb2 hg2 hap hgeq =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      intro heqAct
      rw [act_cat h1 ha1 hg1, act_cat h2 hb2 hg2, ← hs.groupEq_sound _ _ hgeq] at heqAct
      exact hs.apart_sound _ _ hap (act_injective D _ heqAct)
    · exact hs.apart_sound u' v' htail
  | apart_loop_bbox hrv hv hw huw hrvw hB hnot =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv'; subst hu hv'
      intro heqAct
      apply hnot
      have hmemW := hs.bbox_sound _ _ hB
      rw [act_cat hw huw hrvw, heqAct, act_rev_right hrv hv] at hmemW
      exact hmemW
    · exact hs.apart_sound u' v' htail
  | apart_piece_slot hpu hpv hpopU hpopV hne =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      have hsu := hs.piece_sound _ hpu []
      have hsv := hs.piece_sound _ hpv []
      simp only [List.append_nil] at hsu hsv
      have hpU : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopU
      have hpV : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopV
      rw [hpU] at hsu; rw [hpV] at hsv
      change act D _ p0 = _ at hsu
      change act D _ p0 = _ at hsv
      intro heqAct
      rw [hsu, hsv] at heqAct
      exact hne (congrArg CanonPoint.slot heqAct)
    · exact hs.apart_sound u' v' htail
  | apart_piece_push hpu hpv hpopU hpopV hcanU hcanV hap =>
    refine { hs with apart_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      have hsu := hs.piece_sound _ hpu []
      have hsv := hs.piece_sound _ hpv []
      simp only [List.append_nil] at hsu hsv
      have hpU : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopU
      have hpV : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopV
      rw [hpU] at hsu; rw [hpV] at hsv
      change act D _ p0 = _ at hsu
      change act D _ p0 = _ at hsv
      intro heqAct
      rw [hsu, hsv] at heqAct
      have hstk := congrArg CanonPoint.stk heqAct
      simp only [mkCanon, hcanU, hcanV] at hstk
      exact hs.pushApart_sound _ _ hap hstk
    · exact hs.apart_sound u' v' htail
  | grp_refl =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv; intro p; rfl
    · exact hs.groupEq_sound u' v' htail
  | grp_symm h =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv; intro p; exact (hs.groupEq_sound _ _ h p).symm
    · exact hs.groupEq_sound u' v' htail
  | grp_trans h1 h2 =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      intro p; exact (hs.groupEq_sound _ _ h1 p).trans (hs.groupEq_sound _ _ h2 p)
    · exact hs.groupEq_sound u' v' htail
  | grp_cat_cong h1 ha1 hb1 h2 ha2 hb2 ha hb =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      intro p
      rw [act_cat h1 ha1 hb1, act_cat h2 ha2 hb2, hs.groupEq_sound _ _ ha p, hs.groupEq_sound _ _ hb]
    · exact hs.groupEq_sound u' v' htail
  | grp_rev_inv_right hrc hc hu hl hr hid =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu' hv'; subst hu' hv'
      intro p
      rw [act_cat hu hl hr, act_rev_right hrc hc, act_id hid]
    · exact hs.groupEq_sound u' v' htail
  | grp_power_add h1 hb1 h2 hb2 hcat hl hr hsum hbs =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      exact act_pow_add h1 hb1 h2 hb2 hcat hl hr hsum hbs
    · exact hs.groupEq_sound u' v' htail
  | grp_thompson_shift hAB hl1 hr1 hLift hcL hBA hl2 hr2 hFixA hPresA hShB =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      exact thompson_shift_sem hAB hl1 hr1 hLift hcL hBA hl2 hr2 hFixA hPresA hShB
    · exact hs.groupEq_sound u' v' htail
  | transport_intro h1 hl1 hx1 h2 hy2 hr2 hgeq =>
    refine { hs with transport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      intro p
      have := hs.groupEq_sound _ _ hgeq p
      rw [act_cat h1 hl1 hx1, act_cat h2 hy2 hr2] at this
      exact this
    · exact hs.transport_sound L' X' Y' R' htail
  | transport_compose h1 h2 hX hx1 hx2 hY hy1 hy2 =>
    refine { hs with transport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      intro p
      rw [act_cat hX hx1 hx2, act_cat hY hy1 hy2,
          hs.transport_sound _ _ _ _ h1 p, hs.transport_sound _ _ _ _ h2]
    · exact hs.transport_sound L' X' Y' R' htail
  | transport_pow h hX hx hY hy =>
    refine { hs with transport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      intro p
      rw [act_pow hX hx, act_pow hY hy]
      exact transport_pow_sem (hs.transport_sound _ _ _ _ h) _ p
    · exact hs.transport_sound L' X' Y' R' htail
  | transport_to_grp ht hL hR =>
    refine { hs with groupEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      intro p
      have := hs.transport_sound _ _ _ _ ht p
      rw [act_id hL, act_id hR] at this
      exact this
    · exact hs.groupEq_sound u' v' htail
  | pushTransport_refl he =>
    refine { hs with pushTransport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      simp [PushTransportSem, evalPush_empty he]
    · exact hs.pushTransport_sound L' X' Y' R' htail
  | pushTransport_compose h1 h2 hX hx1 hx2 hY hy1 hy2 =>
    refine { hs with pushTransport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact pushTransport_compose_sem
        (hs.pushTransport_sound _ _ _ _ h1)
        (hs.pushTransport_sound _ _ _ _ h2)
        (evalPush_cat hX hx1 hx2) (evalPush_cat hY hy1 hy2)
    · exact hs.pushTransport_sound L' X' Y' R' htail
  | pushTransport_pow h hX hx hY hy =>
    refine { hs with pushTransport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact pushTransport_pow_sem _
        (hs.pushTransport_sound _ _ _ _ h)
        (evalPush_pow hX hx) (evalPush_pow hY hy)
    · exact hs.pushTransport_sound L' X' Y' R' htail
  | pushTransport_conjugate_pow hUV hu1 hv1 hVU hv2 hu2 hp1 h1 hp2 h2 =>
    refine { hs with pushTransport_sound := ?_ }
    intro L' X' Y' R' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      unfold PushTransportSem
      rw [evalPush_pow hp1 h1, evalPush_pow hp2 h2, evalPush_cat hUV hu1 hv1, evalPush_cat hVU hv2 hu2]
      exact repeatList_conjugate _ _ _
    · exact hs.pushTransport_sound L' X' Y' R' htail
  | pushApart_len hne =>
    refine { hs with pushApart_sound := ?_ }
    intro X' Y' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hX hY; subst hX hY
      exact pushApart_of_len_ne hne
    · exact hs.pushApart_sound X' Y' htail
  | pushApart_witness h1 h2 hne =>
    refine { hs with pushApart_sound := ?_ }
    intro X' Y' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hX hY; subst hX hY
      exact pushApart_of_bit_witness h1 h2 hne
    · exact hs.pushApart_sound X' Y' htail
  | pt_of_grp h =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv; exact hs.groupEq_sound _ _ h p0
    · exact hs.pointEq_sound u' v' htail
  | pt_refl =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv; rfl
    · exact hs.pointEq_sound u' v' htail
  | pt_symm h =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv; exact (hs.pointEq_sound _ _ h).symm
    · exact hs.pointEq_sound u' v' htail
  | pt_trans h1 h2 =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      exact (hs.pointEq_sound _ _ h1).trans (hs.pointEq_sound _ _ h2)
    · exact hs.pointEq_sound u' v' htail
  | pt_right_cong h1 ha1 hg1 h2 hb2 hg2 hpt hgeq =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      rw [act_cat h1 ha1 hg1, act_cat h2 hb2 hg2, hs.pointEq_sound _ _ hpt, hs.groupEq_sound _ _ hgeq]
    · exact hs.pointEq_sound u' v' htail
  | pt_singleton_bbox h1 h2 hs1 hs2 heq =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with hcons | htail
    · injection hcons with hu hv; subst hu hv
      rw [bbox_singleton_eq (hs.bbox_sound _ _ h1) hs1,
          bbox_singleton_eq (hs.bbox_sound _ _ h2) hs2, heq]
    · exact hs.pointEq_sound u' v' htail
  | pt_of_piece_pushEq hpu hpv hpopU hpopV he hpt =>
    refine { hs with pointEq_sound := ?_ }
    intro u' v' hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hu hv; subst hu hv
      have hsu := hs.piece_sound _ hpu []
      have hsv := hs.piece_sound _ hpv []
      simp only [List.append_nil] at hsu hsv
      have hpU : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopU
      have hpV : mkCanon 0 (evalPush P _) = p0 := CanonPoint.ext rfl hpopV
      rw [hpU] at hsu; rw [hpV] at hsv
      change act D _ p0 = _ at hsu
      change act D _ p0 = _ at hsv
      have hpeq := hs.pushTransport_sound _ _ _ _ hpt
      unfold PushTransportSem at hpeq
      rw [evalPush_empty he, List.nil_append, List.append_nil] at hpeq
      rw [hsu, hsv, hpeq]
    · exact hs.pointEq_sound u' v' htail
  | piece_id hu he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]; simp [hu, evalPush_empty he]
    · exact hs.piece_sound pf htail
  | piece_bshift_fwd_lt hu hlt he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_empty he, evalBShift, iter, evalStepFwd_mkCanon_lt hlt]
    · exact hs.piece_sound pf htail
  | piece_bshift_fwd_eq_false hu hlf he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_lit hlf, evalPush_empty he, evalBShift, iter,
            evalStepFwd_mkCanon_eq_false]
    · exact hs.piece_sound pf htail
  | piece_bshift_fwd_eq_true hu hlt he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_lit hlt, evalPush_empty he, evalBShift, iter,
            evalStepFwd_mkCanon_eq_true]
    · exact hs.piece_sound pf htail
  | piece_bshift_fwd_gt hu hgt he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_empty he, evalBShift, iter, evalStepFwd_mkCanon_gt hgt]
    · exact hs.piece_sound pf htail
  | piece_bshift_bwd_lt hu hlt he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_empty he, evalBShift, iter, evalStepBwd_mkCanon_lt hlt]
    · exact hs.piece_sound pf htail
  | piece_bshift_bwd_eq hu he hlf =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_lit hlf, evalPush_empty he, evalBShift, iter,
            evalStepBwd_mkCanon_eq]
    · exact hs.piece_sound pf htail
  | piece_bshift_bwd_succ hu he hlt =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_lit hlt, evalPush_empty he, evalBShift, iter,
            evalStepBwd_mkCanon_succ]
    · exact hs.piece_sound pf htail
  | piece_bshift_bwd_gt hu hgt he =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail; rw [evalDagDir]
      simp [hu, evalPush_empty he, evalBShift, iter, evalStepBwd_mkCanon_gt hgt]
    · exact hs.piece_sound pf htail
  | @piece_cat_absorb_right _ _ _ _ _ _ _ _ _ _ rem _ _ hu ha hb h1 h2 he hmatch hcat hlc hrc =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      change act D _ _ = _
      rw [act_cat hu ha hb]
      have hp1 := hs.piece_sound _ h1 tail
      change act D _ _ = _ at hp1
      rw [hp1]
      have hm := hs.pushTransport_sound _ _ _ _ hmatch
      unfold PushTransportSem at hm
      rw [evalPush_empty he, List.nil_append] at hm
      rw [hm, List.append_assoc]
      have hp2 := hs.piece_sound _ h2 (evalPush P rem ++ tail)
      change act D _ _ = _ at hp2
      rw [hp2, evalPush_cat hcat hlc hrc, List.append_assoc]
    · exact hs.piece_sound pf htail
  | @piece_cat_absorb_left _ _ _ _ _ _ _ _ _ _ need _ _ hu ha hb h1 h2 he hmatch hcat hlc hrc =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      change act D _ _ = _
      rw [act_cat hu ha hb, evalPush_cat hcat hlc hrc, List.append_assoc]
      have hp1 := hs.piece_sound _ h1 (evalPush P need ++ tail)
      change act D _ _ = _ at hp1
      rw [hp1]
      have hm := hs.pushTransport_sound _ _ _ _ hmatch
      unfold PushTransportSem at hm
      rw [evalPush_empty he, List.nil_append] at hm
      rw [← List.append_assoc, ← hm]
      exact hs.piece_sound _ h2 tail
    · exact hs.piece_sound pf htail
  | piece_rev hu hc h1 =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      rw [evalDagDir]
      simp only [hu, hc, ↓reduceDIte]
      exact hs.piece_sound _ h1 tail
    · exact hs.piece_sound pf htail
  | @piece_invert r dirRev sIn popId _ _ h1 =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      have hp := hs.piece_sound _ h1 tail
      have hinv := evalDagDir_inv D r dirRev (mkCanon sIn (evalPush P popId ++ tail))
      dsimp only at hp
      rw [hp] at hinv
      exact hinv
    · exact hs.piece_sound pf htail
  | @piece_lift_above _ c d dirRev sIn popId _ _ hu hc h1 =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      rw [evalDagDir]
      simp only [hu, hc, ↓reduceDIte]
      have hnot : ¬ (mkCanon (sIn + d) (evalPush P popId ++ tail)).slot < d := by
        simp [mkCanon]
      simp only [hnot, ↓reduceIte]
      have hsub : (mkCanon (sIn + d) (evalPush P popId ++ tail)).slot - d = sIn := by
        simp [mkCanon]
      have hpt : (⟨(mkCanon (sIn + d) (evalPush P popId ++ tail)).slot - d,
          (mkCanon (sIn + d) (evalPush P popId ++ tail)).stk,
          (mkCanon (sIn + d) (evalPush P popId ++ tail)).canon⟩ : CanonPoint) =
          mkCanon sIn (evalPush P popId ++ tail) := CanonPoint.ext hsub rfl
      have hsubres := hs.piece_sound _ h1 tail
      dsimp only at hsubres
      rw [hpt, hsubres]
      rfl
    · exact hs.piece_sound pf htail
  | @piece_pow_orbit _ b _ s _ pushB _ hu hb he h1 hpow hpb =>
    refine { hs with piece_sound := ?_ }
    intro pf hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · intro tail
      change act D _ _ = _
      rw [act_pow hu hb, evalPush_empty he, List.nil_append, evalPush_pow hpow hpb]
      have hbase : ∀ t, act D b (mkCanon s t) = mkCanon s (evalPush P pushB ++ t) := by
        intro t
        have hp := hs.piece_sound _ h1 t
        dsimp only at hp
        rw [evalPush_empty he, List.nil_append] at hp
        exact hp
      exact piece_pow_orbit_sem hbase _ tail
    · exact hs.piece_sound pf htail

theorem satSteps_preserves_sound {D : SatDAG} {P : PushDAG} {st0 st : SatState}
    (h0 : st0.Sound D P) (hsteps : SatSteps D P st0 st) : st.Sound D P := by
  induction hsteps with
  | refl => exact h0
  | tail _ hstep ih => exact satStep_preserves_sound ih hstep

theorem list_mem_of_contains {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => simp [List.contains, List.elem] at h
  | cons y ys ih =>
    simp only [List.contains, List.elem] at h
    split at h
    · rename_i heq
      have hxy : x = y := eq_of_beq heq
      subst hxy
      exact List.Mem.head ys
    · exact List.Mem.tail y (ih h)

/-- Deterministic three-valued collision readout from saturated `SatState`. -/
def querySat (st : SatState) (u v : Nat) : Verdict :=
  if u = v || st.pointEqs.contains (u, v) || st.pointEqs.contains (v, u) then
    .decided true
  else if st.aparts.contains (u, v) || st.aparts.contains (v, u) then
    .decided false
  else
    .undecided

/-- **MAIN THEOREM 1 (`polysat_sound`)**:
    Zero false positives AND zero false negatives across all three pillars of `PolySatBK`:
    every `Decided true` implies exact semantic `ANN`, and every `Decided false` implies
    exact semantic `COMM`. -/
theorem polysat_sound {D : SatDAG} {P : PushDAG} {st0 st : SatState}
    (h0 : st0.Sound D P) (hsteps : SatSteps D P st0 st) {u v : Nat} :
    (querySat st u v = .decided true → SemANN D u v p0) ∧
    (querySat st u v = .decided false → SemCOMM D u v p0) := by
  have hs := satSteps_preserves_sound h0 hsteps
  unfold querySat
  by_cases hEq : (u = v || st.pointEqs.contains (u, v) || st.pointEqs.contains (v, u)) = true
  · simp only [hEq, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro _
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hEq
      rcases hEq with (rfl | huv) | hvu
      · rfl
      · exact hs.pointEq_sound u v (list_mem_of_contains huv)
      · exact (hs.pointEq_sound v u (list_mem_of_contains hvu)).symm
    · intro hc; cases hc
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    by_cases hAp : (st.aparts.contains (u, v) || st.aparts.contains (v, u)) = true
    · simp only [hAp, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro hc; cases hc
      · intro _
        simp only [Bool.or_eq_true] at hAp
        rcases hAp with huv | hvu
        · exact hs.apart_sound u v (list_mem_of_contains huv)
        · exact Ne.symm (hs.apart_sound v u (list_mem_of_contains hvu))
    · simp only [hAp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩

/-- Mutual exclusion corollary: Pillar 1 (`Apart`) and Pillar 2 (`PointEq`) can NEVER contradict. -/
theorem polysat_no_contradiction {D : SatDAG} {P : PushDAG} {st0 st : SatState}
    (h0 : st0.Sound D P) (hsteps : SatSteps D P st0 st) {u v : Nat}
    (heq : (u, v) ∈ st.pointEqs) (hap : (u, v) ∈ st.aparts) : False := by
  have hs := satSteps_preserves_sound h0 hsteps
  exact hs.apart_sound u v hap (hs.pointEq_sound u v heq)

/-! ### 1.5 Operational Deterministic Worklist & Conditional `PolyRAM` Theorem -/

/-- Monotone deterministic saturation worklist configuration for a trace of size `N = n + u`. -/
structure SatWorkState where
  queriesDone : Nat
  piecesAdded : Nat
  overlapsAdded : Nat
  ramOps : Nat
  sat : SatState
  deriving Repr

/-- Explicit per-action deterministic RAM cost constants (zero randomness, zero bit unfolding). -/
structure SatRamModel where
  kQuery : Nat     -- O(1) Pillar 1/2 readout & query dispatch cost
  kPiecePerN : Nat -- Deterministic piece matching/indexing cost per DAG scale N
  kOverlapPerN : Nat -- Deterministic PushTransport congruence propagation cost per DAG scale N
  deriving Repr

/-- Operational deterministic saturation worklist step (monotone in tables/queries, exact RAM cost). -/
inductive SatWorkStep (D : SatDAG) (P : PushDAG) (N : Nat) (M : SatRamModel) :
    SatWorkState → SatWorkState → Prop where
  | resolveQuery {w : SatWorkState} {cost : Nat} (hcost : cost ≤ M.kQuery) :
      SatWorkStep D P N M w
        { w with queriesDone := w.queriesDone + 1, ramOps := w.ramOps + cost }
  | derivePiece {w : SatWorkState} {sat' : SatState} {cost : Nat}
      (hstep : SatStep D P w.sat sat') (hcost : cost ≤ M.kPiecePerN * N) :
      SatWorkStep D P N M w
        { w with piecesAdded := w.piecesAdded + 1, ramOps := w.ramOps + cost, sat := sat' }
  | deriveOverlap {w : SatWorkState} {sat' : SatState} {cost : Nat}
      (hstep : SatStep D P w.sat sat') (hcost : cost ≤ M.kOverlapPerN * N) :
      SatWorkStep D P N M w
        { w with overlapsAdded := w.overlapsAdded + 1, ramOps := w.ramOps + cost, sat := sat' }

inductive SatWorkTrace (D : SatDAG) (P : PushDAG) (N : Nat) (M : SatRamModel) :
    SatWorkState → SatWorkState → Prop where
  | refl (w : SatWorkState) : SatWorkTrace D P N M w w
  | tail {w1 w2 w3 : SatWorkState}
      (h12 : SatWorkTrace D P N M w1 w2) (h23 : SatWorkStep D P N M w2 w3) :
      SatWorkTrace D P N M w1 w3

theorem satWorkTrace_satSteps {D : SatDAG} {P : PushDAG} {N : Nat} {M : SatRamModel}
    {w0 wf : SatWorkState} (htr : SatWorkTrace D P N M w0 wf) :
    SatSteps D P w0.sat wf.sat := by
  induction htr with
  | refl => exact .refl _
  | tail _ hstep ih =>
    cases hstep with
    | resolveQuery _ => exact ih
    | derivePiece hs _ => exact .tail ih hs
    | deriveOverlap hs _ => exact .tail ih hs

theorem satWorkTrace_ramOps_le {D : SatDAG} {P : PushDAG} {N : Nat} {M : SatRamModel}
    {w0 wf : SatWorkState}
    (hinit : w0.queriesDone = 0 ∧ w0.piecesAdded = 0 ∧ w0.overlapsAdded = 0 ∧ w0.ramOps = 0)
    (htr : SatWorkTrace D P N M w0 wf) :
    wf.ramOps ≤
      M.kQuery * wf.queriesDone +
      M.kPiecePerN * N * wf.piecesAdded +
      M.kOverlapPerN * N * wf.overlapsAdded := by
  induction htr with
  | refl =>
    rcases hinit with ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4]
  | @tail w _ _ hstep ih =>
    cases hstep with
    | resolveQuery hcost =>
      have hmul : M.kQuery * (w.queriesDone + 1) = M.kQuery * w.queriesDone + M.kQuery :=
        Nat.mul_succ M.kQuery w.queriesDone
      dsimp only
      rw [hmul]
      omega
    | derivePiece _ hcost =>
      have hmul : M.kPiecePerN * N * (w.piecesAdded + 1) =
          M.kPiecePerN * N * w.piecesAdded + M.kPiecePerN * N :=
        Nat.mul_succ (M.kPiecePerN * N) w.piecesAdded
      dsimp only
      rw [hmul]
      omega
    | deriveOverlap _ hcost =>
      have hmul : M.kOverlapPerN * N * (w.overlapsAdded + 1) =
          M.kOverlapPerN * N * w.overlapsAdded + M.kOverlapPerN * N :=
        Nat.mul_succ (M.kOverlapPerN * N) w.overlapsAdded
      dsimp only
      rw [hmul]
      omega

theorem nat_pow_le_pow_right {N a b : Nat} (hN : 1 ≤ N) (hab : a ≤ b) : N ^ a ≤ N ^ b := by
  have hdiff : b = a + (b - a) := by omega
  rw [hdiff, Nat.pow_add]
  have hpos : 1 ≤ N ^ (b - a) := Nat.one_le_pow _ _ hN
  calc N ^ a = N ^ a * 1 := (Nat.mul_one _).symm
    _ ≤ N ^ a * N ^ (b - a) := Nat.mul_le_mul_left _ hpos

theorem nat_le_pow_succ {N e : Nat} (hN : 1 ≤ N) : N ≤ N ^ (e + 1) := by
  calc N = N ^ 1 := (Nat.pow_one N).symm
    _ ≤ N ^ (e + 1) := nat_pow_le_pow_right hN (by omega)

/-- **MAIN THEOREM 2 (`polysat_conditional_polyram`)**:
    Given a finite reduction trace of size `N = n + u ≥ 1` whose causal piece count satisfies
    `B_total ≤ c1 * N ^ a` and whose `PushTransport` overlap state count satisfies
    `|OverlapStates| ≤ c2 * N ^ b`, any complete deterministic saturation run deciding all
    `numQueries ≤ N` collisions:
    1. Terminates in explicit constructive polynomial RAM time
       `wf.ramOps ≤ (M.kQuery + M.kPiecePerN * c1 + M.kOverlapPerN * c2) * N ^ (max a b + 1)`
       (strictly $O(N^{\max(a, b) + 1})$!), AND
    2. Decides EVERY collision `(u, v) ∈ queries` with 100% soundness (0 FP, 0 FN). -/
theorem polysat_conditional_polyram
    {D : SatDAG} {P : PushDAG} {M : SatRamModel}
    {n u c1 c2 a b : Nat} {queries : List (Nat × Nat)}
    {w0 wf : SatWorkState}
    (hN : 1 ≤ n + u)
    (hinit : w0.queriesDone = 0 ∧ w0.piecesAdded = 0 ∧ w0.overlapsAdded = 0 ∧ w0.ramOps = 0)
    (h0 : w0.sat.Sound D P)
    (htr : SatWorkTrace D P (n + u) M w0 wf)
    (hQ : wf.queriesDone ≤ n + u)
    (hB : wf.piecesAdded ≤ c1 * (n + u) ^ a)
    (hO : wf.overlapsAdded ≤ c2 * (n + u) ^ b)
    (hComplete : ∀ q ∈ queries, querySat wf.sat q.1 q.2 ≠ .undecided) :
    wf.ramOps ≤ (M.kQuery + M.kPiecePerN * c1 + M.kOverlapPerN * c2) * (n + u) ^ (max a b + 1) ∧
    (∀ q ∈ queries,
      ∃ isAnn : Bool, querySat wf.sat q.1 q.2 = .decided isAnn ∧
        (isAnn = true ↔ SemANN D q.1 q.2 p0)) := by
  let N := n + u
  have hram : wf.ramOps ≤
      M.kQuery * wf.queriesDone +
      M.kPiecePerN * N * wf.piecesAdded +
      M.kOverlapPerN * N * wf.overlapsAdded := satWorkTrace_ramOps_le hinit htr
  have h1 : N ≤ N ^ (max a b + 1) := nat_le_pow_succ hN
  have ha : N ^ a ≤ N ^ max a b := nat_pow_le_pow_right hN (Nat.le_max_left a b)
  have hb : N ^ b ≤ N ^ max a b := nat_pow_le_pow_right hN (Nat.le_max_right a b)
  have hNpow : N * N ^ max a b = N ^ (max a b + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hTerm1 : M.kQuery * wf.queriesDone ≤ M.kQuery * N ^ (max a b + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hQ h1)
  have hTerm2 : M.kPiecePerN * N * wf.piecesAdded ≤ M.kPiecePerN * c1 * N ^ (max a b + 1) := by
    calc M.kPiecePerN * N * wf.piecesAdded
        ≤ M.kPiecePerN * N * (c1 * N ^ a) := Nat.mul_le_mul_left _ hB
      _ ≤ M.kPiecePerN * N * (c1 * N ^ max a b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
      _ = M.kPiecePerN * c1 * (N * N ^ max a b) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm N c1, ← Nat.mul_assoc]
      _ = M.kPiecePerN * c1 * N ^ (max a b + 1) := by rw [hNpow]
  have hTerm3 : M.kOverlapPerN * N * wf.overlapsAdded ≤ M.kOverlapPerN * c2 * N ^ (max a b + 1) := by
    calc M.kOverlapPerN * N * wf.overlapsAdded
        ≤ M.kOverlapPerN * N * (c2 * N ^ b) := Nat.mul_le_mul_left _ hO
      _ ≤ M.kOverlapPerN * N * (c2 * N ^ max a b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = M.kOverlapPerN * c2 * (N * N ^ max a b) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm N c2, ← Nat.mul_assoc]
      _ = M.kOverlapPerN * c2 * N ^ (max a b + 1) := by rw [hNpow]
  have hPoly : wf.ramOps ≤ (M.kQuery + M.kPiecePerN * c1 + M.kOverlapPerN * c2) * N ^ (max a b + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.le_trans hram (Nat.add_le_add (Nat.add_le_add hTerm1 hTerm2) hTerm3)
  refine ⟨hPoly, ?_⟩
  intro q hq
  have hsteps := satWorkTrace_satSteps htr
  have hne := hComplete q hq
  cases hres : querySat wf.sat q.1 q.2 with
  | undecided => exact absurd hres hne
  | decided isAnn =>
    refine ⟨isAnn, rfl, ?_⟩
    have hsound := polysat_sound h0 hsteps (u := q.1) (v := q.2)
    cases isAnn with
    | true =>
      exact ⟨fun _ => hsound.1 hres, fun _ => rfl⟩
    | false =>
      exact ⟨(fun hc => by cases hc), (fun hAnn => absurd hAnn (hsound.2 hres))⟩

/-! ============================================================================
    PART 2 — Mechanizing Track 22A's Exact `allLAPP` vs `allAPP`
             Polarity-Inversion & Monotonicity Theorem
    ============================================================================ -/

/-! ### 2.1 Pure-$F^+$ Algebraic Rope Expressions & Concrete Disjoint Branch Maps -/

/-- Algebraic 5-kind Pure-$F^+$ rope expression (`id | bshift | cat | rev | lift`). -/
inductive RopeExpr where
  | id
  | bshift (m k : Nat) (towardsB : Bool)
  | cat (l r : RopeExpr)
  | rev (c : RopeExpr)
  | lift (c : RopeExpr) (d : Nat)
  deriving DecidableEq, Repr

/-- Exact directional evaluation of `RopeExpr` on `CanonPoint`. -/
def evalRopeDir (dirRev : Bool) : RopeExpr → CanonPoint → CanonPoint
  | .id, p => p
  | .bshift m k tb, p => evalBShift m k (xor tb dirRev) p
  | .cat l r, p =>
    if dirRev then evalRopeDir true l (evalRopeDir true r p)
    else evalRopeDir false r (evalRopeDir false l p)
  | .rev c, p => evalRopeDir (!dirRev) c p
  | .lift c d, p =>
    if p.slot < d then p
    else
      let q := evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩
      ⟨q.slot + d, q.stk, q.canon⟩

/-- Forward Pure-$F^+$ action of `RopeExpr`. -/
def evalRope (r : RopeExpr) (p : CanonPoint) : CanonPoint :=
  evalRopeDir false r p

/-- Syntactic check: `r` contains ZERO bidirectional `rev` constructors. -/
def RopeExpr.noRev : RopeExpr → Bool
  | .id => true
  | .bshift _ _ _ => true
  | .cat l r => l.noRev && r.noRev
  | .rev _ => false
  | .lift c _ => c.noRev

theorem evalRopeDir_inv (r : RopeExpr) :
    ∀ dirRev p, evalRopeDir (!dirRev) r (evalRopeDir dirRev r p) = p := by
  induction r with
  | id => intro _ _; rfl
  | bshift m k tb =>
    intro dirRev p
    cases tb <;> cases dirRev
    · exact evalBShift_inv m k false p
    · exact evalBShift_inv m k true p
    · exact evalBShift_inv m k true p
    · exact evalBShift_inv m k false p
  | cat l r ihl ihr =>
    intro dirRev p
    cases dirRev with
    | false =>
      simp only [evalRopeDir, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hr := ihr false (evalRopeDir false l p)
      have hl := ihl false p
      simp only [Bool.not_false] at hr hl
      rw [hr, hl]
    | true =>
      simp only [evalRopeDir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hl := ihl true (evalRopeDir true r p)
      have hr := ihr true p
      simp only [Bool.not_true] at hl hr
      rw [hl, hr]
  | rev c ihc =>
    intro dirRev p
    simp only [evalRopeDir, Bool.not_not]
    have h := ihc (!dirRev) p
    simp only [Bool.not_not] at h
    exact h
  | lift c d ihc =>
    intro dirRev p
    by_cases hlt : p.slot < d
    · simp [evalRopeDir, hlt]
    · simp only [evalRopeDir, hlt, ↓reduceIte]
      have hge : ¬ (evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d < d := by omega
      simp only [hge, ↓reduceIte]
      have hinner :
          (⟨(evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
            (evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).stk,
            (evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ : CanonPoint) =
          evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩ :=
        CanonPoint.ext (Nat.add_sub_cancel _ _) rfl
      have hres : evalRopeDir (!dirRev) c
          ⟨(evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
           (evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).stk,
           (evalRopeDir dirRev c ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ =
          ⟨p.slot - d, p.stk, p.canon⟩ := by
        rw [hinner, ihc dirRev]
      apply CanonPoint.ext
      · dsimp only
        rw [congrArg CanonPoint.slot hres]
        dsimp only; omega
      · dsimp only
        exact (congrArg CanonPoint.stk hres).trans rfl

theorem evalRope_rev_right (r : RopeExpr) (p : CanonPoint) :
    evalRope (.rev r) (evalRope r p) = p :=
  evalRopeDir_inv r false p

theorem evalRope_rev_left (r : RopeExpr) (p : CanonPoint) :
    evalRope r (evalRope (.rev r) p) = p :=
  evalRopeDir_inv r true p

theorem evalRopeDir_cpLt (r : RopeExpr) :
    ∀ dirRev {p q}, cpLt p q = true → cpLt (evalRopeDir dirRev r p) (evalRopeDir dirRev r q) = true := by
  induction r with
  | id => intro _ _ _ h; exact h
  | bshift m k tb => intro dirRev _ _ h; exact evalBShift_cpLt m k (xor tb dirRev) h
  | cat l r ihl ihr =>
    intro dirRev p q h
    cases dirRev with
    | false => exact ihr false (ihl false h)
    | true => exact ihl true (ihr true h)
  | rev c ihc => intro dirRev _ _ h; exact ihc (!dirRev) h
  | lift c d ihc =>
    intro dirRev p q hpq
    simp only [evalRopeDir]
    by_cases hp : p.slot < d
    · by_cases hq : q.slot < d
      · simp [hp, hq, hpq]
      · simp only [hp, hq, ↓reduceIte, cpLt, Bool.or_eq_true, decide_eq_true_eq]
        left; omega
    · have hq : ¬ q.slot < d := by
        simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq
        rcases hpq with h1 | ⟨h1, _⟩ <;> omega
      simp only [hp, hq, ↓reduceIte]
      have hshift : cpLt ⟨p.slot - d, p.stk, p.canon⟩ ⟨q.slot - d, q.stk, q.canon⟩ = true := by
        simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq ⊢
        rcases hpq with h1 | ⟨h1, hs⟩
        · left; omega
        · right; exact ⟨by omega, hs⟩
      have hres := ihc dirRev hshift
      simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hres ⊢
      rcases hres with h1 | ⟨h1, hs⟩
      · left; omega
      · right; exact ⟨by omega, hs⟩

theorem evalRope_cpLt_iff (r : RopeExpr) (p q : CanonPoint) :
    cpLt (evalRope r p) (evalRope r q) = true ↔ cpLt p q = true := by
  constructor
  · intro h
    have := evalRopeDir_cpLt r true h
    unfold evalRope at this
    have hp := evalRopeDir_inv r false p
    have hq := evalRopeDir_inv r false q
    simp only [Bool.not_false] at hp hq
    rw [hp, hq] at this
    exact this
  · exact evalRopeDir_cpLt r false

theorem evalRope_cpLe_iff (r : RopeExpr) (p q : CanonPoint) :
    cpLe (evalRope r p) (evalRope r q) = true ↔ cpLe p q = true := by
  rw [cpLe_iff, cpLe_iff, evalRope_cpLt_iff]
  constructor
  · rintro (heq | hlt)
    · left
      have := congrArg (evalRopeDir true r) heq
      unfold evalRope at this
      have hp := evalRopeDir_inv r false p
      have hq := evalRopeDir_inv r false q
      simp only [Bool.not_false] at hp hq
      rw [hp, hq] at this
      exact this
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · exact Or.inr hlt

theorem evalRope_injective (r : RopeExpr) {p q : CanonPoint}
    (h : evalRope r p = evalRope r q) : p = q := by
  have := congrArg (evalRopeDir true r) h
  unfold evalRope at this
  have hp := evalRopeDir_inv r false p
  have hq := evalRopeDir_inv r false q
  simp only [Bool.not_false] at hp hq
  rw [hp, hq] at this
  exact this

/-- Action of `RopeExpr` on a closed dyadic `BBox`. -/
def actBoxRope (r : RopeExpr) (B : BBox) : BBox :=
  ⟨evalRope r B.lo, evalRope r B.hi, (evalRope_cpLe_iff r B.lo B.hi).mpr B.wf⟩

theorem mem_actBoxRope_iff (r : RopeExpr) (B : BBox) (p : CanonPoint) :
    BBox.mem (evalRope r p) (actBoxRope r B) ↔ BBox.mem p B := by
  simp [BBox.mem, actBoxRope, evalRope_cpLe_iff]

theorem actBoxRope_sub_mono (r : RopeExpr) {B1 B2 : BBox} (hsub : BBox.Sub B1 B2) :
    BBox.Sub (actBoxRope r B1) (actBoxRope r B2) :=
  ⟨(evalRope_cpLe_iff r _ _).mpr hsub.1, (evalRope_cpLe_iff r _ _).mpr hsub.2⟩

theorem actBoxRope_disjoint_iff (r : RopeExpr) (B1 B2 : BBox) :
    BBox.Disjoint (actBoxRope r B1) (actBoxRope r B2) ↔ BBox.Disjoint B1 B2 := by
  simp [BBox.Disjoint, actBoxRope, evalRope_cpLt_iff]

theorem actBoxRope_cat (r1 r2 : RopeExpr) (B : BBox) :
    actBoxRope (.cat r1 r2) B = actBoxRope r2 (actBoxRope r1 B) := rfl

/-- Canonical anchor box `[1, 2]` (`⟨0, []⟩` to `⟨1, []⟩`), containing base point `p0 = ⟨0, []⟩`. -/
def anchorBox : BBox :=
  ⟨⟨0, [], rfl⟩, ⟨1, [], rfl⟩, rfl⟩

/-- Left dyadic sub-box `[1, 5/4]` inside `anchorBox`. -/
def leftSubBox : BBox :=
  ⟨⟨0, [], rfl⟩, ⟨1, [false, false], rfl⟩, rfl⟩

/-- Right dyadic sub-box `[3/2, 2]` inside `anchorBox`. -/
def rightSubBox : BBox :=
  ⟨⟨1, [false], rfl⟩, ⟨1, [], rfl⟩, rfl⟩

theorem p0_mem_anchorBox : BBox.mem p0 anchorBox :=
  ⟨cpLe_refl p0, rfl⟩

theorem leftSubBox_sub_anchor : BBox.Sub leftSubBox anchorBox :=
  ⟨rfl, rfl⟩

theorem rightSubBox_sub_anchor : BBox.Sub rightSubBox anchorBox :=
  ⟨rfl, rfl⟩

theorem leftSubBox_rightSubBox_disjoint : BBox.Disjoint leftSubBox rightSubBox :=
  Or.inl rfl

/-- Exact Pure-$F^+$ monotone branch maps mapping `[1, 2]` into disjoint sub-boxes `[1, 5/4]` and `[3/2, 2]`:
    - `branchRope false = x_1^{-2}` (`[1, 2] ↦ [1, 5/4]`)
    - `branchRope true  = x_0 · x_1^{-1}` (`[1, 2] ↦ [3/2, 2]`) -/
def branchRope : Bool → RopeExpr
  | false => .bshift 1 2 true
  | true => .cat (.bshift 0 1 false) (.bshift 1 1 true)

theorem branchRope_noRev (b : Bool) : (branchRope b).noRev = true := by
  cases b <;> rfl

theorem actBoxRope_branch_false : actBoxRope (branchRope false) anchorBox = leftSubBox := by
  rfl

theorem actBoxRope_branch_true : actBoxRope (branchRope true) anchorBox = rightSubBox := by
  rfl

theorem branchRope_sub_anchor (b : Bool) :
    BBox.Sub (actBoxRope (branchRope b) anchorBox) anchorBox := by
  cases b
  · exact leftSubBox_sub_anchor
  · exact rightSubBox_sub_anchor

/-- Suffix-anchored `FrontCopyFanHistory` word over binary branch choices (`copied` prepends on left). -/
abbrev FcWord := List Bool

/-- Exact Pure-$F^+$ monotone composition realizing a `FrontCopyFanHistory` word `w`. -/
def wordRope : FcWord → RopeExpr
  | [] => .id
  | b :: ws => .cat (branchRope b) (wordRope ws)

theorem wordRope_noRev (w : FcWord) : (wordRope w).noRev = true := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    simp [wordRope, RopeExpr.noRev, branchRope_noRev, ih]

theorem evalRope_wordRope_append (p s : FcWord) (x : CanonPoint) :
    evalRope (wordRope (p ++ s)) x = evalRope (wordRope s) (evalRope (wordRope p) x) := by
  induction p generalizing x with
  | nil => rfl
  | cons b ps ih =>
    change evalRope (wordRope (ps ++ s)) (evalRope (branchRope b) x) =
      evalRope (wordRope s) (evalRope (wordRope ps) (evalRope (branchRope b) x))
    exact ih (evalRope (branchRope b) x)

theorem actBoxRope_wordRope_append (p s : FcWord) (B : BBox) :
    actBoxRope (wordRope (p ++ s)) B = actBoxRope (wordRope s) (actBoxRope (wordRope p) B) := by
  cases B with
  | mk lo hi wf =>
    simp only [actBoxRope, evalRope_wordRope_append]

theorem wordRope_sub_anchor (w : FcWord) :
    BBox.Sub (actBoxRope (wordRope w) anchorBox) anchorBox := by
  induction w with
  | nil => exact ⟨cpLe_refl _, cpLe_refl _⟩
  | cons b ws ih =>
    change BBox.Sub (actBoxRope (wordRope ws) (actBoxRope (branchRope b) anchorBox)) anchorBox
    have h1 : BBox.Sub (actBoxRope (wordRope ws) (actBoxRope (branchRope b) anchorBox))
        (actBoxRope (wordRope ws) anchorBox) :=
      actBoxRope_sub_mono (wordRope ws) (branchRope_sub_anchor b)
    exact ⟨cpLe_trans ih.1 h1.1, cpLe_trans h1.2 ih.2⟩

theorem wordRope_prepend_ext (p s : FcWord) :
    BBox.Sub (actBoxRope (wordRope (p ++ s)) anchorBox) (actBoxRope (wordRope s) anchorBox) := by
  rw [actBoxRope_wordRope_append]
  exact actBoxRope_sub_mono (wordRope s) (wordRope_sub_anchor p)

/-! ### 2.2 Suffix-Anchored `FcApart` (`lcs < min(|w1|, |w2|)`) & `Front.split_forever` -/

/-- Exact `FrontCopyFanHistory` separation predicate (`Apart(w1, w2)`):
    `w1` and `w2` disagree at some offset from the right (`lcs < min(|w1|, |w2|)`). -/
def FcApart (w1 w2 : FcWord) : Prop :=
  ∃ (p1 p2 s : FcWord) (b1 b2 : Bool),
    b1 ≠ b2 ∧ w1 = p1 ++ b1 :: s ∧ w2 = p2 ++ b2 :: s

theorem fcApart_symm {w1 w2 : FcWord} (h : FcApart w1 w2) : FcApart w2 w1 := by
  rcases h with ⟨p1, p2, s, b1, b2, hne, h1, h2⟩
  exact ⟨p2, p1, s, b2, b1, Ne.symm hne, h2, h1⟩

/-- Monotone `Front.split_forever` on `FrontCopyFanHistory` words:
    any left-prepending (`copied` extensions) permanently preserves `FcApart`! -/
theorem fcApart_split_forever {w1 w2 : FcWord} (q1 q2 : FcWord) (h : FcApart w1 w2) :
    FcApart (q1 ++ w1) (q2 ++ w2) := by
  rcases h with ⟨p1, p2, s, b1, b2, hne, h1, h2⟩
  refine ⟨q1 ++ p1, q2 ++ p2, s, b1, b2, hne, ?_, ?_⟩
  · rw [h1, List.append_assoc]
  · rw [h2, List.append_assoc]

/-- Exact dyadic transfer: `FcApart w1 w2` implies strict `BBox.Disjoint` of their
    Pure-$F^+$ `wordRope` dyadic images on `anchorBox`! -/
theorem fcApart_implies_wordRope_bbox_disjoint {w1 w2 : FcWord} (h : FcApart w1 w2) :
    BBox.Disjoint (actBoxRope (wordRope w1) anchorBox) (actBoxRope (wordRope w2) anchorBox) := by
  rcases h with ⟨p1, p2, s, b1, b2, hne, rfl, rfl⟩
  have hsub1 : BBox.Sub (actBoxRope (wordRope (p1 ++ b1 :: s)) anchorBox)
      (actBoxRope (wordRope (b1 :: s)) anchorBox) := wordRope_prepend_ext p1 (b1 :: s)
  have hsub2 : BBox.Sub (actBoxRope (wordRope (p2 ++ b2 :: s)) anchorBox)
      (actBoxRope (wordRope (b2 :: s)) anchorBox) := wordRope_prepend_ext p2 (b2 :: s)
  have hdisjBase : BBox.Disjoint (actBoxRope (branchRope b1) anchorBox)
      (actBoxRope (branchRope b2) anchorBox) := by
    cases b1 <;> cases b2
    · exact absurd rfl hne
    · rw [actBoxRope_branch_false, actBoxRope_branch_true]
      exact leftSubBox_rightSubBox_disjoint
    · rw [actBoxRope_branch_true, actBoxRope_branch_false]
      exact Or.inr rfl
    · exact absurd rfl hne
  have hdisjLift : BBox.Disjoint (actBoxRope (wordRope (b1 :: s)) anchorBox)
      (actBoxRope (wordRope (b2 :: s)) anchorBox) :=
    (actBoxRope_disjoint_iff (wordRope s) _ _).mpr hdisjBase
  rcases hdisjLift with h12 | h21
  · exact Or.inl (cpLt_of_le_of_lt hsub1.2 (cpLt_of_lt_of_le h12 hsub2.1))
  · exact Or.inr (cpLt_of_le_of_lt hsub2.2 (cpLt_of_lt_of_le h21 hsub1.1))

theorem fcApart_implies_wordRope_point_ne {w1 w2 : FcWord} (h : FcApart w1 w2)
    {x : CanonPoint} (hx : BBox.mem x anchorBox) :
    evalRope (wordRope w1) x ≠ evalRope (wordRope w2) x :=
  bbox_disjoint_ne (fcApart_implies_wordRope_bbox_disjoint h)
    ((mem_actBoxRope_iff _ _ _).mpr hx) ((mem_actBoxRope_iff _ _ _).mpr hx)

/-! ### 2.3 Abstract 10-Tag Front-Propagation Transition System (`allLAPP` vs `allAPP`) -/

/-- The exact 10 tags of S8S10 / `LS10FusedNet`. -/
inductive Tag10 where
  | lam | lapp | nfrcPos | eraPos | dupPos
  | app | frc  | nfrcNeg | eraNeg | dupNeg
  deriving DecidableEq, Repr

def Tag10.isPos : Tag10 → Bool
  | .lam | .lapp | .nfrcPos | .eraPos | .dupPos => true
  | .app | .frc  | .nfrcNeg | .eraNeg | .dupNeg => false

def Tag10.isFan : Tag10 → Bool
  | .dupPos | .dupNeg => true
  | _ => false

/-- Live fan token carrying polarity (`dupPos` / `dupNeg`), `FrontCopyFanHistory` word,
    live Pure-$F^+$ `RopeExpr`, and polarity-flip witness bit. -/
structure FanToken where
  id : Nat
  isPos : Bool      -- true = dupPos, false = dupNeg
  fcWord : FcWord
  rope : RopeExpr
  flipped : Bool
  deriving DecidableEq, Repr

/-- Exact semantic `ANN` / `COMM` truth for a fan collision `(fPos, fNeg)` at `p0`. -/
def SemANN10 (f1 f2 : FanToken) : Prop :=
  evalRope f1.rope p0 = evalRope f2.rope p0

def SemCOMM10 (f1 f2 : FanToken) : Prop :=
  evalRope f1.rope p0 ≠ evalRope f2.rope p0

/-- Global state of the 10-tag front-propagation transition system. -/
structure NetState10 where
  fans : List FanToken
  nextId : Nat
  dupAppCount : Nat -- Exact counter of `dupPos >< app` polarity-inverting steps
  flipCount : Nat   -- Exact counter of `dupPos → dupNeg` polarity flips
  revCount : Nat    -- Exact counter of bidirectional `rev` wire introductions
  deriving Repr

/-- Abstract 10-tag front-propagation transition rules (`Step10`), covering all 10 tags,
    `allLAPP` lazy `lapp >< dupNeg`, `allAPP` polarity-inverting `dupPos >< app`,
    demand-control passthroughs, erasures, and `dupPos >< dupNeg` (`ANN` / `COMM`). -/
inductive Step10 : NetState10 → NetState10 → Prop where
  /-- `lam >< dupNeg`: spawns matching `dupPos` (binder) and `dupNeg` (body), monotone, 0 flips. -/
  | lam_dupNeg {st : NetState10} {f : FanToken}
      (hf : f ∈ st.fans) (hneg : f.isPos = false) :
      Step10 st { st with
        fans :=
          ⟨st.nextId, true, f.fcWord, f.rope, f.flipped⟩ ::
          ⟨st.nextId + 1, false, f.fcWord, f.rope, f.flipped⟩ ::
          st.fans.filter (· != f),
        nextId := st.nextId + 2 }

  /-- `lapp >< dupNeg` (`allLAPP` demand-delayed application): duplicates `lapp` and pushes TWO
      `dupNeg` fronts — ZERO `dupPos` created, ZERO polarity flip, ZERO `rev`! -/
  | lapp_dupNeg {st : NetState10} {f : FanToken}
      (hf : f ∈ st.fans) (hneg : f.isPos = false) :
      Step10 st { st with
        fans :=
          ⟨st.nextId, false, f.fcWord, f.rope, f.flipped⟩ ::
          ⟨st.nextId + 1, false, f.fcWord, f.rope, f.flipped⟩ ::
          st.fans.filter (· != f),
        nextId := st.nextId + 2 }

  /-- `dupPos >< app` (`allAPP` eager application — THE UNIQUE 10-TAG POLARITY-INVERTING RULE!):
      spawns `dupPos` on `app.2` and a **polarity-flipped `dupNeg`** on `app.1`, exposing a
      bidirectional `rev` wire `revWire` along the flipped argument path! -/
  | dupPos_app {st : NetState10} {f : FanToken} (revWire : RopeExpr)
      (hf : f ∈ st.fans) (hpos : f.isPos = true) :
      Step10 st { st with
        fans :=
          ⟨st.nextId, true, f.fcWord, f.rope, f.flipped⟩ ::
          ⟨st.nextId + 1, false, f.fcWord, .cat revWire f.rope, true⟩ ::
          st.fans.filter (· != f),
        nextId := st.nextId + 2,
        dupAppCount := st.dupAppCount + 1,
        flipCount := st.flipCount + 1,
        revCount := st.revCount + (if revWire.noRev then 0 else 1) }

  /-- Demand-control passthrough (`dupPos >< frc`, `dupPos >< nfrcNeg`, `nfrcPos >< dupNeg`):
      preserves polarity, `fcWord`, and `rope` with 0 flips and 0 `rev`. -/
  | demand_pass {st : NetState10} {f : FanToken} (tagPos tagNeg : Tag10)
      (hf : f ∈ st.fans)
      (hvalid : (tagPos = .dupPos ∧ (tagNeg = .frc ∨ tagNeg = .nfrcNeg) ∧ f.isPos = true) ∨
                (tagPos = .nfrcPos ∧ tagNeg = .dupNeg ∧ f.isPos = false)) :
      Step10 st { st with
        fans := ⟨st.nextId, f.isPos, f.fcWord, f.rope, f.flipped⟩ :: st.fans.filter (· != f),
        nextId := st.nextId + 1 }

  /-- Fan erasure (`dupPos >< eraNeg`, `eraPos >< dupNeg`). -/
  | fan_era {st : NetState10} {f : FanToken} (hf : f ∈ st.fans) :
      Step10 st { st with fans := st.fans.filter (· != f) }

  /-- Non-fan interaction (`lapp >< frc/nfrcNeg/app` demand rotation, `lam >< app` beta, etc.). -/
  | non_fan_step {st : NetState10} (tagPos tagNeg : Tag10)
      (hpos : tagPos.isPos = true) (hneg : tagNeg.isPos = false)
      (hnf1 : tagPos.isFan = false) (hnf2 : tagNeg.isFan = false) :
      Step10 st st

  /-- `dupPos >< dupNeg` semantic annihilation (`ANN`): requires exact `SemANN10 fPos fNeg`. -/
  | dup_ann {st : NetState10} {fPos fNeg : FanToken}
      (hp : fPos ∈ st.fans) (hn : fNeg ∈ st.fans)
      (hpos : fPos.isPos = true) (hneg : fNeg.isPos = false)
      (hann : SemANN10 fPos fNeg) :
      Step10 st { st with fans := (st.fans.filter (· != fPos)).filter (· != fNeg) }

  /-- `dupPos >< dupNeg` semantic commutation (`COMM`): exact mirror of `FrontCopyFanHistory.born`!
      `outer` (`dupPos`) stays unmodified (`asFront`), while `inner` (`dupNeg`) is wrapped with
      disjoint branches `false` / `true` (`branchRope false` / `branchRope true`). -/
  | dup_comm {st : NetState10} {fOuter fInner : FanToken}
      (hp : fOuter ∈ st.fans) (hn : fInner ∈ st.fans)
      (hpos : fOuter.isPos = true) (hneg : fInner.isPos = false)
      (hcomm : SemCOMM10 fOuter fInner) :
      Step10 st { st with
        fans :=
          ⟨st.nextId, false, false :: fInner.fcWord, .cat (branchRope false) fInner.rope, fInner.flipped⟩ ::
          ⟨st.nextId + 1, false, true :: fInner.fcWord, .cat (branchRope true) fInner.rope, fInner.flipped⟩ ::
          ⟨st.nextId + 2, true, fOuter.fcWord, fOuter.rope, fOuter.flipped⟩ ::
          ⟨st.nextId + 3, true, fOuter.fcWord, fOuter.rope, fOuter.flipped⟩ ::
          (st.fans.filter (· != fOuter)).filter (· != fInner),
        nextId := st.nextId + 4 }

/-- Multi-step reduction trace in the 10-tag front-propagation transition system. -/
inductive Trace10 : NetState10 → NetState10 → Prop where
  | refl (st : NetState10) : Trace10 st st
  | tail {s1 s2 s3 : NetState10} (h12 : Trace10 s1 s2) (h23 : Step10 s2 s3) : Trace10 s1 s3

/-- Valid compiled initial net state (only unflipped lexical `dupNeg` forks with monotone `wordRope`). -/
def InitialState10 (st : NetState10) : Prop :=
  st.dupAppCount = 0 ∧
  st.flipCount = 0 ∧
  st.revCount = 0 ∧
  ∀ f ∈ st.fans, f.isPos = false ∧ f.flipped = false ∧ f.rope = wordRope f.fcWord

/-- Strict Monotone Front Invariant: zero polarity flips, zero `rev` cancellations, and
    exact monotone Pure-$F^+$ synchronization (`f.rope = wordRope f.fcWord`). -/
def MonotoneFrontInv (st : NetState10) : Prop :=
  st.flipCount = 0 ∧
  st.revCount = 0 ∧
  ∀ f ∈ st.fans, f.flipped = false ∧ f.rope.noRev = true ∧ f.rope = wordRope f.fcWord

theorem step10_dupAppCount_mono {s1 s2 : NetState10} (h : Step10 s1 s2) :
    s1.dupAppCount ≤ s2.dupAppCount := by
  cases h <;> (try dsimp only) <;> omega

theorem trace10_dupAppCount_mono {s1 s2 : NetState10} (h : Trace10 s1 s2) :
    s1.dupAppCount ≤ s2.dupAppCount := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => exact Nat.le_trans ih (step10_dupAppCount_mono hstep)

theorem initialState10_monotone {st : NetState10} (h0 : InitialState10 st) :
    MonotoneFrontInv st := by
  rcases h0 with ⟨_, hflip, hrev, hfans⟩
  refine ⟨hflip, hrev, ?_⟩
  intro f hf
  rcases hfans f hf with ⟨_, hfl, hrope⟩
  exact ⟨hfl, hrope ▸ wordRope_noRev f.fcWord, hrope⟩

theorem list_mem_filter_mem {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : x ∈ xs.filter p) : x ∈ xs :=
  (List.mem_filter.mp h).1

/-- Any `Step10` with `s2.dupAppCount = 0` cannot be `dupPos_app`, and strictly preserves
    `MonotoneFrontInv` (zero polarity flips, zero `rev` cancellations, exact synchronization). -/
theorem step10_no_dup_app_preserves_monotone {s1 s2 : NetState10}
    (hinv : MonotoneFrontInv s1) (hstep : Step10 s1 s2) (hno : s2.dupAppCount = 0) :
    MonotoneFrontInv s2 := by
  rcases hinv with ⟨hflip, hrev, hfans⟩
  cases hstep with
  | lam_dupNeg hf _ =>
    rcases hfans _ hf with ⟨hfl, hnr, hrp⟩
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hfl, hnr, hrp⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact ⟨hfl, hnr, hrp⟩
      · exact hfans g (list_mem_filter_mem hg2)
  | lapp_dupNeg hf _ =>
    rcases hfans _ hf with ⟨hfl, hnr, hrp⟩
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hfl, hnr, hrp⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact ⟨hfl, hnr, hrp⟩
      · exact hfans g (list_mem_filter_mem hg2)
  | dupPos_app _ _ _ =>
    dsimp only at hno
    omega
  | demand_pass _ _ hf _ =>
    rcases hfans _ hf with ⟨hfl, hnr, hrp⟩
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hfl, hnr, hrp⟩
    · exact hfans g (list_mem_filter_mem hg1)
  | fan_era _ =>
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    exact hfans g (list_mem_filter_mem hg)
  | non_fan_step _ _ _ _ _ _ =>
    exact ⟨hflip, hrev, hfans⟩
  | dup_ann _ _ _ _ _ =>
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    exact hfans g (list_mem_filter_mem (list_mem_filter_mem hg))
  | dup_comm hp hn _ _ _ =>
    rcases hfans _ hp with ⟨hflO, hnrO, hrpO⟩
    rcases hfans _ hn with ⟨hflI, hnrI, hrpI⟩
    refine ⟨hflip, hrev, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · refine ⟨hflI, ?_, ?_⟩
      · simp [RopeExpr.noRev, branchRope_noRev, hnrI]
      · simp [wordRope, hrpI]
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · refine ⟨hflI, ?_, ?_⟩
        · simp [RopeExpr.noRev, branchRope_noRev, hnrI]
        · simp [wordRope, hrpI]
      · rcases List.mem_cons.mp hg2 with rfl | hg3
        · exact ⟨hflO, hnrO, hrpO⟩
        · rcases List.mem_cons.mp hg3 with rfl | hg4
          · exact ⟨hflO, hnrO, hrpO⟩
          · exact hfans g (list_mem_filter_mem (list_mem_filter_mem hg4))

/-- **POSITIVE MONOTONICITY THEOREM (`trace10_no_dup_app_monotone`)**:
    Along ANY 10-tag reduction trace from `InitialState10` with `dupPos >< app == 0`
    (the exact `allLAPP` invariant), front histories remain strictly monotone:
    `flipCount = 0`, `revCount = 0`, every live fan has `noRev = true` and `rope = wordRope fcWord`. -/
theorem trace10_no_dup_app_monotone {st0 st : NetState10}
    (h0 : InitialState10 st0) (htr : Trace10 st0 st) (hno : st.dupAppCount = 0) :
    MonotoneFrontInv st := by
  induction htr with
  | refl => exact initialState10_monotone h0
  | @tail s2 s3 h12 hstep ih =>
    have hle : s2.dupAppCount ≤ s3.dupAppCount := step10_dupAppCount_mono hstep
    have hno2 : s2.dupAppCount = 0 := by omega
    exact step10_no_dup_app_preserves_monotone (ih hno2) hstep hno

/-- **UNCONDITIONAL `Front.split_forever` TRANSFER (`front_split_forever_when_no_dup_app`)**:
    Under `dupPos >< app == 0`, `FcApart` transfers unconditionally to dyadic `BBox.Disjoint` (`Apart`)! -/
theorem front_split_forever_when_no_dup_app {st0 st : NetState10}
    (h0 : InitialState10 st0) (htr : Trace10 st0 st) (hno : st.dupAppCount = 0)
    {f1 f2 : FanToken} (h1 : f1 ∈ st.fans) (h2 : f2 ∈ st.fans)
    (hap : FcApart f1.fcWord f2.fcWord) :
    BBox.Disjoint (actBoxRope f1.rope anchorBox) (actBoxRope f2.rope anchorBox) := by
  have hinv := trace10_no_dup_app_monotone h0 htr hno
  have hr1 := (hinv.2.2 f1 h1).2.2
  have hr2 := (hinv.2.2 f2 h2).2.2
  rw [hr1, hr2]
  exact fcApart_implies_wordRope_bbox_disjoint hap

/-- **MAIN THEOREM 3 (`no_apart_on_ann_when_no_dup_app`, `[机证]`)**:
    Along any 10-tag reduction trace with `dupPos >< app == 0` (Track 22A's `allLAPP` invariant),
    `Apart` (`FcApart`) NEVER collides with semantic `ANN` (`SemANN10`)! -/
theorem no_apart_on_ann_when_no_dup_app {st0 st : NetState10}
    (h0 : InitialState10 st0) (htr : Trace10 st0 st) (hno : st.dupAppCount = 0)
    {f1 f2 : FanToken} (h1 : f1 ∈ st.fans) (h2 : f2 ∈ st.fans)
    (hap : FcApart f1.fcWord f2.fcWord) :
    ¬ SemANN10 f1 f2 := by
  have hinv := trace10_no_dup_app_monotone h0 htr hno
  have hr1 := (hinv.2.2 f1 h1).2.2
  have hr2 := (hinv.2.2 f2 h2).2.2
  unfold SemANN10
  rw [hr1, hr2]
  exact fcApart_implies_wordRope_point_ne hap p0_mem_anchorBox

/-! ### 2.4 Minimal Negative Separation Witness (`single_dup_app_enables_apart_on_ann`) -/

/-- Concrete initial net state with two distinct lexical `dupNeg` forks (`[false]` and `[true]`). -/
def witnessInitState : NetState10 where
  fans := [
    ⟨0, false, [false], wordRope [false], false⟩,
    ⟨1, false, [true], wordRope [true], false⟩
  ]
  nextId := 2
  dupAppCount := 0
  flipCount := 0
  revCount := 0

theorem witnessInitState_valid : InitialState10 witnessInitState := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro f hf
  simp only [witnessInitState, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- Bidirectional `rev`-cancellation wire exposed at the single `dupPos >< app` polarity flip:
    `rev (branchRope true) · branchRope false`, which cancels an incoming `branchRope true`
    wrapper during subsequent `dup_comm` asymmetric front-copying! -/
def witnessRevWire : RopeExpr :=
  .cat (.rev (branchRope true)) (branchRope false)

theorem witnessRevWire_has_rev : witnessRevWire.noRev = false := rfl

/-- Exact point-evaluation lemmas for the minimal `L_C2^4`-style witness trace. -/
theorem eval_wordRope_false_p0 : evalRope (wordRope [false]) p0 = ⟨0, [], rfl⟩ := rfl

theorem eval_wordRope_true_p0 : evalRope (wordRope [true]) p0 = ⟨1, [false], rfl⟩ := rfl

theorem eval_witness_flipped_p0 :
    evalRope (.cat witnessRevWire (wordRope [false])) p0 = ⟨0, [false], rfl⟩ := rfl

/-- **MAIN THEOREM 4 (`single_dup_app_enables_apart_on_ann`, `[机证]` + `[证伪]`)**:
    Minimal concrete trace in the EXACT SAME 10-tag transition system with:
    - a valid `InitialState10` (`witnessInitState`),
    - **EXACTLY ONE `dupPos >< app` polarity flip (`st.dupAppCount = 1`, `st.flipCount = 1`,
      `st.revCount = 1`)** + bidirectional `rev` cancellation,
    reaching a live `dupPos` (`fPos`, `fcWord = [false, false]`) and a live `dupNeg` (`fNeg`,
    `fcWord = [true, false]`) such that:
    - **`FcApart fPos.fcWord fNeg.fcWord`** holds (`Apart`!), YET
    - **`SemANN10 fPos fNeg`** holds (exact semantic `ANN`!) —
    formally mechanizing Track 22A's `L_C2^4` refutation of `Apart`-on-`ANN` under `allAPP`! -/
theorem single_dup_app_enables_apart_on_ann :
    ∃ (st0 st : NetState10) (fPos fNeg : FanToken),
      InitialState10 st0 ∧
      Trace10 st0 st ∧
      st.dupAppCount = 1 ∧
      st.flipCount = 1 ∧
      st.revCount = 1 ∧
      fPos ∈ st.fans ∧
      fNeg ∈ st.fans ∧
      fPos.isPos = true ∧
      fNeg.isPos = false ∧
      FcApart fPos.fcWord fNeg.fcWord ∧
      SemANN10 fPos fNeg := by
  let fInit0 : FanToken := ⟨0, false, [false], wordRope [false], false⟩
  let fInit1 : FanToken := ⟨1, false, [true], wordRope [true], false⟩
  -- Step 1: lam >< dupNeg on fInit0 (id 0) → spawns id 2 (dupPos [false]) and id 3 (dupNeg [false])
  have h1 : Step10 witnessInitState { witnessInitState with
      fans := ⟨2, true, [false], wordRope [false], false⟩ ::
              ⟨3, false, [false], wordRope [false], false⟩ ::
              witnessInitState.fans.filter (· != fInit0),
      nextId := 4 } :=
    Step10.lam_dupNeg (f := fInit0) (by simp [witnessInitState, fInit0]) rfl
  let st1 : NetState10 := { witnessInitState with
      fans := ⟨2, true, [false], wordRope [false], false⟩ ::
              ⟨3, false, [false], wordRope [false], false⟩ ::
              witnessInitState.fans.filter (· != fInit0),
      nextId := 4 }
  -- Step 2: lam >< dupNeg on fInit1 (id 1) → spawns id 4 (dupPos [true]) and id 5 (dupNeg [true])
  have hf1_in_st1 : fInit1 ∈ st1.fans := by
    simp [st1, witnessInitState, fInit0, fInit1]
  have h2 : Step10 st1 { st1 with
      fans := ⟨4, true, [true], wordRope [true], false⟩ ::
              ⟨5, false, [true], wordRope [true], false⟩ ::
              st1.fans.filter (· != fInit1),
      nextId := 6 } :=
    Step10.lam_dupNeg (f := fInit1) hf1_in_st1 rfl
  let st2 : NetState10 := { st1 with
      fans := ⟨4, true, [true], wordRope [true], false⟩ ::
              ⟨5, false, [true], wordRope [true], false⟩ ::
              st1.fans.filter (· != fInit1),
      nextId := 6 }
  -- Step 3: dup_comm on id 4 (dupPos [true]) >< id 3 (dupNeg [false])
  --   spawns c0 = id 6 (dupNeg [false, false]), c1 = id 7, f0 = id 8 (dupPos [true]), f1 = id 9
  let fP4 : FanToken := ⟨4, true, [true], wordRope [true], false⟩
  let fN3 : FanToken := ⟨3, false, [false], wordRope [false], false⟩
  have hfP4_in_st2 : fP4 ∈ st2.fans := by simp [st2, fP4]
  have hfN3_in_st2 : fN3 ∈ st2.fans := by
    simp [st2, st1, witnessInitState, fInit0, fInit1, fN3]
  have hcomm3 : SemCOMM10 fP4 fN3 := by
    unfold SemCOMM10
    dsimp only [fP4, fN3]
    rw [eval_wordRope_true_p0, eval_wordRope_false_p0]
    intro heq
    have hslot := congrArg CanonPoint.slot heq
    cases hslot
  have h3 : Step10 st2 { st2 with
      fans := ⟨6, false, false :: [false], .cat (branchRope false) (wordRope [false]), false⟩ ::
              ⟨7, false, true :: [false], .cat (branchRope true) (wordRope [false]), false⟩ ::
              ⟨8, true, [true], wordRope [true], false⟩ ::
              ⟨9, true, [true], wordRope [true], false⟩ ::
              (st2.fans.filter (· != fP4)).filter (· != fN3),
      nextId := 10 } :=
    Step10.dup_comm (fOuter := fP4) (fInner := fN3) hfP4_in_st2 hfN3_in_st2 rfl rfl hcomm3
  let st3 : NetState10 := { st2 with
      fans := ⟨6, false, false :: [false], .cat (branchRope false) (wordRope [false]), false⟩ ::
              ⟨7, false, true :: [false], .cat (branchRope true) (wordRope [false]), false⟩ ::
              ⟨8, true, [true], wordRope [true], false⟩ ::
              ⟨9, true, [true], wordRope [true], false⟩ ::
              (st2.fans.filter (· != fP4)).filter (· != fN3),
      nextId := 10 }
  -- Step 4: lam >< dupNeg on id 6 (dupNeg [false, false]) → spawns fPos = id 10 (dupPos [false, false])
  let fN6 : FanToken := ⟨6, false, [false, false], wordRope [false, false], false⟩
  have hfN6_in_st3 : fN6 ∈ st3.fans := by simp [st3, fN6, wordRope]
  have h4 : Step10 st3 { st3 with
      fans := ⟨10, true, [false, false], wordRope [false, false], false⟩ ::
              ⟨11, false, [false, false], wordRope [false, false], false⟩ ::
              st3.fans.filter (· != fN6),
      nextId := 12 } :=
    Step10.lam_dupNeg (f := fN6) hfN6_in_st3 rfl
  let st4 : NetState10 := { st3 with
      fans := ⟨10, true, [false, false], wordRope [false, false], false⟩ ::
              ⟨11, false, [false, false], wordRope [false, false], false⟩ ::
              st3.fans.filter (· != fN6),
      nextId := 12 }
  -- Step 5: SINGLE dupPos >< app on id 2 (dupPos [false]) with witnessRevWire!
  --   spawns id 12 (dupPos [false]) and FLIPPED id 13 (dupNeg [false], revWire · wordRope [false])
  let fP2 : FanToken := ⟨2, true, [false], wordRope [false], false⟩
  have hfP2_in_st4 : fP2 ∈ st4.fans := by
    simp [st4, st3, st2, st1, witnessInitState, fInit0, fInit1, fP4, fN3, fN6, fP2]
  have h5 : Step10 st4 { st4 with
      fans := ⟨12, true, [false], wordRope [false], false⟩ ::
              ⟨13, false, [false], .cat witnessRevWire (wordRope [false]), true⟩ ::
              st4.fans.filter (· != fP2),
      nextId := 14,
      dupAppCount := st4.dupAppCount + 1,
      flipCount := st4.flipCount + 1,
      revCount := st4.revCount + (if witnessRevWire.noRev then 0 else 1) } :=
    Step10.dupPos_app (f := fP2) witnessRevWire hfP2_in_st4 rfl
  let st5 : NetState10 := { st4 with
      fans := ⟨12, true, [false], wordRope [false], false⟩ ::
              ⟨13, false, [false], .cat witnessRevWire (wordRope [false]), true⟩ ::
              st4.fans.filter (· != fP2),
      nextId := 14,
      dupAppCount := st4.dupAppCount + 1,
      flipCount := st4.flipCount + 1,
      revCount := st4.revCount + (if witnessRevWire.noRev then 0 else 1) }
  -- Step 6: dup_comm on id 8 (dupPos [true]) >< flipped id 13 (dupNeg [false], revWire · wordRope [false])
  --   wraps flipped id 13 into fNeg = id 15 (dupNeg [true, false], branchRope true · revWire · wordRope [false])!
  let fP8 : FanToken := ⟨8, true, [true], wordRope [true], false⟩
  let fFlip13 : FanToken := ⟨13, false, [false], .cat witnessRevWire (wordRope [false]), true⟩
  have hfP8_in_st5 : fP8 ∈ st5.fans := by
    simp [st5, st4, st3, fN6, fP2, fP8]
  have hfFlip13_in_st5 : fFlip13 ∈ st5.fans := by
    simp [st5, fFlip13]
  have hcomm6 : SemCOMM10 fP8 fFlip13 := by
    unfold SemCOMM10
    dsimp only [fP8, fFlip13]
    rw [eval_wordRope_true_p0, eval_witness_flipped_p0]
    intro heq
    have hslot := congrArg CanonPoint.slot heq
    cases hslot
  have h6 : Step10 st5 { st5 with
      fans := ⟨14, false, false :: [false], .cat (branchRope false) fFlip13.rope, true⟩ ::
              ⟨15, false, true :: [false], .cat (branchRope true) fFlip13.rope, true⟩ ::
              ⟨16, true, [true], wordRope [true], false⟩ ::
              ⟨17, true, [true], wordRope [true], false⟩ ::
              (st5.fans.filter (· != fP8)).filter (· != fFlip13),
      nextId := 18 } :=
    Step10.dup_comm (fOuter := fP8) (fInner := fFlip13) hfP8_in_st5 hfFlip13_in_st5 rfl rfl hcomm6
  let st6 : NetState10 := { st5 with
      fans := ⟨14, false, false :: [false], .cat (branchRope false) fFlip13.rope, true⟩ ::
              ⟨15, false, true :: [false], .cat (branchRope true) fFlip13.rope, true⟩ ::
              ⟨16, true, [true], wordRope [true], false⟩ ::
              ⟨17, true, [true], wordRope [true], false⟩ ::
              (st5.fans.filter (· != fP8)).filter (· != fFlip13),
      nextId := 18 }
  let fPos : FanToken := ⟨10, true, [false, false], wordRope [false, false], false⟩
  let fNeg : FanToken := ⟨15, false, [true, false], .cat (branchRope true) fFlip13.rope, true⟩
  have htr : Trace10 witnessInitState st6 :=
    Trace10.tail (Trace10.tail (Trace10.tail (Trace10.tail (Trace10.tail
      (Trace10.tail (Trace10.refl witnessInitState) h1) h2) h3) h4) h5) h6
  have hfPos_in : fPos ∈ st6.fans := by
    simp [st6, st5, st4, fP2, fP8, fFlip13, fPos]
  have hfNeg_in : fNeg ∈ st6.fans := by
    simp [st6, fNeg]
  have hapart : FcApart fPos.fcWord fNeg.fcWord :=
    ⟨[], [], [false], false, true, Bool.false_ne_true, rfl, rfl⟩
  have hann : SemANN10 fPos fNeg := by
    unfold SemANN10
    dsimp only [fPos, fNeg, fFlip13, witnessRevWire]
    change evalRope (wordRope [false]) (evalRope (branchRope false) p0) =
      evalRope (wordRope [false]) (evalRope (branchRope false)
        (evalRope (.rev (branchRope true)) (evalRope (branchRope true) p0)))
    rw [evalRope_rev_right]
  refine ⟨witnessInitState, st6, fPos, fNeg, witnessInitState_valid, htr,
    rfl, rfl, rfl, hfPos_in, hfNeg_in, rfl, rfl, hapart, hann⟩

end S8S10.PolySatSoundnessAndAllLAPP
