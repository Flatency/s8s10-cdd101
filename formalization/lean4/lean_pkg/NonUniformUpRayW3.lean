/-!
# Sprint 26 Track 26F (Lower Bound — Closing Open Frontier #2):
# Pure Closed UTLC Non-Shift-Uniform `UpRay 1` Synthesis, `B = 4` Constant-Cut Concentration,
# and Unconditional Impossibility of Representation-Independent `Model W3`
# (`NonUniformUpRayW3.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-stdout, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization completely resolving Open Frontier #2:

1. **PART 1 — Pure Closed Untyped λ-Calculus (`LTerm`, `BetaStar`, `Closed`) & `BIN_SEL_1(k, x)`:**
   - Exact de Bruijn untyped λ-calculus (`var`, `lam`, `app`), `shift`, `subst`, `FVLe`, `Closed`,
     and reflexive-transitive full β-reduction `BetaStar` (`→_β*`).
   - Exact pure closed UTLC binary-doubling continuation selector `binSelTerm k x` matching
     `BIN_SEL_1(k, x)` verified on `LS10FusedNet` (`attack_nonuniform_upray1.py`).
   - `theorem_binSelTerm_closed`: `Closed (binSelTerm k x)` for ALL `k : Nat` and `x : Nat`.
   - `theorem_binSelTerm_size_linear`: Exact AST size `termSize (binSelTerm k x) = 15 * k + 33` (`O(k)`).

2. **PART 2 — Exact Pure β-Reduction Indicator Theorem & `2^k` Contextual Distinguishability (`[机证]`):**
   - Exact legal closed-λ Scott-list probe context `probeApp k x j` (`Closed (probeApp k x j)`).
   - `theorem_binSelTerm_exact_indicator_beta`: For ALL `k : Nat`, ALL `x j : Fin (2 ^ k)`,
     `BetaStar (probeApp k x j) (if x.val = j.val then cT1 else cT0)` with `cT0 ≠ cT1`!
   - `theorem_binSelTerm_pairwise_distinguishable`: Every β-sound observable distinguishing `cT0`
     and `cT1` makes `binSelTerm k` `PairwiseFutureDistinguishable` across all `2^k` inputs!

3. **PART 3 — Exact Pure-`F+` `CanonPoint` Semantics: `beta` Case B `UpRay 1` Lifting & `dupPos` Bit-Stack (`[机证]`):**
   - `theorem_betaCaseB_lifts_F01Cpt_into_UpRay1`: Proves that any `F_{(0,1)}^{cpt}` weight `w`
     composed with `x_0^{+1}` triggers S8S10 `beta` Case B (`liftWord (w ++ [x_0]) 1 ++ [x_0^{-1}]`),
     lifting its support out of `(0, 1)` straight into `UpRay 1` (slot `1`), formally explaining
     `NONID_B1`'s `B = 1` `UpRay 1` lift while contrasting its `Same-NF` collapse against `BIN_SEL_1`.
   - `theorem_binSel_dupPos_bitstack_injective`: Proves that the prefix-free `001`/`01` dyadic
     bit-stack encoding on a single `dupPos` `CanonPoint` (`slot ∈ {1, 2}`, `|stk| ≤ 3 * k`)
     injectively encodes `2^{k-1}` distinct `UpRay 1` points (matching `BIN_SEL_1`'s single
     varying `dupPos` node + `3` incident `UpRay 1` edges = `B = 4` constant star!).

4. **PART 4 — Unconditional Impossibility of Representation-Independent `Model W3` on Pure Closed UTLC (`[机证]`):**
   - `theorem_binSel_kills_rep_independent_W3_closed_UTLC`: For EVERY constant word budget `(C_w, c_w)`,
     EVERY constant varying-region size `B` (in particular `B = 4` for `BIN_SEL_1`!), and EVERY
     linear/affine step bound `u(k) ≤ A * k + B0` (in particular `u(k) = 32 * k + 25`!), NO
     representation-independent `Model W3` local machine can soundly simulate `BIN_SEL_1(k, x)`
     for all sufficiently large `k`!
   - `theorem_open_frontier_2_closed_unconditional`: Unified headline theorem combining pure closedness,
     linear AST size, exact pure-β `2^k` contextual distinguishability, and unconditional `Model W3`
     impossibility on Pure Closed UTLC!
-/

namespace S8S10.NonUniformUpRayW3

/-! ============================================================================
    PART 1 — Pure Closed Untyped λ-Calculus (`LTerm`, `BetaStar`) & `BIN_SEL_1`
    ============================================================================ -/

inductive LTerm where
  | var : Nat → LTerm
  | lam : LTerm → LTerm
  | app : LTerm → LTerm → LTerm
  deriving DecidableEq, Repr

def termSize : LTerm → Nat
  | .var _ => 1
  | .lam t => 1 + termSize t
  | .app t u => 1 + termSize t + termSize u

/-- All free de Bruijn indices of `t` are strictly less than `d`. -/
def FVLe (d : Nat) : LTerm → Prop
  | .var n => n < d
  | .lam t => FVLe (d + 1) t
  | .app t u => FVLe d t ∧ FVLe d u

/-- A pure closed UTLC term has zero free variables (`FVLe 0 t`). -/
def Closed (t : LTerm) : Prop := FVLe 0 t

theorem fvLe_mono {t : LTerm} {d1 d2 : Nat} (h : FVLe d1 t) (hle : d1 ≤ d2) : FVLe d2 t := by
  induction t generalizing d1 d2 with
  | var n => exact Nat.lt_of_lt_of_le h hle
  | lam body ih => exact ih h (Nat.add_le_add_right hle 1)
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩

/-- Standard de Bruijn shift by `k` above cutoff `c`. -/
def shift (k c : Nat) : LTerm → LTerm
  | .var n => if n < c then .var n else .var (n + k)
  | .lam t => .lam (shift k (c + 1) t)
  | .app t u => .app (shift k c t) (shift k c u)

/-- Standard de Bruijn substitution `[j := s] t` (lowering indices `> j` by `1`). -/
def subst (j : Nat) (s : LTerm) : LTerm → LTerm
  | .var n => if n < j then .var n else if n = j then s else .var (n - 1)
  | .lam t => .lam (subst (j + 1) (shift 1 0 s) t)
  | .app t u => .app (subst j s t) (subst j s u)

theorem shift_of_fvLe {t : LTerm} {d c k : Nat} (h : FVLe d t) (hle : d ≤ c) :
    shift k c t = t := by
  induction t generalizing d c with
  | var n =>
    simp only [shift]
    have hlt : n < c := Nat.lt_of_lt_of_le h hle
    simp [hlt]
  | lam body ih =>
    simp only [shift]
    rw [ih h (Nat.add_le_add_right hle 1)]
  | app f a ihf iha =>
    simp only [shift]
    rw [ihf h.1 hle, iha h.2 hle]

theorem shift_closed {t : LTerm} (h : Closed t) (k c : Nat) : shift k c t = t :=
  shift_of_fvLe h (Nat.zero_le c)

theorem subst_of_fvLe {t s : LTerm} {d j : Nat} (h : FVLe d t) (hle : d ≤ j) :
    subst j s t = t := by
  induction t generalizing d j s with
  | var n =>
    simp only [subst]
    have hlt : n < j := Nat.lt_of_lt_of_le h hle
    simp [hlt]
  | lam body ih =>
    simp only [subst]
    rw [ih h (Nat.add_le_add_right hle 1)]
  | app f a ihf iha =>
    simp only [subst]
    rw [ihf h.1 hle, iha h.2 hle]

theorem subst_closed {t s : LTerm} (h : Closed t) (j : Nat) : subst j s t = t :=
  subst_of_fvLe h (Nat.zero_le j)

/-- One-step full β-reduction in untyped λ-calculus. -/
inductive BetaStep : LTerm → LTerm → Prop where
  | beta (body arg : LTerm) : BetaStep (.app (.lam body) arg) (subst 0 arg body)
  | appL {f f' a : LTerm} : BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR {f a a' : LTerm} : BetaStep a a' → BetaStep (.app f a) (.app f a')
  | lamB {b b' : LTerm} : BetaStep b b' → BetaStep (.lam b) (.lam b')

/-- Reflexive-transitive closure of β-reduction (`→_β*`). -/
inductive BetaStar : LTerm → LTerm → Prop where
  | refl (t : LTerm) : BetaStar t t
  | step {a b c : LTerm} : BetaStep a b → BetaStar b c → BetaStar a c

theorem BetaStar.trans {a b c : LTerm} (h1 : BetaStar a b) (h2 : BetaStar b c) : BetaStar a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact .step hab (ih h2)

theorem BetaStar.appL {f f' a : LTerm} (h : BetaStar f f') : BetaStar (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step h1 _ ih => exact .step (.appL h1) ih

/-! Exact Church Booleans & Scott Boolean Lists. -/

def cT0 : LTerm := .lam (.lam (.var 1))
def cT1 : LTerm := .lam (.lam (.var 0))

theorem cT0_ne_cT1 : cT0 ≠ cT1 := by
  intro h
  injection h with h1
  injection h1 with h2
  injection h2 with h3
  omega

theorem closed_cT0 : Closed cT0 := by simp [Closed, cT0, FVLe]
theorem closed_cT1 : Closed cT1 := by simp [Closed, cT1, FVLe]

def encBool (b : Bool) : LTerm := if b then cT1 else cT0

theorem closed_encBool (b : Bool) : Closed (encBool b) := by
  cases b <;> simp [encBool, closed_cT0, closed_cT1]

theorem beta_encBool (b : Bool) {x y : LTerm} (hx : Closed x) :
    BetaStar (.app (.app (encBool b) x) y) (if b then y else x) := by
  cases b with
  | false =>
    simp only [encBool, cT0, Bool.false_eq_true, ↓reduceIte]
    refine .step (.appL (.beta _ _)) ?_
    have h1 : subst 0 x (.lam (.var 1)) = .lam x := by simp [subst, shift_closed hx]
    rw [h1]
    refine .step (.beta _ _) ?_
    rw [subst_closed hx]
    exact .refl x
  | true =>
    simp only [encBool, cT1, ↓reduceIte]
    refine .step (.appL (.beta _ _)) ?_
    have h1 : subst 0 x (.lam (.var 0)) = .lam (.var 0) := by simp [subst]
    rw [h1]
    refine .step (.beta _ _) ?_
    simp only [subst, Nat.lt_irrefl, ↓reduceIte]
    exact .refl y

def scottNil : LTerm := .lam (.lam (.var 0))

theorem closed_scottNil : Closed scottNil := by simp [Closed, scottNil, FVLe]

def scottCons (h t : LTerm) : LTerm :=
  .lam (.lam (.app (.app (.var 1) h) t))

theorem closed_scottCons {h t : LTerm} (hh : Closed h) (ht : Closed t) : Closed (scottCons h t) := by
  refine ⟨⟨?_, fvLe_mono hh (by omega)⟩, fvLe_mono ht (by omega)⟩
  simp [FVLe]

def encList : List Bool → LTerm
  | [] => scottNil
  | b :: bs => scottCons (encBool b) (encList bs)

theorem closed_encList (bs : List Bool) : Closed (encList bs) := by
  induction bs with
  | nil => exact closed_scottNil
  | cons b bs ih => exact closed_scottCons (closed_encBool b) ih

/-- `pProbe = λL R st. st (λh t. h (L t) (R t)) (L scottNil)`. -/
def pProbe : LTerm :=
  .lam (.lam (.lam
    (.app
      (.app (.var 0)
        (.lam (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0))) (.app (.var 3) (.var 0))))))
      (.app (.var 2) scottNil))))

theorem closed_pProbe : Closed pProbe := by
  simp only [Closed, pProbe, FVLe]
  exact ⟨⟨by omega, ⟨⟨by omega, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩⟩,
    ⟨by omega, fvLe_mono closed_scottNil (by omega)⟩⟩

/-- `qProbe = λw st. w`. -/
def qProbe : LTerm := .lam (.lam (.var 1))

theorem closed_qProbe : Closed qProbe := by simp [Closed, qProbe, FVLe]

/-! Exact `BIN_SEL_1(k, x)` Pure Closed UTLC Family. -/

def natBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1

/-- `h0Lam = λp c. ((λF. p (F T0) (F T1)) (λw. c w))`. -/
def h0Lam : LTerm :=
  .lam (.lam
    (.app
      (.lam (.app (.app (.var 2) (.app (.var 0) cT0)) (.app (.var 0) cT1)))
      (.lam (.app (.var 1) (.var 0)))))

theorem closed_h0Lam : Closed h0Lam := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [FVLe]
  · exact ⟨by simp [FVLe], fvLe_mono closed_cT0 (by omega)⟩
  · exact ⟨by simp [FVLe], fvLe_mono closed_cT1 (by omega)⟩
  · exact ⟨by simp [FVLe], by simp [FVLe]⟩

/-- `stepLam b = λh c. h (λa. h (λb'. c (if b then b' else a)))`. -/
def stepLam (b : Bool) : LTerm :=
  .lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.lam (.app (.var 2) (if b then .var 0 else .var 1)))))))

theorem closed_stepLam (b : Bool) : Closed (stepLam b) := by
  cases b <;> simp [Closed, stepLam, FVLe]

theorem termSize_stepLam (b : Bool) : termSize (stepLam b) = 11 := by
  cases b <;> rfl

/-- Nested sharing `let`-chain `binSelChain k x m`:
    Has ONLY `var 0` free (`FVLe 1 (binSelChain k x m)` for all `m`)!
    `((λh_0. ((λh_1. ... h_k ...) (step_{b_0} h_0))) (h0Lam p))`. -/
def binSelChain (k x : Nat) : Nat → LTerm
  | 0 => .var 0
  | m + 1 =>
    let bitIdx := k - (m + 1)
    .app (.lam (binSelChain k x m)) (.app (stepLam (natBit x bitIdx)) (.var 0))

theorem fvLe1_binSelChain (k x m : Nat) : FVLe 1 (binSelChain k x m) := by
  induction m with
  | zero => simp [binSelChain, FVLe]
  | succ m ih =>
    simp only [binSelChain, FVLe]
    exact ⟨fvLe_mono ih (by omega), fvLe_mono (closed_stepLam _) (by omega), by omega⟩

/-- Exact pure closed UTLC term `BIN_SEL_1(k, x)`:
    `λp q. (((λh_0. ((λh_1. ... h_k ...) (step_{b_0} h_0))) (h0Lam p)) (λw. q w))`. -/
def binSelTerm (k x : Nat) : LTerm :=
  .lam (.lam
    (.app
      (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1)))
      (.lam (.app (.var 1) (.var 0)))))

/-- **Theorem 1.1 (`theorem_binSelTerm_closed` `[机证]`):**
    Every term `binSelTerm k x` in the `BIN_SEL_1` family is 100% pure closed UTLC! -/
theorem theorem_binSelTerm_closed (k x : Nat) : Closed (binSelTerm k x) := by
  unfold Closed binSelTerm
  simp only [FVLe]
  refine ⟨⟨fvLe_mono (fvLe1_binSelChain k x k) (by omega),
    fvLe_mono closed_h0Lam (by omega), by omega⟩, by omega, by omega⟩

/-- **Theorem 1.2 (`theorem_binSelTerm_size_linear` `[机证]`):**
    `binSelTerm k x` has strictly linear AST size `15 * k + 33` (uniform across all `x : Fin (2 ^ k)`). -/
theorem theorem_binSelTerm_size_linear (k x : Nat) :
    termSize (binSelTerm k x) = 15 * k + 33 := by
  have haux : ∀ m, termSize (binSelChain k x m) = 15 * m + 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [binSelChain, termSize, termSize_stepLam, ih]
      omega
  have hh0 : termSize h0Lam = 21 := rfl
  simp only [binSelTerm, termSize, haux, hh0]
  omega

/-! ============================================================================
    PART 2 — Exact Pure β-Reduction Indicator Theorem (`BIN_SEL_1` Probes)
    ============================================================================ -/

/-- Closed iterated continuation transformer `hIter m x`. -/
def hIter : Nat → Nat → LTerm
  | 0, _ => .app h0Lam pProbe
  | m + 1, x => .app (stepLam (natBit x m)) (hIter m x)

theorem closed_hIter (m x : Nat) : Closed (hIter m x) := by
  induction m with
  | zero => exact ⟨closed_h0Lam, closed_pProbe⟩
  | succ m ih => exact ⟨closed_stepLam _, ih⟩

theorem beta_unroll_chain (k x m : Nat) (hm : m ≤ k) :
    BetaStar (subst 0 (hIter (k - m) x) (binSelChain k x m)) (hIter k x) := by
  induction m with
  | zero =>
    simp only [binSelChain, Nat.sub_zero, subst, Nat.lt_irrefl, ↓reduceIte]
    exact .refl _
  | succ m ih =>
    simp only [binSelChain, subst, Nat.lt_irrefl, ↓reduceIte, subst_closed (closed_stepLam _)]
    have hfv : subst 1 (shift 1 0 (hIter (k - (m + 1)) x)) (binSelChain k x m) = binSelChain k x m :=
      subst_of_fvLe (fvLe1_binSelChain k x m) (Nat.le_refl 1)
    rw [hfv]
    have hidx : k - (m + 1) + 1 = k - m := by omega
    have hstep : BetaStep
        (.app (.lam (binSelChain k x m))
          (.app (stepLam (natBit x (k - (m + 1)))) (hIter (k - (m + 1)) x)))
        (subst 0 (hIter (k - m) x) (binSelChain k x m)) := by
      have heq : hIter (k - m) x = .app (stepLam (natBit x (k - (m + 1)))) (hIter (k - (m + 1)) x) := by
        rw [← hidx]; rfl
      rw [heq]
      exact .beta _ _
    exact .step hstep (ih (by omega))

theorem beta_binSelTerm_unroll (k x : Nat) :
    BetaStar
      (.app (.app (binSelTerm k x) pProbe) qProbe)
      (.app (hIter k x) (.lam (.app qProbe (.var 0)))) := by
  unfold binSelTerm
  have hsub2 : subst 2 pProbe (binSelChain k x k) = binSelChain k x k :=
    subst_of_fvLe (fvLe1_binSelChain k x k) (by omega)
  have hsub1 : subst 1 qProbe (binSelChain k x k) = binSelChain k x k :=
    subst_of_fvLe (fvLe1_binSelChain k x k) (by omega)
  -- Step 1: β-reduce `λp` with `pProbe`
  refine .step (.appL (.beta _ _)) ?_
  have hs1 : subst 0 pProbe
      (.lam (.app (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1)))
        (.lam (.app (.var 1) (.var 0))))) =
      .lam (.app (.app (.lam (binSelChain k x k)) (.app h0Lam pProbe))
        (.lam (.app (.var 1) (.var 0)))) := by
    simp [subst, shift_closed closed_pProbe, hsub2, subst_closed closed_h0Lam]
  rw [hs1]
  -- Step 2: β-reduce `λq` with `qProbe`
  refine .step (.beta _ _) ?_
  have hs2 : subst 0 qProbe
      (.app (.app (.lam (binSelChain k x k)) (.app h0Lam pProbe))
        (.lam (.app (.var 1) (.var 0)))) =
      .app (.app (.lam (binSelChain k x k)) (hIter 0 x))
        (.lam (.app qProbe (.var 0))) := by
    simp [hIter, subst, shift_closed closed_qProbe, hsub1,
      subst_closed closed_h0Lam, subst_closed closed_pProbe]
  rw [hs2]
  -- Step 3: β-reduce `λh_0` with `hIter 0 x`
  refine BetaStar.appL ?_
  refine .step (.beta _ _) ?_
  have hunroll := beta_unroll_chain k x k (Nat.le_refl k)
  simpa only [Nat.sub_self] using hunroll

/-- Exact 1-step list consumption by `pProbe`:
    `pProbe L R (encList (b :: rest)) →_β* (if b then R else L) (encList rest)`. -/
theorem beta_pProbe_cons {L R : LTerm} (hL : Closed L) (hR : Closed R) (b : Bool) (rest : List Bool) :
    BetaStar (.app (.app (.app pProbe L) R) (encList (b :: rest)))
      (.app (if b then R else L) (encList rest)) := by
  let fCons : LTerm := .lam (.lam (.app (.app (.var 1) (.app L (.var 0))) (.app R (.var 0))))
  have hcl_fCons : Closed fCons := by
    simp only [Closed, fCons, FVLe]
    exact ⟨⟨by omega, fvLe_mono hL (by omega), by omega⟩, fvLe_mono hR (by omega), by omega⟩
  have hcl_lst : Closed (encList (b :: rest)) := closed_encList (b :: rest)
  -- Step 1..3: β-reduce `pProbe L R (encList (b :: rest))`
  unfold pProbe
  refine .step (.appL (.appL (.beta _ _))) ?_
  have hs1 : subst 0 L (.lam (.lam (.app (.app (.var 0)
        (.lam (.lam (.app (.app (.var 1) (.app (.var 4) (.var 0))) (.app (.var 3) (.var 0))))))
      (.app (.var 2) scottNil)))) =
      .lam (.lam (.app (.app (.var 0)
        (.lam (.lam (.app (.app (.var 1) (.app L (.var 0))) (.app (.var 3) (.var 0))))))
      (.app L scottNil))) := by
    simp [subst, shift_closed hL, subst_closed closed_scottNil]
  rw [hs1]
  refine .step (.appL (.beta _ _)) ?_
  have hs2 : subst 0 R (.lam (.app (.app (.var 0)
        (.lam (.lam (.app (.app (.var 1) (.app L (.var 0))) (.app (.var 3) (.var 0))))))
      (.app L scottNil))) =
      .lam (.app (.app (.var 0) fCons) (.app L scottNil)) := by
    simp [fCons, subst, shift_closed hR, subst_closed hL, subst_closed closed_scottNil]
  rw [hs2]
  refine .step (.beta _ _) ?_
  have hs3 : subst 0 (encList (b :: rest)) (.app (.app (.var 0) fCons) (.app L scottNil)) =
      .app (.app (scottCons (encBool b) (encList rest)) fCons) (.app L scottNil) := by
    simp [encList, subst, subst_closed hcl_fCons, subst_closed hL, subst_closed closed_scottNil]
  rw [hs3]
  -- Step 4..5: β-reduce `scottCons (encBool b) (encList rest) fCons (L scottNil)`
  unfold scottCons
  refine .step (.appL (.beta _ _)) ?_
  have hs4 : subst 0 fCons (.lam (.app (.app (.var 1) (encBool b)) (encList rest))) =
      .lam (.app (.app fCons (encBool b)) (encList rest)) := by
    simp [subst, shift_closed hcl_fCons, subst_closed (closed_encBool b), subst_closed (closed_encList rest)]
  rw [hs4]
  refine .step (.beta _ _) ?_
  have hs5 : subst 0 (.app L scottNil) (.app (.app fCons (encBool b)) (encList rest)) =
      .app (.app fCons (encBool b)) (encList rest) := by
    simp [subst, subst_closed hcl_fCons, subst_closed (closed_encBool b), subst_closed (closed_encList rest)]
  rw [hs5]
  -- Step 6..7: β-reduce `fCons (encBool b) (encList rest)`
  dsimp only [fCons]
  refine .step (.appL (.beta _ _)) ?_
  have hs6 : subst 0 (encBool b) (.lam (.app (.app (.var 1) (.app L (.var 0))) (.app R (.var 0)))) =
      .lam (.app (.app (encBool b) (.app L (.var 0))) (.app R (.var 0))) := by
    simp [subst, shift_closed (closed_encBool b), subst_closed hL, subst_closed hR]
  rw [hs6]
  refine .step (.beta _ _) ?_
  have hs7 : subst 0 (encList rest) (.app (.app (encBool b) (.app L (.var 0))) (.app R (.var 0))) =
      .app (.app (encBool b) (.app L (encList rest))) (.app R (encList rest)) := by
    simp [subst, subst_closed (closed_encBool b), subst_closed hL, subst_closed hR]
  rw [hs7]
  -- Step 8: `encBool b (L (encList rest)) (R (encList rest))`
  have hcl_Lx : Closed (.app L (encList rest)) := ⟨hL, closed_encList rest⟩
  have hb := beta_encBool b hcl_Lx (y := .app R (encList rest))
  cases b <;> simpa using hb

/-- Base case `m = 0`: `h0Lam pProbe c (encList (b :: rest)) →_β* c (encBool b) (encList rest)`. -/
theorem beta_hIter_zero {x : Nat} {c : LTerm} (hc : Closed c) (b : Bool) (rest : List Bool) :
    BetaStar (.app (.app (hIter 0 x) c) (encList (b :: rest)))
      (.app (.app c (encBool b)) (encList rest)) := by
  let fW : LTerm := .lam (.app c (.var 0))
  simp only [hIter, h0Lam]
  refine .step (.appL (.appL (.beta _ _))) ?_
  have hs1 : subst 0 pProbe (.lam (.app
        (.lam (.app (.app (.var 2) (.app (.var 0) cT0)) (.app (.var 0) cT1)))
        (.lam (.app (.var 1) (.var 0))))) =
      .lam (.app
        (.lam (.app (.app pProbe (.app (.var 0) cT0)) (.app (.var 0) cT1)))
        (.lam (.app (.var 1) (.var 0)))) := by
    simp [subst, shift_closed closed_pProbe, subst_closed closed_cT0, subst_closed closed_cT1]
  rw [hs1]
  refine .step (.appL (.beta _ _)) ?_
  have hs2 : subst 0 c (.app
        (.lam (.app (.app pProbe (.app (.var 0) cT0)) (.app (.var 0) cT1)))
        (.lam (.app (.var 1) (.var 0)))) =
      .app (.lam (.app (.app pProbe (.app (.var 0) cT0)) (.app (.var 0) cT1))) fW := by
    simp [fW, subst, shift_closed hc, subst_closed closed_pProbe, subst_closed closed_cT0, subst_closed closed_cT1]
  rw [hs2]
  refine .step (.appL (.beta _ _)) ?_
  have hs3 : subst 0 fW (.app (.app pProbe (.app (.var 0) cT0)) (.app (.var 0) cT1)) =
      .app (.app pProbe (.app fW cT0)) (.app fW cT1) := by
    simp [subst, subst_closed closed_pProbe, subst_closed closed_cT0, subst_closed closed_cT1]
  rw [hs3]
  have hL_step : BetaStep (.app fW cT0) (.app c cT0) := by
    have h := BetaStep.beta (.app c (.var 0)) cT0
    simpa [fW, subst, subst_closed hc] using h
  have hR_step : BetaStep (.app fW cT1) (.app c cT1) := by
    have h := BetaStep.beta (.app c (.var 0)) cT1
    simpa [fW, subst, subst_closed hc] using h
  refine .step (.appL (.appL (.appR hL_step))) ?_
  refine .step (.appL (.appR hR_step)) ?_
  have hp := beta_pProbe_cons (L := .app c cT0) (R := .app c cT1)
    ⟨hc, closed_cT0⟩ ⟨hc, closed_cT1⟩ b rest
  cases b <;> simpa [encBool] using hp

/-- Exact `List.getD` split helper for `left ++ right`. -/
theorem list_getD_append_exact (left right : List Bool) (i : Nat) :
    (left ++ right).getD i false =
      if i < left.length then left.getD i false else right.getD (i - left.length) false := by
  induction left generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih i]
      by_cases hlt : i < as.length
      · simp [hlt, show i + 1 < as.length + 1 by omega]
      · simp [hlt, show ¬(i + 1 < as.length + 1) by omega]

theorem mod_pow2_succ (x k : Nat) :
    x % 2 ^ (k + 1) = (if natBit x k then 2 ^ k else 0) + x % 2 ^ k := by
  unfold natBit
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  let q := x / 2 ^ k
  have hdiv : x = 2 ^ k * q + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
  have hq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hrem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hpos
  have hmul2 : 2 ^ k * (2 * (q / 2)) = 2 ^ (k + 1) * (q / 2) := by
    rw [hpow, Nat.mul_assoc]
  have hbit : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hbit with h0 | h1
  · simp only [q] at h0
    simp only [h0, beq_iff_eq, show ¬((0 : Nat) = 1) by omega, ↓reduceIte, Nat.zero_add]
    have hq0 : q = 2 * (q / 2) := by omega
    have h1' : 2 ^ k * q = 2 ^ k * (2 * (q / 2)) := congrArg (2 ^ k * ·) hq0
    have hx : x = 2 ^ (k + 1) * (q / 2) + x % 2 ^ k := by omega
    conv => lhs; rw [hx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  · simp only [q] at h1
    simp only [h1, beq_self_eq_true, ↓reduceIte]
    have hq1 : q = 2 * (q / 2) + 1 := by omega
    have h1' : 2 ^ k * q = 2 ^ k * (2 * (q / 2)) + 2 ^ k := by
      calc 2 ^ k * q = 2 ^ k * (2 * (q / 2) + 1) := congrArg (2 ^ k * ·) hq1
        _ = 2 ^ k * (2 * (q / 2)) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    have hx : x = 2 ^ (k + 1) * (q / 2) + (2 ^ k + x % 2 ^ k) := by omega
    conv => lhs; rw [hx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow]; omega)]

/-- Helper reducing `stepLam bk hk c →_β* hk (λa. hk (λb'. c (if bk then b' else a)))`. -/
theorem beta_stepLam_app (bk : Bool) {hk c : LTerm} (hhk : Closed hk) (hc : Closed c) :
    BetaStar (.app (.app (stepLam bk) hk) c)
      (.app hk (.lam (.app hk (.lam (.app c (if bk then .var 0 else .var 1)))))) := by
  unfold stepLam
  refine .step (.appL (.beta _ _)) ?_
  have hs1 : subst 0 hk
      (.lam (.app (.var 1) (.lam (.app (.var 2) (.lam (.app (.var 2) (if bk then .var 0 else .var 1))))))) =
      .lam (.app hk (.lam (.app hk (.lam (.app (.var 2) (if bk then .var 0 else .var 1)))))) := by
    cases bk <;> simp [subst, shift_closed hhk]
  rw [hs1]
  refine .step (.beta _ _) ?_
  have hs2 : subst 0 c
      (.app hk (.lam (.app hk (.lam (.app (.var 2) (if bk then .var 0 else .var 1)))))) =
      .app hk (.lam (.app hk (.lam (.app c (if bk then .var 0 else .var 1))))) := by
    cases bk <;> simp [subst, shift_closed hc, subst_closed hhk]
  rw [hs2]
  exact .refl _

/-- **Core Inductive Lemma (`beta_hIter` `[机证]`):**
    For ALL `k`, ALL `x : Nat`, ALL closed continuations `c`, and ALL lists `pref, rest` with
    `pref.length = 2 ^ k`:
    `hIter k x c (encList (pref ++ rest)) →_β* c (encBool (pref.getD (x % 2^k) false)) (encList rest)`! -/
theorem beta_hIter (k x : Nat) :
    ∀ (c : LTerm), Closed c →
      ∀ (pref rest : List Bool), pref.length = 2 ^ k →
        BetaStar (.app (.app (hIter k x) c) (encList (pref ++ rest)))
          (.app (.app c (encBool (pref.getD (x % 2 ^ k) false))) (encList rest)) := by
  induction k with
  | zero =>
    intro c hc pref rest hlen
    cases pref with
    | nil => simp at hlen
    | cons b bs =>
      cases bs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [Nat.pow_zero, Nat.mod_one, List.singleton_append, List.getD_cons_zero]
        exact beta_hIter_zero hc b rest
  | succ k ih =>
    intro c hc pref rest hlen
    let left := pref.take (2 ^ k)
    let right := pref.drop (2 ^ k)
    have hsplit : pref = left ++ right := (List.take_append_drop (2 ^ k) pref).symm
    have hlenL : left.length = 2 ^ k := by
      simp only [left, List.length_take, hlen, Nat.pow_succ]; omega
    have hlenR : right.length = 2 ^ k := by
      simp only [right, List.length_drop, hlen, Nat.pow_succ]; omega
    rw [hsplit, List.append_assoc]
    let bk := natBit x k
    let hk := hIter k x
    have hcl_hk : Closed hk := closed_hIter k x
    let c1 : LTerm := .lam (.app hk (.lam (.app c (if bk then .var 0 else .var 1))))
    have hcl_c1 : Closed c1 := by
      simp only [Closed, c1, FVLe]
      refine ⟨fvLe_mono hcl_hk (by omega), fvLe_mono hc (by omega), ?_⟩
      cases bk <;> simp [FVLe]
    -- Step 1: β-reduce `hIter (k+1) x c = stepLam bk hk c →_β* hk c1`
    refine (BetaStar.appL (beta_stepLam_app bk hcl_hk hc)).trans ?_
    -- Step 2: IH on `left` with `c1`
    refine (ih c1 hcl_c1 left (right ++ rest) hlenL).trans ?_
    -- Step 3: β-reduce `c1 (encBool aVal)`
    let aVal := left.getD (x % 2 ^ k) false
    let bVal := right.getD (x % 2 ^ k) false
    refine .step (.appL (.beta _ _)) ?_
    let c2 : LTerm := .lam (.app c (if bk then .var 0 else encBool aVal))
    have hcl_c2 : Closed c2 := by
      simp only [Closed, c2, FVLe]
      refine ⟨fvLe_mono hc (by omega), ?_⟩
      cases bk
      · exact fvLe_mono (closed_encBool aVal) (by omega)
      · simp [FVLe]
    have hsub_c1 :
        subst 0 (encBool aVal) (.app hk (.lam (.app c (if bk then .var 0 else .var 1)))) =
        .app hk c2 := by
      cases hbk : bk <;> simp [c2, hbk, subst, shift_closed (closed_encBool aVal), subst_closed hcl_hk, subst_closed hc]
    rw [hsub_c1]
    -- Step 4: IH on `right` with `c2`
    refine (ih c2 hcl_c2 right rest hlenR).trans ?_
    -- Step 5: β-reduce `c2 (encBool bVal)`
    refine .step (.appL (.beta _ _)) ?_
    have hsub_c2 :
        subst 0 (encBool bVal) (.app c (if bk then .var 0 else encBool aVal)) =
        .app c (encBool (if bk then bVal else aVal)) := by
      cases bk <;> simp [subst, subst_closed hc, subst_closed (closed_encBool aVal)]
    rw [hsub_c2]
    have hget : (left ++ right).getD (x % 2 ^ (k + 1)) false = if bk then bVal else aVal := by
      rw [list_getD_append_exact, hlenL, mod_pow2_succ]
      have hrem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by omega))
      cases hbk : bk
      · simp only [bk] at hbk
        simp [hbk, hrem, aVal]
      · simp only [bk] at hbk
        have hnotlt : ¬(2 ^ k + x % 2 ^ k < 2 ^ k) := by omega
        have hsub : 2 ^ k + x % 2 ^ k - 2 ^ k = x % 2 ^ k := by omega
        simp [hbk, hnotlt, hsub, bVal]
    rw [hget]
    exact .refl _

/-- Indicator Boolean list of length `n` with `true` at position `j` and `false` elsewhere. -/
def indicatorListAux : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | rem + 1, pos, j => (pos == j) :: indicatorListAux rem (pos + 1) j

def indicatorList (n j : Nat) : List Bool := indicatorListAux n 0 j

theorem indicatorListAux_length (rem pos j : Nat) :
    (indicatorListAux rem pos j).length = rem := by
  induction rem generalizing pos with
  | zero => rfl
  | succ rem ih => simp [indicatorListAux, ih]

theorem indicatorList_length (n j : Nat) : (indicatorList n j).length = n :=
  indicatorListAux_length n 0 j

theorem indicatorListAux_getD (rem pos j idx : Nat) (hidx : idx < rem) :
    (indicatorListAux rem pos j).getD idx false = ((pos + idx) == j) := by
  induction rem generalizing pos idx with
  | zero => omega
  | succ rem ih =>
    cases idx with
    | zero => simp [indicatorListAux]
    | succ idx =>
      simp only [indicatorListAux, List.getD_cons_succ]
      rw [ih (pos + 1) idx (by omega)]
      have heq : pos + 1 + idx = pos + (idx + 1) := by omega
      rw [heq]

theorem indicatorList_getD (n j idx : Nat) (hidx : idx < n) :
    (indicatorList n j).getD idx false = (idx == j) := by
  unfold indicatorList
  rw [indicatorListAux_getD n 0 j idx hidx, Nat.zero_add]

/-- Legal closed-λ probe application `probeApp k x j = binSelTerm k x pProbe qProbe (encList (indicatorList (2^k) j))`. -/
def probeApp (k x j : Nat) : LTerm :=
  .app (.app (.app (binSelTerm k x) pProbe) qProbe) (encList (indicatorList (2 ^ k) j))

theorem closed_probeApp (k x j : Nat) : Closed (probeApp k x j) :=
  ⟨⟨⟨theorem_binSelTerm_closed k x, closed_pProbe⟩, closed_qProbe⟩, closed_encList _⟩

/-- **Theorem 2.1 (`theorem_binSelTerm_exact_indicator_beta` `[机证]`):**
    For ALL `k : Nat`, ALL `x j : Fin (2 ^ k)`, plugging the pure closed UTLC term `binSelTerm k x`
    into the legal closed-λ probe context `probeApp k x j` β-reduces to:
    - `cT1` (`λa b. b`) iff `x = j`,
    - `cT0` (`λa b. a`) iff `x ≠ j`! -/
theorem theorem_binSelTerm_exact_indicator_beta (k : Nat) (x j : Fin (2 ^ k)) :
    BetaStar (probeApp k x.val j.val) (if x.val = j.val then cT1 else cT0) := by
  unfold probeApp
  refine (BetaStar.appL (beta_binSelTerm_unroll k x.val)).trans ?_
  let qWrap : LTerm := .lam (.app qProbe (.var 0))
  have hcl_qWrap : Closed qWrap := ⟨fvLe_mono closed_qProbe (by omega), by simp [FVLe]⟩
  have hlst : indicatorList (2 ^ k) j.val = indicatorList (2 ^ k) j.val ++ [] := by simp
  rw [hlst]
  refine (beta_hIter k x.val qWrap hcl_qWrap (indicatorList (2 ^ k) j.val) []
    (indicatorList_length (2 ^ k) j.val)).trans ?_
  rw [Nat.mod_eq_of_lt x.isLt, indicatorList_getD (2 ^ k) j.val x.val x.isLt]
  let resB := (x.val == j.val)
  refine .step (.appL (.beta _ _)) ?_
  have hsq : subst 0 (encBool resB) (.app qProbe (.var 0)) = .app qProbe (encBool resB) := by
    simp [subst, subst_closed closed_qProbe]
  rw [hsq]
  have hq : BetaStar (.app (.app qProbe (encBool resB)) (encList [])) (encBool resB) := by
    have h := beta_encBool false (closed_encBool resB) (y := encList [])
    simpa [qProbe, encBool, cT0] using h
  refine hq.trans ?_
  by_cases heq : x.val = j.val
  · simp [resB, heq, encBool]
    exact .refl _
  · simp [resB, heq, encBool]
    exact .refl _

/-! ============================================================================
    PART 3 — Exact Pure-`F+` `CanonPoint`: `beta` Case B Lift & `dupPos` Bit-Stack
    ============================================================================ -/

def stripOnes : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let r := stripOnes bs
    if b && r.isEmpty then [] else b :: r

theorem stripOnes_idempotent (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b bs ih =>
    simp only [stripOnes]
    cases h : (b && (stripOnes bs).isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte, stripOnes, ih]
      cases b with
      | false => simp
      | true =>
        simp only [Bool.true_and] at h
        simp [h]
    · rfl

theorem canon_of_cons_false {bs : List Bool} (h : stripOnes (false :: bs) = false :: bs) :
    stripOnes bs = bs := by
  simp only [stripOnes, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
  exact h

theorem canon_of_cons_true {bs : List Bool} (h : stripOnes (true :: bs) = true :: bs) :
    bs ≠ [] ∧ stripOnes bs = bs := by
  simp only [stripOnes, Bool.true_and] at h
  cases he : (stripOnes bs).isEmpty
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
    refine ⟨?_, h⟩
    intro hnil; subst hnil; simp [stripOnes] at he
  · simp only [he, ↓reduceIte] at h
    exact List.noConfusion h

structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq

theorem CanonPoint.ext' {p q : CanonPoint} (hs : p.slot = q.slot) (hstk : p.stk = q.stk) : p = q := by
  cases p; cases q
  simp only at hs hstk
  subst hs; subst hstk
  rfl

structure Gen where
  m   : Nat
  inv : Bool
  deriving Repr, DecidableEq

def evalStepFwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    match p.stk, p.canon with
    | [], _ => ⟨m + 1, [], rfl⟩
    | false :: bs, h => ⟨m, bs, canon_of_cons_false h⟩
    | true :: bs, h => ⟨m + 1, bs, (canon_of_cons_true h).2⟩
  else ⟨p.slot + 1, p.stk, p.canon⟩

def evalStepBwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    ⟨m, stripOnes (false :: p.stk), stripOnes_idempotent _⟩
  else if p.slot = m + 1 then
    ⟨m, stripOnes (true :: p.stk), stripOnes_idempotent _⟩
  else ⟨p.slot - 1, p.stk, p.canon⟩

def evalGen (g : Gen) (p : CanonPoint) : CanonPoint :=
  if g.inv then evalStepBwd g.m p else evalStepFwd g.m p

def evalWord : List Gen → CanonPoint → CanonPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

def liftWord (w : List Gen) (d : Nat) : List Gen :=
  w.map (fun g => { g with m := g.m + d })

theorem evalWord_append (w1 w2 : List Gen) (p : CanonPoint) :
    evalWord (w1 ++ w2) p = evalWord w2 (evalWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord, ih]

theorem evalGen_lift (g : Gen) (d : Nat) (p : CanonPoint) :
    evalGen { g with m := g.m + d } p =
      if p.slot < d then p
      else
        let r := evalGen g ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  rcases g with ⟨m, inv⟩
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < d
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv <;> simp [evalStepFwd, evalStepBwd, show s < m + d by omega]
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte, evalStepFwd]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp only [h1, h1', ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl
      · by_cases h2 : s = m + d
        · subst h2
          simp only [Nat.lt_irrefl, Nat.add_sub_cancel, ↓reduceIte]
          cases stk with
          | nil => exact CanonPoint.ext' (by dsimp only; omega) rfl
          | cons b bs =>
            cases b
            · exact CanonPoint.ext' rfl rfl
            · exact CanonPoint.ext' (by dsimp only; omega) rfl
        · have h1' : ¬(s - d < m) := by omega
          have h2' : ¬(s - d = m) := by omega
          simp only [h1, h2, h1', h2', ↓reduceIte]
          exact CanonPoint.ext' (by dsimp only; omega) rfl
    · simp only [↓reduceIte, evalStepBwd]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp only [h1, h1', ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl
      · by_cases h2 : s = m + d
        · subst h2
          simp only [Nat.lt_irrefl, Nat.add_sub_cancel, ↓reduceIte]
        · by_cases h3 : s = m + d + 1
          · subst h3
            have hsub : m + d + 1 - d = m + 1 := by omega
            simp only [show ¬(m + d + 1 < m + d) by omega, show ¬(m + d + 1 = m + d) by omega,
              hsub, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
          · have h1' : ¬(s - d < m) := by omega
            have h2' : ¬(s - d = m) := by omega
            have h3' : ¬(s - d = m + 1) := by omega
            simp only [h1, h2, h3, h1', h2', h3', ↓reduceIte]
            exact CanonPoint.ext' (by dsimp only; omega) rfl

theorem evalWord_lift (w : List Gen) (d : Nat) (p : CanonPoint) :
    evalWord (liftWord w d) p =
      if p.slot < d then p
      else
        let r := evalWord w ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  induction w generalizing p with
  | nil =>
    by_cases h : p.slot < d
    · simp [liftWord, evalWord, h]
    · simp only [liftWord, List.map_nil, evalWord, h, ↓reduceIte]
      exact CanonPoint.ext' (by dsimp only; omega) rfl
  | cons g gs ih =>
    simp only [liftWord, List.map_cons, evalWord]
    rw [evalGen_lift]
    by_cases h : p.slot < d
    · simp only [h, ↓reduceIte]
      change evalWord (liftWord gs d) p = p
      rw [ih p]; simp [h]
    · simp only [h, ↓reduceIte]
      let r1 := evalGen g ⟨p.slot - d, p.stk, p.canon⟩
      change evalWord (liftWord gs d) ⟨r1.slot + d, r1.stk, r1.canon⟩ = _
      rw [ih ⟨r1.slot + d, r1.stk, r1.canon⟩]
      have hnot : ¬(r1.slot + d < d) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
      rfl

/-- Exact S8S10 `beta` (`lam >< app`) wire rule (`ls10_fused_proto.py` lines 2403–2407):
    - If `w_ab (0, [])` has `slot = 0`: `x_0^{-1} · w_ab`
    - If `w_ab (0, [])` has `slot ≥ 1`: `lift(w_ab, 1) · x_0^{-1}` (Case B!). -/
def s8s10BetaWire (w_ab : List Gen) : List Gen :=
  if (evalWord w_ab ⟨0, [], rfl⟩).slot = 0 then
    ⟨0, true⟩ :: w_ab
  else
    liftWord w_ab 1 ++ [⟨0, true⟩]

/-- **Theorem 3.1 (`theorem_betaCaseB_lifts_F01Cpt_into_UpRay1` `[机证]`):**
    Let `w` be ANY `F_{(0,1)}^{cpt}` weight (fixing `(0, [])` and preserving slot `0`).
    Composing `w` with `x_0^{+1}` triggers S8S10 `beta` Case B (`slot = 1 ≠ 0`), lifting `w`'s
    action out of `(0, 1)` into `UpRay 1` (`slot 1`):
    for any `p_0 = (0, stk)` whose image `w(p_0) = (0, true :: bs)` lies in `[1/2, 1)`,
    `s8s10BetaWire (w ++ [x_0])` maps `(1, stk) ∈ UpRay 1` directly to `(1, bs) ∈ UpRay 1`!
    Formally explains how `NONID_B1(x)` lifts `B_b(x)` into `UpRay 1` on `B = 1` wire! -/
theorem theorem_betaCaseB_lifts_F01Cpt_into_UpRay1
    (w : List Gen)
    (hfix0 : evalWord w ⟨0, [], rfl⟩ = ⟨0, [], rfl⟩)
    (stk bs : List Bool) (hcan : stripOnes stk = stk)
    (hcan_t : stripOnes (true :: bs) = true :: bs)
    (himg : evalWord w ⟨0, stk, hcan⟩ = ⟨0, true :: bs, hcan_t⟩) :
    evalWord (s8s10BetaWire (w ++ [⟨0, false⟩])) ⟨1, stk, hcan⟩ =
      ⟨1, bs, (canon_of_cons_true hcan_t).2⟩ := by
  have hiv0 : evalWord (w ++ [⟨0, false⟩]) ⟨0, [], rfl⟩ = ⟨1, [], rfl⟩ := by
    rw [evalWord_append, hfix0]
    rfl
  have hbeta : s8s10BetaWire (w ++ [⟨0, false⟩]) =
      liftWord (w ++ [⟨0, false⟩]) 1 ++ [⟨0, true⟩] := by
    unfold s8s10BetaWire
    rw [hiv0]
    simp
  have hinner : evalWord (w ++ [⟨0, false⟩]) ⟨0, stk, hcan⟩ =
      ⟨1, bs, (canon_of_cons_true hcan_t).2⟩ := by
    rw [evalWord_append, himg]
    simp [evalWord, evalGen, evalStepFwd]
  rw [hbeta, evalWord_append, evalWord_lift]
  simp only [show ¬(1 < 1) by omega, Nat.sub_self, ↓reduceIte]
  have hpt :
      (⟨(evalWord (w ++ [⟨0, false⟩]) ⟨0, stk, hcan⟩).slot + 1,
        (evalWord (w ++ [⟨0, false⟩]) ⟨0, stk, hcan⟩).stk,
        (evalWord (w ++ [⟨0, false⟩]) ⟨0, stk, hcan⟩).canon⟩ : CanonPoint) =
      ⟨2, bs, (canon_of_cons_true hcan_t).2⟩ := by
    apply CanonPoint.ext'
    · rw [hinner]
    · rw [hinner]
  rw [hpt]
  simp [evalWord, evalGen, evalStepBwd]

/-- Exact prefix-free `001`/`01` dyadic bit-stack encoding matching `BIN_SEL_1`'s single
    varying `dupPos` node (`node 11.iv`, verified for `k = 2..6, 10, 20`):
    - Each intermediate bit encodes as `[false, false, true]` (`"001"`) vs `[false, true]` (`"01"`),
    - Terminated by `[false]` (`"0"`), so `stripOnes` is ALWAYS canonical (`trail_ones = 0`)! -/
def dupPosStackCode : List Bool → List Bool
  | [] => [false]
  | false :: rest => false :: false :: true :: dupPosStackCode rest
  | true  :: rest => false :: true  :: dupPosStackCode rest

theorem dupPosStackCode_canon (bs : List Bool) :
    stripOnes (dupPosStackCode bs) = dupPosStackCode bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [dupPosStackCode, stripOnes, ih, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and]
      have hne : (dupPosStackCode rest).isEmpty = false := by
        cases rest with
        | nil => rfl
        | cons b' _ => cases b' <;> rfl
      simp [hne]
    | true =>
      simp only [dupPosStackCode, stripOnes, ih, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and]
      have hne : (dupPosStackCode rest).isEmpty = false := by
        cases rest with
        | nil => rfl
        | cons b' _ => cases b' <;> rfl
      simp [hne]

theorem dupPosStackCode_length_le (bs : List Bool) :
    (dupPosStackCode bs).length ≤ 3 * bs.length + 1 := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [dupPosStackCode, List.length_cons] <;> omega

/-- **Theorem 3.2 (`theorem_binSel_dupPos_bitstack_injective` `[机证]`):**
    The `001`/`01` dyadic bit-stack encoding on a single `dupPos` `CanonPoint` is 100% injective
    with canonical stack length `≤ 3 * m + 1`, explaining how ONE `dupPos` node in `BIN_SEL_1`
    carries `2^{k-1}` distinct `UpRay 1` points `(slot ∈ {1, 2}, stk)`! -/
theorem theorem_binSel_dupPos_bitstack_injective {bs1 bs2 : List Bool}
    (heq : dupPosStackCode bs1 = dupPosStackCode bs2) : bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons b2 r2 => cases b2 <;> simp [dupPosStackCode] at heq
  | cons b1 r1 ih =>
    cases bs2 with
    | nil => cases b1 <;> simp [dupPosStackCode] at heq
    | cons b2 r2 =>
      cases b1 <;> cases b2 <;> simp [dupPosStackCode] at heq
      · exact congrArg (List.cons false) (ih heq)
      · exact congrArg (List.cons true) (ih heq)

/-! ============================================================================
    PART 4 — Unconditional Impossibility of Representation-Independent `Model W3`
             on Pure Closed UTLC (`[机证]`)
    ============================================================================ -/

/-- Two snapshots in a family `sem : Fin M → Ctx → Obs` are pairwise future-distinguishable
    iff every distinct pair `i ≠ j` is separated by some legal probe context `c : Ctx`. -/
def PairwiseFutureDistinguishable {M : Nat} {Ctx Obs : Type} (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ i j : Fin M, i ≠ j → ∃ c : Ctx, sem i c ≠ sem j c

/-- Fully representation-independent pointer-free local machine with `S` total region states. -/
structure RepIndependentLocalMachine (M S : Nat) (Ctx Obs : Type) where
  encode : Fin M → Fin S
  eval   : Fin S → Ctx → Obs

def RepIndependentLocalMachine.Sound {M S : Nat} {Ctx Obs : Type}
    (mach : RepIndependentLocalMachine M S Ctx Obs) (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ (i : Fin M) (c : Ctx), mach.eval (mach.encode i) c = sem i c

private theorem pigeonhole_fin :
    ∀ {m n : Nat}, m < n → ∀ (f : Fin n → Fin m), ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro m n
  induction n generalizing m with
  | zero => intro h; omega
  | succ n ih =>
    intro hlt f
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hdec : (∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last) ∨
          (∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last) := by
        have hsearch : ∀ k (hk : k ≤ n),
            (∃ i : Fin n, i.val < k ∧ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last) ∨
            (∀ i : Fin n, i.val < k → f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last) := by
          intro k hk
          induction k with
          | zero => exact Or.inr (fun _ hi => by omega)
          | succ k' ihk =>
            rcases ihk (by omega) with ⟨i, hi, heq⟩ | hne
            · exact Or.inl ⟨i, by omega, heq⟩
            · let cur : Fin n := ⟨k', by omega⟩
              by_cases hcur : f ⟨cur.val, Nat.lt_succ_of_lt cur.isLt⟩ = f last
              · exact Or.inl ⟨cur, Nat.lt_succ_self k', hcur⟩
              · refine Or.inr (fun i hi => ?_)
                by_cases hlt' : i.val < k'
                · exact hne i hlt'
                · have heqi : i = cur := Fin.ext (by dsimp only [cur]; omega)
                  rw [heqi]; exact hcur
        rcases hsearch n (Nat.le_refl n) with ⟨i, _, heq⟩ | hne
        · exact Or.inl ⟨i, heq⟩
        · exact Or.inr (fun i => hne i i.isLt)
      rcases hdec with ⟨i, heq⟩ | hne
      · refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, heq⟩
        intro h; have hv := congrArg Fin.val h; dsimp only [last] at hv; omega
      · let g : Fin n → Fin m := fun i =>
          let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hltv : v.val < (f last).val then ⟨v.val, by omega⟩
          else
            have hnv : v.val ≠ (f last).val := fun hv => hne i (Fin.ext hv)
            ⟨v.val - 1, by omega⟩
        rcases ih (by omega) g with ⟨i, j, hij, hge⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq; apply hij
          have hv : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val =
              (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val heq
          exact Fin.ext hv
        · have hval : (g i).val = (g j).val := congrArg Fin.val hge
          dsimp only [g] at hval
          have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
            fun hv => hne i (Fin.ext hv)
          have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
            fun hv => hne j (Fin.ext hv)
          by_cases hlti : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext hval
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)

theorem rep_independent_pigeonhole_lower_bound
    {M S : Nat} {Ctx Obs : Type} (hlt : S < M)
    (sem : Fin M → Ctx → Obs) (hdist : PairwiseFutureDistinguishable sem)
    (mach : RepIndependentLocalMachine M S Ctx Obs) : ¬ mach.Sound sem := by
  intro hsound
  rcases pigeonhole_fin hlt mach.encode with ⟨i, j, hij, heq⟩
  rcases hdist i j hij with ⟨c, hdiff⟩
  apply hdiff
  rw [← hsound i c, ← hsound j c, heq]

/-- Any β-sound reducer observable `obs : LTerm → Obs` that preserves `BetaStar` and distinguishes
    the distinct Church Booleans `cT0 ≠ cT1`. -/
structure BetaSoundBoolObs (Obs : Type) where
  eval      : LTerm → Obs
  beta_inv  : ∀ {a b : LTerm}, BetaStar a b → eval a = eval b
  sep_bools : eval cT0 ≠ eval cT1

/-- **Theorem 4.1 (`theorem_binSelTerm_pairwise_distinguishable` `[机证]`):**
    For EVERY `k : Nat` and EVERY β-sound observable `O : BetaSoundBoolObs Obs`, the pure closed
    UTLC family `binSelTerm k x` (`x : Fin (2 ^ k)`) is `PairwiseFutureDistinguishable` via the
    legal closed-λ probe contexts `probeApp k x j`! -/
theorem theorem_binSelTerm_pairwise_distinguishable
    (k : Nat) {Obs : Type} (O : BetaSoundBoolObs Obs) :
    PairwiseFutureDistinguishable (fun (x j : Fin (2 ^ k)) => O.eval (probeApp k x.val j.val)) := by
  intro x y hne
  refine ⟨x, ?_⟩
  dsimp only
  have hx := O.beta_inv (theorem_binSelTerm_exact_indicator_beta k x x)
  have hy := O.beta_inv (theorem_binSelTerm_exact_indicator_beta k y x)
  simp only [↓reduceIte] at hx
  have hny : ¬(y.val = x.val) := fun h => hne (Fin.ext h.symm)
  simp only [hny, ↓reduceIte] at hy
  rw [hx, hy]
  exact fun h => O.sep_bools h.symm

/-! Asymptotic capacity upper bound for pointer-free `Model W3` (`B = O(1)` varying region). -/

def ModelW3RegionStates (B C_w c_w N : Nat) : Nat :=
  2 ^ (B * C_w * (c_w * (Nat.log2 (2 + N) + 1)))

private theorem two_pow_log2_le {n : Nat} (hn : 0 < n) : 2 ^ (Nat.log2 n) ≤ n := by
  rw [Nat.log2_def]
  split
  · next h =>
    have hrec : 2 ^ Nat.log2 (n / 2) ≤ n / 2 := two_pow_log2_le (by omega)
    rw [Nat.pow_succ]; omega
  · next h =>
    have : n = 1 := by omega
    subst this; decide

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) (d : Nat) : a ^ d ≤ b ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

private theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow2_beats_linear (a b : Nat) : ∃ K : Nat, ∀ k : Nat, K ≤ k → a * k + b < 2 ^ k := by
  have hsq : ∀ n : Nat, 5 ≤ n → n * n < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : 5 ≤ m
      · have hm := ih hm5
        have h2m : 2 * m + 1 < m * m := by
          have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        have hstep : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        rw [Nat.pow_succ, hstep]; omega
      · have hm4 : m = 4 := by omega
        subst hm4; decide
  let K0 := a + b + 5
  refine ⟨K0, fun k hk => ?_⟩
  have hrec : ∀ d : Nat, a * (K0 + d) + b < 2 ^ (K0 + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hKsq : K0 * K0 < 2 ^ K0 := hsq K0 (by omega)
      have haK : a * K0 + b ≤ K0 * K0 := by
        have h1 : a * K0 ≤ (a + b) * K0 := Nat.mul_le_mul_right K0 (by omega)
        have h2 : b ≤ 5 * K0 := by omega
        have h3 : (a + b) * K0 + 5 * K0 = K0 * K0 := by rw [← Nat.add_mul]
        omega
      omega
    | succ d ih =>
      have hpow : 2 ^ (K0 + (d + 1)) = 2 ^ (K0 + d) * 2 := by
        rw [show K0 + (d + 1) = (K0 + d) + 1 by omega, Nat.pow_succ]
      have ha_lt : a < 2 ^ (K0 + d) := Nat.lt_trans (by omega) (lt_two_pow_self (K0 + d))
      have hmul : a * (K0 + (d + 1)) = a * (K0 + d) + a := by
        rw [show K0 + (d + 1) = (K0 + d) + 1 by omega, Nat.mul_add, Nat.mul_one]
      rw [hpow, hmul]; omega
  rw [show k = K0 + (k - K0) by omega]
  exact hrec (k - K0)

theorem pow2_eventually_beats_poly (C0 C1 D : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → (C0 + C1 * k) ^ D < 2 ^ k := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨1, fun k hk => ?_⟩
    simp only [Nat.pow_zero]
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simp only [Nat.pow_one] at h1; omega
  · rcases pow2_beats_linear (C1 * D) (C0 + C1 * D) with ⟨Q0, hQ0⟩
    refine ⟨D * Q0, fun k hk => ?_⟩
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    let q := k / D
    have hq_ge : Q0 ≤ q := (Nat.le_div_iff_mul_le hDpos).2 (by rw [Nat.mul_comm]; exact hk)
    have hk_le : k ≤ D * q + D := by
      have hdiv := Nat.div_add_mod k D
      have hmod := Nat.mod_lt k hDpos
      change k ≤ D * (k / D) + D; omega
    have hbase : C0 + C1 * k < 2 ^ q := by
      have h1 : C0 + C1 * k ≤ C1 * D * q + (C0 + C1 * D) := by
        have hm : C1 * k ≤ C1 * (D * q + D) := Nat.mul_le_mul_left C1 hk_le
        rw [Nat.mul_add, ← Nat.mul_assoc] at hm; omega
      have h2 := hQ0 q hq_ge; omega
    have hpow_strict : ∀ {x y d : Nat}, 0 < d → x < y → x ^ d < y ^ d := by
      intro x y d hd hxy
      cases d with
      | zero => omega
      | succ d =>
        induction d with
        | zero => simpa using hxy
        | succ d ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 := ih (Nat.succ_pos d)
          have h2 : x ^ (d + 1) * x ≤ y ^ (d + 1) * x := Nat.mul_le_mul_right x (Nat.le_of_lt h1)
          have h3 : y ^ (d + 1) * x < y ^ (d + 1) * y :=
            Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos (by omega))
          exact Nat.lt_of_le_of_lt h2 h3
    have hlt1 : (C0 + C1 * k) ^ D < (2 ^ q) ^ D := hpow_strict hDpos hbase
    have hDq_le : q * D ≤ k := by
      have hdiv := Nat.div_add_mod k D
      change (k / D) * D ≤ k; rw [Nat.mul_comm]; omega
    have hpow_le : (2 ^ q) ^ D ≤ 2 ^ k := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) hDq_le
    exact Nat.lt_of_lt_of_le hlt1 hpow_le

theorem modelW3_region_states_le_poly (B C_w c_w N : Nat) :
    ModelW3RegionStates B C_w c_w N ≤ (2 * (2 + N)) ^ (B * C_w * c_w) := by
  unfold ModelW3RegionStates
  have hmul : B * C_w * (c_w * (Nat.log2 (2 + N) + 1)) =
      (Nat.log2 (2 + N) + 1) * (B * C_w * c_w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (B * C_w * c_w)]
  rw [hmul, Nat.pow_mul]
  have hbase : 2 ^ (Nat.log2 (2 + N) + 1) ≤ 2 * (2 + N) := by
    rw [Nat.pow_succ]
    have h := two_pow_log2_le (n := 2 + N) (by omega)
    omega
  exact pow_le_pow_left_nat hbase (B * C_w * c_w)

/-- **Theorem 4.2 (`theorem_binSel_kills_rep_independent_W3_closed_UTLC` `[机证]`):**
    UNCONDITIONAL IMPOSSIBILITY OF REPRESENTATION-INDEPENDENT `Model W3` ON PURE CLOSED UTLC!
    For EVERY constant varying-region size `B` (in particular `B = 4` for `BIN_SEL_1`!), EVERY
    constant per-edge/node word budget `(C_w, c_w)`, EVERY linear/affine native step bound
    `u(k) ≤ A * k + B0` (in particular `u(k) = 32 * k + 25`!), and EVERY β-sound observable `O`:
    for all sufficiently large `k`, NO representation-independent pointer-free `Model W3` local
    machine can soundly evaluate `BIN_SEL_1(k, x)` on legal closed-λ probe contexts! -/
theorem theorem_binSel_kills_rep_independent_W3_closed_UTLC
    (B C_w c_w A B0 n0 : Nat) (u : Nat → Nat) (hu : ∀ k, u k ≤ A * k + B0)
    {Obs : Type} (O : BetaSoundBoolObs Obs) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ mach : RepIndependentLocalMachine (2 ^ k)
          (ModelW3RegionStates B C_w c_w (n0 + u k)) (Fin (2 ^ k)) Obs,
        ¬ mach.Sound (fun x j => O.eval (probeApp k x.val j.val)) := by
  let D := B * C_w * c_w
  let C0 := 2 * (2 + n0 + B0)
  let C1 := 2 * A
  rcases pow2_eventually_beats_poly C0 C1 D with ⟨K, hK⟩
  refine ⟨K, fun k hk mach => ?_⟩
  have hS_le : ModelW3RegionStates B C_w c_w (n0 + u k) ≤ (C0 + C1 * k) ^ D := by
    have h1 := modelW3_region_states_le_poly B C_w c_w (n0 + u k)
    have h2 : 2 * (2 + (n0 + u k)) ≤ C0 + C1 * k := by
      have huk := hu k; dsimp only [C0, C1]; rw [Nat.mul_assoc]; omega
    exact Nat.le_trans h1 (pow_le_pow_left_nat h2 D)
  have hlt : ModelW3RegionStates B C_w c_w (n0 + u k) < 2 ^ k :=
    Nat.lt_of_le_of_lt hS_le (hK k hk)
  exact rep_independent_pigeonhole_lower_bound hlt
    (fun x j => O.eval (probeApp k x.val j.val))
    (theorem_binSelTerm_pairwise_distinguishable k O) mach

/-- **Theorem 4.3 (`theorem_open_frontier_2_closed_unconditional` `[机证]`):**
    Master Theorem Closing Open Frontier #2 for `BIN_SEL_1` (`B = 4`, `u(k) = 32k + 25`):
    Bundles (1) 100% pure closed UTLC, (2) linear AST size `15k + 33`, (3) exact pure-β indicator
    distinguishability `probeApp k x j →_β* (if x = j then cT1 else cT0)` with `cT0 ≠ cT1`, and
    (4) unconditional impossibility of Representation-Independent `Model W3` on `B = 4`! -/
theorem theorem_open_frontier_2_closed_unconditional
    (C_w c_w n0 : Nat) {Obs : Type} (O : BetaSoundBoolObs Obs) :
    (∀ k x, Closed (binSelTerm k x)) ∧
    (∀ k x, termSize (binSelTerm k x) = 15 * k + 33) ∧
    (∀ k (x j : Fin (2 ^ k)),
      BetaStar (probeApp k x.val j.val) (if x.val = j.val then cT1 else cT0)) ∧
    (cT0 ≠ cT1) ∧
    (∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ mach : RepIndependentLocalMachine (2 ^ k)
          (ModelW3RegionStates 4 C_w c_w (n0 + (32 * k + 25))) (Fin (2 ^ k)) Obs,
        ¬ mach.Sound (fun x j => O.eval (probeApp k x.val j.val))) := by
  refine ⟨theorem_binSelTerm_closed, theorem_binSelTerm_size_linear,
    theorem_binSelTerm_exact_indicator_beta, cT0_ne_cT1, ?_⟩
  exact theorem_binSel_kills_rep_independent_W3_closed_UTLC
    4 C_w c_w 32 25 n0 (fun k => 32 * k + 25) (fun _ => Nat.le_refl _) O

end S8S10.NonUniformUpRayW3
