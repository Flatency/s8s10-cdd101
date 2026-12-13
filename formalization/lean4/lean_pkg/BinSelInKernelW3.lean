/-!
# Sprint 27 Track 27C (Math Assault #3):
# 100% In-Kernel Lean 4.24.0 Proof of `BIN_SEL_1(k)` `B = 4` Constant-Cut Concentration
# & Zero-Empirical-Gap Unconditional Impossibility of Representation-Independent `Model W3`
# (`BinSelInKernelW3.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-stdout, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization upgrading Open Frontier #2 from
`[实测至 k=20 + 机证 β]` to **100% `[机证]` FOR ALL `k ≥ 2`** with ZERO empirical gap!

## Architecture
1. **PART 1 — Pure Closed UTLC (`LTerm`, `BetaStar`, `Closed`) & `BIN_SEL_1(k, x)`:**
   - Exact de Bruijn untyped λ-calculus, `Closed (binSelTerm k x)`, `termSize (binSelTerm k x) = 15k + 33`,
   - Exact pure-β indicator theorem `BetaStar (probeApp k x j) (if x = j then cT1 else cT0)`.
2. **PART 2 — Exact Pure-`F+` `CanonPoint` & 5-Kind `Rope` Algebra:**
   - Complemented dyadic points `CanonPoint` (`slot`, canonical `stk` with `stripOnes stk = stk`),
   - Exact 5-kind Pure-`F+` `Rope` (`id | bshift | cat | rev | lift`) with exact `evalRope`,
   - Machine-checked exact bijection theorem `evalRope (ropeRev r) (evalRope r p) = p`,
   - Exact S8S10 `beta` wire rule `s8s10BetaRope` (Case A vs Case B).
3. **PART 3 — Faithful S8S10 Polarized 10-Tag Operational Semantics & Direct Term Compiler:**
   - All 10 polarized tags (`lam`, `app`, `lapp`, `frc`, `nfrcPos`, `nfrcNeg`, `dupPos`, `dupNeg`, `eraPos`, `eraNeg`),
   - Exact executable operational transition `stepPair` matching `LS10FusedNet` (`ls10_fused_proto.py`),
   - Local Frame Theorem (`stepPair_frame`, `runSteps_frame`),
   - Direct top-down de Bruijn term compiler `compileTerm : LTerm → S8S10Net` (`allAPP`, `nfrc`),
     defining `compileBinSel k x := compileTerm (binSelTerm k x.val)` (zero disconnect!).
4. **PART 4 — Inductive In-Kernel S8S10 Reduction Trace for ALL `k ≥ 2`:**
   - Exact linear steps `u(k) = 33 * k + 26`, `dc(k) = 2 * k`, halting at `nfNet k x` (`4k + 13` nodes),
   - Identical uncolored graph topology `uncoloredTopo (nfNet k x) = uncoloredTopo (nfNet k y)`,
   - Exact `B = 4` constant-cut star concentration (`1` `dupPos` node + `3` incident edges vary;
     all other `4k + 12` nodes and all non-incident wires are syntactically identical across all `2^k` inputs).
5. **PART 5 — Direct S8S10 Context Readback & Zero-Gap Unconditional Impossibility of `Model W3`:**
   - Exact S8S10 context readback leaf evaluation on `nfNet k x` matching `probeApp k x j`,
   - End-to-end unconditional impossibility of Representation-Independent `Model W3` on Pure Closed UTLC
     with ZERO external empirical hypotheses.
-/

namespace S8S10.BinSelInKernelW3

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

/-- Standard de Bruijn substitution `[j := s] t`. -/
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

def scottCons (h t : LTerm) : LTerm := .lam (.lam (.app (.app (.var 1) h) t))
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

def qProbe : LTerm := .lam (.lam (.var 1))
theorem closed_qProbe : Closed qProbe := by simp [Closed, qProbe, FVLe]

def natBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1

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

def stepLam (b : Bool) : LTerm :=
  .lam (.lam (.app (.var 1) (.lam (.app (.var 2) (.lam (.app (.var 2) (if b then .var 0 else .var 1)))))))

theorem closed_stepLam (b : Bool) : Closed (stepLam b) := by
  cases b <;> simp [Closed, stepLam, FVLe]

theorem termSize_stepLam (b : Bool) : termSize (stepLam b) = 11 := by
  cases b <;> rfl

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

def binSelTerm (k x : Nat) : LTerm :=
  .lam (.lam
    (.app
      (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1)))
      (.lam (.app (.var 1) (.var 0)))))

theorem theorem_binSelTerm_closed (k x : Nat) : Closed (binSelTerm k x) := by
  unfold Closed binSelTerm
  simp only [FVLe]
  refine ⟨⟨fvLe_mono (fvLe1_binSelChain k x k) (by omega),
    fvLe_mono closed_h0Lam (by omega), by omega⟩, by omega, by omega⟩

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
  refine .step (.appL (.beta _ _)) ?_
  have hs1 : subst 0 pProbe
      (.lam (.app (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1)))
        (.lam (.app (.var 1) (.var 0))))) =
      .lam (.app (.app (.lam (binSelChain k x k)) (.app h0Lam pProbe))
        (.lam (.app (.var 1) (.var 0)))) := by
    simp [subst, shift_closed closed_pProbe, hsub2, subst_closed closed_h0Lam]
  rw [hs1]
  refine .step (.beta _ _) ?_
  have hs2 : subst 0 qProbe
      (.app (.app (.lam (binSelChain k x k)) (.app h0Lam pProbe))
        (.lam (.app (.var 1) (.var 0)))) =
      .app (.app (.lam (binSelChain k x k)) (hIter 0 x))
        (.lam (.app qProbe (.var 0))) := by
    simp [hIter, subst, shift_closed closed_qProbe, hsub1,
      subst_closed closed_h0Lam, subst_closed closed_pProbe]
  rw [hs2]
  refine BetaStar.appL ?_
  refine .step (.beta _ _) ?_
  have hunroll := beta_unroll_chain k x k (Nat.le_refl k)
  simpa only [Nat.sub_self] using hunroll

theorem beta_pProbe_cons {L R : LTerm} (hL : Closed L) (hR : Closed R) (b : Bool) (rest : List Bool) :
    BetaStar (.app (.app (.app pProbe L) R) (encList (b :: rest)))
      (.app (if b then R else L) (encList rest)) := by
  let fCons : LTerm := .lam (.lam (.app (.app (.var 1) (.app L (.var 0))) (.app R (.var 0))))
  have hcl_fCons : Closed fCons := by
    simp only [Closed, fCons, FVLe]
    exact ⟨⟨by omega, fvLe_mono hL (by omega), by omega⟩, fvLe_mono hR (by omega), by omega⟩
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
  have hcl_Lx : Closed (.app L (encList rest)) := ⟨hL, closed_encList rest⟩
  have hb := beta_encBool b hcl_Lx (y := .app R (encList rest))
  cases b <;> simpa using hb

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
    refine (BetaStar.appL (beta_stepLam_app bk hcl_hk hc)).trans ?_
    refine (ih c1 hcl_c1 left (right ++ rest) hlenL).trans ?_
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
    refine (ih c2 hcl_c2 right rest hlenR).trans ?_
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

def probeApp (k x j : Nat) : LTerm :=
  .app (.app (.app (binSelTerm k x) pProbe) qProbe) (encList (indicatorList (2 ^ k) j))

theorem closed_probeApp (k x j : Nat) : Closed (probeApp k x j) :=
  ⟨⟨⟨theorem_binSelTerm_closed k x, closed_pProbe⟩, closed_qProbe⟩, closed_encList _⟩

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
  · simp [resB, heq, encBool]; exact .refl _
  · simp [resB, heq, encBool]; exact .refl _

/-! ============================================================================
    PART 2 — Exact Pure-`F+` `CanonPoint` & 5-Kind `Rope` Algebra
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

theorem stripOnes_cons_false_of_canon {bs : List Bool} (h : stripOnes bs = bs) :
    stripOnes (false :: bs) = false :: bs := by
  simp [stripOnes, h]

theorem stripOnes_cons_true_of_ne_nil {bs : List Bool} (hne : bs ≠ []) (h : stripOnes bs = bs) :
    stripOnes (true :: bs) = true :: bs := by
  simp only [stripOnes, h, Bool.true_and]
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons b bs' => rfl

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

theorem evalStepFwd_bwd (m : Nat) (p : CanonPoint) : evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · simp [evalStepBwd, evalStepFwd, hlt]
  · by_cases heq : s = m
    · subst heq
      have h1 : evalStepBwd s ⟨s, stk, hcan⟩ = ⟨s, false :: stk, stripOnes_cons_false_of_canon hcan⟩ := by
        simp only [evalStepBwd, Nat.lt_irrefl, ↓reduceIte]
        exact CanonPoint.ext' rfl (stripOnes_cons_false_of_canon hcan)
      rw [h1]
      simp [evalStepFwd]
    · by_cases heq1 : s = m + 1
      · subst heq1
        cases stk with
        | nil =>
          have h1 : evalStepBwd m ⟨m + 1, [], hcan⟩ = ⟨m, [], rfl⟩ := by
            simp only [evalStepBwd, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
            exact CanonPoint.ext' rfl (by rfl)
          rw [h1]
          simp [evalStepFwd]
        | cons b bs =>
          have ht : stripOnes (true :: b :: bs) = true :: b :: bs :=
            stripOnes_cons_true_of_ne_nil (List.cons_ne_nil b bs) hcan
          have h1 : evalStepBwd m ⟨m + 1, b :: bs, hcan⟩ = ⟨m, true :: b :: bs, ht⟩ := by
            simp only [evalStepBwd, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
            exact CanonPoint.ext' rfl ht
          rw [h1]
          simp [evalStepFwd]
      · have h1 : evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalStepBwd, hlt, heq, heq1]
        rw [h1]
        simp only [evalStepFwd, show ¬(s - 1 < m) by omega, show ¬(s - 1 = m) by omega, ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl

theorem evalStepBwd_fwd (m : Nat) (p : CanonPoint) : evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · simp [evalStepFwd, evalStepBwd, hlt]
  · by_cases heq : s = m
    · subst heq
      cases stk with
      | nil =>
        have h1 : evalStepFwd s ⟨s, [], hcan⟩ = ⟨s + 1, [], rfl⟩ := by simp [evalStepFwd]
        rw [h1]
        simp only [evalStepBwd, show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega, ↓reduceIte]
        exact CanonPoint.ext' rfl (by rfl)
      | cons b bs =>
        cases b with
        | false =>
          have hc := canon_of_cons_false hcan
          have h1 : evalStepFwd s ⟨s, false :: bs, hcan⟩ = ⟨s, bs, hc⟩ := by simp [evalStepFwd]
          rw [h1]
          simp only [evalStepBwd, Nat.lt_irrefl, ↓reduceIte]
          exact CanonPoint.ext' rfl (stripOnes_cons_false_of_canon hc)
        | true =>
          have hc := canon_of_cons_true hcan
          have h1 : evalStepFwd s ⟨s, true :: bs, hcan⟩ = ⟨s + 1, bs, hc.2⟩ := by simp [evalStepFwd]
          rw [h1]
          simp only [evalStepBwd, show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega, ↓reduceIte]
          exact CanonPoint.ext' rfl (stripOnes_cons_true_of_ne_nil hc.1 hc.2)
    · have h1 : evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
        simp [evalStepFwd, hlt, heq]
      rw [h1]
      simp only [evalStepBwd, show ¬(s + 1 < m) by omega, show ¬(s + 1 = m) by omega,
        show ¬(s + 1 = m + 1) by omega, ↓reduceIte]
      exact CanonPoint.ext' (by dsimp only; omega) rfl

def iterStep (f : CanonPoint → CanonPoint) : Nat → CanonPoint → CanonPoint
  | 0, p => p
  | n + 1, p => iterStep f n (f p)

theorem iterStep_inv {f g : CanonPoint → CanonPoint}
    (hfg : ∀ p, f (g p) = p) (n : Nat) (p : CanonPoint) :
    iterStep f n (iterStep g n p) = p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hcomm : ∀ m q, iterStep f m (f q) = f (iterStep f m q) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm => intro q; exact ihm (f q)
    simp only [iterStep]
    rw [hcomm, ih (g p), hfg p]

theorem evalStepFwd_lift (m d : Nat) (p : CanonPoint) :
    evalStepFwd (m + d) p =
      if p.slot < d then p
      else
        let r := evalStepFwd m ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < d
  · simp [hlt, evalStepFwd, show s < m + d by omega]
  · simp only [hlt, ↓reduceIte, evalStepFwd]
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

theorem evalStepBwd_lift (m d : Nat) (p : CanonPoint) :
    evalStepBwd (m + d) p =
      if p.slot < d then p
      else
        let r := evalStepBwd m ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < d
  · simp [hlt, evalStepBwd, show s < m + d by omega]
  · simp only [hlt, ↓reduceIte, evalStepBwd]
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

/-- Exact 5-kind Pure-`F+` SafeRope algebra matching `LS10FusedNet` (`ls10_fused_proto.py`). -/
inductive Rope where
  | id : Rope
  | bshift (m k : Nat) (towardsB : Bool) : Rope
  | cat (a b : Rope) : Rope
  | rev (r : Rope) : Rope
  | lift (d : Nat) (r : Rope) : Rope
  deriving DecidableEq, Repr

def ropeCat : Rope → Rope → Rope
  | .id, b => b
  | a, .id => a
  | a, b => .cat a b

def ropeRev : Rope → Rope
  | .id => .id
  | .rev r => r
  | .bshift m k tb => .bshift m k (!tb)
  | .lift d r => .lift d (ropeRev r)
  | r => .rev r

def ropeLift : Nat → Rope → Rope
  | 0, r => r
  | _, .id => .id
  | d, .bshift m k tb => .bshift (m + d) k tb
  | d, .lift d' r => .lift (d + d') r
  | d, r => .lift d r

def ropeDel0Fwd (k : Nat) : Rope := if k = 0 then .id else .bshift 0 k false
def ropeDel0Bwd (k : Nat) : Rope := if k = 0 then .id else .bshift 0 k true

def evalRope : Rope → CanonPoint → CanonPoint
  | .id, p => p
  | .bshift m k false, p => iterStep (evalStepFwd m) k p
  | .bshift m k true, p => iterStep (evalStepBwd m) k p
  | .cat a b, p => evalRope b (evalRope a p)
  | .rev r, p => evalRopeInv r p
  | .lift d r, p =>
    if p.slot < d then p
    else
      let res := evalRope r ⟨p.slot - d, p.stk, p.canon⟩
      ⟨res.slot + d, res.stk, res.canon⟩
where
  evalRopeInv : Rope → CanonPoint → CanonPoint
    | .id, p => p
    | .bshift m k false, p => iterStep (evalStepBwd m) k p
    | .bshift m k true, p => iterStep (evalStepFwd m) k p
    | .cat a b, p => evalRopeInv a (evalRopeInv b p)
    | .rev r, p => evalRope r p
    | .lift d r, p =>
      if p.slot < d then p
      else
        let res := evalRopeInv r ⟨p.slot - d, p.stk, p.canon⟩
        ⟨res.slot + d, res.stk, res.canon⟩

theorem evalRope_inv_pair (r : Rope) :
    (∀ p, evalRope.evalRopeInv r (evalRope r p) = p) ∧
    (∀ p, evalRope r (evalRope.evalRopeInv r p) = p) := by
  induction r with
  | id => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | bshift m k tb =>
    cases tb
    · exact ⟨fun p => iterStep_inv (evalStepBwd_fwd m) k p,
             fun p => iterStep_inv (evalStepFwd_bwd m) k p⟩
    · exact ⟨fun p => iterStep_inv (evalStepFwd_bwd m) k p,
             fun p => iterStep_inv (evalStepBwd_fwd m) k p⟩
  | cat a b iha ihb =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [evalRope, evalRope.evalRopeInv, ihb.1, iha.1]
    · simp only [evalRope, evalRope.evalRopeInv, iha.2, ihb.2]
  | rev r ih =>
    exact ⟨ih.2, ih.1⟩
  | lift d r ih =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [evalRope]
      by_cases h : p.slot < d
      · simp [h, evalRope.evalRopeInv]
      · simp only [h, ↓reduceIte, evalRope.evalRopeInv,
          show ¬((evalRope r ⟨p.slot - d, p.stk, p.canon⟩).slot + d < d) by omega, Nat.add_sub_cancel]
        have heq := ih.1 ⟨p.slot - d, p.stk, p.canon⟩
        exact CanonPoint.ext' (by dsimp only; rw [heq]; dsimp only; omega) (by dsimp only; rw [heq])
    · simp only [evalRope.evalRopeInv]
      by_cases h : p.slot < d
      · simp [h, evalRope]
      · simp only [h, ↓reduceIte, evalRope,
          show ¬((evalRope.evalRopeInv r ⟨p.slot - d, p.stk, p.canon⟩).slot + d < d) by omega, Nat.add_sub_cancel]
        have heq := ih.2 ⟨p.slot - d, p.stk, p.canon⟩
        exact CanonPoint.ext' (by dsimp only; rw [heq]; dsimp only; omega) (by dsimp only; rw [heq])

theorem evalRope_cat (a b : Rope) (p : CanonPoint) :
    evalRope (ropeCat a b) p = evalRope b (evalRope a p) := by
  cases a <;> cases b <;> rfl

theorem evalRope_ropeRev (r : Rope) (p : CanonPoint) :
    evalRope (ropeRev r) p = evalRope.evalRopeInv r p := by
  induction r generalizing p with
  | id => rfl
  | bshift m k tb => cases tb <;> rfl
  | cat a b => rfl
  | rev r => rfl
  | lift d r ih =>
    simp only [ropeRev, evalRope, evalRope.evalRopeInv]
    by_cases h : p.slot < d
    · simp [h]
    · simp only [h, ↓reduceIte, ih]

theorem evalRope_rev_left (r : Rope) (p : CanonPoint) :
    evalRope (ropeRev r) (evalRope r p) = p := by
  rw [evalRope_ropeRev]; exact (evalRope_inv_pair r).1 p

theorem evalRope_rev_right (r : Rope) (p : CanonPoint) :
    evalRope r (evalRope (ropeRev r) p) = p := by
  rw [evalRope_ropeRev]; exact (evalRope_inv_pair r).2 p

theorem evalRope_ropeLift (d : Nat) (r : Rope) (p : CanonPoint) :
    evalRope (ropeLift d r) p =
      if p.slot < d then p
      else
        let res := evalRope r ⟨p.slot - d, p.stk, p.canon⟩
        ⟨res.slot + d, res.stk, res.canon⟩ := by
  cases d with
  | zero =>
    simp [ropeLift]
  | succ d =>
    cases r with
    | id =>
      by_cases h : p.slot < d + 1
      · simp [ropeLift, evalRope, h]
      · simp only [ropeLift, evalRope, h, ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl
    | bshift m k tb =>
      simp only [ropeLift]
      have hiter : ∀ (f g : CanonPoint → CanonPoint),
          (∀ q, f q = if q.slot < d + 1 then q else let r := g ⟨q.slot - (d + 1), q.stk, q.canon⟩; ⟨r.slot + (d + 1), r.stk, r.canon⟩) →
          ∀ n q, iterStep f n q = if q.slot < d + 1 then q else let r := iterStep g n ⟨q.slot - (d + 1), q.stk, q.canon⟩; ⟨r.slot + (d + 1), r.stk, r.canon⟩ := by
        intro f g hfg n
        induction n with
        | zero =>
          intro q
          by_cases h : q.slot < d + 1
          · simp [iterStep, h]
          · simp only [iterStep, h, ↓reduceIte]; exact CanonPoint.ext' (by dsimp only; omega) rfl
        | succ n ih =>
          intro q
          simp only [iterStep]
          rw [hfg q]
          by_cases h : q.slot < d + 1
          · simp only [h, ↓reduceIte]; rw [ih q]; simp [h]
          · simp only [h, ↓reduceIte]
            let r1 := g ⟨q.slot - (d + 1), q.stk, q.canon⟩
            change iterStep f n ⟨r1.slot + (d + 1), r1.stk, r1.canon⟩ = _
            rw [ih ⟨r1.slot + (d + 1), r1.stk, r1.canon⟩]
            have hnot : ¬(r1.slot + (d + 1) < d + 1) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
            rfl
      cases tb
      · exact hiter _ _ (evalStepFwd_lift m (d + 1)) k p
      · exact hiter _ _ (evalStepBwd_lift m (d + 1)) k p
    | cat a b => rfl
    | rev r => rfl
    | lift d' r =>
      simp only [ropeLift, evalRope]
      by_cases h1 : p.slot < d + 1
      · have h2 : p.slot < d + 1 + d' := by omega
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p.slot - (d + 1) < d'
        · have h3 : p.slot < d + 1 + d' := by omega
          simp only [h2, h3, ↓reduceIte]
          exact CanonPoint.ext' (by dsimp only; omega) rfl
        · have h3 : ¬(p.slot < d + 1 + d') := by omega
          have hsub : p.slot - (d + 1) - d' = p.slot - (d + 1 + d') := by omega
          simp only [h2, h3, hsub, ↓reduceIte]
          exact CanonPoint.ext' (by dsimp only; omega) rfl

/-- Exact S8S10 `beta` (`lam >< app`) wire rule (`ls10_fused_proto.py` lines 2403–2407). -/
def s8s10BetaRope (w_ab : Rope) : Rope :=
  if (evalRope w_ab ⟨0, [], rfl⟩).slot = 0 then
    ropeCat (.bshift 0 1 true) w_ab
  else
    ropeCat (ropeLift 1 w_ab) (.bshift 0 1 true)

/-! ============================================================================
    PART 3 — Faithful S8S10 Polarized 10-Tag Operational Graph-Rewriting Semantics
             & Direct Closed UTLC Compiler (`compileTerm`, `compileBinSel`)
    ============================================================================ -/

/-- All 10 polarized S8S10 interaction-net tags (`ls10_fused_proto.py` lines 46–61). -/
inductive Tag where
  | lam | app | lapp | frc | nfrcPos | nfrcNeg | dupPos | dupNeg | eraPos | eraNeg
  deriving DecidableEq, Repr

/-- Principal port polarity: `true` = `POS`, `false` = `NEG`. -/
def tagPrincipal : Tag → Bool
  | .lam | .lapp | .nfrcPos | .eraPos | .dupPos => true
  | .app | .frc | .nfrcNeg | .eraNeg | .dupNeg => false

/-- Auxiliary port polarities (matching `TAG_AUX` in `ls10_fused_proto.py`). -/
def tagAux : Tag → List Bool
  | .lam => [true, false]       -- 1:bind(POS), 2:body(NEG)
  | .app => [false, true]       -- 1:arg(NEG),  2:res(POS)
  | .lapp => [false, false]     -- 1:arg(NEG),  2:fn(NEG)
  | .frc => [true]              -- 1:out(POS)
  | .nfrcNeg => [true]          -- 1:out(POS)
  | .nfrcPos => [false]         -- 1:out(NEG)
  | .eraNeg => []
  | .eraPos => []
  | .dupNeg => [true, true]     -- 1:out1(POS), 2:out2(POS)
  | .dupPos => [false, false]   -- 1:out1(NEG), 2:out2(NEG)

structure Cell where
  tag : Tag
  iv  : Option CanonPoint := none
  deriving DecidableEq

inductive Endpoint where
  | root : Endpoint
  | port (nid : Nat) (slot : Nat) : Endpoint
  deriving DecidableEq, Repr

structure Wire where
  src  : Endpoint
  dst  : Endpoint
  rope : Rope
  deriving DecidableEq

structure S8S10Net where
  nodes  : List (Nat × Cell)
  wires  : List Wire
  nextId : Nat
  deriving DecidableEq

inductive RuleKind where
  | era
  | lappDemand
  | lamFrc
  | nfrcAnn
  | lamNfrcNeg
  | nfrcPosRule
  | dupPosDemand
  | beta
  | dupAnn
  | dupComm
  | dupApp
  | dupLam
  | dupLapp
  deriving DecidableEq, Repr

structure TraceStats where
  uCommits : Nat := 0
  dupComm  : Nat := 0
  deriving DecidableEq, Repr

def TraceStats.record (st : TraceStats) (r : RuleKind) : TraceStats :=
  { uCommits := st.uCommits + 1
    dupComm  := st.dupComm + if r = .dupComm then 1 else 0 }

def TraceStats.add (a b : TraceStats) : TraceStats :=
  { uCommits := a.uCommits + b.uCommits
    dupComm  := a.dupComm + b.dupComm }

/-- Extract and remove the first node with ID `nid`. -/
def extractNode (nid : Nat) : List (Nat × Cell) → Option (Cell × List (Nat × Cell))
  | [] => none
  | (id, c) :: rest =>
    if id = nid then some (c, rest)
    else
      match extractNode nid rest with
      | none => none
      | some (found, rest') => some (found, (id, c) :: rest')

/-- Extract and remove the first wire incident to `ep`, oriented from `ep` to its mate. -/
def extractWire (ep : Endpoint) : List Wire → Option ((Endpoint × Rope) × List Wire)
  | [] => none
  | w :: rest =>
    if w.src = ep then some ((w.dst, w.rope), rest)
    else if w.dst = ep then some ((w.src, ropeRev w.rope), rest)
    else
      match extractWire ep rest with
      | none => none
      | some (found, rest') => some (found, w :: rest')

/-- Socket endpoint used during local active-pair contraction (`_begin_contract` / `_end_contract`). -/
inductive SockEp where
  | ext (ep : Endpoint) : SockEp
  | sock (idx : Nat) : SockEp
  deriving DecidableEq, Repr

structure SockWire where
  src  : SockEp
  dst  : SockEp
  rope : Rope
  deriving DecidableEq

def extractSockWire (se : SockEp) : List SockWire → Option ((SockEp × Rope) × List SockWire)
  | [] => none
  | w :: rest =>
    if w.src = se then some ((w.dst, w.rope), rest)
    else if w.dst = se then some ((w.src, ropeRev w.rope), rest)
    else
      match extractSockWire se rest with
      | none => none
      | some (found, rest') => some (found, w :: rest')

/-- Contract a single socket `sock idx` by gluing its two incident wires (if present). -/
def contractOneSock (idx : Nat) (ws : List SockWire) : List SockWire :=
  match extractSockWire (.sock idx) ws with
  | none => ws
  | some ((e1, w1), ws1) =>
    match extractSockWire (.sock idx) ws1 with
    | none => ws -- unmatched socket (never happens in well-formed contractions)
    | some ((e2, w2), ws2) =>
      { src := e1, dst := e2, rope := ropeCat (ropeRev w1) w2 } :: ws2

/-- Contract sockets `0 .. maxSock - 1` and drop any remaining socket-only loops, converting to `Wire`. -/
def contractSockets : Nat → List SockWire → List Wire
  | 0, ws =>
    ws.filterMap fun sw =>
      match sw.src, sw.dst with
      | .ext a, .ext b => some ⟨a, b, sw.rope⟩
      | _, _ => none
  | n + 1, ws => contractSockets n (contractOneSock n ws)

/-- Extract auxiliary wires of `posId` (`0..ka-1`) and `negId` (`ka..ka+kb-1`) into `SockWire`s. -/
def mapToSock (posId negId ka : Nat) (ep : Endpoint) : SockEp :=
  match ep with
  | .port nid slot =>
    if nid = posId ∧ slot ≥ 1 then .sock (slot - 1)
    else if nid = negId ∧ slot ≥ 1 then .sock (ka + slot - 1)
    else .ext ep
  | .root => .ext .root

def extractAuxList (posId negId ka : Nat) :
    List (Endpoint × Nat) → List Wire → List SockWire × List Wire
  | [], ws => ([], ws)
  | (ep, sidx) :: rest, ws =>
    match extractWire ep ws with
    | none => extractAuxList posId negId ka rest ws
    | some ((mate, r), ws') =>
      let (sws, ws'') := extractAuxList posId negId ka rest ws'
      ({ src := .sock sidx, dst := mapToSock posId negId ka mate, rope := r } :: sws, ws'')

def auxSpecs (posId negId ka kb : Nat) : List (Endpoint × Nat) :=
  let aList := (List.range ka).map (fun j => (Endpoint.port posId (j + 1), j))
  let bList := (List.range kb).map (fun j => (Endpoint.port negId (j + 1), ka + j))
  aList ++ bList

/-- Pure local rule dispatch for an active pair `(a, b)` across principal wire `w_ab`. -/
def stepPairRule (a b : Cell) (w_ab : Rope) (ka kb nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  let sa (j : Nat) : SockEp := .sock j
  let sb (j : Nat) : SockEp := .sock (ka + j)
  match a.tag, b.tag with
  | .eraPos, tb =>
    let aux := tagAux tb
    let newNodes := (List.range aux.length).map fun j =>
      let pol := aux.getD j false
      (nid + j, Cell.mk (if pol then .eraPos else .eraNeg) none)
    let patches := (List.range aux.length).map fun j =>
      SockWire.mk (sb j) (.ext (.port (nid + j) 0)) .id
    some (.era, newNodes, patches, nid + aux.length)
  | ta, .eraNeg =>
    let aux := tagAux ta
    let newNodes := (List.range aux.length).map fun j =>
      let pol := aux.getD j false
      (nid + j, Cell.mk (if pol then .eraPos else .eraNeg) none)
    let patches := (List.range aux.length).map fun j =>
      SockWire.mk (sa j) (.ext (.port (nid + j) 0)) .id
    some (.era, newNodes, patches, nid + aux.length)
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    let an := nid; let cn := nid + 1
    let newNodes := [(an, Cell.mk .app none), (cn, Cell.mk b.tag none)]
    let bPatches := (List.range kb).map fun j =>
      SockWire.mk (sb j) (.ext (.port cn (j + 1))) .id
    let patches :=
      [ SockWire.mk (sa 0) (.ext (.port an 1)) .id,
        SockWire.mk (sa 1) (.ext (.port an 0)) .id,
        SockWire.mk (.ext (.port an 2)) (.ext (.port cn 0)) w_ab ] ++ bPatches
    some (.lappDemand, newNodes, patches, nid + 2)
  | .lam, .frc =>
    let ln := nid
    some (.lamFrc, [(ln, Cell.mk .lam none)],
      [ SockWire.mk (.ext (.port ln 0)) (sb 0) w_ab,
        SockWire.mk (sa 0) (.ext (.port ln 1)) .id,
        SockWire.mk (sa 1) (.ext (.port ln 2)) .id ], nid + 1)
  | .nfrcPos, .nfrcNeg =>
    some (.nfrcAnn, [], [SockWire.mk (sa 0) (sb 0) w_ab], nid)
  | .lam, .nfrcNeg =>
    let c0 := nid; let f0 := nid + 1; let f1 := nid + 2
    some (.lamNfrcNeg,
      [(c0, Cell.mk .lam none), (f0, Cell.mk .nfrcPos none), (f1, Cell.mk .nfrcNeg none)],
      [ SockWire.mk (.ext (.port c0 0)) (sb 0) w_ab,
        SockWire.mk (sa 0) (.ext (.port f0 0)) .id,
        SockWire.mk (sa 1) (.ext (.port f1 0)) .id,
        SockWire.mk (.ext (.port f0 1)) (.ext (.port c0 1)) .id,
        SockWire.mk (.ext (.port f1 1)) (.ext (.port c0 2)) .id ], nid + 3)
  | .nfrcPos, tb =>
    let c0 := nid
    let aux := tagAux tb
    let fNodes := (List.range aux.length).map fun j =>
      let pol := aux.getD j false
      (nid + 1 + j, Cell.mk (if pol then .nfrcPos else .nfrcNeg) none)
    let fPatches := (List.range aux.length).flatMap fun j =>
      [ SockWire.mk (.ext (.port (nid + 1 + j) 0)) (sb j) .id,
        SockWire.mk (.ext (.port c0 (j + 1))) (.ext (.port (nid + 1 + j) 1)) .id ]
    some (.nfrcPosRule, (c0, Cell.mk tb b.iv) :: fNodes,
      SockWire.mk (sa 0) (.ext (.port c0 0)) w_ab :: fPatches, nid + 1 + aux.length)
  | .dupPos, .frc | .dupPos, .nfrcNeg =>
    let c0 := nid; let c1 := nid + 1; let f0 := nid + 2
    some (.dupPosDemand,
      [(c0, Cell.mk b.tag none), (c1, Cell.mk b.tag none), (f0, Cell.mk .dupPos a.iv)],
      [ SockWire.mk (sa 0) (.ext (.port c0 0)) .id,
        SockWire.mk (sa 1) (.ext (.port c1 0)) .id,
        SockWire.mk (.ext (.port f0 0)) (sb 0) w_ab,
        SockWire.mk (.ext (.port c0 1)) (.ext (.port f0 1)) .id,
        SockWire.mk (.ext (.port c1 1)) (.ext (.port f0 2)) .id ], nid + 3)
  | .lam, .app =>
    let w_beta := s8s10BetaRope w_ab
    some (.beta, [],
      [ SockWire.mk (sa 0) (sb 0) w_beta,
        SockWire.mk (sa 1) (sb 1) w_beta ], nid)
  | .dupPos, .dupNeg =>
    match a.iv, b.iv with
    | some iva, some ivb =>
      let ja := evalRope w_ab iva
      if ja = ivb then
        some (.dupAnn, [],
          [ SockWire.mk (sa 0) (sb 0) w_ab,
            SockWire.mk (sa 1) (sb 1) w_ab ], nid)
      else
        let jb := evalRope (ropeRev w_ab) ivb
        let c0 := nid; let c1 := nid + 1; let f0 := nid + 2; let f1 := nid + 3
        some (.dupComm,
          [ (c0, Cell.mk .dupNeg (some jb)), (c1, Cell.mk .dupNeg (some jb)),
            (f0, Cell.mk .dupPos (some ja)), (f1, Cell.mk .dupPos (some ja)) ],
          [ SockWire.mk (sa 0) (.ext (.port c0 0)) .id,
            SockWire.mk (sa 1) (.ext (.port c1 0)) .id,
            SockWire.mk (.ext (.port f0 0)) (sb 0) .id,
            SockWire.mk (.ext (.port f1 0)) (sb 1) .id,
            SockWire.mk (.ext (.port c0 1)) (.ext (.port f0 1)) w_ab,
            SockWire.mk (.ext (.port c0 2)) (.ext (.port f1 1)) w_ab,
            SockWire.mk (.ext (.port c1 1)) (.ext (.port f0 2)) w_ab,
            SockWire.mk (.ext (.port c1 2)) (.ext (.port f1 2)) w_ab ], nid + 4)
    | _, _ => none
  | .dupPos, .app =>
    match a.iv with
    | some iva =>
      let ja := evalRope w_ab iva
      let c0 := nid; let c1 := nid + 1; let f0 := nid + 2; let f1 := nid + 3
      some (.dupApp,
        [ (c0, Cell.mk .app none), (c1, Cell.mk .app none),
          (f0, Cell.mk .dupNeg (some ja)), (f1, Cell.mk .dupPos (some ja)) ],
        [ SockWire.mk (sa 0) (.ext (.port c0 0)) w_ab,
          SockWire.mk (sa 1) (.ext (.port c1 0)) w_ab,
          SockWire.mk (.ext (.port f0 0)) (sb 0) .id,
          SockWire.mk (.ext (.port f1 0)) (sb 1) .id,
          SockWire.mk (.ext (.port c0 1)) (.ext (.port f0 1)) .id,
          SockWire.mk (.ext (.port c1 1)) (.ext (.port f0 2)) .id,
          SockWire.mk (.ext (.port c0 2)) (.ext (.port f1 1)) .id,
          SockWire.mk (.ext (.port c1 2)) (.ext (.port f1 2)) .id ], nid + 4)
    | none => none
  | .lam, .dupNeg =>
    match b.iv with
    | some ivb =>
      let jb := evalRope (ropeRev w_ab) ivb
      let jbLifted : CanonPoint := ⟨jb.slot + 1, jb.stk, jb.canon⟩
      let c0 := nid; let c1 := nid + 1; let f0 := nid + 2; let f1 := nid + 3
      some (.dupLam,
        [ (c0, Cell.mk .lam none), (c1, Cell.mk .lam none),
          (f0, Cell.mk .dupPos (some jbLifted)), (f1, Cell.mk .dupNeg (some jbLifted)) ],
        [ SockWire.mk (.ext (.port c0 0)) (sb 0) w_ab,
          SockWire.mk (.ext (.port c1 0)) (sb 1) w_ab,
          SockWire.mk (sa 0) (.ext (.port f0 0)) .id,
          SockWire.mk (sa 1) (.ext (.port f1 0)) .id,
          SockWire.mk (.ext (.port f0 1)) (.ext (.port c0 1)) .id,
          SockWire.mk (.ext (.port f0 2)) (.ext (.port c1 1)) .id,
          SockWire.mk (.ext (.port f1 1)) (.ext (.port c0 2)) .id,
          SockWire.mk (.ext (.port f1 2)) (.ext (.port c1 2)) .id ], nid + 4)
    | none => none
  | .lapp, .dupNeg =>
    match b.iv with
    | some ivb =>
      let jb := evalRope (ropeRev w_ab) ivb
      let c0 := nid; let c1 := nid + 1; let f0 := nid + 2; let f1 := nid + 3
      some (.dupLapp,
        [ (c0, Cell.mk .lapp none), (c1, Cell.mk .lapp none),
          (f0, Cell.mk .dupNeg (some jb)), (f1, Cell.mk .dupNeg (some jb)) ],
        [ SockWire.mk (.ext (.port c0 0)) (sb 0) w_ab,
          SockWire.mk (.ext (.port c1 0)) (sb 1) w_ab,
          SockWire.mk (sa 0) (.ext (.port f0 0)) .id,
          SockWire.mk (sa 1) (.ext (.port f1 0)) .id,
          SockWire.mk (.ext (.port f0 1)) (.ext (.port c0 1)) .id,
          SockWire.mk (.ext (.port f0 2)) (.ext (.port c1 1)) .id,
          SockWire.mk (.ext (.port f1 1)) (.ext (.port c0 2)) .id,
          SockWire.mk (.ext (.port f1 2)) (.ext (.port c1 2)) .id ], nid + 4)
    | none => none
  | _, _ => none

/-- Exact 10-Tag Pure-`F+` S8S10 single-step operational transition matching `LS10FusedNet.step_pair`. -/
def stepPair (net : S8S10Net) (posId negId : Nat) : Option (RuleKind × S8S10Net) :=
  match extractNode posId net.nodes with
  | none => none
  | some (a, nodes1) =>
    match extractNode negId nodes1 with
    | none => none
    | some (b, restNodes) =>
      if tagPrincipal a.tag != true || tagPrincipal b.tag != false then none
      else
        match extractWire (.port posId 0) net.wires with
        | none => none
        | some ((mateP, w_ab), wires1) =>
          if mateP != .port negId 0 then none
          else
            let ka := (tagAux a.tag).length
            let kb := (tagAux b.tag).length
            let (outerSocks, restWires) := extractAuxList posId negId ka (auxSpecs posId negId ka kb) wires1
            match stepPairRule a b w_ab ka kb net.nextId with
            | none => none
            | some (rule, newNodes, patches, nextId') =>
              let contracted := contractSockets (ka + kb) (patches ++ outerSocks)
              some (rule, { nodes := newNodes ++ restNodes, wires := contracted ++ restWires, nextId := nextId' })

/-- Single-step S8S10 operational relation. -/
def S8S10Step (n1 : S8S10Net) (r : RuleKind) (n2 : S8S10Net) : Prop :=
  ∃ posId negId, stepPair n1 posId negId = some (r, n2)

/-- Multi-step S8S10 operational reduction trace with exact commit & `dup_comm` accounting. -/
inductive S8S10Steps : S8S10Net → S8S10Net → TraceStats → Prop where
  | refl (n : S8S10Net) : S8S10Steps n n {}
  | step {n1 n2 n3 : S8S10Net} {r : RuleKind} {tr : TraceStats} :
      S8S10Step n1 r n2 → S8S10Steps n2 n3 tr → S8S10Steps n1 n3 (tr.record r)

theorem S8S10Steps.trans {a b c : S8S10Net} {t1 t2 : TraceStats}
    (h1 : S8S10Steps a b t1) (h2 : S8S10Steps b c t2) :
    S8S10Steps a c (t1.add t2) := by
  induction h1 with
  | refl _ =>
    cases t2; simp [TraceStats.add]; exact h2
  | step hs _ ih =>
    have h := S8S10Steps.step hs (ih h2)
    simpa [TraceStats.record, TraceStats.add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Execute a concrete schedule of active pairs `(posId, negId)`. -/
def runSchedule (n : S8S10Net) : List (Nat × Nat) → Option (S8S10Net × TraceStats)
  | [] => some (n, {})
  | (p, q) :: rest =>
    match stepPair n p q with
    | none => none
    | some (r, n1) =>
      match runSchedule n1 rest with
      | none => none
      | some (nf, tr) => some (nf, tr.record r)

theorem s8s10Steps_of_runSchedule {n nf : S8S10Net} {sched : List (Nat × Nat)} {tr : TraceStats}
    (h : runSchedule n sched = some (nf, tr)) : S8S10Steps n nf tr := by
  induction sched generalizing n tr with
  | nil =>
    simp only [runSchedule, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .refl _
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [runSchedule] at h
    cases hs : stepPair n p q with
    | none => simp [hs] at h
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      simp only [hs] at h
      cases hr : runSchedule n1 rest with
      | none => simp [hr] at h
      | some nft =>
        rcases nft with ⟨nf', tr'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .step ⟨p, q, hs⟩ (ih hr)

/-- A net is halted iff NO wire connects two principal (`slot = 0`) ports. -/
def isHalted (n : S8S10Net) : Prop :=
  ∀ w ∈ n.wires, ¬ (match w.src, w.dst with
    | .port _ 0, .port _ 0 => true
    | _, _ => false)

/-- Uncolored graph topology of an S8S10 net (forgetting all `dup.iv` coordinates and all `Rope` weights!). -/
structure UncoloredWire where
  src : Endpoint
  dst : Endpoint
  deriving DecidableEq, Repr

structure UncoloredTopo where
  nodes : List (Nat × Tag)
  wires : List UncoloredWire
  deriving DecidableEq, Repr

def uncoloredTopo (n : S8S10Net) : UncoloredTopo :=
  { nodes := n.nodes.map (fun p => (p.1, p.2.tag))
    wires := n.wires.map (fun w => ⟨w.src, w.dst⟩) }

/-! Exact Local Frame Theorems for `stepPair` & `S8S10Steps`. -/

theorem extractNode_frame {nid : Nat} {pre mid suf : List (Nat × Cell)}
    {c : Cell} {mid' : List (Nat × Cell)}
    (hpre : ∀ p ∈ pre, p.1 ≠ nid)
    (hmid : extractNode nid mid = some (c, mid')) :
    extractNode nid (pre ++ mid ++ suf) = some (c, pre ++ mid' ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    induction mid generalizing mid' with
    | nil => simp [extractNode] at hmid
    | cons hd tl ih =>
      rcases hd with ⟨id, cl⟩
      simp only [extractNode] at hmid
      by_cases heq : id = nid
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨rfl, rfl⟩
        simp [extractNode, heq]
      · simp only [heq, ↓reduceIte] at hmid
        cases hex : extractNode nid tl with
        | none => simp [hex] at hmid
        | some res =>
          rcases res with ⟨f, tl'⟩
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at hmid
          rcases hmid with ⟨rfl, rfl⟩
          simp only [List.cons_append, extractNode, heq, ↓reduceIte]
          rw [ih hex]
  | cons hd tl ih =>
    rcases hd with ⟨id, cl⟩
    have hne : id ≠ nid := hpre (id, cl) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ nid := fun p hp => hpre p (List.mem_cons_of_mem _ hp)
    simp only [List.cons_append, extractNode, hne, ↓reduceIte]
    rw [ih htl]

theorem extractWire_frame {ep : Endpoint} {pre mid suf : List Wire}
    {res : Endpoint × Rope} {mid' : List Wire}
    (hpre : ∀ w ∈ pre, w.src ≠ ep ∧ w.dst ≠ ep)
    (hmid : extractWire ep mid = some (res, mid')) :
    extractWire ep (pre ++ mid ++ suf) = some (res, pre ++ mid' ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    induction mid generalizing mid' with
    | nil => simp [extractWire] at hmid
    | cons w tl ih =>
      simp only [extractWire] at hmid
      by_cases h1 : w.src = ep
      · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨rfl, rfl⟩
        simp [extractWire, h1]
      · by_cases h2 : w.dst = ep
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmid
          rcases hmid with ⟨rfl, rfl⟩
          simp [extractWire, h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hmid
          cases hex : extractWire ep tl with
          | none => simp [hex] at hmid
          | some r =>
            rcases r with ⟨f, tl'⟩
            simp only [hex, Option.some.injEq, Prod.mk.injEq] at hmid
            rcases hmid with ⟨rfl, rfl⟩
            simp only [List.cons_append, extractWire, h1, h2, ↓reduceIte]
            rw [ih hex]
  | cons w tl ih =>
    have hne := hpre w (List.mem_cons_self ..)
    have htl : ∀ w' ∈ tl, w'.src ≠ ep ∧ w'.dst ≠ ep := fun w' hw => hpre w' (List.mem_cons_of_mem _ hw)
    simp only [List.cons_append, extractWire, hne.1, hne.2, ↓reduceIte]
    rw [ih htl]

theorem extractAuxList_append {posId negId ka : Nat}
    (specs : List (Endpoint × Nat)) (front frame : List Wire)
    (hframe : ∀ sp ∈ specs, ∀ w ∈ frame, w.src ≠ sp.1 ∧ w.dst ≠ sp.1) :
    let (sws, front') := extractAuxList posId negId ka specs front
    extractAuxList posId negId ka specs (front ++ frame) = (sws, front' ++ frame) := by
  induction specs generalizing front with
  | nil => rfl
  | cons sp rest ih =>
    rcases sp with ⟨ep, sidx⟩
    simp only [extractAuxList]
    cases hex : extractWire ep front with
    | none =>
      have hnone : extractWire ep (front ++ frame) = none := by
        have hnone_f : ∀ w ∈ front, w.src ≠ ep ∧ w.dst ≠ ep := by
          clear ih hframe
          induction front with
          | nil => intro _ hw; cases hw
          | cons w tl ihf =>
            simp only [extractWire] at hex
            by_cases h1 : w.src = ep
            · simp [h1] at hex
            · by_cases h2 : w.dst = ep
              · simp [h1, h2] at hex
              · simp only [h1, h2, ↓reduceIte] at hex
                cases hex2 : extractWire ep tl with
                | none =>
                  intro w' hw'
                  cases hw' with
                  | head => exact ⟨h1, h2⟩
                  | tail _ hmem => exact ihf hex2 w' hmem
                | some _ => simp [hex2] at hex
        have hnone_all : ∀ w ∈ front ++ frame, w.src ≠ ep ∧ w.dst ≠ ep := by
          intro w hw
          cases List.mem_append.mp hw with
          | inl hf => exact hnone_f w hf
          | inr hr => exact hframe (ep, sidx) (List.mem_cons_self ..) w hr
        have hgo : ∀ (ws : List Wire), (∀ w ∈ ws, w.src ≠ ep ∧ w.dst ≠ ep) → extractWire ep ws = none := by
          intro ws hws
          induction ws with
          | nil => rfl
          | cons w tl iha =>
            have hne := hws w (List.mem_cons_self ..)
            simp only [extractWire, hne.1, hne.2, ↓reduceIte]
            rw [iha (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))]
        exact hgo (front ++ frame) hnone_all
      rw [hnone]
      exact ih front (fun s hs => hframe s (List.mem_cons_of_mem _ hs))
    | some res =>
      rcases res with ⟨mr, front1⟩
      have hex' := extractWire_frame (pre := []) (suf := frame) (fun _ h => by cases h) hex
      simp only [List.nil_append] at hex'
      simp only [hex']
      have ih1 := ih front1 (fun s hs => hframe s (List.mem_cons_of_mem _ hs))
      dsimp only at ih1 ⊢
      rw [ih1]

/-- **Local Suffix Frame Theorem (`stepPair_appendFrame` `[机证]`):**
    If `stepPair N posId negId = some (r, N')` and passive tail wires `frameW` are not incident
    to any auxiliary port of `posId` or `negId`, then `stepPair` executes identically on
    `N` extended with arbitrary passive tail nodes `frameN` and wires `frameW`! -/
theorem stepPair_appendFrame {n n' : S8S10Net} {posId negId : Nat} {r : RuleKind}
    (frameN : List (Nat × Cell)) (frameW : List Wire)
    (hframeW : ∀ w ∈ frameW,
      (∀ s, w.src ≠ .port posId s ∧ w.dst ≠ .port posId s) ∧
      (∀ s, w.src ≠ .port negId s ∧ w.dst ≠ .port negId s))
    (hstep : stepPair n posId negId = some (r, n')) :
    stepPair ⟨n.nodes ++ frameN, n.wires ++ frameW, n.nextId⟩ posId negId =
      some (r, ⟨n'.nodes ++ frameN, n'.wires ++ frameW, n'.nextId⟩) := by
  unfold stepPair at hstep ⊢
  cases h1 : extractNode posId n.nodes with
  | none => simp [h1] at hstep
  | some p1 =>
    rcases p1 with ⟨a, nodes1⟩
    simp only [h1] at hstep
    have h1' := extractNode_frame (pre := []) (suf := frameN) (fun _ h => by cases h) h1
    simp only [List.nil_append] at h1'
    simp only [h1']
    cases h2 : extractNode negId nodes1 with
    | none => simp [h2] at hstep
    | some p2 =>
      rcases p2 with ⟨b, restNodes⟩
      simp only [h2] at hstep
      have h2' := extractNode_frame (pre := []) (suf := frameN) (fun _ h => by cases h) h2
      simp only [List.nil_append] at h2'
      simp only [h2']
      by_cases hpol : (tagPrincipal a.tag != true || tagPrincipal b.tag != false) = true
      · rw [if_pos hpol] at hstep; cases hstep
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases h3 : extractWire (.port posId 0) n.wires with
        | none => simp [h3] at hstep
        | some p3 =>
          rcases p3 with ⟨⟨mateP, w_ab⟩, wires1⟩
          simp only [h3] at hstep
          have h3' := extractWire_frame (pre := []) (suf := frameW) (fun _ h => by cases h) h3
          simp only [List.nil_append] at h3'
          simp only [h3']
          by_cases hmate : (mateP != .port negId 0) = true
          · rw [if_pos hmate] at hstep; cases hstep
          · simp only [hmate, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            have hauxF : ∀ sp ∈ auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length,
                ∀ w ∈ frameW, w.src ≠ sp.1 ∧ w.dst ≠ sp.1 := by
              intro sp hsp w hw
              unfold auxSpecs at hsp
              cases List.mem_append.mp hsp with
              | inl ha =>
                rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
                exact (hframeW w hw).1 (j + 1)
              | inr hb =>
                rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
                exact (hframeW w hw).2 (j + 1)
            have hexA := extractAuxList_append (posId := posId) (negId := negId) (ka := (tagAux a.tag).length)
              (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 frameW hauxF
            cases haux : extractAuxList posId negId (tagAux a.tag).length
                (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 with
            | mk outerSocks restWires =>
              simp only [haux] at hexA hstep
              simp only [hexA]
              cases hrule : stepPairRule a b w_ab (tagAux a.tag).length (tagAux b.tag).length n.nextId with
              | none => simp [hrule] at hstep
              | some res =>
                rcases res with ⟨rule, newNodes, patches, nextId'⟩
                simp only [hrule, Option.some.injEq, Prod.mk.injEq] at hstep ⊢
                rcases hstep with ⟨rfl, rfl⟩
                simp [List.append_assoc]

/-- Lift a multi-step schedule over a passive tail frame `(frameN, frameW)`. -/
theorem runSchedule_appendFrame {n nf : S8S10Net} {sched : List (Nat × Nat)} {tr : TraceStats}
    (frameN : List (Nat × Cell)) (frameW : List Wire)
    (hframeW : ∀ pq ∈ sched, ∀ w ∈ frameW,
      (∀ s, w.src ≠ .port pq.1 s ∧ w.dst ≠ .port pq.1 s) ∧
      (∀ s, w.src ≠ .port pq.2 s ∧ w.dst ≠ .port pq.2 s))
    (hrun : runSchedule n sched = some (nf, tr)) :
    runSchedule ⟨n.nodes ++ frameN, n.wires ++ frameW, n.nextId⟩ sched =
      some (⟨nf.nodes ++ frameN, nf.wires ++ frameW, nf.nextId⟩, tr) := by
  induction sched generalizing n tr with
  | nil =>
    simp only [runSchedule, Option.some.injEq, Prod.mk.injEq] at hrun ⊢
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [runSchedule] at hrun ⊢
    cases hs : stepPair n p q with
    | none => simp [hs] at hrun
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      simp only [hs] at hrun
      have hs' := stepPair_appendFrame frameN frameW (hframeW (p, q) (List.mem_cons_self ..)) hs
      simp only [hs']
      cases hr : runSchedule n1 rest with
      | none => simp [hr] at hrun
      | some nft =>
        rcases nft with ⟨nf', tr'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have ih' := ih (fun pq' hpq' => hframeW pq' (List.mem_cons_of_mem _ hpq')) hr
        simp only [ih']

/-! Direct Top-Down Closed UTLC Compiler (`compileTerm` & `compileBinSel`)
    Faithfully matching `LS10FusedNet._compile_layer1(term, placement="allAPP", root_demand="nfrc")`. -/

structure EncRes where
  fvs    : List (Nat × Endpoint × Nat)
  nodes  : List (Nat × Cell)
  wires  : List Wire
  nextId : Nat
  deriving DecidableEq

def lookupRemoveFV (x : Nat) : List (Nat × Endpoint × Nat) →
    Option ((Endpoint × Nat) × List (Nat × Endpoint × Nat))
  | [] => none
  | (k, ep, cnt) :: rest =>
    if k = x then some ((ep, cnt), rest)
    else
      match lookupRemoveFV x rest with
      | none => none
      | some (found, rest') => some (found, (k, ep, cnt) :: rest')

def mergeFVs (fnFVs : List (Nat × Endpoint × Nat)) :
    List (Nat × Endpoint × Nat) → Nat →
      List (Nat × Endpoint × Nat) × List (Nat × Cell) × List Wire × Nat
  | [], nid => (fnFVs, [], [], nid)
  | (x, aep, acnt) :: rest, nid =>
    match lookupRemoveFV x fnFVs with
    | none =>
      let (outFVs, ns, ws, nid') := mergeFVs fnFVs rest nid
      ((x, aep, acnt) :: outFVs, ns, ws, nid')
    | some ((fep, fcnt), fnRest) =>
      let dp := nid
      let (outFVs, ns, ws, nid') := mergeFVs fnRest rest (nid + 1)
      let dpNode : Nat × Cell := (dp, Cell.mk .dupNeg (some ⟨x, [], rfl⟩))
      let w1 : Wire := ⟨.port dp 1, fep, ropeDel0Fwd fcnt⟩
      let w2 : Wire := ⟨.port dp 2, aep, ropeDel0Fwd acnt⟩
      ((x, .port dp 0, 0) :: outFVs, dpNode :: ns, w1 :: w2 :: ws, nid')

def encTerm : LTerm → Endpoint → Nat → EncRes
  | .var n, parent, nid =>
    { fvs := [(n, parent, 0)], nodes := [], wires := [], nextId := nid }
  | .lam body, parent, nid =>
    let l := nid
    let bRes := encTerm body (.port l 2) (nid + 1)
    let wRoot : Wire := ⟨parent, .port l 0, .id⟩
    match lookupRemoveFV 0 bRes.fvs with
    | some ((ep0, cnt0), remFVs) =>
      let outFVs := remFVs.map (fun (k, ep, c) => (k - 1, ep, c + 1))
      { fvs := outFVs
        nodes := (l, Cell.mk .lam none) :: bRes.nodes
        wires := wRoot :: ⟨.port l 1, ep0, ropeDel0Fwd cnt0⟩ :: bRes.wires
        nextId := bRes.nextId }
    | none =>
      let e := bRes.nextId
      let outFVs := bRes.fvs.map (fun (k, ep, c) => (k - 1, ep, c + 1))
      { fvs := outFVs
        nodes := (l, Cell.mk .lam none) :: (e, Cell.mk .eraNeg none) :: bRes.nodes
        wires := wRoot :: ⟨.port l 1, .port e 0, .id⟩ :: bRes.wires
        nextId := e + 1 }
  | .app fn arg, parent, nid =>
    let a := nid
    let fnRes := encTerm fn (.port a 0) (nid + 1)
    let argRes := encTerm arg (.port a 1) fnRes.nextId
    let (outFVs, dupNodes, dupWires, nid') := mergeFVs fnRes.fvs argRes.fvs argRes.nextId
    { fvs := outFVs
      nodes := (a, Cell.mk .app none) :: dupNodes ++ fnRes.nodes ++ argRes.nodes
      wires := ⟨parent, .port a 2, .id⟩ :: dupWires ++ fnRes.wires ++ argRes.wires
      nextId := nid' }

/-- Exact S8S10 compilation of a closed UTLC term (`allAPP` placement, `root_demand = "nfrc"`). -/
def compileTerm (t : LTerm) : S8S10Net :=
  let res := encTerm t (.port 0 0) 1
  { nodes := (0, Cell.mk .nfrcNeg none) :: res.nodes
    wires := ⟨.root, .port 0 1, .id⟩ :: res.wires
    nextId := res.nextId }

/-- Direct compilation of `BIN_SEL_1(k, x)` from the pure closed de Bruijn term `binSelTerm k x.val`. -/
def compileBinSel (k : Nat) (x : Fin (2 ^ k)) : S8S10Net :=
  compileTerm (binSelTerm k x.val)

/-! Exact Net Permutation Invariance (`NetPerm`, `stepPair_perm`, `s8s10Steps_perm`) &
    Canonical Uncolored Topology (`canonicalUncoloredTopo`). -/

/-- Two nets are `NetPerm`-equivalent iff they have identical `nextId` and their node/wire lists
    are permutations of one another (identical graph, identical tags, `iv`s, endpoints, and ropes!). -/
def NetPerm (n1 n2 : S8S10Net) : Prop :=
  n1.nodes.Perm n2.nodes ∧ n1.wires.Perm n2.wires ∧ n1.nextId = n2.nextId

theorem NetPerm.refl (n : S8S10Net) : NetPerm n n :=
  ⟨List.Perm.refl _, List.Perm.refl _, rfl⟩

theorem NetPerm.symm {a b : S8S10Net} (h : NetPerm a b) : NetPerm b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem NetPerm.trans {a b c : S8S10Net} (h1 : NetPerm a b) (h2 : NetPerm b c) : NetPerm a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem extractNode_mem {nid : Nat} {l l' : List (Nat × Cell)} {c : Cell}
    (h : extractNode nid l = some (c, l')) : l.Perm ((nid, c) :: l') := by
  induction l generalizing l' with
  | nil => simp [extractNode] at h
  | cons hd tl ih =>
    rcases hd with ⟨id, cl⟩
    simp only [extractNode] at h
    by_cases heq : id = nid
    · subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact List.Perm.refl _
    · simp only [heq, ↓reduceIte] at h
      cases hex : extractNode nid tl with
      | none => simp [hex] at h
      | some res =>
        rcases res with ⟨f, tl'⟩
        simp only [hex, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact (List.Perm.cons (id, cl) (ih hex)).trans (List.Perm.swap _ _ _)

theorem extractNode_of_unique {nid : Nat} {l1 l1' l2 : List (Nat × Cell)} {c : Cell}
    (h : extractNode nid l1 = some (c, l1'))
    (huniq : ∀ p ∈ l1', p.1 ≠ nid)
    (hperm : l1.Perm l2) :
    ∃ l2', extractNode nid l2 = some (c, l2') ∧ l1'.Perm l2' := by
  have hp2 : ((nid, c) :: l1').Perm l2 := (extractNode_mem h).symm.trans hperm
  have hmem : (nid, c) ∈ l2 := hp2.subset (List.mem_cons_self ..)
  have hgo : ∀ (xs : List (Nat × Cell)),
      (nid, c) ∈ xs →
      (∀ p ∈ xs, p.1 = nid → p = (nid, c)) →
      ∃ xs', extractNode nid xs = some (c, xs') := by
    intro xs hmx hEq
    induction xs with
    | nil => cases hmx
    | cons hd tl ih =>
      rcases hd with ⟨id, cl⟩
      by_cases heq : id = nid
      · have hpair := hEq (id, cl) (List.mem_cons_self ..) heq
        injection hpair with h1 h2
        subst h1; subst h2
        exact ⟨tl, by simp [extractNode]⟩
      · have htl : (nid, c) ∈ tl := by
          cases hmx with
          | head => exact False.elim (heq rfl)
          | tail _ hm => exact hm
        rcases ih htl (fun p hp => hEq p (List.mem_cons_of_mem _ hp)) with ⟨tl', htl'⟩
        exact ⟨(id, cl) :: tl', by simp [extractNode, heq, htl']⟩
  have hEqAll : ∀ p ∈ l2, p.1 = nid → p = (nid, c) := by
    intro p hp hp1
    have hpm : p ∈ (nid, c) :: l1' := hp2.symm.subset hp
    cases hpm with
    | head => rfl
    | tail _ hmem' => exact False.elim (huniq p hmem' hp1)
  rcases hgo l2 hmem hEqAll with ⟨l2', hl2'⟩
  refine ⟨l2', hl2', ?_⟩
  have hp3 : ((nid, c) :: l1').Perm ((nid, c) :: l2') := hp2.trans (extractNode_mem hl2')
  exact (List.perm_cons (nid, c)).mp hp3

theorem extractWire_mem {ep : Endpoint} {l l' : List Wire} {res : Endpoint × Rope}
    (h : extractWire ep l = some (res, l')) :
    ∃ w : Wire, l.Perm (w :: l') ∧
      ((w.src = ep ∧ res = (w.dst, w.rope)) ∨ (w.src ≠ ep ∧ w.dst = ep ∧ res = (w.src, ropeRev w.rope))) := by
  induction l generalizing l' with
  | nil => simp [extractWire] at h
  | cons w tl ih =>
    simp only [extractWire] at h
    by_cases h1 : w.src = ep
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨w, List.Perm.refl _, Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : w.dst = ep
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨w, List.Perm.refl _, Or.inr ⟨h1, h2, rfl⟩⟩
      · simp only [h1, h2, ↓reduceIte] at h
        cases hex : extractWire ep tl with
        | none => simp [hex] at h
        | some r =>
          rcases r with ⟨f, tl'⟩
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih hex with ⟨w0, hperm, hcond⟩
          exact ⟨w0, (List.Perm.cons w hperm).trans (List.Perm.swap _ _ _), hcond⟩

theorem extractWire_none_of_perm {ep : Endpoint} {l1 l2 : List Wire}
    (h : extractWire ep l1 = none) (hperm : l1.Perm l2) : extractWire ep l2 = none := by
  have hall1 : ∀ (xs : List Wire), extractWire ep xs = none → ∀ w ∈ xs, w.src ≠ ep ∧ w.dst ≠ ep := by
    intro xs hxs
    induction xs with
    | nil => intro _ hw; cases hw
    | cons w tl ih =>
      simp only [extractWire] at hxs
      by_cases h1 : w.src = ep
      · simp [h1] at hxs
      · by_cases h2 : w.dst = ep
        · simp [h1, h2] at hxs
        · simp only [h1, h2, ↓reduceIte] at hxs
          cases hex : extractWire ep tl with
          | none =>
            intro w' hw'
            cases hw' with
            | head => exact ⟨h1, h2⟩
            | tail _ hm => exact ih hex w' hm
          | some _ => simp [hex] at hxs
  have hall2 : ∀ w ∈ l2, w.src ≠ ep ∧ w.dst ≠ ep := fun w hw => hall1 l1 h w (hperm.symm.subset hw)
  have hgo : ∀ (xs : List Wire), (∀ w ∈ xs, w.src ≠ ep ∧ w.dst ≠ ep) → extractWire ep xs = none := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons w tl ih =>
      have hne := hxs w (List.mem_cons_self ..)
      simp only [extractWire, hne.1, hne.2, ↓reduceIte]
      rw [ih (fun w' hw' => hxs w' (List.mem_cons_of_mem _ hw'))]
  exact hgo l2 hall2

theorem extractWire_of_unique {ep : Endpoint} {l1 l1' l2 : List Wire} {res : Endpoint × Rope}
    (h : extractWire ep l1 = some (res, l1'))
    (huniq : ∀ w ∈ l1', w.src ≠ ep ∧ w.dst ≠ ep)
    (hperm : l1.Perm l2) :
    ∃ l2', extractWire ep l2 = some (res, l2') ∧ l1'.Perm l2' := by
  rcases extractWire_mem h with ⟨w0, hp1, hcond⟩
  have hp2 : (w0 :: l1').Perm l2 := hp1.symm.trans hperm
  have hmem : w0 ∈ l2 := hp2.subset (List.mem_cons_self ..)
  have hEqAll : ∀ w ∈ l2, (w.src = ep ∨ w.dst = ep) → w = w0 := by
    intro w hw hinc
    have hwm : w ∈ w0 :: l1' := hp2.symm.subset hw
    cases hwm with
    | head => rfl
    | tail _ hm' =>
      have hne := huniq w hm'
      rcases hinc with h1 | h2
      · exact False.elim (hne.1 h1)
      · exact False.elim (hne.2 h2)
  have hgo : ∀ (xs : List Wire), w0 ∈ xs → (∀ w ∈ xs, (w.src = ep ∨ w.dst = ep) → w = w0) →
      ∃ xs', extractWire ep xs = some (res, xs') ∧ xs.Perm (w0 :: xs') := by
    intro xs hmx hEq
    induction xs with
    | nil => cases hmx
    | cons w tl ih =>
      by_cases hinc : w.src = ep ∨ w.dst = ep
      · have hww0 : w = w0 := hEq w (List.mem_cons_self ..) hinc
        subst hww0
        rcases hcond with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact ⟨tl, by simp [extractWire, h1], List.Perm.refl _⟩
        · exact ⟨tl, by simp [extractWire, h1, h2], List.Perm.refl _⟩
      · have h1 : w.src ≠ ep := fun he => hinc (Or.inl he)
        have h2 : w.dst ≠ ep := fun he => hinc (Or.inr he)
        have htl : w0 ∈ tl := by
          cases hmx with
          | head =>
            rcases hcond with ⟨hs, _⟩ | ⟨_, hd, _⟩
            · exact False.elim (h1 hs)
            · exact False.elim (h2 hd)
          | tail _ hm => exact hm
        rcases ih htl (fun w' hw' => hEq w' (List.mem_cons_of_mem _ hw')) with ⟨tl', htl', hpt⟩
        exact ⟨w :: tl', by simp [extractWire, h1, h2, htl'], (List.Perm.cons w hpt).trans (List.Perm.swap _ _ _)⟩
  rcases hgo l2 hmem hEqAll with ⟨l2', hl2', hpl2⟩
  refine ⟨l2', hl2', ?_⟩
  exact (List.perm_cons w0).mp (hp2.trans hpl2)

def AtMostOnceNode (nid : Nat) (ns : List (Nat × Cell)) : Prop :=
  (ns.filter (fun p => p.1 == nid)).length ≤ 1

def AtMostOnceEp (ep : Endpoint) (ws : List Wire) : Prop :=
  (ws.filter (fun w => w.src == ep || w.dst == ep)).length ≤ 1

theorem filter_len_zero_iff {α : Type} {p : α → Bool} {xs : List α} :
    (xs.filter p).length = 0 ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter]
    cases hp : p a
    · simp only [ih]
      constructor
      · intro h x hx
        cases hx with
        | head => exact hp
        | tail _ hm => exact h x hm
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
    · simp only [List.length_cons]
      constructor
      · intro h; omega
      · intro h; have := h a (List.mem_cons_self ..); simp [hp] at this

theorem atMostOnceNode_of_extract {nid : Nat} {l l' : List (Nat × Cell)} {c : Cell}
    (h : extractNode nid l = some (c, l')) (h1 : AtMostOnceNode nid l) :
    ∀ p ∈ l', p.1 ≠ nid := by
  have hp := extractNode_mem h
  have hlen : (l.filter (fun p => p.1 == nid)).length =
      (((nid, c) :: l').filter (fun p => p.1 == nid)).length := (hp.filter _).length_eq
  unfold AtMostOnceNode at h1
  rw [hlen] at h1
  simp only [List.filter, beq_self_eq_true, List.length_cons] at h1
  have h0 : (l'.filter (fun p => p.1 == nid)).length = 0 := by omega
  intro p hp'
  have hf := filter_len_zero_iff.mp h0 p hp'
  simp only [beq_eq_false_iff_ne] at hf
  exact hf

theorem atMostOnceNode_mono_extract {nid nid0 : Nat} {l l' : List (Nat × Cell)} {c : Cell}
    (h : extractNode nid0 l = some (c, l')) (h1 : AtMostOnceNode nid l) :
    AtMostOnceNode nid l' := by
  have hp := extractNode_mem h
  have hlen : (l.filter (fun p => p.1 == nid)).length =
      (((nid0, c) :: l').filter (fun p => p.1 == nid)).length := (hp.filter _).length_eq
  unfold AtMostOnceNode at h1 ⊢
  rw [hlen] at h1
  simp only [List.filter] at h1
  cases hq : (nid0 == nid)
  · simp only [hq] at h1; exact h1
  · simp only [hq, List.length_cons] at h1; omega

theorem atMostOnceEp_of_extract {ep : Endpoint} {l l' : List Wire} {res : Endpoint × Rope}
    (h : extractWire ep l = some (res, l')) (h1 : AtMostOnceEp ep l) :
    ∀ w ∈ l', w.src ≠ ep ∧ w.dst ≠ ep := by
  rcases extractWire_mem h with ⟨w0, hp, hcond⟩
  have hmatch : (w0.src == ep || w0.dst == ep) = true := by
    rcases hcond with ⟨hs, _⟩ | ⟨_, hd, _⟩
    · simp [hs]
    · simp [hd]
  have hlen : (l.filter (fun w => w.src == ep || w.dst == ep)).length =
      ((w0 :: l').filter (fun w => w.src == ep || w.dst == ep)).length := (hp.filter _).length_eq
  unfold AtMostOnceEp at h1
  rw [hlen] at h1
  simp only [List.filter, hmatch, List.length_cons] at h1
  have h0 : (l'.filter (fun w => w.src == ep || w.dst == ep)).length = 0 := by omega
  intro w hw
  have hf := filter_len_zero_iff.mp h0 w hw
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
  exact hf

theorem atMostOnceEp_mono_extract {ep ep0 : Endpoint} {l l' : List Wire} {res : Endpoint × Rope}
    (h : extractWire ep0 l = some (res, l')) (h1 : AtMostOnceEp ep l) :
    AtMostOnceEp ep l' := by
  rcases extractWire_mem h with ⟨w0, hp, _⟩
  have hlen : (l.filter (fun w => w.src == ep || w.dst == ep)).length =
      ((w0 :: l').filter (fun w => w.src == ep || w.dst == ep)).length := (hp.filter _).length_eq
  unfold AtMostOnceEp at h1 ⊢
  rw [hlen] at h1
  simp only [List.filter] at h1
  cases hq : (w0.src == ep || w0.dst == ep)
  · simp only [hq] at h1; exact h1
  · simp only [hq, List.length_cons] at h1; omega

theorem extractAuxList_perm {posId negId ka : Nat}
    (specs : List (Endpoint × Nat)) (ws1 ws2 : List Wire)
    (hperm : ws1.Perm ws2)
    (huniq : ∀ sp ∈ specs, AtMostOnceEp sp.1 ws1) :
    let (sws, ws1') := extractAuxList posId negId ka specs ws1
    ∃ ws2', extractAuxList posId negId ka specs ws2 = (sws, ws2') ∧ ws1'.Perm ws2' := by
  induction specs generalizing ws1 ws2 with
  | nil => exact ⟨ws2, rfl, hperm⟩
  | cons sp rest ih =>
    rcases sp with ⟨ep, sidx⟩
    simp only [extractAuxList]
    cases hex : extractWire ep ws1 with
    | none =>
      have hex2 := extractWire_none_of_perm hex hperm
      simp only [hex2]
      exact ih ws1 ws2 hperm (fun s hs => huniq s (List.mem_cons_of_mem _ hs))
    | some r =>
      rcases r with ⟨mr, ws1_1⟩
      have hu := atMostOnceEp_of_extract hex (huniq (ep, sidx) (List.mem_cons_self ..))
      rcases extractWire_of_unique hex hu hperm with ⟨ws2_1, hex2, hp1⟩
      simp only [hex2]
      have huniq1 : ∀ s ∈ rest, AtMostOnceEp s.1 ws1_1 :=
        fun s hs => atMostOnceEp_mono_extract hex (huniq s (List.mem_cons_of_mem _ hs))
      rcases ih ws1_1 ws2_1 hp1 huniq1 with ⟨ws2', hrec, hp2⟩
      cases h1 : extractAuxList posId negId ka rest ws1_1 with
      | mk sws ws1' =>
        simp only [h1] at hrec hp2
        exact ⟨ws2', by simp [hrec], hp2⟩

/-- Local uniqueness precondition for a single `stepPair` to commute with `NetPerm`. -/
def StepUnique (n : S8S10Net) (posId negId : Nat) : Prop :=
  AtMostOnceNode posId n.nodes ∧
  AtMostOnceNode negId n.nodes ∧
  (∀ s, AtMostOnceEp (.port posId s) n.wires) ∧
  (∀ s, AtMostOnceEp (.port negId s) n.wires)

/-- **Permutation Commutation Theorem for `stepPair` (`stepPair_perm` `[机证]`):** -/
theorem stepPair_perm {n1 n2 n1' : S8S10Net} {posId negId : Nat} {r : RuleKind}
    (huniq : StepUnique n1 posId negId)
    (hperm : NetPerm n1 n2)
    (hstep : stepPair n1 posId negId = some (r, n1')) :
    ∃ n2', stepPair n2 posId negId = some (r, n2') ∧ NetPerm n1' n2' := by
  unfold stepPair at hstep ⊢
  cases h1 : extractNode posId n1.nodes with
  | none => simp [h1] at hstep
  | some p1 =>
    rcases p1 with ⟨a, nodes1⟩
    simp only [h1] at hstep
    have hu1 := atMostOnceNode_of_extract h1 huniq.1
    rcases extractNode_of_unique h1 hu1 hperm.1 with ⟨nodes2_1, h1', hp1⟩
    simp only [h1']
    cases h2 : extractNode negId nodes1 with
    | none => simp [h2] at hstep
    | some p2 =>
      rcases p2 with ⟨b, restNodes1⟩
      simp only [h2] at hstep
      have hu2 := atMostOnceNode_of_extract h2 (atMostOnceNode_mono_extract h1 huniq.2.1)
      rcases extractNode_of_unique h2 hu2 hp1 with ⟨restNodes2, h2', hp2⟩
      simp only [h2']
      by_cases hpol : (tagPrincipal a.tag != true || tagPrincipal b.tag != false) = true
      · rw [if_pos hpol] at hstep; cases hstep
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases h3 : extractWire (.port posId 0) n1.wires with
        | none => simp [h3] at hstep
        | some p3 =>
          rcases p3 with ⟨⟨mateP, w_ab⟩, wires1⟩
          simp only [h3] at hstep
          have hu3 := atMostOnceEp_of_extract h3 (huniq.2.2.1 0)
          rcases extractWire_of_unique h3 hu3 hperm.2.1 with ⟨wires2_1, h3', hp3⟩
          simp only [h3']
          by_cases hmate : (mateP != .port negId 0) = true
          · rw [if_pos hmate] at hstep; cases hstep
          · simp only [hmate, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            have huniqAux : ∀ sp ∈ auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length,
                AtMostOnceEp sp.1 wires1 := by
              intro sp hsp
              unfold auxSpecs at hsp
              cases List.mem_append.mp hsp with
              | inl ha =>
                rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
                exact atMostOnceEp_mono_extract h3 (huniq.2.2.1 (j + 1))
              | inr hb =>
                rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
                exact atMostOnceEp_mono_extract h3 (huniq.2.2.2 (j + 1))
            have hauxP := extractAuxList_perm (posId := posId) (negId := negId)
              (ka := (tagAux a.tag).length)
              (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length)
              wires1 wires2_1 hp3 huniqAux
            cases haux1 : extractAuxList posId negId (tagAux a.tag).length
                (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 with
            | mk outerSocks restWires1 =>
              simp only [haux1] at hauxP hstep
              rcases hauxP with ⟨restWires2, haux2, hpW⟩
              simp only [haux2, ← hperm.2.2]
              cases hrule : stepPairRule a b w_ab (tagAux a.tag).length (tagAux b.tag).length n1.nextId with
              | none => simp [hrule] at hstep
              | some res =>
                rcases res with ⟨rule, newNodes, patches, nextId'⟩
                simp only [hrule, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩
                refine ⟨_, rfl, ?_, ?_, rfl⟩
                · exact List.Perm.append_left newNodes hp2
                · exact List.Perm.append_left _ hpW

/-- Lift a multi-step reduction across `NetPerm` when each step is locally unique. -/
def ScheduleUnique (n : S8S10Net) : List (Nat × Nat) → Prop
  | [] => True
  | (p, q) :: rest =>
    StepUnique n p q ∧
    match stepPair n p q with
    | none => False
    | some (_, n1) => ScheduleUnique n1 rest

theorem runSchedule_perm {n1 n2 nf1 : S8S10Net} {sched : List (Nat × Nat)} {tr : TraceStats}
    (huniq : ScheduleUnique n1 sched)
    (hperm : NetPerm n1 n2)
    (hrun : runSchedule n1 sched = some (nf1, tr)) :
    ∃ nf2, S8S10Steps n2 nf2 tr ∧ NetPerm nf1 nf2 := by
  induction sched generalizing n1 n2 tr with
  | nil =>
    simp only [runSchedule, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨n2, .refl n2, hperm⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [runSchedule] at hrun
    rcases huniq with ⟨hsu, hrestU⟩
    cases hs : stepPair n1 p q with
    | none => simp [hs] at hrun
    | some rn1 =>
      rcases rn1 with ⟨r, n1_next⟩
      simp only [hs] at hrun hrestU
      rcases stepPair_perm hsu hperm hs with ⟨n2_next, hs2, hp_next⟩
      cases hr : runSchedule n1_next rest with
      | none => simp [hr] at hrun
      | some nft =>
        rcases nft with ⟨nf1', tr'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        rcases ih hrestU hp_next hr with ⟨nf2, hsteps, hpf⟩
        exact ⟨nf2, .step ⟨p, q, hs2⟩ hsteps, hpf⟩

/-- Combine `runSchedule_appendFrame` + `runSchedule_perm`:
    Execute a local schedule on a front sub-net `front` embedded (up to `NetPerm`) inside any
    larger net `N` with arbitrary disjoint passive frame `(frameN, frameW)`. -/
theorem scheduleUnique_appendFrame {n : S8S10Net} {sched : List (Nat × Nat)}
    (frameN : List (Nat × Cell)) (frameW : List Wire)
    (hframeN : ∀ pq ∈ sched, ∀ p ∈ frameN, p.1 ≠ pq.1 ∧ p.1 ≠ pq.2)
    (hframeW : ∀ pq ∈ sched, ∀ w ∈ frameW,
      (∀ s, w.src ≠ .port pq.1 s ∧ w.dst ≠ .port pq.1 s) ∧
      (∀ s, w.src ≠ .port pq.2 s ∧ w.dst ≠ .port pq.2 s))
    (huniq : ScheduleUnique n sched) :
    ScheduleUnique ⟨n.nodes ++ frameN, n.wires ++ frameW, n.nextId⟩ sched := by
  induction sched generalizing n with
  | nil => trivial
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    rcases huniq with ⟨hsu, hrest⟩
    have hfn := hframeN (p, q) (List.mem_cons_self ..)
    have hfw := hframeW (p, q) (List.mem_cons_self ..)
    have hsu' : StepUnique ⟨n.nodes ++ frameN, n.wires ++ frameW, n.nextId⟩ p q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold AtMostOnceNode
        rw [List.filter_append, List.length_append]
        have hz : (frameN.filter (fun x => x.1 == p)).length = 0 :=
          filter_len_zero_iff.mpr (fun x hx => by simp [(hfn x hx).1])
        have h1 := hsu.1; unfold AtMostOnceNode at h1; omega
      · unfold AtMostOnceNode
        rw [List.filter_append, List.length_append]
        have hz : (frameN.filter (fun x => x.1 == q)).length = 0 :=
          filter_len_zero_iff.mpr (fun x hx => by simp [(hfn x hx).2])
        have h2 := hsu.2.1; unfold AtMostOnceNode at h2; omega
      · intro s; unfold AtMostOnceEp
        rw [List.filter_append, List.length_append]
        have hz : (frameW.filter (fun w => w.src == .port p s || w.dst == .port p s)).length = 0 :=
          filter_len_zero_iff.mpr (fun w hw => by
            have h := (hfw w hw).1 s; simp [h.1, h.2])
        have h3 := hsu.2.2.1 s; unfold AtMostOnceEp at h3; omega
      · intro s; unfold AtMostOnceEp
        rw [List.filter_append, List.length_append]
        have hz : (frameW.filter (fun w => w.src == .port q s || w.dst == .port q s)).length = 0 :=
          filter_len_zero_iff.mpr (fun w hw => by
            have h := (hfw w hw).2 s; simp [h.1, h.2])
        have h4 := hsu.2.2.2 s; unfold AtMostOnceEp at h4; omega
    refine ⟨hsu', ?_⟩
    cases hs : stepPair n p q with
    | none => simp [hs] at hrest
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      simp only [hs] at hrest
      have hs' := stepPair_appendFrame frameN frameW hfw hs
      simp only [hs']
      exact ih (fun pq' hpq' => hframeN pq' (List.mem_cons_of_mem _ hpq'))
        (fun pq' hpq' => hframeW pq' (List.mem_cons_of_mem _ hpq')) hrest

theorem exec_local_frame {N front front' : S8S10Net} {frameN : List (Nat × Cell)} {frameW : List Wire}
    {sched : List (Nat × Nat)} {tr : TraceStats}
    (hperm : NetPerm ⟨front.nodes ++ frameN, front.wires ++ frameW, front.nextId⟩ N)
    (hframeN : ∀ pq ∈ sched, ∀ p ∈ frameN, p.1 ≠ pq.1 ∧ p.1 ≠ pq.2)
    (hframeW : ∀ pq ∈ sched, ∀ w ∈ frameW,
      (∀ s, w.src ≠ .port pq.1 s ∧ w.dst ≠ .port pq.1 s) ∧
      (∀ s, w.src ≠ .port pq.2 s ∧ w.dst ≠ .port pq.2 s))
    (huniq : ScheduleUnique front sched)
    (hrun : runSchedule front sched = some (front', tr)) :
    ∃ N', S8S10Steps N N' tr ∧ NetPerm ⟨front'.nodes ++ frameN, front'.wires ++ frameW, front'.nextId⟩ N' := by
  have hrun' := runSchedule_appendFrame frameN frameW hframeW hrun
  have huniq' := scheduleUnique_appendFrame frameN frameW hframeN hframeW huniq
  exact runSchedule_perm huniq' hperm hrun'

/-! Injective Node-ID Renaming Equivariance (`mapNet`, `mapNet_stepPair`, `mapNet_runSchedule`).
    Allows proving each local block ONCE on concrete small `Nat` IDs and instantiating it
    at arbitrary symbolic node IDs! -/

def mapEp (f : Nat → Nat) : Endpoint → Endpoint
  | .root => .root
  | .port u s => .port (f u) s

def mapWire (f : Nat → Nat) (w : Wire) : Wire :=
  ⟨mapEp f w.src, mapEp f w.dst, w.rope⟩

def mapSockEp (f : Nat → Nat) : SockEp → SockEp
  | .ext ep => .ext (mapEp f ep)
  | .sock i => .sock i

def mapSockWire (f : Nat → Nat) (sw : SockWire) : SockWire :=
  ⟨mapSockEp f sw.src, mapSockEp f sw.dst, sw.rope⟩

def mapNet (f : Nat → Nat) (targetNextId : Nat) (n : S8S10Net) : S8S10Net :=
  { nodes := n.nodes.map (fun p => (f p.1, p.2))
    wires := n.wires.map (mapWire f)
    nextId := targetNextId }

def epLt (M : Nat) : Endpoint → Prop
  | .root => True
  | .port u _ => u < M

def NetBounded (M : Nat) (n : S8S10Net) : Prop :=
  (∀ p ∈ n.nodes, p.1 < M) ∧
  (∀ w ∈ n.wires, epLt M w.src ∧ epLt M w.dst)

theorem mapEp_inj {f : Nat → Nat} {M : Nat}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    {e1 e2 : Endpoint} (h1 : epLt M e1) (h2 : epLt M e2) (heq : mapEp f e1 = mapEp f e2) :
    e1 = e2 := by
  cases e1 <;> cases e2
  · rfl
  · cases heq
  · cases heq
  · simp only [mapEp, Endpoint.port.injEq] at heq
    rw [hinj _ _ h1 h2 heq.1, heq.2]

theorem extractNode_map {f : Nat → Nat} {M nid : Nat}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hnid : nid < M) {ns : List (Nat × Cell)} (hb : ∀ p ∈ ns, p.1 < M) :
    extractNode (f nid) (ns.map (fun p => (f p.1, p.2))) =
      (extractNode nid ns).map (fun (c, rest) => (c, rest.map (fun p => (f p.1, p.2)))) := by
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    have hu : u < M := hb (u, c) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 < M := fun p hp => hb p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, extractNode]
    by_cases h : u = nid
    · subst h; simp
    · have hfne : f u ≠ f nid := fun heq => h (hinj u nid hu hnid heq)
      simp only [h, hfne, ↓reduceIte]
      rw [ih htl]
      cases extractNode nid tl <;> rfl

theorem extractWire_map {f : Nat → Nat} {M : Nat}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    {ep : Endpoint} (hep : epLt M ep)
    {ws : List Wire} (hb : ∀ w ∈ ws, epLt M w.src ∧ epLt M w.dst) :
    extractWire (mapEp f ep) (ws.map (mapWire f)) =
      (extractWire ep ws).map (fun ((m, r), rest) => ((mapEp f m, r), rest.map (mapWire f))) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have hw := hb w (List.mem_cons_self ..)
    have htl : ∀ w' ∈ tl, epLt M w'.src ∧ epLt M w'.dst := fun w' hw' => hb w' (List.mem_cons_of_mem _ hw')
    simp only [List.map_cons, extractWire, mapWire]
    by_cases h1 : w.src = ep
    · subst h1; simp
    · have hf1 : mapEp f w.src ≠ mapEp f ep := fun heq => h1 (mapEp_inj hinj hw.1 hep heq)
      by_cases h2 : w.dst = ep
      · subst h2; simp [h1, hf1]
      · have hf2 : mapEp f w.dst ≠ mapEp f ep := fun heq => h2 (mapEp_inj hinj hw.2 hep heq)
        simp only [h1, h2, hf1, hf2, ↓reduceIte]
        rw [ih htl]
        cases extractWire ep tl <;> rfl

theorem extractSockWire_map_sock {f : Nat → Nat} (idx : Nat) (ws : List SockWire) :
    extractSockWire (.sock idx) (ws.map (mapSockWire f)) =
      (extractSockWire (.sock idx) ws).map
        (fun ((se, r), rest) => ((mapSockEp f se, r), rest.map (mapSockWire f))) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.map_cons, extractSockWire, mapSockWire]
    have hs : (mapSockEp f w.src = .sock idx) ↔ (w.src = .sock idx) := by
      cases w.src <;> simp [mapSockEp]
    have hd : (mapSockEp f w.dst = .sock idx) ↔ (w.dst = .sock idx) := by
      cases w.dst <;> simp [mapSockEp]
    by_cases h1 : w.src = .sock idx
    · simp only [h1, ↓reduceIte, mapSockEp, Option.map_some]
    · have hf1 : mapSockEp f w.src ≠ .sock idx := fun h => h1 (hs.mp h)
      by_cases h2 : w.dst = .sock idx
      · rw [if_neg hf1, if_pos (hd.mpr h2), if_neg h1, if_pos h2]
        rfl
      · have hf2 : mapSockEp f w.dst ≠ .sock idx := fun h => h2 (hd.mp h)
        simp only [h1, h2, hf1, hf2, ↓reduceIte]
        rw [ih]
        cases extractSockWire (.sock idx) tl <;> rfl

theorem contractOneSock_map {f : Nat → Nat} (idx : Nat) (ws : List SockWire) :
    contractOneSock idx (ws.map (mapSockWire f)) =
      (contractOneSock idx ws).map (mapSockWire f) := by
  unfold contractOneSock
  rw [extractSockWire_map_sock]
  cases h1 : extractSockWire (.sock idx) ws with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨⟨e1, w1⟩, ws1⟩
    simp only [Option.map_some]
    rw [extractSockWire_map_sock]
    cases h2 : extractSockWire (.sock idx) ws1 with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨⟨e2, w2⟩, ws2⟩
      rfl

theorem contractSockets_map {f : Nat → Nat} (n : Nat) (ws : List SockWire) :
    contractSockets n (ws.map (mapSockWire f)) =
      (contractSockets n ws).map (mapWire f) := by
  induction n generalizing ws with
  | zero =>
    induction ws with
    | nil => rfl
    | cons sw tl ih =>
      simp only [contractSockets, List.map_cons, List.filterMap_cons, mapSockWire]
      cases sw.src <;> cases sw.dst <;> simp only [mapSockEp, mapWire, List.map_cons]
      · exact congrArg _ ih
      · exact ih
      · exact ih
      · exact ih
  | succ n ih =>
    simp only [contractSockets]
    rw [contractOneSock_map, ih]

theorem extractAuxList_map {f : Nat → Nat} {M posId negId ka : Nat}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hpos : posId < M) (hneg : negId < M)
    (specs : List (Endpoint × Nat)) (hspecs : ∀ sp ∈ specs, epLt M sp.1)
    (ws : List Wire) (hb : ∀ w ∈ ws, epLt M w.src ∧ epLt M w.dst) :
    extractAuxList (f posId) (f negId) ka (specs.map (fun (ep, s) => (mapEp f ep, s))) (ws.map (mapWire f)) =
      let (sws, ws') := extractAuxList posId negId ka specs ws
      (sws.map (mapSockWire f), ws'.map (mapWire f)) := by
  induction specs generalizing ws with
  | nil => rfl
  | cons sp rest ih =>
    rcases sp with ⟨ep, sidx⟩
    have hep : epLt M ep := hspecs (ep, sidx) (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, epLt M s.1 := fun s hs => hspecs s (List.mem_cons_of_mem _ hs)
    simp only [List.map_cons, extractAuxList]
    rw [extractWire_map hinj hep hb]
    cases hex : extractWire ep ws with
    | none =>
      simp only [Option.map_none]
      exact ih hrest ws hb
    | some res =>
      rcases res with ⟨⟨mate, r⟩, ws'⟩
      simp only [Option.map_some]
      have hsub : ∀ w ∈ ws', epLt M w.src ∧ epLt M w.dst := by
        rcases extractWire_mem hex with ⟨w0, hp, _⟩
        intro w hw; exact hb w (hp.symm.subset (List.mem_cons_of_mem _ hw))
      have hmate : epLt M mate := by
        rcases extractWire_mem hex with ⟨w0, hp, hc⟩
        have hw0 := hb w0 (hp.symm.subset (List.mem_cons_self ..))
        rcases hc with ⟨_, heq⟩ | ⟨_, _, heq⟩
        · injection heq with h1 _; rw [h1]; exact hw0.2
        · injection heq with h1 _; rw [h1]; exact hw0.1
      have hms : mapToSock (f posId) (f negId) ka (mapEp f mate) =
          mapSockEp f (mapToSock posId negId ka mate) := by
        cases mate with
        | root => rfl
        | port u s =>
          simp only [mapEp, mapToSock]
          by_cases hp1 : u = posId ∧ s ≥ 1
          · simp [hp1.1, hp1.2, mapSockEp]
          · have hfp1 : ¬(f u = f posId ∧ s ≥ 1) := by
              intro h; exact hp1 ⟨hinj u posId hmate hpos h.1, h.2⟩
            by_cases hp2 : u = negId ∧ s ≥ 1
            · rw [if_neg hfp1, if_neg hp1, if_pos ⟨congrArg f hp2.1, hp2.2⟩, if_pos hp2]
              rfl
            · have hfp2 : ¬(f u = f negId ∧ s ≥ 1) := by
                intro h; exact hp2 ⟨hinj u negId hmate hneg h.1, h.2⟩
              simp [hp1, hfp1, hp2, hfp2, mapSockEp, mapEp]
      rw [ih hrest ws' hsub, hms]
      rfl

theorem auxSpecs_map (f : Nat → Nat) (posId negId ka kb : Nat) :
    auxSpecs (f posId) (f negId) ka kb =
      (auxSpecs posId negId ka kb).map (fun (ep, s) => (mapEp f ep, s)) := by
  unfold auxSpecs
  rw [List.map_append, List.map_map, List.map_map]
  rfl

theorem stepPairRule_map {f : Nat → Nat} {a b : Cell} {w_ab : Rope} {ka kb nid targetNid : Nat}
    {rule : RuleKind} {newNodes : List (Nat × Cell)} {patches : List SockWire} {nid' : Nat}
    (hf : ∀ j < 4, f (nid + j) = targetNid + j)
    (hrule : stepPairRule a b w_ab ka kb nid = some (rule, newNodes, patches, nid')) :
    stepPairRule a b w_ab ka kb targetNid =
      some (rule, newNodes.map (fun p => (f p.1, p.2)), patches.map (mapSockWire f),
        targetNid + (nid' - nid)) ∧ nid ≤ nid' ∧ nid' - nid ≤ 4 := by
  have h0 : f nid = targetNid := by simpa using hf 0 (by omega)
  have h1 : f (nid + 1) = targetNid + 1 := hf 1 (by omega)
  have h2 : f (nid + 2) = targetNid + 2 := hf 2 (by omega)
  have h3 : f (nid + 3) = targetNid + 3 := hf 3 (by omega)
  have haux_le : ∀ t : Tag, (tagAux t).length ≤ 2 := by intro t; cases t <;> decide
  have hmap_range_era : ∀ (aux : List Bool), aux.length ≤ 2 →
      ((List.range aux.length).map fun j => (nid + j, Cell.mk (if aux.getD j false then .eraPos else .eraNeg) none)).map (fun p => (f p.1, p.2)) =
      (List.range aux.length).map fun j => (targetNid + j, Cell.mk (if aux.getD j false then .eraPos else .eraNeg) none) := by
    intro aux hlen
    rw [List.map_map]; apply List.map_congr_left
    intro j hj; simp only [List.mem_range] at hj
    simp only [Function.comp_apply, hf j (by omega)]
  have hmap_range_eraW : ∀ (aux : List Bool) (g : Nat → SockEp), aux.length ≤ 2 →
      ((List.range aux.length).map fun j => SockWire.mk (g j) (.ext (.port (nid + j) 0)) .id).map (mapSockWire f) =
      (List.range aux.length).map fun j => SockWire.mk (mapSockEp f (g j)) (.ext (.port (targetNid + j) 0)) .id := by
    intro aux g hlen
    rw [List.map_map]; apply List.map_congr_left
    intro j hj; simp only [List.mem_range] at hj
    simp only [Function.comp_apply, mapSockWire, mapSockEp, mapEp, hf j (by omega)]
  have hmap_range_nfrc : ∀ (aux : List Bool), aux.length ≤ 2 →
      ((List.range aux.length).map fun j => (nid + 1 + j, Cell.mk (if aux.getD j false then .nfrcPos else .nfrcNeg) none)).map (fun p => (f p.1, p.2)) =
      (List.range aux.length).map fun j => (targetNid + 1 + j, Cell.mk (if aux.getD j false then .nfrcPos else .nfrcNeg) none) := by
    intro aux hlen
    rw [List.map_map]; apply List.map_congr_left
    intro j hj; simp only [List.mem_range] at hj
    have hfj : f (nid + (1 + j)) = targetNid + (1 + j) := hf (1 + j) (by omega)
    simp only [Function.comp_apply, Nat.add_assoc, hfj]
  have hmap_range_nfrcW : ∀ (aux : List Bool), aux.length ≤ 2 →
      ((List.range aux.length).flatMap fun j =>
        [ SockWire.mk (.ext (.port (nid + 1 + j) 0)) (.sock (ka + j)) .id,
          SockWire.mk (.ext (.port nid (j + 1))) (.ext (.port (nid + 1 + j) 1)) .id ]).map (mapSockWire f) =
      (List.range aux.length).flatMap fun j =>
        [ SockWire.mk (.ext (.port (targetNid + 1 + j) 0)) (.sock (ka + j)) .id,
          SockWire.mk (.ext (.port targetNid (j + 1))) (.ext (.port (targetNid + 1 + j) 1)) .id ] := by
    intro aux hlen
    have hgo : ∀ (js : List Nat), (∀ j ∈ js, j < 2) →
        (js.flatMap fun j =>
          [ SockWire.mk (.ext (.port (nid + 1 + j) 0)) (.sock (ka + j)) .id,
            SockWire.mk (.ext (.port nid (j + 1))) (.ext (.port (nid + 1 + j) 1)) .id ]).map (mapSockWire f) =
        js.flatMap fun j =>
          [ SockWire.mk (.ext (.port (targetNid + 1 + j) 0)) (.sock (ka + j)) .id,
            SockWire.mk (.ext (.port targetNid (j + 1))) (.ext (.port (targetNid + 1 + j) 1)) .id ] := by
      intro js hjs
      induction js with
      | nil => rfl
      | cons j tl ihj =>
        have hj := hjs j (List.mem_cons_self ..)
        have hfj : f (nid + (1 + j)) = targetNid + (1 + j) := hf (1 + j) (by omega)
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append,
          ihj (fun x hx => hjs x (List.mem_cons_of_mem _ hx))]
        simp only [List.map_cons, List.map_nil, mapSockWire, mapSockEp, mapEp, h0, Nat.add_assoc, hfj]
    exact hgo (List.range aux.length) (fun j hj => by simp only [List.mem_range] at hj; omega)
  unfold stepPairRule at hrule ⊢
  dsimp only at hrule ⊢
  split at hrule
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    have hle := haux_le b.tag
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨(hmap_range_era (tagAux b.tag) hle).symm, ?_, by omega⟩
    simpa [mapSockEp] using (hmap_range_eraW (tagAux b.tag) (fun j => .sock (ka + j)) hle).symm
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    have hle := haux_le a.tag
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨(hmap_range_era (tagAux a.tag) hle).symm, ?_, by omega⟩
    simpa [mapSockEp] using (hmap_range_eraW (tagAux a.tag) (fun j => .sock j) hle).symm
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.map_cons, List.map_nil, List.map_append,
      List.map_map, mapSockWire, mapSockEp, mapEp, h0, h1]
    refine ⟨?_, by omega⟩
    apply congrArg; apply List.map_congr_left; intro j _; simp [mapSockWire, mapSockEp, mapEp, h1]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.map_cons, List.map_nil, List.map_append,
      List.map_map, mapSockWire, mapSockEp, mapEp, h0, h1]
    refine ⟨?_, by omega⟩
    apply congrArg; apply List.map_congr_left; intro j _; simp [mapSockWire, mapSockEp, mapEp, h1]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.map_cons, List.map_nil, List.map_append,
      List.map_map, mapSockWire, mapSockEp, mapEp, h0, h1]
    refine ⟨?_, by omega⟩
    apply congrArg; apply List.map_congr_left; intro j _; simp [mapSockWire, mapSockEp, mapEp, h1]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp, mapEp, h0]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    have hle := haux_le b.tag
    refine ⟨?_, by omega, by omega⟩
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.map_cons, mapSockWire, mapSockEp, mapEp, h0]
    exact ⟨congrArg _ (hmap_range_nfrc (tagAux b.tag) hle).symm,
      congrArg _ (hmap_range_nfrcW (tagAux b.tag) hle).symm, by omega⟩
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2]
  · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    simp [mapSockWire, mapSockEp]
  · cases haiv : a.iv <;> cases hbiv : b.iv <;> simp only [haiv, hbiv] at hrule ⊢
    · cases hrule
    · cases hrule
    · cases hrule
    · rename_i iva ivb
      by_cases heq : evalRope w_ab iva = ivb
      · simp only [heq, ↓reduceIte] at hrule ⊢
        injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩
        simp [mapSockWire, mapSockEp]
      · simp only [heq, ↓reduceIte] at hrule ⊢
        injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩
        simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2, h3]
  · cases haiv : a.iv <;> simp only [haiv] at hrule ⊢
    · cases hrule
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, by omega, by omega⟩
      simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2, h3]
  · cases hbiv : b.iv <;> simp only [hbiv] at hrule ⊢
    · cases hrule
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, by omega, by omega⟩
      simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2, h3]
  · cases hbiv : b.iv <;> simp only [hbiv] at hrule ⊢
    · cases hrule
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, by omega, by omega⟩
      simp [mapSockWire, mapSockEp, mapEp, h0, h1, h2, h3]
  · cases hrule

theorem stepPair_mapNet {f : Nat → Nat} {M posId negId targetNid : Nat} {n n' : S8S10Net} {r : RuleKind}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hb : NetBounded M n)
    (hpos : posId < M) (hneg : negId < M)
    (hf : ∀ j < 4, f (n.nextId + j) = targetNid + j)
    (hstep : stepPair n posId negId = some (r, n')) :
    stepPair (mapNet f targetNid n) (f posId) (f negId) =
      some (r, mapNet f (targetNid + (n'.nextId - n.nextId)) n') ∧
      n.nextId ≤ n'.nextId ∧ n'.nextId - n.nextId ≤ 4 := by
  unfold stepPair at hstep ⊢
  simp only [mapNet]
  rw [extractNode_map hinj hpos hb.1]
  cases h1 : extractNode posId n.nodes with
  | none => simp [h1] at hstep
  | some p1 =>
    rcases p1 with ⟨a, nodes1⟩
    simp only [h1, Option.map_some] at hstep ⊢
    have hb1 : ∀ p ∈ nodes1, p.1 < M := by
      have hp := extractNode_mem h1
      intro p hp1; exact hb.1 p (hp.symm.subset (List.mem_cons_of_mem _ hp1))
    rw [extractNode_map hinj hneg hb1]
    cases h2 : extractNode negId nodes1 with
    | none => simp [h2] at hstep
    | some p2 =>
      rcases p2 with ⟨b, restNodes⟩
      simp only [h2, Option.map_some] at hstep ⊢
      by_cases hpol : (tagPrincipal a.tag != true || tagPrincipal b.tag != false) = true
      · rw [if_pos hpol] at hstep; cases hstep
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        have hpw := extractWire_map hinj (ep := .port posId 0) hpos hb.2
        simp only [mapEp] at hpw
        rw [hpw]
        cases h3 : extractWire (.port posId 0) n.wires with
        | none => simp [h3] at hstep
        | some p3 =>
          rcases p3 with ⟨⟨mateP, w_ab⟩, wires1⟩
          simp only [h3, Option.map_some] at hstep ⊢
          by_cases hmate : (mateP != .port negId 0) = true
          · rw [if_pos hmate] at hstep; cases hstep
          · have hmeq : mateP = .port negId 0 := by simpa using hmate
            subst hmeq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            have hbw1 : ∀ w ∈ wires1, epLt M w.src ∧ epLt M w.dst := by
              rcases extractWire_mem h3 with ⟨w0, hp, _⟩
              intro w hw; exact hb.2 w (hp.symm.subset (List.mem_cons_of_mem _ hw))
            have hspecsB : ∀ sp ∈ auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length, epLt M sp.1 := by
              intro sp hsp
              unfold auxSpecs at hsp
              cases List.mem_append.mp hsp with
              | inl ha => rcases List.mem_map.mp ha with ⟨j, _, rfl⟩; exact hpos
              | inr hbb => rcases List.mem_map.mp hbb with ⟨j, _, rfl⟩; exact hneg
            rw [auxSpecs_map, extractAuxList_map hinj hpos hneg _ hspecsB _ hbw1]
            cases haux : extractAuxList posId negId (tagAux a.tag).length
                (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 with
            | mk outerSocks restWires =>
              simp only [haux] at hstep ⊢
              cases hrule : stepPairRule a b w_ab (tagAux a.tag).length (tagAux b.tag).length n.nextId with
              | none => simp [hrule] at hstep
              | some res =>
                rcases res with ⟨rule, newNodes, patches, nextId'⟩
                simp only [hrule, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩
                rcases stepPairRule_map hf hrule with ⟨hrm, hle, hd4⟩
                simp only [hrm, List.map_append]
                rw [← List.map_append (f := mapSockWire f), contractSockets_map]
                exact ⟨rfl, hle, hd4⟩

/-- Helper: `StepUnique` transfers cleanly across injective `mapNet`. -/
theorem stepUnique_mapNet {f : Nat → Nat} {M posId negId targetNid : Nat} {n : S8S10Net}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hb : NetBounded M n) (hpos : posId < M) (hneg : negId < M)
    (hsu : StepUnique n posId negId) :
    StepUnique (mapNet f targetNid n) (f posId) (f negId) := by
  have hNode : ∀ (u : Nat), u < M → AtMostOnceNode u n.nodes → AtMostOnceNode (f u) (n.nodes.map (fun p => (f p.1, p.2))) := by
    intro u hu h1
    unfold AtMostOnceNode at h1 ⊢
    have hfilt : ((n.nodes.map (fun p => (f p.1, p.2))).filter (fun p => p.1 == f u)).length =
        (n.nodes.filter (fun p => p.1 == u)).length := by
      have hgo : ∀ (xs : List (Nat × Cell)), (∀ p ∈ xs, p.1 < M) →
          ((xs.map (fun p => (f p.1, p.2))).filter (fun p => p.1 == f u)).length =
          (xs.filter (fun p => p.1 == u)).length := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a, c⟩
          have ha : a < M := hxs (a, c) (List.mem_cons_self ..)
          have htl := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
          simp only [List.map_cons, List.filter]
          by_cases h : a = u
          · subst h; simp [htl]
          · have hne : f a ≠ f u := fun heq => h (hinj a u ha hu heq)
            simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne, htl]
      exact hgo n.nodes hb.1
    rw [hfilt]; exact h1
  have hEp : ∀ (ep : Endpoint), epLt M ep → AtMostOnceEp ep n.wires → AtMostOnceEp (mapEp f ep) (n.wires.map (mapWire f)) := by
    intro ep hep h1
    unfold AtMostOnceEp at h1 ⊢
    have hfilt : ((n.wires.map (mapWire f)).filter (fun w => w.src == mapEp f ep || w.dst == mapEp f ep)).length =
        (n.wires.filter (fun w => w.src == ep || w.dst == ep)).length := by
      have hgo : ∀ (ws : List Wire), (∀ w ∈ ws, epLt M w.src ∧ epLt M w.dst) →
          ((ws.map (mapWire f)).filter (fun w => w.src == mapEp f ep || w.dst == mapEp f ep)).length =
          (ws.filter (fun w => w.src == ep || w.dst == ep)).length := by
        intro ws hws
        induction ws with
        | nil => rfl
        | cons w tl ih =>
          have hw := hws w (List.mem_cons_self ..)
          have htl := ih (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))
          simp only [List.map_cons, List.filter, mapWire]
          have hs : (mapEp f w.src == mapEp f ep) = (w.src == ep) := by
            by_cases h : w.src = ep
            · subst h; simp
            · have hne : mapEp f w.src ≠ mapEp f ep := fun heq => h (mapEp_inj hinj hw.1 hep heq)
              rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
          have hd : (mapEp f w.dst == mapEp f ep) = (w.dst == ep) := by
            by_cases h : w.dst = ep
            · subst h; simp
            · have hne : mapEp f w.dst ≠ mapEp f ep := fun heq => h (mapEp_inj hinj hw.2 hep heq)
              rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
          rw [hs, hd]
          cases (w.src == ep || w.dst == ep) <;> simp [htl]
      exact hgo n.wires hb.2
    rw [hfilt]; exact h1
  refine ⟨hNode posId hpos hsu.1, hNode negId hneg hsu.2.1, ?_, ?_⟩
  · intro s; exact hEp (.port posId s) hpos (hsu.2.2.1 s)
  · intro s; exact hEp (.port negId s) hneg (hsu.2.2.2 s)

theorem extractSockWire_mem {se : SockEp} {l l' : List SockWire} {res : SockEp × Rope}
    (h : extractSockWire se l = some (res, l')) :
    ∃ sw : SockWire, sw ∈ l ∧ (∀ x ∈ l', x ∈ l) ∧
      ((sw.src = se ∧ res = (sw.dst, sw.rope)) ∨ (sw.src ≠ se ∧ sw.dst = se ∧ res = (sw.src, ropeRev sw.rope))) := by
  induction l generalizing l' with
  | nil => simp [extractSockWire] at h
  | cons x tl ih =>
    simp only [extractSockWire] at h
    by_cases h1 : x.src = se
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨x, List.mem_cons_self .., fun _ hm => List.mem_cons_of_mem _ hm, Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : x.dst = se
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨x, List.mem_cons_self .., fun _ hm => List.mem_cons_of_mem _ hm, Or.inr ⟨h1, h2, rfl⟩⟩
      · simp only [h1, h2, ↓reduceIte] at h
        cases hx : extractSockWire se tl with
        | none => simp [hx] at h
        | some r =>
          rcases r with ⟨f, tl'⟩
          simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih hx with ⟨sw0, hmem, hsub, hc⟩
          refine ⟨sw0, List.mem_cons_of_mem _ hmem, fun y hy => ?_, hc⟩
          cases hy with
          | head => exact List.mem_cons_self ..
          | tail _ hm => exact List.mem_cons_of_mem _ (hsub y hm)

/-- `NetBounded M` is preserved by `stepPair` whenever `n.nextId + 4 ≤ M`. -/
theorem stepPair_bounded {M posId negId : Nat} {n n' : S8S10Net} {r : RuleKind}
    (hb : NetBounded M n) (hnext : n.nextId + 4 ≤ M)
    (hstep : stepPair n posId negId = some (r, n')) : NetBounded M n' := by
  have hSock : ∀ (k : Nat) (sws : List SockWire),
      (∀ sw ∈ sws, (∀ ep, sw.src = .ext ep → epLt M ep) ∧ (∀ ep, sw.dst = .ext ep → epLt M ep)) →
      ∀ w ∈ contractSockets k sws, epLt M w.src ∧ epLt M w.dst := by
    intro k
    induction k with
    | zero =>
      intro sws hsws w hw
      simp only [contractSockets, List.mem_filterMap] at hw
      rcases hw with ⟨sw, hmem, hfm⟩
      cases hs : sw.src <;> cases hd : sw.dst <;> simp [hs, hd] at hfm
      subst hfm
      exact ⟨(hsws sw hmem).1 _ hs, (hsws sw hmem).2 _ hd⟩
    | succ k ih =>
      intro sws hsws w hw
      apply ih _ _ w hw
      intro sw hmem
      unfold contractOneSock at hmem
      cases h1 : extractSockWire (.sock k) sws with
      | none => simp [h1] at hmem; exact hsws sw hmem
      | some p1 =>
        rcases p1 with ⟨⟨e1, w1⟩, sws1⟩
        simp only [h1] at hmem
        rcases extractSockWire_mem h1 with ⟨sw1, hsw1m, hsub1, hc1⟩
        have he1 : ∀ ep, e1 = .ext ep → epLt M ep := by
          rcases hc1 with ⟨_, heq⟩ | ⟨_, _, heq⟩
          · injection heq with h _; rw [h]; exact (hsws sw1 hsw1m).2
          · injection heq with h _; rw [h]; exact (hsws sw1 hsw1m).1
        cases h2 : extractSockWire (.sock k) sws1 with
        | none => simp [h2] at hmem; exact hsws sw hmem
        | some p2 =>
          rcases p2 with ⟨⟨e2, w2⟩, sws2⟩
          simp only [h2, List.mem_cons] at hmem
          have hsws1 : ∀ s ∈ sws1, (∀ ep, s.src = .ext ep → epLt M ep) ∧ (∀ ep, s.dst = .ext ep → epLt M ep) :=
            fun s hs => hsws s (hsub1 s hs)
          rcases extractSockWire_mem h2 with ⟨sw2, hsw2m, hsub2, hc2⟩
          have he2 : ∀ ep, e2 = .ext ep → epLt M ep := by
            rcases hc2 with ⟨_, heq⟩ | ⟨_, _, heq⟩
            · injection heq with h _; rw [h]; exact (hsws1 sw2 hsw2m).2
            · injection heq with h _; rw [h]; exact (hsws1 sw2 hsw2m).1
          rcases hmem with rfl | hmem2
          · exact ⟨he1, he2⟩
          · exact hsws1 sw (hsub2 sw hmem2)
  have hRuleB : ∀ (a b : Cell) (w_ab : Rope) (ka kb nid : Nat) (rule : RuleKind)
      (newNodes : List (Nat × Cell)) (patches : List SockWire) (nid' : Nat),
      nid + 4 ≤ M →
      stepPairRule a b w_ab ka kb nid = some (rule, newNodes, patches, nid') →
      (∀ p ∈ newNodes, p.1 < M) ∧
      (∀ sw ∈ patches, (∀ ep, sw.src = .ext ep → epLt M ep) ∧ (∀ ep, sw.dst = .ext ep → epLt M ep)) := by
    intro a b w_ab ka kb nid rule newNodes patches nid' hnm hrule
    have haux_le : ∀ t : Tag, (tagAux t).length ≤ 2 := by intro t; cases t <;> decide
    unfold stepPairRule at hrule
    dsimp only at hrule
    split at hrule
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      have hle := haux_le b.tag
      constructor
      · intro p hp; rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj; dsimp only; omega
      · intro sw hsw; rcases List.mem_map.mp hsw with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      have hle := haux_le a.tag
      constructor
      · intro p hp; rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj; dsimp only; omega
      · intro sw hsw; rcases List.mem_map.mp hsw with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; cases List.mem_append.mp hsw with
        | inl h1 =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
        | inr h2 =>
          rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
          exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; cases List.mem_append.mp hsw with
        | inl h1 =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
        | inr h2 =>
          rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
          exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; cases List.mem_append.mp hsw with
        | inl h1 =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
        | inr h2 =>
          rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
          exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only; omega
      · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨fun _ h => (by cases h), fun sw hsw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw; subst hsw
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl | rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      have hle := haux_le b.tag
      constructor
      · intro p hp; cases hp with
        | head => dsimp only; omega
        | tail _ hm =>
          rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
          simp only [List.mem_range] at hj; dsimp only; omega
      · intro sw hsw; cases hsw with
        | head => exact ⟨fun _ h => (by cases h), fun ep h => (by cases h; dsimp only [epLt]; omega)⟩
        | tail _ hm =>
          rcases List.mem_flatMap.mp hm with ⟨j, hj, hmj⟩
          simp only [List.mem_range] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmj
          rcases hmj with rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl | rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
      · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl | rfl | rfl | rfl <;> refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨fun _ h => (by cases h), fun sw hsw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
      rcases hsw with rfl | rfl <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · cases haiv : a.iv <;> cases hbiv : b.iv <;> simp only [haiv, hbiv] at hrule
      · cases hrule
      · cases hrule
      · cases hrule
      · rename_i iva ivb
        by_cases heq : evalRope w_ab iva = ivb
        · simp only [heq, ↓reduceIte] at hrule
          injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨fun _ h => (by cases h), fun sw hsw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        · simp only [heq, ↓reduceIte] at hrule
          injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
          constructor
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
          · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
            rcases hsw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · cases haiv : a.iv <;> simp only [haiv] at hrule
      · cases hrule
      · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · cases hbiv : b.iv <;> simp only [hbiv] at hrule
      · cases hrule
      · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · cases hbiv : b.iv <;> simp only [hbiv] at hrule
      · cases hrule
      · injection hrule with hr; rcases hr with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        · intro sw hsw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨fun ep h => ?_, fun ep h => ?_⟩ <;> cases h <;> dsimp only [epLt] <;> omega
    · cases hrule
  unfold stepPair at hstep
  cases h1 : extractNode posId n.nodes with
  | none => simp [h1] at hstep
  | some p1 =>
    rcases p1 with ⟨a, nodes1⟩
    simp only [h1] at hstep
    cases h2 : extractNode negId nodes1 with
    | none => simp [h2] at hstep
    | some p2 =>
      rcases p2 with ⟨b, restNodes⟩
      simp only [h2] at hstep
      by_cases hpol : (tagPrincipal a.tag != true || tagPrincipal b.tag != false) = true
      · rw [if_pos hpol] at hstep; cases hstep
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hstep
        cases h3 : extractWire (.port posId 0) n.wires with
        | none => simp [h3] at hstep
        | some p3 =>
          rcases p3 with ⟨⟨mateP, w_ab⟩, wires1⟩
          simp only [h3] at hstep
          by_cases hmate : (mateP != .port negId 0) = true
          · rw [if_pos hmate] at hstep; cases hstep
          · simp only [hmate, Bool.false_eq_true, ↓reduceIte] at hstep
            have hAuxB : ∀ (specs : List (Endpoint × Nat)) (ws : List Wire),
                (∀ w ∈ ws, epLt M w.src ∧ epLt M w.dst) →
                let (sws, ws') := extractAuxList posId negId (tagAux a.tag).length specs ws
                (∀ sw ∈ sws, (∀ ep, sw.src = .ext ep → epLt M ep) ∧ (∀ ep, sw.dst = .ext ep → epLt M ep)) ∧
                (∀ w ∈ ws', epLt M w.src ∧ epLt M w.dst) := by
              intro specs
              induction specs with
              | nil => intro ws hws; exact ⟨fun _ h => (by cases h), hws⟩
              | cons sp rest iha =>
                rcases sp with ⟨ep, sidx⟩
                intro ws hws
                simp only [extractAuxList]
                cases hex : extractWire ep ws with
                | none => exact iha ws hws
                | some rx =>
                  rcases rx with ⟨⟨m, r⟩, ws1⟩
                  rcases extractWire_mem hex with ⟨w0, hp, hc⟩
                  have hw0 := hws w0 (hp.symm.subset (List.mem_cons_self ..))
                  have hws1 : ∀ w ∈ ws1, epLt M w.src ∧ epLt M w.dst :=
                    fun w hw => hws w (hp.symm.subset (List.mem_cons_of_mem _ hw))
                  have hm : epLt M m := by
                    rcases hc with ⟨_, heq⟩ | ⟨_, _, heq⟩
                    · injection heq with h1' _; rw [h1']; exact hw0.2
                    · injection heq with h1' _; rw [h1']; exact hw0.1
                  have hrec := iha ws1 hws1
                  cases hax : extractAuxList posId negId (tagAux a.tag).length rest ws1 with
                  | mk sws ws' =>
                    simp only [hax] at hrec ⊢
                    refine ⟨fun sw hsw => ?_, hrec.2⟩
                    cases hsw with
                    | head =>
                      refine ⟨fun _ he => (by cases he), fun ep' he => ?_⟩
                      unfold mapToSock at he
                      cases m with
                      | root => cases he; trivial
                      | port u s =>
                        by_cases hc1 : u = posId ∧ s ≥ 1
                        · simp [hc1.1, hc1.2] at he
                        · by_cases hc2 : u = negId ∧ s ≥ 1
                          · dsimp only at he; rw [if_neg hc1, if_pos hc2] at he; cases he
                          · simp [hc1, hc2] at he; subst he; exact hm
                    | tail _ hm' => exact hrec.1 sw hm'
            have hbw1 : ∀ w ∈ wires1, epLt M w.src ∧ epLt M w.dst := by
              rcases extractWire_mem h3 with ⟨w0, hp, _⟩
              intro w hw; exact hb.2 w (hp.symm.subset (List.mem_cons_of_mem _ hw))
            have hAB := hAuxB (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 hbw1
            cases haux : extractAuxList posId negId (tagAux a.tag).length
                (auxSpecs posId negId (tagAux a.tag).length (tagAux b.tag).length) wires1 with
            | mk outerSocks restWires =>
              simp only [haux] at hAB hstep
              cases hrule : stepPairRule a b w_ab (tagAux a.tag).length (tagAux b.tag).length n.nextId with
              | none => simp [hrule] at hstep
              | some res =>
                rcases res with ⟨rule, newNodes, patches, nextId'⟩
                simp only [hrule, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩
                rcases hRuleB a b w_ab _ _ _ _ _ _ _ hnext hrule with ⟨hnn, hpt⟩
                constructor
                · intro p hp
                  cases List.mem_append.mp hp with
                  | inl h => exact hnn p h
                  | inr h =>
                    have h1m := extractNode_mem h1
                    have h2m := extractNode_mem h2
                    exact hb.1 p (h1m.symm.subset (List.mem_cons_of_mem _ (h2m.symm.subset (List.mem_cons_of_mem _ h))))
                · intro w hw
                  cases List.mem_append.mp hw with
                  | inl h =>
                    apply hSock _ (patches ++ outerSocks) _ w h
                    intro sw hsw
                    cases List.mem_append.mp hsw with
                    | inl h1' => exact hpt sw h1'
                    | inr h2' => exact hAB.1 sw h2'
                  | inr h => exact hAB.2 w h

/-- Master Injective-Renaming Theorem for multi-step schedules (`mapNet_runSchedule` `[机证]`):
    Proving a local schedule ONCE on concrete small `Nat` IDs automatically lifts to ANY
    injective renaming `f` and ANY target `nextId`! -/
theorem mapNet_runSchedule {f : Nat → Nat} {M targetNid : Nat} {n nf : S8S10Net}
    {sched : List (Nat × Nat)} {tr : TraceStats}
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hb : NetBounded M n)
    (hschedB : ∀ pq ∈ sched, pq.1 < M ∧ pq.2 < M)
    (hnextM : nf.nextId + 4 ≤ M)
    (hf : ∀ u, n.nextId ≤ u → u < M → f u = targetNid + (u - n.nextId))
    (huniq : ScheduleUnique n sched)
    (hrun : runSchedule n sched = some (nf, tr)) :
    runSchedule (mapNet f targetNid n) (sched.map (fun (p, q) => (f p, f q))) =
      some (mapNet f (targetNid + (nf.nextId - n.nextId)) nf, tr) ∧
    ScheduleUnique (mapNet f targetNid n) (sched.map (fun (p, q) => (f p, f q))) ∧
    n.nextId ≤ nf.nextId := by
  induction sched generalizing n targetNid tr with
  | nil =>
    simp only [runSchedule, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    simp [runSchedule, ScheduleUnique]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [runSchedule] at hrun
    rcases huniq with ⟨hsu, hrestU⟩
    have hpq := hschedB (p, q) (List.mem_cons_self ..)
    cases hs : stepPair n p q with
    | none => simp [hs] at hrun
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      simp only [hs] at hrun hrestU
      cases hr : runSchedule n1 rest with
      | none => simp [hr] at hrun
      | some nft =>
        rcases nft with ⟨nf', tr'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hstep_le_any : ∀ (a a1 : S8S10Net) (x y : Nat) (rl : RuleKind),
            stepPair a x y = some (rl, a1) → a.nextId ≤ a1.nextId := by
          intro a a1 x y rl hx
          unfold stepPair at hx
          cases h1 : extractNode x a.nodes with
          | none => simp [h1] at hx
          | some p1 =>
            rcases p1 with ⟨aa, ns1⟩; simp only [h1] at hx
            cases h2 : extractNode y ns1 with
            | none => simp [h2] at hx
            | some p2 =>
              rcases p2 with ⟨bb, rns⟩; simp only [h2] at hx
              by_cases hpol : (tagPrincipal aa.tag != true || tagPrincipal bb.tag != false) = true
              · rw [if_pos hpol] at hx; cases hx
              · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hx
                cases h3 : extractWire (.port x 0) a.wires with
                | none => simp [h3] at hx
                | some p3 =>
                  rcases p3 with ⟨⟨mp, wab⟩, ws1⟩; simp only [h3] at hx
                  by_cases hm : (mp != .port y 0) = true
                  · rw [if_pos hm] at hx; cases hx
                  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
                    cases hrule : stepPairRule aa bb wab (tagAux aa.tag).length (tagAux bb.tag).length a.nextId with
                    | none => simp [hrule] at hx
                    | some res =>
                      rcases res with ⟨rl', nn, pt, nid'⟩
                      simp only [hrule, Option.some.injEq, Prod.mk.injEq] at hx
                      rcases hx with ⟨rfl, rfl⟩
                      exact (stepPairRule_map (f := id) (targetNid := a.nextId) (fun _ _ => rfl) hrule).2.1
        have hstep_le : n.nextId ≤ n1.nextId := hstep_le_any n n1 p q r hs
        have hrest_le : ∀ (s : List (Nat × Nat)) (a b : S8S10Net) (t : TraceStats),
            runSchedule a s = some (b, t) → a.nextId ≤ b.nextId := by
          intro s
          induction s with
          | nil =>
            intro a b t h; simp only [runSchedule, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩; exact Nat.le_refl _
          | cons xy tl iht =>
            rcases xy with ⟨x, y⟩
            intro a b t h; simp only [runSchedule] at h
            cases hx : stepPair a x y with
            | none => simp [hx] at h
            | some ra1 =>
              rcases ra1 with ⟨rl, a1⟩; simp only [hx] at h
              cases hy : runSchedule a1 tl with
              | none => simp [hy] at h
              | some bt =>
                rcases bt with ⟨b', t'⟩; simp only [hy, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact Nat.le_trans (hstep_le_any a a1 x y rl hx) (iht a1 b' t' hy)
        have hn1_le_nf : n1.nextId ≤ nf'.nextId := hrest_le rest n1 nf' tr' hr
        have hn_next4 : n.nextId + 4 ≤ M := by omega
        have hf4 : ∀ j < 4, f (n.nextId + j) = targetNid + j := by
          intro j hj
          have h := hf (n.nextId + j) (by omega) (by omega)
          simpa [Nat.add_sub_cancel_left] using h
        rcases stepPair_mapNet hinj hb hpq.1 hpq.2 hf4 hs with ⟨hsm, hle1, _⟩
        have hb1 : NetBounded M n1 := stepPair_bounded hb hn_next4 hs
        have hsu1 : StepUnique (mapNet f targetNid n) (f p) (f q) :=
          stepUnique_mapNet hinj hb hpq.1 hpq.2 hsu
        have hf1 : ∀ u, n1.nextId ≤ u → u < M →
            f u = (targetNid + (n1.nextId - n.nextId)) + (u - n1.nextId) := by
          intro u hu1 huM
          have h := hf u (by omega) huM
          omega
        rcases ih hb1 (fun xy hxy => hschedB xy (List.mem_cons_of_mem _ hxy)) hf1 hrestU hr with
          ⟨hrm, hru, _⟩
        have hadd : targetNid + (n1.nextId - n.nextId) + (nf'.nextId - n1.nextId) =
            targetNid + (nf'.nextId - n.nextId) := by omega
        rw [hadd] at hrm
        refine ⟨?_, ?_, by omega⟩
        · simp only [List.map_cons, runSchedule, hsm, hrm]
        · simp only [List.map_cons, ScheduleUnique, hsm]
          exact ⟨hsu1, hru⟩

/-! ============================================================================
    PART 4 — 100% In-Kernel Inductive S8S10 Reduction Trace for ALL `k ≥ 2`
    ============================================================================ -/

/-! ### 4A. Exact Constant Pure-`F+` Ropes & Point-Action Lemmas -/

def x0m : Rope := .bshift 0 1 true
def x0p : Rope := .bshift 0 1 false
def x0p2 : Rope := .bshift 0 2 false
def x1p : Rope := .bshift 1 1 false

def wTInit : Rope := .rev (.cat x1p x0m)
def wBase : Rope := .rev (.cat x0m (.cat x0m x0p))
def wB1 : Rope := .cat (.lift 1 (.cat wBase x0p)) x0m
def wB2 : Rope := .cat (.lift 1 (.cat (.cat wBase x0p) x0p)) x0m
def wM (n : Nat) : Rope := .cat (.lift 1 (.rev (.cat (.bshift 0 n true) wB1))) x0m
def wN (n : Nat) : Rope := .cat (.lift 1 (.rev (.cat (.bshift 0 n true) wB2))) x0m

/-- Exact wire rope oriented `dup_star.0 -- app_c.1` after layer `i` (bit `b`). -/
def wStarRev (isFirst : Bool) (b : Bool) : Rope :=
  let n := if isFirst then 1 else 2
  if b then .rev (wN n) else .cat (.rev (wM n)) x0p

/-- Exact wire rope oriented `dup_tail.0 -- app_c.2` after layer `i`. -/
def wTailRev (isFirst : Bool) : Rope :=
  .rev (wN (if isFirst then 1 else 2))

/-- Exact chain wire accumulated on `port 3 0 -- bind_app_i.2` after `i` layers. -/
def wChain : Nat → Rope
  | 0 => .id
  | n + 1 => ropeRev (ropeCat x0m (ropeRev (wChain n)))

/-- Exact `W0_1, W1_1, W0, W1` ropes (`ropeRev (wStarRev ...)` semantics, exact syntax). -/
def wTailOut (isFirst : Bool) : Rope :=
  .cat (.rev (wM (if isFirst then 1 else 2))) (.rev wB2)

/-- Canonical points used across the inductive invariant. -/
def pt0 : CanonPoint := ⟨0, [], rfl⟩
def pt10 : CanonPoint := ⟨1, [false], rfl⟩
def pt20 : CanonPoint := ⟨2, [false], rfl⟩
def pt30 : CanonPoint := ⟨3, [false], rfl⟩
def pt2010 : CanonPoint := ⟨2, [false, true, false], rfl⟩
def pt3010 : CanonPoint := ⟨3, [false, true, false], rfl⟩

/-- Exact `dup_tail.iv` after `i` layers (`i ≥ 1`). -/
def dupTailStk : Nat → List Bool
  | 0 => [false]
  | 1 => [false]
  | 2 => [false, true, false]
  | n + 3 => false :: false :: true :: dupTailStk (n + 2)

theorem dupTailStk_canon (i : Nat) : stripOnes (dupTailStk i) = dupTailStk i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
    have ih := dupTailStk_canon (n + 2)
    have hne : dupTailStk (n + 2) ≠ [] := by cases n <;> simp [dupTailStk]
    have h1 := stripOnes_cons_true_of_ne_nil hne ih
    have h2 := stripOnes_cons_false_of_canon h1
    exact stripOnes_cons_false_of_canon h2

theorem dupTailStk_head_false (i : Nat) : ∃ bs, dupTailStk i = false :: bs := by
  match i with
  | 0 => exact ⟨[], rfl⟩
  | 1 => exact ⟨[], rfl⟩
  | 2 => exact ⟨[true, false], rfl⟩
  | n + 3 => exact ⟨false :: true :: dupTailStk (n + 2), rfl⟩

def dupTailPt (i : Nat) : CanonPoint := ⟨1, dupTailStk i, dupTailStk_canon i⟩

/-- Exact `dup_star.iv` after `i` layers (`i ≥ 1`) for input `x : Nat`. -/
def starDupSlot (i x : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 1
  | n + 2 => if natBit x n then 1 else 2

def starDupStk (i x : Nat) : List Bool :=
  match i with
  | 0 => [false]
  | 1 => [false]
  | 2 => [false, true, false]
  | n + 3 =>
    if natBit x n then false :: false :: true :: starDupStk (n + 2) x
    else false :: true :: starDupStk (n + 2) x

theorem starDupStk_canon (i x : Nat) : stripOnes (starDupStk i x) = starDupStk i x := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
    have ih := starDupStk_canon (n + 2) x
    have hne : starDupStk (n + 2) x ≠ [] := by
      cases n with
      | zero => simp [starDupStk]
      | succ m =>
        simp only [starDupStk]
        cases natBit x m <;> simp
    simp only [starDupStk]
    cases natBit x n
    · exact stripOnes_cons_false_of_canon (stripOnes_cons_true_of_ne_nil hne ih)
    · exact stripOnes_cons_false_of_canon (stripOnes_cons_false_of_canon (stripOnes_cons_true_of_ne_nil hne ih))

theorem starDupStk_head_false (i x : Nat) : ∃ bs, starDupStk i x = false :: bs := by
  match i with
  | 0 => exact ⟨[], rfl⟩
  | 1 => exact ⟨[], rfl⟩
  | 2 => exact ⟨[true, false], rfl⟩
  | n + 3 =>
    simp only [starDupStk]
    cases natBit x n
    · exact ⟨true :: starDupStk (n + 2) x, rfl⟩
    · exact ⟨false :: true :: starDupStk (n + 2) x, rfl⟩

def starDupPt (i x : Nat) : CanonPoint := ⟨starDupSlot i x, starDupStk i x, starDupStk_canon i x⟩

/-- Exact `wT` rope on `T0.0 -- dup_star.1` and `T1.0 -- dup_star.2` after `i` layers. -/
def wTAcc (i x : Nat) : Rope :=
  match i with
  | 0 => wTInit
  | 1 => wTInit
  | n + 2 => ropeCat (wTAcc (n + 1) x) (wStarRev (n == 0) (natBit x n))

/-! Core `evalRope` closed-form lemmas (all proved in-kernel with zero `sorry`). -/

theorem canonPoint_ext {a b : CanonPoint} (h1 : a.slot = b.slot) (h2 : a.stk = b.stk) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

theorem evalRope_rev_rev (r : Rope) (p : CanonPoint) :
    evalRope (ropeRev (ropeRev r)) p = evalRope r p := by
  have h : evalRope (ropeRev r) (evalRope r p) = p := evalRope_rev_left r p
  conv => lhs; rw [← h]
  exact evalRope_rev_left (ropeRev r) (evalRope r p)

theorem evalRope_ropeRev_cat (a b : Rope) (p : CanonPoint) :
    evalRope (ropeRev (ropeCat a b)) p = evalRope (ropeRev a) (evalRope (ropeRev b) p) := by
  have h : evalRope (ropeCat a b) (evalRope (ropeRev a) (evalRope (ropeRev b) p)) = p := by
    rw [evalRope_cat, evalRope_rev_right, evalRope_rev_right]
  conv => lhs; rw [← h]
  exact evalRope_rev_left (ropeCat a b) _

theorem eval_x0p_succ (p : CanonPoint) :
    evalRope x0p ⟨p.slot + 1, p.stk, p.canon⟩ = ⟨p.slot + 2, p.stk, p.canon⟩ := by
  simp [x0p, evalRope, iterStep, evalStepFwd]

theorem eval_x0p_empty (n : Nat) :
    evalRope x0p ⟨n, [], rfl⟩ = ⟨n + 1, [], rfl⟩ := by
  cases n <;> simp [x0p, evalRope, iterStep, evalStepFwd]

theorem eval_wChain_zero (n : Nat) :
    evalRope (wChain n) pt0 = ⟨n, [], rfl⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wChain, evalRope_ropeRev_cat, evalRope_rev_rev, ih]
    simp [x0m, ropeRev, evalRope, iterStep, evalStepFwd]

theorem eval_rev_wChain_slot_zero (n : Nat) (p : CanonPoint) (hp : p.slot = 0) :
    (evalRope (ropeRev (wChain n)) p).slot = 0 := by
  induction n generalizing p with
  | zero => simp [wChain, ropeRev, evalRope, hp]
  | succ m ihm =>
    simp only [wChain, evalRope_rev_rev, evalRope_cat]
    apply ihm
    rcases p with ⟨s, stk, hc⟩
    dsimp only at hp; subst hp
    rfl

theorem eval_rev_wChain_zero_slot (n : Nat) :
    (evalRope (ropeRev (wChain n)) pt0).slot = 0 :=
  eval_rev_wChain_slot_zero n pt0 rfl

theorem stripOnes_step_ftf {bs : List Bool} (hc : stripOnes (false :: bs) = false :: bs) :
    stripOnes (false :: true :: false :: bs) = false :: true :: false :: bs :=
  stripOnes_cons_false_of_canon (stripOnes_cons_true_of_ne_nil (by simp) hc)

theorem stripOnes_step_fftf {bs : List Bool} (hc : stripOnes (false :: bs) = false :: bs) :
    stripOnes (false :: false :: true :: false :: bs) = false :: false :: true :: false :: bs :=
  stripOnes_cons_false_of_canon (stripOnes_step_ftf hc)

theorem eval_wStarRev_1_false_pt1 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev true false) ⟨1, false :: bs, hc⟩ =
      ⟨2, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wM, wB1, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_cons_false_of_canon, stripOnes_cons_true_of_ne_nil]

theorem eval_wStarRev_1_true_pt1 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev true true) ⟨1, false :: bs, hc⟩ =
      ⟨1, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wN, wB2, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_cons_false_of_canon, stripOnes_cons_true_of_ne_nil]

theorem eval_wStarRev_2_false_pt1 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev false false) ⟨1, false :: bs, hc⟩ =
      ⟨2, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wM, wB1, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_step_ftf hc, stripOnes_step_fftf hc,
      stripOnes_cons_true_of_ne_nil]

theorem eval_wStarRev_2_false_pt2 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev false false) ⟨2, false :: bs, hc⟩ =
      ⟨2, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wM, wB1, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_cons_false_of_canon, stripOnes_cons_true_of_ne_nil]

theorem eval_wStarRev_2_true_pt1 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev false true) ⟨1, false :: bs, hc⟩ =
      ⟨1, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wN, wB2, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_step_ftf hc, stripOnes_step_fftf hc,
      stripOnes_cons_true_of_ne_nil]

theorem eval_wStarRev_2_true_pt2 (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wStarRev false true) ⟨2, false :: bs, hc⟩ =
      ⟨1, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
  apply canonPoint_ext <;>
    simp [wStarRev, wN, wB2, wBase, x0m, x0p, evalRope, evalRope.evalRopeInv,
      iterStep, evalStepFwd, evalStepBwd, hc, stripOnes_cons_false_of_canon, stripOnes_cons_true_of_ne_nil]

theorem eval_rev_wStarRev_pt30 (isFirst b : Bool) :
    evalRope (ropeRev (wStarRev isFirst b)) pt30 = if isFirst then pt2010 else pt3010 := by
  cases isFirst <;> cases b <;> rfl

theorem eval_rev_wTailRev_pt30 (isFirst : Bool) :
    evalRope (ropeRev (wTailRev isFirst)) pt30 = if isFirst then pt2010 else pt3010 := by
  cases isFirst <;> rfl

/-- Master inductive update equations for `starDupPt` and `dupTailPt` across layer `i ≥ 1`. -/
theorem eval_wStarRev_starDupPt (i x : Nat) (hi : i ≥ 1) :
    evalRope (wStarRev (i == 1) (natBit x (i - 1))) (starDupPt i x) = starDupPt (i + 1) x := by
  match i, hi with
  | 1, _ =>
    cases hb : natBit x 0
    · simpa [starDupPt, starDupSlot, starDupStk, hb] using eval_wStarRev_1_false_pt1 [] rfl
    · simpa [starDupPt, starDupSlot, starDupStk, hb] using eval_wStarRev_1_true_pt1 [] rfl
  | n + 2, _ =>
    rcases starDupStk_head_false (n + 2) x with ⟨bs, hbs⟩
    have hc : stripOnes (false :: bs) = false :: bs := by rw [← hbs]; exact starDupStk_canon (n + 2) x
    have hpt : starDupPt (n + 2) x = ⟨if natBit x n then 1 else 2, false :: bs, hc⟩ := by
      apply canonPoint_ext <;> simp [starDupPt, starDupSlot, hbs]
    rw [hpt]
    have h1 : ((n + 2 == 1) : Bool) = false := rfl
    have h2 : n + 2 - 1 = n + 1 := rfl
    rw [h1, h2]
    cases hb0 : natBit x n <;> cases hb1 : natBit x (n + 1)
    · simpa [starDupPt, starDupSlot, starDupStk, hb0, hb1, hbs] using eval_wStarRev_2_false_pt2 bs hc
    · simpa [starDupPt, starDupSlot, starDupStk, hb0, hb1, hbs] using eval_wStarRev_2_true_pt2 bs hc
    · simpa [starDupPt, starDupSlot, starDupStk, hb0, hb1, hbs] using eval_wStarRev_2_false_pt1 bs hc
    · simpa [starDupPt, starDupSlot, starDupStk, hb0, hb1, hbs] using eval_wStarRev_2_true_pt1 bs hc

theorem eval_wTailRev_dupTailPt (i : Nat) (hi : i ≥ 1) :
    evalRope (wTailRev (i == 1)) (dupTailPt i) = dupTailPt (i + 1) := by
  match i, hi with
  | 1, _ =>
    simpa [wTailRev, wStarRev, dupTailPt, dupTailStk] using eval_wStarRev_1_true_pt1 [] rfl
  | n + 2, _ =>
    rcases dupTailStk_head_false (n + 2) with ⟨bs, hbs⟩
    have hc : stripOnes (false :: bs) = false :: bs := by rw [← hbs]; exact dupTailStk_canon (n + 2)
    have hpt : dupTailPt (n + 2) = ⟨1, false :: bs, hc⟩ := by
      apply canonPoint_ext <;> simp [dupTailPt, hbs]
    rw [hpt]
    have h1 : ((n + 2 == 1) : Bool) = false := rfl
    rw [h1]
    simpa [wTailRev, wStarRev, dupTailPt, dupTailStk, hbs] using eval_wStarRev_2_true_pt1 bs hc

theorem starDupPt_ne_pt30 (i x : Nat) : starDupPt i x ≠ pt30 := by
  intro h
  have hs := congrArg CanonPoint.slot h
  match i with
  | 0 => simp [starDupPt, starDupSlot, pt30] at hs
  | 1 => simp [starDupPt, starDupSlot, pt30] at hs
  | n + 2 =>
    simp only [starDupPt, starDupSlot, pt30] at hs
    cases hb : natBit x n <;> simp [hb] at hs

theorem dupTailPt_ne_pt30 (i : Nat) : dupTailPt i ≠ pt30 := by
  intro h
  have hs := congrArg CanonPoint.slot h
  simp [dupTailPt, pt30] at hs

theorem pt2010_ne_dupTailPt (i : Nat) : pt2010 ≠ dupTailPt i := by
  intro h
  have hs := congrArg CanonPoint.slot h
  simp [pt2010, dupTailPt] at hs

theorem pt3010_ne_dupTailPt (i : Nat) : pt3010 ≠ dupTailPt i := by
  intro h
  have hs := congrArg CanonPoint.slot h
  simp [pt3010, dupTailPt] at hs

/-! Fast decidable `StepUnique` checker for concrete small-ID blocks (even with symbolic `Rope`/`CanonPoint`!). -/

def checkNodeAtMostOnce (u : Nat) (ns : List (Nat × Cell)) : Bool :=
  (ns.filter (fun p => p.1 == u)).length ≤ 1

def checkEpAtMostOnce (ep : Endpoint) (ws : List Wire) : Bool :=
  (ws.filter (fun w => w.src == ep || w.dst == ep)).length ≤ 1

def checkNoHighSlot (u : Nat) (ws : List Wire) : Bool :=
  ws.all (fun w =>
    (match w.src with | .port v s => !(v == u && s > 2) | .root => true) &&
    (match w.dst with | .port v s => !(v == u && s > 2) | .root => true))

def checkUniqueStep (n : S8S10Net) (p q : Nat) : Bool :=
  checkNodeAtMostOnce p n.nodes &&
  checkNodeAtMostOnce q n.nodes &&
  checkNoHighSlot p n.wires &&
  checkNoHighSlot q n.wires &&
  checkEpAtMostOnce (.port p 0) n.wires &&
  checkEpAtMostOnce (.port p 1) n.wires &&
  checkEpAtMostOnce (.port p 2) n.wires &&
  checkEpAtMostOnce (.port q 0) n.wires &&
  checkEpAtMostOnce (.port q 1) n.wires &&
  checkEpAtMostOnce (.port q 2) n.wires

theorem stepUnique_of_check {n : S8S10Net} {p q : Nat}
    (h : checkUniqueStep n p q = true) : StepUnique n p q := by
  simp only [checkUniqueStep, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, hnq⟩, hhp⟩, hhq⟩, hp0⟩, hp1⟩, hp2⟩, hq0⟩, hq1⟩, hq2⟩
  have hSlot : ∀ (u : Nat), checkNoHighSlot u n.wires = true →
      checkEpAtMostOnce (.port u 0) n.wires = true →
      checkEpAtMostOnce (.port u 1) n.wires = true →
      checkEpAtMostOnce (.port u 2) n.wires = true →
      ∀ s, AtMostOnceEp (.port u s) n.wires := by
    intro u hhi h0 h1 h2 s
    match s with
    | 0 => simpa [checkEpAtMostOnce, AtMostOnceEp] using h0
    | 1 => simpa [checkEpAtMostOnce, AtMostOnceEp] using h1
    | 2 => simpa [checkEpAtMostOnce, AtMostOnceEp] using h2
    | k + 3 =>
      unfold AtMostOnceEp
      have hfilt : n.wires.filter (fun w => w.src == .port u (k + 3) || w.dst == .port u (k + 3)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        have ha := (List.all_eq_true.mp hhi) w hw
        simp only [Bool.and_eq_true] at ha
        intro hor
        simp only [Bool.or_eq_true, beq_iff_eq] at hor
        rcases hor with hs | hd
        · rw [hs] at ha; simp at ha
        · rw [hd] at ha; simp at ha
      rw [hfilt]; simp
  refine ⟨by simpa [checkNodeAtMostOnce, AtMostOnceNode] using hnp,
    by simpa [checkNodeAtMostOnce, AtMostOnceNode] using hnq,
    hSlot p hhp hp0 hp1 hp2, hSlot q hhq hq0 hq1 hq2⟩

theorem runSchedule_step {n n1 nf : S8S10Net} {p q : Nat} {r : RuleKind}
    {rest : List (Nat × Nat)} {tr : TraceStats}
    (hs : stepPair n p q = some (r, n1))
    (hr : runSchedule n1 rest = some (nf, tr)) :
    runSchedule n ((p, q) :: rest) = some (nf, tr.record r) := by
  simp [runSchedule, hs, hr]

theorem scheduleUnique_step {n n1 : S8S10Net} {p q : Nat} {r : RuleKind}
    {rest : List (Nat × Nat)}
    (hu : checkUniqueStep n p q = true)
    (hs : stepPair n p q = some (r, n1))
    (hr : ScheduleUnique n1 rest) :
    ScheduleUnique n ((p, q) :: rest) := by
  simp only [ScheduleUnique, hs]
  exact ⟨stepUnique_of_check hu, hr⟩

/-! Fast symbolic step-reduction engine (`RunAcc`) + `Rope` algebraic simplifications. -/

abbrev cLam : Cell := { tag := .lam, iv := none }
abbrev cApp : Cell := { tag := .app, iv := none }
abbrev cEraNeg : Cell := { tag := .eraNeg, iv := none }
abbrev cNfrcPos : Cell := { tag := .nfrcPos, iv := none }
abbrev cNfrcNeg : Cell := { tag := .nfrcNeg, iv := none }
abbrev cDupPos (p : CanonPoint) : Cell := { tag := .dupPos, iv := some p }
abbrev cDupNeg (p : CanonPoint) : Cell := { tag := .dupNeg, iv := some p }

theorem ropeCat_id_left (r : Rope) : ropeCat .id r = r := by
  cases r <;> rfl

theorem ropeCat_id_right (r : Rope) : ropeCat r .id = r := by
  cases r <;> rfl

theorem ropeRev_id : ropeRev .id = .id := rfl

theorem ropeRev_rev (r : Rope) : ropeRev (.rev r) = r := rfl

theorem ropeLift_id (d : Nat) : ropeLift d .id = .id := by
  cases d <;> rfl

def RunAcc (n : S8S10Net) : List (Nat × Nat) → TraceStats → S8S10Net → TraceStats → Prop
  | [], acc, nf, tr => n = nf ∧ acc = tr
  | (p, q) :: rest, acc, nf, tr =>
    checkUniqueStep n p q = true ∧
    match stepPair n p q with
    | none => False
    | some (r, n1) => RunAcc n1 rest (acc.record r) nf tr

theorem runSchedule_of_runAcc {n nf : S8S10Net} {sched : List (Nat × Nat)} {acc tr : TraceStats}
    (h : RunAcc n sched acc nf tr) :
    ∃ tr0, runSchedule n sched = some (nf, tr0) ∧ ScheduleUnique n sched ∧
      acc.uCommits + tr0.uCommits = tr.uCommits ∧
      acc.dupComm + tr0.dupComm = tr.dupComm := by
  induction sched generalizing n acc with
  | nil =>
    rcases h with ⟨rfl, rfl⟩
    exact ⟨{}, rfl, trivial, by simp, by simp⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    rcases h with ⟨hu, hstep⟩
    cases hs : stepPair n p q with
    | none => rw [hs] at hstep; cases hstep
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      rw [hs] at hstep
      rcases ih hstep with ⟨tr0, hrun, huniq, huC, hdC⟩
      refine ⟨tr0.record r, runSchedule_step hs hrun, scheduleUnique_step hu hs huniq, ?_, ?_⟩
      · simp only [TraceStats.record] at huC ⊢; omega
      · simp only [TraceStats.record] at hdC ⊢; cases r <;> simp at hdC ⊢ <;> omega

theorem runSchedule_of_runAcc_zero {n nf : S8S10Net} {sched : List (Nat × Nat)} {tr : TraceStats}
    (h : RunAcc n sched {} nf tr) :
    runSchedule n sched = some (nf, tr) ∧ ScheduleUnique n sched := by
  rcases runSchedule_of_runAcc h with ⟨tr0, hrun, huniq, huC, hdC⟩
  have htr : tr0 = tr := by
    cases tr0; cases tr; simp only at huC hdC; congr <;> omega
  subst htr
  exact ⟨hrun, huniq⟩

def checkRunAcc (n : S8S10Net) : List (Nat × Nat) → TraceStats → S8S10Net → TraceStats → Bool
  | [], acc, nf, tr => decide (n = nf ∧ acc = tr)
  | (p, q) :: rest, acc, nf, tr =>
    checkUniqueStep n p q &&
    match stepPair n p q with
    | none => false
    | some (r, n1) => checkRunAcc n1 rest (acc.record r) nf tr

theorem runAcc_of_check {n nf : S8S10Net} {sched : List (Nat × Nat)} {acc tr : TraceStats}
    (h : checkRunAcc n sched acc nf tr = true) : RunAcc n sched acc nf tr := by
  induction sched generalizing n acc with
  | nil =>
    simp only [checkRunAcc, decide_eq_true_eq] at h
    exact h
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [checkRunAcc, Bool.and_eq_true] at h
    rcases h with ⟨hu, hm⟩
    refine ⟨hu, ?_⟩
    cases hs : stepPair n p q with
    | none => simp [hs] at hm
    | some rn1 =>
      rcases rn1 with ⟨r, n1⟩
      simp only [hs] at hm ⊢
      exact ih hm

/-! ### 4B. The 6 Concrete Small-ID Local Reduction Blocks (`Block 0, 1, 2, 3a, 3b, 3c`) -/

/-- Exact rope on `lam_p.1 -- app_p1.0` emitted by `Block 0`. -/
def wP0 : Rope := .cat (.rev (.cat x0m x0m)) x0p2

/-- Exact `Block 0` input (`encTerm (.app h0Lam (.var 1)) (.port 90 1) 0` + `91.1 -- 0.1 : x0p`). -/
def block0In : S8S10Net :=
  let res := encTerm (.app h0Lam (.var 1)) (.port 90 1) 0
  { nodes := res.nodes, wires := res.wires ++ [{ src := .port 91 1, dst := .port 0 1, rope := x0p }], nextId := 100 }

def block0Sched : List (Nat × Nat) := [(1, 0), (4, 3), (16, 15), (100, 7), (101, 11)]

def block0Out : S8S10Net :=
  { nodes := [
      (102, cDupPos pt10), (103, cDupNeg pt10), (2, cLam), (5, cApp),
      (6, cApp), (8, cLam), (9, cLam), (10, cEraNeg), (12, cLam),
      (14, cEraNeg), (13, cLam), (17, cApp)
    ],
    wires := [
      { src := .port 12 0, dst := .port 102 2, rope := wTInit },
      { src := .port 5 1, dst := .port 103 2, rope := wTInit },
      { src := .port 8 0, dst := .port 102 1, rope := wTInit },
      { src := .port 6 1, dst := .port 103 1, rope := wTInit },
      { src := .port 102 0, dst := .port 17 1, rope := .id },
      { src := .port 103 0, dst := .port 17 2, rope := .id },
      { src := .port 2 2, dst := .port 5 2, rope := x0p },
      { src := .port 91 1, dst := .port 6 0, rope := wP0 },
      { src := .port 90 1, dst := .port 2 0, rope := x0p },
      { src := .port 2 1, dst := .port 17 0, rope := x0p },
      { src := .port 5 0, dst := .port 6 2, rope := .id },
      { src := .port 8 1, dst := .port 9 2, rope := x0p },
      { src := .port 8 2, dst := .port 9 0, rope := .id },
      { src := .port 9 1, dst := .port 10 0, rope := .id },
      { src := .port 12 1, dst := .port 14 0, rope := .id },
      { src := .port 12 2, dst := .port 13 0, rope := .id },
      { src := .port 13 1, dst := .port 13 2, rope := .id }
    ],
    nextId := 104 }

theorem block0_run :
    runSchedule block0In block0Sched = some (block0Out, { uCommits := 5, dupComm := 0 }) ∧
    ScheduleUnique block0In block0Sched := by
  apply runSchedule_of_runAcc_zero
  apply runAcc_of_check
  rfl

/-! `Block 2`: 3-step closing block (`bind_lam_k >< bind_app_k`, `lam_c >< app_3`, `lam_w >< app_c`). -/

def w2Step1 (wC : Rope) : Rope :=
  ropeRev (ropeCat (ropeRev (ropeCat x0m (ropeRev wC))) (ropeCat x0m x0p))

def w2Step2 (wC : Rope) : Rope :=
  ropeCat (ropeRev (ropeCat x0m (w2Step1 wC))) x0p2

def w2BodyQ (wC wLamOut : Rope) : Rope :=
  ropeCat (ropeRev (ropeCat x0m (w2Step1 wC))) wLamOut

def w2AppQArg (wC wArg : Rope) : Rope :=
  ropeRev (ropeCat (ropeCat (ropeLift 1 (w2Step2 wC)) x0m) (ropeRev wArg))

def block2In (wC wLamOut wStarIn wTailIn : Rope) : S8S10Net :=
  { nodes := [
      (0, cApp), (1, cApp), (2, cLam), (3, cLam),
      (4, cApp), (5, cLam), (6, cApp)
    ],
    wires := [
      { src := .port 90 2, dst := .port 0 2, rope := .id },
      { src := .port 0 0, dst := .port 1 2, rope := wC },
      { src := .port 1 0, dst := .port 2 0, rope := .id },
      { src := .port 2 1, dst := .port 2 2, rope := .id },
      { src := .port 1 1, dst := .port 5 0, rope := x0p },
      { src := .port 0 1, dst := .port 3 0, rope := .id },
      { src := .port 3 1, dst := .port 4 1, rope := .id },
      { src := .port 3 2, dst := .port 4 2, rope := .id },
      { src := .port 90 1, dst := .port 4 0, rope := x0p },
      { src := .port 5 1, dst := .port 6 0, rope := x0p2 },
      { src := .port 5 2, dst := .port 91 1, rope := wLamOut },
      { src := .port 92 0, dst := .port 6 1, rope := wStarIn },
      { src := .port 93 0, dst := .port 6 2, rope := wTailIn }
    ],
    nextId := 100 }

def block2Sched : List (Nat × Nat) := [(2, 1), (5, 0), (3, 6)]

def block2Out (wC wLamOut wStarIn wTailIn : Rope) : S8S10Net :=
  { nodes := [(4, cApp)],
    wires := [
      { src := .port 92 0, dst := .port 4 1, rope := w2AppQArg wC wStarIn },
      { src := .port 93 0, dst := .port 4 2, rope := w2AppQArg wC wTailIn },
      { src := .port 90 2, dst := .port 91 1, rope := w2BodyQ wC wLamOut },
      { src := .port 90 1, dst := .port 4 0, rope := x0p }
    ],
    nextId := 100 }

theorem eval_w2Step1_slot_zero (n : Nat) :
    (evalRope (w2Step1 (wChain n)) pt0).slot = 0 := by
  simp only [w2Step1, evalRope_ropeRev_cat, evalRope_rev_rev]
  have h1 : evalRope (ropeRev x0m) (evalRope (ropeRev x0p) pt0) = pt0 := rfl
  rw [h1, evalRope_cat]
  exact eval_rev_wChain_slot_zero n (evalRope x0m pt0) rfl

theorem rope_rec_id (r : Rope) :
    Rope.rec Rope.id (fun m k towardsB => Rope.bshift m k towardsB)
      (fun a b _ _ => a.cat b) (fun r _ => r.rev) (fun d r _ => Rope.lift d r) r = r := by
  cases r <;> rfl

theorem rope_rec_cat_left {a : Rope} (ha : a ≠ .id) (b : Rope) :
    Rope.rec a (fun m k towardsB => a.cat (Rope.bshift m k towardsB))
      (fun x y _ _ => a.cat (x.cat y)) (fun r _ => a.cat r.rev)
      (fun d r _ => a.cat (Rope.lift d r)) b = ropeCat a b := by
  cases a with
  | id => exact absurd rfl ha
  | _ => cases b <;> rfl

theorem rope_rec_cat_right {b : Rope} (hb : b ≠ .id) (a : Rope) :
    Rope.rec b (fun m k towardsB => (Rope.bshift m k towardsB).cat b)
      (fun x y _ _ => (x.cat y).cat b) (fun r _ => r.rev.cat b)
      (fun d r _ => (Rope.lift d r).cat b) a = ropeCat a b := by
  cases b with
  | id => exact absurd rfl hb
  | _ => cases a <;> rfl

/-- Normalized ropes (never `.rev` around non-`.cat`), closed under `ropeCat`, `ropeRev`, `ropeLift`. -/
def RopeNorm : Rope → Prop
  | .id => True
  | .bshift _ _ _ => True
  | .cat _ _ => True
  | .rev (.cat _ _) => True
  | .rev _ => False
  | .lift _ r => RopeNorm r

theorem ropeRev_invol_of_norm {r : Rope} (h : RopeNorm r) : ropeRev (ropeRev r) = r := by
  induction r with
  | id => rfl
  | bshift m k tb => cases tb <;> rfl
  | cat a b => rfl
  | rev r =>
    cases r with
    | cat a b => rfl
    | _ => cases h
  | lift d r ih => simp [ropeRev, ih h]

theorem ropeRev_rev_rev_of_norm {r : Rope} (h : RopeNorm r) :
    ropeRev (ropeRev (ropeRev r)) = ropeRev r := by
  rw [ropeRev_invol_of_norm h]

theorem ropeNorm_ropeRev {r : Rope} (h : RopeNorm r) : RopeNorm (ropeRev r) := by
  induction r with
  | id => trivial
  | bshift m k tb => trivial
  | cat a b => trivial
  | rev r =>
    cases r with
    | cat a b => trivial
    | _ => cases h
  | lift d r ih => exact ih h

theorem ropeNorm_ropeCat (a b : Rope) (ha : RopeNorm a) (hb : RopeNorm b) :
    RopeNorm (ropeCat a b) := by
  cases a <;> cases b <;> first | exact ha | exact hb | trivial

theorem ropeNorm_ropeLift (d : Nat) (r : Rope) (hr : RopeNorm r) :
    RopeNorm (ropeLift d r) := by
  cases d with
  | zero => simpa [ropeLift] using hr
  | succ d =>
    cases r <;> first | exact hr | trivial

theorem eval_w2Step2_slot_ne_zero (n : Nat) :
    (evalRope (w2Step2 (wChain n)) pt0).slot ≠ 0 := by
  simp only [w2Step2, w2Step1, evalRope_cat, evalRope_ropeRev_cat, evalRope_rev_rev]
  rw [eval_wChain_zero n]
  have h1 : evalRope (ropeRev x0m) ⟨n, [], rfl⟩ = ⟨n + 1, [], rfl⟩ := by
    cases n <;> simp [x0m, ropeRev, evalRope, iterStep, evalStepFwd]
  rw [h1]
  have h2 : evalRope x0p (evalRope x0m ⟨n + 1, [], rfl⟩) = ⟨n + 1, [], rfl⟩ := by
    cases n with
    | zero => rfl
    | succ m => simp [x0m, x0p, evalRope, iterStep, evalStepBwd, evalStepFwd]
  rw [h2]
  have h3 : evalRope (ropeRev x0m) ⟨n + 1, [], rfl⟩ = ⟨n + 2, [], rfl⟩ := by
    simp [x0m, ropeRev, evalRope, iterStep, evalStepFwd]
  rw [h3]
  simp [x0p2, evalRope, iterStep, evalStepFwd]

/-- Linear-time zero-thunk-duplication single-step helper for `RunAcc`. -/
theorem runAcc_step_of {n nf : S8S10Net} {p q : Nat} {rest : List (Nat × Nat)} {acc tr : TraceStats}
    (hu : checkUniqueStep n p q = true)
    (h : (fun res => match res with
      | none => False
      | some (r, n1) => RunAcc n1 rest (acc.record r) nf tr) (stepPair n p q)) :
    RunAcc n ((p, q) :: rest) acc nf tr := ⟨hu, h⟩

macro "reduce_step" : tactic =>
  `(tactic| (
    refine runAcc_step_of rfl ?_
    conv => arg 2; reduce
    try simp only [rope_rec_id, ropeCat_id_left, ropeCat_id_right, ropeRev_id, ropeRev_rev]
    dsimp only [TraceStats.record]))

/-! Parametric opaque-`Rope` graph rewiring (`stepPairP`) so `reduce` NEVER unfolds `ropeCat`/`ropeRev`! -/

def extractWireP (revFn : Rope → Rope) (ep : Endpoint) : List Wire → Option ((Endpoint × Rope) × List Wire)
  | [] => none
  | w :: rest =>
    if w.src = ep then some ((w.dst, w.rope), rest)
    else if w.dst = ep then some ((w.src, revFn w.rope), rest)
    else
      match extractWireP revFn ep rest with
      | none => none
      | some (found, rest') => some (found, w :: rest')

def extractAuxListP (revFn : Rope → Rope) (posId negId ka : Nat) :
    List (Endpoint × Nat) → List Wire → List SockWire × List Wire
  | [], ws => ([], ws)
  | (ep, sidx) :: rest, ws =>
    match extractWireP revFn ep ws with
    | none => extractAuxListP revFn posId negId ka rest ws
    | some ((mate, r), ws') =>
      let (sws, ws'') := extractAuxListP revFn posId negId ka rest ws'
      ({ src := .sock sidx, dst := mapToSock posId negId ka mate, rope := r } :: sws, ws'')

def extractSockWireP (revFn : Rope → Rope) (se : SockEp) : List SockWire → Option ((SockEp × Rope) × List SockWire)
  | [] => none
  | w :: rest =>
    if w.src = se then some ((w.dst, w.rope), rest)
    else if w.dst = se then some ((w.src, revFn w.rope), rest)
    else
      match extractSockWireP revFn se rest with
      | none => none
      | some (found, rest') => some (found, w :: rest')

def contractOneSockP (catFn : Rope → Rope → Rope) (revFn : Rope → Rope) (idx : Nat) (ws : List SockWire) : List SockWire :=
  match extractSockWireP revFn (.sock idx) ws with
  | none => ws
  | some ((e1, w1), ws1) =>
    match extractSockWireP revFn (.sock idx) ws1 with
    | none => ws
    | some ((e2, w2), ws2) =>
      { src := e1, dst := e2, rope := catFn (revFn w1) w2 } :: ws2

def contractSocketsP (catFn : Rope → Rope → Rope) (revFn : Rope → Rope) : Nat → List SockWire → List Wire
  | 0, ws =>
    ws.filterMap fun sw =>
      match sw.src, sw.dst with
      | .ext a, .ext b => some ⟨a, b, sw.rope⟩
      | _, _ => none
  | n + 1, ws => contractSocketsP catFn revFn n (contractOneSockP catFn revFn n ws)

def stepPairP (catFn : Rope → Rope → Rope) (revFn : Rope → Rope)
    (n : S8S10Net) (p q : Nat)
    (ruleFn : Cell → Cell → Rope → Nat → Nat → Nat → Option (RuleKind × List (Nat × Cell) × List SockWire × Nat)) :
    Option (RuleKind × S8S10Net) :=
  match extractNode p n.nodes with
  | none => none
  | some (a, nodes1) =>
    match extractNode q nodes1 with
    | none => none
    | some (b, restNodes) =>
      if tagPrincipal a.tag != true || tagPrincipal b.tag != false then none
      else
        match extractWireP revFn (.port p 0) n.wires with
        | none => none
        | some ((mateP, w_ab), wires1) =>
          if mateP != .port q 0 then none
          else
            let ka := (tagAux a.tag).length
            let kb := (tagAux b.tag).length
            let (outerSocks, restWires) := extractAuxListP revFn p q ka (auxSpecs p q ka kb) wires1
            match ruleFn a b w_ab ka kb n.nextId with
            | none => none
            | some (rule, newNodes, patches, nextId') =>
              let contracted := contractSocketsP catFn revFn (ka + kb) (patches ++ outerSocks)
              some (rule, { nodes := newNodes ++ restNodes, wires := contracted ++ restWires, nextId := nextId' })

theorem extractWireP_eq (ep : Endpoint) (ws : List Wire) :
    extractWireP ropeRev ep ws = extractWire ep ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih => simp [extractWireP, extractWire, ih]

theorem extractAuxListP_eq (posId negId ka : Nat) (specs : List (Endpoint × Nat)) (ws : List Wire) :
    extractAuxListP ropeRev posId negId ka specs ws = extractAuxList posId negId ka specs ws := by
  induction specs generalizing ws with
  | nil => rfl
  | cons sp tl ih =>
    rcases sp with ⟨ep, sidx⟩
    simp only [extractAuxListP, extractAuxList, extractWireP_eq]
    cases extractWire ep ws with
    | none => exact ih ws
    | some r => simp [ih r.2]

theorem extractSockWireP_eq (se : SockEp) (ws : List SockWire) :
    extractSockWireP ropeRev se ws = extractSockWire se ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih => simp [extractSockWireP, extractSockWire, ih]

theorem contractOneSockP_eq (idx : Nat) (ws : List SockWire) :
    contractOneSockP ropeCat ropeRev idx ws = contractOneSock idx ws := by
  simp [contractOneSockP, contractOneSock, extractSockWireP_eq]

theorem contractSocketsP_eq (n : Nat) (ws : List SockWire) :
    contractSocketsP ropeCat ropeRev n ws = contractSockets n ws := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih => simp [contractSocketsP, contractSockets, contractOneSockP_eq, ih]

theorem ropeRev_bshift (m k : Nat) (tb : Bool) :
    ropeRev (.bshift m k tb) = .bshift m k (!tb) := rfl

theorem ropeRev_rev_cat_bshiftL (m k : Nat) (tb : Bool) (b : Rope) :
    ropeRev (ropeRev (ropeCat (.bshift m k tb) b)) = ropeCat (.bshift m k tb) b := by
  cases b <;> cases tb <;> rfl

theorem ropeRev_rev_cat_bshiftR (a : Rope) (m k : Nat) (tb : Bool) :
    ropeRev (ropeRev (ropeCat a (.bshift m k tb))) = ropeCat a (.bshift m k tb) := by
  cases a <;> cases tb <;> rfl

theorem stepPair_eq_P {n : S8S10Net} {p q : Nat}
    {ruleFn : Cell → Cell → Rope → Nat → Nat → Nat → Option (RuleKind × List (Nat × Cell) × List SockWire × Nat)}
    (h : match extractNode p n.nodes with
      | some (a, nodes1) =>
        match extractNode q nodes1 with
        | some (b, _) =>
          match extractWire (.port p 0) n.wires with
          | some ((_, w_ab), _) =>
            stepPairRule a b w_ab (tagAux a.tag).length (tagAux b.tag).length n.nextId =
              ruleFn a b w_ab (tagAux a.tag).length (tagAux b.tag).length n.nextId
          | none => True
        | none => True
      | none => True) :
    stepPair n p q = stepPairP ropeCat ropeRev n p q ruleFn := by
  unfold stepPair stepPairP
  cases h1 : extractNode p n.nodes with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨a, nodes1⟩; simp only [h1] at h ⊢
    cases h2 : extractNode q nodes1 with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨b, restNodes⟩; simp only [h2] at h ⊢
      by_cases hpol : (tagPrincipal a.tag != true || tagPrincipal b.tag != false) = true
      · rw [if_pos hpol, if_pos hpol]
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte, extractWireP_eq]
        cases h3 : extractWire (.port p 0) n.wires with
        | none => rfl
        | some p3 =>
          rcases p3 with ⟨⟨mateP, w_ab⟩, wires1⟩; simp only [h3] at h ⊢
          by_cases hm : (mateP != .port q 0) = true
          · rw [if_pos hm, if_pos hm]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, extractAuxListP_eq, h, contractSocketsP_eq]

/-- Precomputed local rule handlers for `stepPairP`. -/
def ruleBeta (wBeta : Rope) (_ _ : Cell) (_ : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  some (.beta, [], [SockWire.mk (.sock 0) (.sock ka) wBeta, SockWire.mk (.sock 1) (.sock (ka + 1)) wBeta], nid)

def ruleDupComm (ja jb : CanonPoint) (_ _ : Cell) (w_ab : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  some (.dupComm,
    [(nid, cDupNeg jb), (nid + 1, cDupNeg jb), (nid + 2, cDupPos ja), (nid + 3, cDupPos ja)],
    [ SockWire.mk (.sock 0) (.ext (.port nid 0)) .id,
      SockWire.mk (.sock 1) (.ext (.port (nid + 1) 0)) .id,
      SockWire.mk (.ext (.port (nid + 2) 0)) (.sock ka) .id,
      SockWire.mk (.ext (.port (nid + 3) 0)) (.sock (ka + 1)) .id,
      SockWire.mk (.ext (.port nid 1)) (.ext (.port (nid + 2) 1)) w_ab,
      SockWire.mk (.ext (.port nid 2)) (.ext (.port (nid + 3) 1)) w_ab,
      SockWire.mk (.ext (.port (nid + 1) 1)) (.ext (.port (nid + 2) 2)) w_ab,
      SockWire.mk (.ext (.port (nid + 1) 2)) (.ext (.port (nid + 3) 2)) w_ab ], nid + 4)

def ruleDupAnn (_ _ : Cell) (w_ab : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  some (.dupAnn, [], [SockWire.mk (.sock 0) (.sock ka) w_ab, SockWire.mk (.sock 1) (.sock (ka + 1)) w_ab], nid)

def ruleDupLam (jbLifted : CanonPoint) (_ _ : Cell) (w_ab : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  some (.dupLam,
    [(nid, cLam), (nid + 1, cLam), (nid + 2, cDupPos jbLifted), (nid + 3, cDupNeg jbLifted)],
    [ SockWire.mk (.ext (.port nid 0)) (.sock ka) w_ab,
      SockWire.mk (.ext (.port (nid + 1) 0)) (.sock (ka + 1)) w_ab,
      SockWire.mk (.sock 0) (.ext (.port (nid + 2) 0)) .id,
      SockWire.mk (.sock 1) (.ext (.port (nid + 3) 0)) .id,
      SockWire.mk (.ext (.port (nid + 2) 1)) (.ext (.port nid 1)) .id,
      SockWire.mk (.ext (.port (nid + 2) 2)) (.ext (.port (nid + 1) 1)) .id,
      SockWire.mk (.ext (.port (nid + 3) 1)) (.ext (.port nid 2)) .id,
      SockWire.mk (.ext (.port (nid + 3) 2)) (.ext (.port (nid + 1) 2)) .id ], nid + 4)

def ruleDupApp (ja : CanonPoint) (_ _ : Cell) (w_ab : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  some (.dupApp,
    [(nid, cApp), (nid + 1, cApp), (nid + 2, cDupNeg ja), (nid + 3, cDupPos ja)],
    [ SockWire.mk (.sock 0) (.ext (.port nid 0)) w_ab,
      SockWire.mk (.sock 1) (.ext (.port (nid + 1) 0)) w_ab,
      SockWire.mk (.ext (.port (nid + 2) 0)) (.sock ka) .id,
      SockWire.mk (.ext (.port (nid + 3) 0)) (.sock (ka + 1)) .id,
      SockWire.mk (.ext (.port nid 1)) (.ext (.port (nid + 2) 1)) .id,
      SockWire.mk (.ext (.port (nid + 1) 1)) (.ext (.port (nid + 2) 2)) .id,
      SockWire.mk (.ext (.port nid 2)) (.ext (.port (nid + 3) 1)) .id,
      SockWire.mk (.ext (.port (nid + 1) 2)) (.ext (.port (nid + 3) 2)) .id ], nid + 4)

def ruleEra (a b : Cell) (_ : Rope) (ka _ nid : Nat) :
    Option (RuleKind × List (Nat × Cell) × List SockWire × Nat) :=
  match a.tag, b.tag with
  | .eraPos, tb =>
    let aux := tagAux tb
    let newNodes := (List.range aux.length).map fun j =>
      let pol := aux.getD j false
      (nid + j, Cell.mk (if pol then .eraPos else .eraNeg) none)
    let patches := (List.range aux.length).map fun j =>
      SockWire.mk (.sock (ka + j)) (.ext (.port (nid + j) 0)) .id
    some (.era, newNodes, patches, nid + aux.length)
  | ta, .eraNeg =>
    let aux := tagAux ta
    let newNodes := (List.range aux.length).map fun j =>
      let pol := aux.getD j false
      (nid + j, Cell.mk (if pol then .eraPos else .eraNeg) none)
    let patches := (List.range aux.length).map fun j =>
      SockWire.mk (.sock j) (.ext (.port (nid + j) 0)) .id
    some (.era, newNodes, patches, nid + aux.length)
  | _, _ => none

/-- Zero-generalize-collision single-step helper: abstracts `ropeCat`/`ropeRev` ONLY inside `stepPairP`! -/
theorem runAcc_stepP_of {n nf : S8S10Net} {p q : Nat} {rest : List (Nat × Nat)} {acc tr : TraceStats}
    {ruleFn : Cell → Cell → Rope → Nat → Nat → Nat → Option (RuleKind × List (Nat × Cell) × List SockWire × Nat)}
    (hu : checkUniqueStep n p q = true)
    (heq : stepPair n p q = stepPairP ropeCat ropeRev n p q ruleFn)
    (h : ∀ (cf : Rope → Rope → Rope) (rf : Rope → Rope), cf = ropeCat → rf = ropeRev →
      (fun res => match res with
        | none => False
        | some (r, n1) => RunAcc n1 rest (acc.record r) nf tr) (stepPairP cf rf n p q ruleFn)) :
    RunAcc n ((p, q) :: rest) acc nf tr := by
  refine ⟨hu, ?_⟩
  rw [heq]
  exact h ropeCat ropeRev rfl rfl

/-- Reduces `stepPairP cf rf n p q ruleFn` cleanly without EVER unfolding `ropeCat` or `ropeRev`! -/
macro "eval_stepP" : tactic =>
  `(tactic| (
    intro cf_ rf_ hcf_ hrf_
    conv => arg 2; reduce
    subst hcf_
    subst hrf_
    try simp only [ropeCat_id_left, ropeCat_id_right, ropeRev_id, ropeRev_rev, ropeRev_bshift,
      ropeRev_rev_cat_bshiftL, ropeRev_rev_cat_bshiftR, Bool.not_true, Bool.not_false]
    dsimp only [TraceStats.record]))

/-! `Block 1`: Unified 27-step inductive layer block (covers BOTH `i = 0` (`isFirst = true`)
    and ALL `i ≥ 1` (`isFirst = false`), for both bits `b : Bool`!). -/

def b1TargetPt (isFirst : Bool) : CanonPoint := if isFirst then pt20 else pt30

def b1LamAppRope (isFirst : Bool) : Rope := if isFirst then x0p else x0p2

def b1StepN (isFirst : Bool) : Nat := if isFirst then 1 else 2

def block1In (isFirst b : Bool) (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope) : S8S10Net :=
  let res := encTerm (.app (stepLam b) (.var 0)) (.port 91 1) 22
  let epLamOut : Endpoint := if isFirst then .port 92 2 else .port 92 1
  let epPrevP  : Endpoint := if isFirst then .port 93 1 else .port 93 2
  let epPrevQ  : Endpoint := if isFirst then .port 92 1 else .port 94 2
  let wTailP : Wire :=
    if isFirst then { src := epPrevP, dst := .port 3 1, rope := wPrevP }
    else { src := .port 3 1, dst := epPrevP, rope := wPrevP }
  let wTailQ : Wire :=
    if isFirst then { src := epPrevQ, dst := .port 3 2, rope := wPrevQ }
    else { src := .port 3 2, dst := epPrevQ, rope := wPrevQ }
  let t0Ws : List Wire :=
    if isFirst then
      [ { src := .port 4 1, dst := .port 5 2, rope := x0p },
        { src := .port 4 2, dst := .port 5 0, rope := .id },
        { src := .port 5 1, dst := .port 6 0, rope := .id } ]
    else
      [ { src := .port 5 2, dst := .port 4 1, rope := x0m },
        { src := .port 5 0, dst := .port 4 2, rope := .id },
        { src := .port 6 0, dst := .port 5 1, rope := .id } ]
  let t1Ws : List Wire :=
    if isFirst then
      [ { src := .port 7 1, dst := .port 9 0, rope := .id },
        { src := .port 7 2, dst := .port 8 0, rope := .id },
        { src := .port 8 1, dst := .port 8 2, rope := .id } ]
    else
      [ { src := .port 9 0, dst := .port 7 1, rope := .id },
        { src := .port 8 0, dst := .port 7 2, rope := .id },
        { src := .port 8 2, dst := .port 8 1, rope := .id } ]
  { nodes := [(20, cApp), (21, cLam)] ++ res.nodes ++ [
      (0, cLam), (1, cApp), (2, cDupPos ivStar), (3, cDupNeg ivTail),
      (4, cLam), (5, cLam), (6, cEraNeg), (7, cLam), (8, cLam), (9, cEraNeg)
    ],
    wires := [
      { src := .port 90 0, dst := .port 20 2, rope := wC },
      { src := .port 20 0, dst := .port 21 0, rope := .id },
      { src := .port 21 1, dst := .port 22 1, rope := .id },
      { src := .port 21 2, dst := .port 91 2, rope := .id }
    ] ++ res.wires ++ [
      { src := .port 20 1, dst := .port 0 0, rope := x0p },
      { src := .port 0 1, dst := .port 1 0, rope := b1LamAppRope isFirst },
      { src := .port 0 2, dst := epLamOut, rope := wLamOut },
      { src := .port 2 0, dst := .port 1 1, rope := wStarIn },
      { src := .port 3 0, dst := .port 1 2, rope := wTailIn },
      wTailP, wTailQ,
      { src := .port 4 0, dst := .port 2 1, rope := wT0 },
      { src := .port 7 0, dst := .port 2 2, rope := wT1 }
    ] ++ t0Ws ++ t1Ws,
    nextId := 100 }

def block1Sched (b : Bool) : List (Nat × Nat) :=
  if !b then
    [(21, 20), (23, 22), (0, 31), (100, 25), (101, 27), (102, 1), (2, 106),
     (4, 108), (5, 115), (7, 109), (8, 123), (26, 104), (28, 105), (107, 3),
     (111, 30), (113, 132), (114, 119), (117, 135), (118, 6), (121, 133),
     (122, 9), (125, 141), (126, 127), (134, 137), (136, 139), (140, 143), (144, 145)]
  else
    [(21, 20), (23, 22), (0, 31), (100, 25), (101, 27), (102, 1), (2, 106),
     (4, 108), (5, 115), (7, 109), (8, 123), (26, 104), (28, 105), (107, 3),
     (110, 30), (112, 132), (114, 119), (116, 135), (118, 6), (120, 133),
     (122, 9), (124, 141), (126, 127), (134, 137), (136, 138), (140, 142), (144, 145)]

def block1Out (isFirst b : Bool) (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope) : S8S10Net :=
  let o : Nat := if b then 1 else 0
  let epLamOut : Endpoint := if isFirst then .port 92 2 else .port 92 1
  let epPrevP  : Endpoint := if isFirst then .port 93 1 else .port 93 2
  let epPrevQ  : Endpoint := if isFirst then .port 92 1 else .port 94 2
  let jaStar := evalRope wStarIn ivStar
  let jaTail := evalRope (ropeRev wTailIn) (b1TargetPt isFirst)
  let jbTail := evalRope wTailIn ivTail
  let wPOut := if isFirst then ropeRev wPrevP else wPrevP
  let wQOut := if isFirst then ropeRev wPrevQ else wPrevQ
  { nodes := [
      (142 + o, cEraNeg), (138 + o, cEraNeg),
      (128, cDupNeg jbTail), (129, cDupNeg jbTail),
      (130, cDupPos jaTail), (131, cDupPos jaTail),
      (124 + o, cLam), (120 + o, cLam), (116 + o, cLam), (112 + o, cLam),
      (110 + o, cDupPos jaStar), (103, cDupNeg pt10),
      (24, cLam), (29, cApp)
    ],
    wires := [
      { src := .port (124 + o) 2, dst := .port (124 + o) 1, rope := .id },
      { src := .port (142 + o) 0, dst := .port (120 + o) 1, rope := .id },
      { src := .port (138 + o) 0, dst := .port (116 + o) 1, rope := .id },
      { src := .port (116 + o) 2, dst := .port (112 + o) 1, rope := x0m },
      { src := .port 128 0, dst := .port 103 2, rope := wTailOut isFirst },
      { src := .port 129 0, dst := .port 29 2, rope := wTailRev isFirst },
      { src := .port 130 0, dst := epPrevP, rope := wPOut },
      { src := .port 131 0, dst := epPrevQ, rope := wQOut },
      { src := .port 128 1, dst := .port 130 1, rope := ropeRev wTailIn },
      { src := .port 128 2, dst := .port 131 1, rope := ropeRev wTailIn },
      { src := .port 129 1, dst := .port 130 2, rope := ropeRev wTailIn },
      { src := .port 129 2, dst := .port 131 2, rope := ropeRev wTailIn },
      { src := .port (110 + o) 0, dst := .port 29 1, rope := wStarRev isFirst b },
      { src := .port (124 + o) 0, dst := .port (120 + o) 2, rope := .id },
      { src := .port (120 + o) 0, dst := .port (110 + o) 2, rope := ropeCat wT1 wStarIn },
      { src := .port (116 + o) 0, dst := .port (112 + o) 2, rope := .id },
      { src := .port (112 + o) 0, dst := .port (110 + o) 1, rope := ropeCat wT0 wStarIn },
      { src := .port 24 2, dst := .port 103 1, rope := .rev wB1 },
      { src := .port 103 0, dst := epLamOut, rope := wLamOut },
      { src := .port 91 1, dst := .port 24 0, rope := x0p },
      { src := .port 90 0, dst := .port 91 2, rope := ropeRev (ropeCat x0m (ropeRev wC)) },
      { src := .port 24 1, dst := .port 29 0, rope := x0p2 }
    ],
    nextId := 146 }

theorem s8s10Beta_wB1 : s8s10BetaRope (.cat wBase x0p) = wB1 := rfl
theorem s8s10Beta_wB2 : s8s10BetaRope (.cat (.cat wBase x0p) x0p) = wB2 := rfl
theorem s8s10Beta_wM (isFirst : Bool) :
    s8s10BetaRope (.rev (.cat (.bshift 0 (b1StepN isFirst) true) wB1)) = wM (b1StepN isFirst) := by
  cases isFirst <;> rfl
theorem s8s10Beta_wN (isFirst : Bool) :
    s8s10BetaRope (.rev (.cat (.bshift 0 (b1StepN isFirst) true) wB2)) = wN (b1StepN isFirst) := by
  cases isFirst <;> rfl

theorem ropeRev_wB1 : ropeRev wB1 = .rev wB1 := rfl
theorem ropeRev_wB2 : ropeRev wB2 = .rev wB2 := rfl
theorem ropeRev_wM (n : Nat) : ropeRev (wM n) = .rev (wM n) := rfl
theorem ropeRev_wN (n : Nat) : ropeRev (wN n) = .rev (wN n) := rfl
theorem ropeRev_rev_wB1 : ropeRev (ropeRev wB1) = wB1 := rfl
theorem ropeRev_rev_wB2 : ropeRev (ropeRev wB2) = wB2 := rfl
theorem ropeRev_rev_wM (n : Nat) : ropeRev (ropeRev (wM n)) = wM n := rfl
theorem ropeRev_rev_wN (n : Nat) : ropeRev (ropeRev (wN n)) = wN n := rfl

theorem rope_rec_cat_any (a b : Rope) :
    Rope.rec b
      (fun m k tb =>
        Rope.rec (Rope.bshift m k tb)
          (fun m1 k1 tb1 => (Rope.bshift m k tb).cat (Rope.bshift m1 k1 tb1))
          (fun x y _ _ => (Rope.bshift m k tb).cat (x.cat y))
          (fun r _ => (Rope.bshift m k tb).cat r.rev)
          (fun d r _ => (Rope.bshift m k tb).cat (Rope.lift d r)) b)
      (fun x y _ _ =>
        Rope.rec (x.cat y)
          (fun m k tb => (x.cat y).cat (Rope.bshift m k tb))
          (fun x1 y1 _ _ => (x.cat y).cat (x1.cat y1))
          (fun r _ => (x.cat y).cat r.rev)
          (fun d r _ => (x.cat y).cat (Rope.lift d r)) b)
      (fun r _ =>
        Rope.rec r.rev
          (fun m k tb => r.rev.cat (Rope.bshift m k tb))
          (fun x y _ _ => r.rev.cat (x.cat y))
          (fun r1 _ => r.rev.cat r1.rev)
          (fun d r1 _ => r.rev.cat (Rope.lift d r1)) b)
      (fun d r _ =>
        Rope.rec (Rope.lift d r)
          (fun m k tb => (Rope.lift d r).cat (Rope.bshift m k tb))
          (fun x y _ _ => (Rope.lift d r).cat (x.cat y))
          (fun r1 _ => (Rope.lift d r).cat r1.rev)
          (fun d1 r1 _ => (Rope.lift d r).cat (Rope.lift d1 r1)) b)
      a = ropeCat a b := by
  cases a <;> cases b <;> rfl

macro "b1_era_step" : tactic =>
  `(tactic| (
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleEra) rfl) ?_
    eval_stepP))

macro "b1_part1" "(" ivS:term "," wS:term "," wT0_:term "," tPt:term "," jaS:term "," jbS:term "," p0:term "," p01:term "," p02:term "," hWStarR:term "," hWT0R:term "," hStar:term ")" : tactic =>
  `(tactic| (
    unfold block1In block1Sched encTerm stepLam b1LamAppRope
    dsimp only [Bool.not_false, Bool.not_true, ↓reduceIte]
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta x0m) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta x0m) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupLam pt10) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta wB1) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta wB2) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupApp $tPt) (by dsimp only [extractNode, extractWire, tagAux]; rfl)) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupComm $jaS $jbS) (by
      change stepPairRule (cDupPos $ivS) (cDupNeg $tPt) (ropeRev (ropeRev $wS)) 2 2 108 =
             ruleDupComm $jaS $jbS (cDupPos $ivS) (cDupNeg $tPt) (ropeRev (ropeRev $wS)) 2 2 108
      rw [$hWStarR:term]
      unfold stepPairRule ruleDupComm; simp [$jaS:term, $jbS:term, $tPt:term, $hStar:term])) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupLam $p01) (by
      change stepPairRule cLam (cDupNeg $jbS) (ropeRev (ropeRev $wT0_)) 2 2 112 =
             ruleDupLam $p01 cLam (cDupNeg $jbS) (ropeRev (ropeRev $wT0_)) 2 2 112
      rw [$hWT0R:term]
      unfold stepPairRule ruleDupLam; simp [$p01:term, $p0:term])) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupLam $p02) (by
      change stepPairRule cLam (cDupNeg $p01) .id 2 2 116 =
             ruleDupLam $p02 cLam (cDupNeg $p01) .id 2 2 116
      unfold stepPairRule ruleDupLam; simp [$p02:term, $p01:term, evalRope, ropeRev])) ?_; eval_stepP))

macro "b1_part2" "(" ivT:term "," wT_:term "," wT1_:term "," tPt:term "," jbS:term "," jaT:term "," jbT:term "," p1:term "," p11:term "," p12:term "," hWT1R:term "," hTail:term "," hInvT:term ")" : tactic =>
  `(tactic| (
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupLam $p11) (by
      change stepPairRule cLam (cDupNeg $jbS) (ropeRev (ropeRev $wT1_)) 2 2 120 =
             ruleDupLam $p11 cLam (cDupNeg $jbS) (ropeRev (ropeRev $wT1_)) 2 2 120
      rw [$hWT1R:term]
      unfold stepPairRule ruleDupLam; simp [$p11:term, $p1:term])) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupLam $p12) (by
      change stepPairRule cLam (cDupNeg $p11) .id 2 2 124 =
             ruleDupLam $p12 cLam (cDupNeg $p11) .id 2 2 124
      unfold stepPairRule ruleDupLam; simp [$p12:term, $p11:term, evalRope, ropeRev])) ?_; eval_stepP
    refine runAcc_stepP_of rfl (by
      first
        | exact stepPair_eq_P (ruleFn := ruleBeta (wM 1)) rfl
        | exact stepPair_eq_P (ruleFn := ruleBeta (wM 2)) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (by
      first
        | exact stepPair_eq_P (ruleFn := ruleBeta (wN 1)) rfl
        | exact stepPair_eq_P (ruleFn := ruleBeta (wN 2)) rfl) ?_; eval_stepP
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupComm $jaT $jbT) (by
      change stepPairRule (cDupPos $tPt) (cDupNeg $ivT) (ropeRev $wT_) 2 2 128 =
             ruleDupComm $jaT $jbT (cDupPos $tPt) (cDupNeg $ivT) (ropeRev $wT_) 2 2 128
      unfold stepPairRule ruleDupComm; simp [$jaT:term, $jbT:term, $tPt:term, $hTail:term, $hInvT:term])) ?_; eval_stepP))

macro "b1_part3" "(" tPt:term "," jaS:term "," jaT:term "," jbT:term "," p01:term "," p02:term "," p12:term "," hAnn0:term "," hWStarR:term "," hWTailR:term "," hWT0R:term "," hWT1R:term "," hWPPR:term "," hWPQR:term "," hWLOR:term ")" : tactic =>
  `(tactic| (
    b1_era_step; b1_era_step
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupAnn) (by
      change stepPairRule (cDupPos $p01) (cDupNeg $p02) x0p 2 2 136 =
             ruleDupAnn (cDupPos $p01) (cDupNeg $p02) x0p 2 2 136
      unfold stepPairRule ruleDupAnn; simp [show evalRope x0p $p01 = $p02 from $hAnn0])) ?_; eval_stepP
    b1_era_step; b1_era_step; b1_era_step; b1_era_step; b1_era_step
    refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleDupAnn) (by
      change stepPairRule (cDupPos $p12) (cDupNeg $p12) .id 2 2 146 =
             ruleDupAnn (cDupPos $p12) (cDupNeg $p12) .id 2 2 146
      unfold stepPairRule ruleDupAnn; simp [evalRope])) ?_; eval_stepP
    b1_era_step; b1_era_step; b1_era_step; b1_era_step
    exact ⟨by simp [block1Out, b1TargetPt, wTailOut, wTailRev, wStarRev, wM, wN, wB1, wB2, wBase,
      x0m, x0p, x0p2, pt10, pt20, pt30, $jaS:term, $jaT:term, $jbT:term, $tPt:term,
      rope_rec_id, rope_rec_cat_any, rope_rec_cat_left (by decide : Rope.bshift 0 1 true ≠ .id),
      $hWStarR:term, $hWTailR:term, $hWT0R:term, $hWT1R:term, $hWPPR:term, $hWPQR:term, $hWLOR:term], rfl⟩))

private theorem block1_run_tf (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope)
    (hNormS : RopeNorm wStarIn) (hNormT : RopeNorm wTailIn)
    (hNormT0 : RopeNorm wT0) (hNormT1 : RopeNorm wT1)
    (hNormPP : RopeNorm wPrevP) (hNormPQ : RopeNorm wPrevQ) (hNormLO : RopeNorm wLamOut)
    (hStar : evalRope wStarIn ivStar ≠ b1TargetPt true)
    (hTail : evalRope (ropeRev wTailIn) (b1TargetPt true) ≠ ivTail) :
    runSchedule (block1In true false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched false) =
      some (block1Out true false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1,
        { uCommits := 27, dupComm := 2 }) ∧
    ScheduleUnique (block1In true false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched false) := by
  apply runSchedule_of_runAcc_zero
  let tPt := b1TargetPt true; let jaS := evalRope wStarIn ivStar; let jbS := evalRope (ropeRev wStarIn) tPt
  let p0 := evalRope (ropeRev wT0) jbS; let p0_1 : CanonPoint := ⟨p0.slot + 1, p0.stk, p0.canon⟩; let p0_2 : CanonPoint := ⟨p0.slot + 2, p0.stk, p0.canon⟩
  let p1 := evalRope (ropeRev wT1) jbS; let p1_1 : CanonPoint := ⟨p1.slot + 1, p1.stk, p1.canon⟩; let p1_2 : CanonPoint := ⟨p1.slot + 2, p1.stk, p1.canon⟩
  let jaT := evalRope (ropeRev wTailIn) tPt; let jbT := evalRope wTailIn ivTail
  have hInvT : evalRope (ropeRev (ropeRev wTailIn)) ivTail = jbT := by rw [evalRope_rev_rev]
  have hAnn0 : evalRope x0p p0_1 = p0_2 := eval_x0p_succ p0
  have hWStarR := ropeRev_invol_of_norm hNormS; have hWTailR := ropeRev_invol_of_norm hNormT
  have hWT0R := ropeRev_invol_of_norm hNormT0; have hWT1R := ropeRev_invol_of_norm hNormT1
  have hWPPR := ropeRev_invol_of_norm hNormPP; have hWPQR := ropeRev_invol_of_norm hNormPQ
  have hWLOR := ropeRev_invol_of_norm hNormLO
  b1_part1 (ivStar, wStarIn, wT0, tPt, jaS, jbS, p0, p0_1, p0_2, hWStarR, hWT0R, hStar)
  b1_part2 (ivTail, wTailIn, wT1, tPt, jbS, jaT, jbT, p1, p1_1, p1_2, hWT1R, hTail, hInvT)
  b1_part3 (tPt, jaS, jaT, jbT, p0_1, p0_2, p1_2, hAnn0, hWStarR, hWTailR, hWT0R, hWT1R, hWPPR, hWPQR, hWLOR)

private theorem block1_run_tt (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope)
    (hNormS : RopeNorm wStarIn) (hNormT : RopeNorm wTailIn)
    (hNormT0 : RopeNorm wT0) (hNormT1 : RopeNorm wT1)
    (hNormPP : RopeNorm wPrevP) (hNormPQ : RopeNorm wPrevQ) (hNormLO : RopeNorm wLamOut)
    (hStar : evalRope wStarIn ivStar ≠ b1TargetPt true)
    (hTail : evalRope (ropeRev wTailIn) (b1TargetPt true) ≠ ivTail) :
    runSchedule (block1In true true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched true) =
      some (block1Out true true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1,
        { uCommits := 27, dupComm := 2 }) ∧
    ScheduleUnique (block1In true true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched true) := by
  apply runSchedule_of_runAcc_zero
  let tPt := b1TargetPt true; let jaS := evalRope wStarIn ivStar; let jbS := evalRope (ropeRev wStarIn) tPt
  let p0 := evalRope (ropeRev wT0) jbS; let p0_1 : CanonPoint := ⟨p0.slot + 1, p0.stk, p0.canon⟩; let p0_2 : CanonPoint := ⟨p0.slot + 2, p0.stk, p0.canon⟩
  let p1 := evalRope (ropeRev wT1) jbS; let p1_1 : CanonPoint := ⟨p1.slot + 1, p1.stk, p1.canon⟩; let p1_2 : CanonPoint := ⟨p1.slot + 2, p1.stk, p1.canon⟩
  let jaT := evalRope (ropeRev wTailIn) tPt; let jbT := evalRope wTailIn ivTail
  have hInvT : evalRope (ropeRev (ropeRev wTailIn)) ivTail = jbT := by rw [evalRope_rev_rev]
  have hAnn0 : evalRope x0p p0_1 = p0_2 := eval_x0p_succ p0
  have hWStarR := ropeRev_invol_of_norm hNormS; have hWTailR := ropeRev_invol_of_norm hNormT
  have hWT0R := ropeRev_invol_of_norm hNormT0; have hWT1R := ropeRev_invol_of_norm hNormT1
  have hWPPR := ropeRev_invol_of_norm hNormPP; have hWPQR := ropeRev_invol_of_norm hNormPQ
  have hWLOR := ropeRev_invol_of_norm hNormLO
  b1_part1 (ivStar, wStarIn, wT0, tPt, jaS, jbS, p0, p0_1, p0_2, hWStarR, hWT0R, hStar)
  b1_part2 (ivTail, wTailIn, wT1, tPt, jbS, jaT, jbT, p1, p1_1, p1_2, hWT1R, hTail, hInvT)
  b1_part3 (tPt, jaS, jaT, jbT, p0_1, p0_2, p1_2, hAnn0, hWStarR, hWTailR, hWT0R, hWT1R, hWPPR, hWPQR, hWLOR)

private theorem block1_run_ff (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope)
    (hNormS : RopeNorm wStarIn) (hNormT : RopeNorm wTailIn)
    (hNormT0 : RopeNorm wT0) (hNormT1 : RopeNorm wT1)
    (hNormPP : RopeNorm wPrevP) (hNormPQ : RopeNorm wPrevQ) (hNormLO : RopeNorm wLamOut)
    (hStar : evalRope wStarIn ivStar ≠ b1TargetPt false)
    (hTail : evalRope (ropeRev wTailIn) (b1TargetPt false) ≠ ivTail) :
    runSchedule (block1In false false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched false) =
      some (block1Out false false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1,
        { uCommits := 27, dupComm := 2 }) ∧
    ScheduleUnique (block1In false false ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched false) := by
  apply runSchedule_of_runAcc_zero
  let tPt := b1TargetPt false; let jaS := evalRope wStarIn ivStar; let jbS := evalRope (ropeRev wStarIn) tPt
  let p0 := evalRope (ropeRev wT0) jbS; let p0_1 : CanonPoint := ⟨p0.slot + 1, p0.stk, p0.canon⟩; let p0_2 : CanonPoint := ⟨p0.slot + 2, p0.stk, p0.canon⟩
  let p1 := evalRope (ropeRev wT1) jbS; let p1_1 : CanonPoint := ⟨p1.slot + 1, p1.stk, p1.canon⟩; let p1_2 : CanonPoint := ⟨p1.slot + 2, p1.stk, p1.canon⟩
  let jaT := evalRope (ropeRev wTailIn) tPt; let jbT := evalRope wTailIn ivTail
  have hInvT : evalRope (ropeRev (ropeRev wTailIn)) ivTail = jbT := by rw [evalRope_rev_rev]
  have hAnn0 : evalRope x0p p0_1 = p0_2 := eval_x0p_succ p0
  have hWStarR := ropeRev_invol_of_norm hNormS; have hWTailR := ropeRev_invol_of_norm hNormT
  have hWT0R := ropeRev_invol_of_norm hNormT0; have hWT1R := ropeRev_invol_of_norm hNormT1
  have hWPPR := ropeRev_invol_of_norm hNormPP; have hWPQR := ropeRev_invol_of_norm hNormPQ
  have hWLOR := ropeRev_invol_of_norm hNormLO
  b1_part1 (ivStar, wStarIn, wT0, tPt, jaS, jbS, p0, p0_1, p0_2, hWStarR, hWT0R, hStar)
  b1_part2 (ivTail, wTailIn, wT1, tPt, jbS, jaT, jbT, p1, p1_1, p1_2, hWT1R, hTail, hInvT)
  b1_part3 (tPt, jaS, jaT, jbT, p0_1, p0_2, p1_2, hAnn0, hWStarR, hWTailR, hWT0R, hWT1R, hWPPR, hWPQR, hWLOR)

private theorem block1_run_ft (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope)
    (hNormS : RopeNorm wStarIn) (hNormT : RopeNorm wTailIn)
    (hNormT0 : RopeNorm wT0) (hNormT1 : RopeNorm wT1)
    (hNormPP : RopeNorm wPrevP) (hNormPQ : RopeNorm wPrevQ) (hNormLO : RopeNorm wLamOut)
    (hStar : evalRope wStarIn ivStar ≠ b1TargetPt false)
    (hTail : evalRope (ropeRev wTailIn) (b1TargetPt false) ≠ ivTail) :
    runSchedule (block1In false true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched true) =
      some (block1Out false true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1,
        { uCommits := 27, dupComm := 2 }) ∧
    ScheduleUnique (block1In false true ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched true) := by
  apply runSchedule_of_runAcc_zero
  let tPt := b1TargetPt false; let jaS := evalRope wStarIn ivStar; let jbS := evalRope (ropeRev wStarIn) tPt
  let p0 := evalRope (ropeRev wT0) jbS; let p0_1 : CanonPoint := ⟨p0.slot + 1, p0.stk, p0.canon⟩; let p0_2 : CanonPoint := ⟨p0.slot + 2, p0.stk, p0.canon⟩
  let p1 := evalRope (ropeRev wT1) jbS; let p1_1 : CanonPoint := ⟨p1.slot + 1, p1.stk, p1.canon⟩; let p1_2 : CanonPoint := ⟨p1.slot + 2, p1.stk, p1.canon⟩
  let jaT := evalRope (ropeRev wTailIn) tPt; let jbT := evalRope wTailIn ivTail
  have hInvT : evalRope (ropeRev (ropeRev wTailIn)) ivTail = jbT := by rw [evalRope_rev_rev]
  have hAnn0 : evalRope x0p p0_1 = p0_2 := eval_x0p_succ p0
  have hWStarR := ropeRev_invol_of_norm hNormS; have hWTailR := ropeRev_invol_of_norm hNormT
  have hWT0R := ropeRev_invol_of_norm hNormT0; have hWT1R := ropeRev_invol_of_norm hNormT1
  have hWPPR := ropeRev_invol_of_norm hNormPP; have hWPQR := ropeRev_invol_of_norm hNormPQ
  have hWLOR := ropeRev_invol_of_norm hNormLO
  b1_part1 (ivStar, wStarIn, wT0, tPt, jaS, jbS, p0, p0_1, p0_2, hWStarR, hWT0R, hStar)
  b1_part2 (ivTail, wTailIn, wT1, tPt, jbS, jaT, jbT, p1, p1_1, p1_2, hWT1R, hTail, hInvT)
  b1_part3 (tPt, jaS, jaT, jbT, p0_1, p0_2, p1_2, hAnn0, hWStarR, hWTailR, hWT0R, hWT1R, hWPPR, hWPQR, hWLOR)

theorem block1_run (isFirst b : Bool) (ivStar ivTail : CanonPoint)
    (wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1 : Rope)
    (hNormS : RopeNorm wStarIn) (hNormT : RopeNorm wTailIn)
    (hNormT0 : RopeNorm wT0) (hNormT1 : RopeNorm wT1)
    (hNormPP : RopeNorm wPrevP) (hNormPQ : RopeNorm wPrevQ)
    (hNormLO : RopeNorm wLamOut)
    (hStar : evalRope wStarIn ivStar ≠ b1TargetPt isFirst)
    (hTail : evalRope (ropeRev wTailIn) (b1TargetPt isFirst) ≠ ivTail) :
    runSchedule (block1In isFirst b ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched b) =
      some (block1Out isFirst b ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1,
        { uCommits := 27, dupComm := 2 }) ∧
    ScheduleUnique (block1In isFirst b ivStar ivTail wC wLamOut wStarIn wTailIn wPrevP wPrevQ wT0 wT1)
        (block1Sched b) := by
  cases isFirst <;> cases b
  · exact block1_run_ff _ _ _ _ _ _ _ _ _ _ hNormS hNormT hNormT0 hNormT1 hNormPP hNormPQ hNormLO hStar hTail
  · exact block1_run_ft _ _ _ _ _ _ _ _ _ _ hNormS hNormT hNormT0 hNormT1 hNormPP hNormPQ hNormLO hStar hTail
  · exact block1_run_tf _ _ _ _ _ _ _ _ _ _ hNormS hNormT hNormT0 hNormT1 hNormPP hNormPQ hNormLO hStar hTail
  · exact block1_run_tt _ _ _ _ _ _ _ _ _ _ hNormS hNormT hNormT0 hNormT1 hNormPP hNormPQ hNormLO hStar hTail

theorem block2_run (wC wLamOut wStarIn wTailIn : Rope)
    (h1 : (evalRope (w2Step1 wC) pt0).slot = 0)
    (h2 : (evalRope (w2Step2 wC) pt0).slot ≠ 0) :
    runSchedule (block2In wC wLamOut wStarIn wTailIn) block2Sched =
      some (block2Out wC wLamOut wStarIn wTailIn, { uCommits := 3, dupComm := 0 }) ∧
    ScheduleUnique (block2In wC wLamOut wStarIn wTailIn) block2Sched := by
  apply runSchedule_of_runAcc_zero
  unfold block2In block2Sched
  -- Step 1 (2, 1): concrete beta with `wBeta = x0m`
  refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta x0m) rfl) ?_
  eval_stepP
  -- Step 2 (5, 0): beta with `wBeta = ropeCat x0m (w2Step1 wC)`
  refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta (ropeCat x0m (w2Step1 wC))) (by
    change stepPairRule cLam cApp (w2Step1 wC) 2 2 100 = _
    unfold stepPairRule ruleBeta s8s10BetaRope
    have h0 : (evalRope (w2Step1 wC) ⟨0, [], rfl⟩).slot = 0 := h1
    simp [h0, x0m, tagAux])) ?_
  generalize hwb2 : ropeCat x0m (w2Step1 wC) = wb2
  eval_stepP
  subst hwb2
  simp only [x0m, ropeRev_rev_cat_bshiftL]
  -- Step 3 (3, 6): beta with `wBeta = ropeCat (ropeLift 1 (w2Step2 wC)) x0m`
  refine runAcc_stepP_of rfl (stepPair_eq_P (ruleFn := ruleBeta (ropeCat (ropeLift 1 (w2Step2 wC)) x0m)) (by
    change stepPairRule cLam cApp (w2Step2 wC) 2 2 100 = _
    unfold stepPairRule ruleBeta s8s10BetaRope
    have h0 : (evalRope (w2Step2 wC) ⟨0, [], rfl⟩).slot ≠ 0 := h2
    simp [h0, x0m, tagAux])) ?_
  generalize hwb3 : ropeCat (ropeLift 1 (w2Step2 wC)) x0m = wb3
  generalize hbq : ropeCat (ropeRev (ropeCat (Rope.bshift 0 1 true) (w2Step1 wC))) wLamOut = bq
  eval_stepP
  subst hwb3; subst hbq
  simp only [x0m, ropeRev_rev_cat_bshiftR]
  exact ⟨rfl, rfl⟩

/-! `Block 3a` (14-step `nfrc` shell), `Block 3b` (6-step `nfrc` layer), `Block 3c` (4-step `nfrc` tail). -/

def block3aIn (ivStar : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Rope) : S8S10Net :=
  { nodes := [
      (0, cNfrcNeg), (1, cLam), (2, cLam), (3, cApp),
      (4, cApp), (5, cApp), (6, cDupPos ivStar),
      (7, cLam), (8, cLam), (9, cEraNeg),
      (10, cLam), (11, cLam), (12, cEraNeg)
    ],
    wires := [
      { src := .root, dst := .port 0 1, rope := .id },
      { src := .port 0 0, dst := .port 1 0, rope := .id },
      { src := .port 1 1, dst := .port 4 0, rope := w1 },
      { src := .port 1 2, dst := .port 2 0, rope := .id },
      { src := .port 2 1, dst := .port 3 0, rope := w2 },
      { src := .port 2 2, dst := .port 93 1, rope := w3 },
      { src := .port 91 0, dst := .port 4 1, rope := w4 },
      { src := .port 5 0, dst := .port 4 2, rope := .id },
      { src := .port 92 0, dst := .port 5 1, rope := w5 },
      { src := .port 90 0, dst := .port 5 2, rope := w6 },
      { src := .port 6 0, dst := .port 3 1, rope := w7 },
      { src := .port 94 0, dst := .port 3 2, rope := w8 },
      { src := .port 7 0, dst := .port 6 1, rope := w9 },
      { src := .port 10 0, dst := .port 6 2, rope := w10 },
      { src := .port 8 2, dst := .port 7 1, rope := x0m },
      { src := .port 8 0, dst := .port 7 2, rope := .id },
      { src := .port 9 0, dst := .port 8 1, rope := .id },
      { src := .port 12 0, dst := .port 10 1, rope := .id },
      { src := .port 11 0, dst := .port 10 2, rope := .id },
      { src := .port 11 2, dst := .port 11 1, rope := .id }
    ],
    nextId := 100 }

def block3aSched : List (Nat × Nat) :=
  [(1, 0), (2, 102), (101, 4), (104, 3), (6, 110), (7, 112), (8, 117),
   (10, 113), (11, 123), (108, 5), (116, 120), (119, 9), (122, 12), (125, 126)]

def block3aOut (ivStar : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Rope) : S8S10Net :=
  { nodes := [
      (131, cEraNeg), (130, cEraNeg), (127, cApp), (128, cNfrcNeg),
      (129, cNfrcPos), (124, cLam), (121, cLam), (118, cLam),
      (115, cLam), (114, cDupPos ivStar), (109, cApp), (111, cNfrcPos),
      (106, cApp), (107, cNfrcNeg), (103, cLam), (105, cNfrcNeg),
      (100, cLam)
    ],
    wires := [
      { src := .port 124 2, dst := .port 124 1, rope := .id },
      { src := .port 131 0, dst := .port 121 1, rope := .id },
      { src := .port 130 0, dst := .port 118 1, rope := .id },
      { src := .port 118 2, dst := .port 115 1, rope := x0m },
      { src := .port 127 0, dst := .port 106 2, rope := .id },
      { src := .port 128 0, dst := .port 92 0, rope := ropeRev w5 },
      { src := .port 129 0, dst := .port 90 0, rope := ropeRev w6 },
      { src := .port 127 1, dst := .port 128 1, rope := .id },
      { src := .port 127 2, dst := .port 129 1, rope := .id },
      { src := .port 124 0, dst := .port 121 2, rope := .id },
      { src := .port 121 0, dst := .port 114 2, rope := w10 },
      { src := .port 118 0, dst := .port 115 2, rope := .id },
      { src := .port 115 0, dst := .port 114 1, rope := w9 },
      { src := .port 114 0, dst := .port 109 1, rope := w7 },
      { src := .port 109 0, dst := .port 103 1, rope := ropeRev w2 },
      { src := .port 111 0, dst := .port 94 0, rope := ropeRev w8 },
      { src := .port 109 2, dst := .port 111 1, rope := .id },
      { src := .port 106 0, dst := .port 100 1, rope := ropeRev w1 },
      { src := .port 107 0, dst := .port 91 0, rope := ropeRev w4 },
      { src := .port 106 1, dst := .port 107 1, rope := .id },
      { src := .port 105 0, dst := .port 93 1, rope := w3 },
      { src := .port 103 0, dst := .port 100 2, rope := .id },
      { src := .port 105 1, dst := .port 103 2, rope := .id },
      { src := .port 100 0, dst := .root, rope := .id }
    ],
    nextId := 132 }

theorem block3a_run (ivStar : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Rope)
    (h7 : RopeNorm w7) (h9 : RopeNorm w9) (h10 : RopeNorm w10) :
    runSchedule (block3aIn ivStar w1 w2 w3 w4 w5 w6 w7 w8 w9 w10) block3aSched =
      some (block3aOut ivStar w1 w2 w3 w4 w5 w6 w7 w8 w9 w10, { uCommits := 14, dupComm := 0 }) ∧
    ScheduleUnique (block3aIn ivStar w1 w2 w3 w4 w5 w6 w7 w8 w9 w10) block3aSched := by
  apply runSchedule_of_runAcc_zero
  unfold block3aIn block3aSched
  reduce_step; reduce_step; reduce_step; reduce_step; reduce_step; reduce_step; reduce_step
  reduce_step; reduce_step; reduce_step; reduce_step; reduce_step; reduce_step; reduce_step
  exact ⟨by simp [block3aOut, x0m, ropeRev_invol_of_norm h7,
    ropeRev_invol_of_norm h9, ropeRev_invol_of_norm h10], rfl⟩

def block3bIn (isFirst3b isLast3b : Bool) (ivD ivP : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 : Rope) : S8S10Net :=
  let epCIn  : Endpoint := if isFirst3b then .port 90 2 else .port 90 1
  let epPIn  : Endpoint := if isFirst3b then .port 92 1 else .port 92 2
  let epQIn  : Endpoint := if isFirst3b then .port 90 1 else .port 93 2
  let epPOut : Endpoint := if isLast3b  then .port 94 1 else .port 94 0
  let epQOut : Endpoint := if isLast3b  then .port 94 2 else .port 95 0
  let wPIn : Wire := if isFirst3b then { src := epPIn, dst := .port 11 1, rope := .id } else { src := .port 11 1, dst := epPIn, rope := .id }
  let wQIn : Wire := if isFirst3b then { src := epQIn, dst := .port 12 1, rope := .id } else { src := .port 12 1, dst := epQIn, rope := .id }
  { nodes := [
      (0, cDupNeg pt10), (1, cDupNeg ivD),
      (2, cDupPos ivP), (3, cDupPos ivP),
      (10, cNfrcPos), (11, cNfrcNeg), (12, cNfrcNeg)
    ],
    wires := [
      { src := epCIn, dst := .port 10 1, rope := .id },
      { src := .port 10 0, dst := .port 0 0, rope := w1 },
      { src := .port 91 0, dst := .port 0 1, rope := w2 },
      { src := .port 1 0, dst := .port 0 2, rope := w3 },
      { src := .port 1 1, dst := .port 2 1, rope := w4 },
      { src := .port 1 2, dst := .port 3 1, rope := w5 },
      wPIn,
      { src := .port 11 0, dst := .port 2 0, rope := w6 },
      { src := epPOut, dst := .port 2 2, rope := w7 },
      wQIn,
      { src := .port 12 0, dst := .port 3 0, rope := w8 },
      { src := epQOut, dst := .port 3 2, rope := w9 }
    ],
    nextId := 100 }

def block3bSched : List (Nat × Nat) :=
  [(2, 11), (3, 12), (10, 0), (108, 1), (110, 100), (111, 103)]

def block3bOut (isFirst3b isLast3b : Bool) (ivD ivP : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 : Rope) : S8S10Net :=
  let epCIn  : Endpoint := if isFirst3b then .port 90 2 else .port 90 1
  let epPIn  : Endpoint := if isFirst3b then .port 92 1 else .port 92 2
  let epQIn  : Endpoint := if isFirst3b then .port 90 1 else .port 93 2
  let epPOut : Endpoint := if isLast3b  then .port 94 1 else .port 94 0
  let epQOut : Endpoint := if isLast3b  then .port 94 2 else .port 95 0
  { nodes := [
      (109, cDupNeg ivD), (106, cDupNeg pt10), (107, cNfrcPos),
      (104, cNfrcNeg), (105, cDupPos ivP), (101, cNfrcNeg), (102, cDupPos ivP)
    ],
    wires := [
      { src := .port 105 1, dst := .port 109 2, rope := ropeRev w5 },
      { src := .port 102 1, dst := .port 109 1, rope := ropeRev w4 },
      { src := .port 109 0, dst := .port 106 2, rope := w3 },
      { src := .port 106 0, dst := epCIn, rope := ropeRev w1 },
      { src := .port 107 0, dst := .port 91 0, rope := ropeRev w2 },
      { src := .port 106 1, dst := .port 107 1, rope := .id },
      { src := .port 104 0, dst := epQOut, rope := ropeRev w9 },
      { src := .port 105 0, dst := epQIn, rope := ropeRev w8 },
      { src := .port 104 1, dst := .port 105 2, rope := .id },
      { src := .port 101 0, dst := epPOut, rope := ropeRev w7 },
      { src := .port 102 0, dst := epPIn, rope := ropeRev w6 },
      { src := .port 101 1, dst := .port 102 2, rope := .id }
    ],
    nextId := 112 }

theorem block3b_run (isFirst3b isLast3b : Bool) (ivD ivP : CanonPoint) (w1 w2 w3 w4 w5 w6 w7 w8 w9 : Rope)
    (h3 : RopeNorm w3) (h4 : RopeNorm w4) (h5 : RopeNorm w5) (h6 : RopeNorm w6) (h8 : RopeNorm w8) :
    runSchedule (block3bIn isFirst3b isLast3b ivD ivP w1 w2 w3 w4 w5 w6 w7 w8 w9) block3bSched =
      some (block3bOut isFirst3b isLast3b ivD ivP w1 w2 w3 w4 w5 w6 w7 w8 w9, { uCommits := 6, dupComm := 0 }) ∧
    ScheduleUnique (block3bIn isFirst3b isLast3b ivD ivP w1 w2 w3 w4 w5 w6 w7 w8 w9) block3bSched := by
  cases isFirst3b <;> cases isLast3b <;> (
    apply runSchedule_of_runAcc_zero
    unfold block3bIn block3bSched
    dsimp only [↓reduceIte]
    reduce_step; reduce_step; reduce_step; reduce_step; reduce_step; reduce_step
    exact ⟨by simp [block3bOut, pt10, ropeRev_invol_of_norm h3, ropeRev_invol_of_norm h4,
      ropeRev_invol_of_norm h5, ropeRev_rev_rev_of_norm h6, ropeRev_rev_rev_of_norm h8], rfl⟩)

def block3cIn (ivTail : CanonPoint) (w1 w2 w3 w4 : Rope) : S8S10Net :=
  { nodes := [
      (0, cDupNeg ivTail), (10, cNfrcPos), (11, cNfrcPos),
      (12, cNfrcNeg), (13, cNfrcNeg), (14, cNfrcNeg)
    ],
    wires := [
      { src := .port 90 2, dst := .port 10 1, rope := .id },
      { src := .port 10 0, dst := .port 0 0, rope := w1 },
      { src := .port 91 1, dst := .port 11 1, rope := .id },
      { src := .port 12 1, dst := .port 92 2, rope := .id },
      { src := .port 11 0, dst := .port 12 0, rope := w2 },
      { src := .port 13 1, dst := .port 93 2, rope := .id },
      { src := .port 13 0, dst := .port 0 1, rope := w3 },
      { src := .port 14 1, dst := .port 94 2, rope := .id },
      { src := .port 14 0, dst := .port 0 2, rope := w4 }
    ],
    nextId := 100 }

def block3cSched : List (Nat × Nat) := [(10, 0), (11, 12), (101, 13), (102, 14)]

def block3cOut (ivTail : CanonPoint) (w1 w2 w3 w4 : Rope) : S8S10Net :=
  { nodes := [(100, cDupNeg ivTail)],
    wires := [
      { src := .port 94 2, dst := .port 100 2, rope := w4 },
      { src := .port 93 2, dst := .port 100 1, rope := w3 },
      { src := .port 92 2, dst := .port 91 1, rope := ropeRev w2 },
      { src := .port 100 0, dst := .port 90 2, rope := ropeRev w1 }
    ],
    nextId := 103 }

theorem block3c_run (ivTail : CanonPoint) (w1 w2 w3 w4 : Rope)
    (h2 : RopeNorm w2) (h3 : RopeNorm w3) (h4 : RopeNorm w4) :
    runSchedule (block3cIn ivTail w1 w2 w3 w4) block3cSched =
      some (block3cOut ivTail w1 w2 w3 w4, { uCommits := 4, dupComm := 0 }) ∧
    ScheduleUnique (block3cIn ivTail w1 w2 w3 w4) block3cSched := by
  apply runSchedule_of_runAcc_zero
  unfold block3cIn block3cSched
  reduce_step; reduce_step; reduce_step; reduce_step
  exact ⟨by simp [block3cOut, ropeRev_rev_rev_of_norm h2,
    ropeRev_invol_of_norm h3, ropeRev_invol_of_norm h4], rfl⟩

/-! ### 4C. Inductive Full-Trace Composition (`compileBinSel k x →* nfNet k x` for ALL `k ≥ 2`) -/

/-! Reusable `lookupMap` injectivity & `NetDisjointFrom` frame-isolation helpers. -/

def lookupMap (tbl : List (Nat × Nat)) (targetNid dummyBase u : Nat) : Nat :=
  if u ≥ 100 then targetNid + (u - 100)
  else match tbl.find? (fun p => p.1 == u) with
       | some (_, v) => v
       | none => dummyBase + u

theorem find?_eq_some_iff_mem_of_nodup {tbl : List (Nat × Nat)} {u v : Nat}
    (hnd : tbl.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2)) :
    tbl.find? (fun p => p.1 == u) = some (u, v) ↔ (u, v) ∈ tbl := by
  induction tbl with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.pairwise_cons] at hnd
    rcases hnd with ⟨hhead, htl⟩
    simp only [List.find?, List.mem_cons]
    by_cases ha : a = u
    · subst ha
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact Or.inl (by rw [h])
      · intro h
        rcases h with heq | hmem
        · cases heq; rfl
        · exact absurd rfl (hhead (a, v) hmem).1
    · simp only [beq_eq_false_iff_ne.mpr ha]
      rw [ih htl]
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with heq | hmem
        · cases heq; exact absurd rfl ha
        · exact hmem

theorem find?_some_mem {tbl : List (Nat × Nat)} {u : Nat} {p : Nat × Nat}
    (h : tbl.find? (fun q => q.1 == u) = some p) : p ∈ tbl ∧ p.1 = u := by
  induction tbl with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.find?] at h
    cases hq : (hd.1 == u)
    · simp only [hq] at h
      rcases ih h with ⟨hm, he⟩
      exact ⟨List.mem_cons_of_mem _ hm, he⟩
    · simp only [hq, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., beq_iff_eq.mp hq⟩

theorem tbl_val_inj {tbl : List (Nat × Nat)}
    (hnd : tbl.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2))
    {p q : Nat × Nat} (hp : p ∈ tbl) (hq : q ∈ tbl) (hv : p.2 = q.2) : p = q := by
  induction tbl with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [List.pairwise_cons] at hnd
    rcases hnd with ⟨hhead, htl⟩
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd hv (hhead q hq').2
    · exact absurd hv.symm (hhead p hp').2
    · exact ih htl hp' hq'

theorem lookupMap_ge100 (tbl : List (Nat × Nat)) (targetNid dummyBase u : Nat) (hu : 100 ≤ u) :
    lookupMap tbl targetNid dummyBase u = targetNid + (u - 100) := by
  simp [lookupMap, hu]

theorem lookupMap_mem {tbl : List (Nat × Nat)} {targetNid dummyBase u v : Nat}
    (hnd : tbl.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2))
    (hu : u < 100) (hm : (u, v) ∈ tbl) :
    lookupMap tbl targetNid dummyBase u = v := by
  unfold lookupMap
  rw [if_neg (by omega)]
  have hf := (find?_eq_some_iff_mem_of_nodup hnd).mpr hm
  rw [hf]

theorem lookupMap_inj {tbl : List (Nat × Nat)} {M targetNid dummyBase : Nat}
    (hnd : tbl.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2))
    (hbounds : ∀ p ∈ tbl, p.1 < 100 ∧ p.2 < dummyBase ∧ (p.2 < targetNid ∨ targetNid + (M - 100) ≤ p.2))
    (hdummy : targetNid + (M - 100) ≤ dummyBase) :
    ∀ a b, a < M → b < M → lookupMap tbl targetNid dummyBase a = lookupMap tbl targetNid dummyBase b → a = b := by
  intro a b ha hb heq
  unfold lookupMap at heq
  by_cases ha1 : 100 ≤ a <;> by_cases hb1 : 100 ≤ b
  · simp only [ha1, hb1, ↓reduceIte] at heq; omega
  · simp only [ha1, hb1, ↓reduceIte] at heq
    cases hfb : tbl.find? (fun p => p.1 == b) with
    | none => simp only [hfb] at heq; omega
    | some pb =>
      simp only [hfb] at heq
      rcases find?_some_mem hfb with ⟨hmb, _⟩
      have hbb := hbounds pb hmb
      omega
  · simp only [ha1, hb1, ↓reduceIte] at heq
    cases hfa : tbl.find? (fun p => p.1 == a) with
    | none => simp only [hfa] at heq; omega
    | some pa =>
      simp only [hfa] at heq
      rcases find?_some_mem hfa with ⟨hma, _⟩
      have hba := hbounds pa hma
      omega
  · simp only [ha1, hb1, ↓reduceIte] at heq
    cases hfa : tbl.find? (fun p => p.1 == a) with
    | none =>
      cases hfb : tbl.find? (fun p => p.1 == b) with
      | none => simp only [hfa, hfb] at heq; omega
      | some pb =>
        simp only [hfa, hfb] at heq
        rcases find?_some_mem hfb with ⟨hmb, _⟩
        have hbb := hbounds pb hmb
        omega
    | some pa =>
      cases hfb : tbl.find? (fun p => p.1 == b) with
      | none =>
        simp only [hfa, hfb] at heq
        rcases find?_some_mem hfa with ⟨hma, _⟩
        have hba := hbounds pa hma
        omega
      | some pb =>
        simp only [hfa, hfb] at heq
        rcases find?_some_mem hfa with ⟨hma, hka⟩
        rcases find?_some_mem hfb with ⟨hmb, hkb⟩
        have hpq := tbl_val_inj hnd hma hmb heq
        have hpq1 : pa.1 = pb.1 := congrArg Prod.fst hpq
        omega

/-- Frame disjointness predicate: no node or wire endpoint in `(frameN, frameW)` touches any ID in `S`. -/
def NetDisjointFrom (S : Nat → Prop) (frameN : List (Nat × Cell)) (frameW : List Wire) : Prop :=
  (∀ p ∈ frameN, ¬ S p.1) ∧
  (∀ w ∈ frameW, (∀ u s, w.src = .port u s → ¬ S u) ∧ (∀ u s, w.dst = .port u s → ¬ S u))

theorem netDisjointFrom_append {S : Nat → Prop} {n1 n2 : List (Nat × Cell)} {w1 w2 : List Wire}
    (h1 : NetDisjointFrom S n1 w1) (h2 : NetDisjointFrom S n2 w2) :
    NetDisjointFrom S (n1 ++ n2) (w1 ++ w2) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    cases List.mem_append.mp hp with
    | inl h => exact h1.1 p h
    | inr h => exact h2.1 p h
  · intro w hw
    cases List.mem_append.mp hw with
    | inl h => exact h1.2 w h
    | inr h => exact h2.2 w h

theorem exec_mapped_block {N : S8S10Net} {blockIn blockOut : S8S10Net}
    {sched : List (Nat × Nat)} {tr : TraceStats}
    {f : Nat → Nat} {M targetNid : Nat}
    {frameN : List (Nat × Cell)} {frameW : List Wire}
    (S : Nat → Prop)
    (hinj : ∀ a b, a < M → b < M → f a = f b → a = b)
    (hb : NetBounded M blockIn)
    (hschedB : ∀ pq ∈ sched, pq.1 < M ∧ pq.2 < M)
    (hnextM : blockOut.nextId + 4 ≤ M)
    (hf : ∀ u, blockIn.nextId ≤ u → u < M → f u = targetNid + (u - blockIn.nextId))
    (huniq : ScheduleUnique blockIn sched)
    (hrun : runSchedule blockIn sched = some (blockOut, tr))
    (hschedS : ∀ pq ∈ sched, S (f pq.1) ∧ S (f pq.2))
    (hdisj : NetDisjointFrom S frameN frameW)
    (hperm : NetPerm ⟨(mapNet f targetNid blockIn).nodes ++ frameN,
                      (mapNet f targetNid blockIn).wires ++ frameW, targetNid⟩ N) :
    ∃ N', S8S10Steps N N' tr ∧
      NetPerm ⟨(mapNet f (targetNid + (blockOut.nextId - blockIn.nextId)) blockOut).nodes ++ frameN,
               (mapNet f (targetNid + (blockOut.nextId - blockIn.nextId)) blockOut).wires ++ frameW,
               targetNid + (blockOut.nextId - blockIn.nextId)⟩ N' := by
  rcases mapNet_runSchedule hinj hb hschedB hnextM hf huniq hrun with ⟨hrunM, huniqM, _⟩
  refine exec_local_frame (front := mapNet f targetNid blockIn)
    (front' := mapNet f (targetNid + (blockOut.nextId - blockIn.nextId)) blockOut)
    hperm ?_ ?_ huniqM hrunM
  · intro pq hpq p hp
    rcases List.mem_map.mp hpq with ⟨pq0, hpq0, rfl⟩
    have hS := hschedS pq0 hpq0
    have hns := hdisj.1 p hp
    exact ⟨fun he => hns (he ▸ hS.1), fun he => hns (he ▸ hS.2)⟩
  · intro pq hpq w hw
    rcases List.mem_map.mp hpq with ⟨pq0, hpq0, rfl⟩
    have hS := hschedS pq0 hpq0
    have hdw := hdisj.2 w hw
    refine ⟨fun s => ⟨fun hs => hdw.1 _ s hs hS.1, fun hd => hdw.2 _ s hd hS.1⟩,
            fun s => ⟨fun hs => hdw.1 _ s hs hS.2, fun hd => hdw.2 _ s hd hS.2⟩⟩

/-! Useful `List.Perm` algebra helpers + `~p` notation for `calc` chains. -/

scoped infix:50 " ~p " => List.Perm

instance {α : Type} : Trans (@List.Perm α) (@List.Perm α) (@List.Perm α) where
  trans := List.Perm.trans

instance {α : Type} : Trans (@Eq (List α)) (@List.Perm α) (@List.Perm α) where
  trans h1 h2 := h1 ▸ h2

instance {α : Type} : Trans (@List.Perm α) (@Eq (List α)) (@List.Perm α) where
  trans h1 h2 := h2 ▸ h1

theorem perm_middle_pull {α : Type} (a b c : List α) : (a ++ b ++ c) ~p (b ++ (a ++ c)) := by
  calc a ++ b ++ c = (a ++ b) ++ c := rfl
    _ ~p (b ++ a) ++ c := List.Perm.append_right c List.perm_append_comm
    _ = b ++ (a ++ c) := List.append_assoc b a c

theorem perm_swap_prefix {α : Type} (a b c : List α) : (a ++ (b ++ c)) ~p (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right c List.perm_append_comm

theorem perm_cons_pull {α : Type} (a : α) (xs ys : List α) :
    (a :: (xs ++ ys)).Perm (xs ++ a :: ys) := by
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    (perm_middle_pull xs [a] ys).symm

theorem perm_four_in {α : Type} (p f a b c : List α) :
    ((p ++ f) ++ (a ++ b ++ c)).Perm (a ++ f ++ (p ++ b) ++ c) := by
  calc (p ++ f) ++ (a ++ b ++ c)
      ~p (f ++ p) ++ (a ++ (b ++ c)) := by
        rw [List.append_assoc a b c]
        exact List.Perm.append_right _ List.perm_append_comm
    _ = f ++ (p ++ (a ++ (b ++ c))) := by simp only [List.append_assoc]
    _ ~p f ++ (a ++ (p ++ (b ++ c))) := List.Perm.append_left _ (perm_swap_prefix _ _ _)
    _ ~p a ++ (f ++ (p ++ (b ++ c))) := perm_swap_prefix _ _ _
    _ = a ++ f ++ (p ++ b) ++ c := by simp only [List.append_assoc]

/-- General `Pairwise` helper for `l1 ++ l2`. -/
theorem pairwise_append_of {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.Pairwise R) (h2 : l2.Pairwise R) (h12 : ∀ a ∈ l1, ∀ b ∈ l2, R a b) :
    (l1 ++ l2).Pairwise R := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    simp only [List.pairwise_cons] at h1
    simp only [List.cons_append, List.pairwise_cons]
    refine ⟨?_, ih h1.2 (fun a ha b hb => h12 a (List.mem_cons_of_mem _ ha) b hb)⟩
    intro y hy
    rcases List.mem_append.mp hy with hxs | hl2
    · exact h1.1 y hxs
    · exact h12 x (List.mem_cons_self ..) y hl2

theorem pairwise_range_pairs (n a0 b0 : Nat) :
    ((List.range n).map (fun j => (a0 + j, b0 + j))).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    apply pairwise_append_of ih (List.pairwise_singleton _ _)
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    simp only [List.mem_range] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    omega

/-- Decidable `NetBounded` checker (ignores symbolic `Rope`/`CanonPoint` fields!). -/
def checkEpLt (M : Nat) : Endpoint → Bool
  | .root => true
  | .port u _ => decide (u < M)

def checkNetBounded (M : Nat) (n : S8S10Net) : Bool :=
  n.nodes.all (fun p => decide (p.1 < M)) &&
  n.wires.all (fun w => checkEpLt M w.src && checkEpLt M w.dst)

theorem epLt_of_check {M : Nat} {ep : Endpoint} (h : checkEpLt M ep = true) : epLt M ep := by
  cases ep with
  | root => trivial
  | port u s => simpa [checkEpLt, epLt] using h

theorem netBounded_of_check {M : Nat} {n : S8S10Net} (h : checkNetBounded M n = true) : NetBounded M n := by
  simp only [checkNetBounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun w hw => ⟨epLt_of_check (h.2 w hw).1, epLt_of_check (h.2 w hw).2⟩⟩

/-! Exact closed-form `RopeNorm` proofs for all `BIN_SEL_1` ropes. -/

theorem ropeNorm_wTInit : RopeNorm wTInit := trivial
theorem ropeNorm_wB1 : RopeNorm wB1 := trivial
theorem ropeNorm_rev_wB1 : RopeNorm (.rev wB1) := trivial
theorem ropeNorm_wP0 : RopeNorm wP0 := trivial
theorem ropeNorm_wStarRev (isFirst b : Bool) : RopeNorm (wStarRev isFirst b) := by
  cases isFirst <;> cases b <;> trivial
theorem ropeNorm_wTailRev (isFirst : Bool) : RopeNorm (wTailRev isFirst) := by
  cases isFirst <;> trivial
theorem ropeNorm_wTailOut (isFirst : Bool) : RopeNorm (wTailOut isFirst) := by
  cases isFirst <;> trivial
theorem ropeNorm_wChain (n : Nat) : RopeNorm (wChain n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ropeNorm_ropeRev (ropeNorm_ropeCat _ _ trivial (ropeNorm_ropeRev ih))
theorem ropeNorm_wTAcc (i x : Nat) : RopeNorm (wTAcc i x) := by
  match i with
  | 0 => trivial
  | 1 => trivial
  | n + 2 => exact ropeNorm_ropeCat _ _ (ropeNorm_wTAcc (n + 1) x) (ropeNorm_wStarRev (n == 0) (natBit x n))
theorem ropeNorm_w2Step1 {wC : Rope} (h : RopeNorm wC) : RopeNorm (w2Step1 wC) :=
  ropeNorm_ropeRev (ropeNorm_ropeCat _ _ (ropeNorm_ropeRev (ropeNorm_ropeCat _ _ trivial (ropeNorm_ropeRev h)))
    (ropeNorm_ropeCat _ _ trivial trivial))
theorem ropeNorm_w2Step2 {wC : Rope} (h : RopeNorm wC) : RopeNorm (w2Step2 wC) :=
  ropeNorm_ropeCat _ _ (ropeNorm_ropeRev (ropeNorm_ropeCat _ _ trivial (ropeNorm_w2Step1 h))) trivial
theorem ropeNorm_w2BodyQ {wC wLO : Rope} (hc : RopeNorm wC) (hl : RopeNorm wLO) : RopeNorm (w2BodyQ wC wLO) :=
  ropeNorm_ropeCat _ _ (ropeNorm_ropeRev (ropeNorm_ropeCat _ _ trivial (ropeNorm_w2Step1 hc))) hl
theorem ropeNorm_w2AppQArg {wC wArg : Rope} (hc : RopeNorm wC) (ha : RopeNorm wArg) : RopeNorm (w2AppQArg wC wArg) :=
  ropeNorm_ropeRev (ropeNorm_ropeCat _ _
    (ropeNorm_ropeCat _ _ (ropeNorm_ropeLift 1 _ (ropeNorm_w2Step2 hc)) trivial) (ropeNorm_ropeRev ha))

/-! Exact global node-ID layout for `BIN_SEL_1(k, x)` (`k ≥ 2`). -/

def bindApp (i : Nat) : Nat := 4 + 2 * i
def bindLam (i : Nat) : Nat := 5 + 2 * i
def stepBase (k i : Nat) : Nat := 2 * k + 6 + 10 * (k - 1 - i)
def h0Base (k : Nat) : Nat := 12 * k + 6
def lamW (k : Nat) : Nat := 12 * k + 24
def appQ (k : Nat) : Nat := 12 * k + 25
def appP2 (k : Nat) : Nat := 12 * k + 11
def appP1 (k : Nat) : Nat := 12 * k + 12

def p1Base (k i : Nat) : Nat := 12 * k + 30 + 46 * i
def cNode (k i : Nat) : Nat := p1Base k i + 3
def dNode (k i : Nat) : Nat := p1Base k i + 28
def pNode (k i : Nat) : Nat := p1Base k i + 30
def qNode (k i : Nat) : Nat := p1Base k i + 31

def bitOff (x i : Nat) : Nat := if i = 0 then 0 else if natBit x (i - 1) then 1 else 0

def fLamC (k i : Nat) : Nat := if i = 0 then h0Base k + 2 else stepBase k (i - 1) + 2
def fAppC (k i : Nat) : Nat := if i = 0 then h0Base k + 17 else stepBase k (i - 1) + 7
def fStar (k x i : Nat) : Nat := if i = 0 then 12 * k + 28 else p1Base k (i - 1) + 10 + bitOff x i
def fTail (k i : Nat) : Nat := if i = 0 then 12 * k + 29 else p1Base k (i - 1) + 29
def fT0_0 (k x i : Nat) : Nat := if i = 0 then h0Base k + 8 else p1Base k (i - 1) + 12 + bitOff x i
def fT0_1 (k x i : Nat) : Nat := if i = 0 then h0Base k + 9 else p1Base k (i - 1) + 16 + bitOff x i
def fT0_2 (k x i : Nat) : Nat := if i = 0 then h0Base k + 10 else p1Base k (i - 1) + 38 + bitOff x i
def fT1_0 (k x i : Nat) : Nat := if i = 0 then h0Base k + 12 else p1Base k (i - 1) + 20 + bitOff x i
def fT1_1 (k x i : Nat) : Nat := if i = 0 then h0Base k + 13 else p1Base k (i - 1) + 24 + bitOff x i
def fT1_2 (k x i : Nat) : Nat := if i = 0 then h0Base k + 14 else p1Base k (i - 1) + 42 + bitOff x i

def ivP (i : Nat) : CanonPoint := if i = 0 then pt20 else if i = 1 then pt2010 else pt3010
def ivD (i : Nat) : CanonPoint := dupTailPt (i + 1)

def p3Base (k j : Nat) : Nat := 58 * k + 62 + 12 * j
def starId (k : Nat) : Nat := 58 * k + 44
def tailId (k : Nat) : Nat := 70 * k + 62

/-! Exact decomposition of `compileBinSel k x` (`encTerm_binSelChain`, `compile_binSelTerm`). -/

/-- Exact 10-node subgraph emitted by `encTerm (.app (stepLam b) (.var 0)) parent base`. -/
def stepAppNodes (b : Bool) (base : Nat) : List (Nat × Cell) :=
  (encTerm (.app (stepLam b) (.var 0)) .root 0).nodes.map (fun p => (base + p.1, p.2))

def stepAppWires (b : Bool) (parent : Endpoint) (base : Nat) : List Wire :=
  { src := parent, dst := .port base 2, rope := .id } ::
  ((encTerm (.app (stepLam b) (.var 0)) .root 0).wires.tail).map (mapWire (fun u => base + u))

theorem encTerm_stepApp_eq (b : Bool) (parent : Endpoint) (base : Nat) :
    encTerm (.app (stepLam b) (.var 0)) parent base =
      { fvs := [(0, .port base 1, 0)],
        nodes := stepAppNodes b base,
        wires := stepAppWires b parent base,
        nextId := base + 10 } := by
  cases b <;> rfl

/-- Exact 18-node subgraph emitted by `encTerm (.app h0Lam (.var 1)) parent base`. -/
def h0AppNodes (base : Nat) : List (Nat × Cell) :=
  (encTerm (.app h0Lam (.var 1)) .root 0).nodes.map (fun p => (base + p.1, p.2))

def h0AppWires (parent : Endpoint) (base : Nat) : List Wire :=
  { src := parent, dst := .port base 2, rope := .id } ::
  ((encTerm (.app h0Lam (.var 1)) .root 0).wires.tail).map (mapWire (fun u => base + u))

theorem encTerm_h0App_eq (parent : Endpoint) (base : Nat) :
    encTerm (.app h0Lam (.var 1)) parent base =
      { fvs := [(1, .port base 1, 0)],
        nodes := h0AppNodes base,
        wires := h0AppWires parent base,
        nextId := base + 18 } := by
  simp only [h0AppNodes, h0AppWires, encTerm, h0Lam, cT0, cT1, mergeFVs, lookupRemoveFV,
    ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.tail_cons, ropeDel0Fwd]
  congr 1 <;> simp [mapWire, mapEp, Nat.add_assoc]

/-- Pending step-layer `(bindApp i, bindLam i, stepApp i)` components for `i ∈ [lo, k)`. -/
def pendingLayerNodes (k x i : Nat) : List (Nat × Cell) :=
  [(bindApp i, cApp), (bindLam i, cLam)] ++ stepAppNodes (natBit x i) (stepBase k i)

def pendingLayerWires (k x i : Nat) : List Wire :=
  [ { src := .port (bindApp i) 0, dst := .port (bindLam i) 0, rope := .id },
    { src := .port (bindLam i) 1, dst := .port (stepBase k i) 1, rope := .id },
    { src := .port (bindLam i) 2, dst := .port (bindApp (i + 1)) 2, rope := .id } ] ++
  stepAppWires (natBit x i) (.port (bindApp (i + 1)) 1) (stepBase k i)

def pendingLayersN (k x : Nat) : Nat → Nat → List (Nat × Cell)
  | _, 0 => []
  | lo, rem + 1 => pendingLayerNodes k x lo ++ pendingLayersN k x (lo + 1) rem

def pendingLayersW (k x : Nat) : Nat → Nat → List Wire
  | _, 0 => []
  | lo, rem + 1 => pendingLayerWires k x lo ++ pendingLayersW k x (lo + 1) rem

/-- Final binding pair `(bindApp k, bindLam k)` waiting for `Block 2`. -/
def lastBindNodes (k : Nat) : List (Nat × Cell) :=
  [(bindApp k, cApp), (bindLam k, cLam)]

def lastBindWires (k : Nat) : List Wire :=
  [ { src := .port (bindApp k) 0, dst := .port (bindLam k) 0, rope := .id },
    { src := .port (bindLam k) 1, dst := .port (bindLam k) 2, rope := .id } ]

/-- Exact structural induction decomposing `encTerm (.lam (binSelChain k x m))` into
    `pendingLayersN/W k x (k - m) m ++ lastBindNodes/W k` with ZERO special cases! -/
theorem encTerm_lam_binSelChain (k x m : Nat) (hm : m ≤ k) :
    let i0 := k - m
    let res := encTerm (.lam (binSelChain k x m)) (.port (bindApp i0) 0) (bindLam i0)
    res.fvs = [] ∧
    res.nextId = 2 * k + 6 + 10 * m ∧
    ((bindApp i0, cApp) :: res.nodes).Perm (pendingLayersN k x i0 m ++ lastBindNodes k) ∧
    res.wires.Perm (pendingLayersW k x i0 m ++ lastBindWires k) := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero, binSelChain, encTerm, lookupRemoveFV,
      ↓reduceIte, ropeDel0Fwd, pendingLayersN, pendingLayersW, List.nil_append,
      lastBindNodes, lastBindWires, bindApp, bindLam, cApp, cLam, List.map_nil]
    refine ⟨trivial, by omega, List.Perm.refl _, List.Perm.refl _⟩
  | succ m ih =>
    have hm' : m ≤ k := by omega
    have hidx : k - (m + 1) + 1 = k - m := by omega
    have hstep : stepBase k (k - (m + 1)) = 2 * k + 6 + 10 * m := by
      unfold stepBase; omega
    have hbl : bindLam (k - (m + 1)) + 1 = bindApp (k - m) := by
      unfold bindLam bindApp; omega
    have hba : bindApp (k - m) + 1 = bindLam (k - m) := by
      unfold bindLam bindApp; omega
    rcases ih hm' with ⟨hfvs, hnid, hns, hws⟩
    dsimp only
    rw [binSelChain]
    generalize hrec : encTerm (.lam (binSelChain k x m)) (.port (bindApp (k - m)) 0) (bindLam (k - m)) = recRes at hfvs hnid hns hws ⊢
    have hstepEq : encTerm (.app (.lam (binSelChain k x m)) (.app (stepLam (natBit x (k - (m + 1)))) (.var 0)))
        (.port (bindLam (k - (m + 1))) 2) (bindLam (k - (m + 1)) + 1) =
        { fvs := [(0, .port (stepBase k (k - (m + 1))) 1, 0)],
          nodes := (bindApp (k - m), cApp) :: (recRes.nodes ++ stepAppNodes (natBit x (k - (m + 1))) (stepBase k (k - (m + 1)))),
          wires := { src := .port (bindLam (k - (m + 1))) 2, dst := .port (bindApp (k - m)) 2, rope := .id } ::
                   (recRes.wires ++ stepAppWires (natBit x (k - (m + 1))) (.port (bindApp (k - m)) 1) (stepBase k (k - (m + 1)))),
          nextId := stepBase k (k - (m + 1)) + 10 } := by
      unfold encTerm; dsimp only
      rw [hbl, hba, hrec, hnid, ← hstep, encTerm_stepApp_eq, hfvs]
      simp [mergeFVs, lookupRemoveFV, cApp]
    have hlamEq : encTerm (.lam (.app (.lam (binSelChain k x m)) (.app (stepLam (natBit x (k - (m + 1)))) (.var 0))))
        (.port (bindApp (k - (m + 1))) 0) (bindLam (k - (m + 1))) =
        { fvs := [],
          nodes := (bindLam (k - (m + 1)), cLam) :: (bindApp (k - m), cApp) ::
                   (recRes.nodes ++ stepAppNodes (natBit x (k - (m + 1))) (stepBase k (k - (m + 1)))),
          wires := { src := .port (bindApp (k - (m + 1))) 0, dst := .port (bindLam (k - (m + 1))) 0, rope := .id } ::
                   { src := .port (bindLam (k - (m + 1))) 1, dst := .port (stepBase k (k - (m + 1))) 1, rope := .id } ::
                   { src := .port (bindLam (k - (m + 1))) 2, dst := .port (bindApp (k - m)) 2, rope := .id } ::
                   (recRes.wires ++ stepAppWires (natBit x (k - (m + 1))) (.port (bindApp (k - m)) 1) (stepBase k (k - (m + 1)))),
          nextId := stepBase k (k - (m + 1)) + 10 } := by
      unfold encTerm; dsimp only
      rw [hstepEq]
      simp [lookupRemoveFV, ropeDel0Fwd, cLam]
    rw [hlamEq]
    have hnid' : stepBase k (k - (m + 1)) + 10 = 2 * k + 6 + 10 * (m + 1) := by omega
    refine ⟨rfl, hnid', ?_, ?_⟩
    · simp only [pendingLayersN, pendingLayerNodes, hidx]
      rw [List.append_assoc]
      have h1 : ((bindApp (k - (m + 1)), cApp) :: (bindLam (k - (m + 1)), cLam) ::
          (bindApp (k - m), cApp) ::
          (recRes.nodes ++ stepAppNodes (natBit x (k - (m + 1))) (stepBase k (k - (m + 1))))).Perm
          (([(bindApp (k - (m + 1)), cApp), (bindLam (k - (m + 1)), cLam)] ++
            stepAppNodes (natBit x (k - (m + 1))) (stepBase k (k - (m + 1)))) ++
           ((bindApp (k - m), cApp) :: recRes.nodes)) := by
        simp only [List.cons_append, List.nil_append]
        apply List.Perm.cons; apply List.Perm.cons
        exact List.perm_append_comm (l₁ := (bindApp (k - m), cApp) :: recRes.nodes)
          (l₂ := stepAppNodes (natBit x (k - (m + 1))) (stepBase k (k - (m + 1))))
      exact h1.trans (List.Perm.append_left _ hns)
    · simp only [pendingLayersW, pendingLayerWires, hidx]
      rw [List.append_assoc]
      have h1 : ({ src := .port (bindApp (k - (m + 1))) 0, dst := .port (bindLam (k - (m + 1))) 0, rope := .id } ::
          { src := .port (bindLam (k - (m + 1))) 1, dst := .port (stepBase k (k - (m + 1))) 1, rope := .id } ::
          { src := .port (bindLam (k - (m + 1))) 2, dst := .port (bindApp (k - m)) 2, rope := .id } ::
          (recRes.wires ++ stepAppWires (natBit x (k - (m + 1))) (.port (bindApp (k - m)) 1) (stepBase k (k - (m + 1))))).Perm
          (([ { src := .port (bindApp (k - (m + 1))) 0, dst := .port (bindLam (k - (m + 1))) 0, rope := .id },
              { src := .port (bindLam (k - (m + 1))) 1, dst := .port (stepBase k (k - (m + 1))) 1, rope := .id },
              { src := .port (bindLam (k - (m + 1))) 2, dst := .port (bindApp (k - m)) 2, rope := .id } ] ++
            stepAppWires (natBit x (k - (m + 1))) (.port (bindApp (k - m)) 1) (stepBase k (k - (m + 1)))) ++
           recRes.wires) := by
        simp only [List.cons_append, List.nil_append]
        apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
        exact List.perm_append_comm
      exact h1.trans (List.Perm.append_left _ hws)

/-- Static outer shell present before `Phase 0` (`nfrcNeg 0, lam_p 1, lam_q 2, app_3 3, lamW, appQ`). -/
def initShellNodes (k : Nat) : List (Nat × Cell) :=
  [(0, cNfrcNeg), (1, cLam), (2, cLam), (3, cApp), (lamW k, cLam), (appQ k, cApp)]

def initShellWires (k : Nat) : List Wire :=
  [ { src := .root, dst := .port 0 1, rope := .id },
    { src := .port 0 0, dst := .port 1 0, rope := .id },
    { src := .port 1 2, dst := .port 2 0, rope := .id },
    { src := .port 2 2, dst := .port 3 2, rope := .id },
    { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p },
    { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
    { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
    { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ]

def initH0Nodes (k : Nat) : List (Nat × Cell) := h0AppNodes (h0Base k)

def initH0Wires (k : Nat) : List Wire :=
  h0AppWires (.port (bindApp 0) 1) (h0Base k) ++
  [{ src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p }]

/-- **Compilation Decomposition Theorem (`compile_binSelTerm` `[机证]`):**
    `compileTerm (binSelTerm k x)` is `NetPerm`-equivalent to the explicit modular decomposition
    `initH0 ++ initShell ++ pendingLayers 0 k ++ lastBind` + the bridge wire `3.0 -- 4.2 : .id`,
    with `nextId = 12 * k + 26`! -/
theorem compile_binSelTerm (k x : Nat) :
    NetPerm
      { nodes := initH0Nodes k ++ (initShellNodes k ++ pendingLayersN k x 0 k ++ lastBindNodes k),
        wires := initH0Wires k ++
          ({ src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ::
            (initShellWires k ++ pendingLayersW k x 0 k ++ lastBindWires k)),
        nextId := 12 * k + 26 }
      (compileTerm (binSelTerm k x)) := by
  have hchain := encTerm_lam_binSelChain k x k (Nat.le_refl k)
  simp only [Nat.sub_self] at hchain
  rcases hchain with ⟨hfvs, hnid, hns, hws⟩
  have hh0 : 2 * k + 6 + 10 * k = h0Base k := by unfold h0Base; omega
  have hlw : h0Base k + 18 = lamW k := by unfold h0Base lamW; omega
  have haq : lamW k + 1 = appQ k := by unfold lamW appQ; omega
  have haq1 : appQ k + 1 = 12 * k + 26 := by unfold appQ; omega
  have hba0 : bindApp 0 = 4 := rfl
  have hba01 : bindApp 0 + 1 = bindLam 0 := rfl
  unfold compileTerm binSelTerm
  generalize hch : encTerm (.lam (binSelChain k x k)) (.port (bindApp 0) 0) (bindLam 0) = chRes at hfvs hnid hns hws
  have hEncApp0 : encTerm (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1))) (.port 3 0) 4 =
      { fvs := [(1, .port (h0Base k) 1, 0)],
        nodes := (4, cApp) :: (chRes.nodes ++ h0AppNodes (h0Base k)),
        wires := { src := .port 3 0, dst := .port 4 2, rope := .id } ::
                 (chRes.wires ++ h0AppWires (.port 4 1) (h0Base k)),
        nextId := lamW k } := by
    unfold encTerm; dsimp only
    rw [← hba0, hba01, hch, hnid, hh0, encTerm_h0App_eq, hfvs]
    simp [mergeFVs, lookupRemoveFV, cApp, hlw, hba0]
  have hEncArg : encTerm (.lam (.app (.var 1) (.var 0))) (.port 3 1) (lamW k) =
      { fvs := [(0, .port (appQ k) 0, 1)],
        nodes := [(lamW k, cLam), (appQ k, cApp)],
        wires := [ { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
                   { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
                   { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ],
        nextId := 12 * k + 26 } := by
    simp [encTerm, haq, haq1, mergeFVs, lookupRemoveFV, ropeDel0Fwd, cLam, cApp]
  have hEncTop : encTerm (.lam (.lam (.app (.app (.lam (binSelChain k x k)) (.app h0Lam (.var 1))) (.lam (.app (.var 1) (.var 0)))))) (.port 0 0) 1 =
      { fvs := [],
        nodes := (1, cLam) :: (2, cLam) :: (3, cApp) ::
                 ((4, cApp) :: (chRes.nodes ++ h0AppNodes (h0Base k)) ++ [(lamW k, cLam), (appQ k, cApp)]),
        wires := { src := .port 0 0, dst := .port 1 0, rope := .id } ::
                 { src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p } ::
                 { src := .port 1 2, dst := .port 2 0, rope := .id } ::
                 { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p } ::
                 { src := .port 2 2, dst := .port 3 2, rope := .id } ::
                 { src := .port 3 0, dst := .port 4 2, rope := .id } ::
                 (chRes.wires ++ h0AppWires (.port 4 1) (h0Base k) ++
                  [ { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
                    { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
                    { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ]),
        nextId := 12 * k + 26 } := by
    unfold encTerm; dsimp only
    unfold encTerm; dsimp only
    unfold encTerm; dsimp only
    rw [hEncApp0, hEncArg]
    simp [mergeFVs, lookupRemoveFV, ropeDel0Fwd, x0p, cLam, cApp]
  rw [hEncTop]
  refine ⟨?_, ?_, rfl⟩
  · -- Nodes permutation
    have h1 : (initH0Nodes k ++ (initShellNodes k ++ pendingLayersN k x 0 k ++ lastBindNodes k)).Perm
        ((0, cNfrcNeg) :: (1, cLam) :: (2, cLam) :: (3, cApp) ::
          (((bindApp 0, cApp) :: chRes.nodes) ++
            initH0Nodes k ++ [(lamW k, cLam), (appQ k, cApp)])) := by
      unfold initShellNodes
      have hA : (initH0Nodes k ++ ([(0, cNfrcNeg), (1, cLam), (2, cLam), (3, cApp), (lamW k, cLam), (appQ k, cApp)] ++
          pendingLayersN k x 0 k ++ lastBindNodes k)).Perm
          ((0, cNfrcNeg) :: (1, cLam) :: (2, cLam) :: (3, cApp) ::
            ((pendingLayersN k x 0 k ++ lastBindNodes k) ++ initH0Nodes k ++ [(lamW k, cLam), (appQ k, cApp)])) := by
        calc initH0Nodes k ++ ([(0, cNfrcNeg), (1, cLam), (2, cLam), (3, cApp), (lamW k, cLam), (appQ k, cApp)] ++
              pendingLayersN k x 0 k ++ lastBindNodes k)
            ~p ([(0, cNfrcNeg), (1, cLam), (2, cLam), (3, cApp)] ++ ([(lamW k, cLam), (appQ k, cApp)] ++
               (pendingLayersN k x 0 k ++ lastBindNodes k))) ++ initH0Nodes k := by
              rw [List.append_assoc, List.append_assoc]
              exact List.perm_append_comm
          _ = (0, cNfrcNeg) :: (1, cLam) :: (2, cLam) :: (3, cApp) ::
              (([(lamW k, cLam), (appQ k, cApp)] ++ (pendingLayersN k x 0 k ++ lastBindNodes k)) ++ initH0Nodes k) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
          _ ~p (0, cNfrcNeg) :: (1, cLam) :: (2, cLam) :: (3, cApp) ::
              (((pendingLayersN k x 0 k ++ lastBindNodes k) ++ [(lamW k, cLam), (appQ k, cApp)]) ++ initH0Nodes k) := by
              apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
              exact List.Perm.append_right _ List.perm_append_comm
          _ ~p (0, cNfrcNeg) :: (1, cLam) :: (2, cLam) :: (3, cApp) ::
              ((pendingLayersN k x 0 k ++ lastBindNodes k) ++ initH0Nodes k ++ [(lamW k, cLam), (appQ k, cApp)]) := by
              apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
              simpa only [List.append_assoc] using
                List.Perm.append_left (pendingLayersN k x 0 k ++ lastBindNodes k)
                  (List.perm_append_comm (l₁ := [(lamW k, cLam), (appQ k, cApp)]) (l₂ := initH0Nodes k))
      exact hA.trans (by
        apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
        exact List.Perm.append_right _ (List.Perm.append_right _ hns.symm))
    simpa only [initH0Nodes, cNfrcNeg, cLam, cApp, hba0, List.cons_append, List.nil_append, List.append_assoc] using h1
  · -- Wires permutation
    have h1 : (initH0Wires k ++
        ({ src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ::
          (initShellWires k ++ pendingLayersW k x 0 k ++ lastBindWires k))).Perm
        ([ { src := .root, dst := .port 0 1, rope := .id },
           { src := .port 0 0, dst := .port 1 0, rope := .id },
           { src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p },
           { src := .port 1 2, dst := .port 2 0, rope := .id },
           { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p },
           { src := .port 2 2, dst := .port 3 2, rope := .id },
           { src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ] ++
          (chRes.wires ++
           h0AppWires (.port (bindApp 0) 1) (h0Base k) ++
           [ { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
             { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
             { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ])) := by
      unfold initH0Wires initShellWires
      have hstep1 :
          List.Perm (α := Wire)
            (h0AppWires (.port (bindApp 0) 1) (h0Base k) ++ [{ src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p }] ++
              ({ src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ::
                ([ { src := .root, dst := .port 0 1, rope := .id },
                   { src := .port 0 0, dst := .port 1 0, rope := .id },
                   { src := .port 1 2, dst := .port 2 0, rope := .id },
                   { src := .port 2 2, dst := .port 3 2, rope := .id },
                   { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p },
                   { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
                   { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
                   { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ] ++
                 pendingLayersW k x 0 k ++ lastBindWires k)))
            ([ { src := .root, dst := .port 0 1, rope := .id },
               { src := .port 0 0, dst := .port 1 0, rope := .id },
               { src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p },
               { src := .port 1 2, dst := .port 2 0, rope := .id },
               { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p },
               { src := .port 2 2, dst := .port 3 2, rope := .id },
               { src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ] ++
             ((pendingLayersW k x 0 k ++ lastBindWires k) ++
              h0AppWires (.port (bindApp 0) 1) (h0Base k) ++
              [ { src := .port 3 1, dst := .port (lamW k) 0, rope := .id },
                { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id },
                { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id } ])) := by
        let wH0 := h0AppWires (.port (bindApp 0) 1) (h0Base k)
        let wP := pendingLayersW k x 0 k ++ lastBindWires k
        let a1 : Wire := { src := .port 1 1, dst := .port (h0Base k) 1, rope := x0p }
        let a2 : Wire := { src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id }
        let b0 : Wire := { src := .root, dst := .port 0 1, rope := .id }
        let b1 : Wire := { src := .port 0 0, dst := .port 1 0, rope := .id }
        let b2 : Wire := { src := .port 1 2, dst := .port 2 0, rope := .id }
        let b3 : Wire := { src := .port 2 2, dst := .port 3 2, rope := .id }
        let b4 : Wire := { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p }
        let c1 : Wire := { src := .port 3 1, dst := .port (lamW k) 0, rope := .id }
        let c2 : Wire := { src := .port (lamW k) 1, dst := .port (appQ k) 1, rope := .id }
        let c3 : Wire := { src := .port (lamW k) 2, dst := .port (appQ k) 2, rope := .id }
        change (wH0 ++ [a1] ++ (a2 :: ([b0, b1, b2, b3, b4, c1, c2, c3] ++ pendingLayersW k x 0 k ++ lastBindWires k))).Perm
               ([b0, b1, a1, b2, b4, b3, a2] ++ (wP ++ wH0 ++ [c1, c2, c3]))
        have hLHS : (wH0 ++ [a1] ++ (a2 :: ([b0, b1, b2, b3, b4, c1, c2, c3] ++ pendingLayersW k x 0 k ++ lastBindWires k))).Perm
            ([a1, a2, b0, b1, b2, b3, b4, c1, c2, c3] ++ (wH0 ++ wP)) := by
          calc wH0 ++ [a1] ++ (a2 :: ([b0, b1, b2, b3, b4, c1, c2, c3] ++ pendingLayersW k x 0 k ++ lastBindWires k))
              = wH0 ++ ([a1, a2, b0, b1, b2, b3, b4, c1, c2, c3] ++ wP) := by
                simp only [wP, List.cons_append, List.nil_append, List.append_assoc]
            _ ~p [a1, a2, b0, b1, b2, b3, b4, c1, c2, c3] ++ (wH0 ++ wP) := perm_swap_prefix _ _ _
        have hRHS : ([b0, b1, a1, b2, b4, b3, a2] ++ (wP ++ wH0 ++ [c1, c2, c3])).Perm
            ([b0, b1, a1, b2, b4, b3, a2, c1, c2, c3] ++ (wH0 ++ wP)) := by
          calc [b0, b1, a1, b2, b4, b3, a2] ++ (wP ++ wH0 ++ [c1, c2, c3])
              ~p [b0, b1, a1, b2, b4, b3, a2] ++ ([c1, c2, c3] ++ (wP ++ wH0)) :=
                List.Perm.append_left _ List.perm_append_comm
            _ = [b0, b1, a1, b2, b4, b3, a2, c1, c2, c3] ++ (wP ++ wH0) := by
                simp only [List.cons_append, List.nil_append]
            _ ~p [b0, b1, a1, b2, b4, b3, a2, c1, c2, c3] ++ (wH0 ++ wP) :=
                List.Perm.append_left _ List.perm_append_comm
        have h10 : ([a1, a2, b0, b1, b2, b3, b4, c1, c2, c3] : List Wire).Perm
            [b0, b1, a1, b2, b4, b3, a2, c1, c2, c3] := by
          change ([a1, a2, b0, b1, b2, b3, b4] ++ [c1, c2, c3]).Perm
                 ([b0, b1, a1, b2, b4, b3, a2] ++ [c1, c2, c3])
          apply List.Perm.append_right [c1, c2, c3]
          calc ([a1, a2, b0, b1, b2, b3, b4] : List Wire)
              ~p b0 :: b1 :: [a1, a2, b2, b3, b4] := by
                simpa using (perm_middle_pull [a1, a2] [b0, b1] [b2, b3, b4])
            _ ~p b0 :: b1 :: a1 :: [a2, b2, b3, b4] := List.Perm.refl _
            _ ~p b0 :: b1 :: a1 :: b2 :: [a2, b3, b4] := by
                apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; exact List.Perm.swap ..
            _ ~p b0 :: b1 :: a1 :: b2 :: b4 :: [a2, b3] := by
                apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
                simpa using (perm_middle_pull [a2, b3] [b4] [])
            _ ~p b0 :: b1 :: a1 :: b2 :: b4 :: b3 :: [a2] := by
                apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
                apply List.Perm.cons; apply List.Perm.cons; exact List.Perm.swap ..
        exact hLHS.trans ((List.Perm.append_right _ h10).trans hRHS.symm)
      exact hstep1.trans (List.Perm.append_left _ (List.Perm.append_right _ (List.Perm.append_right _ hws.symm)))
    simpa only [x0p, hba0, List.cons_append, List.nil_append, List.append_assoc] using h1

/-! ### Phase 0 & Phase 1 State Invariant (`State1 k x i`, `0 ≤ i ≤ k`) -/

/-- Phase-1 shell: `initShell` + `appP2, appP1` and their 2 shell wires (`lam_p.1 -- appP1.0`, `appP2.0 -- appP1.2`). -/
def p1ShellNodes (k : Nat) : List (Nat × Cell) :=
  initShellNodes k ++ [(appP2 k, cApp), (appP1 k, cApp)]

def p1ShellWires (k : Nat) : List Wire :=
  initShellWires k ++
  [ { src := .port 1 1, dst := .port (appP1 k) 0, rope := wP0 },
    { src := .port (appP2 k) 0, dst := .port (appP1 k) 2, rope := .id } ]

/-- One emitted Phase-1 backbone layer `r` (`0 ≤ r < i`): `cNode, dNode, pNode, qNode` + 6 wires! -/
def p1LayerNodes (k r : Nat) : List (Nat × Cell) :=
  [ (cNode k r, cDupNeg pt10),
    (dNode k r, cDupNeg (ivD r)),
    (pNode k r, cDupPos (ivP r)),
    (qNode k r, cDupPos (ivP r)) ]

/-- Exact wire rope on the `pNode`/`qNode` spine entering layer `i` (`0 ≤ i ≤ k`):
    - `i = 0`: `wTInit` (between `appP1/2` and `dupTail_0`)
    - `i = 1`: `.id` (`= ropeRev .id`, emitted by layer `0`)
    - `i ≥ 2`: `ropeRev (wTailRev (i == 2))` (emitted by layer `i - 1`). -/
def wPrevSpine (i : Nat) : Rope :=
  if i = 0 then wTInit else if i = 1 then .id else ropeRev (wTailRev (i == 2))

theorem ropeNorm_wPrevSpine (i : Nat) : RopeNorm (wPrevSpine i) := by
  unfold wPrevSpine; split
  · trivial
  · split
    · trivial
    · exact ropeNorm_ropeRev (ropeNorm_wTailRev _)

def p1LayerWires (k r : Nat) : List Wire :=
  let isF : Bool := (r == 0)
  let epLamOut : Endpoint := if r = 0 then .port (appP2 k) 2 else .port (cNode k (r - 1)) 1
  let epPrevP  : Endpoint := if r = 0 then .port (appP1 k) 1 else .port (pNode k (r - 1)) 2
  let epPrevQ  : Endpoint := if r = 0 then .port (appP2 k) 1 else .port (qNode k (r - 1)) 2
  let wLamOutR : Rope := if r = 0 then x0p else .rev wB1
  let wPrevR   : Rope := if r = 0 then ropeRev wTInit else wPrevSpine r
  let wBridgeR : Rope := wPrevSpine (r + 1)
  [ { src := .port (dNode k r) 0, dst := .port (cNode k r) 2, rope := wTailOut isF },
    { src := .port (pNode k r) 0, dst := epPrevP, rope := wPrevR },
    { src := .port (qNode k r) 0, dst := epPrevQ, rope := wPrevR },
    { src := .port (dNode k r) 1, dst := .port (pNode k r) 1, rope := wBridgeR },
    { src := .port (dNode k r) 2, dst := .port (qNode k r) 1, rope := wBridgeR },
    { src := .port (cNode k r) 0, dst := epLamOut, rope := wLamOutR } ]

def p1LayersN (k : Nat) : Nat → List (Nat × Cell)
  | 0 => []
  | i + 1 => p1LayersN k i ++ p1LayerNodes k i

def p1LayersW (k : Nat) : Nat → List Wire
  | 0 => []
  | i + 1 => p1LayersW k i ++ p1LayerWires k i

/-- Exact Phase-1 active frontier `H_i` (`0 ≤ i ≤ k`): 10 nodes + 14 wires! -/
def frontierNodes (k x i : Nat) : List (Nat × Cell) :=
  [ (fLamC k i, cLam),
    (fAppC k i, cApp),
    (fStar k x i, cDupPos (starDupPt i x)),
    (fTail k i, cDupNeg (dupTailPt i)),
    (fT0_0 k x i, cLam), (fT0_1 k x i, cLam), (fT0_2 k x i, cEraNeg),
    (fT1_0 k x i, cLam), (fT1_1 k x i, cLam), (fT1_2 k x i, cEraNeg) ]

def frontierWires (k x i : Nat) : List Wire :=
  let isF : Bool := (i == 0)
  let epLamOut : Endpoint := if i = 0 then .port (appP2 k) 2 else .port (cNode k (i - 1)) 1
  let epPrevP  : Endpoint := if i = 0 then .port (appP1 k) 1 else .port (pNode k (i - 1)) 2
  let epPrevQ  : Endpoint := if i = 0 then .port (appP2 k) 1 else .port (qNode k (i - 1)) 2
  let wLamOutI : Rope := if i = 0 then x0p else .rev wB1
  let wStarInI : Rope := if i = 0 then .id else wStarRev (i == 1) (natBit x (i - 1))
  let wTailInI : Rope := if i = 0 then .id else wTailRev (i == 1)
  let wTailP : Wire :=
    if i = 0 then { src := epPrevP, dst := .port (fTail k i) 1, rope := wTInit }
    else { src := .port (fTail k i) 1, dst := epPrevP, rope := wPrevSpine i }
  let wTailQ : Wire :=
    if i = 0 then { src := epPrevQ, dst := .port (fTail k i) 2, rope := wTInit }
    else { src := .port (fTail k i) 2, dst := epPrevQ, rope := wPrevSpine i }
  let t0Ws : List Wire :=
    if i = 0 then
      [ { src := .port (fT0_0 k x i) 1, dst := .port (fT0_1 k x i) 2, rope := x0p },
        { src := .port (fT0_0 k x i) 2, dst := .port (fT0_1 k x i) 0, rope := .id },
        { src := .port (fT0_1 k x i) 1, dst := .port (fT0_2 k x i) 0, rope := .id } ]
    else
      [ { src := .port (fT0_1 k x i) 2, dst := .port (fT0_0 k x i) 1, rope := x0m },
        { src := .port (fT0_1 k x i) 0, dst := .port (fT0_0 k x i) 2, rope := .id },
        { src := .port (fT0_2 k x i) 0, dst := .port (fT0_1 k x i) 1, rope := .id } ]
  let t1Ws : List Wire :=
    if i = 0 then
      [ { src := .port (fT1_0 k x i) 1, dst := .port (fT1_2 k x i) 0, rope := .id },
        { src := .port (fT1_0 k x i) 2, dst := .port (fT1_1 k x i) 0, rope := .id },
        { src := .port (fT1_1 k x i) 1, dst := .port (fT1_1 k x i) 2, rope := .id } ]
    else
      [ { src := .port (fT1_2 k x i) 0, dst := .port (fT1_0 k x i) 1, rope := .id },
        { src := .port (fT1_1 k x i) 0, dst := .port (fT1_0 k x i) 2, rope := .id },
        { src := .port (fT1_1 k x i) 2, dst := .port (fT1_1 k x i) 1, rope := .id } ]
  [ { src := .port 3 0, dst := .port (bindApp i) 2, rope := wChain i },
    { src := .port (bindApp i) 1, dst := .port (fLamC k i) 0, rope := x0p },
    { src := .port (fLamC k i) 1, dst := .port (fAppC k i) 0, rope := b1LamAppRope isF },
    { src := .port (fLamC k i) 2, dst := epLamOut, rope := wLamOutI },
    { src := .port (fStar k x i) 0, dst := .port (fAppC k i) 1, rope := wStarInI },
    { src := .port (fTail k i) 0, dst := .port (fAppC k i) 2, rope := wTailInI },
    wTailP, wTailQ,
    { src := .port (fT0_0 k x i) 0, dst := .port (fStar k x i) 1, rope := wTAcc i x },
    { src := .port (fT1_0 k x i) 0, dst := .port (fStar k x i) 2, rope := wTAcc i x } ] ++
  t0Ws ++ t1Ws

/-- Full global net state `state1 k x i` after Phase 0 + `i` Phase-1 layers (`0 ≤ i ≤ k`). -/
def state1 (k x i : Nat) : S8S10Net :=
  { nodes := p1ShellNodes k ++ p1LayersN k i ++ frontierNodes k x i ++
             pendingLayersN k x i (k - i) ++ lastBindNodes k,
    wires := p1ShellWires k ++ p1LayersW k i ++ frontierWires k x i ++
             pendingLayersW k x i (k - i) ++ lastBindWires k,
    nextId := p1Base k i }

/-! Exact node-ID range disjointness lemmas for `pendingLayers`, `p1Layers`, `initShell`, `p1Shell`. -/

theorem stepAppNodes_range (b : Bool) (base : Nat) :
    ∀ p ∈ stepAppNodes b base, base ≤ p.1 ∧ p.1 < base + 10 := by
  cases b <;> intro p hp <;> simp [stepAppNodes, encTerm, stepLam, mergeFVs, lookupRemoveFV] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem stepAppWires_range (b : Bool) (parent : Endpoint) (base : Nat) :
    ∀ w ∈ stepAppWires b parent base,
      (w.src = parent ∨ ∃ u s, w.src = .port u s ∧ base ≤ u ∧ u < base + 10) ∧
      (∃ u s, w.dst = .port u s ∧ base ≤ u ∧ u < base + 10) := by
  cases b <;> intro w hw <;>
    simp [stepAppWires, encTerm, stepLam, mergeFVs, lookupRemoveFV, mapWire, mapEp] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨Or.inl rfl, ⟨_, _, rfl, by omega, by omega⟩⟩
      | exact ⟨Or.inr ⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩

theorem pendingLayers_disjoint {k x lo rem : Nat} {S : Nat → Prop} (hhi : lo + rem ≤ k)
    (hbind : ∀ i, lo ≤ i → i < lo + rem → ¬ S (bindApp i) ∧ ¬ S (bindLam i) ∧ ¬ S (bindApp (i + 1)))
    (hstep : ∀ i u, lo ≤ i → i < lo + rem → stepBase k i ≤ u → u < stepBase k i + 10 → ¬ S u) :
    NetDisjointFrom S (pendingLayersN k x lo rem) (pendingLayersW k x lo rem) := by
  induction rem generalizing lo with
  | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ rem ih =>
    have hthis : NetDisjointFrom S (pendingLayerNodes k x lo) (pendingLayerWires k x lo) := by
      have hb := hbind lo (Nat.le_refl lo) (by omega)
      refine ⟨?_, ?_⟩
      · intro p hp
        unfold pendingLayerNodes at hp
        rcases List.mem_append.mp hp with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact hb.1
          · exact hb.2.1
        · have hr := stepAppNodes_range (natBit x lo) (stepBase k lo) p h2
          exact hstep lo p.1 (Nat.le_refl lo) (by omega) hr.1 hr.2
      · intro w hw
        unfold pendingLayerWires at hw
        rcases List.mem_append.mp hw with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact ⟨fun u s h => by cases h; exact hb.1, fun u s h => by cases h; exact hb.2.1⟩
          · exact ⟨fun u s h => by cases h; exact hb.2.1,
                   fun u s h => by cases h; exact hstep lo _ (Nat.le_refl lo) (by omega) (Nat.le_refl _) (by omega)⟩
          · exact ⟨fun u s h => by cases h; exact hb.2.1, fun u s h => by cases h; exact hb.2.2⟩
        · have hr := stepAppWires_range (natBit x lo) (.port (bindApp (lo + 1)) 1) (stepBase k lo) w h2
          refine ⟨?_, ?_⟩
          · intro u s hs
            rcases hr.1 with hpar | ⟨v, sv, hv, hge, hlt⟩
            · rw [hpar] at hs; cases hs; exact hb.2.2
            · rw [hv] at hs; cases hs; exact hstep lo u (Nat.le_refl lo) (by omega) hge hlt
          · intro u s hd
            rcases hr.2 with ⟨v, sv, hv, hge, hlt⟩
            rw [hv] at hd; cases hd; exact hstep lo u (Nat.le_refl lo) (by omega) hge hlt
    have hrest := ih (lo := lo + 1) (by omega)
      (fun i h1 h2 => hbind i (by omega) (by omega))
      (fun i u h1 h2 h3 h4 => hstep i u (by omega) (by omega) h3 h4)
    exact netDisjointFrom_append hthis hrest

theorem p1Layers_disjoint {k i : Nat} {S : Nat → Prop}
    (hLayer : ∀ r, r < i → ¬ S (cNode k r) ∧ ¬ S (dNode k r) ∧ ¬ S (pNode k r) ∧ ¬ S (qNode k r))
    (hShell : i > 0 → ¬ S (appP1 k) ∧ ¬ S (appP2 k)) :
    NetDisjointFrom S (p1LayersN k i) (p1LayersW k i) := by
  induction i with
  | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ i ih =>
    have hprev := ih (fun r hr => hLayer r (by omega)) (fun hpos => hShell (by omega))
    have hcur := hLayer i (Nat.lt_succ_self i)
    have hthis : NetDisjointFrom S (p1LayerNodes k i) (p1LayerWires k i) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [p1LayerNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hcur.1
        · exact hcur.2.1
        · exact hcur.2.2.1
        · exact hcur.2.2.2
      · intro w hw
        simp only [p1LayerWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun _ _ h => by cases h; exact hcur.2.1, fun _ _ h => by cases h; exact hcur.1⟩
        · refine ⟨fun _ _ h => by cases h; exact hcur.2.2.1, fun u s h => ?_⟩
          cases i with
          | zero => simp only [↓reduceIte] at h; cases h; exact (hShell (by omega)).1
          | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hLayer r (by omega)).2.2.1
        · refine ⟨fun _ _ h => by cases h; exact hcur.2.2.2, fun u s h => ?_⟩
          cases i with
          | zero => simp only [↓reduceIte] at h; cases h; exact (hShell (by omega)).2
          | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hLayer r (by omega)).2.2.2
        · exact ⟨fun _ _ h => by cases h; exact hcur.2.1, fun _ _ h => by cases h; exact hcur.2.2.1⟩
        · exact ⟨fun _ _ h => by cases h; exact hcur.2.1, fun _ _ h => by cases h; exact hcur.2.2.2⟩
        · refine ⟨fun _ _ h => by cases h; exact hcur.1, fun u s h => ?_⟩
          cases i with
          | zero => simp only [↓reduceIte] at h; cases h; exact (hShell (by omega)).2
          | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hLayer r (by omega)).1
    exact netDisjointFrom_append hprev hthis

/-! ### Phase 0 Theorem (`phase0_steps`: `5` steps, `dc = 0`, `compileBinSel k x →* state1 k x 0`) -/

def p0Tbl (k : Nat) : List (Nat × Nat) :=
  (List.range 18).map (fun j => (j, h0Base k + j)) ++ [(90, bindApp 0), (91, 1)]

theorem phase0_steps (k x : Nat) (hk : k ≥ 2) :
    ∃ N0, S8S10Steps (compileTerm (binSelTerm k x)) N0 { uCommits := 5, dupComm := 0 } ∧
      NetPerm (state1 k x 0) N0 := by
  let f := lookupMap (p0Tbl k) (12 * k + 26) (1000 * k + 1000)
  have hnd : (p0Tbl k).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    unfold p0Tbl
    apply pairwise_append_of
    · simpa using pairwise_range_pairs 18 0 (h0Base k)
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true, bindApp]
      decide
    · intro p hp q hq
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      simp only [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [h0Base, bindApp] <;> omega
  have hbounds : ∀ p ∈ p0Tbl k,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < 12 * k + 26 ∨ 12 * k + 26 + (110 - 100) ≤ p.2) := by
    intro p hp
    simp only [p0Tbl, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨j, hj, rfl⟩ | rfl | rfl <;> simp only [h0Base, bindApp] <;> omega
  have hinj := lookupMap_inj (M := 110) hnd hbounds (by omega)
  have hf_val : ∀ j < 18, f j = h0Base k + j := by
    intro j hj
    apply lookupMap_mem hnd (by omega)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hf90 : f 90 = bindApp 0 := lookupMap_mem hnd (by omega) (by simp [p0Tbl])
  have hf91 : f 91 = 1 := lookupMap_mem hnd (by omega) (by simp [p0Tbl])
  have hf100 : ∀ u, 100 ≤ u → u < 110 → f u = 12 * k + 26 + (u - 100) :=
    fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hmapIn : mapNet f (12 * k + 26) block0In =
      { nodes := initH0Nodes k, wires := initH0Wires k, nextId := 12 * k + 26 } := by
    have h0 := hf_val 0 (by omega); have h1 := hf_val 1 (by omega); have h2 := hf_val 2 (by omega)
    have h3 := hf_val 3 (by omega); have h4 := hf_val 4 (by omega); have h5 := hf_val 5 (by omega)
    have h6 := hf_val 6 (by omega); have h7 := hf_val 7 (by omega); have h8 := hf_val 8 (by omega)
    have h9 := hf_val 9 (by omega); have h10 := hf_val 10 (by omega); have h11 := hf_val 11 (by omega)
    have h12 := hf_val 12 (by omega); have h13 := hf_val 13 (by omega); have h14 := hf_val 14 (by omega)
    have h15 := hf_val 15 (by omega); have h16 := hf_val 16 (by omega); have h17 := hf_val 17 (by omega)
    simp [mapNet, block0In, initH0Nodes, initH0Wires, h0AppNodes, h0AppWires, encTerm, h0Lam, cT0, cT1,
      mergeFVs, lookupRemoveFV, mapWire, mapEp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, hf90, hf91]
  let S : Nat → Prop := fun u => (h0Base k ≤ u ∧ u < h0Base k + 18) ∨ (12 * k + 26 ≤ u ∧ u < 12 * k + 30)
  have hschedS : ∀ pq ∈ block0Sched, S (f pq.1) ∧ S (f pq.2) := by
    have h0 := hf_val 0 (by omega); have h1 := hf_val 1 (by omega); have h3 := hf_val 3 (by omega)
    have h4 := hf_val 4 (by omega); have h7 := hf_val 7 (by omega); have h11 := hf_val 11 (by omega)
    have h15 := hf_val 15 (by omega); have h16 := hf_val 16 (by omega)
    have h100 := hf100 100 (by omega) (by omega); have h101 := hf100 101 (by omega) (by omega)
    intro pq hpq
    simp only [block0Sched, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl | rfl | rfl <;>
      simp only [S, h0, h1, h3, h4, h7, h11, h15, h16, h100, h101, h0Base] <;> omega
  let frameN := initShellNodes k ++ pendingLayersN k x 0 k ++ lastBindNodes k
  let frameW := { src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } ::
                (initShellWires k ++ pendingLayersW k x 0 k ++ lastBindWires k)
  have hdisj : NetDisjointFrom S frameN frameW := by
    have hSh : NetDisjointFrom S (initShellNodes k) ({ src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id } :: initShellWires k) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [initShellNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [S, h0Base, lamW, appQ] <;> omega
      · intro w hw
        simp only [initShellWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨fun u s h => by cases h <;> (simp only [S, h0Base, lamW]; omega),
                 fun u s h => by cases h <;> (simp only [S, h0Base, lamW, appQ, bindApp]; omega)⟩
    have hPend : NetDisjointFrom S (pendingLayersN k x 0 k) (pendingLayersW k x 0 k) :=
      pendingLayers_disjoint (by omega)
        (fun i _ hi => by simp only [S, h0Base, bindApp, bindLam]; omega)
        (fun i u _ hi h1 h2 => by simp only [S, h0Base, stepBase] at *; omega)
    have hLast : NetDisjointFrom S (lastBindNodes k) (lastBindWires k) := by
      refine ⟨?_, ?_⟩
      · intro p hp; simp only [lastBindNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only [S, h0Base, bindApp, bindLam] <;> omega
      · intro w hw; simp only [lastBindWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          exact ⟨fun _ _ h => by cases h; simp only [S, h0Base, bindApp, bindLam]; omega,
                 fun _ _ h => by cases h; simp only [S, h0Base, bindLam]; omega⟩
    have hcomb := netDisjointFrom_append (netDisjointFrom_append hSh hPend) hLast
    refine ⟨hcomb.1, fun w hw => ?_⟩
    exact hcomb.2 w (by simpa only [frameW, List.cons_append, List.append_assoc] using hw)
  have hperm0 : NetPerm ⟨(mapNet f (12 * k + 26) block0In).nodes ++ frameN,
      (mapNet f (12 * k + 26) block0In).wires ++ frameW, 12 * k + 26⟩ (compileTerm (binSelTerm k x)) := by
    rw [hmapIn]
    exact compile_binSelTerm k x
  have hb0 : NetBounded 110 block0In := netBounded_of_check rfl
  have hsb0 : ∀ pq ∈ block0Sched, pq.1 < 110 ∧ pq.2 < 110 := by decide
  rcases exec_mapped_block S hinj hb0 hsb0 (by decide) hf100 block0_run.2 block0_run.1 hschedS hdisj hperm0 with
    ⟨N0, hsteps, hpermOut⟩
  refine ⟨N0, hsteps, NetPerm.trans ?_ hpermOut⟩
  -- Show `state1 k x 0` is `NetPerm`-equivalent to `mapNet f (12*k+30) block0Out ++ frame`
  have hnidEq : p1Base k 0 = 12 * k + 26 + (block0Out.nextId - block0In.nextId) := by
    simp only [p1Base, block0Out, block0In]
  refine ⟨?_, ?_, hnidEq⟩
  · -- Nodes perm
    simp only [state1, p1ShellNodes, p1LayersN, frontierNodes, Nat.sub_zero, List.append_nil,
      fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte,
      starDupPt, starDupSlot, starDupStk, dupTailPt, dupTailStk, pt10,
      mapNet, block0Out, List.map_cons, List.map_nil, frameN,
      appP2, appP1, h0Base]
    have heq : (12 * k + 6 + 5 = 12 * k + 11) ∧ (12 * k + 6 + 6 = 12 * k + 12) ∧
        (12 * k + 26 + (102 - 100) = 12 * k + 28) ∧ (12 * k + 26 + (103 - 100) = 12 * k + 29) := by omega
    rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    let sh := initShellNodes k
    let rest := pendingLayersN k x 0 k ++ lastBindNodes k
    have hGoal : (sh ++ [(12 * k + 11, cApp), (12 * k + 12, cApp)] ++
        [(12 * k + 6 + 2, cLam), (12 * k + 6 + 17, cApp), (12 * k + 28, cDupPos ⟨1, [false], rfl⟩),
         (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
         (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
         (12 * k + 6 + 12, cLam), (12 * k + 6 + 13, cLam), (12 * k + 6 + 14, cEraNeg)] ++ rest).Perm
        ([(12 * k + 28, cDupPos ⟨1, [false], rfl⟩), (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
          (12 * k + 6 + 2, cLam), (12 * k + 11, cApp), (12 * k + 12, cApp),
          (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
          (12 * k + 6 + 12, cLam), (12 * k + 6 + 14, cEraNeg), (12 * k + 6 + 13, cLam),
          (12 * k + 6 + 17, cApp)] ++ (sh ++ rest)) := by
      have h12 : ([(12 * k + 11, cApp), (12 * k + 12, cApp),
          (12 * k + 6 + 2, cLam), (12 * k + 6 + 17, cApp), (12 * k + 28, cDupPos ⟨1, [false], rfl⟩),
          (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
          (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
          (12 * k + 6 + 12, cLam), (12 * k + 6 + 13, cLam), (12 * k + 6 + 14, cEraNeg)] : List (Nat × Cell)).Perm
          [(12 * k + 28, cDupPos ⟨1, [false], rfl⟩), (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
           (12 * k + 6 + 2, cLam), (12 * k + 11, cApp), (12 * k + 12, cApp),
           (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
           (12 * k + 6 + 12, cLam), (12 * k + 6 + 14, cEraNeg), (12 * k + 6 + 13, cLam),
           (12 * k + 6 + 17, cApp)] := by
        let a1 : Nat × Cell := (12 * k + 11, cApp)
        let a2 : Nat × Cell := (12 * k + 12, cApp)
        let b1 : Nat × Cell := (12 * k + 6 + 2, cLam)
        let b2 : Nat × Cell := (12 * k + 6 + 17, cApp)
        let c1 : Nat × Cell := (12 * k + 28, cDupPos ⟨1, [false], rfl⟩)
        let c2 : Nat × Cell := (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩)
        let d1 : Nat × Cell := (12 * k + 6 + 8, cLam)
        let d2 : Nat × Cell := (12 * k + 6 + 9, cLam)
        let d3 : Nat × Cell := (12 * k + 6 + 10, cEraNeg)
        let e1 : Nat × Cell := (12 * k + 6 + 12, cLam)
        let e2 : Nat × Cell := (12 * k + 6 + 13, cLam)
        let e3 : Nat × Cell := (12 * k + 6 + 14, cEraNeg)
        change [a1, a2, b1, b2, c1, c2, d1, d2, d3, e1, e2, e3].Perm
               [c1, c2, b1, a1, a2, d1, d2, d3, e1, e3, e2, b2]
        calc [a1, a2, b1, b2, c1, c2, d1, d2, d3, e1, e2, e3]
            ~p [c1, c2] ++ ([a1, a2, b1, b2] ++ [d1, d2, d3, e1, e2, e3]) :=
              perm_middle_pull [a1, a2, b1, b2] [c1, c2] [d1, d2, d3, e1, e2, e3]
          _ ~p [c1, c2] ++ ([b1, a1, a2, b2] ++ [d1, d2, d3, e1, e2, e3]) := by
              apply List.Perm.append_left; apply List.Perm.append_right
              exact perm_middle_pull [a1, a2] [b1] [b2]
          _ = [c1, c2, b1, a1, a2] ++ ([b2] ++ [d1, d2, d3, e1, e2, e3]) := rfl
          _ ~p [c1, c2, b1, a1, a2] ++ ([d1, d2, d3, e1, e2, e3] ++ [b2]) :=
              List.Perm.append_left _ List.perm_append_comm
          _ ~p [c1, c2, b1, a1, a2] ++ ([d1, d2, d3, e1, e3, e2] ++ [b2]) := by
              apply List.Perm.append_left; apply List.Perm.append_right
              apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
              exact List.Perm.swap ..
      calc sh ++ [(12 * k + 11, cApp), (12 * k + 12, cApp)] ++
            [(12 * k + 6 + 2, cLam), (12 * k + 6 + 17, cApp), (12 * k + 28, cDupPos ⟨1, [false], rfl⟩),
             (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
             (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
             (12 * k + 6 + 12, cLam), (12 * k + 6 + 13, cLam), (12 * k + 6 + 14, cEraNeg)] ++ rest
          = sh ++ ([(12 * k + 11, cApp), (12 * k + 12, cApp),
             (12 * k + 6 + 2, cLam), (12 * k + 6 + 17, cApp), (12 * k + 28, cDupPos ⟨1, [false], rfl⟩),
             (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
             (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
             (12 * k + 6 + 12, cLam), (12 * k + 6 + 13, cLam), (12 * k + 6 + 14, cEraNeg)] ++ rest) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
        _ ~p [(12 * k + 11, cApp), (12 * k + 12, cApp),
             (12 * k + 6 + 2, cLam), (12 * k + 6 + 17, cApp), (12 * k + 28, cDupPos ⟨1, [false], rfl⟩),
             (12 * k + 29, cDupNeg ⟨1, [false], rfl⟩),
             (12 * k + 6 + 8, cLam), (12 * k + 6 + 9, cLam), (12 * k + 6 + 10, cEraNeg),
             (12 * k + 6 + 12, cLam), (12 * k + 6 + 13, cLam), (12 * k + 6 + 14, cEraNeg)] ++ (sh ++ rest) :=
              perm_swap_prefix _ _ _
        _ ~p _ := List.Perm.append_right _ h12
    simpa only [sh, rest, List.append_assoc] using hGoal
  · -- Wires perm
    simp only [state1, p1ShellWires, p1LayersW, frontierWires, Nat.sub_zero, List.append_nil,
      fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte,
      beq_self_eq_true, b1LamAppRope, wChain, wTAcc,
      mapNet, block0Out, List.map_cons, List.map_nil, mapWire, mapEp, frameW,
      appP2, appP1, h0Base]
    have heq : (12 * k + 6 + 5 = 12 * k + 11) ∧ (12 * k + 6 + 6 = 12 * k + 12) ∧
        (12 * k + 26 + (102 - 100) = 12 * k + 28) ∧ (12 * k + 26 + (103 - 100) = 12 * k + 29) := by omega
    rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    let sh := initShellWires k
    let rest := pendingLayersW k x 0 k ++ lastBindWires k
    let w0 : Wire := { src := .port 3 0, dst := .port (bindApp 0) 2, rope := .id }
    let a1 : Wire := { src := .port 1 1, dst := .port (12 * k + 12) 0, rope := wP0 }
    let a2 : Wire := { src := .port (12 * k + 11) 0, dst := .port (12 * k + 12) 2, rope := .id }
    let b1 : Wire := { src := .port (bindApp 0) 1, dst := .port (12 * k + 6 + 2) 0, rope := x0p }
    let b2 : Wire := { src := .port (12 * k + 6 + 2) 1, dst := .port (12 * k + 6 + 17) 0, rope := x0p }
    let b3 : Wire := { src := .port (12 * k + 6 + 2) 2, dst := .port (12 * k + 11) 2, rope := x0p }
    let b4 : Wire := { src := .port (12 * k + 28) 0, dst := .port (12 * k + 6 + 17) 1, rope := .id }
    let b5 : Wire := { src := .port (12 * k + 29) 0, dst := .port (12 * k + 6 + 17) 2, rope := .id }
    let b6 : Wire := { src := .port (12 * k + 12) 1, dst := .port (12 * k + 29) 1, rope := wTInit }
    let b7 : Wire := { src := .port (12 * k + 11) 1, dst := .port (12 * k + 29) 2, rope := wTInit }
    let b8 : Wire := { src := .port (12 * k + 6 + 8) 0, dst := .port (12 * k + 28) 1, rope := wTInit }
    let b9 : Wire := { src := .port (12 * k + 6 + 12) 0, dst := .port (12 * k + 28) 2, rope := wTInit }
    let c1 : Wire := { src := .port (12 * k + 6 + 8) 1, dst := .port (12 * k + 6 + 9) 2, rope := x0p }
    let c2 : Wire := { src := .port (12 * k + 6 + 8) 2, dst := .port (12 * k + 6 + 9) 0, rope := .id }
    let c3 : Wire := { src := .port (12 * k + 6 + 9) 1, dst := .port (12 * k + 6 + 10) 0, rope := .id }
    let d1 : Wire := { src := .port (12 * k + 6 + 12) 1, dst := .port (12 * k + 6 + 14) 0, rope := .id }
    let d2 : Wire := { src := .port (12 * k + 6 + 12) 2, dst := .port (12 * k + 6 + 13) 0, rope := .id }
    let d3 : Wire := { src := .port (12 * k + 6 + 13) 1, dst := .port (12 * k + 6 + 13) 2, rope := .id }
    change (sh ++ [a1, a2] ++ ([w0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ++ [c1, c2, c3] ++ [d1, d2, d3]) ++
        pendingLayersW k x 0 k ++ lastBindWires k).Perm
        ([b9, b7, b8, b6, b4, b5, b3, a1, b1, b2, a2, c1, c2, c3, d1, d2, d3] ++ (w0 :: (sh ++ pendingLayersW k x 0 k ++ lastBindWires k)))
    have h17 : ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] : List Wire).Perm
        [b9, b7, b8, b6, b4, b5, b3, a1, b1, b2, a2, c1, c2, c3, d1, d2, d3] := by
      change ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9] ++ [c1, c2, c3, d1, d2, d3]).Perm
             ([b9, b7, b8, b6, b4, b5, b3, a1, b1, b2, a2] ++ [c1, c2, c3, d1, d2, d3])
      apply List.Perm.append_right [c1, c2, c3, d1, d2, d3]
      calc ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9] : List Wire)
          ~p [b9] ++ [a1, a2, b1, b2, b3, b4, b5, b6, b7, b8] := perm_middle_pull [a1, a2, b1, b2, b3, b4, b5, b6, b7, b8] [b9] []
        _ ~p b9 :: [b7] ++ [a1, a2, b1, b2, b3, b4, b5, b6, b8] :=
            List.Perm.cons _ (perm_middle_pull [a1, a2, b1, b2, b3, b4, b5, b6] [b7] [b8])
        _ ~p b9 :: b7 :: [b8] ++ [a1, a2, b1, b2, b3, b4, b5, b6] :=
            List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [a1, a2, b1, b2, b3, b4, b5, b6] [b8] []))
        _ ~p b9 :: b7 :: b8 :: [b6] ++ [a1, a2, b1, b2, b3, b4, b5] :=
            List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [a1, a2, b1, b2, b3, b4, b5] [b6] [])))
        _ ~p b9 :: b7 :: b8 :: b6 :: [b4, b5] ++ [a1, a2, b1, b2, b3] :=
            List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [a1, a2, b1, b2, b3] [b4, b5] []))))
        _ ~p b9 :: b7 :: b8 :: b6 :: b4 :: b5 :: [b3] ++ [a1, a2, b1, b2] :=
            List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
              (perm_middle_pull [a1, a2, b1, b2] [b3] []))))))
        _ ~p b9 :: b7 :: b8 :: b6 :: b4 :: b5 :: b3 :: a1 :: [b1, b2] ++ [a2] := by
            repeat apply List.Perm.cons
            exact perm_middle_pull [a2] [b1, b2] []
    calc sh ++ [a1, a2] ++ ([w0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ++ [c1, c2, c3] ++ [d1, d2, d3]) ++
          pendingLayersW k x 0 k ++ lastBindWires k
        = sh ++ ([a1, a2] ++ [w0] ++ ([b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ rest)) := by
          simp only [rest, List.cons_append, List.nil_append, List.append_assoc]
      _ ~p sh ++ ([w0] ++ ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ rest)) := by
          apply List.Perm.append_left
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using
            (perm_middle_pull [a1, a2] [w0] ([b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ rest))
      _ ~p [w0] ++ (sh ++ ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ rest)) :=
          perm_swap_prefix _ _ _
      _ ~p [w0] ++ ([a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ (sh ++ rest)) :=
          List.Perm.append_left _ (perm_swap_prefix _ _ _)
      _ ~p [a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, d1, d2, d3] ++ (w0 :: (sh ++ rest)) :=
          perm_swap_prefix _ _ _
      _ ~p [b9, b7, b8, b6, b4, b5, b3, a1, b1, b2, a2, c1, c2, c3, d1, d2, d3] ++ (w0 :: (sh ++ rest)) :=
          List.Perm.append_right _ h17
      _ = _ := by simp only [rest, List.append_assoc]

/-! ### Phase 1 Inductive Layer Step (`phase1_layer_step`: `27` steps, `dc = 2`, `state1 i →* state1 (i + 1)`) -/

def p1Tbl (k x i : Nat) : List (Nat × Nat) :=
  [ (0, fLamC k i), (1, fAppC k i), (2, fStar k x i), (3, fTail k i),
    (4, fT0_0 k x i), (5, fT0_1 k x i), (6, fT0_2 k x i),
    (7, fT1_0 k x i), (8, fT1_1 k x i), (9, fT1_2 k x i),
    (20, bindApp i), (21, bindLam i) ] ++
  (List.range 10).map (fun j => (22 + j, stepBase k i + j)) ++
  [ (90, 3), (91, bindApp (i + 1)),
    (92, if i = 0 then appP2 k else cNode k (i - 1)),
    (93, if i = 0 then appP1 k else pNode k (i - 1)) ] ++
  (if i = 0 then [] else [(94, qNode k (i - 1))])

/-- Helper: prove `Pairwise (p.1 ≠ q.1 ∧ p.2 ≠ q.2)` by separating key and value checks. -/
theorem pairwise_key_val_of {l : List (Nat × Nat)}
    (hk : (l.map Prod.fst).Pairwise (· ≠ ·))
    (hv : (l.map Prod.snd).Pairwise (· ≠ ·)) :
    l.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [List.map_cons, List.pairwise_cons] at hk hv
    simp only [List.pairwise_cons]
    refine ⟨fun y hy => ⟨hk.1 y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩), hv.1 y.2 (List.mem_map.mpr ⟨y, hy, rfl⟩)⟩,
            ih hk.2 hv.2⟩

private theorem p1Tbl_pairwise (k x i : Nat) (hk : k ≥ 2) (hi : i < k) :
    (p1Tbl k x i).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  have hbo : bitOff x i ≤ 1 := by
    unfold bitOff; split
    · omega
    · split <;> omega
  unfold p1Tbl
  have hA : ([ (0, fLamC k i), (1, fAppC k i), (2, fStar k x i), (3, fTail k i),
      (4, fT0_0 k x i), (5, fT0_1 k x i), (6, fT0_2 k x i),
      (7, fT1_0 k x i), (8, fT1_1 k x i), (9, fT1_2 k x i),
      (20, bindApp i), (21, bindLam i) ] : List (Nat × Nat)).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
    cases i with
    | zero =>
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
        fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
        ↓reduceIte, bindApp, bindLam, h0Base]
      repeat' constructor <;> omega
    | succ r =>
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
        fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bindApp, bindLam, stepBase, p1Base]
      repeat' constructor <;> omega
  have hB := pairwise_range_pairs 10 22 (stepBase k i)
  have hC : ([ (90, 3), (91, bindApp (i + 1)),
      (92, if i = 0 then appP2 k else cNode k (i - 1)),
      (93, if i = 0 then appP1 k else pNode k (i - 1)) ] ++
      (if i = 0 then [] else [(94, qNode k (i - 1))])).Pairwise (fun (p q : Nat × Nat) => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    cases i with
    | zero =>
      apply pairwise_key_val_of (by simp only [↓reduceIte, List.append_nil, List.map_cons, List.map_nil]; decide)
      simp only [↓reduceIte, List.append_nil, List.map_cons, List.map_nil, List.pairwise_cons,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
        implies_true, List.Pairwise.nil, and_true, bindApp, appP1, appP2]
      repeat' constructor <;> omega
    | succ r =>
      apply pairwise_key_val_of (by simp only [Nat.add_one_ne_zero, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
        bindApp, cNode, pNode, qNode, p1Base]
      repeat' constructor <;> omega
  rw [List.append_assoc]
  apply pairwise_append_of (pairwise_append_of hA hB ?_) hC ?_
  · intro p hp q hq
    rcases List.mem_map.mp hq with ⟨j, hj, rfl⟩
    simp only [List.mem_range] at hj
    cases i with
    | zero =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
          ↓reduceIte, bindApp, bindLam, stepBase, h0Base] <;> omega
    | succ r =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
          Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bindApp, bindLam, stepBase, p1Base] <;> omega
  · intro p hp q hq
    cases i with
    | zero =>
      simp only [↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases List.mem_append.mp hp with hpA | hpB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpA
        rcases hpA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hq with rfl | rfl | rfl | rfl <;>
          simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
            ↓reduceIte, bindApp, bindLam, h0Base, appP1, appP2] <;> omega
      · rcases List.mem_map.mp hpB with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        rcases hq with rfl | rfl | rfl | rfl <;>
          simp only [bindApp, stepBase, appP1, appP2] <;> omega
    | succ r =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases List.mem_append.mp hp with hpA | hpB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpA
        rcases hpA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
            Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bindApp, bindLam, stepBase,
            cNode, pNode, qNode, p1Base] <;> omega
      · rcases List.mem_map.mp hpB with ⟨j, hj, rfl⟩
        simp only [List.mem_range] at hj
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          simp only [bindApp, stepBase, cNode, pNode, qNode, p1Base] <;> omega

private theorem p1Tbl_bounds (k x i : Nat) (hk : k ≥ 2) (hi : i < k) :
    ∀ p ∈ p1Tbl k x i,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < p1Base k i ∨ p1Base k i + (150 - 100) ≤ p.2) := by
  have hbo : bitOff x i ≤ 1 := by
    unfold bitOff; split
    · omega
    · split <;> omega
  intro p hp
  cases i with
  | zero =>
    simp only [p1Tbl, ↓reduceIte, List.append_nil, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨j, hj, rfl⟩) | (rfl | rfl | rfl | rfl)) <;>
      simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
        ↓reduceIte, bindApp, bindLam, stepBase, h0Base, appP1, appP2, p1Base] <;> omega
  | succ r =>
    simp only [p1Tbl, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_append,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨j, hj, rfl⟩) | (rfl | rfl | rfl | rfl)) | rfl) <;>
      simp only [fLamC, fAppC, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        bindApp, bindLam, stepBase, p1Base, cNode, pNode, qNode] <;> omega

def p1ActiveSet (k x i u : Nat) : Prop :=
  u = bindApp i ∨ u = bindLam i ∨
  (stepBase k i ≤ u ∧ u < stepBase k i + 10) ∨
  u = fLamC k i ∨ u = fAppC k i ∨ u = fStar k x i ∨ u = fTail k i ∨
  u = fT0_0 k x i ∨ u = fT0_1 k x i ∨ u = fT0_2 k x i ∨
  u = fT1_0 k x i ∨ u = fT1_1 k x i ∨ u = fT1_2 k x i ∨
  (p1Base k i ≤ u ∧ u < p1Base k i + 46)

private theorem p1_frame_disj (k x i : Nat) (hk : k ≥ 2) (hi : i < k) :
    NetDisjointFrom (p1ActiveSet k x i)
      (p1ShellNodes k ++ p1LayersN k i ++ pendingLayersN k x (i + 1) (k - (i + 1)) ++ lastBindNodes k)
      (p1ShellWires k ++ p1LayersW k i ++ pendingLayersW k x (i + 1) (k - (i + 1)) ++ lastBindWires k) := by
  have hbo : bitOff x i ≤ 1 := by
    unfold bitOff; split
    · omega
    · split <;> omega
  have hSh : NetDisjointFrom (p1ActiveSet k x i) (p1ShellNodes k) (p1ShellWires k) := by
    have hnotS : ∀ u, (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = lamW k ∨ u = appQ k ∨ u = appP1 k ∨ u = appP2 k) → ¬ p1ActiveSet k x i u := by
      intro u hu hSu
      cases i with
      | zero =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte, h0Base, p1Base] at hSu
        simp only [lamW, appQ, appP1, appP2] at hu
        omega
      | succ r =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, p1Base] at hSu
        simp only [lamW, appQ, appP1, appP2] at hu
        omega
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [p1ShellNodes, initShellNodes, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnotS _ (by omega)
    · intro w hw
      simp only [p1ShellWires, initShellWires, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun u s h => by cases h <;> exact hnotS _ (by omega),
               fun u s h => by cases h <;> exact hnotS _ (by omega)⟩
  have hP1L : NetDisjointFrom (p1ActiveSet k x i) (p1LayersN k i) (p1LayersW k i) := by
    apply p1Layers_disjoint
    · intro r hr
      have hnotL : ∀ u, (u = cNode k r ∨ u = dNode k r ∨ u = pNode k r ∨ u = qNode k r) → ¬ p1ActiveSet k x i u := by
        intro u hu hSu
        cases i with
        | zero => omega
        | succ m =>
          simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
            fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, p1Base] at hSu
          simp only [cNode, dNode, pNode, qNode, p1Base] at hu
          omega
      exact ⟨hnotL _ (Or.inl rfl), hnotL _ (Or.inr (Or.inl rfl)),
             hnotL _ (Or.inr (Or.inr (Or.inl rfl))), hnotL _ (Or.inr (Or.inr (Or.inr rfl)))⟩
    · intro hpos
      cases i with
      | zero => omega
      | succ m =>
        refine ⟨?_, ?_⟩
        · intro hSu
          simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
            fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, p1Base, appP1] at hSu; omega
        · intro hSu
          simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
            fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, p1Base, appP2] at hSu; omega
  have hPend : NetDisjointFrom (p1ActiveSet k x i)
      (pendingLayersN k x (i + 1) (k - (i + 1))) (pendingLayersW k x (i + 1) (k - (i + 1))) := by
    apply pendingLayers_disjoint (by omega)
    · intro j hj1 hj2
      cases i with
      | zero =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte, h0Base, p1Base]
        omega
      | succ m =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, p1Base]
        omega
    · intro j u hj1 hj2 hu1 hu2
      cases i with
      | zero =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte, h0Base, p1Base] at *
        omega
      | succ m =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, p1Base] at *
        omega
  have hLast : NetDisjointFrom (p1ActiveSet k x i) (lastBindNodes k) (lastBindWires k) := by
    have hnotLB : ∀ u, (u = bindApp k ∨ u = bindLam k) → ¬ p1ActiveSet k x i u := by
      intro u hu hSu
      cases i with
      | zero =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, ↓reduceIte, h0Base, p1Base] at hSu
        simp only [bindApp, bindLam] at hu; omega
      | succ m =>
        simp only [p1ActiveSet, bindApp, bindLam, stepBase, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, p1Base] at hSu
        simp only [bindApp, bindLam] at hu; omega
    refine ⟨?_, ?_⟩
    · intro p hp; simp only [lastBindNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hnotLB _ (by omega)
    · intro w hw; simp only [lastBindWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact ⟨fun _ _ h => by cases h; exact hnotLB _ (by omega),
               fun _ _ h => by cases h; exact hnotLB _ (by omega)⟩
  exact netDisjointFrom_append (netDisjointFrom_append (netDisjointFrom_append hSh hP1L) hPend) hLast

private theorem perm14_p1_out {α : Type} (x1 x2 x3 x4 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : α) :
    ([x1, x2, x3, x4, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] : List α).Perm
     [y10, y7, x2, y4, x3, x4, y9, y8, y6, y5, y3, x1, y1, y2] := by
  calc [x1, x2, x3, x4, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10]
      ~p [y10] ++ [x1, x2, x3, x4, y1, y2, y3, y4, y5, y6, y7, y8, y9] :=
        perm_middle_pull [x1, x2, x3, x4, y1, y2, y3, y4, y5, y6, y7, y8, y9] [y10] []
    _ ~p y10 :: [y7] ++ [x1, x2, x3, x4, y1, y2, y3, y4, y5, y6, y8, y9] :=
        List.Perm.cons _ (perm_middle_pull [x1, x2, x3, x4, y1, y2, y3, y4, y5, y6] [y7] [y8, y9])
    _ ~p y10 :: y7 :: [x2] ++ [x1, x3, x4, y1, y2, y3, y4, y5, y6, y8, y9] :=
        List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [x1] [x2] [x3, x4, y1, y2, y3, y4, y5, y6, y8, y9]))
    _ ~p y10 :: y7 :: x2 :: [y4] ++ [x1, x3, x4, y1, y2, y3, y5, y6, y8, y9] :=
        List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [x1, x3, x4, y1, y2, y3] [y4] [y5, y6, y8, y9])))
    _ ~p y10 :: y7 :: x2 :: y4 :: [x3, x4] ++ [x1, y1, y2, y3, y5, y6, y8, y9] :=
        List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (perm_middle_pull [x1] [x3, x4] [y1, y2, y3, y5, y6, y8, y9]))))
    _ ~p y10 :: y7 :: x2 :: y4 :: x3 :: x4 :: [y9] ++ [x1, y1, y2, y3, y5, y6, y8] := by
        repeat apply List.Perm.cons
        exact perm_middle_pull [x1, y1, y2, y3, y5, y6, y8] [y9] []
    _ ~p y10 :: y7 :: x2 :: y4 :: x3 :: x4 :: y9 :: [y8] ++ [x1, y1, y2, y3, y5, y6] := by
        repeat apply List.Perm.cons
        exact perm_middle_pull [x1, y1, y2, y3, y5, y6] [y8] []
    _ ~p y10 :: y7 :: x2 :: y4 :: x3 :: x4 :: y9 :: y8 :: [y6] ++ [x1, y1, y2, y3, y5] := by
        repeat apply List.Perm.cons
        exact perm_middle_pull [x1, y1, y2, y3, y5] [y6] []
    _ ~p y10 :: y7 :: x2 :: y4 :: x3 :: x4 :: y9 :: y8 :: y6 :: [y5] ++ [x1, y1, y2, y3] := by
        repeat apply List.Perm.cons
        exact perm_middle_pull [x1, y1, y2, y3] [y5] []
    _ ~p y10 :: y7 :: x2 :: y4 :: x3 :: x4 :: y9 :: y8 :: y6 :: y5 :: [y3] ++ [x1, y1, y2] := by
        repeat apply List.Perm.cons
        exact perm_middle_pull [x1, y1, y2] [y3] []

private theorem perm22_p1_out {α : Type}
    (l1 l2 l3 l4 l5 l6 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 t01 t02 t03 t11 t12 t13 : α) :
    ([l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03, t11, t12, t13] : List α).Perm
     [t13, t11, t03, t01, l1, f6, l2, l3, l4, l5, f7, f8, f5, t12, f10, t02, f9, f4, l6, f2, f1, f3] := by
  have hstep : ∀ (xs : List α) (a : α) (ys : List α), (xs ++ a :: ys).Perm (a :: (xs ++ ys)) :=
    fun xs a ys => (perm_cons_pull a xs ys).symm
  calc [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03, t11, t12, t13]
      ~p t13 :: [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03, t11, t12] :=
        hstep [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03, t11, t12] t13 []
    _ ~p t13 :: t11 :: [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03, t12] :=
        List.Perm.cons _ (hstep [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t03] t11 [t12])
    _ ~p t13 :: t11 :: t03 :: [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02, t12] :=
        List.Perm.cons _ (List.Perm.cons _ (hstep [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t01, t02] t03 [t12]))
    _ ~p t13 :: t11 :: t03 :: t01 :: [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, t02, t12] := by
        repeat apply List.Perm.cons
        exact hstep [l1, l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] t01 [t02, t12]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: [l2, l3, l4, l5, l6, f1, f2, f3, f4, f5, f7, f8, f9, f10, t02, t12] := by
        repeat apply List.Perm.cons
        exact hstep [l2, l3, l4, l5, l6, f1, f2, f3, f4, f5] f6 [f7, f8, f9, f10, t02, t12]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: [l6, f1, f2, f3, f4, f5, f8, f9, f10, t02, t12] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4, f5] f7 [f8, f9, f10, t02, t12]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: [l6, f1, f2, f3, f4, f5, f9, f10, t02, t12] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4, f5] f8 [f9, f10, t02, t12]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: [l6, f1, f2, f3, f4, f9, f10, t02, t12] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4] f5 [f9, f10, t02, t12]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: [l6, f1, f2, f3, f4, f9, f10, t02] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4, f9, f10, t02] t12 []
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: f10 :: [l6, f1, f2, f3, f4, f9, t02] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4, f9] f10 [t02]
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: f10 :: t02 :: [l6, f1, f2, f3, f4, f9] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4, f9] t02 []
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: f10 :: t02 :: f9 :: [l6, f1, f2, f3, f4] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3, f4] f9 []
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: f10 :: t02 :: f9 :: f4 :: [l6, f1, f2, f3] := by
        repeat apply List.Perm.cons
        exact hstep [l6, f1, f2, f3] f4 []
    _ ~p t13 :: t11 :: t03 :: t01 :: l1 :: f6 :: l2 :: l3 :: l4 :: l5 :: f7 :: f8 :: f5 :: t12 :: f10 :: t02 :: f9 :: f4 :: l6 :: f2 :: [f1, f3] := by
        repeat apply List.Perm.cons
        exact List.Perm.swap ..

theorem phase1_layer_step (k x i : Nat) (hk : k ≥ 2) (hi : i < k)
    {N : S8S10Net} (hpermN : NetPerm (state1 k x i) N) :
    ∃ N', S8S10Steps N N' { uCommits := 27, dupComm := 2 } ∧
      NetPerm (state1 k x (i + 1)) N' := by
  let isF : Bool := (i == 0)
  let o : Nat := if natBit x i then 1 else 0
  let ivS := starDupPt i x
  let ivT := dupTailPt i
  let wC := wChain i
  let wLO := if i = 0 then x0p else .rev wB1
  let wS := if i = 0 then .id else wStarRev (i == 1) (natBit x (i - 1))
  let wT := if i = 0 then .id else wTailRev (i == 1)
  let wPP := wPrevSpine i
  let wPQ := wPP
  let wT0 := wTAcc i x
  let wT1 := wTAcc i x
  let f := lookupMap (p1Tbl k x i) (p1Base k i) (1000 * k + 1000)
  have hnd := p1Tbl_pairwise k x i hk hi
  have hbounds := p1Tbl_bounds k x i hk hi
  have hinj := lookupMap_inj (M := 150) hnd hbounds (by unfold p1Base; omega)
  have hf100 : ∀ u, 100 ≤ u → u < 150 → f u = p1Base k i + (u - 100) :=
    fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hf0 : f 0 = fLamC k i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf1 : f 1 = fAppC k i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf2 : f 2 = fStar k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf3 : f 3 = fTail k i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf4 : f 4 = fT0_0 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf5 : f 5 = fT0_1 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf6 : f 6 = fT0_2 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf7 : f 7 = fT1_0 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf8 : f 8 = fT1_1 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf9 : f 9 = fT1_2 k x i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf20 : f 20 = bindApp i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf21 : f 21 = bindLam i := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf_st : ∀ j < 10, f (22 + j) = stepBase k i + j := fun j hj =>
    lookupMap_mem hnd (by omega) (by
      unfold p1Tbl
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
  have hf90 : f 90 = 3 := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf91 : f 91 = bindApp (i + 1) := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf92 : f 92 = if i = 0 then appP2 k else cNode k (i - 1) := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf93 : f 93 = if i = 0 then appP1 k else pNode k (i - 1) := lookupMap_mem hnd (by omega) (by simp [p1Tbl])
  have hf94 : i ≠ 0 → f 94 = qNode k (i - 1) := fun hnz =>
    lookupMap_mem hnd (by omega) (by simp [p1Tbl, hnz])
  have hNS : RopeNorm wS := by
    dsimp only [wS]; split
    · trivial
    · exact ropeNorm_wStarRev _ _
  have hNT : RopeNorm wT := by
    dsimp only [wT]; split
    · trivial
    · exact ropeNorm_wTailRev _
  have hNT0 : RopeNorm wT0 := ropeNorm_wTAcc i x
  have hNPP : RopeNorm wPP := ropeNorm_wPrevSpine i
  have hNLO : RopeNorm wLO := by dsimp only [wLO]; split <;> trivial
  have hStar : evalRope wS ivS ≠ b1TargetPt isF := by
    cases i with
    | zero =>
      dsimp only [wS, ivS, isF, starDupPt, starDupSlot, starDupStk, b1TargetPt, pt20]
      simp [evalRope]
    | succ r =>
      have h1 : ((r + 1 == 0) : Bool) = false := rfl
      have h2 : evalRope (wStarRev (r + 1 == 1) (natBit x r)) (starDupPt (r + 1) x) = starDupPt (r + 2) x :=
        eval_wStarRev_starDupPt (r + 1) x (by omega)
      simpa only [wS, ivS, isF, h1, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, b1TargetPt, h2] using
        starDupPt_ne_pt30 (r + 2) x
  have hTail : evalRope (ropeRev wT) (b1TargetPt isF) ≠ ivT := by
    cases i with
    | zero =>
      dsimp only [wT, ivT, isF, dupTailPt, dupTailStk, b1TargetPt, pt20]
      simp [ropeRev, evalRope]
    | succ r =>
      have h1 : ((r + 1 == 0) : Bool) = false := rfl
      have h2 := eval_rev_wTailRev_pt30 (r + 1 == 1)
      simp only [wT, ivT, isF, h1, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte, b1TargetPt]
      rw [h2]
      cases (r + 1 == 1)
      · exact pt3010_ne_dupTailPt (r + 1)
      · exact pt2010_ne_dupTailPt (r + 1)
  have hb1Run := block1_run isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1 hNS hNT hNT0 hNT0 hNPP hNPP hNLO hStar hTail
  have hb1 : NetBounded 150 (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1) := by
    apply netBounded_of_check
    cases isF <;> cases natBit x i <;> rfl
  have hsb1 : ∀ pq ∈ block1Sched (natBit x i), pq.1 < 150 ∧ pq.2 < 150 := by
    cases natBit x i <;> decide
  have hschedS : ∀ pq ∈ block1Sched (natBit x i), p1ActiveSet k x i (f pq.1) ∧ p1ActiveSet k x i (f pq.2) := by
    have hInS : ∀ u, (u ≤ 9 ∨ u = 20 ∨ u = 21 ∨ (22 ≤ u ∧ u < 32) ∨ (100 ≤ u ∧ u < 146)) → p1ActiveSet k x i (f u) := by
      intro u hu
      rcases hu with h9 | rfl | rfl | ⟨h22, h32⟩ | ⟨h100, h146⟩
      · have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [p1ActiveSet, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
      · simp [p1ActiveSet, hf20]
      · simp [p1ActiveSet, hf21]
      · have h := hf_st (u - 22) (by omega)
        have heq : 22 + (u - 22) = u := by omega
        rw [heq] at h; rw [h]
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have h := hf100 u h100 (by omega)
        rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))))))))
    have hSchedIn : ∀ pq ∈ block1Sched (natBit x i),
        (pq.1 ≤ 9 ∨ pq.1 = 20 ∨ pq.1 = 21 ∨ (22 ≤ pq.1 ∧ pq.1 < 32) ∨ (100 ≤ pq.1 ∧ pq.1 < 146)) ∧
        (pq.2 ≤ 9 ∨ pq.2 = 20 ∨ pq.2 = 21 ∨ (22 ≤ pq.2 ∧ pq.2 < 32) ∨ (100 ≤ pq.2 ∧ pq.2 < 146)) := by
      cases natBit x i <;> decide
    intro pq hpq
    exact ⟨hInS _ (hSchedIn pq hpq).1, hInS _ (hSchedIn pq hpq).2⟩
  let frameN := p1ShellNodes k ++ p1LayersN k i ++ pendingLayersN k x (i + 1) (k - (i + 1)) ++ lastBindNodes k
  let frameW := p1ShellWires k ++ p1LayersW k i ++ pendingLayersW k x (i + 1) (k - (i + 1)) ++ lastBindWires k
  have hdisj : NetDisjointFrom (p1ActiveSet k x i) frameN frameW := p1_frame_disj k x i hk hi
  have hmapIn :
      (mapNet f (p1Base k i) (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).nodes =
        pendingLayerNodes k x i ++ frontierNodes k x i ∧
      (mapNet f (p1Base k i) (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).wires.Perm
        (pendingLayerWires k x i ++ frontierWires k x i) := by
    have hs0 := hf_st 0 (by omega); have hs1 := hf_st 1 (by omega); have hs2 := hf_st 2 (by omega)
    have hs3 := hf_st 3 (by omega); have hs4 := hf_st 4 (by omega); have hs5 := hf_st 5 (by omega)
    have hs6 := hf_st 6 (by omega); have hs7 := hf_st 7 (by omega); have hs8 := hf_st 8 (by omega)
    have hs9 := hf_st 9 (by omega)
    constructor
    · cases hb_val : natBit x i <;>
        simp [mapNet, block1In, pendingLayerNodes, stepAppNodes, frontierNodes, encTerm, stepLam,
          mergeFVs, lookupRemoveFV, hb_val, ivS, ivT,
          hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf20, hf21,
          hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
    · have hStepW : ((encTerm (.app (stepLam (natBit x i)) (.var 0)) (.port 91 1) 22).wires.map (mapWire f)) =
          stepAppWires (natBit x i) (.port (bindApp (i + 1)) 1) (stepBase k i) := by
        cases hb_val : natBit x i <;>
          simp [stepAppWires, encTerm, stepLam, mergeFVs, lookupRemoveFV, mapWire, mapEp,
            hf91, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
      have hFrontW :
          (([ { src := .port 90 0, dst := .port 20 2, rope := wC },
              { src := .port 20 0, dst := .port 21 0, rope := .id },
              { src := .port 21 1, dst := .port 22 1, rope := .id },
              { src := .port 21 2, dst := .port 91 2, rope := .id } ] : List Wire).map (mapWire f)) ++
          stepAppWires (natBit x i) (.port (bindApp (i + 1)) 1) (stepBase k i) ++
          (([ { src := .port 20 1, dst := .port 0 0, rope := x0p },
              { src := .port 0 1, dst := .port 1 0, rope := b1LamAppRope isF },
              { src := .port 0 2, dst := if isF then .port 92 2 else .port 92 1, rope := wLO },
              { src := .port 2 0, dst := .port 1 1, rope := wS },
              { src := .port 3 0, dst := .port 1 2, rope := wT },
              (if isF then { src := if isF then .port 93 1 else .port 93 2, dst := .port 3 1, rope := wPP }
              else { src := .port 3 1, dst := if isF then .port 93 1 else .port 93 2, rope := wPP }),
              (if isF then { src := if isF then .port 92 1 else .port 94 2, dst := .port 3 2, rope := wPQ }
              else { src := .port 3 2, dst := if isF then .port 92 1 else .port 94 2, rope := wPQ }),
              { src := .port 4 0, dst := .port 2 1, rope := wT0 },
              { src := .port 7 0, dst := .port 2 2, rope := wT1 } ] : List Wire).map (mapWire f)) ++
          ((if isF then
              [ { src := .port 4 1, dst := .port 5 2, rope := x0p },
                { src := .port 4 2, dst := .port 5 0, rope := .id },
                { src := .port 5 1, dst := .port 6 0, rope := .id } ]
            else
              [ { src := .port 5 2, dst := .port 4 1, rope := x0m },
                { src := .port 5 0, dst := .port 4 2, rope := .id },
                { src := .port 6 0, dst := .port 5 1, rope := .id } ] : List Wire).map (mapWire f)) ++
          ((if isF then
              [ { src := .port 7 1, dst := .port 9 0, rope := .id },
                { src := .port 7 2, dst := .port 8 0, rope := .id },
                { src := .port 8 1, dst := .port 8 2, rope := .id } ]
            else
              [ { src := .port 9 0, dst := .port 7 1, rope := .id },
                { src := .port 8 0, dst := .port 7 2, rope := .id },
                { src := .port 8 2, dst := .port 8 1, rope := .id } ] : List Wire).map (mapWire f)) =
          { src := .port 3 0, dst := .port (bindApp i) 2, rope := wChain i } ::
            (pendingLayerWires k x i ++ (frontierWires k x i).tail) := by
        cases i with
        | zero =>
          simp [isF, wC, wLO, wS, wT, wPP, wPQ, wPrevSpine, wT0, wT1, pendingLayerWires, frontierWires,
            mapWire, mapEp, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf20, hf21,
            hs0, hf90, hf91, hf92, hf93]
        | succ r =>
          have h94 := hf94 (Nat.succ_ne_zero r)
          have hF : ((r + 1 == 0) : Bool) = false := rfl
          simp [isF, hF, wC, wLO, wS, wT, wPP, wPQ, wT0, wT1, pendingLayerWires, frontierWires,
            mapWire, mapEp, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf20, hf21,
            hs0, hf90, hf91, hf92, hf93, h94]
      simp only [mapNet, block1In, List.map_append]
      rw [hStepW, hFrontW]
      have hhd : frontierWires k x i = { src := .port 3 0, dst := .port (bindApp i) 2, rope := wChain i } :: (frontierWires k x i).tail := rfl
      conv => rhs; rw [hhd]
      exact perm_cons_pull _ _ _
  have hsplitN : pendingLayersN k x i (k - i) = pendingLayerNodes k x i ++ pendingLayersN k x (i + 1) (k - (i + 1)) := by
    have heq : k - i = (k - (i + 1)) + 1 := by omega
    rw [heq]; rfl
  have hsplitW : pendingLayersW k x i (k - i) = pendingLayerWires k x i ++ pendingLayersW k x (i + 1) (k - (i + 1)) := by
    have heq : k - i = (k - (i + 1)) + 1 := by omega
    rw [heq]; rfl
  have hpermIn : NetPerm ⟨(mapNet f (p1Base k i) (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).nodes ++ frameN,
      (mapNet f (p1Base k i) (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).wires ++ frameW, p1Base k i⟩
      (state1 k x i) := by
    refine ⟨?_, ?_, rfl⟩
    · rw [hmapIn.1]
      simp only [state1, hsplitN, frameN]
      exact perm_four_in (pendingLayerNodes k x i) (frontierNodes k x i)
        (p1ShellNodes k ++ p1LayersN k i) (pendingLayersN k x (i + 1) (k - (i + 1))) (lastBindNodes k)
    · refine (List.Perm.append_right frameW hmapIn.2).trans ?_
      simp only [state1, hsplitW, frameW]
      exact perm_four_in (pendingLayerWires k x i) (frontierWires k x i)
        (p1ShellWires k ++ p1LayersW k i) (pendingLayersW k x (i + 1) (k - (i + 1))) (lastBindWires k)
  rcases exec_mapped_block (p1ActiveSet k x i) hinj hb1 hsb1 (by simp [block1Out]) hf100 hb1Run.2 hb1Run.1 hschedS hdisj (hpermIn.trans hpermN) with
    ⟨N', hsteps, hpermOut⟩
  refine ⟨N', hsteps, NetPerm.trans ?_ hpermOut⟩
  have hnidEq : p1Base k (i + 1) = p1Base k i + ((block1Out isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId -
      (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId) := by
    simp only [p1Base, block1Out, block1In]; omega
  have hjaS : evalRope wS ivS = starDupPt (i + 1) x := by
    cases i with
    | zero => rfl
    | succ r => exact eval_wStarRev_starDupPt (r + 1) x (by omega)
  have hjbT : evalRope wT ivT = dupTailPt (i + 1) := by
    cases i with
    | zero => rfl
    | succ r => exact eval_wTailRev_dupTailPt (r + 1) (by omega)
  have hjaT : evalRope (ropeRev wT) (b1TargetPt isF) = ivP i := by
    cases i with
    | zero => rfl
    | succ r =>
      have hF : ((r + 1 == 0) : Bool) = false := rfl
      have hrev := eval_rev_wTailRev_pt30 (r + 1 == 1)
      simp only [wT, isF, hF, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte, b1TargetPt, hrev, ivP]
      cases r <;> rfl
  have hwTAccNext : ropeCat wT0 wS = wTAcc (i + 1) x := by
    cases i with
    | zero => rfl
    | succ r =>
      have hEq : ((r + 1 == 1) : Bool) = (r == 0) := by cases r <;> rfl
      simp only [wT0, wS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hEq, wTAcc]
  have hwTailRevEq : ropeRev wT = wPrevSpine (i + 1) := by
    cases i with
    | zero => rfl
    | succ r =>
      have hEq : ((r + 1 == 1) : Bool) = (r + 2 == 2) := by cases r <;> rfl
      simp only [wT, wPrevSpine, Nat.add_one_ne_zero, ↓reduceIte, hEq]
      split
      · omega
      · rfl
  have ho : o ≤ 1 := by dsimp only [o]; split <;> omega
  have hs2 := hf_st 2 (by omega); have hs7 := hf_st 7 (by omega)
  have h103 : f 103 = p1Base k i + 3 := by have := hf100 103 (by omega) (by omega); omega
  have h110 : f (110 + if natBit x i = true then 1 else 0) = p1Base k i + 10 + o := by
    have := hf100 (110 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h112 : f (112 + if natBit x i = true then 1 else 0) = p1Base k i + 12 + o := by
    have := hf100 (112 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h116 : f (116 + if natBit x i = true then 1 else 0) = p1Base k i + 16 + o := by
    have := hf100 (116 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h120 : f (120 + if natBit x i = true then 1 else 0) = p1Base k i + 20 + o := by
    have := hf100 (120 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h124 : f (124 + if natBit x i = true then 1 else 0) = p1Base k i + 24 + o := by
    have := hf100 (124 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h128 : f 128 = p1Base k i + 28 := by have := hf100 128 (by omega) (by omega); omega
  have h129 : f 129 = p1Base k i + 29 := by have := hf100 129 (by omega) (by omega); omega
  have h130 : f 130 = p1Base k i + 30 := by have := hf100 130 (by omega) (by omega); omega
  have h131 : f 131 = p1Base k i + 31 := by have := hf100 131 (by omega) (by omega); omega
  have h138 : f (138 + if natBit x i = true then 1 else 0) = p1Base k i + 38 + o := by
    have := hf100 (138 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have h142 : f (142 + if natBit x i = true then 1 else 0) = p1Base k i + 42 + o := by
    have := hf100 (142 + o) (by omega) (by omega); dsimp only [o] at this ⊢; omega
  have hboNext : bitOff x (i + 1) = o := by
    simp only [bitOff, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, o]
  refine ⟨?_, ?_, hnidEq⟩
  · -- Output nodes perm: `p1LayerNodes k i ++ frontierNodes k x (i + 1)` matches `mapNet f _ block1Out`!
    have hOutN : (p1LayerNodes k i ++ frontierNodes k x (i + 1)).Perm
        (mapNet f (p1Base k i + ((block1Out isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId -
          (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId))
          (block1Out isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).nodes := by
      simp only [p1LayerNodes, frontierNodes, mapNet, block1Out, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append,
        cNode, dNode, pNode, qNode, ivD, fLamC, fAppC, fStar, fTail,
        fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, hboNext, hjaS, hjbT, hjaT,
        hs2, hs7, h103, h110, h112, h116, h120, h124, h128, h129, h130, h131, h138, h142]
      exact perm14_p1_out ..
    simp only [state1, p1LayersN, frameN]
    let A := p1ShellNodes k ++ p1LayersN k i
    let B := pendingLayersN k x (i + 1) (k - (i + 1)) ++ lastBindNodes k
    have hStep : (A ++ p1LayerNodes k i ++ frontierNodes k x (i + 1) ++ B).Perm
        ((p1LayerNodes k i ++ frontierNodes k x (i + 1)) ++ (A ++ B)) := by
      calc A ++ p1LayerNodes k i ++ frontierNodes k x (i + 1) ++ B
          = A ++ ((p1LayerNodes k i ++ frontierNodes k x (i + 1)) ++ B) := by simp only [List.append_assoc]
        _ ~p (p1LayerNodes k i ++ frontierNodes k x (i + 1)) ++ (A ++ B) := perm_swap_prefix _ _ _
    simpa only [A, B, List.append_assoc] using hStep.trans (List.Perm.append_right _ hOutN)
  · -- Output wires perm: `p1LayerWires k i ++ frontierWires k x (i + 1)` matches `mapNet f _ block1Out`!
    have hOutW : (p1LayerWires k i ++ frontierWires k x (i + 1)).Perm
        (mapNet f (p1Base k i + ((block1Out isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId -
          (block1In isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1).nextId))
          (block1Out isF (natBit x i) ivS ivT wC wLO wS wT wPP wPQ wT0 wT1)).wires := by
      have hwT0_eq : ropeCat wT0 wS = wTAcc (i + 1) x := hwTAccNext
      have hwT1_eq : ropeCat wT1 wS = wTAcc (i + 1) x := hwTAccNext
      cases i with
      | zero =>
        simp only [p1LayerWires, frontierWires, mapNet, block1Out, List.map_cons, List.map_nil,
          mapWire, mapEp, isF, wC, wLO, wPP, wPQ, wChain, b1LamAppRope,
          cNode, dNode, pNode, qNode, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, beq_self_eq_true, hboNext, hwT0_eq, hwT1_eq, hwTailRevEq,
          hs2, hs7, h103, h110, h112, h116, h120, h124, h128, h129, h130, h131, h138, h142,
          hf90, hf91, hf92, hf93]
        have hEq1 : ((1 == 0) : Bool) = false := rfl
        simp only [hEq1, Bool.false_eq_true, ↓reduceIte, wPrevSpine,
          List.cons_append, List.nil_append]
        exact perm22_p1_out ..
      | succ r =>
        have h94 := hf94 (Nat.succ_ne_zero r)
        have hF0 : ((r + 1 == 0) : Bool) = false := rfl
        have hF1 : ((r + 2 == 0) : Bool) = false := rfl
        have hF2 : ((r + 2 == 1) : Bool) = false := rfl
        simp only [p1LayerWires, frontierWires, mapNet, block1Out, List.map_cons, List.map_nil,
          mapWire, mapEp, isF, wC, wLO, wPP, wPQ, wChain, b1LamAppRope,
          cNode, dNode, pNode, qNode, fLamC, fAppC, fStar, fTail,
          fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, hF0, hF1, hF2, Bool.false_eq_true, hboNext, hwT0_eq, hwT1_eq, hwTailRevEq,
          hs2, hs7, h103, h110, h112, h116, h120, h124, h128, h129, h130, h131, h138, h142,
          hf90, hf91, hf92, hf93, h94, List.cons_append, List.nil_append]
        exact perm22_p1_out ..
    simp only [state1, p1LayersW, frameW]
    let A := p1ShellWires k ++ p1LayersW k i
    let B := pendingLayersW k x (i + 1) (k - (i + 1)) ++ lastBindWires k
    have hStep : (A ++ p1LayerWires k i ++ frontierWires k x (i + 1) ++ B).Perm
        ((p1LayerWires k i ++ frontierWires k x (i + 1)) ++ (A ++ B)) := by
      calc A ++ p1LayerWires k i ++ frontierWires k x (i + 1) ++ B
          = A ++ ((p1LayerWires k i ++ frontierWires k x (i + 1)) ++ B) := by simp only [List.append_assoc]
        _ ~p (p1LayerWires k i ++ frontierWires k x (i + 1)) ++ (A ++ B) := perm_swap_prefix _ _ _
    simpa only [A, B, List.append_assoc] using hStep.trans (List.Perm.append_right _ hOutW)

/-- **Phase 1 Full Inductive Reduction (`phase1_steps` `[机证]`):**
    For ALL `k ≥ 2`, ALL `x`, and ALL `i ≤ k`:
    starting from ANY `N0` with `NetPerm (state1 k x 0) N0`,
    `N0 →* Ni` in exact `27 * i` native steps and `2 * i` `dupComm` with `NetPerm (state1 k x i) Ni`! -/
theorem phase1_steps (k x : Nat) (hk : k ≥ 2) {N0 : S8S10Net} (h0 : NetPerm (state1 k x 0) N0) :
    ∀ i, i ≤ k →
      ∃ N, S8S10Steps N0 N { uCommits := 27 * i, dupComm := 2 * i } ∧
        NetPerm (state1 k x i) N := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨N0, .refl _, h0⟩
  | succ i ih =>
    intro hi
    rcases ih (by omega) with ⟨Ni, hstepsI, hpermI⟩
    rcases phase1_layer_step k x i hk (by omega) hpermI with ⟨Nnext, hstepsL, hpermL⟩
    have htr : S8S10Steps N0 Nnext
        { uCommits := 27 * i + 27, dupComm := 2 * i + 2 } :=
      hstepsI.trans hstepsL
    have heq : ({ uCommits := 27 * i + 27, dupComm := 2 * i + 2 } : TraceStats) =
        { uCommits := 27 * (i + 1), dupComm := 2 * (i + 1) } := by
      congr 1 <;> omega
    rw [heq] at htr
    exact ⟨Nnext, htr, hpermL⟩

/-! ### Phase 2 (`phase2_steps`: `3` steps, `dc = 0`, `state1 k x k →* state2 k x`) -/

/-- Phase-1 layer `r` split into its 3 internal core wires and 3 incoming link wires. -/
def p1LayerCoreWires (k r : Nat) : List Wire :=
  [ { src := .port (dNode k r) 0, dst := .port (cNode k r) 2, rope := wTailOut (r == 0) },
    { src := .port (dNode k r) 1, dst := .port (pNode k r) 1, rope := wPrevSpine (r + 1) },
    { src := .port (dNode k r) 2, dst := .port (qNode k r) 1, rope := wPrevSpine (r + 1) } ]

def p1LayerLinkWires (k r : Nat) : List Wire :=
  let epLamOut : Endpoint := if r = 0 then .port (appP2 k) 2 else .port (cNode k (r - 1)) 1
  let epPrevP  : Endpoint := if r = 0 then .port (appP1 k) 1 else .port (pNode k (r - 1)) 2
  let epPrevQ  : Endpoint := if r = 0 then .port (appP2 k) 1 else .port (qNode k (r - 1)) 2
  let wLamOutR : Rope := if r = 0 then x0p else .rev wB1
  let wPrevR   : Rope := if r = 0 then ropeRev wTInit else wPrevSpine r
  [ { src := .port (pNode k r) 0, dst := epPrevP, rope := wPrevR },
    { src := .port (qNode k r) 0, dst := epPrevQ, rope := wPrevR },
    { src := .port (cNode k r) 0, dst := epLamOut, rope := wLamOutR } ]

theorem p1LayerWires_perm_core_link (k r : Nat) :
    (p1LayerWires k r).Perm (p1LayerCoreWires k r ++ p1LayerLinkWires k r) := by
  simp only [p1LayerWires, p1LayerCoreWires, p1LayerLinkWires, List.cons_append, List.nil_append]
  let a1 : Wire := { src := .port (dNode k r) 0, dst := .port (cNode k r) 2, rope := wTailOut (r == 0) }
  let b1 : Wire := { src := .port (pNode k r) 0, dst := if r = 0 then .port (appP1 k) 1 else .port (pNode k (r - 1)) 2,
                     rope := if r = 0 then ropeRev wTInit else wPrevSpine r }
  let b2 : Wire := { src := .port (qNode k r) 0, dst := if r = 0 then .port (appP2 k) 1 else .port (qNode k (r - 1)) 2,
                     rope := if r = 0 then ropeRev wTInit else wPrevSpine r }
  let a2 : Wire := { src := .port (dNode k r) 1, dst := .port (pNode k r) 1, rope := wPrevSpine (r + 1) }
  let a3 : Wire := { src := .port (dNode k r) 2, dst := .port (qNode k r) 1, rope := wPrevSpine (r + 1) }
  let b3 : Wire := { src := .port (cNode k r) 0, dst := if r = 0 then .port (appP2 k) 2 else .port (cNode k (r - 1)) 1,
                     rope := if r = 0 then x0p else .rev wB1 }
  change [a1, b1, b2, a2, a3, b3].Perm [a1, a2, a3, b1, b2, b3]
  apply List.Perm.cons
  exact perm_middle_pull [b1, b2] [a2, a3] [b3]

/-- Suffix range `[lo, lo + rem)` of Phase-1 backbone layers (used during Phase 3b). -/
def p1LayersRangeN (k : Nat) : Nat → Nat → List (Nat × Cell)
  | _, 0 => []
  | lo, rem + 1 => p1LayerNodes k lo ++ p1LayersRangeN k (lo + 1) rem

def p1LayersCoreRangeW (k : Nat) : Nat → Nat → List Wire
  | _, 0 => []
  | lo, rem + 1 => p1LayerCoreWires k lo ++ p1LayersCoreRangeW k (lo + 1) rem

def p1LayersLinkRangeW (k : Nat) : Nat → Nat → List Wire
  | _, 0 => []
  | lo, rem + 1 => p1LayerLinkWires k lo ++ p1LayersLinkRangeW k (lo + 1) rem

theorem p1LayersN_append_one (k lo rem : Nat) :
    p1LayersRangeN k lo (rem + 1) = p1LayersRangeN k lo rem ++ p1LayerNodes k (lo + rem) := by
  induction rem generalizing lo with
  | zero => simp [p1LayersRangeN]
  | succ rem ih =>
    show p1LayerNodes k lo ++ p1LayersRangeN k (lo + 1) (rem + 1) =
         (p1LayerNodes k lo ++ p1LayersRangeN k (lo + 1) rem) ++ p1LayerNodes k (lo + (rem + 1))
    rw [ih (lo + 1), List.append_assoc, show lo + 1 + rem = lo + (rem + 1) by omega]

theorem p1LayersN_eq_range (k n : Nat) : p1LayersN k n = p1LayersRangeN k 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p1LayersN, ih, p1LayersN_append_one, Nat.zero_add]

theorem p1LayersCoreRangeW_append_one (k lo rem : Nat) :
    p1LayersCoreRangeW k lo (rem + 1) = p1LayersCoreRangeW k lo rem ++ p1LayerCoreWires k (lo + rem) := by
  induction rem generalizing lo with
  | zero => simp [p1LayersCoreRangeW]
  | succ rem ih =>
    show p1LayerCoreWires k lo ++ p1LayersCoreRangeW k (lo + 1) (rem + 1) =
         (p1LayerCoreWires k lo ++ p1LayersCoreRangeW k (lo + 1) rem) ++ p1LayerCoreWires k (lo + (rem + 1))
    rw [ih (lo + 1), List.append_assoc, show lo + 1 + rem = lo + (rem + 1) by omega]

theorem p1LayersLinkRangeW_append_one (k lo rem : Nat) :
    p1LayersLinkRangeW k lo (rem + 1) = p1LayersLinkRangeW k lo rem ++ p1LayerLinkWires k (lo + rem) := by
  induction rem generalizing lo with
  | zero => simp [p1LayersLinkRangeW]
  | succ rem ih =>
    show p1LayerLinkWires k lo ++ p1LayersLinkRangeW k (lo + 1) (rem + 1) =
         (p1LayerLinkWires k lo ++ p1LayersLinkRangeW k (lo + 1) rem) ++ p1LayerLinkWires k (lo + (rem + 1))
    rw [ih (lo + 1), List.append_assoc, show lo + 1 + rem = lo + (rem + 1) by omega]

theorem p1LayersW_perm_core_link (k n : Nat) :
    (p1LayersW k n).Perm (p1LayersCoreRangeW k 0 n ++ p1LayersLinkRangeW k 0 n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [p1LayersW, p1LayersCoreRangeW_append_one, p1LayersLinkRangeW_append_one, Nat.zero_add]
    have h1 := List.Perm.append ih (p1LayerWires_perm_core_link k n)
    refine h1.trans ?_
    let c1 := p1LayersCoreRangeW k 0 n
    let l1 := p1LayersLinkRangeW k 0 n
    let c2 := p1LayerCoreWires k n
    let l2 := p1LayerLinkWires k n
    change ((c1 ++ l1) ++ (c2 ++ l2)).Perm ((c1 ++ c2) ++ (l1 ++ l2))
    calc (c1 ++ l1) ++ (c2 ++ l2)
        = c1 ++ (l1 ++ (c2 ++ l2)) := by simp only [List.append_assoc]
      _ ~p c1 ++ (c2 ++ (l1 ++ l2)) := List.Perm.append_left _ (perm_swap_prefix _ _ _)
      _ = (c1 ++ c2) ++ (l1 ++ l2) := by simp only [List.append_assoc]

/-- Exact state after Phase 2 (`nextId = 58 * k + 30`), ready for `Block 3a`. -/
def p2ShellNodes (k x : Nat) : List (Nat × Cell) :=
  [ (0, cNfrcNeg), (1, cLam), (2, cLam), (appQ k, cApp),
    (appP1 k, cApp), (appP2 k, cApp), (fStar k x k, cDupPos (starDupPt k x)),
    (fT0_0 k x k, cLam), (fT0_1 k x k, cLam), (fT0_2 k x k, cEraNeg),
    (fT1_0 k x k, cLam), (fT1_1 k x k, cLam), (fT1_2 k x k, cEraNeg) ]

def p2ShellWires (k x : Nat) : List Wire :=
  [ { src := .root, dst := .port 0 1, rope := .id },
    { src := .port 0 0, dst := .port 1 0, rope := .id },
    { src := .port 1 1, dst := .port (appP1 k) 0, rope := wP0 },
    { src := .port 1 2, dst := .port 2 0, rope := .id },
    { src := .port 2 1, dst := .port (appQ k) 0, rope := x0p },
    { src := .port 2 2, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) },
    { src := .port (pNode k 0) 0, dst := .port (appP1 k) 1, rope := ropeRev wTInit },
    { src := .port (appP2 k) 0, dst := .port (appP1 k) 2, rope := .id },
    { src := .port (qNode k 0) 0, dst := .port (appP2 k) 1, rope := ropeRev wTInit },
    { src := .port (cNode k 0) 0, dst := .port (appP2 k) 2, rope := x0p },
    { src := .port (fStar k x k) 0, dst := .port (appQ k) 1,
      rope := w2AppQArg (wChain k) (wStarRev false (natBit x (k - 1))) },
    { src := .port (fTail k k) 0, dst := .port (appQ k) 2,
      rope := w2AppQArg (wChain k) (wTailRev false) },
    { src := .port (fT0_0 k x k) 0, dst := .port (fStar k x k) 1, rope := wTAcc k x },
    { src := .port (fT1_0 k x k) 0, dst := .port (fStar k x k) 2, rope := wTAcc k x },
    { src := .port (fT0_1 k x k) 2, dst := .port (fT0_0 k x k) 1, rope := x0m },
    { src := .port (fT0_1 k x k) 0, dst := .port (fT0_0 k x k) 2, rope := .id },
    { src := .port (fT0_2 k x k) 0, dst := .port (fT0_1 k x k) 1, rope := .id },
    { src := .port (fT1_2 k x k) 0, dst := .port (fT1_0 k x k) 1, rope := .id },
    { src := .port (fT1_1 k x k) 0, dst := .port (fT1_0 k x k) 2, rope := .id },
    { src := .port (fT1_1 k x k) 2, dst := .port (fT1_1 k x k) 1, rope := .id } ]

def p2TailWires (k : Nat) : List Wire :=
  [ { src := .port (fTail k k) 1, dst := .port (pNode k (k - 1)) 2, rope := wPrevSpine k },
    { src := .port (fTail k k) 2, dst := .port (qNode k (k - 1)) 2, rope := wPrevSpine k } ]

def state2 (k x : Nat) : S8S10Net :=
  { nodes := p2ShellNodes k x ++ [(fTail k k, cDupNeg (dupTailPt k))] ++ p1LayersRangeN k 0 k,
    wires := p2ShellWires k x ++ p2TailWires k ++ p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1),
    nextId := 58 * k + 30 }

def p2Tbl (k x : Nat) : List (Nat × Nat) :=
  [ (0, 3), (1, bindApp k), (2, bindLam k), (3, lamW k), (4, appQ k),
    (5, fLamC k k), (6, fAppC k k),
    (90, 2), (91, cNode k (k - 1)), (92, fStar k x k), (93, fTail k k) ]

theorem phase2_steps (k x : Nat) (hk : k ≥ 2) {Nk : S8S10Net} (hpermK : NetPerm (state1 k x k) Nk) :
    ∃ N2, S8S10Steps Nk N2 { uCommits := 3, dupComm := 0 } ∧ NetPerm (state2 k x) N2 := by
  have hk0 : k ≠ 0 := by omega
  have hbo : bitOff x k ≤ 1 := by unfold bitOff; split <;> (try split) <;> omega
  let f := lookupMap (p2Tbl k x) (58 * k + 30) (1000 * k + 1000)
  have hnd : (p2Tbl k x).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    unfold p2Tbl
    apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
      fLamC, fAppC, fStar, fTail, hk0, ↓reduceIte, bindApp, bindLam, lamW, appQ, stepBase, cNode, p1Base]
    repeat' constructor <;> omega
  have hbounds : ∀ p ∈ p2Tbl k x,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < 58 * k + 30 ∨ 58 * k + 30 + (110 - 100) ≤ p.2) := by
    intro p hp
    simp only [p2Tbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fLamC, fAppC, fStar, fTail, hk0, ↓reduceIte, bindApp, bindLam, lamW, appQ, stepBase, cNode, p1Base] <;> omega
  have hinj := lookupMap_inj (M := 110) hnd hbounds (by omega)
  have hf100 : ∀ u, 100 ≤ u → u < 110 → f u = 58 * k + 30 + (u - 100) := fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hf0 : f 0 = 3 := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf1 : f 1 = bindApp k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf2 : f 2 = bindLam k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf3 : f 3 = lamW k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf4 : f 4 = appQ k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf5 : f 5 = fLamC k k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf6 : f 6 = fAppC k k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf90 : f 90 = 2 := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf91 : f 91 = cNode k (k - 1) := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf92 : f 92 = fStar k x k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  have hf93 : f 93 = fTail k k := lookupMap_mem hnd (by omega) (by simp [p2Tbl])
  let wC := wChain k
  let wLO : Rope := .rev wB1
  let wS := wStarRev false (natBit x (k - 1))
  let wT := wTailRev false
  have hb2Run := block2_run wC wLO wS wT (eval_w2Step1_slot_zero k) (eval_w2Step2_slot_ne_zero k)
  have hb2 : NetBounded 110 (block2In wC wLO wS wT) := netBounded_of_check rfl
  have hsb2 : ∀ pq ∈ block2Sched, pq.1 < 110 ∧ pq.2 < 110 := by decide
  let S : Nat → Prop := fun u => u = 3 ∨ u = bindApp k ∨ u = bindLam k ∨ u = lamW k ∨ u = fLamC k k ∨ u = fAppC k k
  have hschedS : ∀ pq ∈ block2Sched, S (f pq.1) ∧ S (f pq.2) := by
    intro pq hpq
    simp only [block2Sched, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl <;> simp [S, hf0, hf1, hf2, hf3, hf5, hf6]
  let frameN : List (Nat × Cell) :=
    [ (0, cNfrcNeg), (1, cLam), (2, cLam), (appP2 k, cApp), (appP1 k, cApp),
      (fStar k x k, cDupPos (starDupPt k x)), (fTail k k, cDupNeg (dupTailPt k)),
      (fT0_0 k x k, cLam), (fT0_1 k x k, cLam), (fT0_2 k x k, cEraNeg),
      (fT1_0 k x k, cLam), (fT1_1 k x k, cLam), (fT1_2 k x k, cEraNeg) ] ++ p1LayersN k k
  let frameW : List Wire :=
    [ { src := .root, dst := .port 0 1, rope := .id },
      { src := .port 0 0, dst := .port 1 0, rope := .id },
      { src := .port 1 2, dst := .port 2 0, rope := .id },
      { src := .port 1 1, dst := .port (appP1 k) 0, rope := wP0 },
      { src := .port (appP2 k) 0, dst := .port (appP1 k) 2, rope := .id },
      { src := .port (fTail k k) 1, dst := .port (pNode k (k - 1)) 2, rope := wPrevSpine k },
      { src := .port (fTail k k) 2, dst := .port (qNode k (k - 1)) 2, rope := wPrevSpine k },
      { src := .port (fT0_0 k x k) 0, dst := .port (fStar k x k) 1, rope := wTAcc k x },
      { src := .port (fT1_0 k x k) 0, dst := .port (fStar k x k) 2, rope := wTAcc k x },
      { src := .port (fT0_1 k x k) 2, dst := .port (fT0_0 k x k) 1, rope := x0m },
      { src := .port (fT0_1 k x k) 0, dst := .port (fT0_0 k x k) 2, rope := .id },
      { src := .port (fT0_2 k x k) 0, dst := .port (fT0_1 k x k) 1, rope := .id },
      { src := .port (fT1_2 k x k) 0, dst := .port (fT1_0 k x k) 1, rope := .id },
      { src := .port (fT1_1 k x k) 0, dst := .port (fT1_0 k x k) 2, rope := .id },
      { src := .port (fT1_1 k x k) 2, dst := .port (fT1_1 k x k) 1, rope := .id } ] ++ p1LayersW k k
  have hnotS_layer : ∀ r < k, ¬ S (cNode k r) ∧ ¬ S (dNode k r) ∧ ¬ S (pNode k r) ∧ ¬ S (qNode k r) := by
    intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro hSu; simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase,
        cNode, dNode, pNode, qNode, p1Base] at hSu; omega)
  have hdisj : NetDisjointFrom S frameN frameW := by
    have hP1 : NetDisjointFrom S (p1LayersN k k) (p1LayersW k k) :=
      p1Layers_disjoint hnotS_layer
        (fun _ => ⟨fun hSu => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, appP1] at hSu; omega,
                   fun hSu => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, appP2] at hSu; omega⟩)
    have hHead : NetDisjointFrom S
        [ (0, cNfrcNeg), (1, cLam), (2, cLam), (appP2 k, cApp), (appP1 k, cApp),
          (fStar k x k, cDupPos (starDupPt k x)), (fTail k k, cDupNeg (dupTailPt k)),
          (fT0_0 k x k, cLam), (fT0_1 k x k, cLam), (fT0_2 k x k, cEraNeg),
          (fT1_0 k x k, cLam), (fT1_1 k x k, cLam), (fT1_2 k x k, cEraNeg) ]
        [ { src := .root, dst := .port 0 1, rope := .id },
          { src := .port 0 0, dst := .port 1 0, rope := .id },
          { src := .port 1 2, dst := .port 2 0, rope := .id },
          { src := .port 1 1, dst := .port (appP1 k) 0, rope := wP0 },
          { src := .port (appP2 k) 0, dst := .port (appP1 k) 2, rope := .id },
          { src := .port (fTail k k) 1, dst := .port (pNode k (k - 1)) 2, rope := wPrevSpine k },
          { src := .port (fTail k k) 2, dst := .port (qNode k (k - 1)) 2, rope := wPrevSpine k },
          { src := .port (fT0_0 k x k) 0, dst := .port (fStar k x k) 1, rope := wTAcc k x },
          { src := .port (fT1_0 k x k) 0, dst := .port (fStar k x k) 2, rope := wTAcc k x },
          { src := .port (fT0_1 k x k) 2, dst := .port (fT0_0 k x k) 1, rope := x0m },
          { src := .port (fT0_1 k x k) 0, dst := .port (fT0_0 k x k) 2, rope := .id },
          { src := .port (fT0_2 k x k) 0, dst := .port (fT0_1 k x k) 1, rope := .id },
          { src := .port (fT1_2 k x k) 0, dst := .port (fT1_0 k x k) 1, rope := .id },
          { src := .port (fT1_1 k x k) 0, dst := .port (fT1_0 k x k) 2, rope := .id },
          { src := .port (fT1_1 k x k) 2, dst := .port (fT1_1 k x k) 1, rope := .id } ] := by
      have hS0 : ¬ S 0 := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase] at h; omega
      have hS1 : ¬ S 1 := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase] at h; omega
      have hS2 : ¬ S 2 := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase] at h; omega
      have hSP1 : ¬ S (appP1 k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, appP1] at h; omega
      have hSP2 : ¬ S (appP2 k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, appP2] at h; omega
      have hSSt : ¬ S (fStar k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fStar, p1Base] at h; omega
      have hSTl : ¬ S (fTail k k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fTail, p1Base] at h; omega
      have hS00 : ¬ S (fT0_0 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT0_0, p1Base] at h; omega
      have hS01 : ¬ S (fT0_1 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT0_1, p1Base] at h; omega
      have hS02 : ¬ S (fT0_2 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT0_2, p1Base] at h; omega
      have hS10 : ¬ S (fT1_0 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT1_0, p1Base] at h; omega
      have hS11 : ¬ S (fT1_1 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT1_1, p1Base] at h; omega
      have hS12 : ¬ S (fT1_2 k x k) := fun h => by simp only [S, fLamC, fAppC, hk0, ↓reduceIte, bindApp, bindLam, lamW, stepBase, fT1_2, p1Base] at h; omega
      have hSPk := (hnotS_layer (k - 1) (by omega)).2.2.1
      have hSQk := (hnotS_layer (k - 1) (by omega)).2.2.2
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨fun _ _ h => by cases h <;> assumption, fun _ _ h => by cases h <;> assumption⟩
    exact netDisjointFrom_append hHead hP1
  have hk0B : ((k == 0) : Bool) = false := beq_eq_false_iff_ne.mpr hk0
  have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnidP1 : p1Base k k = 58 * k + 30 := by unfold p1Base; omega
  have hpermIn : NetPerm ⟨(mapNet f (58 * k + 30) (block2In wC wLO wS wT)).nodes ++ frameN,
      (mapNet f (58 * k + 30) (block2In wC wLO wS wT)).wires ++ frameW, 58 * k + 30⟩ (state1 k x k) := by
    refine ⟨?_, ?_, hnidP1.symm⟩
    · simp only [mapNet, block2In, List.map_cons, List.map_nil, hf0, hf1, hf2, hf3, hf4, hf5, hf6,
        frameN, state1, p1ShellNodes, initShellNodes, frontierNodes, pendingLayersN, lastBindNodes,
        Nat.sub_self, List.append_nil, List.cons_append, List.nil_append]
      let L := p1LayersN k k
      have h20 : ∀ (x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : Nat × Cell),
          ([x0, x1, x2, x3, x4, x5, x6, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ++ L).Perm
          (([y0, y1, y2, x0, x3, x4, y3, y4] ++ L) ++ [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2]) := by
        intro x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12
        have hstep : ∀ (xs : List (Nat × Cell)) (a : Nat × Cell) (ys : List (Nat × Cell)),
            (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := fun xs a ys => (perm_cons_pull a xs ys).symm
        have h1 : ([x0, x1, x2, x3, x4, x5, x6, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] : List (Nat × Cell)).Perm
            ([y0, y1, y2, x0, x3, x4, y3, y4] ++ [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2]) := by
          calc [x0, x1, x2, x3, x4, x5, x6, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
              ~p [y0, y1, y2] ++ [x0, x1, x2, x3, x4, x5, x6, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] :=
                perm_middle_pull [x0, x1, x2, x3, x4, x5, x6] [y0, y1, y2] [y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
            _ ~p y0 :: y1 :: y2 :: x0 :: ([x3, x4] ++ [x1, x2, x5, x6, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [x1, x2] [x3, x4] [x5, x6, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
            _ ~p y0 :: y1 :: y2 :: x0 :: x3 :: x4 :: ([y3, y4] ++ [x1, x2, x5, x6, y5, y6, y7, y8, y9, y10, y11, y12]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [x1, x2, x5, x6] [y3, y4] [y5, y6, y7, y8, y9, y10, y11, y12]
            _ ~p y0 :: y1 :: y2 :: x0 :: x3 :: x4 :: y3 :: y4 :: ([x5, x6, y5, y6, y7, y8, y9, y10, y11, y12] ++ [x1, x2]) := by
                repeat apply List.Perm.cons
                exact List.perm_append_comm (l₁ := [x1, x2]) (l₂ := [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12])
        calc ([x0, x1, x2, x3, x4, x5, x6, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ++ L)
            ~p (([y0, y1, y2, x0, x3, x4, y3, y4] ++ [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2]) ++ L) :=
              List.Perm.append_right L h1
          _ = [y0, y1, y2, x0, x3, x4, y3, y4] ++ ([x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2] ++ L) := by
              simp only [List.append_assoc]
          _ ~p [y0, y1, y2, x0, x3, x4, y3, y4] ++ (L ++ [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2]) :=
              List.Perm.append_left _ List.perm_append_comm
          _ = ([y0, y1, y2, x0, x3, x4, y3, y4] ++ L) ++ [x5, x6, y5, y6, y7, y8, y9, y10, y11, y12, x1, x2] := by
              simp only [List.append_assoc]
      simpa only [L, List.cons_append, List.nil_append, List.append_assoc] using h20 ..
    · simp only [mapNet, block2In, List.map_cons, List.map_nil, mapWire, mapEp,
        hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf90, hf91, hf92, hf93, wC, wLO, wS, wT,
        frameW, state1, p1ShellWires, initShellWires, frontierWires, pendingLayersW, lastBindWires,
        Nat.sub_self, List.append_nil, hk0, hk0B, hk1B, Bool.false_eq_true, ↓reduceIte, b1LamAppRope]
      let L := p1LayersW k k
      have h28 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
                    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Wire),
          ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ++ L).Perm
          (([b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++ L) ++
           [a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3]) := by
        intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
        have hstep : ∀ (xs : List Wire) (a : Wire) (ys : List Wire),
            (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := fun xs a ys => (perm_cons_pull a xs ys).symm
        have h1 : ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] : List Wire).Perm
            ([b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++
             [a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3]) := by
          calc [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
              ~p [b0, b1, b2] ++ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                  b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] :=
                perm_middle_pull [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] [b0, b1, b2]
                  [b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
            _ ~p b0 :: b1 :: b2 :: a0 :: a8 :: [a1, a2, a3, a4, a5, a6, a7, a9, a10, a11, a12,
                  b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] := by
                repeat apply List.Perm.cons
                exact hstep [a1, a2, a3, a4, a5, a6, a7] a8 [a9, a10, a11, a12, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
            _ ~p b0 :: b1 :: b2 :: a0 :: a8 :: ([a5, a6, a7] ++ [a1, a2, a3, a4, a9, a10, a11, a12,
                  b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [a1, a2, a3, a4] [a5, a6, a7] [a9, a10, a11, a12, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
            _ ~p b0 :: b1 :: b2 :: a0 :: a8 :: a5 :: a6 :: a7 :: ([b3, b4] ++ [a1, a2, a3, a4, a9, a10, a11, a12,
                  b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [a1, a2, a3, a4, a9, a10, a11, a12] [b3, b4] [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
            _ ~p b0 :: b1 :: b2 :: a0 :: a8 :: a5 :: a6 :: a7 :: b3 :: b4 :: a1 ::
                  ([a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ++ [a2, a3]) := by
                repeat apply List.Perm.cons
                exact List.perm_append_comm (l₁ := [a2, a3]) (l₂ := [a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14])
        calc ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
               b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ++ L)
            ~p (([b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++
                 [a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3]) ++ L) :=
              List.Perm.append_right L h1
          _ = [b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++
              ([a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3] ++ L) := by
              simp only [List.append_assoc]
          _ ~p [b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++
              (L ++ [a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3]) :=
              List.Perm.append_left _ List.perm_append_comm
          _ = ([b0, b1, b2, a0, a8, a5, a6, a7, b3, b4] ++ L) ++
              [a1, a4, a9, a10, a11, a12, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, a2, a3] := by
              simp only [List.append_assoc]
      simpa only [L, List.cons_append, List.nil_append, List.append_assoc] using h28 ..
  rcases exec_mapped_block S hinj hb2 hsb2 (by simp [block2Out]) hf100 hb2Run.2 hb2Run.1 hschedS hdisj (hpermIn.trans hpermK) with
    ⟨N2, hsteps, hpermOut⟩
  refine ⟨N2, hsteps, NetPerm.trans ?_ hpermOut⟩
  refine ⟨?_, ?_, by simp [state2, block2Out, block2In]⟩
  · simp only [state2, p2ShellNodes, mapNet, block2Out, List.map_cons, List.map_nil, frameN, p1LayersN_eq_range]
    let L := p1LayersRangeN k 0 k
    have h14 : ∀ (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 : Nat × Cell),
        ([n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13] ++ L).Perm
        ([n3, n0, n1, n2, n5, n4, n6, n13, n7, n8, n9, n10, n11, n12] ++ L) := by
      intro n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13
      apply List.Perm.append_right L
      calc [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
          ~p n3 :: [n0, n1, n2, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13] := (perm_cons_pull n3 [n0, n1, n2] _).symm
        _ ~p n3 :: n0 :: n1 :: n2 :: n5 :: n4 :: n6 :: [n7, n8, n9, n10, n11, n12, n13] := by
            repeat apply List.Perm.cons
            exact List.Perm.swap ..
        _ ~p n3 :: n0 :: n1 :: n2 :: n5 :: n4 :: n6 :: n13 :: [n7, n8, n9, n10, n11, n12] := by
            repeat apply List.Perm.cons
            exact (perm_cons_pull n13 [n7, n8, n9, n10, n11, n12] []).symm
    simpa only [L, List.cons_append, List.nil_append, List.append_assoc] using h14 ..
  · simp only [state2, p2ShellWires, p2TailWires, mapNet, block2Out, List.map_cons, List.map_nil,
      mapWire, mapEp, wC, wLO, wS, wT, frameW]
    have hsplitL : p1LayersLinkRangeW k 0 k = p1LayerLinkWires k 0 ++ p1LayersLinkRangeW k 1 (k - 1) := by
      cases k with
      | zero => omega
      | succ m => rfl
    have hPermLayers : (p1LayersW k k).Perm (p1LayerLinkWires k 0 ++ (p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1))) := by
      refine (p1LayersW_perm_core_link k k).trans ?_
      rw [hsplitL]
      exact perm_swap_prefix _ _ _
    refine List.Perm.trans ?_ (List.Perm.append_left _ (List.Perm.append_left _ hPermLayers.symm))
    let C := p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)
    simp only [p1LayerLinkWires, ↓reduceIte]
    have h22 : ∀ (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 t1 t2 : Wire),
        ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] ++ C).Perm
        ([w10, w11, w5, w4, w0, w1, w3, w2, w7, t1, t2, w12, w13, w14, w15, w16, w17, w18, w19, w6, w8, w9] ++ C) := by
      intro w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 t1 t2
      apply List.Perm.append_right C
      have hstep : ∀ (xs : List Wire) (a : Wire) (ys : List Wire),
          (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := fun xs a ys => (perm_cons_pull a xs ys).symm
      calc [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2]
          ~p [w10, w11] ++ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] :=
            perm_middle_pull [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] [w10, w11] [w12, w13, w14, w15, w16, w17, w18, w19, t1, t2]
        _ ~p w10 :: w11 :: w5 :: [w0, w1, w2, w3, w4, w6, w7, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] := by
            repeat apply List.Perm.cons
            exact hstep [w0, w1, w2, w3, w4] w5 _
        _ ~p w10 :: w11 :: w5 :: w4 :: [w0, w1, w2, w3, w6, w7, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] := by
            repeat apply List.Perm.cons
            exact hstep [w0, w1, w2, w3] w4 _
        _ ~p w10 :: w11 :: w5 :: w4 :: w0 :: w1 :: w3 :: w2 :: [w6, w7, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] := by
            repeat apply List.Perm.cons
            exact List.Perm.swap ..
        _ ~p w10 :: w11 :: w5 :: w4 :: w0 :: w1 :: w3 :: w2 :: w7 :: [w6, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19, t1, t2] := by
            repeat apply List.Perm.cons
            exact List.Perm.swap ..
        _ ~p w10 :: w11 :: w5 :: w4 :: w0 :: w1 :: w3 :: w2 :: w7 :: ([t1, t2] ++ [w6, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19]) := by
            repeat apply List.Perm.cons
            exact perm_middle_pull [w6, w8, w9, w12, w13, w14, w15, w16, w17, w18, w19] [t1, t2] []
        _ ~p w10 :: w11 :: w5 :: w4 :: w0 :: w1 :: w3 :: w2 :: w7 :: t1 :: t2 :: ([w12, w13, w14, w15, w16, w17, w18, w19] ++ [w6, w8, w9]) := by
            repeat apply List.Perm.cons
            exact List.perm_append_comm (l₁ := [w6, w8, w9]) (l₂ := [w12, w13, w14, w15, w16, w17, w18, w19])
    simpa only [C, List.cons_append, List.nil_append, List.append_assoc] using h22 ..

/-! ### Phase 3 (`phase3a_steps`, `phase3b_layer_step`, `phase3b_steps`, `phase3c_steps`) & Final Net `nfNet` -/

/-! Permanent final node IDs (ALL 100% `x`-independent!). -/
def lamP' (k : Nat) : Nat := 58 * k + 30
def lamQ' (k : Nat) : Nat := 58 * k + 33
def nfrcBodyQ (k : Nat) : Nat := 58 * k + 35
def appP1' (k : Nat) : Nat := 58 * k + 36
def appQ' (k : Nat) : Nat := 58 * k + 39
def nfrcTail (k : Nat) : Nat := 58 * k + 41
def t0_0' (k : Nat) : Nat := 58 * k + 45
def t0_1' (k : Nat) : Nat := 58 * k + 48
def t1_0' (k : Nat) : Nat := 58 * k + 51
def t1_1' (k : Nat) : Nat := 58 * k + 54
def appP2' (k : Nat) : Nat := 58 * k + 57
def t0_2' (k : Nat) : Nat := 58 * k + 60
def t1_2' (k : Nat) : Nat := 58 * k + 61

def nfPNode (k j : Nat) : Nat := p3Base k j + 2
def nfQNode (k j : Nat) : Nat := p3Base k j + 5
def nfCNode (k j : Nat) : Nat := p3Base k j + 6
def nfDNode (k j : Nat) : Nat := p3Base k j + 9

def nfrcC (k j : Nat) : Nat := if j = 0 then 58 * k + 59 else p3Base k (j - 1) + 7
def nfrcP (k j : Nat) : Nat := if j = 0 then 58 * k + 37 else p3Base k (j - 1) + 1
def nfrcQ (k j : Nat) : Nat := if j = 0 then 58 * k + 58 else p3Base k (j - 1) + 4

/-- The 12 final shell nodes of `nfNet k x` (ONLY `starId k` depends on `x`!). -/
def nfShellNodes (k x : Nat) : List (Nat × Cell) :=
  [ (t1_2' k, cEraNeg), (t0_2' k, cEraNeg), (appP2' k, cApp),
    (t1_1' k, cLam), (t1_0' k, cLam), (t0_1' k, cLam), (t0_0' k, cLam),
    (starId k, cDupPos (starDupPt k x)),
    (appQ' k, cApp), (appP1' k, cApp), (lamQ' k, cLam), (lamP' k, cLam) ]

/-- The 14 final shell wires of `nfNet k x` (ONLY the 3 wires incident to `starId k` depend on `x`!). -/
def nfShellWires (k x : Nat) : List Wire :=
  [ { src := .port (t1_1' k) 2, dst := .port (t1_1' k) 1, rope := .id },
    { src := .port (t1_2' k) 0, dst := .port (t1_0' k) 1, rope := .id },
    { src := .port (t0_2' k) 0, dst := .port (t0_1' k) 1, rope := .id },
    { src := .port (t0_1' k) 2, dst := .port (t0_0' k) 1, rope := x0m },
    { src := .port (appP2' k) 0, dst := .port (appP1' k) 2, rope := .id },
    { src := .port (t1_1' k) 0, dst := .port (t1_0' k) 2, rope := .id },
    { src := .port (t1_0' k) 0, dst := .port (starId k) 2, rope := wTAcc k x },
    { src := .port (t0_1' k) 0, dst := .port (t0_0' k) 2, rope := .id },
    { src := .port (t0_0' k) 0, dst := .port (starId k) 1, rope := wTAcc k x },
    { src := .port (starId k) 0, dst := .port (appQ' k) 1,
      rope := w2AppQArg (wChain k) (wStarRev false (natBit x (k - 1))) },
    { src := .port (appQ' k) 0, dst := .port (lamQ' k) 1, rope := ropeRev x0p },
    { src := .port (appP1' k) 0, dst := .port (lamP' k) 1, rope := ropeRev wP0 },
    { src := .port (lamQ' k) 0, dst := .port (lamP' k) 2, rope := .id },
    { src := .port (lamP' k) 0, dst := .root, rope := .id } ]

/-- One permanent final backbone layer `j` (`0 ≤ j < k`): 4 nodes + 6 wires, 100% `x`-INDEPENDENT! -/
def nfLayerNodes (k j : Nat) : List (Nat × Cell) :=
  [ (nfDNode k j, cDupNeg (ivD j)), (nfCNode k j, cDupNeg pt10),
    (nfQNode k j, cDupPos (ivP j)), (nfPNode k j, cDupPos (ivP j)) ]

def nfLayerWires (k j : Nat) : List Wire :=
  let epCIn : Endpoint := if j = 0 then .port (appP2' k) 2 else .port (nfCNode k (j - 1)) 1
  let epPIn : Endpoint := if j = 0 then .port (appP1' k) 1 else .port (nfPNode k (j - 1)) 2
  let epQIn : Endpoint := if j = 0 then .port (appP2' k) 1 else .port (nfQNode k (j - 1)) 2
  let wCIn  : Rope := if j = 0 then x0p else .rev wB1
  let wPQIn : Rope := if j = 0 then ropeRev wTInit else wPrevSpine j
  [ { src := .port (nfQNode k j) 1, dst := .port (nfDNode k j) 2, rope := ropeRev (wPrevSpine (j + 1)) },
    { src := .port (nfPNode k j) 1, dst := .port (nfDNode k j) 1, rope := ropeRev (wPrevSpine (j + 1)) },
    { src := .port (nfDNode k j) 0, dst := .port (nfCNode k j) 2, rope := wTailOut (j == 0) },
    { src := .port (nfCNode k j) 0, dst := epCIn, rope := wCIn },
    { src := .port (nfQNode k j) 0, dst := epQIn, rope := wPQIn },
    { src := .port (nfPNode k j) 0, dst := epPIn, rope := wPQIn } ]

def nfLayersN (k : Nat) : Nat → List (Nat × Cell)
  | 0 => []
  | j + 1 => nfLayersN k j ++ nfLayerNodes k j

def nfLayersW (k : Nat) : Nat → List Wire
  | 0 => []
  | j + 1 => nfLayersW k j ++ nfLayerWires k j

/-- Active 3-`nfrc` frontier during Phase 3b at step `j` (`0 ≤ j ≤ k`). -/
def p3bFrontierNodes (k j : Nat) : List (Nat × Cell) :=
  [ (nfrcC k j, cNfrcPos), (nfrcP k j, cNfrcNeg), (nfrcQ k j, cNfrcNeg) ]

def p3bFrontierWires (k j : Nat) : List Wire :=
  let epCIn : Endpoint := if j = 0 then .port (appP2' k) 2 else .port (nfCNode k (j - 1)) 1
  let epPIn : Endpoint := if j = 0 then .port (appP1' k) 1 else .port (nfPNode k (j - 1)) 2
  let epQIn : Endpoint := if j = 0 then .port (appP2' k) 1 else .port (nfQNode k (j - 1)) 2
  let epCTgt : Endpoint := if j < k then .port (cNode k j) 0 else .port (nfrcBodyQ k) 0
  let epPTgt : Endpoint := if j < k then .port (pNode k j) 0 else .port (fTail k k) 1
  let epQTgt : Endpoint := if j < k then .port (qNode k j) 0 else .port (fTail k k) 2
  let wCTgt  : Rope := if j = 0 then ropeRev x0p else if j < k then wB1 else ropeRev (w2BodyQ (wChain k) (.rev wB1))
  let wPQTgt : Rope := if j = 0 then wTInit else ropeRev (wPrevSpine j)
  let wPIn : Wire := if j = 0 then { src := epPIn, dst := .port (nfrcP k j) 1, rope := .id }
                     else { src := .port (nfrcP k j) 1, dst := epPIn, rope := .id }
  let wQIn : Wire := if j = 0 then { src := epQIn, dst := .port (nfrcQ k j) 1, rope := .id }
                     else { src := .port (nfrcQ k j) 1, dst := epQIn, rope := .id }
  [ { src := epCIn, dst := .port (nfrcC k j) 1, rope := .id },
    { src := .port (nfrcC k j) 0, dst := epCTgt, rope := wCTgt },
    wPIn,
    { src := .port (nfrcP k j) 0, dst := epPTgt, rope := wPQTgt },
    wQIn,
    { src := .port (nfrcQ k j) 0, dst := epQTgt, rope := wPQTgt } ]

/-- Parked `nfrcBodyQ` & `nfrcTail` nodes + wires waiting for Phase 3c. -/
def p3ParkedNodes (k : Nat) : List (Nat × Cell) :=
  [ (nfrcBodyQ k, cNfrcNeg), (nfrcTail k, cNfrcPos), (fTail k k, cDupNeg (dupTailPt k)) ]

def p3ParkedWires (k j : Nat) : List Wire :=
  [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
    { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
    { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
      rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ] ++
  (if j < k then
    [ { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ] ++
    p2TailWires k
  else [])

/-- Full global net state `state3b k x j` after Phase 3a + `j` Phase-3b layers (`0 ≤ j ≤ k`). -/
def state3b (k x j : Nat) : S8S10Net :=
  { nodes := nfShellNodes k x ++ nfLayersN k j ++ p3ParkedNodes k ++ p3bFrontierNodes k j ++
             p1LayersRangeN k j (k - j),
    wires := nfShellWires k x ++ nfLayersW k j ++ p3ParkedWires k j ++ p3bFrontierWires k j ++
             p1LayersCoreRangeW k j (k - j) ++ p1LayersLinkRangeW k (j + 1) (k - (j + 1)),
    nextId := p3Base k j }

/-- Final 4 tail wires emitted by Phase 3c (`100% x-independent`!). -/
def nfTailWires (k : Nat) : List Wire :=
  [ { src := .port (nfQNode k (k - 1)) 2, dst := .port (tailId k) 2, rope := ropeRev (wPrevSpine k) },
    { src := .port (nfPNode k (k - 1)) 2, dst := .port (tailId k) 1, rope := ropeRev (wPrevSpine k) },
    { src := .port (lamQ' k) 2, dst := .port (nfCNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) },
    { src := .port (tailId k) 0, dst := .port (appQ' k) 2, rope := w2AppQArg (wChain k) (wTailRev false) } ]

/-- **Exact Closed-Form Final Halted S8S10 Net `nfNet k x` (`V = 4k + 13`, `E = 6k + 18`, `B = 4`):**
    ONLY node `starId k = 58k + 44` and its 3 incident wires depend on `x`! -/
def nfNet (k : Nat) (x : Fin (2 ^ k)) : S8S10Net :=
  { nodes := nfShellNodes k x.val ++ nfLayersN k k ++ [(tailId k, cDupNeg (dupTailPt k))],
    wires := nfShellWires k x.val ++ nfLayersW k k ++ nfTailWires k,
    nextId := 70 * k + 65 }

/-! ### Phase 3a Theorem (`phase3a_steps`: `14` steps, `dc = 0`, `state2 →* state3b 0`) -/

def p3aTbl (k x : Nat) : List (Nat × Nat) :=
  [ (0, 0), (1, 1), (2, 2), (3, appQ k), (4, appP1 k), (5, appP2 k),
    (6, fStar k x k), (7, fT0_0 k x k), (8, fT0_1 k x k), (9, fT0_2 k x k),
    (10, fT1_0 k x k), (11, fT1_1 k x k), (12, fT1_2 k x k),
    (90, cNode k 0), (91, pNode k 0), (92, qNode k 0), (93, cNode k (k - 1)), (94, fTail k k) ]

private theorem p3aTbl_pairwise (k x : Nat) (hk : k ≥ 2) :
    (p3aTbl k x).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  have hk0 : k ≠ 0 := by omega
  have hbo : bitOff x k ≤ 1 := by unfold bitOff; split <;> (try split) <;> omega
  unfold p3aTbl
  apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
  simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
    appQ, appP1, appP2, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
    hk0, ↓reduceIte, cNode, pNode, qNode, p1Base]
  repeat' constructor <;> omega

theorem phase3a_steps (k x : Nat) (hk : k ≥ 2) {N2 : S8S10Net} (hperm2 : NetPerm (state2 k x) N2) :
    ∃ N3a, S8S10Steps N2 N3a { uCommits := 14, dupComm := 0 } ∧ NetPerm (state3b k x 0) N3a := by
  have hk0 : k ≠ 0 := by omega
  have hbo : bitOff x k ≤ 1 := by unfold bitOff; split <;> (try split) <;> omega
  let f := lookupMap (p3aTbl k x) (58 * k + 30) (1000 * k + 1000)
  have hnd := p3aTbl_pairwise k x hk
  have hbounds : ∀ p ∈ p3aTbl k x,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < 58 * k + 30 ∨ 58 * k + 30 + (140 - 100) ≤ p.2) := by
    intro p hp
    simp only [p3aTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      simp only [appQ, appP1, appP2, fStar, fTail, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2,
        hk0, ↓reduceIte, cNode, pNode, qNode, p1Base] <;> omega
  have hinj := lookupMap_inj (M := 140) hnd hbounds (by omega)
  have hf100 : ∀ u, 100 ≤ u → u < 140 → f u = 58 * k + 30 + (u - 100) := fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hf0 : f 0 = 0 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf1 : f 1 = 1 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf2 : f 2 = 2 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf3 : f 3 = appQ k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf4 : f 4 = appP1 k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf5 : f 5 = appP2 k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf6 : f 6 = fStar k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf7 : f 7 = fT0_0 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf8 : f 8 = fT0_1 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf9 : f 9 = fT0_2 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf10 : f 10 = fT1_0 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf11 : f 11 = fT1_1 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf12 : f 12 = fT1_2 k x k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf90 : f 90 = cNode k 0 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf91 : f 91 = pNode k 0 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf92 : f 92 = qNode k 0 := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf93 : f 93 = cNode k (k - 1) := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  have hf94 : f 94 = fTail k k := lookupMap_mem hnd (by omega) (by simp [p3aTbl])
  let w3 := w2BodyQ (wChain k) (.rev wB1)
  let w7 := w2AppQArg (wChain k) (wStarRev false (natBit x (k - 1)))
  let w8 := w2AppQArg (wChain k) (wTailRev false)
  have hN7 : RopeNorm w7 := ropeNorm_w2AppQArg (ropeNorm_wChain k) (ropeNorm_wStarRev false _)
  have hN9 : RopeNorm (wTAcc k x) := ropeNorm_wTAcc k x
  have hb3aRun := block3a_run (starDupPt k x) wP0 x0p w3 (ropeRev wTInit) (ropeRev wTInit) x0p w7 w8 (wTAcc k x) (wTAcc k x) hN7 hN9 hN9
  have hb3a : NetBounded 140 (block3aIn (starDupPt k x) wP0 x0p w3 (ropeRev wTInit) (ropeRev wTInit) x0p w7 w8 (wTAcc k x) (wTAcc k x)) :=
    netBounded_of_check rfl
  have hsb3a : ∀ pq ∈ block3aSched, pq.1 < 140 ∧ pq.2 < 140 := by decide
  let S : Nat → Prop := fun u =>
    u ≤ 2 ∨ u = appQ k ∨ u = appP1 k ∨ u = appP2 k ∨
    u = fStar k x k ∨ u = fT0_0 k x k ∨ u = fT0_1 k x k ∨ u = fT0_2 k x k ∨
    u = fT1_0 k x k ∨ u = fT1_1 k x k ∨ u = fT1_2 k x k ∨
    (58 * k + 30 ≤ u ∧ u < 58 * k + 62)
  have hschedS : ∀ pq ∈ block3aSched, S (f pq.1) ∧ S (f pq.2) := by
    have hInS : ∀ u, (u ≤ 12 ∨ (100 ≤ u ∧ u < 132)) → S (f u) := by
      intro u hu
      rcases hu with h12 | ⟨h100, h132⟩
      · have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [S, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12]
      · have h := hf100 u h100 (by omega)
        rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))))))
    have hSI : ∀ pq ∈ block3aSched, (pq.1 ≤ 12 ∨ (100 ≤ pq.1 ∧ pq.1 < 132)) ∧ (pq.2 ≤ 12 ∨ (100 ≤ pq.2 ∧ pq.2 < 132)) := by decide
    intro pq hpq; exact ⟨hInS _ (hSI pq hpq).1, hInS _ (hSI pq hpq).2⟩
  let frameN := [(fTail k k, cDupNeg (dupTailPt k))] ++ p1LayersRangeN k 0 k
  let frameW := p2TailWires k ++ p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)
  have hnotS : ∀ u, (u = fTail k k ∨ ∃ r < k, u = cNode k r ∨ u = dNode k r ∨ u = pNode k r ∨ u = qNode k r) → ¬ S u := by
    intro u hu hSu
    simp only [S, appQ, appP1, appP2, fStar, fT0_0, fT0_1, fT0_2, fT1_0, fT1_1, fT1_2, hk0, ↓reduceIte, p1Base] at hSu
    rcases hu with rfl | ⟨r, hr, hr4⟩
    · simp only [fTail, hk0, ↓reduceIte, p1Base] at hSu; omega
    · rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [cNode, dNode, pNode, qNode, p1Base] at hSu <;> omega
  have hdisj : NetDisjointFrom S frameN frameW := by
    have hRangeN : ∀ lo rem, lo + rem ≤ k → ∀ p ∈ p1LayersRangeN k lo rem, ¬ S p.1 := by
      intro lo rem hle
      induction rem generalizing lo with
      | zero => intro _ h; cases h
      | succ rem ih =>
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · simp only [p1LayerNodes, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · exact hnotS _ (Or.inr ⟨lo, by omega, Or.inl rfl⟩)
          · exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inl rfl)⟩)
          · exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)
          · exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)
        · exact ih (lo + 1) (by omega) p h2
    have hCoreW : ∀ lo rem, lo + rem ≤ k → ∀ w ∈ p1LayersCoreRangeW k lo rem,
        (∀ u s, w.src = .port u s → ¬ S u) ∧ (∀ u s, w.dst = .port u s → ¬ S u) := by
      intro lo rem hle
      induction rem generalizing lo with
      | zero => intro _ h; cases h
      | succ rem ih =>
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · simp only [p1LayerCoreWires, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inl rfl)⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inl rfl⟩)⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inl rfl)⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inl rfl)⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)⟩
        · exact ih (lo + 1) (by omega) w h2
    have hLinkW : ∀ lo rem, lo ≥ 1 → lo + rem ≤ k → ∀ w ∈ p1LayersLinkRangeW k lo rem,
        (∀ u s, w.src = .port u s → ¬ S u) ∧ (∀ u s, w.dst = .port u s → ¬ S u) := by
      intro lo rem hlo hle
      induction rem generalizing lo with
      | zero => intro _ h; cases h
      | succ rem ih =>
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · have hlo0 : lo ≠ 0 := by omega
          simp only [p1LayerLinkWires, hlo0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inl rfl))⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo - 1, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inr (Or.inr (Or.inr rfl))⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo - 1, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo, by omega, Or.inl rfl⟩),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨lo - 1, by omega, Or.inl rfl⟩)⟩
        · exact ih (lo + 1) (by omega) (by omega) w h2
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1; exact hnotS _ (Or.inl rfl)
      · exact hRangeN 0 k (by omega) p h2
    · intro w hw
      rcases List.mem_append.mp hw with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [p2TailWires, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inl rfl),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨k - 1, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inl rfl),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr ⟨k - 1, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)⟩
        · exact hCoreW 0 k (by omega) w h2
      · exact hLinkW 1 (k - 1) (by omega) (by omega) w h3
  have hpermIn : NetPerm
      ⟨(mapNet f (58 * k + 30) (block3aIn (starDupPt k x) wP0 x0p w3 (ropeRev wTInit) (ropeRev wTInit) x0p w7 w8 (wTAcc k x) (wTAcc k x))).nodes ++ frameN,
       (mapNet f (58 * k + 30) (block3aIn (starDupPt k x) wP0 x0p w3 (ropeRev wTInit) (ropeRev wTInit) x0p w7 w8 (wTAcc k x) (wTAcc k x))).wires ++ frameW,
       58 * k + 30⟩ (state2 k x) := by
    refine ⟨?_, ?_, rfl⟩
    · simp only [mapNet, block3aIn, List.map_cons, List.map_nil, hf0, hf1, hf2, hf3, hf4, hf5, hf6,
        hf7, hf8, hf9, hf10, hf11, hf12, frameN, state2, p2ShellNodes, List.append_assoc]
      exact List.Perm.refl _
    · simp only [mapNet, block3aIn, List.map_cons, List.map_nil, mapWire, mapEp,
        hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
        hf90, hf91, hf92, hf93, hf94, w3, w7, w8, frameW, state2, p2ShellWires, List.append_assoc]
      exact List.Perm.refl _
  rcases exec_mapped_block S hinj hb3a hsb3a (by simp [block3aOut]) hf100 hb3aRun.2 hb3aRun.1 hschedS hdisj (hpermIn.trans hperm2) with
    ⟨N3a, hsteps, hpermOut⟩
  refine ⟨N3a, hsteps, NetPerm.trans ?_ hpermOut⟩
  have hkpos : 0 < k := by omega
  refine ⟨?_, ?_, by simp [state3b, p3Base, block3aOut, block3aIn]⟩
  · -- Output nodes perm (17 nodes from `block3aOut`)
    simp only [state3b, nfShellNodes, nfLayersN, p3ParkedNodes, p3bFrontierNodes,
      Nat.sub_zero, List.append_nil, mapNet, block3aOut, List.map_cons, List.map_nil, frameN]
    let R := p1LayersRangeN k 0 k
    have h18 : ∀ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p0 p1 p2 f0 f1 f2 : Nat × Cell),
        ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2, f0, f1, f2] ++ R).Perm
        ([s0, s1, s2, f2, f0, s3, s4, s5, s6, s7, s8, p1, s9, f1, s10, p0, s11, p2] ++ R) := by
      intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p0 p1 p2 f0 f1 f2
      apply List.Perm.append_right R
      have hstep : ∀ (xs : List (Nat × Cell)) (a : Nat × Cell) (ys : List (Nat × Cell)),
          (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := fun xs a ys => (perm_cons_pull a xs ys).symm
      calc [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2, f0, f1, f2]
          ~p s0 :: s1 :: s2 :: f2 :: [s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2, f0, f1] := by
            repeat apply List.Perm.cons
            exact hstep [s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2, f0, f1] f2 []
        _ ~p s0 :: s1 :: s2 :: f2 :: f0 :: [s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2, f1] := by
            repeat apply List.Perm.cons
            exact hstep [s3, s4, s5, s6, s7, s8, s9, s10, s11, p0, p1, p2] f0 [f1]
        _ ~p s0 :: s1 :: s2 :: f2 :: f0 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: p1 :: [s9, s10, s11, p0, p2, f1] := by
            repeat apply List.Perm.cons
            exact hstep [s9, s10, s11, p0] p1 [p2, f1]
        _ ~p s0 :: s1 :: s2 :: f2 :: f0 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: p1 :: s9 :: f1 :: [s10, s11, p0, p2] := by
            repeat apply List.Perm.cons
            exact hstep [s10, s11, p0, p2] f1 []
        _ ~p s0 :: s1 :: s2 :: f2 :: f0 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: p1 :: s9 :: f1 :: s10 :: p0 :: [s11, p2] := by
            repeat apply List.Perm.cons
            exact List.Perm.swap ..
    simpa only [R, List.cons_append, List.nil_append, List.append_assoc] using h18 ..
  · -- Output wires perm (24 wires from `block3aOut`)
    simp only [state3b, nfShellWires, nfLayersW, p3ParkedWires, p3bFrontierWires,
      Nat.sub_zero, List.append_nil, hkpos, ↓reduceIte,
      mapNet, block3aOut, List.map_cons, List.map_nil, mapWire, mapEp, frameW,
      w3, w7, w8, ropeRev_invol_of_norm ropeNorm_wTInit]
    let R := p2TailWires k ++ p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)
    have h24 : ∀ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
                  p0 p1 p2 p3 f0 f1 f2 f3 f4 f5 : Wire),
        ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
          p0, p1, p2, p3] ++ (p2TailWires k ++ [f0, f1, f2, f3, f4, f5] ++ (p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)))).Perm
        ([s0, s1, s2, s3, s4, f5, f1, f4, f0, s5, s6, s7, s8, s9, s10, p2, p1, s11, f3, f2, p3, s12, p0, s13] ++ R) := by
      intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 p0 p1 p2 p3 f0 f1 f2 f3 f4 f5
      have hpull : ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3] ++
          (p2TailWires k ++ [f0, f1, f2, f3, f4, f5] ++ (p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)))).Perm
          ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f1, f2, f3, f4, f5] ++ R) := by
        calc _ = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3] ++
                 (p2TailWires k ++ [f0, f1, f2, f3, f4, f5] ++ (p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1))) := rfl
          _ ~p [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3] ++
               ([f0, f1, f2, f3, f4, f5] ++ (p2TailWires k ++ (p1LayersCoreRangeW k 0 k ++ p1LayersLinkRangeW k 1 (k - 1)))) :=
              List.Perm.append_left _ (perm_middle_pull _ _ _)
          _ = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f1, f2, f3, f4, f5] ++ R := by
              simp only [R, List.cons_append, List.nil_append, List.append_assoc]
      refine hpull.trans (List.Perm.append_right R ?_)
      have hstep : ∀ (xs : List Wire) (a : Wire) (ys : List Wire),
          (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := fun xs a ys => (perm_cons_pull a xs ys).symm
      calc [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f1, f2, f3, f4, f5]
          ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f1, f2, f3, f4] := by
            repeat apply List.Perm.cons
            exact hstep [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f1, f2, f3, f4] f5 []
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f2, f3, f4] := by
            repeat apply List.Perm.cons
            exact hstep [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0] f1 [f2, f3, f4]
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f2, f3] := by
            repeat apply List.Perm.cons
            exact hstep [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f0, f2, f3] f4 []
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3, f2, f3] := by
            repeat apply List.Perm.cons
            exact hstep [s5, s6, s7, s8, s9, s10, s11, s12, s13, p0, p1, p2, p3] f0 [f2, f3]
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: [s11, s12, s13, p0, p1, p3, f2, f3] := by
            repeat apply List.Perm.cons
            exact hstep [s11, s12, s13, p0, p1] p2 [p3, f2, f3]
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: p1 :: [s11, s12, s13, p0, p3, f2, f3] := by
            repeat apply List.Perm.cons
            exact hstep [s11, s12, s13, p0] p1 [p3, f2, f3]
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: p1 :: s11 :: f3 :: [s12, s13, p0, p3, f2] := by
            repeat apply List.Perm.cons
            exact hstep [s12, s13, p0, p3, f2] f3 []
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: p1 :: s11 :: f3 :: f2 :: [s12, s13, p0, p3] := by
            repeat apply List.Perm.cons
            exact hstep [s12, s13, p0, p3] f2 []
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: p1 :: s11 :: f3 :: f2 :: p3 :: [s12, s13, p0] := by
            repeat apply List.Perm.cons
            exact hstep [s12, s13, p0] p3 []
        _ ~p s0 :: s1 :: s2 :: s3 :: s4 :: f5 :: f1 :: f4 :: f0 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: p2 :: p1 :: s11 :: f3 :: f2 :: p3 :: s12 :: p0 :: [s13] := by
            repeat apply List.Perm.cons
            exact List.Perm.swap ..
    simpa only [R, List.cons_append, List.nil_append, List.append_assoc] using h24 ..

/-! ### Phase 3b Inductive Layer Step (`phase3b_layer_step`, `phase3b_steps`: `6` steps/layer, `dc = 0`) -/

def p3bTbl (k j : Nat) : List (Nat × Nat) :=
  [ (0, cNode k j), (1, dNode k j), (2, pNode k j), (3, qNode k j),
    (10, nfrcC k j), (11, nfrcP k j), (12, nfrcQ k j),
    (90, if j = 0 then appP2' k else nfCNode k (j - 1)),
    (91, if j + 1 < k then cNode k (j + 1) else nfrcBodyQ k),
    (92, if j = 0 then appP1' k else nfPNode k (j - 1)) ] ++
  (if j = 0 then [] else [(93, nfQNode k (j - 1))]) ++
  [ (94, if j + 1 < k then pNode k (j + 1) else fTail k k) ] ++
  (if j + 1 < k then [(95, qNode k (j + 1))] else [])

private theorem p3bTbl_pairwise (k j : Nat) (hk : k ≥ 2) (hj : j < k) :
    (p3bTbl k j).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  have hk0 : k ≠ 0 := by omega
  unfold p3bTbl
  by_cases hj0 : j = 0
  · subst hj0
    have hlt : 0 + 1 < k := by omega
    simp only [↓reduceIte, hlt, List.nil_append, List.cons_append]
    apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
      cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, appP2', appP1', p1Base, ↓reduceIte]
    repeat' constructor <;> omega
  · by_cases hlast : j + 1 < k
    · simp only [hj0, hlast, ↓reduceIte, List.cons_append, List.nil_append]
      apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
        cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, nfCNode, nfPNode, nfQNode, p1Base, p3Base,
        hj0, ↓reduceIte]
      repeat' constructor <;> omega
    · simp only [hj0, hlast, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
      apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
        cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, nfCNode, nfPNode, nfQNode, nfrcBodyQ, fTail,
        hk0, p1Base, p3Base, hj0, ↓reduceIte]
      repeat' constructor <;> omega

def p3bActiveSet (k j u : Nat) : Prop :=
  u = cNode k j ∨ u = dNode k j ∨ u = pNode k j ∨ u = qNode k j ∨
  u = nfrcC k j ∨ u = nfrcP k j ∨ u = nfrcQ k j ∨
  (p3Base k j ≤ u ∧ u < p3Base k j + 12)

private theorem p3b_frame_disj (k x j : Nat) (hk : k ≥ 2) (hj : j < k) :
    NetDisjointFrom (p3bActiveSet k j)
      (nfShellNodes k x ++ nfLayersN k j ++ p3ParkedNodes k ++ p1LayersRangeN k (j + 1) (k - (j + 1)))
      (nfShellWires k x ++ nfLayersW k j ++
       [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
         { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
         { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
           rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ] ++
       (if j + 1 < k then
         [ { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ] ++
         p2TailWires k else []) ++
       p1LayersCoreRangeW k (j + 1) (k - (j + 1)) ++ p1LayersLinkRangeW k (j + 2) (k - (j + 2))) := by
  have hk0 : k ≠ 0 := by omega
  have hnotS : ∀ u, (u = lamP' k ∨ u = lamQ' k ∨ u = nfrcBodyQ k ∨ u = appP1' k ∨ u = appQ' k ∨
      u = nfrcTail k ∨ u = starId k ∨ u = t0_0' k ∨ u = t0_1' k ∨ u = t0_2' k ∨
      u = t1_0' k ∨ u = t1_1' k ∨ u = t1_2' k ∨ u = appP2' k ∨ u = fTail k k ∨
      (∃ r < j, u = nfCNode k r ∨ u = nfDNode k r ∨ u = nfPNode k r ∨ u = nfQNode k r) ∨
      (∃ r, j < r ∧ r < k ∧ (u = cNode k r ∨ u = dNode k r ∨ u = pNode k r ∨ u = qNode k r))) →
      ¬ p3bActiveSet k j u := by
    intro u hu hSu
    have hS' : u = cNode k j ∨ u = dNode k j ∨ u = pNode k j ∨ u = qNode k j ∨
        u = nfrcC k j ∨ u = nfrcP k j ∨ u = nfrcQ k j ∨ (p3Base k j ≤ u ∧ u < p3Base k j + 12) := hSu
    by_cases hj0 : j = 0
    · subst hj0
      simp only [cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, ↓reduceIte, p1Base, p3Base] at hS'
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ⟨r, hr, _⟩ | ⟨r, hr1, hr2, hr4⟩
      all_goals try (simp only [lamP', lamQ', nfrcBodyQ, appP1', appQ', nfrcTail, starId,
        t0_0', t0_1', t0_2', t1_0', t1_1', t1_2', appP2', fTail, hk0, ↓reduceIte, p1Base] at hS'; omega)
      · omega
      · rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [cNode, dNode, pNode, qNode, p1Base] at hS' <;> omega
    · simp only [cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, hj0, ↓reduceIte, p1Base, p3Base] at hS'
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ⟨r, hr, hr4⟩ | ⟨r, hr1, hr2, hr4⟩
      all_goals try (simp only [lamP', lamQ', nfrcBodyQ, appP1', appQ', nfrcTail, starId,
        t0_0', t0_1', t0_2', t1_0', t1_1', t1_2', appP2', fTail, hk0, ↓reduceIte, p1Base] at hS'; omega)
      · rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [nfCNode, nfDNode, nfPNode, nfQNode, p3Base] at hS' <;> omega
      · rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [cNode, dNode, pNode, qNode, p1Base] at hS' <;> omega
  have hNfL : ∀ m ≤ j, NetDisjointFrom (p3bActiveSet k j) (nfLayersN k m) (nfLayersW k m) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
    | succ m ih =>
      have hcur : NetDisjointFrom (p3bActiveSet k j) (nfLayerNodes k m) (nfLayerWires k m) := by
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [nfLayerNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inl rfl)⟩))))))))))))))))
          · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inl rfl⟩))))))))))))))))
          · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))
          · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))
        · intro w hw
          simp only [nfLayerWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)))))))))))))))),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inl rfl)⟩))))))))))))))))⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)))))))))))))))),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inl rfl)⟩))))))))))))))))⟩
          · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inl rfl)⟩)))))))))))))))),
                   fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inl rfl⟩))))))))))))))))⟩
          · refine ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inl rfl⟩)))))))))))))))),
                    fun _ _ h => ?_⟩
            cases m with
            | zero => simp only [↓reduceIte] at h; cases h; exact hnotS _ (by omega)
            | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h
                        exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, by omega, Or.inl rfl⟩))))))))))))))))
          · refine ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)))))))))))))))),
                    fun _ _ h => ?_⟩
            cases m with
            | zero => simp only [↓reduceIte] at h; cases h; exact hnotS _ (by omega)
            | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h
                        exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))
          · refine ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)))))))))))))))),
                    fun _ _ h => ?_⟩
            cases m with
            | zero => simp only [↓reduceIte] at h; cases h; exact hnotS _ (by omega)
            | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h
                        exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))
      exact netDisjointFrom_append (ih (by omega)) hcur
  have hRangeN : ∀ lo rem, j < lo → lo + rem ≤ k → ∀ p ∈ p1LayersRangeN k lo rem, ¬ p3bActiveSet k j p.1 := by
    intro lo rem hgt hle
    induction rem generalizing lo with
    | zero => intro _ h; cases h
    | succ rem ih =>
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · simp only [p1LayerNodes, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inl rfl⟩))))))))))))))))
        · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inl rfl)⟩))))))))))))))))
        · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))
        · exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))
      · exact ih (lo + 1) (by omega) (by omega) p h2
  have hCoreW : ∀ lo rem, j < lo → lo + rem ≤ k → ∀ w ∈ p1LayersCoreRangeW k lo rem,
      (∀ u s, w.src = .port u s → ¬ p3bActiveSet k j u) ∧ (∀ u s, w.dst = .port u s → ¬ p3bActiveSet k j u) := by
    intro lo rem hgt hle
    induction rem generalizing lo with
    | zero => intro _ h; cases h
    | succ rem ih =>
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · simp only [p1LayerCoreWires, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inl rfl)⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inl rfl⟩))))))))))))))))⟩
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inl rfl)⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))⟩
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inl rfl)⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))⟩
      · exact ih (lo + 1) (by omega) (by omega) w h2
  have hLinkW : ∀ lo rem, j + 1 < lo → lo + rem ≤ k → ∀ w ∈ p1LayersLinkRangeW k lo rem,
      (∀ u s, w.src = .port u s → ¬ p3bActiveSet k j u) ∧ (∀ u s, w.dst = .port u s → ¬ p3bActiveSet k j u) := by
    intro lo rem hgt hle
    induction rem generalizing lo with
    | zero => intro _ h; cases h
    | succ rem ih =>
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · have hlo0 : lo ≠ 0 := by omega
        simp only [p1LayerLinkWires, hlo0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo - 1, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))⟩
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo - 1, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))⟩
        · exact ⟨fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo, by omega, by omega, Or.inl rfl⟩)))))))))))))))),
                 fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo - 1, by omega, by omega, Or.inl rfl⟩))))))))))))))))⟩
      · exact ih (lo + 1) (by omega) (by omega) w h2
  have hSh : NetDisjointFrom (p3bActiveSet k j) (nfShellNodes k x) (nfShellWires k x) := by
    have hkill : ∀ u, (58 * k + 30 ≤ u ∧ u < 58 * k + 62 ∧ u ≠ 58 * k + 37 ∧ u ≠ 58 * k + 58 ∧ u ≠ 58 * k + 59) →
        ¬ p3bActiveSet k j u := by
      intro u ⟨hlo, hhi, h37, h58, h59⟩ hSu
      simp only [p3bActiveSet, cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, p1Base, p3Base] at hSu
      by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at hSu <;> omega
    have h01 : ¬ p3bActiveSet k j (t1_2' k) := hkill _ (by unfold t1_2'; omega)
    have h02 : ¬ p3bActiveSet k j (t0_2' k) := hkill _ (by unfold t0_2'; omega)
    have h03 : ¬ p3bActiveSet k j (appP2' k) := hkill _ (by unfold appP2'; omega)
    have h04 : ¬ p3bActiveSet k j (t1_1' k) := hkill _ (by unfold t1_1'; omega)
    have h05 : ¬ p3bActiveSet k j (t1_0' k) := hkill _ (by unfold t1_0'; omega)
    have h06 : ¬ p3bActiveSet k j (t0_1' k) := hkill _ (by unfold t0_1'; omega)
    have h07 : ¬ p3bActiveSet k j (t0_0' k) := hkill _ (by unfold t0_0'; omega)
    have h08 : ¬ p3bActiveSet k j (starId k) := hkill _ (by unfold starId; omega)
    have h09 : ¬ p3bActiveSet k j (appQ' k) := hkill _ (by unfold appQ'; omega)
    have h10 : ¬ p3bActiveSet k j (appP1' k) := hkill _ (by unfold appP1'; omega)
    have h11 : ¬ p3bActiveSet k j (lamQ' k) := hkill _ (by unfold lamQ'; omega)
    have h12 : ¬ p3bActiveSet k j (lamP' k) := hkill _ (by unfold lamP'; omega)
    refine ⟨?_, ?_⟩
    · intro p hp; simp only [nfShellNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro w hw; simp only [nfShellWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ h => by cases h <;> assumption, fun _ _ h => by cases h <;> assumption⟩
  have hPark : ∀ u, (u = nfrcBodyQ k ∨ u = nfrcTail k ∨ u = fTail k k ∨ u = lamQ' k ∨ u = appQ' k) → ¬ p3bActiveSet k j u := by
    intro u hu hSu
    simp only [p3bActiveSet, cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, p1Base, p3Base] at hSu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [nfrcBodyQ, nfrcTail, fTail, lamQ', appQ', hk0, ↓reduceIte, p1Base] at hSu
       by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at hSu <;> omega)
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hSh.1 p h1
        · exact (hNfL j (Nat.le_refl j)).1 p h2
      · simp only [p3ParkedNodes, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl
        · exact hPark _ (Or.inl rfl)
        · exact hPark _ (Or.inr (Or.inl rfl))
        · exact hPark _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hRangeN (j + 1) (k - (j + 1)) (by omega) (by omega) p h4
  · intro w hw
    rcases List.mem_append.mp hw with h15 | h6
    · rcases List.mem_append.mp h15 with h14 | h5
      · rcases List.mem_append.mp h14 with h13 | h4
        · rcases List.mem_append.mp h13 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hSh.2 w h1
            · exact (hNfL j (Nat.le_refl j)).2 w h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl | rfl
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inl rfl),
                     fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
                     fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inl rfl))⟩
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inl rfl)),
                     fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inr (Or.inl rfl)))⟩
        · split at h4
          · rename_i hlt
            simp only [p2TailWires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h4
            rcases h4 with rfl | rfl | rfl
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inl rfl),
                     fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k - 1, by omega, by omega, Or.inl rfl⟩))))))))))))))))⟩
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inr (Or.inl rfl))),
                     fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k - 1, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩))))))))))))))))⟩
            · exact ⟨fun _ _ h => by cases h; exact hPark _ (Or.inr (Or.inr (Or.inl rfl))),
                     fun _ _ h => by cases h; exact hnotS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k - 1, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩))))))))))))))))⟩
          · cases h4
      · exact hCoreW (j + 1) (k - (j + 1)) (by omega) (by omega) w h5
    · by_cases h2 : j + 2 ≤ k
      · exact hLinkW (j + 2) (k - (j + 2)) (by omega) (by omega) w h6
      · have hz : k - (j + 2) = 0 := by omega
        rw [hz] at h6; cases h6

theorem phase3b_layer_step (k x j : Nat) (hk : k ≥ 2) (hj : j < k)
    {N : S8S10Net} (hpermN : NetPerm (state3b k x j) N) :
    ∃ N', S8S10Steps N N' { uCommits := 6, dupComm := 0 } ∧ NetPerm (state3b k x (j + 1)) N' := by
  have hk0 : k ≠ 0 := by omega
  let isF : Bool := (j == 0)
  let isL : Bool := (j + 1 == k)
  let f := lookupMap (p3bTbl k j) (p3Base k j) (1000 * k + 1000)
  have hnd := p3bTbl_pairwise k j hk hj
  have hbounds : ∀ p ∈ p3bTbl k j,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < p3Base k j ∨ p3Base k j + (120 - 100) ≤ p.2) := by
    intro p hp
    unfold p3bTbl at hp
    by_cases hj0 : j = 0
    · subst hj0
      have hlt : 0 + 1 < k := by omega
      simp only [↓reduceIte, hlt, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, appP2', appP1', p1Base, p3Base, ↓reduceIte] <;> omega
    · by_cases hlt : j + 1 < k
      · simp only [hj0, hlt, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, nfCNode, nfPNode, nfQNode, p1Base, p3Base, hj0, ↓reduceIte] <;> omega
      · simp only [hj0, hlt, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [cNode, dNode, pNode, qNode, nfrcC, nfrcP, nfrcQ, nfCNode, nfPNode, nfQNode, nfrcBodyQ, fTail,
            hk0, p1Base, p3Base, hj0, ↓reduceIte] <;> omega
  have hinj := lookupMap_inj (M := 120) hnd hbounds (by unfold p3Base; omega)
  have hf100 : ∀ u, 100 ≤ u → u < 120 → f u = p3Base k j + (u - 100) := fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hf0 : f 0 = cNode k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf1 : f 1 = dNode k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf2 : f 2 = pNode k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf3 : f 3 = qNode k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf10 : f 10 = nfrcC k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf11 : f 11 = nfrcP k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf12 : f 12 = nfrcQ k j := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf90 : f 90 = if j = 0 then appP2' k else nfCNode k (j - 1) := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf91 : f 91 = if j + 1 < k then cNode k (j + 1) else nfrcBodyQ k := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf92 : f 92 = if j = 0 then appP1' k else nfPNode k (j - 1) := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf93 : j ≠ 0 → f 93 = nfQNode k (j - 1) := fun hnz => lookupMap_mem hnd (by omega) (by simp [p3bTbl, hnz])
  have hf94 : f 94 = if j + 1 < k then pNode k (j + 1) else fTail k k := lookupMap_mem hnd (by omega) (by simp [p3bTbl])
  have hf95 : j + 1 < k → f 95 = qNode k (j + 1) := fun hlt => lookupMap_mem hnd (by omega) (by simp [p3bTbl, hlt])
  let w1 : Rope := if j = 0 then ropeRev x0p else wB1
  let w2 : Rope := if j + 1 < k then .rev wB1 else w2BodyQ (wChain k) (.rev wB1)
  let w3 : Rope := wTailOut (j == 0)
  let w4 : Rope := wPrevSpine (j + 1)
  let w5 : Rope := wPrevSpine (j + 1)
  let w6 : Rope := if j = 0 then wTInit else ropeRev (wPrevSpine j)
  let w7 : Rope := wPrevSpine (j + 1)
  let w8 : Rope := if j = 0 then wTInit else ropeRev (wPrevSpine j)
  let w9 : Rope := wPrevSpine (j + 1)
  have hN3 : RopeNorm w3 := ropeNorm_wTailOut _
  have hN4 : RopeNorm w4 := ropeNorm_wPrevSpine (j + 1)
  have hN6 : RopeNorm w6 := by
    dsimp only [w6]
    split
    · exact ropeNorm_wTInit
    · exact ropeNorm_ropeRev (ropeNorm_wPrevSpine j)
  have hb3bRun := block3b_run isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9 hN3 hN4 hN4 hN6 hN6
  have hb3b : NetBounded 120 (block3bIn isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9) := by
    apply netBounded_of_check; cases isF <;> cases isL <;> rfl
  have hsb3b : ∀ pq ∈ block3bSched, pq.1 < 120 ∧ pq.2 < 120 := by decide
  have hschedS : ∀ pq ∈ block3bSched, p3bActiveSet k j (f pq.1) ∧ p3bActiveSet k j (f pq.2) := by
    have hInS : ∀ u, (u ≤ 3 ∨ (10 ≤ u ∧ u ≤ 12) ∨ (100 ≤ u ∧ u < 112)) → p3bActiveSet k j (f u) := by
      intro u hu
      rcases hu with h3 | ⟨h10, h12⟩ | ⟨h100, h112⟩
      · have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> simp [p3bActiveSet, hf0, hf1, hf2, hf3]
      · have hc : u = 10 ∨ u = 11 ∨ u = 12 := by omega
        rcases hc with rfl | rfl | rfl <;> simp [p3bActiveSet, hf10, hf11, hf12]
      · have h := hf100 u h100 (by omega)
        rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
    have hSI : ∀ pq ∈ block3bSched,
        (pq.1 ≤ 3 ∨ (10 ≤ pq.1 ∧ pq.1 ≤ 12) ∨ (100 ≤ pq.1 ∧ pq.1 < 112)) ∧
        (pq.2 ≤ 3 ∨ (10 ≤ pq.2 ∧ pq.2 ≤ 12) ∨ (100 ≤ pq.2 ∧ pq.2 < 112)) := by decide
    intro pq hpq; exact ⟨hInS _ (hSI pq hpq).1, hInS _ (hSI pq hpq).2⟩
  let frameN := nfShellNodes k x ++ nfLayersN k j ++ p3ParkedNodes k ++ p1LayersRangeN k (j + 1) (k - (j + 1))
  let frameW := nfShellWires k x ++ nfLayersW k j ++
    [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
      { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
      { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
        rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ] ++
    (if j + 1 < k then
      [ { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ] ++
      p2TailWires k else []) ++
    p1LayersCoreRangeW k (j + 1) (k - (j + 1)) ++ p1LayersLinkRangeW k (j + 2) (k - (j + 2))
  have hdisj := p3b_frame_disj k x j hk hj
  have hsplitN : p1LayersRangeN k j (k - j) = p1LayerNodes k j ++ p1LayersRangeN k (j + 1) (k - (j + 1)) := by
    have heq : k - j = (k - (j + 1)) + 1 := by omega
    rw [heq]; rfl
  have hsplitC : p1LayersCoreRangeW k j (k - j) = p1LayerCoreWires k j ++ p1LayersCoreRangeW k (j + 1) (k - (j + 1)) := by
    have heq : k - j = (k - (j + 1)) + 1 := by omega
    rw [heq]; rfl
  have hpermIn : NetPerm
      ⟨(mapNet f (p3Base k j) (block3bIn isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9)).nodes ++ frameN,
       (mapNet f (p3Base k j) (block3bIn isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9)).wires ++ frameW,
       p3Base k j⟩ (state3b k x j) := by
    refine ⟨?_, ?_, rfl⟩
    · simp only [mapNet, block3bIn, List.map_cons, List.map_nil, hf0, hf1, hf2, hf3, hf10, hf11, hf12,
        frameN, state3b, hsplitN, p3bFrontierNodes, p1LayerNodes]
      let A := nfShellNodes k x ++ nfLayersN k j ++ p3ParkedNodes k
      let B := p1LayersRangeN k (j + 1) (k - (j + 1))
      have h7 : ((p1LayerNodes k j ++ p3bFrontierNodes k j) ++ (A ++ B)).Perm
          (A ++ p3bFrontierNodes k j ++ (p1LayerNodes k j ++ B)) := by
        simpa only [List.append_nil] using perm_four_in (p1LayerNodes k j) (p3bFrontierNodes k j) A B []
      simpa only [A, B, p1LayerNodes, p3bFrontierNodes, List.cons_append, List.nil_append, List.append_assoc] using h7
    · -- Match 12 input wires of `block3bIn` with `p3bFrontierWires j ++ p1LayerCoreWires j ++ (next links or parked tail)`
      have hW12 : (mapNet f (p3Base k j) (block3bIn isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9)).wires.Perm
          (p3bFrontierWires k j ++ p1LayerCoreWires k j ++
           (if j + 1 < k then p1LayerLinkWires k (j + 1)
            else { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } :: p2TailWires k)) := by
        have h12 : ∀ (f0 f1 f2 f3 f4 f5 c0 c1 c2 l0 l1 l2 : Wire),
            ([f0, f1, l2, c0, c1, c2, f2, f3, l0, f4, f5, l1] : List Wire).Perm
            [f0, f1, f2, f3, f4, f5, c0, c1, c2, l0, l1, l2] := by
          intro f0 f1 f2 f3 f4 f5 c0 c1 c2 l0 l1 l2
          calc [f0, f1, l2, c0, c1, c2, f2, f3, l0, f4, f5, l1]
              ~p f0 :: f1 :: ([f2, f3] ++ [l2, c0, c1, c2, l0, f4, f5, l1]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [l2, c0, c1, c2] [f2, f3] [l0, f4, f5, l1]
            _ ~p f0 :: f1 :: f2 :: f3 :: ([f4, f5] ++ [l2, c0, c1, c2, l0, l1]) := by
                repeat apply List.Perm.cons
                exact perm_middle_pull [l2, c0, c1, c2, l0] [f4, f5] [l1]
            _ ~p f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: ([c0, c1, c2, l0, l1] ++ [l2]) := by
                repeat apply List.Perm.cons
                exact List.perm_append_comm (l₁ := [l2]) (l₂ := [c0, c1, c2, l0, l1])
        by_cases hj0 : j = 0
        · subst hj0
          have hlt : 0 + 1 < k := by omega
          have hF : isF = true := rfl
          have hL : isL = false := beq_eq_false_iff_ne.mpr (by omega)
          have h95 := hf95 hlt
          simp only [mapNet, block3bIn, hF, hL, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.map_nil, mapWire, mapEp,
            hf0, hf1, hf2, hf3, hf10, hf11, hf12, hf90, hf91, hf92, hf94, h95, hlt,
            w1, w2, w3, w4, w5, w6, w7, w8, w9,
            p3bFrontierWires, p1LayerCoreWires, p1LayerLinkWires, hj,
            Nat.add_one_ne_zero, Nat.add_sub_cancel, List.cons_append, List.nil_append]
          exact h12 ..
        · by_cases hlt : j + 1 < k
          · have hF : isF = false := beq_eq_false_iff_ne.mpr hj0
            have hL : isL = false := beq_eq_false_iff_ne.mpr (by omega)
            have h93 := hf93 hj0
            have h95 := hf95 hlt
            simp only [mapNet, block3bIn, hF, hL, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, mapWire, mapEp,
              hf0, hf1, hf2, hf3, hf10, hf11, hf12, hf90, hf91, hf92, h93, hf94, h95, hj0, hlt,
              w1, w2, w3, w4, w5, w6, w7, w8, w9,
              p3bFrontierWires, p1LayerCoreWires, p1LayerLinkWires, hj,
              Nat.add_one_ne_zero, Nat.add_sub_cancel, List.cons_append, List.nil_append]
            exact h12 ..
          · have hjeq : j = k - 1 := by omega
            have hF : isF = false := beq_eq_false_iff_ne.mpr hj0
            have hL : isL = true := beq_iff_eq.mpr (by omega)
            have h93 := hf93 hj0
            have hpk : j + 1 = k := by omega
            simp only [mapNet, block3bIn, hF, hL, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, mapWire, mapEp,
              hf0, hf1, hf2, hf3, hf10, hf11, hf12, hf90, hf91, hf92, h93, hf94, hj0,
              w1, w2, w3, w4, w5, w6, w7, w8, w9,
              p3bFrontierWires, p1LayerCoreWires, p2TailWires, hj, hpk, hjeq.symm, Nat.lt_irrefl,
              List.cons_append, List.nil_append]
            have h12' : ∀ (f0 f1 f2 f3 f4 f5 c0 c1 c2 l0 l1 l2 : Wire),
                ([f0, f1, l0, c0, c1, c2, f2, f3, l1, f4, f5, l2] : List Wire).Perm
                [f0, f1, f2, f3, f4, f5, c0, c1, c2, l0, l1, l2] := by
              intro f0 f1 f2 f3 f4 f5 c0 c1 c2 l0 l1 l2
              calc [f0, f1, l0, c0, c1, c2, f2, f3, l1, f4, f5, l2]
                  ~p f0 :: f1 :: ([f2, f3] ++ [l0, c0, c1, c2, l1, f4, f5, l2]) := by
                    repeat apply List.Perm.cons
                    exact perm_middle_pull [l0, c0, c1, c2] [f2, f3] [l1, f4, f5, l2]
                _ ~p f0 :: f1 :: f2 :: f3 :: ([f4, f5] ++ [l0, c0, c1, c2, l1, l2]) := by
                    repeat apply List.Perm.cons
                    exact perm_middle_pull [l0, c0, c1, c2, l1] [f4, f5] [l2]
                _ ~p f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: ([c0, c1, c2] ++ [l0, l1, l2]) := by
                    repeat apply List.Perm.cons
                    exact perm_middle_pull [l0] [c0, c1, c2] [l1, l2]
            exact h12' ..
      refine (List.Perm.append_right frameW hW12).trans ?_
      simp only [state3b, p3ParkedWires, hj, ↓reduceIte, hsplitC, frameW]
      by_cases hlt : j + 1 < k
      · have hsplitL : p1LayersLinkRangeW k (j + 1) (k - (j + 1)) =
            p1LayerLinkWires k (j + 1) ++ p1LayersLinkRangeW k (j + 2) (k - (j + 2)) := by
          have heq : k - (j + 1) = (k - (j + 2)) + 1 := by omega
          rw [heq]; rfl
        simp only [hlt, ↓reduceIte, hsplitL]
        let P := nfShellWires k x ++ nfLayersW k j ++
          [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
            { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
            { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
              rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ] ++
          ([ { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ] ++ p2TailWires k)
        let F := p3bFrontierWires k j
        let C0 := p1LayerCoreWires k j
        let C1 := p1LayersCoreRangeW k (j + 1) (k - (j + 1))
        let L0 := p1LayerLinkWires k (j + 1)
        let L1 := p1LayersLinkRangeW k (j + 2) (k - (j + 2))
        have hP : ((F ++ C0 ++ L0) ++ (P ++ C1 ++ L1)).Perm (P ++ F ++ (C0 ++ C1) ++ (L0 ++ L1)) := by
          calc (F ++ C0 ++ L0) ++ (P ++ C1 ++ L1)
              = F ++ (C0 ++ (L0 ++ (P ++ (C1 ++ L1)))) := by simp only [List.append_assoc]
            _ ~p F ++ (C0 ++ (P ++ (L0 ++ (C1 ++ L1)))) := List.Perm.append_left _ (List.Perm.append_left _ (perm_swap_prefix _ _ _))
            _ ~p F ++ (P ++ (C0 ++ (L0 ++ (C1 ++ L1)))) := List.Perm.append_left _ (perm_swap_prefix _ _ _)
            _ ~p P ++ (F ++ (C0 ++ (L0 ++ (C1 ++ L1)))) := perm_swap_prefix _ _ _
            _ ~p P ++ (F ++ (C0 ++ (C1 ++ (L0 ++ L1)))) :=
                List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ (perm_swap_prefix _ _ _)))
            _ = P ++ F ++ (C0 ++ C1) ++ (L0 ++ L1) := by simp only [List.append_assoc]
        simpa only [P, F, C0, C1, L0, L1, List.append_assoc] using hP
      · have hzero1 : k - (j + 1) = 0 := by omega
        have hzero2 : k - (j + 2) = 0 := by omega
        simp only [hlt, ↓reduceIte, hzero1, hzero2, p1LayersCoreRangeW, p1LayersLinkRangeW, List.append_nil]
        let P0 := nfShellWires k x ++ nfLayersW k j ++
          [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
            { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
            { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
              rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ]
        let T := { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } :: p2TailWires k
        let F := p3bFrontierWires k j
        let C0 := p1LayerCoreWires k j
        have hP : ((F ++ C0 ++ T) ++ P0).Perm (P0 ++ T ++ F ++ C0) := by
          calc (F ++ C0 ++ T) ++ P0
              = (F ++ C0) ++ (T ++ P0) := by simp only [List.append_assoc]
            _ ~p (T ++ P0) ++ (F ++ C0) := List.perm_append_comm
            _ ~p (P0 ++ T) ++ (F ++ C0) := List.Perm.append_right _ List.perm_append_comm
            _ = P0 ++ T ++ F ++ C0 := by simp only [List.append_assoc]
        simpa only [P0, T, F, C0, List.cons_append, List.nil_append, List.append_assoc] using hP
  rcases exec_mapped_block (p3bActiveSet k j) hinj hb3b hsb3b (by simp [block3bOut]) hf100 hb3bRun.2 hb3bRun.1 hschedS hdisj (hpermIn.trans hpermN) with
    ⟨N', hsteps, hpermOut⟩
  refine ⟨N', hsteps, NetPerm.trans ?_ hpermOut⟩
  have h101 : f 101 = nfrcP k (j + 1) := by have := hf100 101 (by omega) (by omega); simp [nfrcP]; omega
  have h102 : f 102 = nfPNode k j := by have := hf100 102 (by omega) (by omega); unfold nfPNode; omega
  have h104 : f 104 = nfrcQ k (j + 1) := by have := hf100 104 (by omega) (by omega); simp [nfrcQ]; omega
  have h105 : f 105 = nfQNode k j := by have := hf100 105 (by omega) (by omega); unfold nfQNode; omega
  have h106 : f 106 = nfCNode k j := by have := hf100 106 (by omega) (by omega); unfold nfCNode; omega
  have h107 : f 107 = nfrcC k (j + 1) := by have := hf100 107 (by omega) (by omega); simp [nfrcC]; omega
  have h109 : f 109 = nfDNode k j := by have := hf100 109 (by omega) (by omega); unfold nfDNode; omega
  refine ⟨?_, ?_, by simp only [state3b, p3Base, block3bOut, block3bIn]; omega⟩
  · -- Output nodes perm (7 nodes from `block3bOut`)
    simp only [state3b, nfLayersN, mapNet, block3bOut, List.map_cons, List.map_nil]
    have hOut7 : (nfLayerNodes k j ++ p3bFrontierNodes k (j + 1)).Perm
        [ (nfDNode k j, cDupNeg (ivD j)), (nfCNode k j, cDupNeg pt10), (nfrcC k (j + 1), cNfrcPos),
          (nfrcQ k (j + 1), cNfrcNeg), (nfQNode k j, cDupPos (ivP j)),
          (nfrcP k (j + 1), cNfrcNeg), (nfPNode k j, cDupPos (ivP j)) ] := by
      simp only [nfLayerNodes, p3bFrontierNodes, List.cons_append, List.nil_append]
      apply List.Perm.cons; apply List.Perm.cons
      exact calc [ (nfQNode k j, cDupPos (ivP j)), (nfPNode k j, cDupPos (ivP j)),
                   (nfrcC k (j + 1), cNfrcPos), (nfrcP k (j + 1), cNfrcNeg), (nfrcQ k (j + 1), cNfrcNeg) ]
          ~p (nfrcC k (j + 1), cNfrcPos) :: [ (nfQNode k j, cDupPos (ivP j)), (nfPNode k j, cDupPos (ivP j)),
                                              (nfrcP k (j + 1), cNfrcNeg), (nfrcQ k (j + 1), cNfrcNeg) ] :=
            (perm_cons_pull _ [_, _] _).symm
        _ ~p (nfrcC k (j + 1), cNfrcPos) :: (nfrcQ k (j + 1), cNfrcNeg) ::
             [ (nfQNode k j, cDupPos (ivP j)), (nfPNode k j, cDupPos (ivP j)), (nfrcP k (j + 1), cNfrcNeg) ] :=
            List.Perm.cons _ (perm_cons_pull _ [_, _, _] []).symm
        _ ~p (nfrcC k (j + 1), cNfrcPos) :: (nfrcQ k (j + 1), cNfrcNeg) :: (nfQNode k j, cDupPos (ivP j)) ::
             [ (nfrcP k (j + 1), cNfrcNeg), (nfPNode k j, cDupPos (ivP j)) ] :=
            List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap ..)))
    let A := nfShellNodes k x ++ nfLayersN k j
    let P := p3ParkedNodes k
    let R := p1LayersRangeN k (j + 1) (k - (j + 1))
    have hP : (A ++ nfLayerNodes k j ++ P ++ p3bFrontierNodes k (j + 1) ++ R).Perm
        ((nfLayerNodes k j ++ p3bFrontierNodes k (j + 1)) ++ (A ++ P ++ R)) := by
      calc A ++ nfLayerNodes k j ++ P ++ p3bFrontierNodes k (j + 1) ++ R
          = A ++ (nfLayerNodes k j ++ (P ++ (p3bFrontierNodes k (j + 1) ++ R))) := by simp only [List.append_assoc]
        _ ~p A ++ (nfLayerNodes k j ++ (p3bFrontierNodes k (j + 1) ++ (P ++ R))) :=
            List.Perm.append_left _ (List.Perm.append_left _ (perm_swap_prefix _ _ _))
        _ = A ++ ((nfLayerNodes k j ++ p3bFrontierNodes k (j + 1)) ++ (P ++ R)) := by simp only [List.append_assoc]
        _ ~p (nfLayerNodes k j ++ p3bFrontierNodes k (j + 1)) ++ (A ++ (P ++ R)) := perm_swap_prefix _ _ _
        _ = (nfLayerNodes k j ++ p3bFrontierNodes k (j + 1)) ++ (A ++ P ++ R) := by simp only [List.append_assoc]
    simpa only [A, P, R, List.append_assoc] using hP.trans (List.Perm.append_right _ hOut7)
  · -- Output wires perm (12 wires from `block3bOut`)
    have hOut12 : (nfLayerWires k j ++ p3bFrontierWires k (j + 1)).Perm
        (mapNet f (p3Base k j + ((block3bOut isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9).nextId -
          (block3bIn isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9).nextId))
          (block3bOut isF isL (ivD j) (ivP j) w1 w2 w3 w4 w5 w6 w7 w8 w9)).wires := by
      have h12 : ∀ (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Wire),
          ([a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5] : List Wire).Perm
          [a0, a1, a2, a3, b1, b0, b5, a4, b4, b3, a5, b2] := by
        intro a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
        apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
        calc [a4, a5, b0, b1, b2, b3, b4, b5]
            ~p b1 :: [a4, a5, b0, b2, b3, b4, b5] := (perm_cons_pull b1 [a4, a5, b0] _).symm
          _ ~p b1 :: b0 :: [a4, a5, b2, b3, b4, b5] := List.Perm.cons _ (perm_cons_pull b0 [a4, a5] _).symm
          _ ~p b1 :: b0 :: b5 :: [a4, a5, b2, b3, b4] := List.Perm.cons _ (List.Perm.cons _ (perm_cons_pull b5 [a4, a5, b2, b3, b4] []).symm)
          _ ~p b1 :: b0 :: b5 :: a4 :: b4 :: [a5, b2, b3] := by
              repeat apply List.Perm.cons
              exact (perm_cons_pull b4 [a5, b2, b3] []).symm
          _ ~p b1 :: b0 :: b5 :: a4 :: b4 :: b3 :: [a5, b2] := by
              repeat apply List.Perm.cons
              exact (perm_cons_pull b3 [a5, b2] []).symm
      have hRevX0p : ropeRev (ropeRev x0p) = x0p := rfl
      have hRevWB1 : ropeRev wB1 = .rev wB1 := rfl
      have hRevRevWB1 : ropeRev (.rev wB1) = wB1 := rfl
      have hRevPrev : ropeRev (ropeRev (wPrevSpine j)) = wPrevSpine j := ropeRev_invol_of_norm (ropeNorm_wPrevSpine j)
      by_cases hj0 : j = 0
      · subst hj0
        have hlt : 0 + 1 < k := by omega
        have hF : isF = true := rfl
        have hL : isL = false := beq_eq_false_iff_ne.mpr (by omega)
        have h95 := hf95 hlt
        simp only [nfLayerWires, p3bFrontierWires, mapNet, block3bOut, hF, hL, hlt,
          Bool.false_eq_true, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
          List.map_cons, List.map_nil, mapWire, mapEp,
          h101, h102, h104, h105, h106, h107, h109, hf90, hf91, hf92, hf94, h95,
          w1, w2, w3, w4, w5, w6, w7, w8, w9, hRevX0p, hRevRevWB1, List.cons_append, List.nil_append]
        exact h12 ..
      · by_cases hlt : j + 1 < k
        · have hF : isF = false := beq_eq_false_iff_ne.mpr hj0
          have hL : isL = false := beq_eq_false_iff_ne.mpr (by omega)
          have h93 := hf93 hj0
          have h95 := hf95 hlt
          simp only [nfLayerWires, p3bFrontierWires, mapNet, block3bOut, hF, hL, hj0, hlt,
            Bool.false_eq_true, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
            List.map_cons, List.map_nil, mapWire, mapEp,
            h101, h102, h104, h105, h106, h107, h109, hf90, hf91, hf92, h93, hf94, h95,
            w1, w2, w3, w4, w5, w6, w7, w8, w9, hRevWB1, hRevRevWB1, hRevPrev, List.cons_append, List.nil_append]
          exact h12 ..
        · have hF : isF = false := beq_eq_false_iff_ne.mpr hj0
          have hL : isL = true := beq_iff_eq.mpr (by omega)
          have h93 := hf93 hj0
          simp only [nfLayerWires, p3bFrontierWires, mapNet, block3bOut, hF, hL, hj0, hlt,
            Bool.false_eq_true, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
            List.map_cons, List.map_nil, mapWire, mapEp,
            h101, h102, h104, h105, h106, h107, h109, hf90, hf91, hf92, h93, hf94,
            w1, w2, w3, w4, w5, w6, w7, w8, w9, hRevWB1, hRevPrev, List.cons_append, List.nil_append]
          exact h12 ..
    simp only [state3b, nfLayersW, p3ParkedWires]
    let A := nfShellWires k x ++ nfLayersW k j
    let P := [ { src := .port (nfrcBodyQ k) 1, dst := .port (lamQ' k) 2, rope := .id },
               { src := .port (appQ' k) 2, dst := .port (nfrcTail k) 1, rope := .id },
               { src := .port (nfrcTail k) 0, dst := .port (fTail k k) 0,
                 rope := ropeRev (w2AppQArg (wChain k) (wTailRev false)) } ] ++
             (if j + 1 < k then
               [ { src := .port (nfrcBodyQ k) 0, dst := .port (cNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ] ++
               p2TailWires k else [])
    let R := p1LayersCoreRangeW k (j + 1) (k - (j + 1)) ++ p1LayersLinkRangeW k (j + 2) (k - (j + 2))
    have hP : (A ++ nfLayerWires k j ++ P ++ p3bFrontierWires k (j + 1) ++ R).Perm
        ((nfLayerWires k j ++ p3bFrontierWires k (j + 1)) ++ (A ++ P ++ R)) := by
      calc A ++ nfLayerWires k j ++ P ++ p3bFrontierWires k (j + 1) ++ R
          = A ++ (nfLayerWires k j ++ (P ++ (p3bFrontierWires k (j + 1) ++ R))) := by simp only [List.append_assoc]
        _ ~p A ++ (nfLayerWires k j ++ (p3bFrontierWires k (j + 1) ++ (P ++ R))) :=
            List.Perm.append_left _ (List.Perm.append_left _ (perm_swap_prefix _ _ _))
        _ = A ++ ((nfLayerWires k j ++ p3bFrontierWires k (j + 1)) ++ (P ++ R)) := by simp only [List.append_assoc]
        _ ~p (nfLayerWires k j ++ p3bFrontierWires k (j + 1)) ++ (A ++ (P ++ R)) := perm_swap_prefix _ _ _
        _ = (nfLayerWires k j ++ p3bFrontierWires k (j + 1)) ++ (A ++ P ++ R) := by simp only [List.append_assoc]
    simpa only [A, P, R, List.append_assoc] using hP.trans (List.Perm.append_right _ hOut12)

/-- **Phase 3b Full Inductive Reduction (`phase3b_steps` `[机证]`):** `6 * j` steps, `dc = 0`. -/
theorem phase3b_steps (k x : Nat) (hk : k ≥ 2) {N3a : S8S10Net} (h0 : NetPerm (state3b k x 0) N3a) :
    ∀ j, j ≤ k →
      ∃ N, S8S10Steps N3a N { uCommits := 6 * j, dupComm := 0 } ∧ NetPerm (state3b k x j) N := by
  intro j
  induction j with
  | zero => intro _; exact ⟨N3a, .refl _, h0⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨Nj, hstepsJ, hpermJ⟩
    rcases phase3b_layer_step k x j hk (by omega) hpermJ with ⟨Nnext, hstepsL, hpermL⟩
    have htr := hstepsJ.trans hstepsL
    dsimp only [TraceStats.add] at htr
    have heq : ({ uCommits := 6 * j + 6, dupComm := 0 + 0 } : TraceStats) =
        { uCommits := 6 * (j + 1), dupComm := 0 } := by congr 1 <;> omega
    rw [heq] at htr
    exact ⟨Nnext, htr, hpermL⟩

/-! ### Phase 3c Theorem (`phase3c_steps`: `4` steps, `dc = 0`, `state3b k x k →* nfNet k x`) -/

def p3cTbl (k : Nat) : List (Nat × Nat) :=
  [ (0, fTail k k), (10, nfrcTail k), (11, nfrcC k k), (12, nfrcBodyQ k),
    (13, nfrcP k k), (14, nfrcQ k k),
    (90, appQ' k), (91, nfCNode k (k - 1)), (92, lamQ' k),
    (93, nfPNode k (k - 1)), (94, nfQNode k (k - 1)) ]

theorem phase3c_steps (k : Nat) (x : Fin (2 ^ k)) (hk : k ≥ 2)
    {N3b : S8S10Net} (hperm3b : NetPerm (state3b k x.val k) N3b) :
    ∃ Nf, S8S10Steps N3b Nf { uCommits := 4, dupComm := 0 } ∧ NetPerm (nfNet k x) Nf := by
  have hk0 : k ≠ 0 := by omega
  let f := lookupMap (p3cTbl k) (70 * k + 62) (1000 * k + 1000)
  have hnd : (p3cTbl k).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
    unfold p3cTbl
    apply pairwise_key_val_of (by simp only [List.map_cons, List.map_nil]; decide)
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
      fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, appQ', nfCNode, lamQ', nfPNode, nfQNode,
      hk0, ↓reduceIte, p1Base, p3Base]
    repeat' constructor <;> omega
  have hbounds : ∀ p ∈ p3cTbl k,
      p.1 < 100 ∧ p.2 < 1000 * k + 1000 ∧ (p.2 < 70 * k + 62 ∨ 70 * k + 62 + (110 - 100) ≤ p.2) := by
    intro p hp
    simp only [p3cTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, appQ', nfCNode, lamQ', nfPNode, nfQNode,
        hk0, ↓reduceIte, p1Base, p3Base] <;> omega
  have hinj := lookupMap_inj (M := 110) hnd hbounds (by omega)
  have hf100 : ∀ u, 100 ≤ u → u < 110 → f u = 70 * k + 62 + (u - 100) := fun u hu _ => lookupMap_ge100 _ _ _ u hu
  have hf0 : f 0 = fTail k k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf10 : f 10 = nfrcTail k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf11 : f 11 = nfrcC k k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf12 : f 12 = nfrcBodyQ k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf13 : f 13 = nfrcP k k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf14 : f 14 = nfrcQ k k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf90 : f 90 = appQ' k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf91 : f 91 = nfCNode k (k - 1) := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf92 : f 92 = lamQ' k := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf93 : f 93 = nfPNode k (k - 1) := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  have hf94 : f 94 = nfQNode k (k - 1) := lookupMap_mem hnd (by omega) (by simp [p3cTbl])
  let w1 := ropeRev (w2AppQArg (wChain k) (wTailRev false))
  let w2 := ropeRev (w2BodyQ (wChain k) (.rev wB1))
  let w3 := ropeRev (wPrevSpine k)
  let w4 := ropeRev (wPrevSpine k)
  have hN1 : RopeNorm (w2AppQArg (wChain k) (wTailRev false)) :=
    ropeNorm_w2AppQArg (ropeNorm_wChain k) (ropeNorm_wTailRev false)
  have hN2 : RopeNorm w2 := ropeNorm_ropeRev (ropeNorm_w2BodyQ (ropeNorm_wChain k) ropeNorm_rev_wB1)
  have hN3 : RopeNorm w3 := ropeNorm_ropeRev (ropeNorm_wPrevSpine k)
  have hb3cRun := block3c_run (dupTailPt k) w1 w2 w3 w4 hN2 hN3 hN3
  have hb3c : NetBounded 110 (block3cIn (dupTailPt k) w1 w2 w3 w4) := netBounded_of_check rfl
  have hsb3c : ∀ pq ∈ block3cSched, pq.1 < 110 ∧ pq.2 < 110 := by decide
  let S : Nat → Prop := fun u =>
    u = fTail k k ∨ u = nfrcTail k ∨ u = nfrcC k k ∨ u = nfrcBodyQ k ∨ u = nfrcP k k ∨ u = nfrcQ k k ∨
    (70 * k + 62 ≤ u ∧ u < 70 * k + 65)
  have hschedS : ∀ pq ∈ block3cSched, S (f pq.1) ∧ S (f pq.2) := by
    have h101 := hf100 101 (by omega) (by omega)
    have h102 := hf100 102 (by omega) (by omega)
    intro pq hpq
    simp only [block3cSched, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl hf10), Or.inl hf0⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hf11)), Or.inr (Or.inr (Or.inr (Or.inl hf12)))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h101]; omega, by rw [h101]; omega⟩))))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf13))))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h102]; omega, by rw [h102]; omega⟩))))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf14)))))⟩
  let frameN := nfShellNodes k x.val ++ nfLayersN k k
  let frameW := nfShellWires k x.val ++ nfLayersW k k
  have hnotS_layer : ∀ r < k, ¬ S (nfCNode k r) ∧ ¬ S (nfDNode k r) ∧ ¬ S (nfPNode k r) ∧ ¬ S (nfQNode k r) := by
    intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte,
        nfCNode, nfDNode, nfPNode, nfQNode, p1Base, p3Base] at hSu; omega)
  have hdisj : NetDisjointFrom S frameN frameW := by
    have hSh : NetDisjointFrom S (nfShellNodes k x.val) (nfShellWires k x.val) := by
      refine ⟨?_, ?_⟩
      · intro p hp; simp only [nfShellNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base,
            t1_2', t0_2', appP2', t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP'] at hSu; omega)
      · intro w hw; simp only [nfShellWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨fun _ _ h => by cases h <;> (intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base,
                    t1_2', t0_2', appP2', t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP'] at hSu; omega),
                 fun _ _ h => by cases h <;> (intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base,
                    t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP'] at hSu; omega)⟩
    have hNfL : ∀ m ≤ k, NetDisjointFrom S (nfLayersN k m) (nfLayersW k m) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
      | succ m ih =>
        have hcur : NetDisjointFrom S (nfLayerNodes k m) (nfLayerWires k m) := by
          have hmL := hnotS_layer m (by omega)
          refine ⟨?_, ?_⟩
          · intro p hp; simp only [nfLayerNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hmL.2.1
            · exact hmL.1
            · exact hmL.2.2.2
            · exact hmL.2.2.1
          · intro w hw; simp only [nfLayerWires, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ _ h => by cases h; exact hmL.2.2.2, fun _ _ h => by cases h; exact hmL.2.1⟩
            · exact ⟨fun _ _ h => by cases h; exact hmL.2.2.1, fun _ _ h => by cases h; exact hmL.2.1⟩
            · exact ⟨fun _ _ h => by cases h; exact hmL.2.1, fun _ _ h => by cases h; exact hmL.1⟩
            · refine ⟨fun _ _ h => by cases h; exact hmL.1, fun _ _ h => ?_⟩
              cases m with
              | zero => simp only [↓reduceIte] at h; cases h; intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base, appP2'] at hSu; omega
              | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hnotS_layer r (by omega)).1
            · refine ⟨fun _ _ h => by cases h; exact hmL.2.2.2, fun _ _ h => ?_⟩
              cases m with
              | zero => simp only [↓reduceIte] at h; cases h; intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base, appP2'] at hSu; omega
              | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hnotS_layer r (by omega)).2.2.2
            · refine ⟨fun _ _ h => by cases h; exact hmL.2.2.1, fun _ _ h => ?_⟩
              cases m with
              | zero => simp only [↓reduceIte] at h; cases h; intro hSu; simp only [S, fTail, nfrcTail, nfrcC, nfrcBodyQ, nfrcP, nfrcQ, hk0, ↓reduceIte, p1Base, p3Base, appP1'] at hSu; omega
              | succ r => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h; cases h; exact (hnotS_layer r (by omega)).2.2.1
        exact netDisjointFrom_append (ih (by omega)) hcur
    exact netDisjointFrom_append hSh (hNfL k (Nat.le_refl k))
  have hzero1 : k - k = 0 := Nat.sub_self k
  have hzero2 : k - (k + 1) = 0 := by omega
  have hpermIn : NetPerm
      ⟨(mapNet f (70 * k + 62) (block3cIn (dupTailPt k) w1 w2 w3 w4)).nodes ++ frameN,
       (mapNet f (70 * k + 62) (block3cIn (dupTailPt k) w1 w2 w3 w4)).wires ++ frameW,
       70 * k + 62⟩ (state3b k x.val k) := by
    refine ⟨?_, ?_, by simp only [state3b, p3Base]; omega⟩
    · simp only [mapNet, block3cIn, List.map_cons, List.map_nil, hf0, hf10, hf11, hf12, hf13, hf14,
        frameN, state3b, p3ParkedNodes, p3bFrontierNodes, hzero1, p1LayersRangeN, List.append_nil]
      rw [List.append_assoc (nfShellNodes k x.val ++ nfLayersN k k)]
      refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
      simp only [List.cons_append, List.nil_append]
      exact calc [ (fTail k k, cDupNeg (dupTailPt k)), (nfrcTail k, cNfrcPos), (nfrcC k k, cNfrcPos),
                   (nfrcBodyQ k, cNfrcNeg), (nfrcP k k, cNfrcNeg), (nfrcQ k k, cNfrcNeg) ]
          ~p (nfrcBodyQ k, cNfrcNeg) :: [ (fTail k k, cDupNeg (dupTailPt k)), (nfrcTail k, cNfrcPos),
                                          (nfrcC k k, cNfrcPos), (nfrcP k k, cNfrcNeg), (nfrcQ k k, cNfrcNeg) ] :=
            (perm_cons_pull _ [_, _, _] _).symm
        _ ~p (nfrcBodyQ k, cNfrcNeg) :: (nfrcTail k, cNfrcPos) :: [ (fTail k k, cDupNeg (dupTailPt k)),
                                          (nfrcC k k, cNfrcPos), (nfrcP k k, cNfrcNeg), (nfrcQ k k, cNfrcNeg) ] :=
            List.Perm.cons _ (List.Perm.swap ..)
    · simp only [mapNet, block3cIn, List.map_cons, List.map_nil, mapWire, mapEp,
        hf0, hf10, hf11, hf12, hf13, hf14, hf90, hf91, hf92, hf93, hf94, w1, w2, w3, w4,
        frameW, state3b, p3ParkedWires, p3bFrontierWires, hzero1, hzero2,
        p1LayersCoreRangeW, p1LayersLinkRangeW, List.append_nil, Nat.lt_irrefl, hk0, ↓reduceIte]
      rw [List.append_assoc (nfShellWires k x.val ++ nfLayersW k k)]
      refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
      simp only [List.cons_append, List.nil_append]
      have h9 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Wire),
          ([a1, a2, a3, a0, a4, a5, a6, a7, a8] : List Wire).Perm [a0, a1, a2, a3, a4, a5, a6, a7, a8] :=
        fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => (perm_cons_pull a0 [a1, a2, a3] _).symm
      exact h9 ..
  rcases exec_mapped_block S hinj hb3c hsb3c (by simp [block3cOut]) hf100 hb3cRun.2 hb3cRun.1 hschedS hdisj (hpermIn.trans hperm3b) with
    ⟨Nf, hsteps, hpermOut⟩
  refine ⟨Nf, hsteps, NetPerm.trans ?_ hpermOut⟩
  have hRevW1 : ropeRev w1 = w2AppQArg (wChain k) (wTailRev false) := ropeRev_invol_of_norm hN1
  have hRevW2 : ropeRev w2 = w2BodyQ (wChain k) (.rev wB1) :=
    ropeRev_invol_of_norm (ropeNorm_w2BodyQ (ropeNorm_wChain k) ropeNorm_rev_wB1)
  refine ⟨?_, ?_, by simp only [nfNet, block3cOut, block3cIn]⟩
  · simp only [nfNet, mapNet, block3cOut, List.map_cons, List.map_nil, frameN]
    exact List.perm_append_comm
  · simp only [nfNet, nfTailWires, mapNet, block3cOut, List.map_cons, List.map_nil, mapWire, mapEp,
      hRevW1, hRevW2, w3, w4, frameW]
    exact List.perm_append_comm

/-! ### 4D. Headline In-Kernel S8S10 Theorems for ALL `k ≥ 2` (`[机证]`) -/

/-- A wire is a principal-to-principal redex iff BOTH endpoints have port slot `0`. -/
def isPort0 : Endpoint → Bool
  | .port _ 0 => true
  | _ => false

theorem no_active_pair_of_no_port0_wire {n : S8S10Net}
    (h : ∀ w ∈ n.wires, !(isPort0 w.src && isPort0 w.dst)) : isHalted n := by
  intro w hw hact
  have hno := h w hw
  cases hs : w.src <;> cases hd : w.dst <;> simp only [hs, hd, isPort0] at hact hno
  case port.port u1 s1 u2 s2 =>
    cases s1 <;> cases s2 <;> cases hact <;> cases hno
  all_goals cases hact

theorem isHalted_of_netPerm {n1 n2 : S8S10Net} (hp : NetPerm n1 n2)
    (h : ∀ w ∈ n1.wires, !(isPort0 w.src && isPort0 w.dst)) : isHalted n2 :=
  no_active_pair_of_no_port0_wire (fun w hw => h w (hp.2.1.symm.subset hw))

theorem nfNet_no_port0_wire (k : Nat) (x : Fin (2 ^ k)) :
    ∀ w ∈ (nfNet k x).wires, !(isPort0 w.src && isPort0 w.dst) := by
  have hL : ∀ m, ∀ w ∈ nfLayersW k m, !(isPort0 w.src && isPort0 w.dst) := by
    intro m
    induction m with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact ih w h1
      · simp only [nfLayerWires, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · cases m <;> rfl
        · cases m <;> rfl
        · cases m <;> rfl
  intro w hw
  simp only [nfNet] at hw
  rcases List.mem_append.mp hw with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · simp only [nfShellWires, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact hL k w h2
  · simp only [nfTailWires, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl <;> rfl

/-- **Headline Theorem 4.1 (`theorem_binSel_s8s10_linear_steps` `[机证]`):**
    For ALL `k ≥ 2` and ALL `x : Fin (2 ^ k)`, compiling the pure closed de Bruijn term
    `binSelTerm k x.val` directly to S8S10 (`compileBinSel k x`) reduces in EXACTLY
    `u(k) = 33 * k + 26` native S8S10 steps (`2 * k` `dupComm`) to a halted S8S10 net `nf`
    `NetPerm`-equivalent to the closed-form normal form `nfNet k x`! -/
theorem theorem_binSel_s8s10_linear_steps (k : Nat) (x : Fin (2 ^ k)) (hk : k ≥ 2) :
    ∃ nf, S8S10Steps (compileBinSel k x) nf { uCommits := 33 * k + 26, dupComm := 2 * k } ∧
      NetPerm nf (nfNet k x) ∧ isHalted nf := by
  unfold compileBinSel
  rcases phase0_steps k x.val hk with ⟨N0, hs0, hp0⟩
  rcases phase1_steps k x.val hk hp0 k (Nat.le_refl k) with ⟨N1, hs1, hp1⟩
  rcases phase2_steps k x.val hk hp1 with ⟨N2, hs2, hp2⟩
  rcases phase3a_steps k x.val hk hp2 with ⟨N3a, hs3a, hp3a⟩
  rcases phase3b_steps k x.val hk hp3a k (Nat.le_refl k) with ⟨N3b, hs3b, hp3b⟩
  rcases phase3c_steps k x hk hp3b with ⟨Nf, hs3c, hp3c⟩
  have hall := ((((hs0.trans hs1).trans hs2).trans hs3a).trans hs3b).trans hs3c
  dsimp only [TraceStats.add] at hall
  have htr : ({ uCommits := 5 + 27 * k + 3 + 14 + 6 * k + 4, dupComm := 0 + 2 * k + 0 + 0 + 0 + 0 } : TraceStats) =
      { uCommits := 33 * k + 26, dupComm := 2 * k } := by congr 1 <;> omega
  rw [htr] at hall
  exact ⟨Nf, hall, hp3c.symm, isHalted_of_netPerm hp3c (nfNet_no_port0_wire k x)⟩

/-- **Headline Theorem 4.2 (`theorem_binSel_s8s10_identical_uncolored_topology` `[机证]`):**
    For ALL `k ≥ 2` and ALL `x y : Fin (2 ^ k)`:
    the halted S8S10 nets `nfNet k x` and `nfNet k y` have **100% IDENTICAL uncolored graph topology**
    (`uncoloredTopo (nfNet k x) = uncoloredTopo (nfNet k y)`), with EXACTLY `4 * k + 13` nodes and
    `6 * k + 18` wires! -/
theorem theorem_binSel_s8s10_identical_uncolored_topology (k : Nat) (x y : Fin (2 ^ k)) :
    uncoloredTopo (nfNet k x) = uncoloredTopo (nfNet k y) ∧
    (nfNet k x).nodes.length = 4 * k + 13 ∧
    (nfNet k x).wires.length = 6 * k + 18 := by
  have hLenN : ∀ m, (nfLayersN k m).length = 4 * m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [nfLayersN, nfLayerNodes, ih]; omega
  have hLenW : ∀ m, (nfLayersW k m).length = 6 * m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [nfLayersW, nfLayerWires, ih]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [uncoloredTopo, nfNet, nfShellNodes, nfShellWires]
  · simp [nfNet, nfShellNodes, hLenN]
  · simp [nfNet, nfShellWires, nfTailWires, hLenW]

/-- Fixed `B = 4` varying star region around `starId k = 58 * k + 44` (`1` `dupPos` node + `3` incident wires). -/
def isStarNode (k : Nat) (p : Nat × Cell) : Bool := p.1 == starId k

def isStarEp (k : Nat) : Endpoint → Bool
  | .port u _ => u == starId k
  | .root => false

def isStarWire (k : Nat) (w : Wire) : Bool :=
  isStarEp k w.src || isStarEp k w.dst

/-- **Headline Theorem 4.3 (`theorem_binSel_s8s10_exact_B4_varying_region` `[机证]`):**
    For ALL `k ≥ 2` and ALL `x y : Fin (2 ^ k)`:
    1. Exactly `1` node in `nfNet k x` lies inside the varying star (`starId k = 58 * k + 44`),
    2. Exactly `3` wires in `nfNet k x` are incident to `starId k`,
    3. Total varying elements = `1 + 3 = 4` (`B = 4` constant cut!),
    4. ALL `4 * k + 12` non-star nodes are syntactically identical (ID, tag, `iv`) in `nfNet k x` and `nfNet k y`,
    5. ALL `6 * k + 15` non-star wires are syntactically identical (endpoints AND Pure-`F+` `Rope`) in `nfNet k x` and `nfNet k y`! -/
theorem theorem_binSel_s8s10_exact_B4_varying_region (k : Nat) (hk : k ≥ 2) (x y : Fin (2 ^ k)) :
    ((nfNet k x).nodes.filter (isStarNode k)).length = 1 ∧
    ((nfNet k x).wires.filter (isStarWire k)).length = 3 ∧
    ((nfNet k x).nodes.filter (fun p => !isStarNode k p) = (nfNet k y).nodes.filter (fun p => !isStarNode k p)) ∧
    ((nfNet k x).wires.filter (fun w => !isStarWire k w) = (nfNet k y).wires.filter (fun w => !isStarWire k w)) := by
  have hNeShell : (t1_2' k ≠ starId k) ∧ (t0_2' k ≠ starId k) ∧ (appP2' k ≠ starId k) ∧
      (t1_1' k ≠ starId k) ∧ (t1_0' k ≠ starId k) ∧ (t0_1' k ≠ starId k) ∧ (t0_0' k ≠ starId k) ∧
      (appQ' k ≠ starId k) ∧ (appP1' k ≠ starId k) ∧ (lamQ' k ≠ starId k) ∧ (lamP' k ≠ starId k) ∧
      (tailId k ≠ starId k) := by
    unfold t1_2' t0_2' appP2' t1_1' t1_0' t0_1' t0_0' appQ' appP1' lamQ' lamP' tailId starId; omega
  have hNoLayerN : ∀ m, (nfLayersN k m).filter (isStarNode k) = [] := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [nfLayersN, List.filter_append, ih, List.nil_append]
      have h1 : nfDNode k m ≠ starId k := by unfold nfDNode p3Base starId; omega
      have h2 : nfCNode k m ≠ starId k := by unfold nfCNode p3Base starId; omega
      have h3 : nfQNode k m ≠ starId k := by unfold nfQNode p3Base starId; omega
      have h4 : nfPNode k m ≠ starId k := by unfold nfPNode p3Base starId; omega
      simp [nfLayerNodes, isStarNode, h1, h2, h3, h4]
  have hNoLayerW : ∀ m, (nfLayersW k m).filter (isStarWire k) = [] := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [nfLayersW, List.filter_append, ih, List.nil_append]
      have h1 : nfDNode k m ≠ starId k := by unfold nfDNode p3Base starId; omega
      have h2 : nfCNode k m ≠ starId k := by unfold nfCNode p3Base starId; omega
      have h3 : nfQNode k m ≠ starId k := by unfold nfQNode p3Base starId; omega
      have h4 : nfPNode k m ≠ starId k := by unfold nfPNode p3Base starId; omega
      cases m with
      | zero =>
        simp [nfLayerWires, isStarWire, isStarEp, h1, h2, h3, h4, hNeShell.2.2.1, hNeShell.2.2.2.2.2.2.2.2.1]
      | succ r =>
        have h2r : nfCNode k r ≠ starId k := by unfold nfCNode p3Base starId; omega
        have h3r : nfQNode k r ≠ starId k := by unfold nfQNode p3Base starId; omega
        have h4r : nfPNode k r ≠ starId k := by unfold nfPNode p3Base starId; omega
        simp [nfLayerWires, isStarWire, isStarEp, h1, h2, h3, h4, h2r, h3r, h4r]
  have hNoTailW : (nfTailWires k).filter (isStarWire k) = [] := by
    have h2 : nfCNode k (k - 1) ≠ starId k := by unfold nfCNode p3Base starId; omega
    have h3 : nfQNode k (k - 1) ≠ starId k := by unfold nfQNode p3Base starId; omega
    have h4 : nfPNode k (k - 1) ≠ starId k := by unfold nfPNode p3Base starId; omega
    simp [nfTailWires, isStarWire, isStarEp, h2, h3, h4, hNeShell.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nfNet, List.filter_append, hNoLayerN, nfShellNodes, isStarNode,
      hNeShell.1, hNeShell.2.1, hNeShell.2.2.1, hNeShell.2.2.2.1, hNeShell.2.2.2.2.1,
      hNeShell.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.2.2]
  · simp [nfNet, List.filter_append, hNoLayerW, hNoTailW, nfShellWires, isStarWire, isStarEp,
      hNeShell.1, hNeShell.2.1, hNeShell.2.2.1, hNeShell.2.2.2.1, hNeShell.2.2.2.2.1,
      hNeShell.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.2.2.1]
  · simp [nfNet, nfShellNodes, isStarNode,
      hNeShell.1, hNeShell.2.1, hNeShell.2.2.1, hNeShell.2.2.2.1, hNeShell.2.2.2.2.1,
      hNeShell.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.2.2]
  · simp [nfNet, List.filter_append, nfShellWires, isStarWire, isStarEp,
      hNeShell.1, hNeShell.2.1, hNeShell.2.2.1, hNeShell.2.2.2.1, hNeShell.2.2.2.2.1,
      hNeShell.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.1, hNeShell.2.2.2.2.2.2.2.2.2.1,
      hNeShell.2.2.2.2.2.2.2.2.2.2.1]

/-! ============================================================================
    PART 5 — Direct S8S10 Context Readback Distinguishability &
             Zero-Gap Unconditional Impossibility of Representation-Independent
             `Model W3` on Pure Closed UTLC (`[机证]`)
    ============================================================================ -/

/-! ### 5A. Exact Backbone Rope Closed Forms & `starDupPt` Injectivity -/

/-- Canonical prepend of `true` onto a canonical bit-stack (preserves `[]` as `[]`). -/
def cons1 : List Bool → List Bool
  | [] => []
  | b :: rest => true :: b :: rest

theorem stripOnes_cons1 {bs : List Bool} (hc : stripOnes bs = bs) :
    stripOnes (cons1 bs) = cons1 bs := by
  cases bs with
  | nil => rfl
  | cons b rest => exact stripOnes_cons_true_of_ne_nil (by simp) hc

theorem stripOnes_cons_false_cons1 {bs : List Bool} (hc : stripOnes bs = bs) :
    stripOnes (false :: cons1 bs) = false :: cons1 bs :=
  stripOnes_cons_false_of_canon (stripOnes_cons1 hc)

/-- Layer-`m` wire ropes of `nfNet k x` (independent of `k` and `x`!). -/
def wCIn (m : Nat) : Rope := if m = 0 then x0p else .rev wB1
def wPQIn (m : Nat) : Rope := if m = 0 then ropeRev wTInit else wPrevSpine m
def wToPM (m : Nat) : Rope := ropeRev (wPQIn m)
def wP1D1 (m : Nat) : Rope := ropeRev (wPrevSpine (m + 1))

def netLoopRope : Nat → Rope
  | 0 => .id
  | m + 1 =>
    let half2 := ropeCat (ropeCat (wCIn m) (netLoopRope m)) (wToPM m)
    ropeCat (ropeCat (ropeCat half2 (wP1D1 m)) (wTailOut (m == 0))) half2

def half2Rope (m : Nat) : Rope :=
  ropeCat (ropeCat (wCIn m) (netLoopRope m)) (wToPM m)

def postDRope (m : Nat) : Rope :=
  ropeCat (wTailOut (m == 0)) (half2Rope m)

def postCall1Rope (m : Nat) : Rope :=
  ropeCat (ropeCat (wToPM m) (wP1D1 m)) (postDRope m)

def wToStar (m : Nat) : Rope :=
  ropeCat (ropeRev (wPrevSpine m)) (wTailRev (m == 1))

theorem stripOnes_cons_true_cons (b : Bool) (rest : List Bool)
    (hc : stripOnes (b :: rest) = b :: rest) :
    stripOnes (true :: b :: rest) = true :: b :: rest :=
  stripOnes_cons_true_of_ne_nil (List.cons_ne_nil b rest) hc

theorem evalStepFwd_eq_f (m : Nat) (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalStepFwd m ⟨m, false :: bs, hc⟩ = ⟨m, bs, canon_of_cons_false hc⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_cons1 (m : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalStepFwd m ⟨m, cons1 bs, stripOnes_cons1 hc⟩ = ⟨m + 1, bs, hc⟩ := by
  cases bs <;> simp [cons1, evalStepFwd]

theorem evalStepBwd_eq (m : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalStepBwd m ⟨m, bs, hc⟩ = ⟨m, false :: bs, stripOnes_cons_false_of_canon hc⟩ := by
  apply CanonPoint.ext' <;> simp [evalStepBwd, stripOnes_cons_false_of_canon hc]

theorem evalStepBwd_succ (m : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalStepBwd m ⟨m + 1, bs, hc⟩ = ⟨m, cons1 bs, stripOnes_cons1 hc⟩ := by
  have hlt : ¬ (m + 1 < m) := by omega
  cases bs with
  | nil => apply CanonPoint.ext' <;> simp [cons1, evalStepBwd, hlt, stripOnes]
  | cons b rest =>
    apply CanonPoint.ext' <;> simp [cons1, evalStepBwd, hlt, stripOnes_cons_true_cons b rest hc]

theorem evalStepFwd_gt {m k : Nat} {bs : List Bool} {hc : stripOnes bs = bs} (h : m < k) :
    evalStepFwd m ⟨k, bs, hc⟩ = ⟨k + 1, bs, hc⟩ := by
  have h1 : ¬ (k < m) := by omega
  have h2 : k ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_gt {m k : Nat} {bs : List Bool} {hc : stripOnes bs = bs} (h : m < k) :
    evalStepBwd m ⟨k + 1, bs, hc⟩ = ⟨k, bs, hc⟩ := by
  have h1 : ¬ (k + 1 < m) := by omega
  have h2 : k + 1 ≠ m := by omega
  have h3 : k ≠ m := by omega
  simp [evalStepBwd, h1, h2, h3]

theorem evalRope_lift1_succ (r : Rope) (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.lift 1 r) ⟨n + 1, bs, hc⟩ =
      ⟨(evalRope r ⟨n, bs, hc⟩).slot + 1, (evalRope r ⟨n, bs, hc⟩).stk, (evalRope r ⟨n, bs, hc⟩).canon⟩ := by
  simp [evalRope]

theorem evalRope_rev_lift1_succ (r : Rope) (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev (.lift 1 r)) ⟨n + 1, bs, hc⟩ =
      ⟨(evalRope (.rev r) ⟨n, bs, hc⟩).slot + 1, (evalRope (.rev r) ⟨n, bs, hc⟩).stk, (evalRope (.rev r) ⟨n, bs, hc⟩).canon⟩ := by
  simp [evalRope, evalRope.evalRopeInv]

theorem eval_wTInit_ge2 (s : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope wTInit ⟨s + 2, bs, hc⟩ = ⟨s + 2, bs, hc⟩ := by
  simp only [wTInit, x1p, x0m, evalRope, evalRope.evalRopeInv, iterStep]
  rw [evalStepFwd_gt (by omega), evalStepBwd_gt (by omega)]

def NotFF : List Bool → Prop
  | false :: false :: _ :: _ => False
  | _ => True

theorem notFF_cons1 (bs : List Bool) : NotFF (cons1 bs) := by
  cases bs <;> trivial

theorem notFF_false_cons1 (bs : List Bool) : NotFF (false :: cons1 bs) := by
  cases bs <;> trivial

theorem eval_wBase_eq_fwd (p : CanonPoint) : evalRope wBase p = evalStepFwd 0 p := by
  simp only [wBase, x0p, x0m, evalRope, evalRope.evalRopeInv, iterStep]
  exact congrArg (evalStepFwd 0) (evalStepFwd_bwd 0 p)

theorem eval_rev_wBase_eq_bwd (p : CanonPoint) : evalRope (.rev wBase) p = evalStepBwd 0 p := by
  have h1 := eval_wBase_eq_fwd (evalStepBwd 0 p)
  rw [evalStepFwd_bwd 0 p] at h1
  have h2 := congrArg (evalRope (.rev wBase)) h1
  rw [show evalRope (.rev wBase) (evalRope wBase (evalStepBwd 0 p)) = evalStepBwd 0 p from
        evalRope_rev_left wBase (evalStepBwd 0 p)] at h2
  exact h2.symm

theorem eval_rev_wBase_0 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wBase) ⟨0, bs, hc⟩ = ⟨0, false :: bs, stripOnes_cons_false_of_canon hc⟩ := by
  rw [eval_rev_wBase_eq_bwd]; exact evalStepBwd_eq 0 bs hc

theorem eval_wBase_ge1 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope wBase ⟨n + 1, bs, hc⟩ = ⟨n + 2, bs, hc⟩ := by
  rw [eval_wBase_eq_fwd]; exact evalStepFwd_gt (m := 0) (k := n + 1) (by omega)

theorem eval_rev_wBase_ge2 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wBase) ⟨n + 2, bs, hc⟩ = ⟨n + 1, bs, hc⟩ := by
  rw [eval_rev_wBase_eq_bwd]; exact evalStepBwd_gt (m := 0) (k := n + 1) (by omega)

theorem eval_wB1_0 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope wB1 ⟨0, bs, hc⟩ = ⟨0, false :: bs, stripOnes_cons_false_of_canon hc⟩ := by
  change evalStepBwd 0 (evalRope (.lift 1 (.cat wBase x0p)) ⟨0, bs, hc⟩) = _
  have h0 : evalRope (.lift 1 (.cat wBase x0p)) ⟨0, bs, hc⟩ = ⟨0, bs, hc⟩ := rfl
  rw [h0]
  exact evalStepBwd_eq 0 bs hc

theorem eval_wB1_1_notFF (bs : List Bool) (hc : stripOnes bs = bs) (hff : NotFF bs) :
    evalRope (.rev wB2) ⟨(evalRope wB1 ⟨1, bs, hc⟩).slot + 1, (evalRope wB1 ⟨1, bs, hc⟩).stk, (evalRope wB1 ⟨1, bs, hc⟩).canon⟩ =
      ⟨1, bs, hc⟩ := by
  have hwB1 : ∀ (q : CanonPoint), evalRope wB1 ⟨1, q.stk, q.canon⟩ =
      evalStepBwd 0 ⟨(evalStepFwd 0 (evalStepFwd 0 ⟨0, q.stk, q.canon⟩)).slot + 1,
        (evalStepFwd 0 (evalStepFwd 0 ⟨0, q.stk, q.canon⟩)).stk,
        (evalStepFwd 0 (evalStepFwd 0 ⟨0, q.stk, q.canon⟩)).canon⟩ := by
    intro q
    change evalStepBwd 0 (evalRope (.lift 1 (.cat wBase x0p)) ⟨0 + 1, q.stk, q.canon⟩) = _
    rw [evalRope_lift1_succ]
    change evalStepBwd 0 ⟨(evalStepFwd 0 (evalRope wBase ⟨0, q.stk, q.canon⟩)).slot + 1,
      (evalStepFwd 0 (evalRope wBase ⟨0, q.stk, q.canon⟩)).stk,
      (evalStepFwd 0 (evalRope wBase ⟨0, q.stk, q.canon⟩)).canon⟩ = _
    rw [eval_wBase_eq_fwd]
  have hstep := hwB1 ⟨0, bs, hc⟩
  dsimp only at hstep
  have hrev2_3 : ∀ (cs : List Bool) (hc' : stripOnes cs = cs),
      evalRope (.rev wB2) ⟨3, cs, hc'⟩ = ⟨1, cons1 cs, stripOnes_cons1 hc'⟩ := by
    intro cs hc'
    simp only [wB2, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨3, cs, hc'⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 3) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨3, cs, hc'⟩ = ⟨0, cons1 cs, stripOnes_cons1 hc'⟩ := by
      change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨3, cs, hc'⟩)) = _
      rw [evalStepBwd_gt (m := 0) (k := 2) (by omega), evalStepBwd_gt (m := 0) (k := 1) (by omega),
          eval_rev_wBase_eq_bwd, evalStepBwd_succ 0 cs hc']
    rw [hin]
  have hrev2_2 : ∀ (cs : List Bool) (hc' : stripOnes cs = cs),
      evalRope (.rev wB2) ⟨2, cs, hc'⟩ = ⟨1, false :: cons1 cs, stripOnes_cons_false_cons1 hc'⟩ := by
    intro cs hc'
    simp only [wB2, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨2, cs, hc'⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 2) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨2, cs, hc'⟩ = ⟨0, false :: cons1 cs, stripOnes_cons_false_cons1 hc'⟩ := by
      change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨2, cs, hc'⟩)) = _
      rw [evalStepBwd_gt (m := 0) (k := 1) (by omega), evalStepBwd_succ 0 cs hc', eval_rev_wBase_0 _ _]
    rw [hin]
  have hrev2_1 : ∀ (cs : List Bool) (hc' : stripOnes cs = cs),
      evalRope (.rev wB2) ⟨1, cs, hc'⟩ = ⟨1, false :: false :: cons1 cs,
        stripOnes_cons_false_of_canon (stripOnes_cons_false_cons1 hc')⟩ := by
    intro cs hc'
    simp only [wB2, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨1, cs, hc'⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 1) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨1, cs, hc'⟩ =
        ⟨0, false :: false :: cons1 cs, stripOnes_cons_false_of_canon (stripOnes_cons_false_cons1 hc')⟩ := by
      change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨1, cs, hc'⟩)) = _
      rw [evalStepBwd_succ 0 cs hc', evalStepBwd_eq 0 _ _, eval_rev_wBase_0 _ _]
    rw [hin]
  cases bs with
  | nil =>
    have hfwd1 : evalStepFwd 0 ⟨0, [], hc⟩ = ⟨1, [], hc⟩ := by simp [evalStepFwd]
    have hfwd2 : evalStepFwd 0 ⟨1, [], hc⟩ = ⟨2, [], hc⟩ := evalStepFwd_gt (m := 0) (k := 1) (by omega)
    rw [hfwd1, hfwd2] at hstep
    have hbwd : evalStepBwd 0 ⟨3, [], hc⟩ = ⟨2, [], hc⟩ := evalStepBwd_gt (m := 0) (k := 2) (by omega)
    rw [hbwd] at hstep
    rw [hstep, hrev2_3 [] hc]
    rfl
  | cons b1 rest1 =>
    cases b1 with
    | true =>
      have ⟨hne, hcr⟩ := canon_of_cons_true hc
      have hfwd1 : evalStepFwd 0 ⟨0, true :: rest1, hc⟩ = ⟨1, rest1, hcr⟩ := by simp [evalStepFwd]
      have hfwd2 : evalStepFwd 0 ⟨1, rest1, hcr⟩ = ⟨2, rest1, hcr⟩ := evalStepFwd_gt (m := 0) (k := 1) (by omega)
      rw [hfwd1, hfwd2] at hstep
      have hbwd : evalStepBwd 0 ⟨3, rest1, hcr⟩ = ⟨2, rest1, hcr⟩ := evalStepBwd_gt (m := 0) (k := 2) (by omega)
      rw [hbwd] at hstep
      rw [hstep, hrev2_3 rest1 hcr]
      cases rest1 with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    | false =>
      have hcr1 := canon_of_cons_false hc
      cases rest1 with
      | nil =>
        have hfwd1 : evalStepFwd 0 ⟨0, [false], hc⟩ = ⟨0, [], hcr1⟩ := evalStepFwd_eq_f 0 [] hc
        have hfwd2 : evalStepFwd 0 ⟨0, [], hcr1⟩ = ⟨1, [], hcr1⟩ := by simp [evalStepFwd]
        rw [hfwd1, hfwd2] at hstep
        have hbwd : evalStepBwd 0 ⟨2, [], hcr1⟩ = ⟨1, [], hcr1⟩ := evalStepBwd_gt (m := 0) (k := 1) (by omega)
        rw [hbwd] at hstep
        rw [hstep, hrev2_2 [] hcr1]
        rfl
      | cons b2 rest2 =>
        cases b2 with
        | true =>
          have ⟨hne, hcr2⟩ := canon_of_cons_true hcr1
          have hfwd1 : evalStepFwd 0 ⟨0, false :: true :: rest2, hc⟩ = ⟨0, true :: rest2, hcr1⟩ := evalStepFwd_eq_f 0 _ hc
          have hfwd2 : evalStepFwd 0 ⟨0, true :: rest2, hcr1⟩ = ⟨1, rest2, hcr2⟩ := by simp [evalStepFwd]
          rw [hfwd1, hfwd2] at hstep
          have hbwd : evalStepBwd 0 ⟨2, rest2, hcr2⟩ = ⟨1, rest2, hcr2⟩ := evalStepBwd_gt (m := 0) (k := 1) (by omega)
          rw [hbwd] at hstep
          rw [hstep, hrev2_2 rest2 hcr2]
          cases rest2 with
          | nil => exact absurd rfl hne
          | cons _ _ => rfl
        | false =>
          have hcr2 := canon_of_cons_false hcr1
          cases rest2 with
          | nil =>
            have hfwd1 : evalStepFwd 0 ⟨0, [false, false], hc⟩ = ⟨0, [false], hcr1⟩ := evalStepFwd_eq_f 0 [false] hc
            have hfwd2 : evalStepFwd 0 ⟨0, [false], hcr1⟩ = ⟨0, [], hcr2⟩ := evalStepFwd_eq_f 0 [] hcr1
            rw [hfwd1, hfwd2] at hstep
            have hbwd : evalStepBwd 0 ⟨1, [], hcr2⟩ = ⟨0, [], hcr2⟩ := evalStepBwd_succ 0 [] hcr2
            rw [hbwd] at hstep
            rw [hstep, hrev2_1 [] hcr2]
            rfl
          | cons _ _ => exact False.elim hff

theorem eval_rev_wB1_1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB1) ⟨1, bs, hc⟩ = ⟨1, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
  simp only [wB1, evalRope, evalRope.evalRopeInv]
  change evalRope (.rev (.lift 1 (.cat wBase x0p))) (evalStepFwd 0 ⟨1, bs, hc⟩) = _
  rw [evalStepFwd_gt (m := 0) (k := 1) (by omega), evalRope_rev_lift1_succ]
  have hin : evalRope (.rev (.cat wBase x0p)) ⟨1, bs, hc⟩ = ⟨0, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
    change evalRope (.rev wBase) (evalStepBwd 0 ⟨1, bs, hc⟩) = _
    rw [evalStepBwd_succ 0 bs hc, eval_rev_wBase_0 _ _]
  rw [hin]

theorem eval_rev_wB1_2 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB1) ⟨2, bs, hc⟩ = ⟨1, cons1 bs, stripOnes_cons1 hc⟩ := by
  simp only [wB1, evalRope, evalRope.evalRopeInv]
  change evalRope (.rev (.lift 1 (.cat wBase x0p))) (evalStepFwd 0 ⟨2, bs, hc⟩) = _
  rw [evalStepFwd_gt (m := 0) (k := 2) (by omega), evalRope_rev_lift1_succ]
  have hin : evalRope (.rev (.cat wBase x0p)) ⟨2, bs, hc⟩ = ⟨0, cons1 bs, stripOnes_cons1 hc⟩ := by
    change evalRope (.rev wBase) (evalStepBwd 0 ⟨2, bs, hc⟩) = _
    rw [evalStepBwd_gt (m := 0) (k := 1) (by omega), eval_rev_wBase_eq_bwd, evalStepBwd_succ 0 bs hc]
  rw [hin]

theorem eval_wB1_ge2 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope wB1 ⟨n + 2, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
  change evalRope x0m (evalRope (.lift 1 (.cat wBase x0p)) ⟨(n + 1) + 1, bs, hc⟩) = _
  rw [evalRope_lift1_succ]
  have hin : evalRope (.cat wBase x0p) ⟨n + 1, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
    change evalRope x0p (evalRope wBase ⟨n + 1, bs, hc⟩) = _
    rw [eval_wBase_ge1 n bs hc]
    exact eval_x0p_succ ⟨n + 1, bs, hc⟩
  rw [hin]
  simp only [x0m, evalRope, iterStep]
  exact evalStepBwd_gt (m := 0) (k := n + 3) (by omega)

theorem eval_rev_wB1_ge3 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB1) ⟨n + 3, bs, hc⟩ = ⟨n + 2, bs, hc⟩ := by
  have h1 := eval_wB1_ge2 n bs hc
  have h2 := evalRope_rev_left wB1 ⟨n + 2, bs, hc⟩
  rw [h1] at h2
  simpa [ropeRev] using h2

theorem eval_wB2_ge2 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope wB2 ⟨n + 2, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
  change evalRope x0m (evalRope (.lift 1 (.cat (.cat wBase x0p) x0p)) ⟨(n + 1) + 1, bs, hc⟩) = _
  rw [evalRope_lift1_succ]
  have hin : evalRope (.cat (.cat wBase x0p) x0p) ⟨n + 1, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
    change evalRope x0p (evalRope x0p (evalRope wBase ⟨n + 1, bs, hc⟩)) = _
    rw [eval_wBase_ge1 n bs hc, eval_x0p_succ ⟨n + 1, bs, hc⟩, eval_x0p_succ ⟨n + 2, bs, hc⟩]
  rw [hin]
  simp only [x0m, evalRope, iterStep]
  exact evalStepBwd_gt (m := 0) (k := n + 4) (by omega)

theorem eval_rev_wB2_ge4 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB2) ⟨n + 4, bs, hc⟩ = ⟨n + 2, bs, hc⟩ := by
  have h1 := eval_wB2_ge2 n bs hc
  have h2 := evalRope_rev_left wB2 ⟨n + 2, bs, hc⟩
  rw [h1] at h2
  simpa [ropeRev] using h2

theorem eval_rev_wB2_3 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB2) ⟨3, bs, hc⟩ = ⟨1, cons1 bs, stripOnes_cons1 hc⟩ := by
  simp only [wB2, evalRope, evalRope.evalRopeInv]
  change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨3, bs, hc⟩) = _
  rw [evalStepFwd_gt (m := 0) (k := 3) (by omega), evalRope_rev_lift1_succ]
  have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨3, bs, hc⟩ = ⟨0, cons1 bs, stripOnes_cons1 hc⟩ := by
    change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨3, bs, hc⟩)) = _
    rw [evalStepBwd_gt (m := 0) (k := 2) (by omega), evalStepBwd_gt (m := 0) (k := 1) (by omega),
        eval_rev_wBase_eq_bwd, evalStepBwd_succ 0 bs hc]
  rw [hin]

theorem eval_rev_wB2_2 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB2) ⟨2, bs, hc⟩ = ⟨1, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
  simp only [wB2, evalRope, evalRope.evalRopeInv]
  change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨2, bs, hc⟩) = _
  rw [evalStepFwd_gt (m := 0) (k := 2) (by omega), evalRope_rev_lift1_succ]
  have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨2, bs, hc⟩ = ⟨0, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
    change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨2, bs, hc⟩)) = _
    rw [evalStepBwd_gt (m := 0) (k := 1) (by omega), evalStepBwd_succ 0 bs hc, eval_rev_wBase_0 _ _]
  rw [hin]

theorem eval_rev_wB2_1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (.rev wB2) ⟨1, bs, hc⟩ = ⟨1, false :: false :: cons1 bs,
      stripOnes_cons_false_of_canon (stripOnes_cons_false_cons1 hc)⟩ := by
  simp only [wB2, evalRope, evalRope.evalRopeInv]
  change evalRope (.rev (.lift 1 (.cat (.cat wBase x0p) x0p))) (evalStepFwd 0 ⟨1, bs, hc⟩) = _
  rw [evalStepFwd_gt (m := 0) (k := 1) (by omega), evalRope_rev_lift1_succ]
  have hin : evalRope (.rev (.cat (.cat wBase x0p) x0p)) ⟨1, bs, hc⟩ =
      ⟨0, false :: false :: cons1 bs, stripOnes_cons_false_of_canon (stripOnes_cons_false_cons1 hc)⟩ := by
    change evalRope (.rev wBase) (evalStepBwd 0 (evalStepBwd 0 ⟨1, bs, hc⟩)) = _
    rw [evalStepBwd_succ 0 bs hc, evalStepBwd_eq 0 _ _, eval_rev_wBase_0 _ _]
  rw [hin]

theorem eval_wTailOut_true_2_notFF (bs : List Bool) (hc : stripOnes bs = bs) (hff : NotFF bs) :
    evalRope (wTailOut true) ⟨2, bs, hc⟩ = ⟨1, bs, hc⟩ := by
  change evalRope (.rev wB2) (evalRope (.rev (wM 1)) ⟨2, bs, hc⟩) = _
  have hrevM1 : evalRope (.rev (wM 1)) ⟨2, bs, hc⟩ =
      ⟨(evalRope wB1 ⟨1, bs, hc⟩).slot + 1, (evalRope wB1 ⟨1, bs, hc⟩).stk, (evalRope wB1 ⟨1, bs, hc⟩).canon⟩ := by
    simp only [wM, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.rev (.cat (.bshift 0 1 true) wB1)))) (evalStepFwd 0 ⟨2, bs, hc⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 2) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.rev (.cat (.bshift 0 1 true) wB1))) ⟨2, bs, hc⟩ = evalRope wB1 ⟨1, bs, hc⟩ := by
      change evalRope wB1 (evalStepBwd 0 ⟨2, bs, hc⟩) = _
      rw [evalStepBwd_gt (m := 0) (k := 1) (by omega)]
    rw [hin]
  rw [hrevM1]
  exact eval_wB1_1_notFF bs hc hff

theorem eval_wTailOut_true_ge3 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailOut true) ⟨n + 3, bs, hc⟩ = ⟨n + 2, bs, hc⟩ := by
  have hM1 : evalRope (wM 1) ⟨n + 4, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 1 true) wB1))) ⟨(n + 3) + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have h1 : evalRope (.rev (.cat (.bshift 0 1 true) wB1)) ⟨n + 3, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
      change evalStepFwd 0 (evalRope (.rev wB1) ⟨n + 3, bs, hc⟩) = _
      rw [eval_rev_wB1_ge3 n bs hc]
      exact evalStepFwd_gt (m := 0) (k := n + 2) (by omega)
    rw [h1]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := n + 3) (by omega)
  have hrevM1 : evalRope (.rev (wM 1)) ⟨n + 3, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
    have h := evalRope_rev_left (wM 1) ⟨n + 4, bs, hc⟩
    rw [hM1] at h; simpa [ropeRev] using h
  change evalRope (.rev wB2) (evalRope (.rev (wM 1)) ⟨n + 3, bs, hc⟩) = _
  rw [hrevM1]
  exact eval_rev_wB2_ge4 n bs hc

theorem eval_wTailOut_false_3_notFF (bs : List Bool) (hc : stripOnes bs = bs) (hff : NotFF bs) :
    evalRope (wTailOut false) ⟨3, bs, hc⟩ = ⟨1, bs, hc⟩ := by
  change evalRope (.rev wB2) (evalRope (.rev (wM 2)) ⟨3, bs, hc⟩) = _
  have hrevM2 : evalRope (.rev (wM 2)) ⟨3, bs, hc⟩ =
      ⟨(evalRope wB1 ⟨1, bs, hc⟩).slot + 1, (evalRope wB1 ⟨1, bs, hc⟩).stk, (evalRope wB1 ⟨1, bs, hc⟩).canon⟩ := by
    simp only [wM, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.rev (.cat (.bshift 0 2 true) wB1)))) (evalStepFwd 0 ⟨3, bs, hc⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 3) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.rev (.cat (.bshift 0 2 true) wB1))) ⟨3, bs, hc⟩ = evalRope wB1 ⟨1, bs, hc⟩ := by
      change evalRope wB1 (evalStepBwd 0 (evalStepBwd 0 ⟨3, bs, hc⟩)) = _
      rw [evalStepBwd_gt (m := 0) (k := 2) (by omega), evalStepBwd_gt (m := 0) (k := 1) (by omega)]
    rw [hin]
  rw [hrevM2]
  exact eval_wB1_1_notFF bs hc hff

theorem eval_wTailOut_false_ge4 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailOut false) ⟨n + 4, bs, hc⟩ = ⟨n + 2, bs, hc⟩ := by
  have hM2 : evalRope (wM 2) ⟨n + 4, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 2 true) wB1))) ⟨(n + 3) + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have h1 : evalRope (.rev (.cat (.bshift 0 2 true) wB1)) ⟨n + 3, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
      change evalStepFwd 0 (evalStepFwd 0 (evalRope (.rev wB1) ⟨n + 3, bs, hc⟩)) = _
      rw [eval_rev_wB1_ge3 n bs hc, evalStepFwd_gt (m := 0) (k := n + 2) (by omega),
          evalStepFwd_gt (m := 0) (k := n + 3) (by omega)]
    rw [h1]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := n + 4) (by omega)
  have hrevM2 : evalRope (.rev (wM 2)) ⟨n + 4, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
    have h := evalRope_rev_left (wM 2) ⟨n + 4, bs, hc⟩
    rw [hM2] at h; simpa [ropeRev] using h
  change evalRope (.rev wB2) (evalRope (.rev (wM 2)) ⟨n + 4, bs, hc⟩) = _
  rw [hrevM2]
  exact eval_rev_wB2_ge4 n bs hc

theorem eval_wTailOut_false_1_f (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wTailOut false) ⟨1, false :: bs, hc⟩ =
      ⟨1, false :: false :: true :: false :: false :: true :: false :: bs,
        stripOnes_cons_false_of_canon (stripOnes_cons_false_of_canon
          (stripOnes_cons_true_of_ne_nil (by simp) (stripOnes_step_fftf hc)))⟩ := by
  change evalRope (.rev wB2) (evalRope (.rev (wM 2)) ⟨1, false :: bs, hc⟩) = _
  have hrevM2 : evalRope (.rev (wM 2)) ⟨1, false :: bs, hc⟩ =
      ⟨1, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
    simp only [wM, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.rev (.cat (.bshift 0 2 true) wB1)))) (evalStepFwd 0 ⟨1, false :: bs, hc⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 1) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.rev (.cat (.bshift 0 2 true) wB1))) ⟨1, false :: bs, hc⟩ =
        ⟨0, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
      change evalRope wB1 (evalStepBwd 0 (evalStepBwd 0 ⟨1, false :: bs, hc⟩)) = _
      rw [evalStepBwd_succ 0 (false :: bs) hc, evalStepBwd_eq 0 _ _, eval_wB1_0 _ _]
      rfl
    rw [hin]
  rw [hrevM2, eval_rev_wB2_1 _ (stripOnes_step_fftf hc)]
  rfl

theorem eval_wTailOut_false_2_f (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wTailOut false) ⟨2, false :: bs, hc⟩ =
      ⟨1, false :: false :: true :: false :: true :: false :: bs,
        stripOnes_cons_false_of_canon (stripOnes_cons_false_of_canon
          (stripOnes_cons_true_of_ne_nil (by simp) (stripOnes_step_ftf hc)))⟩ := by
  change evalRope (.rev wB2) (evalRope (.rev (wM 2)) ⟨2, false :: bs, hc⟩) = _
  have hrevM2 : evalRope (.rev (wM 2)) ⟨2, false :: bs, hc⟩ =
      ⟨1, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
    simp only [wM, evalRope, evalRope.evalRopeInv]
    change evalRope (.rev (.lift 1 (.rev (.cat (.bshift 0 2 true) wB1)))) (evalStepFwd 0 ⟨2, false :: bs, hc⟩) = _
    rw [evalStepFwd_gt (m := 0) (k := 2) (by omega), evalRope_rev_lift1_succ]
    have hin : evalRope (.rev (.rev (.cat (.bshift 0 2 true) wB1))) ⟨2, false :: bs, hc⟩ =
        ⟨0, false :: true :: false :: bs, stripOnes_step_ftf hc⟩ := by
      change evalRope wB1 (evalStepBwd 0 (evalStepBwd 0 ⟨2, false :: bs, hc⟩)) = _
      rw [evalStepBwd_gt (m := 0) (k := 1) (by omega), evalStepBwd_succ 0 (false :: bs) hc, eval_wB1_0 _ _]
      rfl
    rw [hin]
  rw [hrevM2, eval_rev_wB2_1 _ (stripOnes_step_ftf hc)]
  rfl

theorem eval_wTailRev_true_2_fcons1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev true) ⟨2, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ = ⟨3, bs, hc⟩ := by
  have hN1 : evalRope (wN 1) ⟨3, bs, hc⟩ = ⟨2, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 1 true) wB2))) ⟨2 + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have hin : evalRope (.rev (.cat (.bshift 0 1 true) wB2)) ⟨2, bs, hc⟩ =
        ⟨2, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
      change evalStepFwd 0 (evalRope (.rev wB2) ⟨2, bs, hc⟩) = _
      rw [eval_rev_wB2_2 bs hc, evalStepFwd_gt (m := 0) (k := 1) (by omega)]
    rw [hin]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := 2) (by omega)
  have h := evalRope_rev_left (wN 1) ⟨3, bs, hc⟩
  rw [hN1] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_true_2_cons1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev true) ⟨2, cons1 bs, stripOnes_cons1 hc⟩ = ⟨4, bs, hc⟩ := by
  have hN1 : evalRope (wN 1) ⟨4, bs, hc⟩ = ⟨2, cons1 bs, stripOnes_cons1 hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 1 true) wB2))) ⟨3 + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have hin : evalRope (.rev (.cat (.bshift 0 1 true) wB2)) ⟨3, bs, hc⟩ =
        ⟨2, cons1 bs, stripOnes_cons1 hc⟩ := by
      change evalStepFwd 0 (evalRope (.rev wB2) ⟨3, bs, hc⟩) = _
      rw [eval_rev_wB2_3 bs hc, evalStepFwd_gt (m := 0) (k := 1) (by omega)]
    rw [hin]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := 2) (by omega)
  have h := evalRope_rev_left (wN 1) ⟨4, bs, hc⟩
  rw [hN1] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_true_ge3 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev true) ⟨n + 3, bs, hc⟩ = ⟨n + 5, bs, hc⟩ := by
  have hN1 : evalRope (wN 1) ⟨n + 5, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 1 true) wB2))) ⟨(n + 4) + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have h1 : evalRope (.rev (.cat (.bshift 0 1 true) wB2)) ⟨n + 4, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
      change evalStepFwd 0 (evalRope (.rev wB2) ⟨n + 4, bs, hc⟩) = _
      rw [eval_rev_wB2_ge4 n bs hc]
      exact evalStepFwd_gt (m := 0) (k := n + 2) (by omega)
    rw [h1]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := n + 3) (by omega)
  have h := evalRope_rev_left (wN 1) ⟨n + 5, bs, hc⟩
  rw [hN1] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_false_3_fcons1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev false) ⟨3, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ = ⟨3, bs, hc⟩ := by
  have hN2 : evalRope (wN 2) ⟨3, bs, hc⟩ = ⟨3, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 2 true) wB2))) ⟨2 + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have hin : evalRope (.rev (.cat (.bshift 0 2 true) wB2)) ⟨2, bs, hc⟩ =
        ⟨3, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
      change evalStepFwd 0 (evalStepFwd 0 (evalRope (.rev wB2) ⟨2, bs, hc⟩)) = _
      rw [eval_rev_wB2_2 bs hc, evalStepFwd_gt (m := 0) (k := 1) (by omega),
          evalStepFwd_gt (m := 0) (k := 2) (by omega)]
    rw [hin]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := 3) (by omega)
  have h := evalRope_rev_left (wN 2) ⟨3, bs, hc⟩
  rw [hN2] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_false_3_cons1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev false) ⟨3, cons1 bs, stripOnes_cons1 hc⟩ = ⟨4, bs, hc⟩ := by
  have hN2 : evalRope (wN 2) ⟨4, bs, hc⟩ = ⟨3, cons1 bs, stripOnes_cons1 hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 2 true) wB2))) ⟨3 + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have hin : evalRope (.rev (.cat (.bshift 0 2 true) wB2)) ⟨3, bs, hc⟩ =
        ⟨3, cons1 bs, stripOnes_cons1 hc⟩ := by
      change evalStepFwd 0 (evalStepFwd 0 (evalRope (.rev wB2) ⟨3, bs, hc⟩)) = _
      rw [eval_rev_wB2_3 bs hc, evalStepFwd_gt (m := 0) (k := 1) (by omega),
          evalStepFwd_gt (m := 0) (k := 2) (by omega)]
    rw [hin]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := 3) (by omega)
  have h := evalRope_rev_left (wN 2) ⟨4, bs, hc⟩
  rw [hN2] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_false_ge4 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (wTailRev false) ⟨n + 4, bs, hc⟩ = ⟨n + 5, bs, hc⟩ := by
  have hN2 : evalRope (wN 2) ⟨n + 5, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 2 true) wB2))) ⟨(n + 4) + 1, bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have h1 : evalRope (.rev (.cat (.bshift 0 2 true) wB2)) ⟨n + 4, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
      change evalStepFwd 0 (evalStepFwd 0 (evalRope (.rev wB2) ⟨n + 4, bs, hc⟩)) = _
      rw [eval_rev_wB2_ge4 n bs hc, evalStepFwd_gt (m := 0) (k := n + 2) (by omega),
          evalStepFwd_gt (m := 0) (k := n + 3) (by omega)]
    rw [h1]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := n + 4) (by omega)
  have h := evalRope_rev_left (wN 2) ⟨n + 5, bs, hc⟩
  rw [hN2] at h; simpa [wTailRev, ropeRev] using h

theorem eval_wTailRev_false_3_fft (bs : List Bool) (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wTailRev false) ⟨3, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ =
      ⟨2, false :: bs, hc⟩ := by
  have hN2 : evalRope (wN 2) ⟨2, false :: bs, hc⟩ = ⟨3, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
    simp only [wN]
    change evalRope x0m (evalRope (.lift 1 (.rev (.cat (.bshift 0 2 true) wB2))) ⟨1 + 1, false :: bs, hc⟩) = _
    rw [evalRope_lift1_succ]
    have hin : evalRope (.rev (.cat (.bshift 0 2 true) wB2)) ⟨1, false :: bs, hc⟩ =
        ⟨3, false :: false :: true :: false :: bs, stripOnes_step_fftf hc⟩ := by
      change evalStepFwd 0 (evalStepFwd 0 (evalRope (.rev wB2) ⟨1, false :: bs, hc⟩)) = _
      rw [eval_rev_wB2_1 (false :: bs) hc, evalStepFwd_gt (m := 0) (k := 1) (by omega),
          evalStepFwd_gt (m := 0) (k := 2) (by omega)]
      rfl
    rw [hin]
    simp only [x0m, evalRope, iterStep]
    exact evalStepBwd_gt (m := 0) (k := 3) (by omega)
  have h := evalRope_rev_left (wN 2) ⟨2, false :: bs, hc⟩
  rw [hN2] at h; simpa [wTailRev, ropeRev] using h

theorem eval_half2_0 (s : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (half2Rope 0) ⟨s + 1, bs, hc⟩ = ⟨s + 2, bs, hc⟩ := by
  simp only [half2Rope, wCIn, netLoopRope, wToPM, wPQIn, ↓reduceIte,
    evalRope_cat, evalRope_rev_rev]
  exact eval_wTInit_ge2 s bs hc

theorem eval_netLoop_1_1 (bs : List Bool) (hc : stripOnes bs = bs) (hff : NotFF bs) :
    evalRope (netLoopRope 1) ⟨1, bs, hc⟩ = ⟨2, bs, hc⟩ := by
  have hunf : evalRope (netLoopRope 1) ⟨1, bs, hc⟩ =
      evalRope (half2Rope 0) (evalRope (wTailOut true) (evalRope (wP1D1 0) (evalRope (half2Rope 0) ⟨1, bs, hc⟩))) := by
    simp only [netLoopRope, half2Rope, evalRope_cat]; rfl
  rw [hunf, eval_half2_0 0 bs hc]
  have hp : evalRope (wP1D1 0) ⟨2, bs, hc⟩ = ⟨2, bs, hc⟩ := rfl
  rw [hp, eval_wTailOut_true_2_notFF bs hc hff, eval_half2_0 0 bs hc]

theorem eval_netLoop_1_ge2 (s : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (netLoopRope 1) ⟨s + 2, bs, hc⟩ = ⟨s + 3, bs, hc⟩ := by
  have hunf : evalRope (netLoopRope 1) ⟨s + 2, bs, hc⟩ =
      evalRope (half2Rope 0) (evalRope (wTailOut true) (evalRope (wP1D1 0) (evalRope (half2Rope 0) ⟨s + 2, bs, hc⟩))) := by
    simp only [netLoopRope, half2Rope, evalRope_cat]; rfl
  rw [hunf, eval_half2_0 (s + 1) bs hc]
  have hp : evalRope (wP1D1 0) ⟨s + 3, bs, hc⟩ = ⟨s + 3, bs, hc⟩ := rfl
  rw [hp, eval_wTailOut_true_ge3 s bs hc, eval_half2_0 (s + 1) bs hc]

theorem eval_half2_1_1 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (half2Rope 1) ⟨1, bs, hc⟩ = ⟨2, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
  simp only [half2Rope, wCIn, wToPM, wPQIn, wPrevSpine, Nat.one_ne_zero, ↓reduceIte,
    evalRope_cat, ropeRev_id]
  rw [eval_rev_wB1_1 bs hc, eval_netLoop_1_1 _ (stripOnes_cons_false_cons1 hc) (notFF_false_cons1 bs)]
  rfl

theorem eval_half2_1_2 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (half2Rope 1) ⟨2, bs, hc⟩ = ⟨2, cons1 bs, stripOnes_cons1 hc⟩ := by
  simp only [half2Rope, wCIn, wToPM, wPQIn, wPrevSpine, Nat.one_ne_zero, ↓reduceIte,
    evalRope_cat, ropeRev_id]
  rw [eval_rev_wB1_2 bs hc, eval_netLoop_1_1 _ (stripOnes_cons1 hc) (notFF_cons1 bs)]
  rfl

theorem eval_half2_1_ge3 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (half2Rope 1) ⟨n + 3, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
  simp only [half2Rope, wCIn, wToPM, wPQIn, wPrevSpine, Nat.one_ne_zero, ↓reduceIte,
    evalRope_cat, ropeRev_id]
  rw [eval_rev_wB1_ge3 n bs hc, eval_netLoop_1_ge2 n bs hc]
  rfl

theorem eval_netLoop_2_1 (bs : List Bool) (hc : stripOnes bs = bs) (hff : NotFF bs) :
    evalRope (netLoopRope 2) ⟨1, bs, hc⟩ = ⟨2, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
  have hunf : evalRope (netLoopRope 2) ⟨1, bs, hc⟩ =
      evalRope (half2Rope 1) (evalRope (wTailOut false) (evalRope (wP1D1 1) (evalRope (half2Rope 1) ⟨1, bs, hc⟩))) := by
    simp only [netLoopRope, half2Rope, evalRope_cat]; rfl
  have hw : wP1D1 1 = wTailRev true := rfl
  rw [hunf, eval_half2_1_1 bs hc, hw, eval_wTailRev_true_2_fcons1 bs hc, eval_wTailOut_false_3_notFF bs hc hff, eval_half2_1_1 bs hc]

theorem eval_netLoop_2_2 (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (netLoopRope 2) ⟨2, bs, hc⟩ = ⟨2, cons1 bs, stripOnes_cons1 hc⟩ := by
  have hunf : evalRope (netLoopRope 2) ⟨2, bs, hc⟩ =
      evalRope (half2Rope 1) (evalRope (wTailOut false) (evalRope (wP1D1 1) (evalRope (half2Rope 1) ⟨2, bs, hc⟩))) := by
    simp only [netLoopRope, half2Rope, evalRope_cat]; rfl
  have hw : wP1D1 1 = wTailRev true := rfl
  rw [hunf, eval_half2_1_2 bs hc, hw, eval_wTailRev_true_2_cons1 bs hc, eval_wTailOut_false_ge4 0 bs hc, eval_half2_1_2 bs hc]

theorem eval_netLoop_2_ge3 (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs) :
    evalRope (netLoopRope 2) ⟨n + 3, bs, hc⟩ = ⟨n + 3, bs, hc⟩ := by
  have hunf : evalRope (netLoopRope 2) ⟨n + 3, bs, hc⟩ =
      evalRope (half2Rope 1) (evalRope (wTailOut false) (evalRope (wP1D1 1) (evalRope (half2Rope 1) ⟨n + 3, bs, hc⟩))) := by
    simp only [netLoopRope, half2Rope, evalRope_cat]; rfl
  have hw : wP1D1 1 = wTailRev true := rfl
  rw [hunf, eval_half2_1_ge3 n bs hc, hw, eval_wTailRev_true_ge3 n bs hc, eval_wTailOut_false_ge4 (n + 1) bs hc, eval_half2_1_ge3 n bs hc]

/-- Closed-form action of `half2Rope m` for ALL `m ≥ 2` on ALL `slot ≥ 1` points! -/
theorem eval_half2_ge2 : ∀ (m : Nat), m ≥ 2 →
    (∀ (bs : List Bool) (hc : stripOnes bs = bs),
      evalRope (half2Rope m) ⟨1, bs, hc⟩ = ⟨3, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩) ∧
    (∀ (bs : List Bool) (hc : stripOnes bs = bs),
      evalRope (half2Rope m) ⟨2, bs, hc⟩ = ⟨3, cons1 bs, stripOnes_cons1 hc⟩) ∧
    (∀ (n : Nat) (bs : List Bool) (hc : stripOnes bs = bs),
      evalRope (half2Rope m) ⟨n + 3, bs, hc⟩ = ⟨n + 4, bs, hc⟩) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2
      have hTo : wToPM 2 = wTailRev true := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro bs hc
        simp only [half2Rope, wCIn, evalRope_cat, hTo]; rw [if_neg (by omega)]
        rw [eval_rev_wB1_1 bs hc, eval_netLoop_2_1 _ (stripOnes_cons_false_cons1 hc) (notFF_false_cons1 bs),
          eval_wTailRev_true_2_fcons1 _ (stripOnes_cons_false_cons1 hc)]
      · intro bs hc
        simp only [half2Rope, wCIn, evalRope_cat, hTo]; rw [if_neg (by omega)]
        rw [eval_rev_wB1_2 bs hc, eval_netLoop_2_1 _ (stripOnes_cons1 hc) (notFF_cons1 bs),
          eval_wTailRev_true_2_fcons1 _ (stripOnes_cons1 hc)]
      · intro n bs hc
        simp only [half2Rope, wCIn, evalRope_cat, hTo]; rw [if_neg (by omega)]
        rw [eval_rev_wB1_ge3 n bs hc]
        cases n with
        | zero => rw [eval_netLoop_2_2 bs hc, eval_wTailRev_true_2_cons1 bs hc]
        | succ n' => rw [eval_netLoop_2_ge3 n' bs hc, eval_wTailRev_true_ge3 n' bs hc]
    · rcases ih (by omega) with ⟨h1, h2, h3⟩
      have hm1 : m ≥ 2 := by omega
      have hP1D1 : ∀ p, evalRope (wP1D1 m) p = evalRope (wTailRev false) p := by
        intro p
        have heq : (m + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h10 : m + 1 ≠ 0 := by omega
        have h11 : m + 1 ≠ 1 := by omega
        simp only [wP1D1, wPrevSpine, h10, h11, heq, ↓reduceIte]
        exact evalRope_rev_rev (wTailRev false) p
      have hTo : ∀ p, evalRope (wToPM (m + 1)) p = evalRope (wTailRev false) p := hP1D1
      have hLoop1 : ∀ bs (hc : stripOnes bs = bs) (hff : NotFF bs),
          evalRope (netLoopRope (m + 1)) ⟨1, bs, hc⟩ = ⟨3, false :: cons1 bs, stripOnes_cons_false_cons1 hc⟩ := by
        intro bs hc hff
        have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hunf : evalRope (netLoopRope (m + 1)) ⟨1, bs, hc⟩ =
            evalRope (half2Rope m) (evalRope (wTailOut (m == 0)) (evalRope (wP1D1 m) (evalRope (half2Rope m) ⟨1, bs, hc⟩))) := by
          simp only [netLoopRope, half2Rope, evalRope_cat]
        rw [hunf, hm0, h1 bs hc, hP1D1, eval_wTailRev_false_3_fcons1 bs hc, eval_wTailOut_false_3_notFF bs hc hff, h1 bs hc]
      have hLoop2 : ∀ bs (hc : stripOnes bs = bs),
          evalRope (netLoopRope (m + 1)) ⟨2, bs, hc⟩ = ⟨3, cons1 bs, stripOnes_cons1 hc⟩ := by
        intro bs hc
        have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hunf : evalRope (netLoopRope (m + 1)) ⟨2, bs, hc⟩ =
            evalRope (half2Rope m) (evalRope (wTailOut (m == 0)) (evalRope (wP1D1 m) (evalRope (half2Rope m) ⟨2, bs, hc⟩))) := by
          simp only [netLoopRope, half2Rope, evalRope_cat]
        rw [hunf, hm0, h2 bs hc, hP1D1, eval_wTailRev_false_3_cons1 bs hc, eval_wTailOut_false_ge4 0 bs hc, h2 bs hc]
      have hLoop3 : ∀ n bs (hc : stripOnes bs = bs),
          evalRope (netLoopRope (m + 1)) ⟨n + 3, bs, hc⟩ = ⟨n + 4, bs, hc⟩ := by
        intro n bs hc
        have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hunf : evalRope (netLoopRope (m + 1)) ⟨n + 3, bs, hc⟩ =
            evalRope (half2Rope m) (evalRope (wTailOut (m == 0)) (evalRope (wP1D1 m) (evalRope (half2Rope m) ⟨n + 3, bs, hc⟩))) := by
          simp only [netLoopRope, half2Rope, evalRope_cat]
        rw [hunf, hm0, h3 n bs hc, hP1D1, eval_wTailRev_false_ge4 n bs hc, eval_wTailOut_false_ge4 (n + 1) bs hc, h3 n bs hc]
      refine ⟨?_, ?_, ?_⟩
      · intro bs hc
        simp only [half2Rope, wCIn, evalRope_cat]; rw [if_neg (by omega), hTo]
        rw [eval_rev_wB1_1 bs hc, hLoop1 _ (stripOnes_cons_false_cons1 hc) (notFF_false_cons1 bs),
          eval_wTailRev_false_3_fcons1 _ (stripOnes_cons_false_cons1 hc)]
      · intro bs hc
        simp only [half2Rope, wCIn, evalRope_cat]; rw [if_neg (by omega), hTo]
        rw [eval_rev_wB1_2 bs hc, hLoop1 _ (stripOnes_cons1 hc) (notFF_cons1 bs),
          eval_wTailRev_false_3_fcons1 _ (stripOnes_cons1 hc)]
      · intro n bs hc
        simp only [half2Rope, wCIn, evalRope_cat]; rw [if_neg (by omega), hTo]
        rw [eval_rev_wB1_ge3 n bs hc]
        cases n with
        | zero => rw [hLoop2 bs hc, eval_wTailRev_false_3_cons1 bs hc]
        | succ n' => rw [hLoop3 n' bs hc, eval_wTailRev_false_ge4 n' bs hc]

/-- Key `C_m.iv → P_m.iv` transport identity across ALL layers `m : Nat`! -/
theorem eval_half2_pt10 (m : Nat) : evalRope (half2Rope m) pt10 = ivP m := by
  match m with
  | 0 => exact eval_half2_0 0 [false] rfl
  | 1 => exact eval_half2_1_1 [false] rfl
  | n + 2 =>
    have h := (eval_half2_ge2 (n + 2) (by omega)).1 [false] rfl
    simpa [ivP, pt3010, cons1] using h

/-- Key `postDRope m ; wToStar (m + 1) = wStarRev false false` identity for ALL `m ≥ 1`! -/
theorem eval_postD_wToStar_1 (m : Nat) (hm : m ≥ 1) (bs : List Bool)
    (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wToStar (m + 1)) (evalRope (postDRope m) ⟨1, false :: bs, hc⟩) =
      evalRope (wStarRev false false) ⟨1, false :: bs, hc⟩ := by
  have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hm1 : (m + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [wToStar, postDRope, hm0, hm1, evalRope_cat]
  rw [eval_wTailOut_false_1_f bs hc, eval_wStarRev_2_false_pt1 bs hc]
  have hc7 : stripOnes (false :: false :: true :: false :: false :: true :: false :: bs) =
      false :: false :: true :: false :: false :: true :: false :: bs :=
    stripOnes_cons_false_of_canon (stripOnes_cons_false_of_canon
      (stripOnes_cons_true_of_ne_nil (by simp) (stripOnes_step_fftf hc)))
  by_cases hmeq1 : m = 1
  · subst hmeq1
    have hp : evalRope (ropeRev (wPrevSpine 2)) = evalRope (wTailRev true) := by
      funext p; exact evalRope_rev_rev (wTailRev true) p
    rw [eval_half2_1_1 _ hc7, hp, eval_wTailRev_true_2_fcons1 _ hc7, eval_wTailRev_false_3_fft _ (stripOnes_step_fftf hc)]
  · have hge : m ≥ 2 := by omega
    have h2 := (eval_half2_ge2 m hge).1
    have h10 : m + 1 ≠ 0 := by omega
    have h11 : m + 1 ≠ 1 := by omega
    have h12 : (m + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hp : ∀ p, evalRope (ropeRev (wPrevSpine (m + 1))) p = evalRope (wTailRev false) p := by
      intro p; simp only [wPrevSpine, h10, h11, h12, ↓reduceIte]; exact evalRope_rev_rev (wTailRev false) p
    rw [h2 _ hc7, hp, eval_wTailRev_false_3_fcons1 _ hc7, eval_wTailRev_false_3_fft _ (stripOnes_step_fftf hc)]

theorem eval_postD_wToStar_2 (m : Nat) (hm : m ≥ 1) (bs : List Bool)
    (hc : stripOnes (false :: bs) = false :: bs) :
    evalRope (wToStar (m + 1)) (evalRope (postDRope m) ⟨2, false :: bs, hc⟩) =
      evalRope (wStarRev false false) ⟨2, false :: bs, hc⟩ := by
  have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hm1 : (m + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [wToStar, postDRope, hm0, hm1, evalRope_cat]
  rw [eval_wTailOut_false_2_f bs hc, eval_wStarRev_2_false_pt2 bs hc]
  have hc6 : stripOnes (false :: false :: true :: false :: true :: false :: bs) =
      false :: false :: true :: false :: true :: false :: bs :=
    stripOnes_cons_false_of_canon (stripOnes_cons_false_of_canon
      (stripOnes_cons_true_of_ne_nil (by simp) (stripOnes_step_ftf hc)))
  by_cases hmeq1 : m = 1
  · subst hmeq1
    have hp : evalRope (ropeRev (wPrevSpine 2)) = evalRope (wTailRev true) := by
      funext p; exact evalRope_rev_rev (wTailRev true) p
    rw [eval_half2_1_1 _ hc6, hp, eval_wTailRev_true_2_fcons1 _ hc6, eval_wTailRev_false_3_fft _ (stripOnes_step_ftf hc)]
  · have hge : m ≥ 2 := by omega
    have h2 := (eval_half2_ge2 m hge).1
    have h10 : m + 1 ≠ 0 := by omega
    have h11 : m + 1 ≠ 1 := by omega
    have h12 : (m + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hp : ∀ p, evalRope (ropeRev (wPrevSpine (m + 1))) p = evalRope (wTailRev false) p := by
      intro p; simp only [wPrevSpine, h10, h11, h12, ↓reduceIte]; exact evalRope_rev_rev (wTailRev false) p
    rw [h2 _ hc6, hp, eval_wTailRev_false_3_fcons1 _ hc6, eval_wTailRev_false_3_fft _ (stripOnes_step_ftf hc)]

/-- Recursive active point `layerPt m idx` (`0 ≤ idx < 2^m - 1`) produced at `P_{m-1}.2 / Q_{m-1}.2`! -/
def layerPt : Nat → Nat → CanonPoint
  | 0, _ => pt0
  | m + 1, idx =>
    let half := 2 ^ m
    if idx < half - 1 then
      evalRope (postCall1Rope m) (layerPt m idx)
    else if idx = half - 1 then
      evalRope (postDRope m) (ivD m)
    else
      evalRope (wToPM m) (layerPt m (idx - half))

theorem natBit_pow2_sub_one (m r : Nat) (hr : r < m) : natBit (2 ^ m - 1) r = true := by
  unfold natBit
  have hpow : 2 ^ m = 2 ^ r * 2 ^ (m - r) := by rw [← Nat.pow_add, show r + (m - r) = m by omega]
  have hge1 : 1 ≤ 2 ^ (m - r) := Nat.one_le_pow _ _ (by omega)
  have hge2 : 2 ≤ 2 ^ (m - r) := by
    have : 1 ≤ m - r := by omega
    have h := Nat.pow_le_pow_right (n := 2) (by omega) this
    simpa using h
  have hdiv : (2 ^ m - 1) / 2 ^ r = 2 ^ (m - r) - 1 := by
    have hpr : 0 < 2 ^ r := Nat.pow_pos (by omega)
    have hmul : 2 ^ m - 1 = 2 ^ r * (2 ^ (m - r) - 1) + (2 ^ r - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hpow]
      have : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hmul, Nat.mul_add_div hpr, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hdiv]
  have heven : 2 ^ (m - r) % 2 = 0 := by
    cases hmr : m - r with
    | zero => omega
    | succ d => rw [Nat.pow_succ]; omega
  have hodd : (2 ^ (m - r) - 1) % 2 = 1 := by omega
  simp [hodd]

theorem natBit_of_lt_pow2 (x m : Nat) (hx : x < 2 ^ m) : natBit x m = false := by
  unfold natBit
  rw [Nat.div_eq_of_lt hx]
  rfl

theorem natBit_add_pow2_eq (x m : Nat) (hx : x < 2 ^ m) : natBit (x + 2 ^ m) m = true := by
  unfold natBit
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hx]
  rfl

theorem natBit_add_pow2_lt (x m r : Nat) (hr : r < m) : natBit (x + 2 ^ m) r = natBit x r := by
  unfold natBit
  have hpow : 2 ^ m = 2 ^ r * (2 * 2 ^ (m - r - 1)) := by
    have : 2 * 2 ^ (m - r - 1) = 2 ^ (m - r) := by
      have hm : m - r = (m - r - 1) + 1 := by omega
      conv => rhs; rw [hm]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [this, ← Nat.pow_add, show r + (m - r) = m by omega]
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  rw [hpow, Nat.add_mul_div_left _ _ hpos]
  have : (x / 2 ^ r + 2 * 2 ^ (m - r - 1)) % 2 = (x / 2 ^ r) % 2 := by omega
  simp [this]

theorem starDupPt_eq_of_bits (i x y : Nat) (h : ∀ r, r + 1 < i → natBit x r = natBit y r) :
    starDupPt i x = starDupPt i y := by
  apply canonPoint_ext
  · match i with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp only [starDupPt, starDupSlot, h n (by omega)]
  · induction i with
    | zero => rfl
    | succ i ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | n + 2 =>
        simp only [starDupPt, starDupStk, h n (by omega)]
        have ih' := ih (fun r hr => h r (by omega))
        simp only [starDupPt] at ih'
        rw [ih']

theorem starDupPt_allOnes (m : Nat) (hm : m ≥ 1) :
    starDupPt (m + 1) (2 ^ m - 1) = dupTailPt (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · have hm1 : m ≥ 1 := by omega
      have h1 := eval_wStarRev_starDupPt (m + 1) (2 ^ (m + 1) - 1) (by omega)
      have h2 := eval_wTailRev_dupTailPt (m + 1) (by omega)
      have hbit : natBit (2 ^ (m + 1) - 1) m = true := natBit_pow2_sub_one (m + 1) m (by omega)
      have hsame : starDupPt (m + 1) (2 ^ (m + 1) - 1) = starDupPt (m + 1) (2 ^ m - 1) := by
        apply starDupPt_eq_of_bits
        intro r hr
        rw [natBit_pow2_sub_one (m + 1) r (by omega), natBit_pow2_sub_one m r (by omega)]
      rw [hsame, ih hm1] at h1
      simp only [Nat.add_sub_cancel] at h1
      have hEqW : wStarRev (m + 1 == 1) (natBit (2 ^ (m + 1) - 1) m) = wTailRev (m + 1 == 1) := by
        rw [hbit]; rfl
      rw [← h1, hEqW, h2]

theorem wP1D1_eq_wTailRev (m : Nat) (hm : m ≥ 1) (p : CanonPoint) :
    evalRope (wP1D1 m) p = evalRope (wTailRev (m == 1)) p := by
  have h10 : m + 1 ≠ 0 := by omega
  have h11 : m + 1 ≠ 1 := by omega
  have h12 : (m + 1 == 2) = (m == 1) := by cases m with | zero => omega | succ r => cases r <;> rfl
  simp only [wP1D1, wPrevSpine, h10, h11, h12, ↓reduceIte]
  exact evalRope_rev_rev (wTailRev (m == 1)) p

/-- **Master `layerPt → starDupPt` Identity (`[机证]`):**
    For ALL `m ≥ 1` and ALL `idx < 2^m - 1`, transporting `layerPt m idx` by `wToStar m`
    lands on `starDupPt (m + 1) idx`! -/
theorem eval_wToStar_layerPt : ∀ (m : Nat), m ≥ 1 → ∀ idx, idx < 2 ^ m - 1 →
    evalRope (wToStar m) (layerPt m idx) = starDupPt (m + 1) idx := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro idx hidx
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : idx = 0 := by omega
      subst h0
      rfl
    · have hm1 : m ≥ 1 := by omega
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      simp only [layerPt]
      split
      · rename_i hlt
        -- Case 1 (`idx < 2^m - 1`, bit `m` is `false`): `wToStar m` cancels with `wToPM m ; wP1D1 m`!
        have hih := ih hm1 idx hlt
        have hstep1 : evalRope (wP1D1 m) (evalRope (wToPM m) (layerPt m idx)) = starDupPt (m + 1) idx := by
          rw [wP1D1_eq_wTailRev m hm1]
          have hm0' : m ≠ 0 := by omega
          have hToEq : wToPM m = ropeRev (wPrevSpine m) := by simp [wToPM, wPQIn, hm0']
          rw [hToEq]
          simpa [wToStar, evalRope_cat] using hih
        simp only [postCall1Rope, evalRope_cat, hstep1]
        rcases starDupStk_head_false (m + 1) idx with ⟨bs, hbs⟩
        have hc : stripOnes (false :: bs) = false :: bs := by rw [← hbs]; exact starDupStk_canon (m + 1) idx
        have hpt : starDupPt (m + 1) idx = ⟨starDupSlot (m + 1) idx, false :: bs, hc⟩ := by
          apply canonPoint_ext <;> simp [starDupPt, hbs]
        have hslot : starDupSlot (m + 1) idx = 1 ∨ starDupSlot (m + 1) idx = 2 := by
          match m, hm1 with
          | 1, _ => simp [starDupSlot]
          | r + 2, _ => simp only [starDupSlot]; cases natBit idx r <;> simp
        have hupd := eval_wStarRev_starDupPt (m + 1) idx (by omega)
        have hm1B : ((m + 1 == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hbit : natBit idx m = false := natBit_of_lt_pow2 idx m (by omega)
        rw [hm1B, show m + 1 - 1 = m by omega, hbit] at hupd
        rw [← hupd, hpt]
        rcases hslot with hs1 | hs2
        · rw [hs1]; exact eval_postD_wToStar_1 m hm1 bs hc
        · rw [hs2]; exact eval_postD_wToStar_2 m hm1 bs hc
      · split
        · rename_i _ heq
          -- Case 2 (`idx = 2^m - 1`, bit `m` is `false`): `ivD m = dupTailPt (m + 1) = starDupPt (m + 1) (2^m - 1)`!
          subst heq
          rcases dupTailStk_head_false (m + 1) with ⟨bs, hbs⟩
          have hc : stripOnes (false :: bs) = false :: bs := by rw [← hbs]; exact dupTailStk_canon (m + 1)
          have hpt : ivD m = ⟨1, false :: bs, hc⟩ := by
            apply canonPoint_ext <;> simp [ivD, dupTailPt, hbs]
          rw [hpt, eval_postD_wToStar_1 m hm1 bs hc, ← hpt]
          change evalRope (wStarRev false false) (dupTailPt (m + 1)) = _
          rw [← starDupPt_allOnes m hm1]
          have hupd := eval_wStarRev_starDupPt (m + 1) (2 ^ m - 1) (by omega)
          have hm1B : ((m + 1 == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hbit : natBit (2 ^ m - 1) m = false := natBit_of_lt_pow2 (2 ^ m - 1) m (by have := Nat.one_le_pow m 2 (by omega); omega)
          rw [hm1B, show m + 1 - 1 = m by omega, hbit] at hupd
          exact hupd
        · rename_i hge hne
          -- Case 3 (`2^m ≤ idx < 2^(m+1) - 1`, bit `m` is `true`): pure associativity!
          let idx' := idx - 2 ^ m
          have hidx' : idx' < 2 ^ m - 1 := by omega
          have hih := ih hm1 idx' hidx'
          have hm0' : m ≠ 0 := by omega
          have hm1B : ((m + 1 == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hToEq : wToPM m = ropeRev (wPrevSpine m) := by simp [wToPM, wPQIn, hm0']
          have hPrev : ∀ p, evalRope (ropeRev (wPrevSpine (m + 1))) p = evalRope (wTailRev (m == 1)) p := by
            intro p; simpa [wP1D1] using wP1D1_eq_wTailRev m hm1 p
          simp only [wToStar, hm1B, evalRope_cat, hToEq]
          rw [hPrev]
          have h1 : evalRope (wTailRev (m == 1)) (evalRope (ropeRev (wPrevSpine m)) (layerPt m idx')) = starDupPt (m + 1) idx' := by
            simpa [wToStar, evalRope_cat] using hih
          rw [h1]
          have hsame : starDupPt (m + 1) idx' = starDupPt (m + 1) idx := by
            apply starDupPt_eq_of_bits
            intro r hr
            have heq : idx = idx' + 2 ^ m := by dsimp only [idx']; omega
            rw [heq, natBit_add_pow2_lt idx' m r (by omega)]
          rw [hsame]
          have hupd := eval_wStarRev_starDupPt (m + 1) idx (by omega)
          have hbit : natBit idx m = true := by
            have heq : idx = idx' + 2 ^ m := by dsimp only [idx']; omega
            rw [heq]; exact natBit_add_pow2_eq idx' m (by omega)
          rw [hm1B, show m + 1 - 1 = m by omega, hbit] at hupd
          exact hupd

/-- `starDupPt (m + 1)` is injective on `0 .. 2^m - 1` (since it encodes all `m` bits!). -/
theorem eq_of_natBits_eq : ∀ (m x y : Nat), x < 2 ^ m → y < 2 ^ m →
    (∀ r < m, natBit x r = natBit y r) → x = y := by
  intro m
  induction m with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ m ih =>
    intro x y hx hy hbits
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hx' : x / 2 < 2 ^ m := by omega
    have hy' : y / 2 < 2 ^ m := by omega
    have h0 : x % 2 = y % 2 := by
      have hb := hbits 0 (by omega)
      simp only [natBit, Nat.pow_zero, Nat.div_one] at hb
      by_cases hx0 : x % 2 = 1
      · by_cases hy0 : y % 2 = 1
        · omega
        · have hy0' : y % 2 = 0 := by omega
          simp [hx0, hy0'] at hb
      · by_cases hy0 : y % 2 = 1
        · have hx0' : x % 2 = 0 := by omega
          simp [hx0', hy0] at hb
        · omega
    have hdiv : x / 2 = y / 2 := by
      apply ih (x / 2) (y / 2) hx' hy'
      intro r hr
      have hb := hbits (r + 1) (by omega)
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul] at hb
      exact hb
    omega

theorem starDupPt_inj (m x y : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (heq : starDupPt (m + 1) x = starDupPt (m + 1) y) : x = y := by
  apply eq_of_natBits_eq m x y hx hy
  have hbits : ∀ i (h : starDupPt i x = starDupPt i y), ∀ r, r + 1 < i → natBit x r = natBit y r := by
    intro i
    induction i with
    | zero => intro _ _ hr; omega
    | succ i ih =>
      match i with
      | 0 => intro _ _ hr; omega
      | 1 =>
        intro h r hr
        have hr0 : r = 0 := by omega
        subst hr0
        have hslot := congrArg CanonPoint.slot h
        simp only [starDupPt, starDupSlot] at hslot
        cases hbx : natBit x 0 <;> cases hby : natBit y 0 <;> simp [hbx, hby] at hslot ⊢
      | n + 2 =>
        intro h r hr
        have hslot := congrArg CanonPoint.slot h
        have hstk := congrArg CanonPoint.stk h
        simp only [starDupPt, starDupSlot] at hslot
        simp only [starDupPt, starDupStk] at hstk
        have hbn1 : natBit x (n + 1) = natBit y (n + 1) := by
          cases hbx : natBit x (n + 1) <;> cases hby : natBit y (n + 1) <;> simp [hbx, hby] at hslot ⊢
        have hbn : natBit x n = natBit y n := by
          cases hbx : natBit x n <;> cases hby : natBit y n <;> simp [hbx, hby] at hstk ⊢
        have htail : starDupStk (n + 2) x = starDupStk (n + 2) y := by
          rw [hbn] at hstk
          cases hby : natBit y n <;> simp [hby] at hstk <;> exact hstk
        have hprev : starDupPt (n + 2) x = starDupPt (n + 2) y := by
          apply canonPoint_ext
          · simp only [starDupPt, starDupSlot, hbn]
          · exact htail
        by_cases hrn : r = n + 1
        · subst hrn; exact hbn1
        · exact ih hprev r (by omega)
  exact fun r hr => hbits (m + 1) heq r (by omega)

theorem layerPt_inj (m i j : Nat) (hm : m ≥ 1) (hi : i < 2 ^ m - 1) (hj : j < 2 ^ m - 1)
    (heq : layerPt m i = layerPt m j) : i = j := by
  have h1 := congrArg (evalRope (wToStar m)) heq
  rw [eval_wToStar_layerPt m hm i hi, eval_wToStar_layerPt m hm j hj] at h1
  exact starDupPt_inj m i j (by omega) (by omega) h1

theorem eval_wPQIn_ivP_ne_layerPt (m idx : Nat) (hm : m ≥ 1) (hidx : idx < 2 ^ m - 1) :
    evalRope (wPQIn m) (ivP m) ≠ layerPt m idx := by
  intro heq
  have h1 := congrArg (evalRope (wToStar m)) heq
  rw [eval_wToStar_layerPt m hm idx hidx] at h1
  have hm0 : m ≠ 0 := by omega
  simp only [wToStar, wPQIn, hm0, ↓reduceIte, evalRope_cat, evalRope_rev_left] at h1
  have hiv : ivP m = if (m == 1) then pt2010 else pt3010 := by
    cases m with
    | zero => omega
    | succ r => cases r <;> rfl
  rw [hiv, ← eval_rev_wTailRev_pt30 (m == 1), evalRope_rev_right] at h1
  exact starDupPt_ne_pt30 (m + 1) idx h1.symm

/-! ### 5B. General Node-ID-Agnostic S8S10 Context Readback & `NetPerm` Invariance (`[机证]`) -/

/-- Functional S8S10 readback context (`CanonPoint → List Nat`, head = top of `dup` stack). -/
abbrev ReadCtx := CanonPoint → List Nat

def emptyCtx : ReadCtx := fun _ => []
def transportCtx (ctx : ReadCtx) (w : Rope) : ReadCtx := fun p => ctx (evalRope (ropeRev w) p)
def shiftLamCtx (ctx : ReadCtx) : ReadCtx := fun p => if p.slot = 0 then [] else ctx ⟨p.slot - 1, p.stk, p.canon⟩
def pushCtx (ctx : ReadCtx) (iv : CanonPoint) (s : Nat) : ReadCtx := fun p => if p = iv then s :: ctx p else ctx p
def popCtx (ctx : ReadCtx) (iv : CanonPoint) : ReadCtx := fun p => if p = iv then (ctx p).tail else ctx p

def lookupCell (nid : Nat) : List (Nat × Cell) → Option Cell
  | [] => none
  | (u, c) :: rest => if u == nid then some c else lookupCell nid rest

def lookupMate (ep : Endpoint) : List Wire → Option (Endpoint × Rope)
  | [] => none
  | w :: rest =>
    if w.src == ep then some (w.dst, w.rope)
    else if w.dst == ep then some (w.src, ropeRev w.rope)
    else lookupMate ep rest

/-- Single non-terminal traversal step of S8S10 context readback (node-ID-agnostic!). -/
def s8s10WalkStep (net : S8S10Net) (ep : Endpoint) (ctx : ReadCtx)
    (lamStack : List Nat) (choices : List Bool) :
    Option (Endpoint × ReadCtx × List Nat × List Bool) :=
  match lookupMate ep net.wires with
  | none => none
  | some (nxt, w) =>
    let ctx2 := transportCtx ctx w
    match nxt with
    | .root => none
    | .port nid slot =>
      match lookupCell nid net.nodes with
      | none => none
      | some c =>
        match c.tag, slot with
        | .lam, 0 => some (.port nid 2, shiftLamCtx ctx2, nid :: lamStack, choices)
        | .dupNeg, 1 =>
          match c.iv with
          | some iv => some (.port nid 0, pushCtx ctx2 iv 1, lamStack, choices)
          | none => none
        | .dupNeg, 2 =>
          match c.iv with
          | some iv => some (.port nid 0, pushCtx ctx2 iv 2, lamStack, choices)
          | none => none
        | .dupPos, 1 =>
          match c.iv with
          | some iv => some (.port nid 0, pushCtx ctx2 iv 1, lamStack, choices)
          | none => none
        | .dupPos, 2 =>
          match c.iv with
          | some iv => some (.port nid 0, pushCtx ctx2 iv 2, lamStack, choices)
          | none => none
        | .dupNeg, 0 =>
          match c.iv with
          | some iv =>
            match ctx2 iv with
            | s :: _ => some (.port nid s, popCtx ctx2 iv, lamStack, choices)
            | [] => none
          | none => none
        | .dupPos, 0 =>
          match c.iv with
          | some iv =>
            match ctx2 iv with
            | s :: _ => some (.port nid s, popCtx ctx2 iv, lamStack, choices)
            | [] => none
          | none => none
        | .app, 2 =>
          match lookupMate (.port nid 0) net.wires with
          | some (.port fnId fnSlot, w0) =>
            match lookupCell fnId net.nodes with
            | some fc =>
              if fc.tag == .app && fnSlot == 2 then
                match choices with
                | false :: rest => some (.port fnId 1, transportCtx ctx2 w0, lamStack, rest)
                | true :: rest => some (.port nid 1, ctx2, lamStack, rest)
                | [] => none
              else
                some (.port nid 1, ctx2, lamStack, choices)
            | none => none
          | _ => none
        | _, _ => none

def s8s10WalkN (net : S8S10Net) : Nat → Endpoint → ReadCtx → List Nat → List Bool →
    Option (Endpoint × ReadCtx × List Nat × List Bool)
  | 0, ep, ctx, ls, ch => some (ep, ctx, ls, ch)
  | n + 1, ep, ctx, ls, ch =>
    match s8s10WalkStep net ep ctx ls ch with
    | none => none
    | some (ep', ctx', ls', ch') => s8s10WalkN net n ep' ctx' ls' ch'

/-- Terminal Church-Boolean leaf decoder: inspects the final `.lam` port-1 binder hit! -/
def s8s10DecodeLeaf (net : S8S10Net) (ep : Endpoint) (lamStack : List Nat) : Option LTerm :=
  match lookupMate ep net.wires with
  | some (.port nid 1, _) =>
    match lookupCell nid net.nodes with
    | some c =>
      if c.tag == .lam then
        match lamStack with
        | a :: b :: _ =>
          if a == nid then some cT1
          else if b == nid then some cT0
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- **General S8S10 Context Readback (`s8s10ReadbackLeaf`):**
    Runs `fuel` non-terminal S8S10 context-carrying graph hops from `.root` under selector vector
    `choices`, then decodes the resulting Church Boolean leaf (`cT1` vs `cT0`). -/
def s8s10ReadbackLeaf (net : S8S10Net) (choices : List Bool) (fuel : Nat) : Option LTerm :=
  match s8s10WalkN net fuel .root emptyCtx [] choices with
  | none => none
  | some (ep, _, ls, _) => s8s10DecodeLeaf net ep ls

theorem s8s10WalkN_add (net : S8S10Net) (n m : Nat) (ep : Endpoint) (ctx : ReadCtx)
    (ls : List Nat) (ch : List Bool) :
    s8s10WalkN net (n + m) ep ctx ls ch =
      match s8s10WalkN net n ep ctx ls ch with
      | none => none
      | some (ep', ctx', ls', ch') => s8s10WalkN net m ep' ctx' ls' ch' := by
  induction n generalizing ep ctx ls ch with
  | zero => simp [s8s10WalkN]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, s8s10WalkN, s8s10WalkN]
    cases h : s8s10WalkStep net ep ctx ls ch with
    | none => rfl
    | some st => rcases st with ⟨ep', ctx', ls', ch'⟩; exact ih ep' ctx' ls' ch'

/-- Exact uniqueness-based lookup lemmas (invariant under `List.Perm`!). -/
theorem lookupCell_of_unique {ns : List (Nat × Cell)} {u : Nat} {c : Cell}
    (hmem : (u, c) ∈ ns) (huniq : ∀ p ∈ ns, p.1 = u → p = (u, c)) :
    lookupCell u ns = some c := by
  induction ns with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨v, cv⟩
    simp only [lookupCell]
    by_cases hv : v = u
    · subst hv
      have hpair := huniq (v, cv) (List.mem_cons_self ..) rfl
      injection hpair with _ hcv
      simp [hcv]
    · have hbeq : (v == u) = false := beq_eq_false_iff_ne.mpr hv
      rw [hbeq]
      rcases List.mem_cons.mp hmem with hhd | htl
      · injection hhd with hvu _; exact absurd hvu.symm hv
      · exact ih htl (fun p hp => huniq p (List.mem_cons_of_mem _ hp))

theorem lookupMate_src_of_unique {ws : List Wire} {w0 : Wire}
    (hmem : w0 ∈ ws)
    (huniq : ∀ w ∈ ws, (w.src = w0.src ∨ w.dst = w0.src) → w = w0)
    (hne : w0.src ≠ w0.dst) :
    lookupMate w0.src ws = some (w0.dst, w0.rope) := by
  induction ws with
  | nil => cases hmem
  | cons w tl ih =>
    simp only [lookupMate]
    by_cases hs : w.src = w0.src
    · have hw := huniq w (List.mem_cons_self ..) (Or.inl hs)
      subst hw; simp
    · by_cases hd : w.dst = w0.src
      · have hw := huniq w (List.mem_cons_self ..) (Or.inr hd)
        subst hw; exact absurd hd.symm hne
      · have hbs : (w.src == w0.src) = false := beq_eq_false_iff_ne.mpr hs
        have hbd : (w.dst == w0.src) = false := beq_eq_false_iff_ne.mpr hd
        simp only [hbs, hbd, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl hs
        · exact ih htl (fun w' hw' => huniq w' (List.mem_cons_of_mem _ hw'))

theorem lookupMate_dst_of_unique {ws : List Wire} {w0 : Wire}
    (hmem : w0 ∈ ws)
    (huniq : ∀ w ∈ ws, (w.src = w0.dst ∨ w.dst = w0.dst) → w = w0)
    (hne : w0.src ≠ w0.dst) :
    lookupMate w0.dst ws = some (w0.src, ropeRev w0.rope) := by
  induction ws with
  | nil => cases hmem
  | cons w tl ih =>
    simp only [lookupMate]
    by_cases hs : w.src = w0.dst
    · have hw := huniq w (List.mem_cons_self ..) (Or.inl hs)
      subst hw; exact absurd hs hne
    · by_cases hd : w.dst = w0.dst
      · have hw := huniq w (List.mem_cons_self ..) (Or.inr hd)
        subst hw
        have hbs : (w.src == w.dst) = false := beq_eq_false_iff_ne.mpr hne
        simp [hbs]
      · have hbs : (w.src == w0.dst) = false := beq_eq_false_iff_ne.mpr hs
        have hbd : (w.dst == w0.dst) = false := beq_eq_false_iff_ne.mpr hd
        simp only [hbs, hbd, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl hd
        · exact ih htl (fun w' hw' => huniq w' (List.mem_cons_of_mem _ hw'))

/-- Well-formedness of `(nfNet k x)` (unique node IDs, unique wire endpoints, no self-port loops).
    Immediately lifts ALL `lookupCell`/`lookupMate` calls across ANY `NetPerm nf (nfNet k x)`! -/
theorem nfNet_lookupCell_of_perm {k : Nat} {x : Fin (2 ^ k)} (hk : k ≥ 2)
    {nf : S8S10Net} (hperm : NetPerm nf (nfNet k x)) :
    ∀ u c, (u, c) ∈ (nfNet k x).nodes → lookupCell u nf.nodes = some c := by
  have huniq : ∀ u c, (u, c) ∈ (nfNet k x).nodes →
      ∀ p ∈ (nfNet k x).nodes, p.1 = u → p = (u, c) := by
    have hL_mem : ∀ m p, p ∈ nfLayersN k m →
        ∃ r < m, p = (nfDNode k r, cDupNeg (ivD r)) ∨ p = (nfCNode k r, cDupNeg pt10) ∨
                 p = (nfQNode k r, cDupPos (ivP r)) ∨ p = (nfPNode k r, cDupPos (ivP r)) := by
      intro m
      induction m with
      | zero => intro _ h; cases h
      | succ m ih =>
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rcases ih p h1 with ⟨r, hr, hc⟩; exact ⟨r, by omega, hc⟩
        · simp only [nfLayerNodes, List.mem_cons, List.not_mem_nil, or_false] at h2
          exact ⟨m, by omega, h2⟩
    have hClassify : ∀ p, p ∈ (nfNet k x).nodes →
        (p = (t1_2' k, cEraNeg) ∨ p = (t0_2' k, cEraNeg) ∨ p = (appP2' k, cApp) ∨
         p = (t1_1' k, cLam) ∨ p = (t1_0' k, cLam) ∨ p = (t0_1' k, cLam) ∨ p = (t0_0' k, cLam) ∨
         p = (starId k, cDupPos (starDupPt k x.val)) ∨ p = (appQ' k, cApp) ∨ p = (appP1' k, cApp) ∨
         p = (lamQ' k, cLam) ∨ p = (lamP' k, cLam) ∨ p = (tailId k, cDupNeg (dupTailPt k))) ∨
        (∃ r < k, p = (nfDNode k r, cDupNeg (ivD r)) ∨ p = (nfCNode k r, cDupNeg pt10) ∨
                  p = (nfQNode k r, cDupPos (ivP r)) ∨ p = (nfPNode k r, cDupPos (ivP r))) := by
      intro p hp
      simp only [nfNet] at hp
      rcases List.mem_append.mp hp with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [nfShellNodes, List.mem_cons, List.not_mem_nil, or_false] at h1
          exact Or.inl (by rcases h1 with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
        · exact Or.inr (hL_mem k p h2)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        exact Or.inl (by simp [h3])
    intro u c huc p hp hpu
    have h1 := hClassify (u, c) huc
    have h2 := hClassify p hp
    rcases p with ⟨v, cp⟩
    simp only at hpu
    rcases h1 with hs1 | ⟨r1, hr1, hl1⟩
    · rcases h2 with hs2 | ⟨r2, hr2, hl2⟩
      · rcases hs1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
        (injection h1 with hu1 hc1; injection h2 with hv2 hcp2; subst hu1 hc1 hv2 hcp2;
         first | rfl | (simp only [t1_2', t0_2', appP2', t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP', tailId] at hpu; omega))
      · rcases hs1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases hl2 with h2 | h2 | h2 | h2 <;>
        (injection h1 with hu1 hc1; injection h2 with hv2 hcp2; subst hu1 hc1 hv2 hcp2;
         simp only [t1_2', t0_2', appP2', t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP', tailId,
          nfDNode, nfCNode, nfQNode, nfPNode, p3Base] at hpu; omega)
    · rcases h2 with hs2 | ⟨r2, hr2, hl2⟩
      · rcases hl1 with h1 | h1 | h1 | h1 <;>
        rcases hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
        (injection h1 with hu1 hc1; injection h2 with hv2 hcp2; subst hu1 hc1 hv2 hcp2;
         simp only [t1_2', t0_2', appP2', t1_1', t1_0', t0_1', t0_0', starId, appQ', appP1', lamQ', lamP', tailId,
          nfDNode, nfCNode, nfQNode, nfPNode, p3Base] at hpu; omega)
      · rcases hl1 with h1 | h1 | h1 | h1 <;> rcases hl2 with h2 | h2 | h2 | h2 <;>
        (injection h1 with hu1 hc1; injection h2 with hv2 hcp2; subst hu1 hc1 hv2 hcp2;
         simp only [nfDNode, nfCNode, nfQNode, nfPNode, p3Base] at hpu;
         first | omega | (have hr : r2 = r1 := (by omega); rw [hr]))
  intro u c hmem
  exact lookupCell_of_unique (hperm.1.symm.subset hmem)
    (fun p hp hpu => huniq u c hmem p (hperm.1.subset hp) hpu)

/-- Every wire endpoint in `(nfNet k x).wires` uniquely determines its wire (and has `src ≠ dst`). -/
theorem nfNet_wires_unique {k : Nat} {x : Fin (2 ^ k)} (hk : k ≥ 2) :
    (∀ w ∈ (nfNet k x).wires, w.src ≠ w.dst) ∧
    (∀ w0 ∈ (nfNet k x).wires, ∀ w ∈ (nfNet k x).wires,
      (w.src = w0.src ∨ w.dst = w0.src ∨ w.src = w0.dst ∨ w.dst = w0.dst) → w = w0) := by
  -- Assign a unique canonical key to every endpoint: `.root ↦ 0`, `.port nid slot ↦ 4 * nid + slot + 1`
  -- Wait: even simpler, classify membership in `(nfNet k x).wires` into shell (14), tail (4), or layer `r < k` (6)!
  have hL_mem : ∀ m w, w ∈ nfLayersW k m → ∃ r < m, w ∈ nfLayerWires k r := by
    intro m
    induction m with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · rcases ih w h1 with ⟨r, hr, hc⟩; exact ⟨r, by omega, hc⟩
      · exact ⟨m, by omega, h2⟩
  have hClassify : ∀ w ∈ (nfNet k x).wires,
      (w ∈ nfShellWires k x.val ∨ w ∈ nfTailWires k) ∨ (∃ r < k, w ∈ nfLayerWires k r) := by
    intro w hw
    simp only [nfNet] at hw
    rcases List.mem_append.mp hw with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (hL_mem k w h2)
    · exact Or.inl (Or.inr h3)
  have hEpDisj : ∀ w1 w2, w1 ∈ (nfNet k x).wires → w2 ∈ (nfNet k x).wires →
      (w1.src = w2.src ∨ w1.src = w2.dst ∨ w1.dst = w2.src ∨ w1.dst = w2.dst) → w1 = w2 := by
    intro w1 w2 hw1 hw2 hshare
    let wireOfEp (e : Endpoint) : Option Wire :=
      match e with
      | .root => some { src := .port (lamP' k) 0, dst := .root, rope := .id }
      | .port u s =>
        if u < 58 * k + 62 then
          match u - (58 * k + 30), s with
          | 0, 0 => some { src := .port (lamP' k) 0, dst := .root, rope := .id }
          | 0, 1 => some { src := .port (appP1' k) 0, dst := .port (lamP' k) 1, rope := ropeRev wP0 }
          | 0, 2 => some { src := .port (lamQ' k) 0, dst := .port (lamP' k) 2, rope := .id }
          | 3, 0 => some { src := .port (lamQ' k) 0, dst := .port (lamP' k) 2, rope := .id }
          | 3, 1 => some { src := .port (appQ' k) 0, dst := .port (lamQ' k) 1, rope := ropeRev x0p }
          | 3, 2 => some { src := .port (lamQ' k) 2, dst := .port (nfCNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) }
          | 6, 0 => some { src := .port (appP1' k) 0, dst := .port (lamP' k) 1, rope := ropeRev wP0 }
          | 6, 1 => some { src := .port (nfPNode k 0) 0, dst := .port (appP1' k) 1, rope := ropeRev wTInit }
          | 6, 2 => some { src := .port (appP2' k) 0, dst := .port (appP1' k) 2, rope := .id }
          | 9, 0 => some { src := .port (appQ' k) 0, dst := .port (lamQ' k) 1, rope := ropeRev x0p }
          | 9, 1 => some { src := .port (starId k) 0, dst := .port (appQ' k) 1, rope := w2AppQArg (wChain k) (wStarRev false (natBit x.val (k - 1))) }
          | 9, 2 => some { src := .port (tailId k) 0, dst := .port (appQ' k) 2, rope := w2AppQArg (wChain k) (wTailRev false) }
          | 14, 0 => some { src := .port (starId k) 0, dst := .port (appQ' k) 1, rope := w2AppQArg (wChain k) (wStarRev false (natBit x.val (k - 1))) }
          | 14, 1 => some { src := .port (t0_0' k) 0, dst := .port (starId k) 1, rope := wTAcc k x.val }
          | 14, 2 => some { src := .port (t1_0' k) 0, dst := .port (starId k) 2, rope := wTAcc k x.val }
          | 15, 0 => some { src := .port (t0_0' k) 0, dst := .port (starId k) 1, rope := wTAcc k x.val }
          | 15, 1 => some { src := .port (t0_1' k) 2, dst := .port (t0_0' k) 1, rope := x0m }
          | 15, 2 => some { src := .port (t0_1' k) 0, dst := .port (t0_0' k) 2, rope := .id }
          | 18, 0 => some { src := .port (t0_1' k) 0, dst := .port (t0_0' k) 2, rope := .id }
          | 18, 1 => some { src := .port (t0_2' k) 0, dst := .port (t0_1' k) 1, rope := .id }
          | 18, 2 => some { src := .port (t0_1' k) 2, dst := .port (t0_0' k) 1, rope := x0m }
          | 21, 0 => some { src := .port (t1_0' k) 0, dst := .port (starId k) 2, rope := wTAcc k x.val }
          | 21, 1 => some { src := .port (t1_2' k) 0, dst := .port (t1_0' k) 1, rope := .id }
          | 21, 2 => some { src := .port (t1_1' k) 0, dst := .port (t1_0' k) 2, rope := .id }
          | 24, 0 => some { src := .port (t1_1' k) 0, dst := .port (t1_0' k) 2, rope := .id }
          | 24, 1 => some { src := .port (t1_1' k) 2, dst := .port (t1_1' k) 1, rope := .id }
          | 24, 2 => some { src := .port (t1_1' k) 2, dst := .port (t1_1' k) 1, rope := .id }
          | 27, 0 => some { src := .port (appP2' k) 0, dst := .port (appP1' k) 2, rope := .id }
          | 27, 1 => some { src := .port (nfQNode k 0) 0, dst := .port (appP2' k) 1, rope := ropeRev wTInit }
          | 27, 2 => some { src := .port (nfCNode k 0) 0, dst := .port (appP2' k) 2, rope := x0p }
          | 30, 0 => some { src := .port (t0_2' k) 0, dst := .port (t0_1' k) 1, rope := .id }
          | 31, 0 => some { src := .port (t1_2' k) 0, dst := .port (t1_0' k) 1, rope := .id }
          | _, _ => none
        else if u = tailId k then
          match s with
          | 0 => some { src := .port (tailId k) 0, dst := .port (appQ' k) 2, rope := w2AppQArg (wChain k) (wTailRev false) }
          | 1 => some { src := .port (nfPNode k (k - 1)) 2, dst := .port (tailId k) 1, rope := ropeRev (wPrevSpine k) }
          | 2 => some { src := .port (nfQNode k (k - 1)) 2, dst := .port (tailId k) 2, rope := ropeRev (wPrevSpine k) }
          | _ => none
        else
          let r := (u - (58 * k + 62)) / 12
          let off := (u - (58 * k + 62)) % 12
          match off, s with
          | 9, 2 => some { src := .port (nfQNode k r) 1, dst := .port (nfDNode k r) 2, rope := ropeRev (wPrevSpine (r + 1)) }
          | 5, 1 => some { src := .port (nfQNode k r) 1, dst := .port (nfDNode k r) 2, rope := ropeRev (wPrevSpine (r + 1)) }
          | 9, 1 => some { src := .port (nfPNode k r) 1, dst := .port (nfDNode k r) 1, rope := ropeRev (wPrevSpine (r + 1)) }
          | 2, 1 => some { src := .port (nfPNode k r) 1, dst := .port (nfDNode k r) 1, rope := ropeRev (wPrevSpine (r + 1)) }
          | 9, 0 => some { src := .port (nfDNode k r) 0, dst := .port (nfCNode k r) 2, rope := wTailOut (r == 0) }
          | 6, 2 => some { src := .port (nfDNode k r) 0, dst := .port (nfCNode k r) 2, rope := wTailOut (r == 0) }
          | 6, 0 =>
            let epCIn := if r = 0 then .port (appP2' k) 2 else .port (nfCNode k (r - 1)) 1
            let wCIn  := if r = 0 then x0p else .rev wB1
            some { src := .port (nfCNode k r) 0, dst := epCIn, rope := wCIn }
          | 5, 0 =>
            let epQIn := if r = 0 then .port (appP2' k) 1 else .port (nfQNode k (r - 1)) 2
            let wPQIn := if r = 0 then ropeRev wTInit else wPrevSpine r
            some { src := .port (nfQNode k r) 0, dst := epQIn, rope := wPQIn }
          | 2, 0 =>
            let epPIn := if r = 0 then .port (appP1' k) 1 else .port (nfPNode k (r - 1)) 2
            let wPQIn := if r = 0 then ropeRev wTInit else wPrevSpine r
            some { src := .port (nfPNode k r) 0, dst := epPIn, rope := wPQIn }
          | 6, 1 =>
            if r + 1 < k then some { src := .port (nfCNode k (r + 1)) 0, dst := .port (nfCNode k r) 1, rope := .rev wB1 }
            else some { src := .port (lamQ' k) 2, dst := .port (nfCNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) }
          | 5, 2 =>
            if r + 1 < k then some { src := .port (nfQNode k (r + 1)) 0, dst := .port (nfQNode k r) 2, rope := wPrevSpine (r + 1) }
            else some { src := .port (nfQNode k (k - 1)) 2, dst := .port (tailId k) 2, rope := ropeRev (wPrevSpine k) }
          | 2, 2 =>
            if r + 1 < k then some { src := .port (nfPNode k (r + 1)) 0, dst := .port (nfPNode k r) 2, rope := wPrevSpine (r + 1) }
            else some { src := .port (nfPNode k (k - 1)) 2, dst := .port (tailId k) 1, rope := ropeRev (wPrevSpine k) }
          | _, _ => none
    have hOwns : ∀ w ∈ (nfNet k x).wires, wireOfEp w.src = some w ∧ wireOfEp w.dst = some w := by
      have hLayerHit : ∀ (r : Nat) (hr : r < k),
          (¬ (nfDNode k r < 58 * k + 62) ∧ nfDNode k r ≠ tailId k ∧ (nfDNode k r - (58 * k + 62)) / 12 = r ∧ (nfDNode k r - (58 * k + 62)) % 12 = 9) ∧
          (¬ (nfCNode k r < 58 * k + 62) ∧ nfCNode k r ≠ tailId k ∧ (nfCNode k r - (58 * k + 62)) / 12 = r ∧ (nfCNode k r - (58 * k + 62)) % 12 = 6) ∧
          (¬ (nfQNode k r < 58 * k + 62) ∧ nfQNode k r ≠ tailId k ∧ (nfQNode k r - (58 * k + 62)) / 12 = r ∧ (nfQNode k r - (58 * k + 62)) % 12 = 5) ∧
          (¬ (nfPNode k r < 58 * k + 62) ∧ nfPNode k r ≠ tailId k ∧ (nfPNode k r - (58 * k + 62)) / 12 = r ∧ (nfPNode k r - (58 * k + 62)) % 12 = 2) := by
        intro r hr
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
          (simp only [nfDNode, nfCNode, nfQNode, nfPNode, p3Base, tailId]; omega)
      have hsh_lamP : lamP' k < 58 * k + 62 ∧ lamP' k - (58 * k + 30) = 0 := by unfold lamP'; omega
      have hsh_lamQ : lamQ' k < 58 * k + 62 ∧ lamQ' k - (58 * k + 30) = 3 := by unfold lamQ'; omega
      have hsh_appP1 : appP1' k < 58 * k + 62 ∧ appP1' k - (58 * k + 30) = 6 := by unfold appP1'; omega
      have hsh_appQ : appQ' k < 58 * k + 62 ∧ appQ' k - (58 * k + 30) = 9 := by unfold appQ'; omega
      have hsh_star : starId k < 58 * k + 62 ∧ starId k - (58 * k + 30) = 14 := by unfold starId; omega
      have hsh_t00 : t0_0' k < 58 * k + 62 ∧ t0_0' k - (58 * k + 30) = 15 := by unfold t0_0'; omega
      have hsh_t01 : t0_1' k < 58 * k + 62 ∧ t0_1' k - (58 * k + 30) = 18 := by unfold t0_1'; omega
      have hsh_t10 : t1_0' k < 58 * k + 62 ∧ t1_0' k - (58 * k + 30) = 21 := by unfold t1_0'; omega
      have hsh_t11 : t1_1' k < 58 * k + 62 ∧ t1_1' k - (58 * k + 30) = 24 := by unfold t1_1'; omega
      have hsh_appP2 : appP2' k < 58 * k + 62 ∧ appP2' k - (58 * k + 30) = 27 := by unfold appP2'; omega
      have hsh_t02 : t0_2' k < 58 * k + 62 ∧ t0_2' k - (58 * k + 30) = 30 := by unfold t0_2'; omega
      have hsh_t12 : t1_2' k < 58 * k + 62 ∧ t1_2' k - (58 * k + 30) = 31 := by unfold t1_2'; omega
      have hTl : ¬ (tailId k < 58 * k + 62) := by unfold tailId; omega
      intro w hw
      rcases hClassify w hw with (hsh | htl) | ⟨r, hr, hlay⟩
      · simp only [nfShellWires, List.mem_cons, List.not_mem_nil, or_false] at hsh
        rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (constructor <;> dsimp only [wireOfEp] <;>
           first
           | rfl
           | rw [if_pos hsh_lamP.1, hsh_lamP.2]
           | rw [if_pos hsh_lamQ.1, hsh_lamQ.2]
           | rw [if_pos hsh_appP1.1, hsh_appP1.2]
           | rw [if_pos hsh_appQ.1, hsh_appQ.2]
           | rw [if_pos hsh_star.1, hsh_star.2]
           | rw [if_pos hsh_t00.1, hsh_t00.2]
           | rw [if_pos hsh_t01.1, hsh_t01.2]
           | rw [if_pos hsh_t10.1, hsh_t10.2]
           | rw [if_pos hsh_t11.1, hsh_t11.2]
           | rw [if_pos hsh_appP2.1, hsh_appP2.2]
           | rw [if_pos hsh_t02.1, hsh_t02.2]
           | rw [if_pos hsh_t12.1, hsh_t12.2])
      · simp only [nfTailWires, List.mem_cons, List.not_mem_nil, or_false] at htl
        rcases htl with rfl | rfl | rfl | rfl
        · have h := (hLayerHit (k - 1) (by omega)).2.2.1
          have hnk : ¬ (k - 1 + 1 < k) := by omega
          constructor
          · dsimp only [wireOfEp]; rw [if_neg h.1, if_neg h.2.1, h.2.2.1, h.2.2.2]; dsimp only; rw [if_neg hnk]
          · dsimp only [wireOfEp]; rw [if_neg hTl, if_pos rfl]
        · have h := (hLayerHit (k - 1) (by omega)).2.2.2
          have hnk : ¬ (k - 1 + 1 < k) := by omega
          constructor
          · dsimp only [wireOfEp]; rw [if_neg h.1, if_neg h.2.1, h.2.2.1, h.2.2.2]; dsimp only; rw [if_neg hnk]
          · dsimp only [wireOfEp]; rw [if_neg hTl, if_pos rfl]
        · have h := (hLayerHit (k - 1) (by omega)).2.1
          have hnk : ¬ (k - 1 + 1 < k) := by omega
          constructor
          · dsimp only [wireOfEp]; rw [if_pos hsh_lamQ.1, hsh_lamQ.2]
          · dsimp only [wireOfEp]; rw [if_neg h.1, if_neg h.2.1, h.2.2.1, h.2.2.2]; dsimp only; rw [if_neg hnk]
        · constructor
          · dsimp only [wireOfEp]; rw [if_neg hTl, if_pos rfl]
          · dsimp only [wireOfEp]; rw [if_pos hsh_appQ.1, hsh_appQ.2]
      · simp only [nfLayerWires, List.mem_cons, List.not_mem_nil, or_false] at hlay
        have hD := (hLayerHit r hr).1
        have hC := (hLayerHit r hr).2.1
        have hQ := (hLayerHit r hr).2.2.1
        have hP := (hLayerHit r hr).2.2.2
        rcases hlay with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by dsimp only [wireOfEp]; rw [if_neg hQ.1, if_neg hQ.2.1, hQ.2.2.1, hQ.2.2.2],
                 by dsimp only [wireOfEp]; rw [if_neg hD.1, if_neg hD.2.1, hD.2.2.1, hD.2.2.2]⟩
        · exact ⟨by dsimp only [wireOfEp]; rw [if_neg hP.1, if_neg hP.2.1, hP.2.2.1, hP.2.2.2],
                 by dsimp only [wireOfEp]; rw [if_neg hD.1, if_neg hD.2.1, hD.2.2.1, hD.2.2.2]⟩
        · exact ⟨by dsimp only [wireOfEp]; rw [if_neg hD.1, if_neg hD.2.1, hD.2.2.1, hD.2.2.2],
                 by dsimp only [wireOfEp]; rw [if_neg hC.1, if_neg hC.2.1, hC.2.2.1, hC.2.2.2]⟩
        · constructor
          · dsimp only [wireOfEp]; rw [if_neg hC.1, if_neg hC.2.1, hC.2.2.1, hC.2.2.2]
          · cases r with
            | zero =>
              dsimp only [wireOfEp]; rw [if_pos rfl, if_pos rfl]; dsimp only; rw [if_pos hsh_appP2.1, hsh_appP2.2]
            | succ r' =>
              have hC' := (hLayerHit r' (by omega)).2.1
              have hlt' : r' + 1 < k := by omega
              dsimp only [wireOfEp]
              rw [if_neg (Nat.add_one_ne_zero r'), if_neg (Nat.add_one_ne_zero r'), Nat.add_sub_cancel]; dsimp only
              rw [if_neg hC'.1, if_neg hC'.2.1, hC'.2.2.1, hC'.2.2.2]; dsimp only; rw [if_pos hlt']
        · constructor
          · dsimp only [wireOfEp]; rw [if_neg hQ.1, if_neg hQ.2.1, hQ.2.2.1, hQ.2.2.2]
          · cases r with
            | zero =>
              dsimp only [wireOfEp]; rw [if_pos rfl, if_pos rfl]; dsimp only; rw [if_pos hsh_appP2.1, hsh_appP2.2]
            | succ r' =>
              have hQ' := (hLayerHit r' (by omega)).2.2.1
              have hlt' : r' + 1 < k := by omega
              dsimp only [wireOfEp]
              rw [if_neg (Nat.add_one_ne_zero r'), if_neg (Nat.add_one_ne_zero r'), Nat.add_sub_cancel]; dsimp only
              rw [if_neg hQ'.1, if_neg hQ'.2.1, hQ'.2.2.1, hQ'.2.2.2]; dsimp only; rw [if_pos hlt']
        · constructor
          · dsimp only [wireOfEp]; rw [if_neg hP.1, if_neg hP.2.1, hP.2.2.1, hP.2.2.2]
          · cases r with
            | zero =>
              dsimp only [wireOfEp]; rw [if_pos rfl, if_pos rfl]; dsimp only; rw [if_pos hsh_appP1.1, hsh_appP1.2]
            | succ r' =>
              have hP' := (hLayerHit r' (by omega)).2.2.2
              have hlt' : r' + 1 < k := by omega
              dsimp only [wireOfEp]
              rw [if_neg (Nat.add_one_ne_zero r'), if_neg (Nat.add_one_ne_zero r'), Nat.add_sub_cancel]; dsimp only
              rw [if_neg hP'.1, if_neg hP'.2.1, hP'.2.2.1, hP'.2.2.2]; dsimp only; rw [if_pos hlt']
    rcases hOwns w1 hw1 with ⟨hs1, hd1⟩
    rcases hOwns w2 hw2 with ⟨hs2, hd2⟩
    rcases hshare with h | h | h | h
    · exact Option.some.inj (hs1.symm.trans (h ▸ hs2))
    · exact Option.some.inj (hs1.symm.trans (h ▸ hd2))
    · exact Option.some.inj (hd1.symm.trans (h ▸ hs2))
    · exact Option.some.inj (hd1.symm.trans (h ▸ hd2))
  refine ⟨?_, ?_⟩
  · intro w hw hsd
    rcases hClassify w hw with (hsh | htl) | ⟨r, hr, hlay⟩
    · simp only [nfShellWires, List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try cases hsd) <;>
        (injection hsd with hu hs; simp only [t1_1', t1_2', t1_0', t0_2', t0_1', t0_0',
          appP2', appP1', starId, appQ', lamQ', lamP'] at hu; omega)
    · simp only [nfTailWires, List.mem_cons, List.not_mem_nil, or_false] at htl
      rcases htl with rfl | rfl | rfl | rfl <;>
        (injection hsd with hu hs; simp only [nfQNode, nfPNode, nfCNode, p3Base, tailId, lamQ', appQ'] at hu; omega)
    · simp only [nfLayerWires, List.mem_cons, List.not_mem_nil, or_false] at hlay
      rcases hlay with rfl | rfl | rfl | rfl | rfl | rfl
      · injection hsd with hu _; simp only [nfQNode, nfDNode, p3Base] at hu; omega
      · injection hsd with hu _; simp only [nfPNode, nfDNode, p3Base] at hu; omega
      · injection hsd with hu _; simp only [nfDNode, nfCNode, p3Base] at hu; omega
      · cases r with
        | zero => simp only [↓reduceIte] at hsd; injection hsd with hu _; simp only [nfCNode, p3Base, appP2'] at hu; omega
        | succ r' => simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte] at hsd; injection hsd with hu _; simp only [nfCNode, p3Base] at hu; omega
      · cases r with
        | zero => simp only [↓reduceIte] at hsd; injection hsd with hu _; simp only [nfQNode, p3Base, appP2'] at hu; omega
        | succ r' => simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte] at hsd; injection hsd with hu _; simp only [nfQNode, p3Base] at hu; omega
      · cases r with
        | zero => simp only [↓reduceIte] at hsd; injection hsd with hu _; simp only [nfPNode, p3Base, appP1'] at hu; omega
        | succ r' => simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte] at hsd; injection hsd with hu _; simp only [nfPNode, p3Base] at hu; omega
  · intro w0 hw0 w hw hor
    rcases hor with h | h | h | h
    · exact hEpDisj w w0 hw hw0 (Or.inl h)
    · exact hEpDisj w w0 hw hw0 (Or.inr (Or.inr (Or.inl h)))
    · exact hEpDisj w w0 hw hw0 (Or.inr (Or.inl h))
    · exact hEpDisj w w0 hw hw0 (Or.inr (Or.inr (Or.inr h)))

theorem nfNet_lookupMate_src_of_perm {k : Nat} {x : Fin (2 ^ k)} (hk : k ≥ 2)
    {nf : S8S10Net} (hperm : NetPerm nf (nfNet k x)) {w0 : Wire} (hmem : w0 ∈ (nfNet k x).wires) :
    lookupMate w0.src nf.wires = some (w0.dst, w0.rope) := by
  have hu := nfNet_wires_unique (k := k) (x := x) hk
  exact lookupMate_src_of_unique (hperm.2.1.symm.subset hmem)
    (fun w hw h => hu.2 w0 hmem w (hperm.2.1.subset hw) (by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)))
    (hu.1 w0 hmem)

theorem nfNet_lookupMate_dst_of_perm {k : Nat} {x : Fin (2 ^ k)} (hk : k ≥ 2)
    {nf : S8S10Net} (hperm : NetPerm nf (nfNet k x)) {w0 : Wire} (hmem : w0 ∈ (nfNet k x).wires) :
    lookupMate w0.dst nf.wires = some (w0.src, ropeRev w0.rope) := by
  have hu := nfNet_wires_unique (k := k) (x := x) hk
  exact lookupMate_dst_of_unique (hperm.2.1.symm.subset hmem)
    (fun w hw h => hu.2 w0 hmem w (hperm.2.1.subset hw) (by rcases h with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))))
    (hu.1 w0 hmem)

/-- Exact fuel schedule for walking layer `m` and full readback. -/
def walkFuel : Nat → Nat
  | 0 => 1
  | m + 1 => 2 * walkFuel m + 5

def readbackFuel (k : Nat) : Nat := walkFuel k + 7

def enterEp (k : Nat) : Nat → Endpoint
  | 0 => .port (nfCNode k 0) 0
  | m + 1 => if m + 1 = k then .port (lamQ' k) 2 else .port (nfCNode k (m + 1)) 0

/--Wait: clean `enterEp` & `exitEp` directly at the wire source BEFORE crossing into the layer! -/
def layerStartEp (k m : Nat) : Endpoint :=
  if m = k then .port (lamQ' k) 2 else .port (nfCNode k m) 0

def layerExitEp (k m : Nat) (b : Bool) : Endpoint :=
  match m with
  | 0 => if b then .port (appP2' k) 1 else .port (appP1' k) 1
  | r + 1 => if b then .port (nfQNode k r) 2 else .port (nfPNode k r) 2

def layerInRope (k m : Nat) : Rope :=
  if m = k then w2BodyQ (wChain k) (.rev wB1) else wCIn m

def lastBit : List Bool → Bool
  | [] => false
  | [b] => b
  | _ :: rest => lastBit rest

theorem lastBit_append {l1 l2 : List Bool} (h : l2 ≠ []) : lastBit (l1 ++ l2) = lastBit l2 := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => cases l2 with | nil => exact absurd rfl h | cons _ _ => exact ih
    | cons _ _ => exact ih

theorem mem_nfLayersN_of_lt {k m r : Nat} (hr : r < m) :
    ∀ p ∈ nfLayerNodes k r, p ∈ nfLayersN k m := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro p hp
    rw [nfLayersN, List.mem_append]
    by_cases hrm : r = m
    · subst hrm; exact Or.inr hp
    · exact Or.inl (ih (by omega) p hp)

theorem mem_nfLayersW_of_lt {k m r : Nat} (hr : r < m) :
    ∀ w ∈ nfLayerWires k r, w ∈ nfLayersW k m := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro w hw
    rw [nfLayersW, List.mem_append]
    by_cases hrm : r = m
    · subst hrm; exact Or.inr hw
    · exact Or.inl (ih (by omega) w hw)

theorem transportCtx_comp (ctx : ReadCtx) (w1 w2 : Rope) (p : CanonPoint) :
    transportCtx (transportCtx ctx w1) w2 p = transportCtx ctx (ropeCat w1 w2) p := by
  simp only [transportCtx, evalRope_ropeRev_cat]

theorem evalRope_ropeRev_eq_iff (w : Rope) (p q : CanonPoint) :
    evalRope (ropeRev w) p = q ↔ p = evalRope w q := by
  constructor
  · intro h; rw [← h, evalRope_rev_right]
  · intro h; rw [h, evalRope_rev_left]

/-- **Master Inductive Backbone Readback Theorem (`nfNet_layer_walk` `[机证]`):**
    For ALL `k ≥ 2`, ALL `x : Fin (2 ^ k)`, ANY `nf` with `NetPerm nf (nfNet k x)`,
    ALL `m ≤ k`, ANY `xs` of length `2 ^ m`, ANY suffix `rest`, ANY context `ctx`, and ANY `ls`:
    walking `walkFuel m` steps from `layerStartEp k m` with context `ctx` crosses `layerInRope k m`,
    executes the `m`-layer binary selector machine on `xs`, and exits at `layerExitEp k m (lastBit xs)`
    with remaining choices `rest` and exact output context `ctx_out` recording EVERY bit `xs[idx]!`
    (`idx < 2^m - 1`) at `layerPt m idx` on top of the transported background `ctx`! -/
theorem nfNet_layer_walk (k : Nat) (x : Fin (2 ^ k)) (hk : k ≥ 2)
    {nf : S8S10Net} (hperm : NetPerm nf (nfNet k x)) :
    ∀ m, m ≤ k →
      ∀ (xs rest : List Bool), xs.length = 2 ^ m → ∀ (ctx : ReadCtx) (ls : List Nat),
        ∃ ctx_out : ReadCtx,
          s8s10WalkN nf (walkFuel m) (layerStartEp k m) ctx ls (xs ++ rest) =
            some (layerExitEp k m (lastBit xs), ctx_out, ls, rest) ∧
          (∀ idx, idx < 2 ^ m - 1 →
            ctx_out (layerPt m idx) =
              (if xs[idx]! then 2 else 1) ::
                transportCtx (transportCtx ctx (layerInRope k m)) (netLoopRope m) (layerPt m idx)) ∧
          (∀ q, (∀ idx, idx < 2 ^ m - 1 → q ≠ layerPt m idx) →
            ctx_out q =
              transportCtx (transportCtx ctx (layerInRope k m)) (netLoopRope m) q) := by
  have hCell := nfNet_lookupCell_of_perm hk hperm
  have hMateS : ∀ {w0}, w0 ∈ (nfNet k x).wires → lookupMate w0.src nf.wires = some (w0.dst, w0.rope) :=
    fun hw => nfNet_lookupMate_src_of_perm hk hperm hw
  have hMateD : ∀ {w0}, w0 ∈ (nfNet k x).wires → lookupMate w0.dst nf.wires = some (w0.src, ropeRev w0.rope) :=
    fun hw => nfNet_lookupMate_dst_of_perm hk hperm hw
  intro m
  induction m with
  | zero =>
    intro _ xs rest hxs ctx ls
    cases xs with
    | nil => simp at hxs
    | cons b xs' =>
      cases xs' with
      | cons _ _ => simp at hxs
      | nil =>
        have hStart : layerStartEp k 0 = .port (nfCNode k 0) 0 := by simp [layerStartEp]; omega
        have hInR : layerInRope k 0 = x0p := by simp [layerInRope, wCIn]; omega
        have hwC0 : { src := .port (nfCNode k 0) 0, dst := .port (appP2' k) 2, rope := x0p } ∈ (nfNet k x).wires := by
          simp only [nfNet, List.mem_append]
          exact Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := 0) (by omega) _ (by simp [nfLayerWires])))
        have hwP2P1 : { src := .port (appP2' k) 0, dst := .port (appP1' k) 2, rope := .id } ∈ (nfNet k x).wires := by
          simp only [nfNet, List.mem_append]
          exact Or.inl (Or.inl (by simp [nfShellWires]))
        have hcP2 : lookupCell (appP2' k) nf.nodes = some cApp :=
          hCell _ _ (by simp [nfNet, nfShellNodes])
        have hcP1 : lookupCell (appP1' k) nf.nodes = some cApp :=
          hCell _ _ (by simp [nfNet, nfShellNodes])
        have hmC0 := hMateS hwC0
        have hmP2 := hMateS hwP2P1
        refine ⟨transportCtx ctx x0p, ?_, fun _ h => by omega, ?_⟩
        · cases b
          · simp only [walkFuel, s8s10WalkN, s8s10WalkStep, hStart, hmC0, hcP2, hmP2, hcP1,
              cApp, List.cons_append, List.nil_append, layerExitEp, lastBit, beq_self_eq_true, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte]
            have hid : transportCtx (transportCtx ctx x0p) .id = transportCtx ctx x0p := by
              funext p; rfl
            rw [hid]
          · simp only [walkFuel, s8s10WalkN, s8s10WalkStep, hStart, hmC0, hcP2, hmP2, hcP1,
              cApp, List.cons_append, List.nil_append, layerExitEp, lastBit, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        · intro q _; simp [hInR, netLoopRope, transportCtx, ropeRev, evalRope]
  | succ m ih =>
    intro hmk xs rest hxs ctx ls
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    let L := xs.take (2 ^ m)
    let R := xs.drop (2 ^ m)
    have hLR : L ++ R = xs := List.take_append_drop (2 ^ m) xs
    have hLlen : L.length = 2 ^ m := by simp [L, hxs, hpow]
    have hRlen : R.length = 2 ^ m := by simp [R, hxs, hpow]
    have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
    have hLast : lastBit xs = lastBit R := by rw [← hLR, lastBit_append hRne]
    -- Step 1: Cross `layerStartEp k (m + 1) -- nfCNode k m . 1` (rope `layerInRope k (m + 1)`) and push `1` at `pt10`!
    have hMateIn : lookupMate (layerStartEp k (m + 1)) nf.wires = some (.port (nfCNode k m) 1, layerInRope k (m + 1)) := by
      by_cases hmk' : m + 1 = k
      · have hmeq : m = k - 1 := by omega
        have hmk1 : k - 1 + 1 = k := by omega
        have hw : { src := .port (lamQ' k) 2, dst := .port (nfCNode k (k - 1)) 1, rope := w2BodyQ (wChain k) (.rev wB1) } ∈ (nfNet k x).wires := by
          simp only [nfNet, List.mem_append]; exact Or.inr (by simp [nfTailWires])
        simpa [layerStartEp, layerInRope, hmk', hmeq, hmk1] using hMateS hw
      · have hw : { src := .port (nfCNode k (m + 1)) 0, dst := .port (nfCNode k m) 1, rope := .rev wB1 } ∈ (nfNet k x).wires := by
          simp only [nfNet, List.mem_append]
          exact Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m + 1) (by omega) _ (by simp [nfLayerWires])))
        simpa [layerStartEp, layerInRope, hmk', wCIn] using hMateS hw
    have hcC : lookupCell (nfCNode k m) nf.nodes = some (cDupNeg pt10) :=
      hCell _ _ (by simp only [nfNet, List.mem_append]; exact Or.inl (Or.inr (mem_nfLayersN_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerNodes]))))
    have hcD : lookupCell (nfDNode k m) nf.nodes = some (cDupNeg (ivD m)) :=
      hCell _ _ (by simp only [nfNet, List.mem_append]; exact Or.inl (Or.inr (mem_nfLayersN_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerNodes]))))
    have hcP : lookupCell (nfPNode k m) nf.nodes = some (cDupPos (ivP m)) :=
      hCell _ _ (by simp only [nfNet, List.mem_append]; exact Or.inl (Or.inr (mem_nfLayersN_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerNodes]))))
    have hcQ : lookupCell (nfQNode k m) nf.nodes = some (cDupPos (ivP m)) :=
      hCell _ _ (by simp only [nfNet, List.mem_append]; exact Or.inl (Or.inr (mem_nfLayersN_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerNodes]))))
    -- Wire lookups for layer `m`
    have hwPIn : lookupMate (layerExitEp k m false) nf.wires = some (.port (nfPNode k m) 0, wToPM m) := by
      have hw : { src := .port (nfPNode k m) 0, dst := layerExitEp k m false, rope := wPQIn m } ∈ (nfNet k x).wires := by
        simp only [nfNet, List.mem_append]
        refine Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m) (by omega) _ ?_))
        cases m with
        | zero => simp [nfLayerWires, layerExitEp, wPQIn]
        | succ r => simp [nfLayerWires, layerExitEp, wPQIn]
      simpa [wToPM] using hMateD hw
    have hwQIn : lookupMate (layerExitEp k m true) nf.wires = some (.port (nfQNode k m) 0, wToPM m) := by
      have hw : { src := .port (nfQNode k m) 0, dst := layerExitEp k m true, rope := wPQIn m } ∈ (nfNet k x).wires := by
        simp only [nfNet, List.mem_append]
        refine Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m) (by omega) _ ?_))
        cases m with
        | zero => simp [nfLayerWires, layerExitEp, wPQIn]
        | succ r => simp [nfLayerWires, layerExitEp, wPQIn]
      simpa [wToPM] using hMateD hw
    have hwPD : lookupMate (.port (nfPNode k m) 1) nf.wires = some (.port (nfDNode k m) 1, wP1D1 m) := by
      have hw : { src := .port (nfPNode k m) 1, dst := .port (nfDNode k m) 1, rope := wP1D1 m } ∈ (nfNet k x).wires := by
        simp only [nfNet, List.mem_append]
        exact Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerWires, wP1D1])))
      exact hMateS hw
    have hwQD : lookupMate (.port (nfQNode k m) 1) nf.wires = some (.port (nfDNode k m) 2, wP1D1 m) := by
      have hw : { src := .port (nfQNode k m) 1, dst := .port (nfDNode k m) 2, rope := wP1D1 m } ∈ (nfNet k x).wires := by
        simp only [nfNet, List.mem_append]
        exact Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerWires, wP1D1])))
      exact hMateS hw
    have hwDC : lookupMate (.port (nfDNode k m) 0) nf.wires = some (.port (nfCNode k m) 2, wTailOut (m == 0)) := by
      have hw : { src := .port (nfDNode k m) 0, dst := .port (nfCNode k m) 2, rope := wTailOut (m == 0) } ∈ (nfNet k x).wires := by
        simp only [nfNet, List.mem_append]
        exact Or.inl (Or.inr (mem_nfLayersW_of_lt (m := k) (r := m) (by omega) _ (by simp [nfLayerWires])))
      exact hMateS hw
    have hStartM : layerStartEp k m = .port (nfCNode k m) 0 := by simp [layerStartEp]; omega
    have hInRM : layerInRope k m = wCIn m := by simp [layerInRope]; omega
    -- Run Call 1 (`ih` on `L`, remaining `R ++ rest`)
    let ctxIn := transportCtx ctx (layerInRope k (m + 1))
    let ctx1 := pushCtx ctxIn pt10 1
    rcases ih (by omega) L (R ++ rest) hLlen ctx1 ls with ⟨ctxL, hWalkL, hL_hit, hL_bg⟩
    -- At `P_m.0 / Q_m.0` after Call 1: check `transportCtx ctxL (wToPM m) (ivP m)` has head `1`!
    have hPop1_pt : evalRope (ropeRev (wToPM m)) (ivP m) = evalRope (wPQIn m) (ivP m) := by
      simp [wToPM, evalRope_rev_rev]
    have hNotHit_ivP : ∀ idx, idx < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) (ivP m) ≠ layerPt m idx := by
      intro idx hidx
      rw [hPop1_pt]
      cases m with
      | zero => omega
      | succ r => exact eval_wPQIn_ivP_ne_layerPt (r + 1) idx (by omega) hidx
    have hPop1_val : transportCtx ctxL (wToPM m) (ivP m) = 1 :: ctxIn pt10 := by
      dsimp only [transportCtx]
      rw [hL_bg _ hNotHit_ivP]
      simp only [transportCtx, hInRM]
      have hH2 : evalRope (ropeRev (half2Rope m)) (ivP m) = pt10 := by
        rw [evalRope_ropeRev_eq_iff]; exact (eval_half2_pt10 m).symm
      have hEqR : evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (evalRope (ropeRev (wToPM m)) (ivP m))) =
          evalRope (ropeRev (half2Rope m)) (ivP m) := by
        simp [half2Rope, evalRope_ropeRev_cat]
      rw [hEqR, hH2]
      simp [ctx1, pushCtx]
    -- Context after popping `1` at `P_m / Q_m`, pushing `bL` at `D_m`, pushing `2` at `C_m.2`:
    let ctxAfterPop1 := popCtx (transportCtx ctxL (wToPM m)) (ivP m)
    let ctxAfterD := pushCtx (transportCtx ctxAfterPop1 (wP1D1 m)) (ivD m) (if lastBit L then 2 else 1)
    let ctx2 := pushCtx (transportCtx ctxAfterD (wTailOut (m == 0))) pt10 2
    -- Run Call 2 (`ih` on `R`, remaining `rest`)
    rcases ih (by omega) R rest hRlen ctx2 ls with ⟨ctxR, hWalkR, hR_hit, hR_bg⟩
    -- At `P_m.0 / Q_m.0` after Call 2: check `transportCtx ctxR (wToPM m) (ivP m)` has head `2`!
    have hPop2_val : transportCtx ctxR (wToPM m) (ivP m) = 2 :: transportCtx ctxAfterD (wTailOut (m == 0)) pt10 := by
      dsimp only [transportCtx]
      rw [hR_bg _ hNotHit_ivP]
      simp only [transportCtx, hInRM]
      have hH2 : evalRope (ropeRev (half2Rope m)) (ivP m) = pt10 := by
        rw [evalRope_ropeRev_eq_iff]; exact (eval_half2_pt10 m).symm
      have hEqR : evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (evalRope (ropeRev (wToPM m)) (ivP m))) =
          evalRope (ropeRev (half2Rope m)) (ivP m) := by
        simp [half2Rope, evalRope_ropeRev_cat]
      rw [hEqR, hH2]
      simp [ctx2, pushCtx]
      rfl
    let ctxOut := popCtx (transportCtx ctxR (wToPM m)) (ivP m)
    -- Assemble the `walkFuel (m + 1) = 1 + walkFuel m + 3 + walkFuel m + 1` walk!
    have hWalkAll : s8s10WalkN nf (walkFuel (m + 1)) (layerStartEp k (m + 1)) ctx ls (xs ++ rest) =
        some (layerExitEp k (m + 1) (lastBit xs), ctxOut, ls, rest) := by
      have hF : walkFuel (m + 1) = 1 + (walkFuel m + (3 + (walkFuel m + 1))) := by
        simp only [walkFuel]; omega
      rw [hF, ← hLR, List.append_assoc]
      -- Step 1 (`nfCNode k m . 1`)
      rw [s8s10WalkN_add]
      have hs1 : s8s10WalkN nf 1 (layerStartEp k (m + 1)) ctx ls (L ++ (R ++ rest)) =
          some (layerStartEp k m, ctx1, ls, L ++ (R ++ rest)) := by
        simp [s8s10WalkN, s8s10WalkStep, hMateIn, hcC, cDupNeg, hStartM, ctx1, ctxIn]
      rw [hs1]; dsimp only
      -- Call 1 (`walkFuel m`)
      rw [s8s10WalkN_add, hWalkL]; dsimp only
      -- Middle 3 steps (`P_m/Q_m.0 -> D_m.(1/2) -> C_m.2`)
      rw [s8s10WalkN_add]
      have hsMid : s8s10WalkN nf 3 (layerExitEp k m (lastBit L)) ctxL ls (R ++ rest) =
          some (layerStartEp k m, ctx2, ls, R ++ rest) := by
        cases hbl : lastBit L
        · simp [s8s10WalkN, s8s10WalkStep, hwPIn, hcP, cDupPos, hPop1_val, hwPD, hcD, cDupNeg,
            hwDC, hcC, hStartM, ctx2, ctxAfterD, ctxAfterPop1, hbl]
        · simp [s8s10WalkN, s8s10WalkStep, hwQIn, hcQ, cDupPos, hPop1_val, hwQD, hcD, cDupNeg,
            hwDC, hcC, hStartM, ctx2, ctxAfterD, ctxAfterPop1, hbl]
      rw [hsMid]; dsimp only
      -- Call 2 (`walkFuel m`)
      rw [s8s10WalkN_add, hWalkR]; dsimp only
      -- Final step (`P_m/Q_m.0 -> P_m/Q_m.2`)
      rw [hLR, hLast]
      cases hbr : lastBit R
      · rw [s8s10WalkN, s8s10WalkStep, hwPIn]; dsimp only; rw [hcP]
        simp [s8s10WalkN, hPop2_val, layerExitEp, ctxOut]
      · rw [s8s10WalkN, s8s10WalkStep, hwQIn]; dsimp only; rw [hcQ]
        simp [s8s10WalkN, hPop2_val, layerExitEp, ctxOut]
    -- Now prove the exact pointwise formula for `ctxOut`!
    -- Helper: simplify `ctxOut q` for any `q`:
    have hCtxOut_bg_of_R : ∀ q,
        (∀ idx', idx' < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) q ≠ layerPt m idx') →
        ctxOut q =
          (if evalRope (ropeRev (postDRope m)) q = ivD m then
            (if lastBit L then 2 else 1) ::
              transportCtx (transportCtx ctxAfterPop1 (wP1D1 m)) (postDRope m) q
           else
            transportCtx (transportCtx ctxAfterPop1 (wP1D1 m)) (postDRope m) q) := by
      intro q hqR
      -- Notice `q = ivP m` is handled uniformly because `popCtx` removes the `2` pushed at `pt10`!
      have hH2 : evalRope (ropeRev (half2Rope m)) q = pt10 ↔ q = ivP m := by
        rw [evalRope_ropeRev_eq_iff, eval_half2_pt10 m]
      have hStepR : transportCtx ctxR (wToPM m) q = transportCtx ctx2 (half2Rope m) q := by
        dsimp only [transportCtx]
        rw [hR_bg _ hqR]
        simp only [transportCtx, hInRM, half2Rope, evalRope_ropeRev_cat]
      have hPop2_eq : ctxOut q = transportCtx (transportCtx ctxAfterD (wTailOut (m == 0))) (half2Rope m) q := by
        dsimp only [ctxOut, popCtx]
        by_cases hqiv : q = ivP m
        · subst hqiv; rw [if_pos rfl, hPop2_val]; dsimp only [transportCtx, List.tail]; rw [hH2.mpr rfl]
        · rw [if_neg hqiv, hStepR]
          dsimp only [transportCtx, ctx2, pushCtx]
          rw [if_neg (mt hH2.mp hqiv)]
      rw [hPop2_eq]
      have hPostD : evalRope (ropeRev (wTailOut (m == 0))) (evalRope (ropeRev (half2Rope m)) q) =
          evalRope (ropeRev (postDRope m)) q := by
        simp [postDRope, evalRope_ropeRev_cat]
      dsimp only [transportCtx, ctxAfterD, pushCtx]
      rw [hPostD]
    have hAfterPop1_eq : ∀ p,
        (∀ idx', idx' < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) p ≠ layerPt m idx') →
        ctxAfterPop1 p = transportCtx ctxIn (half2Rope m) p := by
      intro p hpL
      have hH2 : evalRope (ropeRev (half2Rope m)) p = pt10 ↔ p = ivP m := by
        rw [evalRope_ropeRev_eq_iff, eval_half2_pt10 m]
      have hStepL : transportCtx ctxL (wToPM m) p = transportCtx ctx1 (half2Rope m) p := by
        dsimp only [transportCtx]
        rw [hL_bg _ hpL]
        simp only [transportCtx, hInRM, half2Rope, evalRope_ropeRev_cat]
      dsimp only [ctxAfterPop1, popCtx]
      by_cases hpiv : p = ivP m
      · subst hpiv; rw [if_pos rfl, hPop1_val]; dsimp only [transportCtx, List.tail]; rw [hH2.mpr rfl]
      · rw [if_neg hpiv, hStepL]
        dsimp only [transportCtx, ctx1, pushCtx]
        rw [if_neg (mt hH2.mp hpiv)]
    have hNetLoop_eq : ∀ q,
        transportCtx (transportCtx (transportCtx ctxIn (half2Rope m)) (wP1D1 m)) (postDRope m) q =
        transportCtx ctxIn (netLoopRope (m + 1)) q := by
      intro q
      simp [netLoopRope, half2Rope, postDRope, transportCtx, evalRope_ropeRev_cat]
    -- Helper: `xs[idx]!` indexing lemmas for `L` and `R`
    have hGetL : ∀ idx < 2 ^ m, L[idx]! = xs[idx]! := by
      intro idx hidx
      rw [← hLR, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    have hGetR : ∀ idx', idx' < 2 ^ m → R[idx']! = xs[idx' + 2 ^ m]! := by
      intro idx' hidx'
      rw [← hLR, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hLlen, Nat.add_sub_cancel]
    have hLastL : lastBit L = xs[2 ^ m - 1]! := by
      have hlast : ∀ (l : List Bool) (hl : l ≠ []), lastBit l = l[l.length - 1]! := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _
          cases t with
          | nil => rfl
          | cons b t' =>
            have h1 := ih (by simp)
            simpa [lastBit] using h1
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
      rw [hlast L hLne, hLlen, hGetL (2 ^ m - 1) (by omega)]
    -- Helper: disjointness between Call 1 points, `ivD m`, and Call 2 points (via `layerPt_inj` on `m + 1`!)
    have hDisj_layer : ∀ i j, i < 2 ^ (m + 1) - 1 → j < 2 ^ (m + 1) - 1 → i ≠ j →
        layerPt (m + 1) i ≠ layerPt (m + 1) j := fun i j hi hj hne heq =>
      hne (layerPt_inj (m + 1) i j (by omega) hi hj heq)
    have hD_pt_eq : layerPt (m + 1) (2 ^ m - 1) = evalRope (postDRope m) (ivD m) := by
      simp only [layerPt, Nat.lt_irrefl, ↓reduceIte]
    refine ⟨ctxOut, hWalkAll, ?_, ?_⟩
    · -- Hit case: `q = layerPt (m + 1) idx` for `idx < 2^(m+1) - 1`
      intro idx hidx
      by_cases hlt : idx < 2 ^ m - 1
      · -- Subcase 1: `idx < 2^m - 1` (Call 1's `layerPt m idx`!)
        have hpt : layerPt (m + 1) idx = evalRope (postCall1Rope m) (layerPt m idx) := by
          simp [layerPt, hlt]
        have hNotR : ∀ idx', idx' < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) (layerPt (m + 1) idx) ≠ layerPt m idx' := by
          intro idx' hidx' heq
          rw [evalRope_ropeRev_eq_iff] at heq
          have hR_pt : layerPt (m + 1) (idx' + 2 ^ m) = evalRope (wToPM m) (layerPt m idx') := by
            simp only [layerPt, Nat.add_sub_cancel]
            rw [if_neg (by omega), if_neg (by omega)]
          exact hDisj_layer idx (idx' + 2 ^ m) hidx (by omega) (by omega) (heq.trans hR_pt.symm)
        have hNotD : evalRope (ropeRev (postDRope m)) (layerPt (m + 1) idx) ≠ ivD m := by
          intro heq
          rw [evalRope_ropeRev_eq_iff] at heq
          exact hDisj_layer idx (2 ^ m - 1) hidx (by omega) (by omega) (heq.trans hD_pt_eq.symm)
        rw [hCtxOut_bg_of_R _ hNotR, if_neg hNotD]
        have hBack : evalRope (ropeRev (wP1D1 m)) (evalRope (ropeRev (postDRope m)) (layerPt (m + 1) idx)) =
            evalRope (wToPM m) (layerPt m idx) := by
          rw [hpt]; simp [postCall1Rope, evalRope_cat, evalRope_rev_left]
        dsimp only [transportCtx]
        rw [hBack]
        have hNeIvP : evalRope (wToPM m) (layerPt m idx) ≠ ivP m := by
          intro h
          have h' : evalRope (ropeRev (wToPM m)) (ivP m) = layerPt m idx := by
            rw [evalRope_ropeRev_eq_iff]; exact h.symm
          exact hNotHit_ivP idx hlt h'
        simp only [ctxAfterPop1, popCtx, if_neg hNeIvP, transportCtx, evalRope_rev_left]
        rw [hL_hit idx hlt, hGetL idx (by omega)]
        congr 1
        simp only [transportCtx, hInRM, ctx1, pushCtx]
        have hNePt10 : evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (layerPt m idx)) ≠ pt10 := by
          intro h
          apply hNeIvP
          have h1 : evalRope (half2Rope m) pt10 = evalRope (wToPM m) (layerPt m idx) := by
            rw [← h]; simp [half2Rope, evalRope_cat, evalRope_rev_right]
          rw [eval_half2_pt10 m] at h1
          exact h1.symm
        rw [if_neg hNePt10]
        have hEqBg : evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (layerPt m idx)) =
            evalRope (ropeRev (netLoopRope (m + 1))) (layerPt (m + 1) idx) := by
          rw [hpt]; simp [netLoopRope, half2Rope, postCall1Rope, postDRope, evalRope_cat, evalRope_ropeRev_cat, evalRope_rev_left]
        rw [hEqBg]
        rfl
      · by_cases heq : idx = 2 ^ m - 1
        · -- Subcase 2: `idx = 2^m - 1` (Call 1's exit rail pushed at `ivD m`!)
          subst heq
          have hNotR : ∀ idx', idx' < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) (layerPt (m + 1) (2 ^ m - 1)) ≠ layerPt m idx' := by
            intro idx' hidx' h
            rw [evalRope_ropeRev_eq_iff] at h
            have hR_pt : layerPt (m + 1) (idx' + 2 ^ m) = evalRope (wToPM m) (layerPt m idx') := by
              simp only [layerPt, Nat.add_sub_cancel]; rw [if_neg (by omega), if_neg (by omega)]
            exact hDisj_layer (2 ^ m - 1) (idx' + 2 ^ m) hidx (by omega) (by omega) (h.trans hR_pt.symm)
          have hHitD : evalRope (ropeRev (postDRope m)) (layerPt (m + 1) (2 ^ m - 1)) = ivD m := by
            rw [hD_pt_eq, evalRope_rev_left]
          rw [hCtxOut_bg_of_R _ hNotR, if_pos hHitD, hLastL]
          congr 1
          have hNotL : ∀ idx', idx' < 2 ^ m - 1 →
              evalRope (ropeRev (wToPM m)) (evalRope (ropeRev (wP1D1 m)) (ivD m)) ≠ layerPt m idx' := by
            intro idx' hidx' h
            have h1 : layerPt (m + 1) idx' = layerPt (m + 1) (2 ^ m - 1) := by
              have hl : layerPt (m + 1) idx' = evalRope (postCall1Rope m) (layerPt m idx') := by simp [layerPt, hidx']
              rw [hl, ← h, hD_pt_eq]; simp [postCall1Rope, evalRope_cat, evalRope_rev_right]
            exact hDisj_layer idx' (2 ^ m - 1) (by omega) hidx (by omega) h1
          have hEqP : transportCtx (transportCtx ctxAfterPop1 (wP1D1 m)) (postDRope m) (layerPt (m + 1) (2 ^ m - 1)) =
              transportCtx (transportCtx (transportCtx ctxIn (half2Rope m)) (wP1D1 m)) (postDRope m) (layerPt (m + 1) (2 ^ m - 1)) := by
            dsimp only [transportCtx]
            rw [hHitD, hAfterPop1_eq _ hNotL]
            rfl
          rw [hEqP, hNetLoop_eq]
        · -- Subcase 3: `2^m ≤ idx < 2^(m+1) - 1` (Call 2's `layerPt m (idx - 2^m)`!)
          let idx' := idx - 2 ^ m
          have hidx' : idx' < 2 ^ m - 1 := by omega
          have hpt : layerPt (m + 1) idx = evalRope (wToPM m) (layerPt m idx') := by
            simp only [layerPt]; rw [if_neg hlt, if_neg heq]
          have hNeIvP : layerPt (m + 1) idx ≠ ivP m := by
            intro h
            have h' : evalRope (ropeRev (wToPM m)) (ivP m) = layerPt m idx' := by
              rw [← h, hpt, evalRope_rev_left]
            exact hNotHit_ivP idx' hidx' h'
          dsimp only [ctxOut, popCtx]
          rw [if_neg hNeIvP]
          dsimp only [transportCtx]
          rw [hpt, evalRope_rev_left, hR_hit idx' hidx']
          have hGet : R[idx']! = xs[idx]! := by
            have := hGetR idx' (by omega)
            rwa [show idx' + 2 ^ m = idx by dsimp only [idx']; omega] at this
          rw [hGet]
          congr 1
          have hNePt10 : evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (layerPt m idx')) ≠ pt10 := by
            intro h
            apply hNeIvP
            have h1 : evalRope (half2Rope m) pt10 = layerPt (m + 1) idx := by
              rw [← h, hpt]; simp [half2Rope, evalRope_cat, evalRope_rev_right]
            rw [eval_half2_pt10 m] at h1
            exact h1.symm
          have hNeD : evalRope (ropeRev (wTailOut (m == 0)))
              (evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (layerPt m idx'))) ≠ ivD m := by
            intro h
            have h1 : layerPt (m + 1) (2 ^ m - 1) = layerPt (m + 1) idx := by
              rw [hD_pt_eq, ← h, hpt]; simp [postDRope, half2Rope, evalRope_cat, evalRope_rev_right]
            exact hDisj_layer (2 ^ m - 1) idx (by omega) hidx (by omega) h1
          have hNotL : ∀ i, i < 2 ^ m - 1 →
              evalRope (ropeRev (wToPM m)) (evalRope (ropeRev (wP1D1 m)) (evalRope (ropeRev (wTailOut (m == 0)))
                (evalRope (ropeRev (wCIn m)) (evalRope (ropeRev (netLoopRope m)) (layerPt m idx'))))) ≠ layerPt m i := by
            intro i hi h
            have h1 : layerPt (m + 1) i = layerPt (m + 1) idx := by
              have hl : layerPt (m + 1) i = evalRope (postCall1Rope m) (layerPt m i) := by simp [layerPt, hi]
              rw [hl, ← h, hpt]; simp [postCall1Rope, postDRope, half2Rope, evalRope_cat, evalRope_rev_right]
            exact hDisj_layer i idx (by omega) hidx (by omega) h1
          simp only [transportCtx, hInRM, ctx2, pushCtx, if_neg hNePt10, ctxAfterD, if_neg hNeD]
          rw [hAfterPop1_eq _ hNotL]
          simp only [transportCtx, ctxIn, netLoopRope, half2Rope, evalRope_ropeRev_cat, evalRope_rev_left]
    · -- Background case: `q ≠ layerPt (m + 1) idx` for ALL `idx < 2^(m+1) - 1`
      intro q hq
      have hNotR : ∀ idx', idx' < 2 ^ m - 1 → evalRope (ropeRev (wToPM m)) q ≠ layerPt m idx' := by
        intro idx' hidx' h
        rw [evalRope_ropeRev_eq_iff] at h
        have hR_pt : layerPt (m + 1) (idx' + 2 ^ m) = evalRope (wToPM m) (layerPt m idx') := by
          simp only [layerPt, Nat.add_sub_cancel]; rw [if_neg (by omega), if_neg (by omega)]
        exact hq (idx' + 2 ^ m) (by omega) (h.trans hR_pt.symm)
      have hNotD : evalRope (ropeRev (postDRope m)) q ≠ ivD m := by
        intro h
        rw [evalRope_ropeRev_eq_iff] at h
        exact hq (2 ^ m - 1) (by omega) (h.trans hD_pt_eq.symm)
      have hNotL : ∀ i, i < 2 ^ m - 1 →
          evalRope (ropeRev (wToPM m)) (evalRope (ropeRev (wP1D1 m)) (evalRope (ropeRev (postDRope m)) q)) ≠ layerPt m i := by
        intro i hi h
        have h1 : q = layerPt (m + 1) i := by
          have hl : layerPt (m + 1) i = evalRope (postCall1Rope m) (layerPt m i) := by simp [layerPt, hi]
          rw [hl, ← h]; simp [postCall1Rope, evalRope_cat, evalRope_rev_right]
        exact hq i (by omega) h1
      rw [hCtxOut_bg_of_R q hNotR, if_neg hNotD]
      dsimp only [transportCtx]
      rw [hAfterPop1_eq _ hNotL]
      simpa [transportCtx] using hNetLoop_eq q

/-- `indicatorList` indexing lemma: `(indicatorList n j)[i]! = (i == j)` for all `i < n`. -/
theorem indicatorListAux_getElem! (rem pos j i : Nat) (hi : i < rem) :
    (indicatorListAux rem pos j)[i]! = ((pos + i) == j) := by
  induction rem generalizing pos i with
  | zero => omega
  | succ rem ih =>
    cases i with
    | zero => simp [indicatorListAux]
    | succ i' =>
      have h1 := ih (pos + 1) i' (by omega)
      simpa [indicatorListAux, show pos + (i' + 1) = pos + 1 + i' by omega] using h1

theorem indicatorList_getElem! (n j i : Nat) (hi : i < n) :
    (indicatorList n j)[i]! = (i == j) := by
  simpa [indicatorList] using indicatorListAux_getElem! n 0 j i hi

theorem indicatorList_lastBit (n j : Nat) (hn : n ≥ 1) :
    lastBit (indicatorList n j) = (n - 1 == j) := by
  have hlast : ∀ (l : List Bool) (hl : l ≠ []), lastBit l = l[l.length - 1]! := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => simpa [lastBit] using ih (by simp)
  have hne : indicatorList n j ≠ [] := by
    intro h; have := indicatorList_length n j; rw [h] at this; simp at this; omega
  rw [hlast _ hne, indicatorList_length, indicatorList_getElem! n j (n - 1) (by omega)]

/-- **Headline Theorem 5.1 (`theorem_binSel_s8s10_readback_distinguishable` `[机证]`):**
    For ALL `k ≥ 2`, ALL `x j : Fin (2 ^ k)`, and ANY halted S8S10 net `nf` with
    `NetPerm nf (nfNet k x)` (in particular, the exact reduction output of `compileBinSel k x`!):
    running the general, node-ID-agnostic S8S10 context readback `s8s10ReadbackLeaf` on `nf`
    under selector vector `indicatorList (2 ^ k) j.val` returns:
      `some (if x.val = j.val then cT1 else cT0)`!! -/
theorem theorem_binSel_s8s10_readback_distinguishable (k : Nat) (hk : k ≥ 2)
    (x j : Fin (2 ^ k)) {nf : S8S10Net} (hperm : NetPerm nf (nfNet k x)) :
    s8s10ReadbackLeaf nf (indicatorList (2 ^ k) j.val) (readbackFuel k) =
      some (if x.val = j.val then cT1 else cT0) := by
  have hCell := nfNet_lookupCell_of_perm hk hperm
  have hMateS : ∀ {w0}, w0 ∈ (nfNet k x).wires → lookupMate w0.src nf.wires = some (w0.dst, w0.rope) :=
    fun hw => nfNet_lookupMate_src_of_perm hk hperm hw
  have hMateD : ∀ {w0}, w0 ∈ (nfNet k x).wires → lookupMate w0.dst nf.wires = some (w0.src, ropeRev w0.rope) :=
    fun hw => nfNet_lookupMate_dst_of_perm hk hperm hw
  -- Prefix lookups: `.root -> lamP'.0 -> lamP'.2 -> lamQ'.0 -> lamQ'.2` (`2` steps)
  have hmRoot : lookupMate .root nf.wires = some (.port (lamP' k) 0, .id) := by
    have hw : { src := .port (lamP' k) 0, dst := .root, rope := .id } ∈ (nfNet k x).wires := by
      simp [nfNet, nfShellWires]
    simpa [ropeRev] using hMateD hw
  have hmLamP : lookupMate (.port (lamP' k) 2) nf.wires = some (.port (lamQ' k) 0, .id) := by
    have hw : { src := .port (lamQ' k) 0, dst := .port (lamP' k) 2, rope := .id } ∈ (nfNet k x).wires := by
      simp [nfNet, nfShellWires]
    simpa [ropeRev] using hMateD hw
  have hcLamP : lookupCell (lamP' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
  have hcLamQ : lookupCell (lamQ' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
  -- Suffix lookups: `tailId -> appQ' -> starId -> T0/T1` (`5` walk steps + decode)
  have hmTailP : lookupMate (layerExitEp k k false) nf.wires = some (.port (tailId k) 1, ropeRev (wPrevSpine k)) := by
    have hw : { src := .port (nfPNode k (k - 1)) 2, dst := .port (tailId k) 1, rope := ropeRev (wPrevSpine k) } ∈ (nfNet k x).wires := by
      simp [nfNet, nfTailWires]
    cases k with | zero => omega | succ r => simpa [layerExitEp] using hMateS hw
  have hmTailQ : lookupMate (layerExitEp k k true) nf.wires = some (.port (tailId k) 2, ropeRev (wPrevSpine k)) := by
    have hw : { src := .port (nfQNode k (k - 1)) 2, dst := .port (tailId k) 2, rope := ropeRev (wPrevSpine k) } ∈ (nfNet k x).wires := by
      simp [nfNet, nfTailWires]
    cases k with | zero => omega | succ r => simpa [layerExitEp] using hMateS hw
  have hcTail : lookupCell (tailId k) nf.nodes = some (cDupNeg (dupTailPt k)) := hCell _ _ (by simp [nfNet])
  have hmTailOut : lookupMate (.port (tailId k) 0) nf.wires = some (.port (appQ' k) 2, w2AppQArg (wChain k) (wTailRev false)) :=
    hMateS (w0 := { src := .port (tailId k) 0, dst := .port (appQ' k) 2, rope := w2AppQArg (wChain k) (wTailRev false) }) (by simp [nfNet, nfTailWires])
  have hcAppQ : lookupCell (appQ' k) nf.nodes = some cApp := hCell _ _ (by simp [nfNet, nfShellNodes])
  have hmAppQ0 : lookupMate (.port (appQ' k) 0) nf.wires = some (.port (lamQ' k) 1, ropeRev x0p) :=
    hMateS (w0 := { src := .port (appQ' k) 0, dst := .port (lamQ' k) 1, rope := ropeRev x0p }) (by simp [nfNet, nfShellWires])
  have hmAppQ1 : lookupMate (.port (appQ' k) 1) nf.wires =
      some (.port (starId k) 0, ropeRev (w2AppQArg (wChain k) (wStarRev false (natBit x.val (k - 1))))) :=
    hMateD (w0 := { src := .port (starId k) 0, dst := .port (appQ' k) 1, rope := w2AppQArg (wChain k) (wStarRev false (natBit x.val (k - 1))) }) (by simp [nfNet, nfShellWires])
  have hcStar : lookupCell (starId k) nf.nodes = some (cDupPos (starDupPt k x.val)) :=
    hCell _ _ (by simp [nfNet, nfShellNodes])
  -- Execute the `k`-layer backbone walk on `indicatorList (2 ^ k) j.val`!
  let ch := indicatorList (2 ^ k) j.val
  have hch_len : ch.length = 2 ^ k := indicatorList_length (2 ^ k) j.val
  rcases nfNet_layer_walk k x hk hperm k (Nat.le_refl k) ch [] hch_len emptyCtx [lamQ' k, lamP' k] with
    ⟨ctxK, hWalkK, hK_hit, hK_bg⟩
  have hWalkK' : s8s10WalkN nf (walkFuel k) (.port (lamQ' k) 2) emptyCtx [lamQ' k, lamP' k] ch =
      some (layerExitEp k k (lastBit ch), ctxK, [lamQ' k, lamP' k], []) := by
    simpa [layerStartEp, List.append_nil] using hWalkK
  -- Compute the exact value popped at `starId k . 0`!
  let wTailToAppQ := w2AppQArg (wChain k) (wTailRev false)
  let wStarToAppQ := w2AppQArg (wChain k) (wStarRev false (natBit x.val (k - 1)))
  let ctxTail := pushCtx (transportCtx ctxK (ropeRev (wPrevSpine k))) (dupTailPt k) (if lastBit ch then 2 else 1)
  let ctxAtStar := transportCtx (transportCtx ctxTail wTailToAppQ) (ropeRev wStarToAppQ)
  -- `wChain k` cancels out completely between `wTailToAppQ` and `ropeRev wStarToAppQ`!
  have hStarPt_back : evalRope (ropeRev wTailToAppQ) (evalRope (ropeRev (ropeRev wStarToAppQ)) (starDupPt k x.val)) =
      evalRope (ropeRev (wTailRev false)) (starDupPt (k + 1) x.val) := by
    rw [evalRope_rev_rev]
    dsimp only [wTailToAppQ, wStarToAppQ, w2AppQArg]
    simp only [evalRope_ropeRev_cat, evalRope_rev_rev, evalRope_cat, evalRope_rev_right]
    have hupd := eval_wStarRev_starDupPt k x.val (by omega)
    have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hk1B] at hupd
    rw [hupd]
  have hStarPop : ctxAtStar (starDupPt k x.val) = [if x.val = j.val then 2 else 1] := by
    dsimp only [ctxAtStar, transportCtx]
    rw [hStarPt_back]
    have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    by_cases hxlast : x.val = 2 ^ k - 1
    · -- `x = 2^k - 1`: `starDupPt (k + 1) x = dupTailPt (k + 1)` → lands directly on `dupTailPt k` (`tailId.iv`)!
      have hAll : starDupPt (k + 1) x.val = dupTailPt (k + 1) := by rw [hxlast]; exact starDupPt_allOnes k (by omega)
      have hTailBack : evalRope (ropeRev (wTailRev false)) (dupTailPt (k + 1)) = dupTailPt k := by
        rw [evalRope_ropeRev_eq_iff]
        have h := eval_wTailRev_dupTailPt k (by omega)
        have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hk1B] at h; exact h.symm
      rw [hAll, hTailBack]
      dsimp only [ctxTail, pushCtx]
      rw [if_pos rfl]
      have hLastBit : lastBit ch = (x.val == j.val) := by
        rw [indicatorList_lastBit (2 ^ k) j.val h1le, ← hxlast]
      -- Show background at `dupTailPt k` before `tailId` is `[]` (since `emptyCtx`)!
      have hNotHitTail : ∀ idx, idx < 2 ^ k - 1 → evalRope (wPrevSpine k) (dupTailPt k) ≠ layerPt k idx := by
        intro idx hidx h
        have h1 := congrArg (evalRope (wToStar k)) h
        rw [eval_wToStar_layerPt k (by omega) idx hidx] at h1
        have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [wToStar, hk1B, evalRope_cat, evalRope_rev_left] at h1
        have h2 := eval_wTailRev_dupTailPt k (by omega)
        rw [hk1B] at h2
        rw [h2, ← starDupPt_allOnes k (by omega)] at h1
        have := starDupPt_inj k (2 ^ k - 1) idx (by omega) (by omega) h1
        omega
      have hBgEmpty : transportCtx ctxK (ropeRev (wPrevSpine k)) (dupTailPt k) = [] := by
        dsimp only [transportCtx]
        rw [evalRope_rev_rev, hK_bg _ hNotHitTail]
        rfl
      rw [hBgEmpty, hLastBit]
      by_cases hxj : x.val = j.val <;> simp [hxj]
    · -- `x < 2^k - 1`: lands directly on `layerPt k x.val`!
      have hxlt : x.val < 2 ^ k - 1 := by omega
      have hNeTail : evalRope (ropeRev (wTailRev false)) (starDupPt (k + 1) x.val) ≠ dupTailPt k := by
        intro h
        rw [evalRope_ropeRev_eq_iff] at h
        have h2 := eval_wTailRev_dupTailPt k (by omega)
        have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hk1B] at h2
        rw [h2, ← starDupPt_allOnes k (by omega)] at h
        have := starDupPt_inj k x.val (2 ^ k - 1) x.isLt (by omega) h
        omega
      dsimp only [ctxTail, pushCtx]
      rw [if_neg hNeTail]
      dsimp only [transportCtx]
      rw [evalRope_rev_rev]
      have hEqLayer : evalRope (wPrevSpine k) (evalRope (ropeRev (wTailRev false)) (starDupPt (k + 1) x.val)) =
          layerPt k x.val := by
        have h1 := eval_wToStar_layerPt k (by omega) x.val hxlt
        have hk1B : ((k == 1) : Bool) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [wToStar, hk1B, evalRope_cat] at h1
        rw [← h1, evalRope_rev_left, evalRope_rev_right]
      rw [hEqLayer, hK_hit x.val hxlt, indicatorList_getElem! (2 ^ k) j.val x.val x.isLt]
      have hBg : transportCtx (transportCtx emptyCtx (layerInRope k k)) (netLoopRope k) (layerPt k x.val) = [] := rfl
      rw [hBg]
      by_cases hxj : x.val = j.val <;> simp [hxj]
  -- Now assemble the FULL `readbackFuel k = 2 + walkFuel k + 5` execution + `s8s10DecodeLeaf`!
  unfold s8s10ReadbackLeaf
  have hFuelEq : readbackFuel k = 2 + (walkFuel k + 5) := by unfold readbackFuel; omega
  rw [hFuelEq, s8s10WalkN_add]
  have hPref : s8s10WalkN nf 2 .root emptyCtx [] ch =
      some (.port (lamQ' k) 2, emptyCtx, [lamQ' k, lamP' k], ch) := by
    have hE1 : shiftLamCtx (transportCtx emptyCtx .id) = emptyCtx := by
      funext p; simp [shiftLamCtx, transportCtx, emptyCtx]
    simp [s8s10WalkN, s8s10WalkStep, hmRoot, hcLamP, hmLamP, hcLamQ, cLam, hE1]
  rw [hPref]; dsimp only
  rw [s8s10WalkN_add, hWalkK']; dsimp only
  -- Remaining 5 steps: `tailId -> appQ' -> starId -> t0_0'/t1_0' -> t0_1'/t1_1'`, then `s8s10DecodeLeaf`!
  have hStepTail : s8s10WalkStep nf (layerExitEp k k (lastBit ch)) ctxK [lamQ' k, lamP' k] [] =
      some (.port (tailId k) 0, ctxTail, [lamQ' k, lamP' k], []) := by
    cases hbl : lastBit ch
    · simp [s8s10WalkStep, hmTailP, hcTail, cDupNeg, ctxTail, hbl]
    · simp [s8s10WalkStep, hmTailQ, hcTail, cDupNeg, ctxTail, hbl]
  have hStepAppQ : s8s10WalkStep nf (.port (tailId k) 0) ctxTail [lamQ' k, lamP' k] [] =
      some (.port (appQ' k) 1, transportCtx ctxTail wTailToAppQ, [lamQ' k, lamP' k], []) := by
    simp [s8s10WalkStep, hmTailOut, hcAppQ, hmAppQ0, hcLamQ, cApp, cLam, wTailToAppQ]
  have hStepStar : s8s10WalkStep nf (.port (appQ' k) 1) (transportCtx ctxTail wTailToAppQ) [lamQ' k, lamP' k] [] =
      some (.port (starId k) (if x.val = j.val then 2 else 1), popCtx ctxAtStar (starDupPt k x.val), [lamQ' k, lamP' k], []) := by
    simp [s8s10WalkStep, hmAppQ1, hcStar, cDupPos, ctxAtStar, wStarToAppQ, hStarPop]
  -- Split on `x.val = j.val`: `true → T1 (cT1)`, `false → T0 (cT0)`!
  by_cases hxj : x.val = j.val
  · simp only [hxj, ↓reduceIte] at hStepStar ⊢
    have hmS2 : lookupMate (.port (starId k) 2) nf.wires = some (.port (t1_0' k) 0, ropeRev (wTAcc k x.val)) :=
      hMateD (w0 := { src := .port (t1_0' k) 0, dst := .port (starId k) 2, rope := wTAcc k x.val }) (by simp [nfNet, nfShellWires])
    have hcT10 : lookupCell (t1_0' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
    have hmT10 : lookupMate (.port (t1_0' k) 2) nf.wires = some (.port (t1_1' k) 0, .id) := by
      simpa [ropeRev] using hMateD (w0 := { src := .port (t1_1' k) 0, dst := .port (t1_0' k) 2, rope := .id }) (by simp [nfNet, nfShellWires])
    have hcT11 : lookupCell (t1_1' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
    have hmT11 : lookupMate (.port (t1_1' k) 2) nf.wires = some (.port (t1_1' k) 1, .id) :=
      hMateS (w0 := { src := .port (t1_1' k) 2, dst := .port (t1_1' k) 1, rope := .id }) (by simp [nfNet, nfShellWires])
    simp only [s8s10WalkN, hStepTail, hStepAppQ, hStepStar]
    simp [s8s10WalkStep, s8s10DecodeLeaf, hmS2, hcT10, hmT10, hcT11, hmT11, cLam]
  · simp only [hxj, ↓reduceIte] at hStepStar ⊢
    have hmS1 : lookupMate (.port (starId k) 1) nf.wires = some (.port (t0_0' k) 0, ropeRev (wTAcc k x.val)) :=
      hMateD (w0 := { src := .port (t0_0' k) 0, dst := .port (starId k) 1, rope := wTAcc k x.val }) (by simp [nfNet, nfShellWires])
    have hcT00 : lookupCell (t0_0' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
    have hmT00 : lookupMate (.port (t0_0' k) 2) nf.wires = some (.port (t0_1' k) 0, .id) := by
      simpa [ropeRev] using hMateD (w0 := { src := .port (t0_1' k) 0, dst := .port (t0_0' k) 2, rope := .id }) (by simp [nfNet, nfShellWires])
    have hcT01 : lookupCell (t0_1' k) nf.nodes = some cLam := hCell _ _ (by simp [nfNet, nfShellNodes])
    have hmT01 : lookupMate (.port (t0_1' k) 2) nf.wires = some (.port (t0_0' k) 1, x0m) :=
      hMateS (w0 := { src := .port (t0_1' k) 2, dst := .port (t0_0' k) 1, rope := x0m }) (by simp [nfNet, nfShellWires])
    have hNeT0 : (t0_1' k == t0_0' k) = false := beq_eq_false_iff_ne.mpr (by unfold t0_1' t0_0'; omega)
    simp only [s8s10WalkN, hStepTail, hStepAppQ, hStepStar]
    simp [s8s10WalkStep, s8s10DecodeLeaf, hmS1, hcT00, hmT00, hcT01, hmT01, cLam, hNeT0]

/-- Direct corollary on the canonical closed-form normal form `nfNet k x`. -/
theorem theorem_binSel_nfNet_readback_distinguishable (k : Nat) (hk : k ≥ 2) (x j : Fin (2 ^ k)) :
    s8s10ReadbackLeaf (nfNet k x) (indicatorList (2 ^ k) j.val) (readbackFuel k) =
      some (if x.val = j.val then cT1 else cT0) :=
  theorem_binSel_s8s10_readback_distinguishable k hk x j (NetPerm.refl _)

/-! ### 5C. Zero-Gap Unconditional Impossibility of Representation-Independent `Model W3` (`[机证]`) -/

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
        have hsearch : ∀ k (_ : k ≤ n),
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

/-- Any β-sound reducer observable `obs : LTerm → Obs` preserving `BetaStar` and separating `cT0 ≠ cT1`. -/
structure BetaSoundBoolObs (Obs : Type) where
  eval      : LTerm → Obs
  beta_inv  : ∀ {a b : LTerm}, BetaStar a b → eval a = eval b
  sep_bools : eval cT0 ≠ eval cT1

theorem theorem_binSel_beta_pairwise_distinguishable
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

theorem theorem_binSel_s8s10_readback_pairwise_distinguishable (k : Nat) (hk : k ≥ 2) :
    PairwiseFutureDistinguishable
      (fun (x j : Fin (2 ^ k)) => s8s10ReadbackLeaf (nfNet k x) (indicatorList (2 ^ k) j.val) (readbackFuel k)) := by
  intro x y hne
  refine ⟨x, ?_⟩
  dsimp only
  rw [theorem_binSel_nfNet_readback_distinguishable k hk x x,
      theorem_binSel_nfNet_readback_distinguishable k hk y x]
  have hny : ¬(y.val = x.val) := fun h => hne (Fin.ext h.symm)
  simp only [↓reduceIte, hny]
  intro h
  injection h with hc
  exact cT0_ne_cT1 hc.symm

/-- Pointer-free `Model W3` varying-region state count (`B` varying elements, `C_w` words each,
    `c_w * (log2 (2 + N) + 1)` bits per word). -/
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

/-- **ZERO-GAP MASTER THEOREM (`theorem_pure_closed_utlc_kills_rep_independent_W3_zero_gap` `[机证]`):**
    **100% In-Kernel Lean 4.24.0 Unconditional Impossibility of Representation-Independent `Model W3`
    on Pure Closed UTLC — ZERO Empirical Hypotheses, ZERO External Assumptions, ZERO `sorry`!**

    For EVERY constant per-element word budget `(C_w, c_w)`, EVERY initial term-size offset `n0`,
    and EVERY β-sound observable `O : BetaSoundBoolObs Obs`:
    1. **Pure Closed UTLC + Linear AST Size:** `∀ k x, Closed (binSelTerm k x) ∧ termSize (binSelTerm k x) = 15 * k + 33`.
    2. **Exact Pure de Bruijn β-Indicator:** `∀ k x j, BetaStar (probeApp k x j) (if x = j then cT1 else cT0)` with `cT0 ≠ cT1`.
    3. **Exact In-Kernel S8S10 Linear Compilation & Reduction (ALL `k ≥ 2`):**
       `compileBinSel k x` reduces in EXACTLY `u(k) = 33 * k + 26` native S8S10 steps (`2 * k` `dupComm`)
       to a halted net `nf` (`NetPerm nf (nfNet k x) ∧ isHalted nf`) whose direct S8S10 context readback
       on `indicatorList (2 ^ k) j` returns `some (if x = j then cT1 else cT0)`.
    4. **100% Identical Uncolored Topology (ALL `k ≥ 2`):**
       `uncoloredTopo (nfNet k x) = uncoloredTopo (nfNet k y)` with `V = 4 * k + 13`, `E = 6 * k + 18`.
    5. **Exact `B = 4` Constant-Cut Varying Region (ALL `k ≥ 2`):**
       EXACTLY `1` `dupPos` node (`starId k`) + `3` incident wires (`B = 4`) vary across `x ∈ Fin (2^k)`;
       ALL `4 * k + 12` other nodes and ALL `6 * k + 15` other wires are syntactically identical.
    6. **Unconditional Impossibility of Representation-Independent `Model W3` (ALL `k ≥ K`):**
       There exists `K ≥ 2` such that for ALL `k ≥ K`, NO representation-independent pointer-free
       `Model W3` machine with varying-region size `B = 4` and word size `O(log(n0 + u(k)))`
       (at the EXACT proved native step count `u(k) = 33 * k + 26`) can soundly evaluate `BIN_SEL_1(k, x)`
       under EITHER:
       - (6a) direct S8S10 context readback `s8s10ReadbackLeaf (nfNet k x)`, OR
       - (6b) ANY β-sound observable `O.eval (probeApp k x j)`! -/
theorem theorem_pure_closed_utlc_kills_rep_independent_W3_zero_gap
    (C_w c_w n0 : Nat) {Obs : Type} (O : BetaSoundBoolObs Obs) :
    (∀ k x, Closed (binSelTerm k x) ∧ termSize (binSelTerm k x) = 15 * k + 33) ∧
    (∀ k (x j : Fin (2 ^ k)),
      BetaStar (probeApp k x.val j.val) (if x.val = j.val then cT1 else cT0)) ∧
    (cT0 ≠ cT1) ∧
    (∀ k, k ≥ 2 → ∀ (x : Fin (2 ^ k)),
      ∃ nf, S8S10Steps (compileBinSel k x) nf { uCommits := 33 * k + 26, dupComm := 2 * k } ∧
        NetPerm nf (nfNet k x) ∧ isHalted nf ∧
        (∀ j : Fin (2 ^ k),
          s8s10ReadbackLeaf nf (indicatorList (2 ^ k) j.val) (readbackFuel k) =
            some (if x.val = j.val then cT1 else cT0))) ∧
    (∀ k, k ≥ 2 → ∀ (x y : Fin (2 ^ k)),
      uncoloredTopo (nfNet k x) = uncoloredTopo (nfNet k y) ∧
      (nfNet k x).nodes.length = 4 * k + 13 ∧
      (nfNet k x).wires.length = 6 * k + 18 ∧
      ((nfNet k x).nodes.filter (isStarNode k)).length = 1 ∧
      ((nfNet k x).wires.filter (isStarWire k)).length = 3 ∧
      ((nfNet k x).nodes.filter (fun p => !isStarNode k p) = (nfNet k y).nodes.filter (fun p => !isStarNode k p)) ∧
      ((nfNet k x).wires.filter (fun w => !isStarWire k w) = (nfNet k y).wires.filter (fun w => !isStarWire k w))) ∧
    (∃ K : Nat, K ≥ 2 ∧ ∀ k : Nat, K ≤ k →
      (∀ mach : RepIndependentLocalMachine (2 ^ k)
          (ModelW3RegionStates 4 C_w c_w (n0 + (33 * k + 26))) (Fin (2 ^ k)) (Option LTerm),
        ¬ mach.Sound (fun x j => s8s10ReadbackLeaf (nfNet k x) (indicatorList (2 ^ k) j.val) (readbackFuel k))) ∧
      (∀ mach : RepIndependentLocalMachine (2 ^ k)
          (ModelW3RegionStates 4 C_w c_w (n0 + (33 * k + 26))) (Fin (2 ^ k)) Obs,
        ¬ mach.Sound (fun x j => O.eval (probeApp k x.val j.val)))) := by
  refine ⟨fun k x => ⟨theorem_binSelTerm_closed k x, theorem_binSelTerm_size_linear k x⟩,
    theorem_binSelTerm_exact_indicator_beta, cT0_ne_cT1, ?_, ?_, ?_⟩
  · intro k hk x
    rcases theorem_binSel_s8s10_linear_steps k x hk with ⟨nf, hsteps, hperm, hhalt⟩
    exact ⟨nf, hsteps, hperm, hhalt, fun j => theorem_binSel_s8s10_readback_distinguishable k hk x j hperm⟩
  · intro k hk x y
    rcases theorem_binSel_s8s10_identical_uncolored_topology k x y with ⟨htopo, hvn, hwn⟩
    rcases theorem_binSel_s8s10_exact_B4_varying_region k hk x y with ⟨hs1, hs3, hfn, hfw⟩
    exact ⟨htopo, hvn, hwn, hs1, hs3, hfn, hfw⟩
  · let D := 4 * C_w * c_w
    let C0 := 2 * (2 + n0 + 26)
    let C1 := 2 * 33
    rcases pow2_eventually_beats_poly C0 C1 D with ⟨K0, hK0⟩
    refine ⟨max 2 K0, Nat.le_max_left 2 K0, fun k hk => ?_⟩
    have hk2 : k ≥ 2 := Nat.le_trans (Nat.le_max_left 2 K0) hk
    have hk0 : K0 ≤ k := Nat.le_trans (Nat.le_max_right 2 K0) hk
    have hS_le : ModelW3RegionStates 4 C_w c_w (n0 + (33 * k + 26)) ≤ (C0 + C1 * k) ^ D := by
      have h1 := modelW3_region_states_le_poly 4 C_w c_w (n0 + (33 * k + 26))
      have h2 : 2 * (2 + (n0 + (33 * k + 26))) ≤ C0 + C1 * k := by dsimp only [C0, C1]; omega
      exact Nat.le_trans h1 (pow_le_pow_left_nat h2 D)
    have hlt : ModelW3RegionStates 4 C_w c_w (n0 + (33 * k + 26)) < 2 ^ k :=
      Nat.lt_of_le_of_lt hS_le (hK0 k hk0)
    exact ⟨fun mach => rep_independent_pigeonhole_lower_bound hlt _
             (theorem_binSel_s8s10_readback_pairwise_distinguishable k hk2) mach,
           fun mach => rep_independent_pigeonhole_lower_bound hlt _
             (theorem_binSel_beta_pairwise_distinguishable k O) mach⟩

end S8S10.BinSelInKernelW3

