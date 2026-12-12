/-!
# Wave 4 Track 3 (Candidate 101 / `s8s10-cdd101`):
# Single-Wire Monotone Subset Injection in Thompson's Group `F` & Representation-Independent `Model W3` Bounds
# (`Wave4MonoInjBounds.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-custom-axiom Lean 4.24.0
mechanization closing the open problem left by Sprint 22 Track 22D (`SnapshotCutWidthBounds.lean`):

1. **PART 1 — `CanonPoint`, 4-Generator Thompson `F = ⟨x_0, x_1⟩` (`Gen4`), and Strict Order-Preservation:**
   - Exact canonical dyadic point representation `CanonPoint` (aligned with `LambdascopeFPlusSoundness`
     and `Wave2BreakthroughSpec`), `Gen4 = {x0f, x1f, x0b, x1b}`, `evalWord4`, `invWord4`.
   - Lexicographic dyadic order `cpLt` on `CanonPoint` via `canonBit`.
   - `evalGen4_strict_mono` & `evalWord4_strict_mono`: every `Gen4` word is strictly order-preserving.

2. **PART 2 — Explicit `O(k)`-Length `Gen4` Construction Realizing All `2^k` Strictly Monotone Subset Injections:**
   - Constructs the Horner-nested `Gen4` family `monoInjWord k x : List Gen4` (`x : Fin k → Bool`)
     using the 10-generator slot-1 bump `a1Gen4 ∈ F_{(1,2)}^{cpt}`.
   - **`monotone_subset_injection_in_F`**:
     (a) Linear word length `(monoInjWord k x).length ≤ 12 * k` in the 2-generator alphabet `Gen4`;
     (b) Exact realization of `monotoneSubsetSel k x i = 2 * i + x_i : Fin (2 * k)` on strictly ordered
         dyadic points `srcPt k i ↦ tgtPt k (monotoneSubsetSel k x i)` (all in `UpRay 1`);
     (c) Strict monotonicity (`evalWord4_strict_mono` + order-preserving on `srcPt`);
     (d) Single-wire pairwise distinguishability (`x ≠ y → ∃ i, evalWord4 (monoInjWord k x) (srcPt k i) ≠ ...`)
         AND exact 1-bit `ANN`/`COMM` probe (`evalWord4 (monoInjWord k x) (srcPt k i) = srcPt k i ↔ x i = false`).

3. **PART 3 — Representation-Independent `Model W3` Impossibility on a Single Wire:**
   - Standalone `Init`-only Pigeonhole Principle (`pigeonhole_fin`), `RepIndependentLocalMachine`,
     polynomial ceiling on `ModelW3RegionStates`, and `pow2_eventually_beats_poly`.
   - **`single_wire_monoinj_kills_rep_independent_W3`** (and `single_wire_monoinj_ann_kills_rep_independent_W3`):
     Unconditionally proves that NO representation-independent pointer-free `Model W3` machine
     summarizing that single wire into `C_w` words of width `c_w * (log2(2 + n0 + u(k)) + 1)` bits
     can preserve single-wire probe semantics (even 1-bit `ANN`/`COMM` verdicts!) for large `k`.

4. **PART 4 — `UpRay 1` One-Sided Blindness Obstruction for `F_{(0,1)}^{cpt}` Single-Wire Gadgets:**
   - **`upRay1_blindness_obstruction`**: Any family of `Gen4` words supported in `(0, 1)` (fixing
     `UpRay 1 = {p | 1 ≤ p.slot}` pointwise) collapses to `1` equivalence class under ALL probes
     entering at `slot ≥ 1` (such as `dup_lam`-lifted external probes on closed 1-`lam` `B_b(x)`).
-/

namespace Wave4MonoInjBounds

/-! ============================================================================
    PART 1 — `CanonPoint`, `Gen4` (`{x_0^{±1}, x_1^{±1}}`), and Strict Monotonicity
    ============================================================================ -/

/-- Strip trailing `true`s from a bit-stack so `(slot, stk)` uniquely encodes `slot + 0.stk 1^∞`. -/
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
    intro hnil
    subst hnil
    simp [stripOnes] at he
  · simp only [he, ↓reduceIte] at h
    exact List.noConfusion h

/-- Canonical dyadic point `(slot, stk)` with `stripOnes stk = stk`. -/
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

/-- Canonical bit at position `n` in the infinite stream `stk · 1^∞`. -/
def canonBit : List Bool → Nat → Bool
  | [], _ => true
  | b :: _, 0 => b
  | _ :: bs, n + 1 => canonBit bs n

theorem canonBit_stripOnes (stk : List Bool) (n : Nat) :
    canonBit (stripOnes stk) n = canonBit stk n := by
  induction stk generalizing n with
  | nil => rfl
  | cons b bs ih =>
    simp only [stripOnes]
    cases h : (b && (stripOnes bs).isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases n with
      | zero => rfl
      | succ n' => exact ih n'
    · simp only [↓reduceIte]
      have hb : b = true := by cases b <;> simp at h ⊢
      have hnil : stripOnes bs = [] := by
        cases b
        · simp at h
        · simpa using h
      subst hb
      cases n with
      | zero => rfl
      | succ n' =>
        have h1 := ih n'
        rw [hnil] at h1
        simpa [canonBit] using h1

/-- Strict lexicographic dyadic order on `CanonPoint` (`slot + 0.stk 1^∞`). -/
def cpLt (p q : CanonPoint) : Prop :=
  p.slot < q.slot ∨
  (p.slot = q.slot ∧ ∃ n : Nat,
    (∀ j < n, canonBit p.stk j = canonBit q.stk j) ∧
    canonBit p.stk n = false ∧ canonBit q.stk n = true)

theorem cpLt_irrefl (p : CanonPoint) : ¬ cpLt p p := by
  rintro (h1 | ⟨_, n, _, hf, ht⟩)
  · omega
  · rw [hf] at ht; exact Bool.noConfusion ht

theorem cpLt_asymm {p q : CanonPoint} (h1 : cpLt p q) (h2 : cpLt q p) : False := by
  rcases h1 with hs1 | ⟨he1, n1, hp1, hf1, ht1⟩
  · rcases h2 with hs2 | ⟨he2, _⟩ <;> omega
  · rcases h2 with hs2 | ⟨_, n2, hp2, hf2, ht2⟩
    · omega
    · by_cases hlt : n1 < n2
      · have := hp2 n1 hlt; rw [hf1] at this; rw [this] at ht1; exact Bool.noConfusion ht1
      · by_cases hgt : n2 < n1
        · have := hp1 n2 hgt; rw [ht2] at this; rw [hf2] at this; exact Bool.noConfusion this
        · have heq : n1 = n2 := by omega
          subst heq; rw [hf1] at ht2; exact Bool.noConfusion ht2

theorem cpLt_trans {p q r : CanonPoint} (h1 : cpLt p q) (h2 : cpLt q r) : cpLt p r := by
  rcases h1 with hs1 | ⟨he1, n1, hp1, hf1, ht1⟩
  · rcases h2 with hs2 | ⟨he2, _⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases h2 with hs2 | ⟨he2, n2, hp2, hf2, ht2⟩
    · exact Or.inl (by omega)
    · right
      refine ⟨he1.trans he2, ?_⟩
      by_cases hlt : n1 < n2
      · refine ⟨n1, fun j hj => (hp1 j hj).trans (hp2 j (by omega)), hf1, ?_⟩
        rw [← hp2 n1 hlt]; exact ht1
      · by_cases hgt : n2 < n1
        · refine ⟨n2, fun j hj => (hp1 j (by omega)).trans (hp2 j hj), ?_, ht2⟩
          rw [hp1 n2 hgt]; exact hf2
        · have heq : n1 = n2 := by omega
          subst heq
          rw [ht1] at hf2; exact Bool.noConfusion hf2

/-- Forward action of generator `x_m^{+1}` on `CanonPoint`. -/
def evalStepFwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    match p.stk, p.canon with
    | [], _ => ⟨m + 1, [], rfl⟩
    | false :: bs, h => ⟨m, bs, canon_of_cons_false h⟩
    | true :: bs, h => ⟨m + 1, bs, (canon_of_cons_true h).2⟩
  else ⟨p.slot + 1, p.stk, p.canon⟩

/-- Backward action of generator `x_m^{-1}` on `CanonPoint`. -/
def evalStepBwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    ⟨m, stripOnes (false :: p.stk), stripOnes_idempotent _⟩
  else if p.slot = m + 1 then
    ⟨m, stripOnes (true :: p.stk), stripOnes_idempotent _⟩
  else ⟨p.slot - 1, p.stk, p.canon⟩

/-- Four-letter generating alphabet of Thompson's group `F = ⟨x_0, x_1⟩`. -/
inductive Gen4 where
  | x0f | x1f | x0b | x1b
  deriving Repr, DecidableEq

def invGen4 : Gen4 → Gen4
  | .x0f => .x0b
  | .x1f => .x1b
  | .x0b => .x0f
  | .x1b => .x1f

def evalGen4 : Gen4 → CanonPoint → CanonPoint
  | .x0f, p => evalStepFwd 0 p
  | .x1f, p => evalStepFwd 1 p
  | .x0b, p => evalStepBwd 0 p
  | .x1b, p => evalStepBwd 1 p

def evalWord4 : List Gen4 → CanonPoint → CanonPoint
  | [], p => p
  | g :: gs, p => evalWord4 gs (evalGen4 g p)

def invWord4 (w : List Gen4) : List Gen4 := (w.map invGen4).reverse

theorem evalWord4_append (w1 w2 : List Gen4) (p : CanonPoint) :
    evalWord4 (w1 ++ w2) p = evalWord4 w2 (evalWord4 w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord4, ih]

theorem evalStepFwd_eq_cons_false (m : Nat) (bs : List Bool) (h : stripOnes (false :: bs) = false :: bs) :
    evalStepFwd m ⟨m, false :: bs, h⟩ = ⟨m, bs, canon_of_cons_false h⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_cons_true (m : Nat) (bs : List Bool) (h : stripOnes (true :: bs) = true :: bs) :
    evalStepFwd m ⟨m, true :: bs, h⟩ = ⟨m + 1, bs, (canon_of_cons_true h).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_bwd_cancel (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold evalStepBwd
  simp only []
  by_cases hlt : s < m
  · simp [hlt, evalStepFwd]
  · by_cases heq : s = m
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hstrip : stripOnes (false :: stk) = false :: stk := by
        simp [stripOnes, hcan]
      have hpt : (⟨s, stripOnes (false :: stk), stripOnes_idempotent _⟩ : CanonPoint) =
          ⟨s, false :: stk, hstrip⟩ := CanonPoint.ext' rfl hstrip
      rw [hpt, evalStepFwd_eq_cons_false]
    · by_cases heq1 : s = m + 1
      · subst heq1
        simp only [show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
        cases stk with
        | nil =>
          unfold evalStepFwd
          simp [stripOnes]
        | cons b bs =>
          have hstrip : stripOnes (true :: b :: bs) = true :: b :: bs := by
            conv => lhs; unfold stripOnes
            rw [hcan]
            rfl
          have hpt : (⟨m, stripOnes (true :: b :: bs), stripOnes_idempotent _⟩ : CanonPoint) =
              ⟨m, true :: b :: bs, hstrip⟩ := CanonPoint.ext' rfl hstrip
          rw [hpt, evalStepFwd_eq_cons_true]
      · simp only [hlt, heq, heq1, ↓reduceIte, evalStepFwd,
          show ¬(s - 1 < m) by omega, show ¬(s - 1 = m) by omega]
        exact CanonPoint.ext' (by simp; omega) rfl

theorem evalStepBwd_fwd_cancel (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold evalStepFwd
  simp only []
  by_cases hlt : s < m
  · simp [hlt, evalStepBwd]
  · by_cases heq : s = m
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      cases stk with
      | nil =>
        unfold evalStepBwd
        simp [stripOnes]
      | cons b bs =>
        cases b
        · unfold evalStepBwd
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact CanonPoint.ext' rfl hcan
        · unfold evalStepBwd
          simp only [show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega, ↓reduceIte]
          exact CanonPoint.ext' rfl hcan
    · simp only [hlt, heq, ↓reduceIte, evalStepBwd,
        show ¬(s + 1 < m) by omega, show ¬(s + 1 = m) by omega, show ¬(s + 1 = m + 1) by omega]
      exact CanonPoint.ext' (by simp) rfl

theorem evalWord4_inv_left (w : List Gen4) (p : CanonPoint) :
    evalWord4 (invWord4 w) (evalWord4 w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [invWord4, List.map_cons, List.reverse_cons, evalWord4_append, evalWord4]
    change evalWord4 [invGen4 g] (evalWord4 (invWord4 gs) (evalWord4 gs (evalGen4 g p))) = p
    rw [ih (evalGen4 g p)]
    simp only [evalWord4]
    cases g <;> simp [invGen4, evalGen4, evalStepFwd_bwd_cancel, evalStepBwd_fwd_cancel]

/-- Every `evalStepFwd m` is strictly order-preserving on `CanonPoint`. -/
theorem evalStepFwd_strict_mono (m : Nat) (p q : CanonPoint) (h : cpLt p q) :
    cpLt (evalStepFwd m p) (evalStepFwd m q) := by
  rcases p with ⟨s1, stk1, hc1⟩
  rcases q with ⟨s2, stk2, hc2⟩
  rcases h with hslot | ⟨hs, n, hpref, hf1, hf2⟩
  · dsimp only at hslot
    unfold evalStepFwd; simp only []
    by_cases h1 : s1 < m
    · by_cases h2 : s2 < m
      · simp only [h1, h2, ↓reduceIte]; exact Or.inl hslot
      · by_cases h2e : s2 = m
        · subst h2e
          simp only [h1, Nat.lt_irrefl, ↓reduceIte]
          cases stk2 with
          | nil => exact Or.inl (by dsimp only; omega)
          | cons b bs => cases b <;> exact Or.inl (by dsimp only; omega)
        · simp only [h1, h2, h2e, ↓reduceIte]; exact Or.inl (by dsimp only; omega)
    · by_cases h1e : s1 = m
      · subst h1e
        have h2n1 : ¬(s2 < s1) := by omega
        have h2n2 : ¬(s2 = s1) := by omega
        simp only [Nat.lt_irrefl, h2n1, h2n2, ↓reduceIte]
        cases stk1 with
        | nil => exact Or.inl (by dsimp only; omega)
        | cons b bs => cases b <;> exact Or.inl (by dsimp only; omega)
      · have h2n1 : ¬(s2 < m) := by omega
        have h2n2 : ¬(s2 = m) := by omega
        simp only [h1, h1e, h2n1, h2n2, ↓reduceIte]; exact Or.inl (by dsimp only; omega)
  · dsimp only at hs hpref hf1 hf2
    subst hs
    unfold evalStepFwd; simp only []
    by_cases h1 : s1 < m
    · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, n, hpref, hf1, hf2⟩
    · by_cases h1e : s1 = m
      · subst h1e
        simp only [Nat.lt_irrefl, ↓reduceIte]
        cases n with
        | zero =>
          cases stk1 with
          | nil => simp [canonBit] at hf1
          | cons b1 bs1 =>
            simp [canonBit] at hf1; subst hf1
            cases stk2 with
            | nil => exact Or.inl (by dsimp only; omega)
            | cons b2 bs2 =>
              simp [canonBit] at hf2; subst hf2
              exact Or.inl (by dsimp only; omega)
        | succ n' =>
          have h0 : canonBit stk1 0 = canonBit stk2 0 := hpref 0 (Nat.zero_lt_succ n')
          cases stk1 with
          | nil =>
            simp [canonBit] at hf1
          | cons b1 bs1 =>
            cases stk2 with
            | nil =>
              simp [canonBit] at h0; subst h0
              exact Or.inr ⟨rfl, n', fun j hj => hpref (j + 1) (Nat.succ_lt_succ hj), hf1, hf2⟩
            | cons b2 bs2 =>
              simp [canonBit] at h0; subst h0
              cases b1
              · exact Or.inr ⟨rfl, n', fun j hj => hpref (j + 1) (Nat.succ_lt_succ hj), hf1, hf2⟩
              · exact Or.inr ⟨rfl, n', fun j hj => hpref (j + 1) (Nat.succ_lt_succ hj), hf1, hf2⟩
      · simp only [h1, h1e, ↓reduceIte]; exact Or.inr ⟨rfl, n, hpref, hf1, hf2⟩

/-- Every `evalStepBwd m` is strictly order-preserving on `CanonPoint`. -/
theorem evalStepBwd_strict_mono (m : Nat) (p q : CanonPoint) (h : cpLt p q) :
    cpLt (evalStepBwd m p) (evalStepBwd m q) := by
  rcases p with ⟨s1, stk1, hc1⟩
  rcases q with ⟨s2, stk2, hc2⟩
  rcases h with hslot | ⟨hs, n, hpref, hf1, hf2⟩
  · dsimp only at hslot
    unfold evalStepBwd; simp only []
    by_cases h1 : s1 < m
    · by_cases h2 : s2 < m
      · simp only [h1, h2, ↓reduceIte]; exact Or.inl hslot
      · by_cases h2e : s2 = m
        · subst h2e; simp only [h1, Nat.lt_irrefl, ↓reduceIte]; exact Or.inl (by dsimp only; omega)
        · by_cases h2e1 : s2 = m + 1
          · subst h2e1
            simp only [h1, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
            exact Or.inl (by dsimp only; omega)
          · simp only [h1, h2, h2e, h2e1, ↓reduceIte]; exact Or.inl (by dsimp only; omega)
    · by_cases h1e : s1 = m
      · subst h1e
        have h2n1 : ¬(s2 < s1) := by omega
        have h2n2 : ¬(s2 = s1) := by omega
        simp only [Nat.lt_irrefl, h2n1, h2n2, ↓reduceIte]
        by_cases h2e1 : s2 = s1 + 1
        · subst h2e1
          simp only [↓reduceIte]
          refine Or.inr ⟨rfl, 0, fun _ h => by omega, ?_, ?_⟩
          · rw [canonBit_stripOnes]; rfl
          · rw [canonBit_stripOnes]; rfl
        · simp only [h2e1, ↓reduceIte]; exact Or.inl (by dsimp only; omega)
      · by_cases h1e1 : s1 = m + 1
        · subst h1e1
          have h2n1 : ¬(s2 < m) := by omega
          have h2n2 : ¬(s2 = m) := by omega
          have h2n3 : ¬(s2 = m + 1) := by omega
          simp only [show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega,
                     h2n1, h2n2, h2n3, ↓reduceIte]
          exact Or.inl (by dsimp only; omega)
        · have h2n1 : ¬(s2 < m) := by omega
          have h2n2 : ¬(s2 = m) := by omega
          have h2n3 : ¬(s2 = m + 1) := by omega
          simp only [h1, h1e, h1e1, h2n1, h2n2, h2n3, ↓reduceIte]
          exact Or.inl (by dsimp only; omega)
  · dsimp only at hs hpref hf1 hf2
    subst hs
    unfold evalStepBwd; simp only []
    by_cases h1 : s1 < m
    · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, n, hpref, hf1, hf2⟩
    · by_cases h1e : s1 = m
      · subst h1e
        simp only [Nat.lt_irrefl, ↓reduceIte]
        refine Or.inr ⟨rfl, n + 1, ?_, ?_, ?_⟩
        · intro j hj
          rw [canonBit_stripOnes, canonBit_stripOnes]
          cases j with
          | zero => rfl
          | succ j' => exact hpref j' (Nat.lt_of_succ_lt_succ hj)
        · rw [canonBit_stripOnes]; exact hf1
        · rw [canonBit_stripOnes]; exact hf2
      · by_cases h1e1 : s1 = m + 1
        · subst h1e1
          simp only [show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
          refine Or.inr ⟨rfl, n + 1, ?_, ?_, ?_⟩
          · intro j hj
            rw [canonBit_stripOnes, canonBit_stripOnes]
            cases j with
            | zero => rfl
            | succ j' => exact hpref j' (Nat.lt_of_succ_lt_succ hj)
          · rw [canonBit_stripOnes]; exact hf1
          · rw [canonBit_stripOnes]; exact hf2
        · simp only [h1, h1e, h1e1, ↓reduceIte]; exact Or.inr ⟨rfl, n, hpref, hf1, hf2⟩

theorem evalGen4_strict_mono (g : Gen4) (p q : CanonPoint) (h : cpLt p q) :
    cpLt (evalGen4 g p) (evalGen4 g q) := by
  cases g
  · exact evalStepFwd_strict_mono 0 p q h
  · exact evalStepFwd_strict_mono 1 p q h
  · exact evalStepBwd_strict_mono 0 p q h
  · exact evalStepBwd_strict_mono 1 p q h

/-- **Every `Gen4` Thompson-`F` word is strictly order-preserving on `CanonPoint`.** -/
theorem evalWord4_strict_mono (w : List Gen4) (p q : CanonPoint) (h : cpLt p q) :
    cpLt (evalWord4 w p) (evalWord4 w q) := by
  induction w generalizing p q with
  | nil => exact h
  | cons g gs ih => exact ih _ _ (evalGen4_strict_mono g p q h)

/-! ============================================================================
    PART 2 — Explicit `O(k)`-Length `Gen4` Realization of All `2^k` Monotone Subset Injections
    ============================================================================ -/

/-- Strictly monotone subset selection `f_x(i) = 2 * i + x_i : Fin (2 * k)`
    (aligned with `SnapshotCutWidthBounds.monotoneSubsetSel`). -/
def monotoneSubsetSel (k : Nat) (x : Fin k → Bool) (i : Fin k) : Fin (2 * k) :=
  ⟨2 * i.val + (if x i then 1 else 0), by
    have hlt := i.isLt
    cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

/-- `k` strictly ordered source points `srcPt k i = (i + 1, [false])` (`(i + 1) + 1/2`, all in `UpRay 1`). -/
def srcPt (k : Nat) (i : Fin k) : CanonPoint :=
  ⟨i.val + 1, [false], rfl⟩

/-- `2 * k` strictly ordered target points:
    `tgtPt k (2i) = (i + 1, [false])` (`i + 1 + 1/2`),
    `tgtPt k (2i + 1) = (i + 1, [true, false])` (`i + 1 + 3/4`). -/
def tgtPt (k : Nat) (j : Fin (2 * k)) : CanonPoint :=
  if j.val % 2 = 0 then ⟨j.val / 2 + 1, [false], rfl⟩
  else ⟨j.val / 2 + 1, [true, false], rfl⟩

theorem srcPt_strict_mono (k : Nat) (i j : Fin k) (h : i.val < j.val) :
    cpLt (srcPt k i) (srcPt k j) :=
  Or.inl (by simp [srcPt]; omega)

theorem tgtPt_strict_mono (k : Nat) (a b : Fin (2 * k)) (h : a.val < b.val) :
    cpLt (tgtPt k a) (tgtPt k b) := by
  unfold tgtPt cpLt
  by_cases ha : a.val % 2 = 0
  · by_cases hb : b.val % 2 = 0
    · simp only [ha, hb, ↓reduceIte]
      exact Or.inl (by omega)
    · simp only [ha, hb, ↓reduceIte]
      by_cases hdiv : a.val / 2 = b.val / 2
      · refine Or.inr ⟨by omega, 0, fun _ hj => by omega, rfl, rfl⟩
      · exact Or.inl (by omega)
  · by_cases hb : b.val % 2 = 0
    · simp only [ha, hb, ↓reduceIte]
      exact Or.inl (by omega)
    · simp only [ha, hb, ↓reduceIte]
      exact Or.inl (by omega)

/-- Concrete 10-generator `Gen4` word `a1Gen4 = x_1^2 · (x_0^{-1} x_1 x_0) · x_1^{-1} · (x_0^{-1} x_1^{-1} x_0) · x_1^{-1}`
    compactly supported in slot `1` (`(1, 2)`), mapping `(1, [false]) ↦ (1, [true, false])`. -/
def a1Gen4 : List Gen4 :=
  [.x1f, .x1f, .x0b, .x1f, .x0f, .x1b, .x0b, .x1b, .x0f, .x1b]

theorem a1Gen4_length : a1Gen4.length = 10 := rfl

/-- Helper: conjugation `[.x0b, .x1f, .x0f]` acts as `x_2^{+1}` (`evalStepFwd 2`). -/
private theorem evalWord4_x2f (p : CanonPoint) :
    evalWord4 [.x0b, .x1f, .x0f] p = evalStepFwd 2 p := by
  rcases p with ⟨s, stk, hcan⟩
  simp only [evalWord4, evalGen4]
  by_cases hs0 : s = 0
  · subst hs0
    have hfix : evalStepFwd 1 (evalStepBwd 0 ⟨0, stk, hcan⟩) = evalStepBwd 0 ⟨0, stk, hcan⟩ := by
      simp [evalStepBwd, evalStepFwd]
    rw [hfix, evalStepFwd_bwd_cancel 0 ⟨0, stk, hcan⟩]
    simp [evalStepFwd]
  · by_cases hs1 : s = 1
    · subst hs1
      have hfix : evalStepFwd 1 (evalStepBwd 0 ⟨1, stk, hcan⟩) = evalStepBwd 0 ⟨1, stk, hcan⟩ := by
        simp [evalStepBwd, evalStepFwd]
      rw [hfix, evalStepFwd_bwd_cancel 0 ⟨1, stk, hcan⟩]
      simp [evalStepFwd]
    · by_cases hs2 : s = 2
      · subst hs2
        have hb : evalStepBwd 0 ⟨2, stk, hcan⟩ = ⟨1, stk, hcan⟩ := by
          simp [evalStepBwd]
        rw [hb]
        cases stk with
        | nil => simp [evalStepFwd]
        | cons b bs => cases b <;> simp [evalStepFwd]
      · have hb : evalStepBwd 0 ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalStepBwd, hs0, hs1]
        rw [hb]
        simp only [evalStepFwd, show ¬(s - 1 < 1) by omega, show ¬(s - 1 = 1) by omega,
                   show ¬(s - 1 + 1 < 0) by omega, show ¬(s - 1 + 1 = 0) by omega,
                   show ¬(s < 2) by omega, show ¬(s = 2) by omega, ↓reduceIte]
        exact CanonPoint.ext' (by simp; omega) rfl

/-- Helper: conjugation `[.x0b, .x1b, .x0f]` acts as `x_2^{-1}` (`evalStepBwd 2`). -/
private theorem evalWord4_x2b (p : CanonPoint) :
    evalWord4 [.x0b, .x1b, .x0f] p = evalStepBwd 2 p := by
  rcases p with ⟨s, stk, hcan⟩
  simp only [evalWord4, evalGen4]
  by_cases hs0 : s = 0
  · subst hs0
    have hfix : evalStepBwd 1 (evalStepBwd 0 ⟨0, stk, hcan⟩) = evalStepBwd 0 ⟨0, stk, hcan⟩ := by
      simp [evalStepBwd]
    rw [hfix, evalStepFwd_bwd_cancel 0 ⟨0, stk, hcan⟩]
    simp [evalStepBwd]
  · by_cases hs1 : s = 1
    · subst hs1
      have hfix : evalStepBwd 1 (evalStepBwd 0 ⟨1, stk, hcan⟩) = evalStepBwd 0 ⟨1, stk, hcan⟩ := by
        simp [evalStepBwd]
      rw [hfix, evalStepFwd_bwd_cancel 0 ⟨1, stk, hcan⟩]
      simp [evalStepBwd]
    · by_cases hs2 : s = 2
      · subst hs2
        have hb : evalStepBwd 0 ⟨2, stk, hcan⟩ = ⟨1, stk, hcan⟩ := by
          simp [evalStepBwd]
        rw [hb]
        simp [evalStepBwd, evalStepFwd]
      · by_cases hs3 : s = 3
        · subst hs3
          have hb : evalStepBwd 0 ⟨3, stk, hcan⟩ = ⟨2, stk, hcan⟩ := by
            simp [evalStepBwd]
          rw [hb]
          simp [evalStepBwd, evalStepFwd]
        · have hb : evalStepBwd 0 ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
            simp [evalStepBwd, hs0, hs1]
          rw [hb]
          simp only [evalStepBwd, evalStepFwd,
                     show ¬(s - 1 < 1) by omega, show ¬(s - 1 = 1) by omega,
                     show ¬(s - 1 = 2) by omega, show ¬(s - 1 - 1 < 0) by omega,
                     show ¬(s - 1 - 1 = 0) by omega, show ¬(s < 2) by omega,
                     show ¬(s = 2) by omega, show ¬(s = 3) by omega, ↓reduceIte]
          exact CanonPoint.ext' (by simp; omega) rfl

/-- `a1Gen4` factored through `evalStepFwd 2` and `evalStepBwd 2`. -/
private theorem evalWord4_a1Gen4_eq (p : CanonPoint) :
    evalWord4 a1Gen4 p =
      evalStepBwd 1 (evalStepBwd 2 (evalStepBwd 1 (evalStepFwd 2 (evalStepFwd 1 (evalStepFwd 1 p))))) := by
  have hsplit : a1Gen4 = [.x1f, .x1f] ++ [.x0b, .x1f, .x0f] ++ [.x1b] ++ [.x0b, .x1b, .x0f] ++ [.x1b] := rfl
  rw [hsplit, evalWord4_append, evalWord4_append, evalWord4_append, evalWord4_append,
      evalWord4_x2f, evalWord4_x2b]
  rfl

theorem a1Gen4_fixes_slot0 (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalWord4 a1Gen4 ⟨0, stk, hcan⟩ = ⟨0, stk, hcan⟩ := by
  rw [evalWord4_a1Gen4_eq]
  simp [evalStepFwd, evalStepBwd]

theorem a1Gen4_fixes_ge2 (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) (hs : 2 ≤ s) :
    evalWord4 a1Gen4 ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  rw [evalWord4_a1Gen4_eq]
  simp only [evalStepFwd, evalStepBwd,
    show ¬(s < 1) by omega, show ¬(s = 1) by omega,
    show ¬(s + 1 < 1) by omega, show ¬(s + 1 = 1) by omega,
    show ¬(s + 1 + 1 < 2) by omega, show ¬(s + 1 + 1 = 2) by omega,
    show ¬(s + 1 + 1 + 1 < 1) by omega, show ¬(s + 1 + 1 + 1 = 1) by omega, show ¬(s + 1 + 1 + 1 = 2) by omega,
    show ¬(s + 1 + 1 + 1 - 1 < 2) by omega, show ¬(s + 1 + 1 + 1 - 1 = 2) by omega, show ¬(s + 1 + 1 + 1 - 1 = 3) by omega,
    show ¬(s + 1 + 1 + 1 - 1 - 1 < 1) by omega, show ¬(s + 1 + 1 + 1 - 1 - 1 = 1) by omega, show ¬(s + 1 + 1 + 1 - 1 - 1 = 2) by omega,
    ↓reduceIte]
  exact CanonPoint.ext' (by simp) rfl

theorem a1Gen4_preserves_slot1 (stk : List Bool) (hcan : stripOnes stk = stk) :
    (evalWord4 a1Gen4 ⟨1, stk, hcan⟩).slot = 1 := by
  rw [evalWord4_a1Gen4_eq]
  cases stk with
  | nil => simp [evalStepFwd, evalStepBwd]
  | cons b1 bs1 =>
    cases b1
    · cases bs1 with
      | nil => simp [evalStepFwd, evalStepBwd]
      | cons b2 bs2 =>
        cases b2
        · simp [evalStepFwd, evalStepBwd]
        · have hne : bs2 ≠ [] := (canon_of_cons_true (canon_of_cons_false hcan)).1
          cases bs2 with
          | nil => exact absurd rfl hne
          | cons b3 bs3 => cases b3 <;> simp [evalStepFwd, evalStepBwd]
    · simp [evalStepFwd, evalStepBwd]

/-- Axiom-free verification via `decide` that `a1Gen4` maps `(1, [false]) ↦ (1, [true, false])`! -/
theorem a1Gen4_moves_half :
    evalWord4 a1Gen4 ⟨1, [false], rfl⟩ = ⟨1, [true, false], rfl⟩ := by
  decide

/-- Horner-nested `Gen4` word realizing arbitrary subset selection on slots `1, 2, ..., bs.length`. -/
def monoInjWordList : List Bool → List Gen4
  | [] => []
  | b :: bs => (if b then a1Gen4 else []) ++ [.x0b] ++ monoInjWordList bs ++ [.x0f]

/-- `Gen4` word indexed by `x : Fin k → Bool` of length `≤ 12 * k`. -/
def monoInjWord (k : Nat) (x : Fin k → Bool) : List Gen4 :=
  monoInjWordList (List.ofFn x)

theorem monoInjWordList_length_le (bs : List Bool) :
    (monoInjWordList bs).length ≤ 12 * bs.length := by
  induction bs with
  | nil => simp [monoInjWordList]
  | cons b rest ih =>
    simp only [monoInjWordList, List.length_append, List.length_cons, List.length_nil]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · simp only [↓reduceIte, a1Gen4_length]; omega

theorem monoInjWord_length_le (k : Nat) (x : Fin k → Bool) :
    (monoInjWord k x).length ≤ 12 * k := by
  unfold monoInjWord
  have h := monoInjWordList_length_le (List.ofFn x)
  rw [List.length_ofFn] at h
  exact h

theorem monoInjWordList_fixes_slot0 (bs : List Bool) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalWord4 (monoInjWordList bs) ⟨0, stk, hcan⟩ = ⟨0, stk, hcan⟩ := by
  induction bs generalizing stk hcan with
  | nil => rfl
  | cons b rest ih =>
    simp only [monoInjWordList, evalWord4_append]
    have h1 : evalWord4 (if b then a1Gen4 else []) ⟨0, stk, hcan⟩ = ⟨0, stk, hcan⟩ := by
      cases b
      · rfl
      · exact a1Gen4_fixes_slot0 stk hcan
    rw [h1]
    have hb : evalWord4 [.x0b] ⟨0, stk, hcan⟩ = ⟨0, stripOnes (false :: stk), stripOnes_idempotent _⟩ := by
      simp [evalWord4, evalGen4, evalStepBwd]
    rw [hb, ih (stripOnes (false :: stk)) (stripOnes_idempotent _)]
    have hback : evalWord4 [.x0f] ⟨0, stripOnes (false :: stk), stripOnes_idempotent _⟩ =
        evalStepFwd 0 (evalStepBwd 0 ⟨0, stk, hcan⟩) := by
      simp [evalWord4, evalGen4, evalStepBwd]
    rw [hback, evalStepFwd_bwd_cancel]

theorem monoInjWordList_preserves_slot (bs : List Bool) (p : CanonPoint) :
    (evalWord4 (monoInjWordList bs) p).slot = p.slot := by
  induction bs generalizing p with
  | nil => rfl
  | cons b rest ih =>
    rcases p with ⟨s, stk, hcan⟩
    by_cases hs0 : s = 0
    · subst hs0
      rw [monoInjWordList_fixes_slot0]
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [monoInjWordList, evalWord4_append]
        have hslot1 : (evalWord4 (if b then a1Gen4 else []) ⟨1, stk, hcan⟩).slot = 1 := by
          cases b
          · rfl
          · exact a1Gen4_preserves_slot1 stk hcan
        rcases hp1 : evalWord4 (if b then a1Gen4 else []) ⟨1, stk, hcan⟩ with ⟨s1, stk1, hcan1⟩
        rw [hp1] at hslot1
        dsimp only at hslot1; subst hslot1
        have hb : evalWord4 [.x0b] ⟨1, stk1, hcan1⟩ = ⟨0, stripOnes (true :: stk1), stripOnes_idempotent _⟩ := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hb, monoInjWordList_fixes_slot0]
        have hback : evalWord4 [.x0f] ⟨0, stripOnes (true :: stk1), stripOnes_idempotent _⟩ =
            evalStepFwd 0 (evalStepBwd 0 ⟨1, stk1, hcan1⟩) := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hback, evalStepFwd_bwd_cancel]
      · simp only [monoInjWordList, evalWord4_append]
        have hfix : evalWord4 (if b then a1Gen4 else []) ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
          cases b
          · rfl
          · exact a1Gen4_fixes_ge2 s stk hcan (by omega)
        rw [hfix]
        have hb : evalWord4 [.x0b] ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalWord4, evalGen4, evalStepBwd, hs0, hs1]
        rw [hb]
        have hih := ih ⟨s - 1, stk, hcan⟩
        rcases hres : evalWord4 (monoInjWordList rest) ⟨s - 1, stk, hcan⟩ with ⟨sr, stkr, hcanr⟩
        rw [hres] at hih
        dsimp only at hih
        have hsr : 1 ≤ sr := by omega
        simp only [evalWord4, evalGen4, evalStepFwd, show ¬(sr < 0) by omega, show ¬(sr = 0) by omega, ↓reduceIte]
        omega

/-- Exact coordinate action of `monoInjWordList bs` on `(i + 1, [false])` for `i < bs.length`. -/
theorem evalWord4_monoInjWordList_exact (bs : List Bool) :
    ∀ (i : Nat) (hi : i < bs.length),
      evalWord4 (monoInjWordList bs) ⟨i + 1, [false], rfl⟩ =
        if bs[i]'hi then ⟨i + 1, [true, false], rfl⟩ else ⟨i + 1, [false], rfl⟩ := by
  induction bs with
  | nil => intro i hi; simp at hi
  | cons b rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [monoInjWordList, evalWord4_append, List.getElem_cons_zero]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : evalWord4 [] ⟨0 + 1, [false], rfl⟩ = ⟨1, [false], rfl⟩ := rfl
        rw [hnil]
        have hb : evalWord4 [.x0b] ⟨1, [false], rfl⟩ = ⟨0, stripOnes (true :: [false]), stripOnes_idempotent _⟩ := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hb, monoInjWordList_fixes_slot0]
        have hback : evalWord4 [.x0f] ⟨0, stripOnes (true :: [false]), stripOnes_idempotent _⟩ =
            evalStepFwd 0 (evalStepBwd 0 ⟨1, [false], rfl⟩) := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hback, evalStepFwd_bwd_cancel]
      · simp only [↓reduceIte]
        rw [a1Gen4_moves_half]
        have hb : evalWord4 [.x0b] ⟨1, [true, false], rfl⟩ =
            ⟨0, stripOnes (true :: [true, false]), stripOnes_idempotent _⟩ := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hb, monoInjWordList_fixes_slot0]
        have hback : evalWord4 [.x0f] ⟨0, stripOnes (true :: [true, false]), stripOnes_idempotent _⟩ =
            evalStepFwd 0 (evalStepBwd 0 ⟨1, [true, false], rfl⟩) := by
          simp [evalWord4, evalGen4, evalStepBwd]
        rw [hback, evalStepFwd_bwd_cancel]
    | succ i' =>
      simp only [monoInjWordList, evalWord4_append, List.getElem_cons_succ]
      have hfix : evalWord4 (if b then a1Gen4 else []) ⟨i' + 2, [false], rfl⟩ = ⟨i' + 2, [false], rfl⟩ := by
        cases b
        · rfl
        · exact a1Gen4_fixes_ge2 (i' + 2) [false] rfl (by omega)
      rw [hfix]
      have hb : evalWord4 [.x0b] ⟨i' + 2, [false], rfl⟩ = ⟨i' + 1, [false], rfl⟩ := by
        simp [evalWord4, evalGen4, evalStepBwd]
      rw [hb]
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      rw [ih i' hi']
      by_cases hbit : rest[i']'hi' = true
      · simp only [hbit, ↓reduceIte, evalWord4, evalGen4, evalStepFwd]
        exact CanonPoint.ext' (by simp) rfl
      · have hbf : rest[i']'hi' = false := by cases h : rest[i']'hi' <;> simp [h] at hbit ⊢
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalWord4, evalGen4, evalStepFwd]
        exact CanonPoint.ext' (by simp) rfl

/-- Exact realization of `monotoneSubsetSel k x i = 2 * i + x_i` on `srcPt` → `tgtPt`. -/
theorem evalWord4_monoInjWord_exact (k : Nat) (x : Fin k → Bool) (i : Fin k) :
    evalWord4 (monoInjWord k x) (srcPt k i) = tgtPt k (monotoneSubsetSel k x i) := by
  unfold monoInjWord srcPt
  have hi : i.val < (List.ofFn x).length := by rw [List.length_ofFn]; exact i.isLt
  rw [evalWord4_monoInjWordList_exact (List.ofFn x) i.val hi]
  have hget : (List.ofFn x)[i.val]'hi = x i := by simp
  rw [hget]
  unfold tgtPt monotoneSubsetSel
  by_cases hxi : x i = true
  · simp only [hxi, ↓reduceIte]
    have hmod : ¬((2 * i.val + 1) % 2 = 0) := by omega
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]
  · have hxf : x i = false := by cases h : x i <;> simp [h] at hxi ⊢
    simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hmod : (2 * i.val) % 2 = 0 := by omega
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]

/-- Exact 1-bit `ANN`/`COMM` probe characterization: `evalWord4 (monoInjWord k x) (srcPt k i) = srcPt k i ↔ x i = false`. -/
theorem monoInjWord_ann_probe_iff (k : Nat) (x : Fin k → Bool) (i : Fin k) :
    evalWord4 (monoInjWord k x) (srcPt k i) = srcPt k i ↔ x i = false := by
  rw [evalWord4_monoInjWord_exact]
  unfold tgtPt monotoneSubsetSel srcPt
  by_cases hxi : x i = true
  · simp only [hxi, ↓reduceIte, Bool.true_eq_false, iff_false]
    have hmod : ¬((2 * i.val + 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte]
    intro heq
    have hstk : ([true, false] : List Bool) = [false] := congrArg CanonPoint.stk heq
    exact Bool.noConfusion (List.cons.inj hstk).1
  · have hxf : x i = false := by cases h : x i <;> simp [h] at hxi ⊢
    simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hmod : (2 * i.val) % 2 = 0 := by omega
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]

/-- Single-wire pairwise distinguishability of `monoInjWord k x` across all `2^k` bitvectors `x : Fin k → Bool`. -/
theorem monoInjWord_pairwise_distinguishable (k : Nat) (x y : Fin k → Bool) (hne : x ≠ y) :
    ∃ i : Fin k, evalWord4 (monoInjWord k x) (srcPt k i) ≠ evalWord4 (monoInjWord k y) (srcPt k i) := by
  have hsearch : ∀ m (hm : m ≤ k),
      (∃ i : Fin k, i.val < m ∧ x i ≠ y i) ∨ (∀ i : Fin k, i.val < m → x i = y i) := by
    intro m hm
    induction m with
    | zero => exact Or.inr (fun _ hi => by omega)
    | succ m' ihm =>
      rcases ihm (by omega) with ⟨i, hi, hdiff⟩ | hsame
      · exact Or.inl ⟨i, by omega, hdiff⟩
      · let cur : Fin k := ⟨m', by omega⟩
        by_cases hcur : x cur = y cur
        · refine Or.inr (fun i hi => ?_)
          by_cases hlt : i.val < m'
          · exact hsame i hlt
          · have heq : i = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [heq]; exact hcur
        · exact Or.inl ⟨cur, Nat.lt_succ_self m', hcur⟩
  rcases hsearch k (Nat.le_refl k) with ⟨i, _, hdiff⟩ | hall
  · refine ⟨i, ?_⟩
    intro heq
    have hx := monoInjWord_ann_probe_iff k x i
    have hy := monoInjWord_ann_probe_iff k y i
    rw [heq] at hx
    have hiff : x i = false ↔ y i = false := hx.symm.trans hy
    cases hbx : x i <;> cases hby : y i
    · exact hdiff (by rw [hbx, hby])
    · have hf := hiff.1 hbx; rw [hby] at hf; exact Bool.noConfusion hf
    · have hf := hiff.2 hby; rw [hbx] at hf; exact Bool.noConfusion hf
    · exact hdiff (by rw [hbx, hby])
  · exfalso
    exact hne (funext fun i => hall i i.isLt)

/-- **Master Theorem 2 (`monotone_subset_injection_in_F` `[机证]`):**
    Constructs an explicit family `monoInjWord k : (Fin k → Bool) → List Gen4` in Thompson's
    2-generated group `F = ⟨x_0, x_1⟩` satisfying simultaneously:
    (a) Linear word length `≤ 12 * k`;
    (b) Exact realization of all `2^k` strictly monotone subset injections `f_x(i) = 2 * i + x_i`
        on strictly ordered dyadic `CanonPoint`s `srcPt k i ↦ tgtPt k (monotoneSubsetSel k x i)`;
    (c) Strict order-preservation (`evalWord4_strict_mono`);
    (d) Single-wire pairwise distinguishability (`x ≠ y → ∃ i, evalWord4 (monoInjWord k x) (srcPt k i) ≠ ...`). -/
theorem monotone_subset_injection_in_F (k : Nat) :
    (∀ x : Fin k → Bool, (monoInjWord k x).length ≤ 12 * k) ∧
    (∀ (x : Fin k → Bool) (i : Fin k),
      evalWord4 (monoInjWord k x) (srcPt k i) = tgtPt k (monotoneSubsetSel k x i)) ∧
    (∀ (x : Fin k → Bool) (p q : CanonPoint),
      cpLt p q → cpLt (evalWord4 (monoInjWord k x) p) (evalWord4 (monoInjWord k x) q)) ∧
    (∀ x y : Fin k → Bool, x ≠ y →
      ∃ i : Fin k, evalWord4 (monoInjWord k x) (srcPt k i) ≠ evalWord4 (monoInjWord k y) (srcPt k i)) :=
  ⟨monoInjWord_length_le k,
   evalWord4_monoInjWord_exact k,
   fun x => evalWord4_strict_mono (monoInjWord k x),
   monoInjWord_pairwise_distinguishable k⟩

/-! ============================================================================
    PART 3 — Representation-Independent `Model W3` Pigeonhole & Single-Wire Impossibility
    ============================================================================ -/

/-- Pure `Init`-only Pigeonhole Principle on `Fin`. -/
theorem pigeonhole_fin :
    ∀ {n m : Nat}, m < n → ∀ (f : Fin n → Fin m), ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro m hlt; omega
  | succ n ih =>
    intro m hlt f
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      by_cases hex : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hex with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
        intro heq
        have hv : i.val = n := congrArg Fin.val heq
        omega
      · let g : Fin n → Fin m := fun i =>
          let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hltv : v.val < (f last).val then ⟨v.val, by omega⟩
          else ⟨v.val - 1, by
            have hne : v ≠ f last := fun heq => hex ⟨i, heq⟩
            have hvne : v.val ≠ (f last).val := fun hval => hne (Fin.ext hval)
            omega⟩
        rcases ih (by omega : m < n) g with ⟨i, j, hij, hge⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq
          apply hij
          have hv : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val =
              (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val heq
          exact Fin.ext hv
        · have hval : (g i).val = (g j).val := congrArg Fin.val hge
          dsimp only [g] at hval
          have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
            fun hv => hex ⟨i, Fin.ext hv⟩
          have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
            fun hv => hex ⟨j, Fin.ext hv⟩
          by_cases hlti : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext hval
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)

def PairwiseFutureDistinguishable
    {M : Nat} {Ctx Obs : Type} (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ i j : Fin M, i ≠ j → ∃ c : Ctx, sem i c ≠ sem j c

structure RepIndependentLocalMachine (M S : Nat) (Ctx Obs : Type) where
  encode : Fin M → Fin S
  eval   : Fin S → Ctx → Obs

def RepIndependentLocalMachine.Sound
    {M S : Nat} {Ctx Obs : Type}
    (mach : RepIndependentLocalMachine M S Ctx Obs)
    (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ (i : Fin M) (c : Ctx), mach.eval (mach.encode i) c = sem i c

theorem rep_independent_myhill_nerode_lower_bound
    {M S : Nat} {Ctx Obs : Type}
    (hSM : S < M)
    (sem : Fin M → Ctx → Obs)
    (hdist : PairwiseFutureDistinguishable sem)
    (mach : RepIndependentLocalMachine M S Ctx Obs) :
    ¬ mach.Sound sem := by
  intro hsound
  rcases pigeonhole_fin hSM mach.encode with ⟨i, j, hne, henc⟩
  rcases hdist i j hne with ⟨c, hobs⟩
  apply hobs
  calc sem i c = mach.eval (mach.encode i) c := (hsound i c).symm
    _ = mach.eval (mach.encode j) c := by rw [henc]
    _ = sem j c := hsound j c

/-- State-space capacity of a representation-independent pointer-free `Model W3` machine
    storing `C_w` words of width `c_w * (Nat.log2 (2 + N) + 1)` bits on `B` wires/nodes. -/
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
    simp only [Nat.pow_one] at h1
    omega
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

/-- Binary bit-vector decoding `Fin (2^k) → (Fin k → Bool)`. -/
def natBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1

def bitVecOfFin (k : Nat) (m : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => natBit m.val i.val

private theorem nat_eq_of_natBit_eq :
    ∀ {k x y : Nat}, x < 2 ^ k → y < 2 ^ k →
      (∀ i : Nat, i < k → natBit x i = natBit y i) → x = y := by
  intro k
  induction k with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy hbits
    have h0 : natBit x 0 = natBit y 0 := hbits 0 (Nat.zero_lt_succ k)
    have hmod : x % 2 = y % 2 := by
      unfold natBit at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp [h1, h2] at h0 ⊢
    have hdiv : x / 2 = y / 2 := by
      apply ih (x := x / 2) (y := y / 2)
      · rw [Nat.pow_succ] at hx; omega
      · rw [Nat.pow_succ] at hy; omega
      · intro i hi
        have hsucc := hbits (i + 1) (Nat.succ_lt_succ hi)
        unfold natBit at hsucc ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hsucc
        exact hsucc
    omega

theorem bitVecOfFin_injective (k : Nat) (m1 m2 : Fin (2 ^ k))
    (h : bitVecOfFin k m1 = bitVecOfFin k m2) : m1 = m2 := by
  apply Fin.ext
  apply nat_eq_of_natBit_eq m1.isLt m2.isLt
  intro i hi
  exact congrFun h ⟨i, hi⟩

/-- Single-wire `CanonPoint` probe semantics of `monoInjWord k`. -/
def monoInjSingleWireObs (k : Nat) (m : Fin (2 ^ k)) (i : Fin k) : CanonPoint :=
  evalWord4 (monoInjWord k (bitVecOfFin k m)) (srcPt k i)

/-- Single-wire 1-bit `ANN`/`COMM` probe semantics (`true` = `ANN`, `false` = `COMM`). -/
def monoInjSingleWireAnnObs (k : Nat) (m : Fin (2 ^ k)) (i : Fin k) : Bool :=
  decide (evalWord4 (monoInjWord k (bitVecOfFin k m)) (srcPt k i) = srcPt k i)

theorem monoInjSingleWireObs_distinguishable (k : Nat) :
    PairwiseFutureDistinguishable (monoInjSingleWireObs k) := by
  intro m1 m2 hne
  have hbv : bitVecOfFin k m1 ≠ bitVecOfFin k m2 :=
    fun heq => hne (bitVecOfFin_injective k m1 m2 heq)
  exact monoInjWord_pairwise_distinguishable k (bitVecOfFin k m1) (bitVecOfFin k m2) hbv

theorem monoInjSingleWireAnnObs_distinguishable (k : Nat) :
    PairwiseFutureDistinguishable (monoInjSingleWireAnnObs k) := by
  intro m1 m2 hne
  have hbv : bitVecOfFin k m1 ≠ bitVecOfFin k m2 :=
    fun heq => hne (bitVecOfFin_injective k m1 m2 heq)
  rcases monoInjWord_pairwise_distinguishable k (bitVecOfFin k m1) (bitVecOfFin k m2) hbv with ⟨i, hdiff⟩
  refine ⟨i, ?_⟩
  unfold monoInjSingleWireAnnObs
  intro heq
  have h1 := monoInjWord_ann_probe_iff k (bitVecOfFin k m1) i
  have h2 := monoInjWord_ann_probe_iff k (bitVecOfFin k m2) i
  have hiff : bitVecOfFin k m1 i = false ↔ bitVecOfFin k m2 i = false := by
    constructor
    · intro hb
      have ht : decide (evalWord4 (monoInjWord k (bitVecOfFin k m1)) (srcPt k i) = srcPt k i) = true :=
        decide_eq_true (h1.2 hb)
      rw [heq] at ht
      exact h2.1 (of_decide_eq_true ht)
    · intro hb
      have ht : decide (evalWord4 (monoInjWord k (bitVecOfFin k m2)) (srcPt k i) = srcPt k i) = true :=
        decide_eq_true (h2.2 hb)
      rw [← heq] at ht
      exact h1.1 (of_decide_eq_true ht)
  have hbi : bitVecOfFin k m1 i = bitVecOfFin k m2 i := by
    cases hb1 : bitVecOfFin k m1 i <;> cases hb2 : bitVecOfFin k m2 i
    · rfl
    · have := hiff.1 hb1; rw [hb2] at this; exact Bool.noConfusion this
    · have := hiff.2 hb2; rw [hb1] at this; exact Bool.noConfusion this
    · rfl
  apply hdiff
  rw [evalWord4_monoInjWord_exact, evalWord4_monoInjWord_exact]
  exact congrArg (tgtPt k) (Fin.ext (by simp [monotoneSubsetSel, hbi]))

/-- **Master Theorem 3 (`single_wire_monoinj_kills_rep_independent_W3` `[机证]`):**
    Unconditionally proves that NO representation-independent pointer-free `Model W3` scheme
    summarizing the single Thompson-`F` wire `monoInjWord k` (`length ≤ 12 * k`, `B = 1` wire)
    into `C_w` words of width `c_w * (Nat.log2 (2 + n0 + u k) + 1)` bits (without assuming
    explicit length storage!) can preserve single-wire probe semantics for sufficiently large `k`. -/
theorem single_wire_monoinj_kills_rep_independent_W3
    (C_w c_w A B0 n0 : Nat) (u : Nat → Nat) (hu : ∀ k, u k ≤ A * k + B0) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ mach : RepIndependentLocalMachine (2 ^ k) (ModelW3RegionStates 1 C_w c_w (n0 + u k)) (Fin k) CanonPoint,
        ¬ mach.Sound (monoInjSingleWireObs k) := by
  let D := 1 * C_w * c_w
  let C0 := 2 * (2 + n0 + B0)
  let C1 := 2 * A
  rcases pow2_eventually_beats_poly C0 C1 D with ⟨K, hK⟩
  refine ⟨K, fun k hk mach => ?_⟩
  have hS_le : ModelW3RegionStates 1 C_w c_w (n0 + u k) ≤ (C0 + C1 * k) ^ D := by
    have h1 := modelW3_region_states_le_poly 1 C_w c_w (n0 + u k)
    have h2 : 2 * (2 + (n0 + u k)) ≤ C0 + C1 * k := by
      have huk := hu k
      dsimp only [C0, C1]
      rw [Nat.mul_assoc]; omega
    exact Nat.le_trans h1 (pow_le_pow_left_nat h2 D)
  have hlt : ModelW3RegionStates 1 C_w c_w (n0 + u k) < 2 ^ k :=
    Nat.lt_of_le_of_lt hS_le (hK k hk)
  exact rep_independent_myhill_nerode_lower_bound hlt (monoInjSingleWireObs k)
    (monoInjSingleWireObs_distinguishable k) mach

/-- **Strengthened 1-Bit `ANN`/`COMM` Corollary (`single_wire_monoinj_ann_kills_rep_independent_W3` `[机证]`):**
    Even preserving ONLY the 1-bit `ANN`/`COMM` collision predicate (`Bool` observable!) on that
    single wire is impossible for any representation-independent `Model W3` scheme at large `k`. -/
theorem single_wire_monoinj_ann_kills_rep_independent_W3
    (C_w c_w A B0 n0 : Nat) (u : Nat → Nat) (hu : ∀ k, u k ≤ A * k + B0) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ mach : RepIndependentLocalMachine (2 ^ k) (ModelW3RegionStates 1 C_w c_w (n0 + u k)) (Fin k) Bool,
        ¬ mach.Sound (monoInjSingleWireAnnObs k) := by
  let D := 1 * C_w * c_w
  let C0 := 2 * (2 + n0 + B0)
  let C1 := 2 * A
  rcases pow2_eventually_beats_poly C0 C1 D with ⟨K, hK⟩
  refine ⟨K, fun k hk mach => ?_⟩
  have hS_le : ModelW3RegionStates 1 C_w c_w (n0 + u k) ≤ (C0 + C1 * k) ^ D := by
    have h1 := modelW3_region_states_le_poly 1 C_w c_w (n0 + u k)
    have h2 : 2 * (2 + (n0 + u k)) ≤ C0 + C1 * k := by
      have huk := hu k
      dsimp only [C0, C1]
      rw [Nat.mul_assoc]; omega
    exact Nat.le_trans h1 (pow_le_pow_left_nat h2 D)
  have hlt : ModelW3RegionStates 1 C_w c_w (n0 + u k) < 2 ^ k :=
    Nat.lt_of_le_of_lt hS_le (hK k hk)
  exact rep_independent_myhill_nerode_lower_bound hlt (monoInjSingleWireAnnObs k)
    (monoInjSingleWireAnnObs_distinguishable k) mach

/-! ============================================================================
    PART 4 — `UpRay 1` One-Sided Blindness Obstruction for `F_{(0,1)}^{cpt}` Gadgets
    ============================================================================ -/

/-- Support inside `(0, 1)`: fixes `UpRay 1 = {p | 1 ≤ p.slot}` pointwise. -/
def FixesUpRay1 (w : List Gen4) : Prop :=
  ∀ p : CanonPoint, 1 ≤ p.slot → evalWord4 w p = p

/-- **Theorem 4 (`upRay1_blindness_obstruction` `[机证]`):**
    If a family of `M` single-wire Thompson-`F` words `W : Fin M → List Gen4` all fix `UpRay 1`
    (as every closed 1-`lam` `B_b(x)` gadget in `F_{(0,1)}^{cpt}` does), then NO probe point
    `p` entering at `slot ≥ 1` (e.g., lifted by `dup_lam`) can distinguish ANY two states in `Fin M`! -/
theorem upRay1_blindness_obstruction {M : Nat}
    (W : Fin M → List Gen4) (hfix : ∀ i : Fin M, FixesUpRay1 (W i)) :
    (∀ (i j : Fin M) (p : CanonPoint), 1 ≤ p.slot →
      evalWord4 (W i) p = evalWord4 (W j) p) ∧
    (2 ≤ M → ¬ PairwiseFutureDistinguishable
      (fun (i : Fin M) (p : { q : CanonPoint // 1 ≤ q.slot }) => evalWord4 (W i) p.val)) := by
  constructor
  · intro i j p hp
    rw [hfix i p hp, hfix j p hp]
  · intro h2 hdist
    have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by
      intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
    rcases hdist ⟨0, by omega⟩ ⟨1, by omega⟩ hne with ⟨⟨p, hp⟩, hdiff⟩
    dsimp only at hdiff
    exact hdiff (by rw [hfix _ p hp, hfix _ p hp])

end Wave4MonoInjBounds
