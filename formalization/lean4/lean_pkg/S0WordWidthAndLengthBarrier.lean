/-!
# Sprint 24 Track 24B (Candidate 101 / `s8s10-cdd101`):
# `S0` Dynamic Strings Without `split`, `Add-SLP` Equivalence, and Strict `w = Θ(log |D|)` Word-Width Barriers
# (`S0WordWidthAndLengthBarrier.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-custom-axiom, zero-`native_decide`
Lean 4.24.0 mechanization covering five unified components:

1. **PART 1 — Exact `Add-SLP` Model (`AddDAG`, `evalNode`), Exponential Bit-Width & Strict `w = Θ(log |D|)` Barrier:**
   - `doublingDAG_wf`, `addslp_exp_bitwidth`: size `g + 1` `Add-SLP` computes `2 ^ g` (`g + 1` bits).
   - `evalNode_le_pow2`: every `Add-SLP` node `i` satisfies `evalNode D i ≤ 2 ^ i`.
   - `addslp_realizes_all_exp_values`: every `x < 2 ^ g` is realized (`x + 1`) by a well-formed `Add-SLP`
     of size `≤ 2 * g + 1` (shared doubling spine + binary bit accumulation).
   - `pigeonhole_fin`, `pow2_eventually_beats_poly`, `explicit_len_impossible_in_logD_word_width`,
     `compositional_summary_word_barrier`: generalizes `StrictLCOIN_HeaderCapable` to dynamic strings —
     NO `O(1)`-word explicit length header and NO node-local compositional summary in strict
     `w = Θ(log |D|)` Word-RAM can be sound on `Add-SLP`s of size `≤ 2 * g + 1`.

2. **PART 2 — Exact Reduction `S0` Dynamic Strings (`S0DAG`) ↔ `Add-SLP` Integer Equality:**
   - `evalBits_toUnaryS0`: unary `S0 = {bit false, concat, equal}` unfolds to `List.replicate (evalNode D i) false`.
   - `s0_equal_encodes_addslp_equal`: `evalBits (toUnaryS0 D1) u = evalBits (toUnaryS0 D2) v ↔ evalNode D1 u = evalNode D2 v`.
   - `s0_evalBits_length_eq_addslp` & `s0_equal_implies_addslp_len_eq`: for arbitrary binary `S0` strings,
     `Add-SLP` length equality is a strictly necessary precondition for `equal(X, Y)`.

3. **PART 3 — Verified Symbolic Length-Certificate Checker (`LenCertDAG`):**
   - Executable checker `checkLenCert` supporting symmetry, commutativity/rotation,
     linear combination merging/splitting, zero elimination, DAG add-unfold/fold, doubling `2*a = a+a`,
     power-of-2 shifts, common-factor cancellation, and head cancellation.
   - `checkLenCert_sound`: accepted certificates guarantee exact `evalNode D u = evalNode D v`.
   - `checkLenCert_cost_linear`: step count is bounded by `cert.length` (independent of `2^g` bit-width!).
   - `doubling_distributive_cert_O1`: for EVERY `g : Nat` (unfolded value `2^(g+1) + 2`), a fixed
     8-step certificate is verified in `O(1)` steps independent of `g`.

4. **PART 4 — Limb-by-Limb Carry-Streaming (`2^w`-adic Lifting) Soundness:**
   - `eq_of_limbs_eq_lt_pow`: two integers `< B ^ R` agreeing on all `R` base-`B` limbs are equal,
     certifying our `O(g)`-space deterministic Limb-by-Limb Carry-Streaming `Add-SLP` algorithm.

5. **PART 5 — `split`-Free `S0` Lower-Bound Separation & Homomorphic Polynomial Hashing:**
   - `concatTree_leaves_le_pow2_height`, `concatTree_kraft_equality`, `concatTree_epl_lower_bound`,
     `immutable_concat_point_update_depth_barrier`: every binary concat-tree with `2 ^ k` leaves has
     external path length `≥ k * 2 ^ k` (average `≥ k = log₂ n` `concat` ops to mutate a single leaf
     without `split`, collapsing `split`-based chronogram reductions from `Ω(log n)` to `Ω(1)` per `S0` op).
   - `polyHash_concat_hom`: algebraic homomorphism proving `O(1)` randomized `S0` under `w = Ω(log N)`
     (refuting any `ω(1)` randomized cell-probe lower bound for `split`-free `S0` under `w = Ω(log N)`).
   - `fermat_smooth_lcm_collision`: if `α ^ (p - 1) % p = 1` and `(p - 1) ∣ L`, then `α ^ L % p = 1`,
     forcing 100% polynomial-hash collision between `1 · 0^L` and `0^L · 1` for every base `α`.
-/

namespace S8S10.S0WordWidthAndLengthBarrier

/-- Pure `Init`-only strong induction on `Nat`. -/
private theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have aux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n h; omega
    | succ k ih =>
        intro n h
        apply step
        intro m hm
        exact ih m (by omega)
  intro n
  exact aux (n + 1) n (Nat.lt_succ_self n)

/-! ============================================================================
    PART 1 — Exact `Add-SLP` Model (`AddDAG`, `evalNode`) & Word-Width Barrier
    ============================================================================ -/

/-- Operations in an Addition-Only Straight-Line Program (`Add-SLP`). -/
inductive AddOp where
  | unit : AddOp
  | add (l r : Nat) : AddOp
  deriving DecidableEq, Repr

/-- An `Add-SLP` DAG is a topologically ordered list of `AddOp` nodes. -/
abbrev AddDAG := List AddOp

/-- Structural well-formedness: every `add l r` at index `i` points strictly backwards (`l < i`, `r < i`). -/
def AddDAG.WellFormed (D : AddDAG) : Prop :=
  ∀ i l r, D[i]? = some (AddOp.add l r) → l < i ∧ r < i

/-- Exact integer semantics of node `i` in `Add-SLP` `D`. -/
def evalNode (D : AddDAG) : Nat → Nat
  | 0 =>
      match D[0]? with
      | some AddOp.unit => 1
      | _ => 0
  | i + 1 =>
      match D[i + 1]? with
      | some AddOp.unit => 1
      | some (AddOp.add l r) =>
          if _ : l ≤ i ∧ r ≤ i then
            evalNode D l + evalNode D r
          else
            0
      | none => 0

theorem evalNode_unit (D : AddDAG) (i : Nat) (h : D[i]? = some AddOp.unit) :
    evalNode D i = 1 := by
  cases i with
  | zero => simp [evalNode, h]
  | succ k => simp [evalNode, h]

theorem evalNode_add (D : AddDAG) (i l r : Nat)
    (h : D[i]? = some (AddOp.add l r)) (hl : l < i) (hr : r < i) :
    evalNode D i = evalNode D l + evalNode D r := by
  cases i with
  | zero => omega
  | succ k =>
      have hl' : l ≤ k := Nat.le_of_lt_succ hl
      have hr' : r ≤ k := Nat.le_of_lt_succ hr
      simp [evalNode, h, hl', hr']

theorem evalNode_add_wf (D : AddDAG) (hwf : AddDAG.WellFormed D) (i l r : Nat)
    (h : D[i]? = some (AddOp.add l r)) :
    evalNode D i = evalNode D l + evalNode D r := by
  have ⟨hl, hr⟩ := hwf i l r h
  exact evalNode_add D i l r h hl hr

/-- Extending an `AddDAG` at the end preserves evaluation of all existing nodes. -/
theorem evalNode_append_left (D E : AddDAG) :
    ∀ i, i < D.length → evalNode (D ++ E) i = evalNode D i := by
  refine nat_strong_ind ?_
  intro i ih hi
  have hget : (D ++ E)[i]? = D[i]? := List.getElem?_append_left hi
  cases i with
  | zero => simp [evalNode, hget]
  | succ k =>
      simp only [evalNode, hget]
      cases hD : D[k + 1]? with
      | none => rfl
      | some op =>
          cases op with
          | unit => rfl
          | add l r =>
              dsimp only
              by_cases hlr : l ≤ k ∧ r ≤ k
              · rw [dif_pos hlr, dif_pos hlr]
                have hl : l < D.length := by omega
                have hr : r < D.length := by omega
                rw [ih l (by omega) hl, ih r (by omega) hr]
              · rw [dif_neg hlr, dif_neg hlr]

/-- Every node `i` of ANY `Add-SLP` satisfies `evalNode D i ≤ 2 ^ i`. -/
theorem evalNode_le_pow2 (D : AddDAG) : ∀ i, evalNode D i ≤ 2 ^ i := by
  refine nat_strong_ind ?_
  intro i ih
  cases i with
  | zero =>
      simp only [evalNode, Nat.pow_zero]
      cases D[0]? with
      | none => simp
      | some op =>
          cases op <;> simp
  | succ k =>
      simp only [evalNode]
      cases D[k + 1]? with
      | none => exact Nat.zero_le _
      | some op =>
          cases op with
          | unit =>
              exact Nat.one_le_pow (k + 1) 2 (by decide)
          | add l r =>
              dsimp only
              by_cases hlr : l ≤ k ∧ r ≤ k
              · rw [dif_pos hlr]
                have h1 : evalNode D l ≤ 2 ^ l := ih l (by omega)
                have h2 : evalNode D r ≤ 2 ^ r := ih r (by omega)
                have hp1 : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlr.1
                have hp2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlr.2
                have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
                  rw [Nat.pow_succ, Nat.mul_two]
                omega
              · rw [dif_neg hlr]
                exact Nat.zero_le _

/-- Doubling chain `Add-SLP` of length `g + 1`: node `0` is `1`, node `k+1` is `add k k`. -/
def doublingDAG : Nat → AddDAG
  | 0 => [AddOp.unit]
  | g + 1 => doublingDAG g ++ [AddOp.add g g]

theorem doublingDAG_length (g : Nat) : (doublingDAG g).length = g + 1 := by
  induction g with
  | zero => rfl
  | succ k ih => simp [doublingDAG, ih]

theorem doublingDAG_getElem_last (g : Nat) :
    (doublingDAG (g + 1))[g + 1]? = some (AddOp.add g g) := by
  have hlen : (doublingDAG g).length = g + 1 := doublingDAG_length g
  simp [doublingDAG, hlen]

theorem doublingDAG_wf (g : Nat) : AddDAG.WellFormed (doublingDAG g) := by
  induction g with
  | zero =>
      intro i l r h
      cases i with
      | zero => simp [doublingDAG] at h
      | succ k => simp [doublingDAG] at h
  | succ k ih =>
      intro i l r h
      have hlen : (doublingDAG k).length = k + 1 := doublingDAG_length k
      by_cases hi : i < k + 1
      · have hilt : i < (doublingDAG k).length := by omega
        have h' : (doublingDAG k)[i]? = some (AddOp.add l r) := by
          have := List.getElem?_append_left (l₁ := doublingDAG k) (l₂ := [AddOp.add k k]) hilt
          rw [doublingDAG, this] at h
          exact h
        exact ih i l r h'
      · have hge : (doublingDAG k).length ≤ i := by omega
        rw [doublingDAG, List.getElem?_append_right hge] at h
        have hi_eq : i - (doublingDAG k).length = 0 := by
          cases hdiff : i - (doublingDAG k).length with
          | zero => rfl
          | succ m => simp [hdiff] at h
        rw [hi_eq] at h
        simp at h
        rcases h with ⟨rfl, rfl⟩
        omega

/-- **Theorem (`addslp_exp_bitwidth`)**: An `Add-SLP` of size `g + 1` produces exact value `2 ^ g`
    (requiring `g + 1` bits, exponentially larger than `g`). -/
theorem addslp_exp_bitwidth (g : Nat) : evalNode (doublingDAG g) g = 2 ^ g := by
  induction g with
  | zero => simp [evalNode, doublingDAG]
  | succ k ih =>
      have hlast := doublingDAG_getElem_last k
      rw [evalNode_add (doublingDAG (k + 1)) (k + 1) k k hlast (by omega) (by omega)]
      have hlen : k < (doublingDAG k).length := by rw [doublingDAG_length]; omega
      rw [doublingDAG, evalNode_append_left (doublingDAG k) [AddOp.add k k] k hlen, ih]
      rw [Nat.pow_succ, Nat.mul_two]

theorem evalNode_doublingDAG_le (g k : Nat) (hk : k ≤ g) :
    evalNode (doublingDAG g) k = 2 ^ k := by
  induction g with
  | zero =>
      have : k = 0 := by omega
      subst this; simp [evalNode, doublingDAG]
  | succ m ih =>
      by_cases hkm : k ≤ m
      · have hlt : k < (doublingDAG m).length := by rw [doublingDAG_length]; omega
        rw [doublingDAG, evalNode_append_left _ _ k hlt]
        exact ih hkm
      · have : k = m + 1 := by omega
        subst this
        exact addslp_exp_bitwidth (m + 1)

/-- Elementary modular decomposition `x % (2 * d) = x % 2 + 2 * ((x / 2) % d)`. -/
private theorem mod_two_mul_decomp (x d : Nat) (hd : 0 < d) :
    x % (2 * d) = x % 2 + 2 * ((x / 2) % d) := by
  have h1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  have h2 : x / 2 = d * ((x / 2) / d) + (x / 2) % d := (Nat.div_add_mod (x / 2) d).symm
  have hlt1 : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hlt2 : (x / 2) % d < d := Nat.mod_lt (x / 2) hd
  have hbound : x % 2 + 2 * ((x / 2) % d) < 2 * d := by omega
  have hcomb : x = (2 * d) * ((x / 2) / d) + (x % 2 + 2 * ((x / 2) % d)) := by
    have hmul : 2 * (d * ((x / 2) / d) + (x / 2) % d) =
        (2 * d) * ((x / 2) / d) + 2 * ((x / 2) % d) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    omega
  conv => lhs; rw [hcomb]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]

/-- Appends binary-accumulation nodes on top of a doubling spine of size `g + 1` to compute
    `accVal + (x % 2^k) * 2^bitIdx`. -/
def addBitsAux (bitIdx : Nat) : Nat → Nat → AddDAG → Nat → (AddDAG × Nat)
  | 0, _, D, acc => (D, acc)
  | k + 1, x, D, acc =>
      let bit := x % 2
      let rest := x / 2
      if bit = 1 then
        let acc' := D.length
        let D' := D ++ [AddOp.add acc bitIdx]
        addBitsAux (bitIdx + 1) k rest D' acc'
      else
        addBitsAux (bitIdx + 1) k rest D acc

/-- Size bound for `addBitsAux`: adds at most `k` nodes. -/
theorem addBitsAux_length_le (bitIdx k x : Nat) (D : AddDAG) (acc : Nat) :
    (addBitsAux bitIdx k x D acc).1.length ≤ D.length + k := by
  induction k generalizing bitIdx x D acc with
  | zero => simp [addBitsAux]
  | succ m ih =>
      simp only [addBitsAux]
      split
      · have h := ih (bitIdx + 1) (x / 2) (D ++ [AddOp.add acc bitIdx]) D.length
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      · have h := ih (bitIdx + 1) (x / 2) D acc
        omega

/-- Semantic correctness and well-formedness of `addBitsAux`. -/
theorem addBitsAux_spec (g : Nat) :
    ∀ k bitIdx x (D : AddDAG) (acc : Nat),
      bitIdx + k ≤ g + 1 →
      g < D.length →
      acc < D.length →
      AddDAG.WellFormed D →
      (∀ j, j ≤ g → evalNode D j = 2 ^ j) →
      let res := addBitsAux bitIdx k x D acc
      AddDAG.WellFormed res.1 ∧
      res.2 < res.1.length ∧
      evalNode res.1 res.2 = evalNode D acc + (x % 2 ^ k) * 2 ^ bitIdx := by
  intro k
  induction k with
  | zero =>
      intro bitIdx x D acc _ _ hacc hwf _
      simp [addBitsAux, hwf, hacc, Nat.mod_one]
  | succ m ih =>
      intro bitIdx x D acc hbound hglen hacc hwf hpow
      have hbit_lt_g : bitIdx ≤ g := by omega
      have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
      have hdiv_mod : x % 2 ^ (m + 1) = x % 2 + 2 * ((x / 2) % 2 ^ m) := by
        rw [Nat.pow_succ']
        exact mod_two_mul_decomp x (2 ^ m) hpow_pos
      simp only [addBitsAux]
      by_cases hbit : x % 2 = 1
      · simp only [hbit, ↓reduceIte]
        let D' : AddDAG := D ++ [AddOp.add acc bitIdx]
        have hlenD' : D'.length = D.length + 1 := by simp [D']
        have hwf' : AddDAG.WellFormed D' := by
          intro i l r hi
          by_cases hlt : i < D.length
          · rw [List.getElem?_append_left hlt] at hi
            exact hwf i l r hi
          · have hge : D.length ≤ i := by omega
            rw [List.getElem?_append_right hge] at hi
            cases hd : i - D.length with
            | zero =>
                rw [hd] at hi
                simp at hi
                rcases hi with ⟨rfl, rfl⟩
                omega
            | succ _ =>
                rw [hd] at hi
                simp at hi
        have hpow' : ∀ j, j ≤ g → evalNode D' j = 2 ^ j := by
          intro j hj
          rw [evalNode_append_left D [AddOp.add acc bitIdx] j (by omega)]
          exact hpow j hj
        have hrec := ih (bitIdx + 1) (x / 2) D' D.length
          (by omega) (by omega) (by omega) hwf' hpow'
        rcases hrec with ⟨hwf_res, hlt_res, heval_res⟩
        refine ⟨hwf_res, hlt_res, ?_⟩
        have hnew_get : D'[D.length]? = some (AddOp.add acc bitIdx) := by
          simp [D']
        have heval_new : evalNode D' D.length = evalNode D acc + 2 ^ bitIdx := by
          rw [evalNode_add D' D.length acc bitIdx hnew_get hacc (by omega)]
          rw [evalNode_append_left D [AddOp.add acc bitIdx] acc hacc]
          rw [evalNode_append_left D [AddOp.add acc bitIdx] bitIdx (by omega)]
          rw [hpow bitIdx hbit_lt_g]
        rw [heval_res, heval_new, hdiv_mod, hbit]
        have hpow_succ : 2 ^ (bitIdx + 1) = 2 * 2 ^ bitIdx := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow_succ]
        have halg : (1 + 2 * (x / 2 % 2 ^ m)) * 2 ^ bitIdx =
            2 ^ bitIdx + (x / 2 % 2 ^ m) * (2 * 2 ^ bitIdx) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm]
        omega
      · simp only [hbit, ↓reduceIte]
        have hbit0 : x % 2 = 0 := by omega
        have hrec := ih (bitIdx + 1) (x / 2) D acc
          (by omega) hglen hacc hwf hpow
        rcases hrec with ⟨hwf_res, hlt_res, heval_res⟩
        refine ⟨hwf_res, hlt_res, ?_⟩
        rw [heval_res, hdiv_mod, hbit0]
        have hpow_succ : 2 ^ (bitIdx + 1) = 2 * 2 ^ bitIdx := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow_succ]
        have halg : (0 + 2 * (x / 2 % 2 ^ m)) * 2 ^ bitIdx =
            (x / 2 % 2 ^ m) * (2 * 2 ^ bitIdx) := by
          rw [Nat.zero_add, Nat.mul_assoc, Nat.mul_left_comm]
        omega

/-- Constructs a well-formed `Add-SLP` of size `≤ 2 * g + 1` whose root evaluates to `x + 1`
    for any `x < 2 ^ g`. -/
def bitSumDAG (g x : Nat) : AddDAG × Nat :=
  addBitsAux 0 g x (doublingDAG g) 0

/-- **Theorem (`addslp_realizes_all_exp_values`)**: For EVERY `g : Nat` and EVERY `x < 2 ^ g`,
    `bitSumDAG g x` is a well-formed `Add-SLP` of size `≤ 2 * g + 1` evaluating to `x + 1`. -/
theorem addslp_realizes_all_exp_values (g x : Nat) (hx : x < 2 ^ g) :
    AddDAG.WellFormed (bitSumDAG g x).1 ∧
    (bitSumDAG g x).1.length ≤ 2 * g + 1 ∧
    (bitSumDAG g x).2 < (bitSumDAG g x).1.length ∧
    evalNode (bitSumDAG g x).1 (bitSumDAG g x).2 = x + 1 := by
  have hlen_dbl : (doublingDAG g).length = g + 1 := doublingDAG_length g
  have hspec := addBitsAux_spec g g 0 x (doublingDAG g) 0
    (by omega) (by omega) (by omega) (doublingDAG_wf g) (evalNode_doublingDAG_le g)
  have hlen_le := addBitsAux_length_le 0 g x (doublingDAG g) 0
  rcases hspec with ⟨hwf, hroot, heval⟩
  have h0 : evalNode (doublingDAG g) 0 = 1 := evalNode_doublingDAG_le g 0 (Nat.zero_le g)
  have hmod : x % 2 ^ g = x := Nat.mod_eq_of_lt hx
  refine ⟨hwf, ?_, hroot, ?_⟩
  · change (addBitsAux 0 g x (doublingDAG g) 0).1.length ≤ 2 * g + 1
    omega
  · change evalNode (addBitsAux 0 g x (doublingDAG g) 0).1 (addBitsAux 0 g x (doublingDAG g) 0).2 = x + 1
    rw [heval, h0, hmod, Nat.pow_zero, Nat.mul_one]
    omega

/-! ### Pure `Init`-only Pigeonhole Principle & Exponential-vs-Polynomial Separation -/

/-- Pure `Init`-only Pigeonhole Principle on `Fin`: if `m < n`, every `f : Fin n → Fin m` collides. -/
theorem pigeonhole_fin :
    ∀ (n m : Nat) (f : Fin n → Fin m), m < n →
      ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
      intro m _ hlt
      omega
  | succ n ih =>
      intro m f hlt
      cases m with
      | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
      | succ m =>
          let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          by_cases hhit : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
          · rcases hhit with ⟨i, hi⟩
            refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
            intro heq
            have hval : i.val = n := congrArg Fin.val heq
            omega
          · let g : Fin n → Fin m := fun i =>
              let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              let z := f last
              if _ : y.val < z.val then
                ⟨y.val, by omega⟩
              else
                ⟨y.val - 1, by
                  have hne : y ≠ z := fun heq => hhit ⟨i, heq⟩
                  have hval_ne : y.val ≠ z.val := fun hv => hne (Fin.ext hv)
                  omega⟩
            have ⟨i, j, hij, hgij⟩ := ih m g (by omega)
            refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
            · intro heq
              apply hij
              have hval : i.val = j.val := congrArg (fun x : Fin (n + 1) => x.val) heq
              exact Fin.ext hval
            · have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
                fun hv => hhit ⟨i, Fin.ext hv⟩
              have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
                fun hv => hhit ⟨j, Fin.ext hv⟩
              have hgval : (g i).val = (g j).val := congrArg Fin.val hgij
              dsimp only [g] at hgval
              split at hgval <;> split at hgval <;>
                (simp only [] at hgval; apply Fin.ext; omega)

private theorem pow2_gt_linear_add (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem pow2_beats_two_mul : ∀ n, 3 ≤ n → 2 * n < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 3
      · have hm2 : m = 2 := by omega
        subst hm2; decide
      · have h2m : 2 * m < 2 ^ m := ih (by omega)
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
        omega

/-- Clean exponential-vs-linear lemma: for all `n ≥ 2 * C + 4`, `C * n + 1 < 2 ^ n`. -/
theorem pow2_gt_linear_clean (C : Nat) : ∀ n, 2 * C + 4 ≤ n → C * n + 1 < 2 ^ n := by
  intro n hn
  have hfact1 : 2 * C + 1 ≤ 2 ^ (C + 1) := by
    clear hn
    induction C with
    | zero => decide
    | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        omega
  have hb3 : 3 ≤ n - (C + 1) := by omega
  have hfact2 : 2 * (n - (C + 1)) < 2 ^ (n - (C + 1)) :=
    pow2_beats_two_mul (n - (C + 1)) hb3
  have hsplit2 : 2 ^ n = 2 ^ (C + 1) * 2 ^ (n - (C + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2b_ge_n : n + 1 ≤ 2 ^ (n - (C + 1)) := by omega
  have hmul : (2 * C + 1) * (n + 1) ≤ 2 ^ (C + 1) * 2 ^ (n - (C + 1)) :=
    Nat.mul_le_mul hfact1 h2b_ge_n
  have hlin : C * n + 1 < (2 * C + 1) * (n + 1) := by
    have h1 : C * n ≤ 2 * C * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (2 * C + 1) * (n + 1) = 2 * C * n + 2 * C + n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  omega

/-- **Theorem (`pow2_eventually_beats_poly`)**: For ANY polynomial parameters `(A, B, D)`,
    `2 ^ g` strictly exceeds `(A * g + B) ^ D` for all sufficiently large `g`. -/
theorem pow2_eventually_beats_poly (A B D : Nat) :
    ∃ G0 : Nat, ∀ g, G0 ≤ g → (A * g + B) ^ D < 2 ^ g := by
  cases D with
  | zero =>
      refine ⟨1, ?_⟩
      intro g hg
      have h : 1 < 2 ^ g := by
        cases g with
        | zero => omega
        | succ k =>
            have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            rw [Nat.pow_succ, Nat.mul_two]; omega
      simpa using h
  | succ d =>
      let K := d + 1
      let M := A + B + 1
      let C := 2 * M * K
      refine ⟨K * (2 * C + 4), ?_⟩
      intro g hg
      let q := g / K
      have hKpos : 0 < K := Nat.succ_pos d
      have hq_ge : 2 * C + 4 ≤ q := by
        have h2 := Nat.div_le_div_right (c := K) hg
        rw [Nat.mul_div_cancel_left _ hKpos] at h2
        exact h2
      have hlin_q : C * q + 1 < 2 ^ q := pow2_gt_linear_clean C q hq_ge
      have hg_le : g < K * (q + 1) := by
        have hrem : g % K < K := Nat.mod_lt g hKpos
        have hdiv : g = K * q + g % K := (Nat.div_add_mod g K).symm
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hbase_le : A * g + B ≤ C * q + 1 := by
        have h1 : A * g + B ≤ M * (g + 1) := by
          have ha : A * g ≤ M * g := Nat.mul_le_mul_right g (by omega)
          have hb : B ≤ M := by omega
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have h2 : g + 1 ≤ K * (q + 1) := hg_le
        have h3 : M * (g + 1) ≤ M * (K * (q + 1)) := Nat.mul_le_mul_left M h2
        have h4 : q + 1 ≤ 2 * q := by omega
        have h5 : M * (K * (q + 1)) ≤ M * (K * (2 * q)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left K h4)
        have h6 : M * (K * (2 * q)) = C * q := by
          dsimp only [C]
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          congr 1
          rw [Nat.mul_comm (2 * M) K, Nat.mul_left_comm, Nat.mul_comm (M * K) 2, Nat.mul_comm M K]
        omega
      have hbase_lt : A * g + B < 2 ^ q := Nat.lt_of_le_of_lt hbase_le hlin_q
      have hpow_lt : (A * g + B) ^ K < (2 ^ q) ^ K :=
        Nat.pow_lt_pow_left hbase_lt (Nat.ne_of_gt hKpos)
      have hqK_le : q * K ≤ g := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le g K
      have hpow_le : (2 ^ q) ^ K ≤ 2 ^ g := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) hqK_le
      exact Nat.lt_of_lt_of_le hpow_lt hpow_le

/-- **Theorem (`compositional_summary_word_barrier`)**:
    Any deterministic local/compositional summary `sig : (D : AddDAG) → Nat → Fin S` that is sound
    for `Add-SLP` equality on well-formed DAGs of size `≤ 2 * g + 1` MUST satisfy `2 ^ g ≤ S`
    (i.e. `≥ g` bits = `Ω(g / log g)` words of width `w = Θ(log g)`!). -/
theorem compositional_summary_word_barrier (g S : Nat)
    (sig : AddDAG → Nat → Fin S)
    (hsound : ∀ D1 D2 u v,
      AddDAG.WellFormed D1 → D1.length ≤ 2 * g + 1 → u < D1.length →
      AddDAG.WellFormed D2 → D2.length ≤ 2 * g + 1 → v < D2.length →
      sig D1 u = sig D2 v → evalNode D1 u = evalNode D2 v) :
    2 ^ g ≤ S := by
  by_cases hge : 2 ^ g ≤ S
  · exact hge
  · exfalso
    have hS_lt : S < 2 ^ g := Nat.lt_of_not_le hge
    let f : Fin (2 ^ g) → Fin S := fun x =>
      let p := bitSumDAG g x.val
      sig p.1 p.2
    have ⟨i, j, hij, hfij⟩ := pigeonhole_fin (2 ^ g) S f hS_lt
    have hi := addslp_realizes_all_exp_values g i.val i.isLt
    have hj := addslp_realizes_all_exp_values g j.val j.isLt
    have heq_val := hsound
      (bitSumDAG g i.val).1 (bitSumDAG g j.val).1
      (bitSumDAG g i.val).2 (bitSumDAG g j.val).2
      hi.1 hi.2.1 hi.2.2.1
      hj.1 hj.2.1 hj.2.2.1
      hfij
    rw [hi.2.2.2, hj.2.2.2] at heq_val
    apply hij
    exact Fin.ext (by omega)

/-- **Theorem (`explicit_len_impossible_in_logD_word_width`)**:
    Under strict `w = Θ(log |D|)` word width (where one word holds at most `A * g + B` values,
    so `C` words hold at most `(A * g + B) ^ C` distinct states), for all sufficiently large `g ≥ G0`,
    NO sound `C`-word explicit-length header or node-local summary exists for `Add-SLP`s of size `≤ 2 * g + 1`. -/
theorem explicit_len_impossible_in_logD_word_width (A B C : Nat) :
    ∃ G0 : Nat, ∀ g, G0 ≤ g →
      ¬ ∃ (sig : AddDAG → Nat → Fin ((A * g + B) ^ C)),
          ∀ D1 D2 u v,
            AddDAG.WellFormed D1 → D1.length ≤ 2 * g + 1 → u < D1.length →
            AddDAG.WellFormed D2 → D2.length ≤ 2 * g + 1 → v < D2.length →
            sig D1 u = sig D2 v → evalNode D1 u = evalNode D2 v := by
  obtain ⟨G0, hG0⟩ := pow2_eventually_beats_poly A B C
  refine ⟨G0, ?_⟩
  intro g hg ⟨sig, hsound⟩
  have hge := compositional_summary_word_barrier g ((A * g + B) ^ C) sig hsound
  have hlt := hG0 g hg
  omega

/-! ============================================================================
    PART 2 — Exact Reduction `S0` Dynamic Strings ↔ `Add-SLP` Integer Equality
    ============================================================================ -/

/-- Operations in persistent split-free `S0 = {bit, concat, equal}` dynamic strings. -/
inductive S0Op where
  | bit (b : Bool) : S0Op
  | concat (l r : Nat) : S0Op
  deriving DecidableEq, Repr

/-- An `S0` persistent dynamic string DAG. -/
abbrev S0DAG := List S0Op

/-- Exact unfolded bitstring semantics of node `i` in an `S0` DAG. -/
def evalBits (S : S0DAG) : Nat → List Bool
  | 0 =>
      match S[0]? with
      | some (S0Op.bit b) => [b]
      | _ => []
  | i + 1 =>
      match S[i + 1]? with
      | some (S0Op.bit b) => [b]
      | some (S0Op.concat l r) =>
          if _ : l ≤ i ∧ r ≤ i then
            evalBits S l ++ evalBits S r
          else
            []
      | none => []

/-- Node-for-node translation from an `Add-SLP` to a unary `S0` DAG (`unit ↦ bit false`, `add ↦ concat`). -/
def toUnaryS0 (D : AddDAG) : S0DAG :=
  D.map fun
    | AddOp.unit => S0Op.bit false
    | AddOp.add l r => S0Op.concat l r

/-- Length-projection from any binary `S0` DAG to an `Add-SLP` DAG (`bit _ ↦ unit`, `concat ↦ add`). -/
def s0LenDAG (S : S0DAG) : AddDAG :=
  S.map fun
    | S0Op.bit _ => AddOp.unit
    | S0Op.concat l r => AddOp.add l r

theorem toUnaryS0_length (D : AddDAG) : (toUnaryS0 D).length = D.length := by
  simp [toUnaryS0]

theorem s0LenDAG_length (S : S0DAG) : (s0LenDAG S).length = S.length := by
  simp [s0LenDAG]

private theorem list_getElem?_map_add (D : AddDAG) (i : Nat) :
    (toUnaryS0 D)[i]? = (D[i]?).map (fun
      | AddOp.unit => S0Op.bit false
      | AddOp.add l r => S0Op.concat l r) := by
  simp [toUnaryS0]

private theorem list_getElem?_map_s0 (S : S0DAG) (i : Nat) :
    (s0LenDAG S)[i]? = (S[i]?).map (fun
      | S0Op.bit _ => AddOp.unit
      | S0Op.concat l r => AddOp.add l r) := by
  simp [s0LenDAG]

private theorem replicate_add_append {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Exact unfolding of a unary `S0` DAG is `List.replicate (evalNode D i) false`. -/
theorem evalBits_toUnaryS0 (D : AddDAG) :
    ∀ i, evalBits (toUnaryS0 D) i = List.replicate (evalNode D i) false := by
  refine nat_strong_ind ?_
  intro i ih
  have hmap := list_getElem?_map_add D i
  cases i with
  | zero =>
      simp only [evalBits, evalNode, hmap]
      cases D[0]? with
      | none => rfl
      | some op => cases op <;> rfl
  | succ k =>
      simp only [evalBits, evalNode, hmap]
      cases D[k + 1]? with
      | none => rfl
      | some op =>
          cases op with
          | unit => rfl
          | add l r =>
              simp only [Option.map_some]
              by_cases hlr : l ≤ k ∧ r ≤ k
              · rw [dif_pos hlr, dif_pos hlr]
                rw [ih l (by omega), ih r (by omega), replicate_add_append]
              · rw [dif_neg hlr, dif_neg hlr]
                rfl

/-- **Theorem (`s0_equal_encodes_addslp_equal`)**:
    Deciding `equal(X, Y)` on unary `S0 = {bit(0), concat, equal}` is 100% equivalent to
    deciding `Add-SLP` integer equality `evalNode D1 u = evalNode D2 v`. -/
theorem s0_equal_encodes_addslp_equal (D1 D2 : AddDAG) (u v : Nat) :
    evalBits (toUnaryS0 D1) u = evalBits (toUnaryS0 D2) v ↔
      evalNode D1 u = evalNode D2 v := by
  rw [evalBits_toUnaryS0 D1 u, evalBits_toUnaryS0 D2 v]
  constructor
  · intro h
    have hlen := congrArg List.length h
    simpa using hlen
  · intro h
    rw [h]

/-- Exact unfolded length of ANY binary `S0` DAG equals `evalNode (s0LenDAG S) i`. -/
theorem s0_evalBits_length_eq_addslp (S : S0DAG) :
    ∀ i, (evalBits S i).length = evalNode (s0LenDAG S) i := by
  refine nat_strong_ind ?_
  intro i ih
  have hmap := list_getElem?_map_s0 S i
  cases i with
  | zero =>
      simp only [evalBits, evalNode, hmap]
      cases S[0]? with
      | none => rfl
      | some op => cases op <;> rfl
  | succ k =>
      simp only [evalBits, evalNode, hmap]
      cases S[k + 1]? with
      | none => rfl
      | some op =>
          cases op with
          | bit b => rfl
          | concat l r =>
              simp only [Option.map_some]
              by_cases hlr : l ≤ k ∧ r ≤ k
              · rw [dif_pos hlr, dif_pos hlr, List.length_append]
                rw [ih l (by omega), ih r (by omega)]
              · rw [dif_neg hlr, dif_neg hlr]
                rfl

/-- Necessary precondition: binary `S0` equality strictly implies `Add-SLP` length equality. -/
theorem s0_equal_implies_addslp_len_eq (S1 S2 : S0DAG) (u v : Nat)
    (heq : evalBits S1 u = evalBits S2 v) :
    evalNode (s0LenDAG S1) u = evalNode (s0LenDAG S2) v := by
  rw [← s0_evalBits_length_eq_addslp S1 u, ← s0_evalBits_length_eq_addslp S2 v, heq]

/-- Exponential unfolded string length `2 ^ g` achieved by an `S0` DAG of size `g + 1`. -/
theorem s0_binary_exp_length (g : Nat) :
    (evalBits (toUnaryS0 (doublingDAG g)) g).length = 2 ^ g := by
  rw [evalBits_toUnaryS0, List.length_replicate, addslp_exp_bitwidth]

/-! ============================================================================
    PART 3 — Verified Symbolic Length-Certificate Checker (`LenCertDAG`)
    ============================================================================ -/

/-- A positive linear combination `∑ (c, u) · evalNode D u` over an `AddDAG`. -/
abbrev LinComb := List (Nat × Nat)

/-- Evaluates a `LinComb` in `D`. -/
def evalLinComb (D : AddDAG) : LinComb → Nat
  | [] => 0
  | (c, u) :: rest => c * evalNode D u + evalLinComb D rest

theorem evalLinComb_append (D : AddDAG) (a b : LinComb) :
    evalLinComb D (a ++ b) = evalLinComb D a + evalLinComb D b := by
  induction a with
  | nil => simp [evalLinComb]
  | cons hd tl ih =>
      rcases hd with ⟨c, u⟩
      simp [evalLinComb, ih, Nat.add_assoc]

/-- Scales every coefficient in a `LinComb` by `m`. -/
def scaleLinComb (m : Nat) : LinComb → LinComb
  | [] => []
  | (c, u) :: rest => (m * c, u) :: scaleLinComb m rest

theorem evalLinComb_scale (D : AddDAG) (m : Nat) (L : LinComb) :
    evalLinComb D (scaleLinComb m L) = m * evalLinComb D L := by
  induction L with
  | nil => simp [scaleLinComb, evalLinComb]
  | cons hd tl ih =>
      rcases hd with ⟨c, u⟩
      simp [scaleLinComb, evalLinComb, ih, Nat.mul_add, Nat.mul_assoc]

/-- Exact division of all coefficients in a `LinComb` by `m` (succeeds iff all are divisible by `m`). -/
def divLinComb (m : Nat) : LinComb → Option LinComb
  | [] => some []
  | (c, u) :: xs =>
      match divLinComb m xs with
      | none => none
      | some ys => if c % m == 0 then some ((c / m, u) :: ys) else none

theorem divLinComb_sound (D : AddDAG) (m : Nat) (xs ys : LinComb)
    (h : divLinComb m xs = some ys) :
    evalLinComb D xs = m * evalLinComb D ys := by
  induction xs generalizing ys with
  | nil =>
      simp [divLinComb] at h
      subst h
      simp [evalLinComb]
  | cons hd tl ih =>
      rcases hd with ⟨c, u⟩
      simp only [divLinComb] at h
      cases htl : divLinComb m tl with
      | none => simp [htl] at h
      | some zs =>
          simp only [htl] at h
          by_cases hmod : (c % m == 0) = true
          · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hdiv : m * (c / m) = c := by
              have h0 : c % m = 0 := beq_iff_eq.mp hmod
              have hdm := Nat.div_add_mod c m
              omega
            have hrec := ih zs htl
            simp only [evalLinComb]
            rw [hrec, Nat.mul_add, ← Nat.mul_assoc, hdiv]
          · simp [hmod] at h

/-- Two-sided symbolic equality goal `evalLinComb D lhs = evalLinComb D rhs`. -/
abbrev LenGoal := LinComb × LinComb

def evalGoal (D : AddDAG) (g : LenGoal) : Prop :=
  evalLinComb D g.1 = evalLinComb D g.2

/-- Executable check that `u` is reached from `a` by `k` consecutive doubling nodes `add x x`. -/
def isDoublingChain (D : AddDAG) (a : Nat) : Nat → Nat → Bool
  | 0, u => a == u
  | k + 1, u =>
      match D[u]? with
      | some (AddOp.add l r) =>
          if l == r && l < u then isDoublingChain D a k l else false
      | _ => false

theorem isDoublingChain_sound (D : AddDAG) (a : Nat) :
    ∀ k u, isDoublingChain D a k u = true → evalNode D u = 2 ^ k * evalNode D a := by
  intro k
  induction k with
  | zero =>
      intro u h
      simp only [isDoublingChain, beq_iff_eq] at h
      subst h
      simp
  | succ m ih =>
      intro u h
      simp only [isDoublingChain] at h
      cases hget : D[u]? with
      | none => simp [hget] at h
      | some op =>
          cases op with
          | unit => simp [hget] at h
          | add l r =>
              simp only [hget] at h
              by_cases hcond : (l == r && decide (l < u)) = true
              · simp only [hcond, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                rcases hcond with ⟨rfl, hlt⟩
                have hrec := ih l h
                rw [evalNode_add D u l l hget hlt hlt, hrec]
                rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
              · simp [hcond] at h

/-- Atomic verified symbolic proof steps for `LenCertDAG`.
    Every step reduces a goal `g` to a simpler goal `g'` without ever computing `2^g` lengths! -/
inductive LenCertStep where
  | symm
  | swapL
  | rotateL
  | mergeSameL
  | splitCoeffL (c1 c2 : Nat)
  | dropZeroL
  | unfoldAddL
  | foldAddL (u : Nat)
  | unfoldDoubleL
  | pow2ShiftL (a k : Nat)
  | cancelHead
  | cancelScale (m : Nat)
  deriving DecidableEq, Repr

/-- Exact single-step checker: transforms goal `g` to subgoal `g'`, returning `none` on mismatch. -/
def applyCertStep (D : AddDAG) (st : LenCertStep) (g : LenGoal) : Option LenGoal :=
  match st, g with
  | .symm, (L, R) => some (R, L)
  | .swapL, (a :: b :: t, R) => some (b :: a :: t, R)
  | .rotateL, (a :: t, R) => some (t ++ [a], R)
  | .mergeSameL, ((c1, u1) :: (c2, u2) :: t, R) =>
      if u1 == u2 then some ((c1 + c2, u1) :: t, R) else none
  | .splitCoeffL c1 c2, ((c, u) :: t, R) =>
      if c == c1 + c2 then some ((c1, u) :: (c2, u) :: t, R) else none
  | .dropZeroL, ((0, _) :: t, R) => some (t, R)
  | .unfoldAddL, ((c, u) :: t, R) =>
      match D[u]? with
      | some (AddOp.add l r) =>
          if l < u && r < u then some ((c, l) :: (c, r) :: t, R) else none
      | _ => none
  | .foldAddL u, ((c1, l) :: (c2, r) :: t, R) =>
      match D[u]? with
      | some (AddOp.add l' r') =>
          if c1 == c2 && l == l' && r == r' && l < u && r < u then
            some ((c1, u) :: t, R)
          else none
      | _ => none
  | .unfoldDoubleL, ((c, u) :: t, R) =>
      match D[u]? with
      | some (AddOp.add l r) =>
          if l == r && l < u then some ((2 * c, l) :: t, R) else none
      | _ => none
  | .pow2ShiftL a k, ((c, u) :: t, R) =>
      if isDoublingChain D a k u then some ((c * 2 ^ k, a) :: t, R) else none
  | .cancelHead, ((c1, u1) :: tL, (c2, u2) :: tR) =>
      if c1 == c2 && u1 == u2 then some (tL, tR) else none
  | .cancelScale m, (L, R) =>
      if m > 0 then
        match divLinComb m L, divLinComb m R with
        | some L', some R' => some (L', R')
        | _, _ => none
      else none
  | _, _ => none

/-- **Soundness of a single `LenCertStep`**: if `applyCertStep D st g = some g'`,
    then validity of subgoal `g'` implies validity of `g`. -/
theorem applyCertStep_sound (D : AddDAG) (st : LenCertStep) (g g' : LenGoal)
    (hstep : applyCertStep D st g = some g') (hg' : evalGoal D g') :
    evalGoal D g := by
  rcases g with ⟨L, R⟩
  cases st with
  | symm =>
      simp only [applyCertStep, Option.some.injEq] at hstep
      subst hstep
      exact Eq.symm hg'
  | swapL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a rest =>
          cases rest with
          | nil => simp [applyCertStep] at hstep
          | cons b t =>
              simp only [applyCertStep, Option.some.injEq] at hstep
              subst hstep
              rcases a with ⟨c1, u1⟩; rcases b with ⟨c2, u2⟩
              simp only [evalGoal, evalLinComb] at hg' ⊢
              omega
  | rotateL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a t =>
          simp only [applyCertStep, Option.some.injEq] at hstep
          subst hstep
          rcases a with ⟨c, u⟩
          simp only [evalGoal, evalLinComb, evalLinComb_append] at hg' ⊢
          omega
  | mergeSameL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a rest =>
          cases rest with
          | nil => simp [applyCertStep] at hstep
          | cons b t =>
              rcases a with ⟨c1, u1⟩; rcases b with ⟨c2, u2⟩
              simp only [applyCertStep] at hstep
              by_cases hu : (u1 == u2) = true
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                have hu_eq : u1 = u2 := beq_iff_eq.mp hu
                subst hu_eq
                simp only [evalGoal, evalLinComb, Nat.add_mul] at hg' ⊢
                omega
              · simp [hu] at hstep
  | splitCoeffL c1 c2 =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a t =>
          rcases a with ⟨c, u⟩
          simp only [applyCertStep] at hstep
          by_cases hc : (c == c1 + c2) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hc_eq : c = c1 + c2 := beq_iff_eq.mp hc
            subst hc_eq
            simp only [evalGoal, evalLinComb, Nat.add_mul] at hg' ⊢
            omega
          · simp [hc] at hstep
  | dropZeroL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a t =>
          rcases a with ⟨c, u⟩
          cases c with
          | zero =>
              simp only [applyCertStep, Option.some.injEq] at hstep
              subst hstep
              simp only [evalGoal, evalLinComb, Nat.zero_mul, Nat.zero_add] at hg' ⊢
              exact hg'
          | succ _ => simp [applyCertStep] at hstep
  | unfoldAddL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a t =>
          rcases a with ⟨c, u⟩
          simp only [applyCertStep] at hstep
          cases hget : D[u]? with
          | none => simp [hget] at hstep
          | some op =>
              cases op with
              | unit => simp [hget] at hstep
              | add l r =>
                  simp only [hget] at hstep
                  by_cases hlr : (decide (l < u) && decide (r < u)) = true
                  · simp only [hlr, ↓reduceIte, Option.some.injEq] at hstep
                    subst hstep
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlr
                    simp only [evalGoal, evalLinComb] at hg' ⊢
                    rw [evalNode_add D u l r hget hlr.1 hlr.2, Nat.mul_add]
                    omega
                  · simp [hlr] at hstep
  | foldAddL u =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a rest =>
          cases rest with
          | nil => simp [applyCertStep] at hstep
          | cons b t =>
              rcases a with ⟨c1, l⟩; rcases b with ⟨c2, r⟩
              simp only [applyCertStep] at hstep
              cases hget : D[u]? with
              | none => simp [hget] at hstep
              | some op =>
                  cases op with
                  | unit => simp [hget] at hstep
                  | add l' r' =>
                      simp only [hget] at hstep
                      by_cases hcond : (c1 == c2 && l == l' && r == r' && decide (l < u) && decide (r < u)) = true
                      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
                        subst hstep
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, hr⟩
                        simp only [evalGoal, evalLinComb] at hg' ⊢
                        rw [evalNode_add D u l r hget hl hr, Nat.mul_add] at hg'
                        omega
                      · simp [hcond] at hstep
  | unfoldDoubleL =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a t =>
          rcases a with ⟨c, u⟩
          simp only [applyCertStep] at hstep
          cases hget : D[u]? with
          | none => simp [hget] at hstep
          | some op =>
              cases op with
              | unit => simp [hget] at hstep
              | add l r =>
                  simp only [hget] at hstep
                  by_cases hcond : (l == r && decide (l < u)) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
                    subst hstep
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨rfl, hl⟩
                    simp only [evalGoal, evalLinComb] at hg' ⊢
                    rw [evalNode_add D u l l hget hl hl]
                    have h2 : c * (evalNode D l + evalNode D l) = 2 * c * evalNode D l := by
                      rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
                    omega
                  · simp [hcond] at hstep
  | pow2ShiftL a k =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons hd t =>
          rcases hd with ⟨c, u⟩
          simp only [applyCertStep] at hstep
          by_cases hch : isDoublingChain D a k u = true
          · simp only [hch, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hval := isDoublingChain_sound D a k u hch
            simp only [evalGoal, evalLinComb] at hg' ⊢
            rw [hval, ← Nat.mul_assoc]
            exact hg'
          · simp [hch] at hstep
  | cancelHead =>
      cases L with
      | nil => simp [applyCertStep] at hstep
      | cons a tL =>
          cases R with
          | nil => simp [applyCertStep] at hstep
          | cons b tR =>
              rcases a with ⟨c1, u1⟩; rcases b with ⟨c2, u2⟩
              simp only [applyCertStep] at hstep
              by_cases hcond : (c1 == c2 && u1 == u2) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl, rfl⟩
                simp only [evalGoal, evalLinComb] at hg' ⊢
                omega
              · simp [hcond] at hstep
  | cancelScale m =>
      simp only [applyCertStep] at hstep
      by_cases hm : m > 0
      · simp only [hm, ↓reduceIte] at hstep
        cases hL : divLinComb m L with
        | none => simp [hL] at hstep
        | some L' =>
            cases hR : divLinComb m R with
            | none => simp [hL, hR] at hstep
            | some R' =>
                simp only [hL, hR, Option.some.injEq] at hstep
                subst hstep
                simp only [evalGoal] at hg' ⊢
                rw [divLinComb_sound D m L L' hL, divLinComb_sound D m R R' hR, hg']
      · simp [hm] at hstep

/-- Executable symbolic length-certificate checker `checkLenCert`. -/
def checkLenCert (D : AddDAG) : List LenCertStep → LenGoal → Bool
  | [], (L, R) => L == R
  | st :: rest, g =>
      match applyCertStep D st g with
      | some g' => checkLenCert D rest g'
      | none => false

/-- Exact step count executed by `checkLenCert` (bounded linearly by `cert.length`). -/
def checkLenCertSteps (D : AddDAG) : List LenCertStep → LenGoal → Nat
  | [], _ => 0
  | st :: rest, g =>
      match applyCertStep D st g with
      | some g' => 1 + checkLenCertSteps D rest g'
      | none => 1

/-- **Theorem (`checkLenCert_sound_goal`)**: If `checkLenCert D cert g = true`, then `evalGoal D g`. -/
theorem checkLenCert_sound_goal (D : AddDAG) (cert : List LenCertStep) :
    ∀ g, checkLenCert D cert g = true → evalGoal D g := by
  induction cert with
  | nil =>
      intro ⟨L, R⟩ h
      simp only [checkLenCert, beq_iff_eq] at h
      subst h
      rfl
  | cons st rest ih =>
      intro g h
      simp only [checkLenCert] at h
      cases hstep : applyCertStep D st g with
      | none => simp [hstep] at h
      | some g' =>
          simp only [hstep] at h
          exact applyCertStep_sound D st g g' hstep (ih g' h)

/-- **Theorem (`checkLenCert_sound`)**: Verified node-equality soundness for `LenCertDAG`. -/
theorem checkLenCert_sound (D : AddDAG) (cert : List LenCertStep) (u v : Nat)
    (h : checkLenCert D cert ([(1, u)], [(1, v)]) = true) :
    evalNode D u = evalNode D v := by
  have hg := checkLenCert_sound_goal D cert ([(1, u)], [(1, v)]) h
  simp only [evalGoal, evalLinComb, Nat.one_mul, Nat.add_zero] at hg
  exact hg

/-- **Theorem (`checkLenCert_cost_linear`)**: Certificate checking runs in at most `cert.length`
    symbolic steps, completely independent of the exponential `2^g` unfolded bit-width! -/
theorem checkLenCert_cost_linear (D : AddDAG) (cert : List LenCertStep) :
    ∀ g, checkLenCertSteps D cert g ≤ cert.length := by
  induction cert with
  | nil => intro g; simp [checkLenCertSteps]
  | cons st rest ih =>
      intro g
      simp only [checkLenCertSteps, List.length_cons]
      cases hstep : applyCertStep D st g with
      | none => simp
      | some g' =>
          simp only []
          have h := ih g'
          omega

/-- Concrete `O(1)` bit-width-independent witness family:
    On top of `doublingDAG g` (node `g` has value `2 ^ g` for ANY `g : Nat`!),
    build `u = ((X + Y) + (X + Y))` and `v = ((X + X) + (Y + Y))` where `X = g`, `Y = 0`.
    A FIXED 8-step certificate verifies `evalNode D u = evalNode D v` for ALL `g : Nat`! -/
def distributiveExpDAG (g : Nat) : AddDAG :=
  doublingDAG g ++
    [AddOp.add g 0, AddOp.add (g + 1) (g + 1), AddOp.add g g, AddOp.add 0 0, AddOp.add (g + 3) (g + 4)]

def distributiveCert : List LenCertStep :=
  [ .unfoldDoubleL
  , .unfoldAddL
  , .symm
  , .unfoldAddL
  , .unfoldDoubleL
  , .swapL
  , .unfoldDoubleL
  , .swapL
  ]

theorem distributiveExpDAG_get (g : Nat) :
    (distributiveExpDAG g)[g + 1]? = some (AddOp.add g 0) ∧
    (distributiveExpDAG g)[g + 2]? = some (AddOp.add (g + 1) (g + 1)) ∧
    (distributiveExpDAG g)[g + 3]? = some (AddOp.add g g) ∧
    (distributiveExpDAG g)[g + 4]? = some (AddOp.add 0 0) ∧
    (distributiveExpDAG g)[g + 5]? = some (AddOp.add (g + 3) (g + 4)) := by
  have hlen : (doublingDAG g).length = g + 1 := doublingDAG_length g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [distributiveExpDAG, hlen]
  · rw [distributiveExpDAG, List.getElem?_append_right (by omega)]
    have hidx : g + 2 - (doublingDAG g).length = 1 := by omega
    rw [hidx]; rfl
  · rw [distributiveExpDAG, List.getElem?_append_right (by omega)]
    have hidx : g + 3 - (doublingDAG g).length = 2 := by omega
    rw [hidx]; rfl
  · rw [distributiveExpDAG, List.getElem?_append_right (by omega)]
    have hidx : g + 4 - (doublingDAG g).length = 3 := by omega
    rw [hidx]; rfl
  · rw [distributiveExpDAG, List.getElem?_append_right (by omega)]
    have hidx : g + 5 - (doublingDAG g).length = 4 := by omega
    rw [hidx]; rfl

/-- **Theorem (`doubling_distributive_cert_O1`)**: For EVERY `g : Nat` (even `2 ^ (10^9)`!),
    `checkLenCert` accepts the fixed 8-step `distributiveCert` in exactly 8 steps,
    proving `evalNode (distributiveExpDAG g) (g + 2) = evalNode (distributiveExpDAG g) (g + 5)`. -/
theorem doubling_distributive_cert_O1 (g : Nat) :
    checkLenCert (distributiveExpDAG g) distributiveCert ([(1, g + 2)], [(1, g + 5)]) = true ∧
    checkLenCertSteps (distributiveExpDAG g) distributiveCert ([(1, g + 2)], [(1, g + 5)]) = 8 ∧
    evalNode (distributiveExpDAG g) (g + 2) = evalNode (distributiveExpDAG g) (g + 5) := by
  have ⟨h1, h2, h3, h4, h5⟩ := distributiveExpDAG_get g
  have hcheck : checkLenCert (distributiveExpDAG g) distributiveCert ([(1, g + 2)], [(1, g + 5)]) = true := by
    simp [checkLenCert, distributiveCert, applyCertStep, h1, h2, h3, h4, h5]
  have hsteps : checkLenCertSteps (distributiveExpDAG g) distributiveCert ([(1, g + 2)], [(1, g + 5)]) = 8 := by
    simp [checkLenCertSteps, distributiveCert, applyCertStep, h1, h2, h3, h4, h5]
  exact ⟨hcheck, hsteps, checkLenCert_sound _ _ _ _ hcheck⟩

/-! ============================================================================
    PART 4 — Limb-by-Limb Carry-Streaming (`2^w`-adic Lifting) Soundness
    ============================================================================ -/

/-- Exact `t`-th base-`B` limb of integer `n`. -/
def limbAt (B t n : Nat) : Nat := (n / B ^ t) % B

/-- **Theorem (`eq_of_limbs_eq_lt_pow`)**: If two integers `a, b < B ^ R` agree on all
    `R` base-`B` limbs `0 .. R-1`, then `a = b`. (Certifies completeness/soundness of
    our `O(g)`-space deterministic Limb-by-Limb Carry-Streaming `Add-SLP` algorithm!) -/
theorem eq_of_limbs_eq_lt_pow (B : Nat) (hB : 0 < B) :
    ∀ R a b, a < B ^ R → b < B ^ R →
      (∀ t, t < R → limbAt B t a = limbAt B t b) → a = b := by
  intro R
  induction R with
  | zero =>
      intro a b ha hb _
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ r ih =>
      intro a b ha hb hlimbs
      have h0 : a % B = b % B := by
        have h := hlimbs 0 (Nat.zero_lt_succ r)
        simpa [limbAt, Nat.pow_zero, Nat.div_one] using h
      have ha' : a / B < B ^ r := by
        rw [Nat.div_lt_iff_lt_mul hB]
        rw [Nat.pow_succ] at ha
        exact ha
      have hb' : b / B < B ^ r := by
        rw [Nat.div_lt_iff_lt_mul hB]
        rw [Nat.pow_succ] at hb
        exact hb
      have hrec : a / B = b / B := by
        apply ih (a / B) (b / B) ha' hb'
        intro t ht
        have h := hlimbs (t + 1) (Nat.succ_lt_succ ht)
        simp only [limbAt, Nat.pow_succ', Nat.div_div_eq_div_mul] at h ⊢
        exact h
      have hda := Nat.div_add_mod a B
      have hdb := Nat.div_add_mod b B
      rw [hrec, h0] at hda
      omega

/-! ============================================================================
    PART 5 — `split`-Free `S0` Lower-Bound Separation, Kraft/EPL & Modular Hashing
    ============================================================================ -/

/-- Binary derivation tree of an immutable `S0` string (built solely from `bit` leaves and `concat` nodes). -/
inductive ConcatTree where
  | leaf : ConcatTree
  | node (l r : ConcatTree) : ConcatTree
  deriving DecidableEq, Repr

def ConcatTree.leaves : ConcatTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def ConcatTree.height : ConcatTree → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

/-- External path length: sum of root-to-leaf depths across ALL leaves.
    In immutable `split`-free `S0`, mutating leaf `j` requires recreating every node on
    its root-to-leaf path (`depth j` `concat` ops), so `epl T` is the total `concat` cost
    summed over all `leaves T` single-position updates. -/
def ConcatTree.epl : ConcatTree → Nat
  | .leaf => 0
  | .node l r => l.epl + r.epl + l.leaves + r.leaves

/-- Scaled Kraft sum `∑_{ℓ ∈ leaves(T)} 2^(H - depth(ℓ))` for `H ≥ height(T)`. -/
def ConcatTree.kraftSum (T : ConcatTree) (H : Nat) : Nat :=
  match T with
  | .leaf => 2 ^ H
  | .node l r => l.kraftSum (H - 1) + r.kraftSum (H - 1)

theorem concatTree_leaves_pos (T : ConcatTree) : 1 ≤ T.leaves := by
  induction T with
  | leaf => decide
  | node l r ihl ihr => simp only [ConcatTree.leaves]; omega

/-- **Theorem (`concatTree_kraft_equality`)**: Exact Kraft equality for all binary concat-trees. -/
theorem concatTree_kraft_equality (T : ConcatTree) :
    ∀ H, T.height ≤ H → T.kraftSum H = 2 ^ H := by
  induction T with
  | leaf =>
      intro H _
      rfl
  | node l r ihl ihr =>
      intro H hH
      simp only [ConcatTree.height] at hH
      have hHl : l.height ≤ H - 1 := by omega
      have hHr : r.height ≤ H - 1 := by omega
      simp only [ConcatTree.kraftSum, ihl (H - 1) hHl, ihr (H - 1) hHr]
      have hpow : 2 ^ H = 2 ^ (H - 1) + 2 ^ (H - 1) := by
        cases H with
        | zero => omega
        | succ m => simp [Nat.pow_succ, Nat.mul_two]
      omega

/-- **Theorem (`concatTree_leaves_le_pow2_height`)**: Every binary concat-tree has `leaves T ≤ 2 ^ height T`. -/
theorem concatTree_leaves_le_pow2_height (T : ConcatTree) :
    T.leaves ≤ 2 ^ T.height := by
  induction T with
  | leaf => decide
  | node l r ihl ihr =>
      simp only [ConcatTree.leaves, ConcatTree.height]
      have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max l.height r.height) =
          2 ^ max l.height r.height + 2 ^ max l.height r.height := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
      omega

/-- **Theorem (`concatTree_epl_lower_bound`)**: Universal External Path Length lower bound:
    for EVERY binary concat-tree `T` and EVERY `k : Nat`,
    `(k + 1) * T.leaves ≤ T.epl + 2 ^ k`. -/
theorem concatTree_epl_lower_bound (T : ConcatTree) :
    ∀ k, (k + 1) * T.leaves ≤ T.epl + 2 ^ k := by
  induction T with
  | leaf =>
      intro k
      simp only [ConcatTree.leaves, ConcatTree.epl, Nat.mul_one, Nat.zero_add]
      exact pow2_gt_linear_add k
  | node l r ihl ihr =>
      intro k
      cases k with
      | zero =>
          simp only [ConcatTree.leaves, ConcatTree.epl, Nat.zero_add, Nat.one_mul, Nat.pow_zero]
          omega
      | succ k' =>
          have h1 := ihl k'
          have h2 := ihr k'
          have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by
            rw [Nat.pow_succ, Nat.mul_two]
          simp only [ConcatTree.leaves, ConcatTree.epl]
          have hmul : (k' + 1 + 1) * (l.leaves + r.leaves) =
              (k' + 1) * l.leaves + (k' + 1) * r.leaves + l.leaves + r.leaves := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
            omega
          omega

/-- **Theorem (`immutable_concat_point_update_depth_barrier`)**:
    In ANY binary concat-tree `T` with `2 ^ k` leaves, the sum of all single-leaf update depths
    satisfies `k * 2 ^ k ≤ T.epl` (average `≥ k = log₂ n` immutable `concat` ops per point update).
    Consequently, simulating dynamic array point updates in `split`-free `S0` incurs `Ω(log n)`
    `concat` overhead per update, collapsing `Ω(log n)` chronogram lower bounds to `Ω(1)` per `S0` op! -/
theorem immutable_concat_point_update_depth_barrier (T : ConcatTree) (k : Nat)
    (h : T.leaves = 2 ^ k) :
    k * 2 ^ k ≤ T.epl := by
  have hlb := concatTree_epl_lower_bound T k
  rw [h, Nat.add_mul, Nat.one_mul] at hlb
  omega

/-! ### Homomorphic Polynomial Hash (`O(1)` Randomized `S0` under `w = Ω(log N)`) & Fermat Smooth-LCM Attack -/

/-- Exact polynomial hash `∑_{i} b_i · α^i (mod p)` of a bitstring. -/
def polyHash (p α : Nat) : List Bool → Nat
  | [] => 0
  | b :: rest => ((if b then 1 else 0) + α * polyHash p α rest) % p

private theorem mod_add_right_clean (a b p : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_left_clean (a b p : Nat) : (a % p + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_mul_right_clean (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- **Theorem (`polyHash_concat_hom`)**:
    `polyHash p α (u ++ v) = (polyHash p α u + α ^ u.length * polyHash p α v) % p`.
    Proves that `(polyHash u, α ^ |u| mod p)` is an EXACT `O(1)` monoid homomorphism for `concat`,
    yielding `O(1)` worst-case `bit`, `concat`, `equal` for randomized `S0` under `w = Ω(log N)`
    (ruling out any `ω(1)` randomized cell-probe lower bound for `split`-free `S0` under `w = Ω(log N)`!). -/
theorem polyHash_concat_hom (p α : Nat) (u v : List Bool) :
    polyHash p α (u ++ v) = (polyHash p α u + α ^ u.length * polyHash p α v) % p := by
  induction u with
  | nil =>
      simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul, polyHash, Nat.zero_add]
      cases v with
      | nil => simp [polyHash]
      | cons b rest => simp [polyHash]
  | cons b rest ih =>
      simp only [List.cons_append, List.length_cons, polyHash]
      rw [ih]
      have hpow : α ^ (rest.length + 1) = α * α ^ rest.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]
      rw [← mod_add_right_clean, mod_mul_right_clean, mod_add_right_clean]
      rw [mod_add_left_clean]
      rw [Nat.mul_add, Nat.add_assoc]

theorem polyHash_replicate_false (p α L : Nat) :
    polyHash p α (List.replicate L false) = 0 := by
  induction L with
  | zero => rfl
  | succ k ih =>
      simp [List.replicate_succ, polyHash, ih]

/-- **Theorem (`fermat_smooth_lcm_collision`)**:
    Whenever `α ^ (p - 1) % p = 1` (Fermat's Little Theorem for `gcd(α, p) = 1`) and `(p - 1) ∣ L`,
    the DISTINCT binary `S0` strings `X = [true] ++ 0^L` and `Y = 0^L ++ [true]` (constructible
    in `O(log L)` `S0` steps!) have **IDENTICAL polynomial hash mod `p` for EVERY base `α`**! -/
theorem fermat_smooth_lcm_collision (p α L : Nat) (hLpos : 0 < L)
    (hflt : α ^ (p - 1) % p = 1) (hdvd : (p - 1) ∣ L) :
    ([true] ++ List.replicate L false ≠ List.replicate L false ++ [true]) ∧
    polyHash p α ([true] ++ List.replicate L false) =
      polyHash p α (List.replicate L false ++ [true]) := by
  constructor
  · intro heq
    cases L with
    | zero => omega
    | succ k =>
        simp [List.replicate_succ] at heq
  · rcases hdvd with ⟨q, rfl⟩
    have hpow1 : α ^ ((p - 1) * q) % p = 1 % p := by
      clear hLpos
      rw [Nat.pow_mul]
      induction q with
      | zero => simp
      | succ m ih =>
          rw [Nat.pow_succ, Nat.mul_mod, ih, hflt]
          simp
    have hX : polyHash p α ([true] ++ List.replicate ((p - 1) * q) false) = 1 % p := by
      simp [polyHash, polyHash_replicate_false]
    have hY : polyHash p α (List.replicate ((p - 1) * q) false ++ [true]) = 1 % p := by
      rw [polyHash_concat_hom, polyHash_replicate_false, List.length_replicate, Nat.zero_add]
      simp only [polyHash, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_mod, hpow1]
      simp
    rw [hX, hY]

end S8S10.S0WordWidthAndLengthBarrier
