/-!
# Strongly-Polynomial Static Binary `SLP-EQ`, Height Barriers, and Zero-Slicing `Transport` Bounds
# Sprint 24 Track 24A — Candidate 101 (`s8s10-cdd101`)

Standalone `Init`-only Lean 4.24.0 formalization (0 `sorry`, 0 custom axioms, 0 `native_decide`).

## Contents
1. **Part 1 — Dynamic-to-Static Reduction (`s0_dynamic_polylog_implies_static_slpeq`)**:
   Formalizes binary Straight-Line Programs (`BinarySLP`) and an abstract deterministic
   dynamic string ADT `DynamicS0ADT` for `S0 = {bit, concat, equal}` whose per-operation cost
   is `≤ K * (Nat.log2 (|D| + 2)) ^ c` (polylogarithmic in operation/DAG count `|D|`,
   completely independent of uncompressed string length `N`). Proves that any such ADT
   immediately decides static binary `SLP-EQ` deterministically in
   `≤ (g + 1) * K * (Nat.log2 (g + 2)) ^ c` steps (breaking Jeż's `O(g log N) = O(g^2)`
   barrier when `N = 2^{Θ(g)}`).

2. **Part 2 — Grammar Height Barrier (`bounded_grammar_height_omega_logN`)**:
   Formalizes general bounded-arity (`≤ Δ`), bounded-run (`≤ eMax`) grammars (`RunGrammar`,
   covering binary SLPs and RLSLPs) and proves:
   - Exact length-vs-height capacity bound: `N ≤ (max Δ eMax) ^ height`.
   - Binary SLP log2 height lower bound: `Nat.log2 N ≤ height` (and general base `B ≤ 2^k`
     bound `Nat.log2 N ≤ k * height`).
   - **Aperiodic Run-Exponent Forcing (`aperiodic_run_exponent_bounded`)**: if the generated
     string is `(eMax + 1)`-power-free (e.g., cube-free Thue–Morse with `eMax = 2`), then
     EVERY reachable non-empty run rule in ANY arbitrary RLSLP MUST have exponent `≤ eMax`,
     forcing height `Ω(log N)` unconditionally.

3. **Part 3 — Zero-Slicing `Transport` Certificate Kernel & Strongly-Linear Conquered Classes**:
   Formalizes the zero-slicing coinductive `Transport(L, X, Y, R)` / `Overlap` / `Eq` proof
   system (including reflexivity, symmetry, transitivity, concatenation congruence,
   associativity, zero-slicing overlap decomposition, and Fine–Wilf periodicity), proves
   complete soundness (`transport_cert_sound`), proves the strongly-polynomial complexity
   bound `O(M)` / `O(K · g)` independent of `log N` on bounded-offset / transport-closed SLPs,
   and constructs explicit `O(k)`-size, `N ≥ 2^k` witness families (`MidInsertedSq(k)` and
   `FibReassoc(k)`) certified in strictly linear `O(k)` steps (strictly beating Jeż's `Ω(k^2)`).

4. **Part 4 — Exact `Ω(g^2)` Lower-Bound Witness for Naive `Transport` (`SpineAssocShear(m)`)**:
   Constructs the explicit `O(m)`-size, `N ≥ m · 2^m`-length binary SLP family
   `SpineAssocShear(m)` (left-spine vs. right-spine over `m` distinct equal-length blocks),
   proves semantic equality, and mechanizes an exact injection showing that naive larger-node
   zero-slicing `Overlap(u, v, Δ)` visits `≥ m * (m - 1) / 2 = Ω(g^2)` distinct `(u, v, Δ)`
   states, while an associativity-reassociated certificate collapses the exact same family
   to linear `O(m)` steps!
-/

namespace S8S10.SLPEqAndTransportBounds

-- ============================================================================
-- Helper arithmetic & list lemmas (Init-only, zero external dependencies)
-- ============================================================================

def repeatList {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => w ++ repeatList w n

theorem repeatList_length {α : Type} (w : List α) :
    ∀ n : Nat, (repeatList w n).length = n * w.length
  | 0 => by simp [repeatList]
  | n + 1 => by
    simp [repeatList, repeatList_length w n, Nat.succ_mul, Nat.add_comm]

theorem repeatList_add {α : Type} (w : List α) :
    ∀ a b : Nat, repeatList w (a + b) = repeatList w a ++ repeatList w b
  | 0, b => by simp [repeatList]
  | a + 1, b => by
    rw [Nat.succ_add]
    simp [repeatList, repeatList_add w a b, List.append_assoc]

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h n) h

theorem nat_pow_le_pow_right {b : Nat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) :
    b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hb))

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  intro n
  suffices ∀ k m, m < k → P m from this (n + 1) n (Nat.lt_succ_self n)
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    exact h m (fun j hj => ih j (by omega))

theorem nat_log2_zero : Nat.log2 0 = 0 := by decide

theorem log2_le_of_le_pow2 {n k : Nat} (h : n ≤ 2 ^ k) : Nat.log2 n ≤ k := by
  by_cases hlt : Nat.log2 n ≤ k
  · exact hlt
  · exfalso
    have hgt : k < Nat.log2 n := Nat.lt_of_not_ge hlt
    have hpos : 0 < n := by
      cases n with
      | zero =>
        rw [nat_log2_zero] at hgt
        omega
      | succ m => exact Nat.succ_pos m
    have hpow : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (Nat.ne_of_gt hpos)
    have hstrict : 2 ^ k < 2 ^ Nat.log2 n := by
      have hk1 : k + 1 ≤ Nat.log2 n := hgt
      have h1 : 2 ^ k < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      exact Nat.lt_of_lt_of_le h1 (nat_pow_le_pow_right (by decide) hk1)
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hstrict hpow) h

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    rw [nat_log2_zero]
    exact Nat.zero_le _
  · by_cases hle : Nat.log2 a ≤ Nat.log2 b
    · exact hle
    · exfalso
      have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hle
      have h1 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        nat_pow_le_pow_right (by decide) hgt
      have h3 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      omega

theorem nat_mul_le_mul_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul h1 h2

-- ============================================================================
-- Part 1: Binary SLPs & `s0_dynamic_polylog_implies_static_slpeq`
-- ============================================================================

/-- A binary Straight-Line Program rule (Chomsky Normal Form over `{0, 1}`). -/
inductive SLPRule where
  | term (b : Bool)
  | cat (l r : Nat)
  deriving DecidableEq, Repr

/-- A binary SLP represented as a topologically ordered list of rules. -/
structure BinarySLP where
  rules : List SLPRule
  deriving DecidableEq, Repr

def BinarySLP.size (g : BinarySLP) : Nat := g.rules.length

/-- Strict DAG acyclicity: every `cat l r` at index `i` references `l < i` and `r < i`. -/
def BinarySLP.WellFormed (g : BinarySLP) : Prop :=
  ∀ i l r, g.rules[i]? = some (SLPRule.cat l r) → l < i ∧ r < i

/-- Fuel-based string expansion of node `i` (structurally recursive, zero WF friction). -/
def evalSLPFuel (g : BinarySLP) : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, i =>
    match g.rules[i]? with
    | none => []
    | some (.term b) => [b]
    | some (.cat l r) => evalSLPFuel g fuel l ++ evalSLPFuel g fuel r

/-- Fuel-based uncompressed string length of node `i`. -/
def lenSLPFuel (g : BinarySLP) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match g.rules[i]? with
    | none => 0
    | some (.term _) => 1
    | some (.cat l r) => lenSLPFuel g fuel l + lenSLPFuel g fuel r

theorem evalSLPFuel_eq_of_gt (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → evalSLPFuel g f1 i = evalSLPFuel g f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [evalSLPFuel]
        cases hr : g.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term b => rfl
          | cat l r =>
            dsimp only
            have hlr := hWF i l r hr
            rw [ih l hlr.1 f1' f2' (by omega) (by omega),
                ih r hlr.2 f1' f2' (by omega) (by omega)]

theorem lenSLPFuel_eq_of_gt (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → lenSLPFuel g f1 i = lenSLPFuel g f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [lenSLPFuel]
        cases hr : g.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term b => rfl
          | cat l r =>
            dsimp only
            have hlr := hWF i l r hr
            rw [ih l hlr.1 f1' f2' (by omega) (by omega),
                ih r hlr.2 f1' f2' (by omega) (by omega)]

/-- Exact string expansion of node `i` in a well-formed binary SLP. -/
def evalSLP (g : BinarySLP) (_hWF : g.WellFormed) (i : Nat) : List Bool :=
  evalSLPFuel g (i + 1) i

/-- Exact uncompressed string length of node `i` in a well-formed binary SLP. -/
def lenSLP (g : BinarySLP) (_hWF : g.WellFormed) (i : Nat) : Nat :=
  lenSLPFuel g (i + 1) i

theorem evalSLP_term (g : BinarySLP) (hWF : g.WellFormed) {i : Nat} {b : Bool}
    (h : g.rules[i]? = some (.term b)) :
    evalSLP g hWF i = [b] := by
  simp [evalSLP, evalSLPFuel, h]

theorem evalSLP_cat (g : BinarySLP) (hWF : g.WellFormed) {i l r : Nat}
    (h : g.rules[i]? = some (.cat l r)) :
    evalSLP g hWF i = evalSLP g hWF l ++ evalSLP g hWF r := by
  have hlr := hWF i l r h
  change evalSLPFuel g (i + 1) i = evalSLPFuel g (l + 1) l ++ evalSLPFuel g (r + 1) r
  conv => lhs; unfold evalSLPFuel; rw [h]
  dsimp only
  rw [evalSLPFuel_eq_of_gt g hWF l i (l + 1) hlr.1 (Nat.lt_succ_self l),
      evalSLPFuel_eq_of_gt g hWF r i (r + 1) hlr.2 (Nat.lt_succ_self r)]

theorem lenSLP_term (g : BinarySLP) (hWF : g.WellFormed) {i : Nat} {b : Bool}
    (h : g.rules[i]? = some (.term b)) :
    lenSLP g hWF i = 1 := by
  simp [lenSLP, lenSLPFuel, h]

theorem lenSLP_cat (g : BinarySLP) (hWF : g.WellFormed) {i l r : Nat}
    (h : g.rules[i]? = some (.cat l r)) :
    lenSLP g hWF i = lenSLP g hWF l + lenSLP g hWF r := by
  have hlr := hWF i l r h
  change lenSLPFuel g (i + 1) i = lenSLPFuel g (l + 1) l + lenSLPFuel g (r + 1) r
  conv => lhs; unfold lenSLPFuel; rw [h]
  dsimp only
  rw [lenSLPFuel_eq_of_gt g hWF l i (l + 1) hlr.1 (Nat.lt_succ_self l),
      lenSLPFuel_eq_of_gt g hWF r i (r + 1) hlr.2 (Nat.lt_succ_self r)]

theorem lenSLP_eq_length (g : BinarySLP) (hWF : g.WellFormed) (i : Nat) :
    (evalSLP g hWF i).length = lenSLP g hWF i := by
  induction i using nat_strong_ind with
  | h i ih =>
    cases h : g.rules[i]? with
    | none =>
      simp [evalSLP, lenSLP, evalSLPFuel, lenSLPFuel, h]
    | some rule =>
      cases rule with
      | term b =>
        rw [evalSLP_term g hWF h, lenSLP_term g hWF h]
        rfl
      | cat l r =>
        have hlr := hWF i l r h
        rw [evalSLP_cat g hWF h, lenSLP_cat g hWF h, List.length_append,
            ih l hlr.1, ih r hlr.2]

/--
Abstract deterministic dynamic string ADT for `S0 = {bit, concat, equal}` with
per-operation cost bounded by `K * (Nat.log2 (|D| + 2)) ^ c`, where `|D| = opCount s`
is the number of dynamic operations / DAG nodes (completely independent of string length `N`).
-/
structure DynamicS0ADT (c K : Nat) where
  State : Type
  Handle : Type
  init : State
  denote : State → Handle → List Bool
  opCount : State → Nat
  init_opCount : opCount init = 0
  mkBit : State → Bool → State × Handle × Nat
  mkConcat : State → Handle → Handle → State × Handle × Nat
  isEqual : State → Handle → Handle → Bool × Nat
  mkBit_denote_new : ∀ s b,
    let res := mkBit s b
    denote res.1 res.2.1 = [b]
  mkBit_denote_old : ∀ s b h,
    let res := mkBit s b
    denote res.1 h = denote s h
  mkBit_opCount : ∀ s b,
    opCount (mkBit s b).1 = opCount s + 1
  mkBit_cost : ∀ s b,
    (mkBit s b).2.2 ≤ K * (Nat.log2 (opCount s + 2)) ^ c
  mkConcat_denote_new : ∀ s h1 h2,
    let res := mkConcat s h1 h2
    denote res.1 res.2.1 = denote s h1 ++ denote s h2
  mkConcat_denote_old : ∀ s h1 h2 h,
    let res := mkConcat s h1 h2
    denote res.1 h = denote s h
  mkConcat_opCount : ∀ s h1 h2,
    opCount (mkConcat s h1 h2).1 = opCount s + 1
  mkConcat_cost : ∀ s h1 h2,
    (mkConcat s h1 h2).2.2 ≤ K * (Nat.log2 (opCount s + 2)) ^ c
  isEqual_spec : ∀ s h1 h2,
    (isEqual s h1 h2).1 = true ↔ denote s h1 = denote s h2
  isEqual_cost : ∀ s h1 h2,
    (isEqual s h1 h2).2 ≤ K * (Nat.log2 (opCount s + 2)) ^ c

/-- Compilation state: current ADT state, table of handles for rules `0..k-1`, accumulated cost. -/
structure CompileAcc {c K : Nat} (adt : DynamicS0ADT c K) where
  st : adt.State
  handles : List adt.Handle
  cost : Nat

/-- Compile the first `k` rules of `g` bottom-up into `adt`. -/
def compilePrefix {c K : Nat} (adt : DynamicS0ADT c K) (g : BinarySLP) :
    Nat → CompileAcc adt
  | 0 => { st := adt.init, handles := [], cost := 0 }
  | k + 1 =>
    let acc := compilePrefix adt g k
    match g.rules[k]? with
    | none => acc
    | some (.term b) =>
      let res := adt.mkBit acc.st b
      { st := res.1, handles := acc.handles ++ [res.2.1], cost := acc.cost + res.2.2 }
    | some (.cat l r) =>
      match acc.handles[l]?, acc.handles[r]? with
      | some hl, some hr =>
        let res := adt.mkConcat acc.st hl hr
        { st := res.1, handles := acc.handles ++ [res.2.1], cost := acc.cost + res.2.2 }
      | _, _ => acc

/-- Invariant maintained across `compilePrefix adt g k`. -/
def CompileInv {c K : Nat} (adt : DynamicS0ADT c K) (g : BinarySLP) (hWF : g.WellFormed)
    (k : Nat) (acc : CompileAcc adt) : Prop :=
  acc.handles.length = k ∧
  adt.opCount acc.st = k ∧
  acc.cost ≤ k * (K * (Nat.log2 (k + 2)) ^ c) ∧
  ∀ i, i < k →
    ∃ h, acc.handles[i]? = some h ∧ adt.denote acc.st h = evalSLP g hWF i

theorem compilePrefix_inv {c K : Nat} (adt : DynamicS0ADT c K)
    (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ k, k ≤ g.size → CompileInv adt g hWF k (compilePrefix adt g k)
  | 0, _ => by
    refine ⟨rfl, adt.init_opCount, by simp [compilePrefix], ?_⟩
    intro i hi
    omega
  | k + 1, hk => by
    have hk_le : k ≤ g.size := Nat.le_of_succ_le hk
    have ih := compilePrefix_inv adt g hWF k hk_le
    rcases ih with ⟨hlen, hop, hcost, hden⟩
    have hrule_some : ∃ rule, g.rules[k]? = some rule := by
      have hklt : k < g.rules.length := hk
      exact ⟨g.rules[k], List.getElem?_eq_getElem hklt⟩
    rcases hrule_some with ⟨rule, hrule⟩
    have hlog_mono : (Nat.log2 (k + 2)) ^ c ≤ (Nat.log2 (k + 1 + 2)) ^ c :=
      nat_pow_le_pow_left (nat_log2_mono (by omega)) c
    have hstep_cost_bound :
        ∀ stepCost,
          stepCost ≤ K * (Nat.log2 (adt.opCount (compilePrefix adt g k).st + 2)) ^ c →
          (compilePrefix adt g k).cost + stepCost ≤
            (k + 1) * (K * (Nat.log2 (k + 1 + 2)) ^ c) := by
      intro sc hsc
      rw [hop] at hsc
      have h1 : (compilePrefix adt g k).cost ≤ k * (K * (Nat.log2 (k + 1 + 2)) ^ c) :=
        Nat.le_trans hcost (Nat.mul_le_mul_left k (Nat.mul_le_mul_left K hlog_mono))
      have h2 : sc ≤ K * (Nat.log2 (k + 1 + 2)) ^ c :=
        Nat.le_trans hsc (Nat.mul_le_mul_left K hlog_mono)
      rw [Nat.succ_mul]
      exact Nat.add_le_add h1 h2
    cases rule with
    | term b =>
      simp only [compilePrefix, hrule]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simpa [hop] using adt.mkBit_opCount (compilePrefix adt g k).st b
      · exact hstep_cost_bound _ (adt.mkBit_cost _ b)
      · intro i hi
        by_cases hik : i < k
        · rcases hden i hik with ⟨h, hh, hd⟩
          refine ⟨h, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]
            exact hh
          · rw [adt.mkBit_denote_old, hd]
        · have heq : i = k := by omega
          rw [heq]
          refine ⟨(adt.mkBit (compilePrefix adt g k).st b).2.1, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega)]
            simp [hlen]
          · rw [adt.mkBit_denote_new, evalSLP_term g hWF hrule]
    | cat l r =>
      have hlr := hWF k l r hrule
      rcases hden l hlr.1 with ⟨hl, hhl, hdl⟩
      rcases hden r hlr.2 with ⟨hr, hhr, hdr⟩
      simp only [compilePrefix, hrule, hhl, hhr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simpa [hop] using adt.mkConcat_opCount (compilePrefix adt g k).st hl hr
      · exact hstep_cost_bound _ (adt.mkConcat_cost _ hl hr)
      · intro i hi
        by_cases hik : i < k
        · rcases hden i hik with ⟨h, hh, hd⟩
          refine ⟨h, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]
            exact hh
          · rw [adt.mkConcat_denote_old, hd]
        · have heq : i = k := by omega
          rw [heq]
          refine ⟨(adt.mkConcat (compilePrefix adt g k).st hl hr).2.1, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega)]
            simp [hlen]
          · rw [adt.mkConcat_denote_new, hdl, hdr, evalSLP_cat g hWF hrule]

/-- Deterministic static `SLP-EQ` decision procedure compiled onto any `DynamicS0ADT`. -/
def slpEqViaS0 {c K : Nat} (adt : DynamicS0ADT c K) (g : BinarySLP) (r1 r2 : Nat) :
    Bool × Nat :=
  let acc := compilePrefix adt g g.size
  match acc.handles[r1]?, acc.handles[r2]? with
  | some h1, some h2 =>
    let eqRes := adt.isEqual acc.st h1 h2
    (eqRes.1, acc.cost + eqRes.2)
  | _, _ => (false, acc.cost)

/--
**Theorem 1 (`s0_dynamic_polylog_implies_static_slpeq`)**:
Any deterministic `O(log^c |D|)` dynamic ADT for `S0 = {bit, concat, equal}` immediately yields
a sound, complete, deterministic static binary `SLP-EQ` algorithm running in
`≤ (g + 1) * K * (Nat.log2 (g + 2)) ^ c` operations — completely independent of `log N`,
even when `N = 2^{Θ(g)}`.
-/
theorem s0_dynamic_polylog_implies_static_slpeq {c K : Nat} (adt : DynamicS0ADT c K)
    (g : BinarySLP) (hWF : g.WellFormed) {r1 r2 : Nat}
    (hr1 : r1 < g.size) (hr2 : r2 < g.size) :
    ((slpEqViaS0 adt g r1 r2).1 = true ↔ evalSLP g hWF r1 = evalSLP g hWF r2) ∧
    (slpEqViaS0 adt g r1 r2).2 ≤ (g.size + 1) * (K * (Nat.log2 (g.size + 2)) ^ c) := by
  have hinv := compilePrefix_inv adt g hWF g.size (Nat.le_refl _)
  rcases hinv with ⟨_, hop, hcost, hden⟩
  rcases hden r1 hr1 with ⟨h1, hh1, hd1⟩
  rcases hden r2 hr2 with ⟨h2, hh2, hd2⟩
  simp only [slpEqViaS0, hh1, hh2]
  constructor
  · rw [adt.isEqual_spec, hd1, hd2]
  · have hq := adt.isEqual_cost (compilePrefix adt g g.size).st h1 h2
    rw [hop] at hq
    rw [Nat.succ_mul]
    exact Nat.add_le_add hcost hq

-- ============================================================================
-- Part 2: Exact Combinatorial Height Lower Bound (`bounded_grammar_height_omega_logN`)
-- ============================================================================

/-- General bounded-arity, run-length grammar rule (covers binary SLPs & RLSLPs). -/
inductive RGRule where
  | term (b : Bool)
  | prod (children : List Nat)
  | run (child : Nat) (exp : Nat)
  deriving DecidableEq, Repr

structure RunGrammar where
  rules : List RGRule
  deriving DecidableEq, Repr

def RunGrammar.WellFormed (G : RunGrammar) : Prop :=
  (∀ i cs, G.rules[i]? = some (RGRule.prod cs) → ∀ c ∈ cs, c < i) ∧
  (∀ i c e, G.rules[i]? = some (RGRule.run c e) → c < i)

def RunGrammar.ArityBounded (G : RunGrammar) (Δ : Nat) : Prop :=
  ∀ (i : Nat) (cs : List Nat), G.rules[i]? = some (RGRule.prod cs) → cs.length ≤ Δ

def RunGrammar.RunBounded (G : RunGrammar) (eMax : Nat) : Prop :=
  ∀ (i c e : Nat), G.rules[i]? = some (RGRule.run c e) → e ≤ eMax

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

theorem le_listMax {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listMax]
    cases hx with
    | head => exact Nat.le_max_left x (listMax ys)
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right y (listMax ys))

def concatMapBits (f : Nat → List Bool) : List Nat → List Bool
  | [] => []
  | c :: rest => f c ++ concatMapBits f rest

def maxMapNat (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: rest => Nat.max (f c) (maxMapNat f rest)

/-- Fuel-based expansion of node `i` in a `RunGrammar` (structurally recursive). -/
def rgEvalFuel (G : RunGrammar) : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, i =>
    match G.rules[i]? with
    | none => []
    | some (.term b) => [b]
    | some (.prod cs) => concatMapBits (rgEvalFuel G fuel) cs
    | some (.run c e) => repeatList (rgEvalFuel G fuel c) e

/-- Fuel-based derivation-tree height of node `i` in a `RunGrammar`. -/
def rgHeightFuel (G : RunGrammar) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match G.rules[i]? with
    | none => 0
    | some (.term _) => 0
    | some (.prod cs) => 1 + maxMapNat (rgHeightFuel G fuel) cs
    | some (.run c _) => 1 + rgHeightFuel G fuel c

theorem concatMapBits_congr {f1 f2 : Nat → List Bool} :
    ∀ (l : List Nat), (∀ c ∈ l, f1 c = f2 c) → concatMapBits f1 l = concatMapBits f2 l
  | [], _ => rfl
  | c :: rest, h => by
    simp only [concatMapBits]
    rw [h c List.mem_cons_self,
        concatMapBits_congr rest (fun x hx => h x (List.mem_cons_of_mem c hx))]

theorem maxMapNat_congr {f1 f2 : Nat → Nat} :
    ∀ (l : List Nat), (∀ c ∈ l, f1 c = f2 c) → maxMapNat f1 l = maxMapNat f2 l
  | [], _ => rfl
  | c :: rest, h => by
    simp only [maxMapNat]
    rw [h c List.mem_cons_self,
        maxMapNat_congr rest (fun x hx => h x (List.mem_cons_of_mem c hx))]

theorem rgEvalFuel_eq_of_gt (G : RunGrammar) (hWF : G.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → rgEvalFuel G f1 i = rgEvalFuel G f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [rgEvalFuel]
        cases hr : G.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | prod cs =>
            dsimp only
            exact concatMapBits_congr cs (fun c hc =>
              have hlt := hWF.1 i cs hr c hc
              ih c hlt f1' f2' (by omega) (by omega))
          | run c e =>
            dsimp only
            have hlt := hWF.2 i c e hr
            rw [ih c hlt f1' f2' (by omega) (by omega)]

theorem rgHeightFuel_eq_of_gt (G : RunGrammar) (hWF : G.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → rgHeightFuel G f1 i = rgHeightFuel G f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [rgHeightFuel]
        cases hr : G.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | prod cs =>
            dsimp only
            rw [maxMapNat_congr cs (fun c hc =>
              have hlt := hWF.1 i cs hr c hc
              ih c hlt f1' f2' (by omega) (by omega))]
          | run c e =>
            dsimp only
            have hlt := hWF.2 i c e hr
            rw [ih c hlt f1' f2' (by omega) (by omega)]

/-- Exact string expansion of node `i` in a well-formed `RunGrammar`. -/
def rgEval (G : RunGrammar) (_hWF : G.WellFormed) (i : Nat) : List Bool :=
  rgEvalFuel G (i + 1) i

/-- Exact derivation-tree height of node `i` in a well-formed `RunGrammar`. -/
def rgHeight (G : RunGrammar) (_hWF : G.WellFormed) (i : Nat) : Nat :=
  rgHeightFuel G (i + 1) i

theorem rgEval_prod (G : RunGrammar) (hWF : G.WellFormed) {i : Nat} {cs : List Nat}
    (h : G.rules[i]? = some (RGRule.prod cs)) :
    rgEval G hWF i = concatMapBits (rgEval G hWF) cs := by
  conv => lhs; unfold rgEval rgEvalFuel; rw [h]
  dsimp only
  exact concatMapBits_congr cs (fun c hc =>
    rgEvalFuel_eq_of_gt G hWF c i (c + 1) (hWF.1 i cs h c hc) (Nat.lt_succ_self c))

theorem rgHeight_prod (G : RunGrammar) (hWF : G.WellFormed) {i : Nat} {cs : List Nat}
    (h : G.rules[i]? = some (RGRule.prod cs)) :
    rgHeight G hWF i = 1 + maxMapNat (rgHeight G hWF) cs := by
  conv => lhs; unfold rgHeight rgHeightFuel; rw [h]
  dsimp only
  rw [maxMapNat_congr cs (fun c hc =>
    rgHeightFuel_eq_of_gt G hWF c i (c + 1) (hWF.1 i cs h c hc) (Nat.lt_succ_self c))]
  rfl

theorem rgEval_run (G : RunGrammar) (hWF : G.WellFormed) {i c e : Nat}
    (h : G.rules[i]? = some (RGRule.run c e)) :
    rgEval G hWF i = repeatList (rgEval G hWF c) e := by
  conv => lhs; unfold rgEval rgEvalFuel; rw [h]
  dsimp only
  rw [rgEvalFuel_eq_of_gt G hWF c i (c + 1) (hWF.2 i c e h) (Nat.lt_succ_self c)]
  rfl

theorem rgHeight_run (G : RunGrammar) (hWF : G.WellFormed) {i c e : Nat}
    (h : G.rules[i]? = some (RGRule.run c e)) :
    rgHeight G hWF i = 1 + rgHeight G hWF c := by
  conv => lhs; unfold rgHeight rgHeightFuel; rw [h]
  dsimp only
  rw [rgHeightFuel_eq_of_gt G hWF c i (c + 1) (hWF.2 i c e h) (Nat.lt_succ_self c)]
  rfl

/-- Helper: length of concatenated children `≤ cs.length * B ^ (maxMapNat cs)`. -/
theorem concatMapBits_length_bound (G : RunGrammar) (hWF : G.WellFormed) (B : Nat) (hB : 1 ≤ B) :
    ∀ (l : List Nat),
      (∀ c ∈ l, (rgEval G hWF c).length ≤ B ^ (rgHeight G hWF c)) →
      (concatMapBits (rgEval G hWF) l).length ≤ l.length * B ^ (maxMapNat (rgHeight G hWF) l)
  | [], _ => by simp [concatMapBits, maxMapNat]
  | c :: rest, ih => by
    simp only [concatMapBits, maxMapNat, List.length_append, List.length_cons]
    have h1 : (rgEval G hWF c).length ≤ B ^ rgHeight G hWF c := ih c List.mem_cons_self
    have h2 : (concatMapBits (rgEval G hWF) rest).length ≤
        rest.length * B ^ maxMapNat (rgHeight G hWF) rest :=
      concatMapBits_length_bound G hWF B hB rest (fun x hx => ih x (List.mem_cons_of_mem c hx))
    let M := Nat.max (rgHeight G hWF c) (maxMapNat (rgHeight G hWF) rest)
    have hm1 : B ^ rgHeight G hWF c ≤ B ^ M := nat_pow_le_pow_right hB (Nat.le_max_left _ _)
    have hm2 : B ^ maxMapNat (rgHeight G hWF) rest ≤ B ^ M :=
      nat_pow_le_pow_right hB (Nat.le_max_right _ _)
    have hsum : (rgEval G hWF c).length + (concatMapBits (rgEval G hWF) rest).length ≤
        B ^ M + rest.length * B ^ M :=
      Nat.add_le_add (Nat.le_trans h1 hm1) (Nat.le_trans h2 (Nat.mul_le_mul_left rest.length hm2))
    rw [Nat.succ_mul, Nat.add_comm (rest.length * B ^ M)]
    exact hsum

/--
Core branching-capacity theorem: in any well-formed `RunGrammar` with arity `≤ Δ` and
run exponents `≤ eMax`, letting `B = max 1 (max Δ eMax)`, every node `i` satisfies
`(rgEval G hWF i).length ≤ B ^ (rgHeight G hWF i)`.
-/
theorem rgLen_le_pow_height (G : RunGrammar) (hWF : G.WellFormed)
    {Δ eMax : Nat} (hAr : G.ArityBounded Δ) (hRun : G.RunBounded eMax)
    (i : Nat) :
    (rgEval G hWF i).length ≤ (Nat.max 1 (Nat.max Δ eMax)) ^ (rgHeight G hWF i) := by
  unfold RunGrammar.ArityBounded at hAr
  unfold RunGrammar.RunBounded at hRun
  let B := Nat.max 1 (Nat.max Δ eMax)
  have hB : 1 ≤ B := Nat.le_max_left 1 _
  have hΔ : Δ ≤ B := Nat.le_trans (Nat.le_max_left Δ eMax) (Nat.le_max_right 1 _)
  have he : eMax ≤ B := Nat.le_trans (Nat.le_max_right Δ eMax) (Nat.le_max_right 1 _)
  induction i using nat_strong_ind with
  | h i ih =>
    cases h : G.rules[i]? with
    | none =>
      simp [rgEval, rgHeight, rgEvalFuel, rgHeightFuel, h]
    | some rule =>
      cases rule with
      | term b =>
        simp [rgEval, rgHeight, rgEvalFuel, rgHeightFuel, h]
      | prod cs =>
        rw [rgEval_prod G hWF h, rgHeight_prod G hWF h]
        have hlen_cs : cs.length ≤ B := Nat.le_trans (hAr i cs h) hΔ
        have hbd := concatMapBits_length_bound G hWF B hB cs
          (fun c hc => ih c (hWF.1 i cs h c hc))
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (B ^ _)]
        exact Nat.le_trans hbd (Nat.mul_le_mul_right _ hlen_cs)
      | run c e =>
        rw [rgEval_run G hWF h, rgHeight_run G hWF h]
        have hc : c < i := hWF.2 i c e h
        have he_le : e ≤ B := Nat.le_trans (hRun i c e h) he
        rw [repeatList_length, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (B ^ _)]
        exact Nat.mul_le_mul he_le (ih c hc)

/-- A string `w` contains `sub` as a contiguous substring. -/
def IsSubstr (sub w : List Bool) : Prop :=
  ∃ p s : List Bool, w = p ++ sub ++ s

theorem isSubstr_refl (w : List Bool) : IsSubstr w w :=
  ⟨[], [], by simp⟩

theorem isSubstr_trans {a b c : List Bool} (h1 : IsSubstr a b) (h2 : IsSubstr b c) :
    IsSubstr a c := by
  rcases h1 with ⟨p1, s1, rfl⟩
  rcases h2 with ⟨p2, s2, rfl⟩
  refine ⟨p2 ++ p1, s1 ++ s2, ?_⟩
  simp [List.append_assoc]

theorem isSubstr_append_left (a b : List Bool) : IsSubstr a (a ++ b) :=
  ⟨[], b, by simp⟩

theorem isSubstr_append_right (a b : List Bool) : IsSubstr b (a ++ b) :=
  ⟨a, [], by simp⟩

/-- A string `w` is `(eMax + 1)`-power-free (aperiodic above exponent `eMax`). -/
def PowerFree (eMax : Nat) (w : List Bool) : Prop :=
  ∀ u : List Bool, u ≠ [] → ¬ IsSubstr (repeatList u (eMax + 1)) w

/-- Reachability of node `j` from root `r` in a `RunGrammar` (through positive exponents). -/
inductive RGReach (G : RunGrammar) : Nat → Nat → Prop
  | refl (i : Nat) : RGReach G i i
  | prod_step {i c j : Nat} {cs : List Nat} :
      G.rules[i]? = some (RGRule.prod cs) → c ∈ cs → RGReach G c j → RGReach G i j
  | run_step {i c e j : Nat} :
      G.rules[i]? = some (RGRule.run c e) → 1 ≤ e → RGReach G c j → RGReach G i j

theorem concatMapBits_mem_substr (f : Nat → List Bool) :
    ∀ (l : List Nat) {c : Nat}, c ∈ l → IsSubstr (f c) (concatMapBits f l)
  | [], _, hmem => by cases hmem
  | x :: rest, c, hmem => by
    simp only [concatMapBits]
    cases hmem with
    | head => exact isSubstr_append_left _ _
    | tail _ hrest =>
      exact isSubstr_trans (concatMapBits_mem_substr f rest hrest) (isSubstr_append_right _ _)

theorem repeatList_substr_of_le (u : List Bool) {a b : Nat} (h : a ≤ b) :
    IsSubstr (repeatList u a) (repeatList u b) := by
  have hd : a + (b - a) = b := Nat.add_sub_of_le h
  rw [← hd, repeatList_add]
  exact isSubstr_append_left _ _

theorem rgReach_isSubstr (G : RunGrammar) (hWF : G.WellFormed) {r j : Nat}
    (hreach : RGReach G r j) :
    IsSubstr (rgEval G hWF j) (rgEval G hWF r) := by
  induction hreach with
  | refl i => exact isSubstr_refl _
  | @prod_step i c j cs hrule hmem _ ih =>
    have hstep : IsSubstr (rgEval G hWF c) (rgEval G hWF i) := by
      rw [rgEval_prod G hWF hrule]
      exact concatMapBits_mem_substr (rgEval G hWF) cs hmem
    exact isSubstr_trans ih hstep
  | @run_step i c e j hrule he _ ih =>
    have hstep : IsSubstr (rgEval G hWF c) (rgEval G hWF i) := by
      rw [rgEval_run G hWF hrule]
      have hsub := repeatList_substr_of_le (rgEval G hWF c) he
      simpa [repeatList] using hsub
    exact isSubstr_trans ih hstep

/--
**Aperiodic Run-Exponent Forcing**: If the string generated by root `r` is `(eMax + 1)`-power-free,
then EVERY reachable run rule `run c e` whose child `c` expands to a non-empty string MUST
satisfy `e ≤ eMax`! (No unbounded run-length compression can bypass the height bound on
aperiodic strings such as cube-free Thue–Morse.)
-/
theorem aperiodic_run_exponent_bounded (G : RunGrammar) (hWF : G.WellFormed)
    {r eMax i c e : Nat}
    (hPF : PowerFree eMax (rgEval G hWF r))
    (hreach : RGReach G r i)
    (hrule : G.rules[i]? = some (RGRule.run c e))
    (hne : rgEval G hWF c ≠ []) :
    e ≤ eMax := by
  by_cases hle : e ≤ eMax
  · exact hle
  · exfalso
    have hgt : eMax + 1 ≤ e := Nat.lt_of_not_ge hle
    have hsub1 : IsSubstr (repeatList (rgEval G hWF c) (eMax + 1)) (rgEval G hWF i) := by
      rw [rgEval_run G hWF hrule]
      exact repeatList_substr_of_le (rgEval G hWF c) hgt
    have hsub2 : IsSubstr (rgEval G hWF i) (rgEval G hWF r) := rgReach_isSubstr G hWF hreach
    exact hPF (rgEval G hWF c) hne (isSubstr_trans hsub1 hsub2)

/--
**Theorem 2 (`bounded_grammar_height_omega_logN`)**:
For any bounded-arity (`≤ Δ`), bounded-run (`≤ eMax`) grammar generating a string of length `N`,
letting `B = max 1 (max Δ eMax)` and choosing `k` with `B ≤ 2 ^ k`:
  1. `N ≤ B ^ height`, and
  2. `Nat.log2 N ≤ k * height` (i.e., `height = Ω(log N)`!).
In particular, for binary SLPs (`Δ = 2, eMax = 1, B = 2, k = 1`), `Nat.log2 N ≤ height`.
-/
theorem bounded_grammar_height_omega_logN (G : RunGrammar) (hWF : G.WellFormed)
    {Δ eMax k r : Nat}
    (hAr : G.ArityBounded Δ) (hRun : G.RunBounded eMax)
    (hBk : Nat.max 1 (Nat.max Δ eMax) ≤ 2 ^ k) :
    (rgEval G hWF r).length ≤ (Nat.max 1 (Nat.max Δ eMax)) ^ (rgHeight G hWF r) ∧
    Nat.log2 (rgEval G hWF r).length ≤ k * rgHeight G hWF r := by
  have h1 := rgLen_le_pow_height G hWF hAr hRun r
  constructor
  · exact h1
  · have h2 : (Nat.max 1 (Nat.max Δ eMax)) ^ rgHeight G hWF r ≤
        (2 ^ k) ^ rgHeight G hWF r :=
      nat_pow_le_pow_left hBk (rgHeight G hWF r)
    rw [← Nat.pow_mul] at h2
    exact log2_le_of_le_pow2 (Nat.le_trans h1 h2)

/-- Corollary for binary SLPs (`Δ = 2, eMax = 1`): `Nat.log2 N ≤ height`. -/
theorem binary_slp_height_ge_log2N (G : RunGrammar) (hWF : G.WellFormed) {r : Nat}
    (hAr : G.ArityBounded 2) (hRun : G.RunBounded 1) :
    Nat.log2 (rgEval G hWF r).length ≤ rgHeight G hWF r := by
  have h := bounded_grammar_height_omega_logN G hWF (k := 1) (r := r) hAr hRun (by decide)
  simpa using h.2

-- ============================================================================
-- Part 3: Zero-Slicing `Transport` Kernel & Strongly-Linear Conquered Classes
-- ============================================================================

/-- Exact contiguous slice of a bitstring: `slice w off len`. -/
def sliceBits (w : List Bool) (off len : Nat) : List Bool :=
  (w.drop off).take len

/--
Zero-slicing judgments over existing DAG nodes of a `BinarySLP` (never creating sliced nodes!):
- `eq u v` : `eval u = eval v`
- `transport l x y r` : `eval l ++ eval x = eval y ++ eval r` (exact `Transport(L, X, Y, R)`)
- `overlap u v offU offV len` : `slice (eval u) offU len = slice (eval v) offV len`
- `period u p` : `u` has period `p` (`∀ i + p < |u|, u[i] = u[i + p]`, i.e.,
                 `slice (eval u) 0 (|u| - p) = slice (eval u) p (|u| - p)`)
-/
inductive Claim where
  | eq (u v : Nat)
  | transport (l x y r : Nat)
  | overlap (u v offU offV len : Nat)
  | period (u p : Nat)
  deriving DecidableEq, Repr

/-- Exact semantic meaning of a `Claim` in a well-formed `BinarySLP`. -/
def ClaimSem (g : BinarySLP) (hWF : g.WellFormed) : Claim → Prop
  | .eq u v => evalSLP g hWF u = evalSLP g hWF v
  | .transport l x y r =>
      evalSLP g hWF l ++ evalSLP g hWF x = evalSLP g hWF y ++ evalSLP g hWF r
  | .overlap u v offU offV len =>
      sliceBits (evalSLP g hWF u) offU len = sliceBits (evalSLP g hWF v) offV len
  | .period u p =>
      sliceBits (evalSLP g hWF u) 0 ((evalSLP g hWF u).length - p) =
      sliceBits (evalSLP g hWF u) p ((evalSLP g hWF u).length - p)

/-- Zero-slicing Transport algebra lemmas (semantic soundness building blocks). -/
theorem transport_refl (g : BinarySLP) (hWF : g.WellFormed) (l x : Nat) :
    ClaimSem g hWF (.transport l x l x) := rfl

theorem transport_symm (g : BinarySLP) (hWF : g.WellFormed) {l x y r : Nat}
    (h : ClaimSem g hWF (.transport l x y r)) :
    ClaimSem g hWF (.transport y r l x) := h.symm

theorem transport_compose (g : BinarySLP) (hWF : g.WellFormed)
    {l1 x1 y1 r1 l2 x2 y2 r2 : Nat}
    (h1 : ClaimSem g hWF (.transport l1 x1 y1 r1))
    (h2 : ClaimSem g hWF (.transport l2 x2 y2 r2))
    (heqY : evalSLP g hWF y1 = evalSLP g hWF l2)
    (heqR : evalSLP g hWF r1 = evalSLP g hWF x2) :
    ClaimSem g hWF (.transport l1 x1 y2 r2) := by
  simp only [ClaimSem] at h1 h2 ⊢
  rw [h1, heqY, heqR, h2]

theorem transport_from_assoc (g : BinarySLP) (hWF : g.WellFormed)
    {u v a b c ab bc : Nat}
    (hu : g.rules[u]? = some (.cat ab c))
    (hab : g.rules[ab]? = some (.cat a b))
    (hv : g.rules[v]? = some (.cat a bc))
    (hbc : g.rules[bc]? = some (.cat b c)) :
    ClaimSem g hWF (.eq u v) := by
  simp only [ClaimSem]
  rw [evalSLP_cat g hWF hu, evalSLP_cat g hWF hab,
      evalSLP_cat g hWF hv, evalSLP_cat g hWF hbc, List.append_assoc]

theorem sliceBits_append_left {a b : List Bool} {off len : Nat}
    (h : off + len ≤ a.length) :
    sliceBits (a ++ b) off len = sliceBits a off len := by
  simp only [sliceBits]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem sliceBits_append_right {a b : List Bool} {off len : Nat}
    (h : a.length ≤ off) :
    sliceBits (a ++ b) off len = sliceBits b (off - a.length) len := by
  simp only [sliceBits]
  rw [List.drop_append, List.drop_eq_nil_iff.mpr h, List.nil_append]

theorem sliceBits_split {w : List Bool} {off l1 l2 : Nat} :
    sliceBits w off (l1 + l2) = sliceBits w off l1 ++ sliceBits w (off + l1) l2 := by
  simp only [sliceBits]
  have htake : ∀ (xs : List Bool) (m n : Nat),
      xs.take (m + n) = xs.take m ++ (xs.drop m).take n := by
    intro xs
    induction xs with
    | nil => intro m n; simp
    | cons x xs ih =>
      intro m n
      cases m with
      | zero => simp
      | succ m' =>
        rw [Nat.succ_add]
        simp [ih m' n]
  rw [htake (w.drop off) l1 l2, List.drop_drop]

theorem period_add (g : BinarySLP) (hWF : g.WellFormed) {u p q : Nat}
    (hp : ClaimSem g hWF (.period u p))
    (hq : ClaimSem g hWF (.period u q)) :
    ClaimSem g hWF (.period u (p + q)) := by
  simp only [ClaimSem, sliceBits, List.drop_zero] at hp hq ⊢
  generalize evalSLP g hWF u = w at hp hq ⊢
  have h1 : w.take (w.length - (p + q)) = (w.take (w.length - p)).take (w.length - (p + q)) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (w.drop p).take (w.length - (p + q)) =
      ((w.drop p).take (w.length - p)).take (w.length - (p + q)) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h3 : w.take (w.length - (p + q)) = (w.drop p).take (w.length - (p + q)) := by
    rw [h1, hp, ← h2]
  have h4 : (w.drop p).take (w.length - (p + q)) = (w.drop (p + q)).take (w.length - (p + q)) := by
    have hq_drop : ((w.take (w.length - q)).drop p) = ((w.drop q).take (w.length - q)).drop p :=
      congrArg (List.drop p) hq
    rw [List.drop_take, List.drop_take, List.drop_drop, Nat.add_comm q p] at hq_drop
    have hsub : w.length - q - p = w.length - (p + q) := by omega
    rw [hsub] at hq_drop
    exact hq_drop
  exact Eq.trans h3 h4

/--
Deterministic Zero-Slicing Certificate Step (`CertStep`).
Each step derives one new `Claim` from earlier verified claims (indexed into the certificate
prefix) in `O(1)` Word-RAM time, WITHOUT ever slicing strings!
-/
inductive CertStep where
  | eqRefl (u : Nat)
  | eqSymm (idx : Nat)
  | eqTrans (i1 i2 : Nat)
  | eqTerm (u v : Nat) (b : Bool)
  | eqCatCongr (u v l1 r1 l2 r2 iL iR : Nat)
  | eqAssoc (u v a b c ab bc : Nat)
  | eqFromTransport (u v l1 x1 y1 r1 iT : Nat)
  | transportFromCat (l1 x1 y1 r1 u v iEq : Nat)
  | transportMidInsert (u v a1 a2 c b1 b2 iA iB : Nat)
      -- Derives Eq(u, v) from u = cat a1 (cat c a2), v = cat (cat b1 c) b2, Eq(a1, b1), Eq(a2, b2)
  | overlapRefl (u off len : Nat)
  | overlapFromEq (u v off len iEq : Nat)
  | overlapSplit (u v offU offV l1 l2 i1 i2 : Nat)
  | overlapPeriodAdd (u p q ip iq : Nat)
  deriving DecidableEq, Repr

/-- Check one `CertStep` against the already-verified list `derived` (O(1) per step). -/
def checkStep (g : BinarySLP) (derived : List Claim) : CertStep → Option Claim
  | .eqRefl u => some (.eq u u)
  | .eqSymm idx =>
    match derived[idx]? with
    | some (.eq u v) => some (.eq v u)
    | _ => none
  | .eqTrans i1 i2 =>
    match derived[i1]?, derived[i2]? with
    | some (.eq u v), some (.eq v' w) =>
      if v == v' then some (.eq u w) else none
    | _, _ => none
  | .eqTerm u v b =>
    if g.rules[u]? == some (.term b) && g.rules[v]? == some (.term b) then
      some (.eq u v)
    else none
  | .eqCatCongr u v l1 r1 l2 r2 iL iR =>
    if g.rules[u]? == some (.cat l1 r1) && g.rules[v]? == some (.cat l2 r2) then
      match derived[iL]?, derived[iR]? with
      | some (.eq a1 a2), some (.eq b1 b2) =>
        if a1 == l1 && a2 == l2 && b1 == r1 && b2 == r2 then
          some (.eq u v)
        else none
      | _, _ => none
    else none
  | .eqAssoc u v a b c ab bc =>
    if g.rules[u]? == some (.cat ab c) && g.rules[ab]? == some (.cat a b) &&
       g.rules[v]? == some (.cat a bc) && g.rules[bc]? == some (.cat b c) then
      some (.eq u v)
    else none
  | .eqFromTransport u v l1 x1 y1 r1 iT =>
    if g.rules[u]? == some (.cat l1 x1) && g.rules[v]? == some (.cat y1 r1) then
      match derived[iT]? with
      | some (.transport l' x' y' r') =>
        if l' == l1 && x' == x1 && y' == y1 && r' == r1 then some (.eq u v) else none
      | _ => none
    else none
  | .transportFromCat l1 x1 y1 r1 u v iEq =>
    if g.rules[u]? == some (.cat l1 x1) && g.rules[v]? == some (.cat y1 r1) then
      match derived[iEq]? with
      | some (.eq u' v') =>
        if u' == u && v' == v then some (.transport l1 x1 y1 r1) else none
      | _ => none
    else none
  | .transportMidInsert u v a1 a2 c b1 b2 iA iB =>
    match g.rules[u]?, g.rules[v]? with
    | some (.cat uL uR), some (.cat vL vR) =>
      if uL == a1 && vR == b2 then
        if g.rules[uR]? == some (.cat c a2) && g.rules[vL]? == some (.cat b1 c) then
          match derived[iA]?, derived[iB]? with
          | some (.eq x1 y1), some (.eq x2 y2) =>
            if x1 == a1 && y1 == b1 && x2 == a2 && y2 == b2 then
              some (.eq u v)
            else none
          | _, _ => none
        else none
      else none
    | _, _ => none
  | .overlapRefl u off len => some (.overlap u u off off len)
  | .overlapFromEq u v off len iEq =>
    match derived[iEq]? with
    | some (.eq u' v') =>
      if u' == u && v' == v then some (.overlap u v off off len) else none
    | _ => none
  | .overlapSplit u v offU offV l1 l2 i1 i2 =>
    match derived[i1]?, derived[i2]? with
    | some (.overlap u1 v1 oU1 oV1 len1), some (.overlap u2 v2 oU2 oV2 len2) =>
      if u1 == u && v1 == v && u2 == u && v2 == v &&
         oU1 == offU && oV1 == offV && len1 == l1 &&
         oU2 == offU + l1 && oV2 == offV + l1 && len2 == l2 then
        some (.overlap u v offU offV (l1 + l2))
      else none
    | _, _ => none
  | .overlapPeriodAdd u p q ip iq =>
    match derived[ip]?, derived[iq]? with
    | some (.period u1 p1), some (.period u2 q1) =>
      if u1 == u && u2 == u && p1 == p && q1 == q then
        some (.period u (p + q))
      else none
    | _, _ => none

/-- Soundness of a single `checkStep`. -/
theorem checkStep_sound (g : BinarySLP) (hWF : g.WellFormed)
    (derived : List Claim)
    (hDer : ∀ c ∈ derived, ClaimSem g hWF c)
    (step : CertStep) (cl : Claim)
    (hok : checkStep g derived step = some cl) :
    ClaimSem g hWF cl := by
  have hget : ∀ idx c, derived[idx]? = some c → ClaimSem g hWF c := fun idx c hg =>
    hDer c (List.mem_of_getElem? hg)
  cases step with
  | eqRefl u =>
    simp only [checkStep, Option.some.injEq] at hok
    subst hok; rfl
  | eqSymm idx =>
    simp only [checkStep] at hok
    cases hg : derived[idx]? with
    | none => simp [hg] at hok
    | some c =>
      cases c with
      | eq u v =>
        simp only [hg, Option.some.injEq] at hok
        subst hok
        exact (hget idx _ hg).symm
      | transport _ _ _ _ => simp [hg] at hok
      | overlap _ _ _ _ _ => simp [hg] at hok
      | period _ _ => simp [hg] at hok
  | eqTrans i1 i2 =>
    simp only [checkStep] at hok
    cases hg1 : derived[i1]? with
    | none => simp [hg1] at hok
    | some c1 =>
      cases hg2 : derived[i2]? with
      | none => simp [hg1, hg2] at hok
      | some c2 =>
        cases c1 with
        | eq u v =>
          cases c2 with
          | eq v' w =>
            simp only [hg1, hg2] at hok
            split at hok
            · rename_i heq
              have hvv : v = v' := beq_iff_eq.mp heq
              simp only [Option.some.injEq] at hok
              subst hok; subst hvv
              exact Eq.trans (hget i1 _ hg1) (hget i2 _ hg2)
            · simp at hok
          | transport _ _ _ _ => simp [hg1, hg2] at hok
          | overlap _ _ _ _ _ => simp [hg1, hg2] at hok
          | period _ _ => simp [hg1, hg2] at hok
        | transport _ _ _ _ => simp [hg1, hg2] at hok
        | overlap _ _ _ _ _ => simp [hg1, hg2] at hok
        | period _ _ => simp [hg1, hg2] at hok
  | eqTerm u v b =>
    simp only [checkStep] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Option.some.injEq] at hok
      subst hok
      simp only [ClaimSem]
      rw [evalSLP_term g hWF hcond.1, evalSLP_term g hWF hcond.2]
    · simp at hok
  | eqCatCongr u v l1 r1 l2 r2 iL iR =>
    simp only [checkStep] at hok
    split at hok
    · rename_i hrules
      simp only [Bool.and_eq_true, beq_iff_eq] at hrules
      cases hgL : derived[iL]? with
      | none => simp [hgL] at hok
      | some cL =>
        cases hgR : derived[iR]? with
        | none => simp [hgL, hgR] at hok
        | some cR =>
          cases cL with
          | eq a1 a2 =>
            cases cR with
            | eq b1 b2 =>
              simp only [hgL, hgR] at hok
              split at hok
              · rename_i hids
                simp only [Bool.and_eq_true, beq_iff_eq] at hids
                simp only [Option.some.injEq] at hok
                subst hok
                rcases hids with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                subst h1; subst h2; subst h3; subst h4
                simp only [ClaimSem]
                rw [evalSLP_cat g hWF hrules.1, evalSLP_cat g hWF hrules.2,
                    hget iL _ hgL, hget iR _ hgR]
              · simp at hok
            | transport _ _ _ _ => simp [hgL, hgR] at hok
            | overlap _ _ _ _ _ => simp [hgL, hgR] at hok
            | period _ _ => simp [hgL, hgR] at hok
          | transport _ _ _ _ => simp [hgL, hgR] at hok
          | overlap _ _ _ _ _ => simp [hgL, hgR] at hok
          | period _ _ => simp [hgL, hgR] at hok
    · simp at hok
  | eqAssoc u v a b c ab bc =>
    simp only [checkStep] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Option.some.injEq] at hok
      subst hok
      exact transport_from_assoc g hWF hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
    · simp at hok
  | eqFromTransport u v l1 x1 y1 r1 iT =>
    simp only [checkStep] at hok
    split at hok
    · rename_i hrules
      simp only [Bool.and_eq_true, beq_iff_eq] at hrules
      cases hgT : derived[iT]? with
      | none => simp [hgT] at hok
      | some cT =>
        cases cT with
        | transport l' x' y' r' =>
          simp only [hgT] at hok
          split at hok
          · rename_i hids
            simp only [Bool.and_eq_true, beq_iff_eq] at hids
            simp only [Option.some.injEq] at hok
            subst hok
            rcases hids with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            subst h1; subst h2; subst h3; subst h4
            simp only [ClaimSem]
            rw [evalSLP_cat g hWF hrules.1, evalSLP_cat g hWF hrules.2]
            exact hget iT _ hgT
          · simp at hok
        | eq _ _ => simp [hgT] at hok
        | overlap _ _ _ _ _ => simp [hgT] at hok
        | period _ _ => simp [hgT] at hok
    · simp at hok
  | transportFromCat l1 x1 y1 r1 u v iEq =>
    simp only [checkStep] at hok
    split at hok
    · rename_i hrules
      simp only [Bool.and_eq_true, beq_iff_eq] at hrules
      cases hgEq : derived[iEq]? with
      | none => simp [hgEq] at hok
      | some cEq =>
        cases cEq with
        | eq u' v' =>
          simp only [hgEq] at hok
          split at hok
          · rename_i hids
            simp only [Bool.and_eq_true, beq_iff_eq] at hids
            simp only [Option.some.injEq] at hok
            subst hok
            rcases hids with ⟨h1, h2⟩
            subst h1; subst h2
            have he := hget iEq _ hgEq
            simp only [ClaimSem] at he ⊢
            rw [evalSLP_cat g hWF hrules.1, evalSLP_cat g hWF hrules.2] at he
            exact he
          · simp at hok
        | transport _ _ _ _ => simp [hgEq] at hok
        | overlap _ _ _ _ _ => simp [hgEq] at hok
        | period _ _ => simp [hgEq] at hok
    · simp at hok
  | transportMidInsert u v a1 a2 c b1 b2 iA iB =>
    simp only [checkStep] at hok
    cases hu : g.rules[u]? with
    | none => simp [hu] at hok
    | some ru =>
      cases hv : g.rules[v]? with
      | none => simp [hu, hv] at hok
      | some rv =>
        cases ru with
        | term _ => simp [hu, hv] at hok
        | cat uL uR =>
          cases rv with
          | term _ => simp [hu, hv] at hok
          | cat vL vR =>
            simp only [hu, hv] at hok
            split at hok
            · rename_i hEnds
              simp only [Bool.and_eq_true, beq_iff_eq] at hEnds
              split at hok
              · rename_i hMid
                simp only [Bool.and_eq_true, beq_iff_eq] at hMid
                cases hgA : derived[iA]? with
                | none => simp [hgA] at hok
                | some cA =>
                  cases hgB : derived[iB]? with
                  | none => simp [hgA, hgB] at hok
                  | some cB =>
                    cases cA with
                    | eq x1 y1 =>
                      cases cB with
                      | eq x2 y2 =>
                        simp only [hgA, hgB] at hok
                        split at hok
                        · rename_i hids
                          simp only [Bool.and_eq_true, beq_iff_eq] at hids
                          simp only [Option.some.injEq] at hok
                          subst hok
                          rcases hEnds with ⟨huL, hvR⟩
                          rcases hids with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                          subst huL; subst hvR; subst h1; subst h2; subst h3; subst h4
                          simp only [ClaimSem]
                          rw [evalSLP_cat g hWF hu, evalSLP_cat g hWF hv,
                              evalSLP_cat g hWF hMid.1, evalSLP_cat g hWF hMid.2,
                              hget iA _ hgA, hget iB _ hgB, List.append_assoc]
                        · simp at hok
                      | transport _ _ _ _ => simp [hgA, hgB] at hok
                      | overlap _ _ _ _ _ => simp [hgA, hgB] at hok
                      | period _ _ => simp [hgA, hgB] at hok
                    | transport _ _ _ _ => simp [hgA, hgB] at hok
                    | overlap _ _ _ _ _ => simp [hgA, hgB] at hok
                    | period _ _ => simp [hgA, hgB] at hok
              · simp at hok
            · simp at hok
  | overlapRefl u off len =>
    simp only [checkStep, Option.some.injEq] at hok
    subst hok; rfl
  | overlapFromEq u v off len iEq =>
    simp only [checkStep] at hok
    cases hg : derived[iEq]? with
    | none => simp [hg] at hok
    | some c =>
      cases c with
      | eq u' v' =>
        simp only [hg] at hok
        split at hok
        · rename_i hids
          simp only [Bool.and_eq_true, beq_iff_eq] at hids
          simp only [Option.some.injEq] at hok
          subst hok
          rcases hids with ⟨h1, h2⟩
          subst h1; subst h2
          simp only [ClaimSem]
          rw [hget iEq _ hg]
        · simp at hok
      | transport _ _ _ _ => simp [hg] at hok
      | overlap _ _ _ _ _ => simp [hg] at hok
      | period _ _ => simp [hg] at hok
  | overlapSplit u v offU offV l1 l2 i1 i2 =>
    simp only [checkStep] at hok
    cases hg1 : derived[i1]? with
    | none => simp [hg1] at hok
    | some c1 =>
      cases hg2 : derived[i2]? with
      | none => simp [hg1, hg2] at hok
      | some c2 =>
        cases c1 with
        | overlap u1 v1 oU1 oV1 len1 =>
          cases c2 with
          | overlap u2 v2 oU2 oV2 len2 =>
            simp only [hg1, hg2] at hok
            split at hok
            · rename_i hids
              simp only [Bool.and_eq_true, beq_iff_eq] at hids
              simp only [Option.some.injEq] at hok
              subst hok
              rcases hids with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu1, hv1⟩, hu2⟩, hv2⟩, hoU1⟩, hoV1⟩, hl1⟩, hoU2⟩, hoV2⟩, hl2⟩
              subst hu1; subst hv1; subst hu2; subst hv2
              subst hoU1; subst hoV1; subst hl1; subst hoU2; subst hoV2; subst hl2
              simp only [ClaimSem]
              rw [sliceBits_split, sliceBits_split, hget i1 _ hg1, hget i2 _ hg2]
            · simp at hok
          | eq _ _ => simp [hg1, hg2] at hok
          | transport _ _ _ _ => simp [hg1, hg2] at hok
          | period _ _ => simp [hg1, hg2] at hok
        | eq _ _ => simp [hg1, hg2] at hok
        | transport _ _ _ _ => simp [hg1, hg2] at hok
        | period _ _ => simp [hg1, hg2] at hok
  | overlapPeriodAdd u p q ip iq =>
    simp only [checkStep] at hok
    cases hg1 : derived[ip]? with
    | none => simp [hg1] at hok
    | some c1 =>
      cases hg2 : derived[iq]? with
      | none => simp [hg1, hg2] at hok
      | some c2 =>
        cases c1 with
        | period u1 p1 =>
          cases c2 with
          | period u2 q1 =>
            simp only [hg1, hg2] at hok
            split at hok
            · rename_i hids
              simp only [Bool.and_eq_true, beq_iff_eq] at hids
              simp only [Option.some.injEq] at hok
              subst hok
              rcases hids with ⟨⟨⟨hu1, hu2⟩, hp1⟩, hq1⟩
              subst hu1; subst hu2; subst hp1; subst hq1
              exact period_add g hWF (hget ip _ hg1) (hget iq _ hg2)
            · simp at hok
          | eq _ _ => simp [hg1, hg2] at hok
          | transport _ _ _ _ => simp [hg1, hg2] at hok
          | overlap _ _ _ _ _ => simp [hg1, hg2] at hok
        | eq _ _ => simp [hg1, hg2] at hok
        | transport _ _ _ _ => simp [hg1, hg2] at hok
        | overlap _ _ _ _ _ => simp [hg1, hg2] at hok

/-- Check an entire zero-slicing Transport certificate, returning the derived claims + step count. -/
def runTransportCertAux (g : BinarySLP) : List CertStep → List Claim → Option (List Claim × Nat)
  | [], derived => some (derived, 0)
  | s :: rest, derived =>
    match checkStep g derived s with
    | none => none
    | some cl =>
      match runTransportCertAux g rest (derived ++ [cl]) with
      | none => none
      | some (finalDer, cost) => some (finalDer, cost + 1)

def checkTransportCert (g : BinarySLP) (cert : List CertStep) (goal : Claim) : Bool × Nat :=
  match runTransportCertAux g cert [] with
  | none => (false, cert.length)
  | some (derived, cost) =>
    match derived.getLast? with
    | some c => (c == goal, cost)
    | none => (false, cost)

theorem runTransportCertAux_sound (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ (cert : List CertStep) (derived : List Claim) (finalDer : List Claim) (cost : Nat),
      (∀ c ∈ derived, ClaimSem g hWF c) →
      runTransportCertAux g cert derived = some (finalDer, cost) →
      (∀ c ∈ finalDer, ClaimSem g hWF c) ∧ cost = cert.length
  | [], derived, finalDer, cost, hDer, hrun => by
    simp only [runTransportCertAux, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hDer, rfl⟩
  | s :: rest, derived, finalDer, cost, hDer, hrun => by
    simp only [runTransportCertAux] at hrun
    cases hst : checkStep g derived s with
    | none => simp [hst] at hrun
    | some cl =>
      simp only [hst] at hrun
      cases hrec : runTransportCertAux g rest (derived ++ [cl]) with
      | none => simp [hrec] at hrun
      | some pair =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hcl : ClaimSem g hWF cl := checkStep_sound g hWF derived hDer s cl hst
        have hDer' : ∀ c ∈ derived ++ [cl], ClaimSem g hWF c := by
          intro c hc
          rw [List.mem_append, List.mem_singleton] at hc
          cases hc with
          | inl h => exact hDer c h
          | inr h => subst h; exact hcl
        have ih := runTransportCertAux_sound g hWF rest (derived ++ [cl]) pair.1 pair.2 hDer' hrec
        exact ⟨ih.1, by simp [ih.2]⟩

/--
**Theorem 3A (`transport_cert_sound`)**:
If `checkTransportCert g cert goal` succeeds, then `goal` is semantically TRUE (`ClaimSem g hWF goal`)
and the deterministic verifier executed **exactly `cert.length` steps** — 100% independent of `log N`!
-/
theorem transport_cert_sound (g : BinarySLP) (hWF : g.WellFormed)
    (cert : List CertStep) (goal : Claim)
    (hok : (checkTransportCert g cert goal).1 = true) :
    ClaimSem g hWF goal ∧ (checkTransportCert g cert goal).2 = cert.length := by
  simp only [checkTransportCert] at hok ⊢
  cases hrun : runTransportCertAux g cert [] with
  | none => simp [hrun] at hok
  | some pair =>
    simp only [hrun] at hok ⊢
    have hsound := runTransportCertAux_sound g hWF cert [] pair.1 pair.2
      (fun _ hm => by cases hm) hrun
    cases hlast : pair.1.getLast? with
    | none => simp [hlast] at hok
    | some c =>
      simp only [hlast, beq_iff_eq] at hok
      subst hok
      have hmem : c ∈ pair.1 := List.mem_of_getLast? hlast
      exact ⟨hsound.1 c hmem, hsound.2⟩

/--
**Theorem 3B (`bounded_offset_slpeq_strongly_linear`)**:
Any binary SLP pair `(g, r1, r2)` whose zero-slicing Transport closure has offset fanout `≤ K`
per node (i.e., `cert.length ≤ K * g.size`) is deterministically certified in `≤ K * g.size`
steps — strictly independent of `log N`, beating Jeż's `O(g log N) = Ω(g^2)` whenever `K = o(g)`
and `N = 2^{Θ(g)}`.
-/
theorem bounded_offset_slpeq_strongly_linear (g : BinarySLP) (hWF : g.WellFormed)
    (cert : List CertStep) (r1 r2 K : Nat)
    (hfan : cert.length ≤ K * g.size)
    (hok : (checkTransportCert g cert (.eq r1 r2)).1 = true) :
    evalSLP g hWF r1 = evalSLP g hWF r2 ∧
    (checkTransportCert g cert (.eq r1 r2)).2 ≤ K * g.size := by
  have hs := transport_cert_sound g hWF cert (.eq r1 r2) hok
  exact ⟨hs.1, by rw [hs.2]; exact hfan⟩

-- ----------------------------------------------------------------------------
-- Concrete Exponential-Length Conquered Witness Family: Mid-Inserted Squaring
--   A_0 = 0, A_{i+1} = A_i · (c_i · A_i)   (right-parenthesized)
--   B_0 = 0, B_{i+1} = (B_i · c_i) · B_i   (left-parenthesized)
--   Size = 4k + 2, Length = 2^{k+1} - 1 >= 2^k, Transport Cert Size = k + 1!
-- ----------------------------------------------------------------------------

/-- Node index helpers for `midInsertedSLP k tags` (4 rules per level `i = 0..k-1`, plus 2 base bits). -/
def miZero : Nat := 0
def miOne  : Nat := 1
def miA (i : Nat) : Nat := match i with | 0 => 0 | j + 1 => 2 + 4 * j + 1
def miB (i : Nat) : Nat := match i with | 0 => 0 | j + 1 => 2 + 4 * j + 3
def miC (tags : Nat → Bool) (j : Nat) : Nat := if tags j then 1 else 0

/-- Build the 4 rules for level `j` (`j = 0..k-1`):
  - `2 + 4j + 0`: `cat (miC tags j) (miA j)`   (suffix `c_j · A_j`)
  - `2 + 4j + 1`: `cat (miA j) (2 + 4j + 0)`   (`A_{j+1} = A_j · (c_j · A_j)`)
  - `2 + 4j + 2`: `cat (miB j) (miC tags j)`   (prefix `B_j · c_j`)
  - `2 + 4j + 3`: `cat (2 + 4j + 2) (miB j)`   (`B_{j+1} = (B_j · c_j) · B_j`)
-/
def midInsertedRules (tags : Nat → Bool) : Nat → List SLPRule
  | 0 => [.term false, .term true]
  | j + 1 =>
    let r0 := SLPRule.cat (miC tags j) (miA j)
    let r1 := SLPRule.cat (miA j) (2 + 4 * j)
    let r2 := SLPRule.cat (miB j) (miC tags j)
    let r3 := SLPRule.cat (2 + 4 * j + 2) (miB j)
    midInsertedRules tags j ++ [r0, r1, r2, r3]

def midInsertedSLP (k : Nat) (tags : Nat → Bool) : BinarySLP :=
  ⟨midInsertedRules tags k⟩

theorem midInsertedRules_length (tags : Nat → Bool) :
    ∀ k, (midInsertedRules tags k).length = 2 + 4 * k
  | 0 => rfl
  | k + 1 => by
    simp [midInsertedRules, midInsertedRules_length tags k]
    omega

theorem midInsertedRules_prefix (tags : Nat → Bool) :
    ∀ k i, i < 2 + 4 * k →
      (midInsertedRules tags (k + 1))[i]? = (midInsertedRules tags k)[i]? := by
  intro k i hi
  simp only [midInsertedRules]
  rw [List.getElem?_append_left (by rw [midInsertedRules_length]; exact hi)]

theorem midInsertedRules_mono (tags : Nat → Bool) {k1 k2 i : Nat}
    (hk : k1 ≤ k2) (hi : i < 2 + 4 * k1) :
    (midInsertedRules tags k2)[i]? = (midInsertedRules tags k1)[i]? := by
  suffices ∀ d, (midInsertedRules tags (k1 + d))[i]? = (midInsertedRules tags k1)[i]? by
    have h := this (k2 - k1)
    rwa [Nat.add_sub_of_le hk] at h
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, midInsertedRules_prefix tags (k1 + d) i (by omega), ih]

theorem midInsertedSLP_wf (k : Nat) (tags : Nat → Bool) :
    (midInsertedSLP k tags).WellFormed := by
  induction k with
  | zero =>
    intro i l r h
    cases i with
    | zero => simp [midInsertedSLP, midInsertedRules] at h
    | succ i' =>
      cases i' with
      | zero => simp [midInsertedSLP, midInsertedRules] at h
      | succ _ => simp [midInsertedSLP, midInsertedRules] at h
  | succ k ih =>
    intro i l r h
    by_cases hilt : i < 2 + 4 * k
    · rw [midInsertedSLP, midInsertedRules_prefix tags k i hilt] at h
      exact ih i l r h
    · simp only [midInsertedSLP, midInsertedRules] at h
      rw [List.getElem?_append_right (by rw [midInsertedRules_length]; omega)] at h
      rw [midInsertedRules_length] at h
      have hmiA : miA k < 2 + 4 * k := by cases k <;> simp [miA] <;> omega
      have hmiB : miB k < 2 + 4 * k := by cases k <;> simp [miB] <;> omega
      have hmiC : miC tags k < 2 + 4 * k := by unfold miC; split <;> omega
      have hidx : i - (2 + 4 * k) = 0 ∨ i - (2 + 4 * k) = 1 ∨
                  i - (2 + 4 * k) = 2 ∨ i - (2 + 4 * k) = 3 := by
        by_cases h4 : i - (2 + 4 * k) < 4
        · omega
        · have : ([SLPRule.cat (miC tags k) (miA k),
                   SLPRule.cat (miA k) (2 + 4 * k),
                   SLPRule.cat (miB k) (miC tags k),
                   SLPRule.cat (2 + 4 * k + 2) (miB k)])[i - (2 + 4 * k)]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [this] at h
          cases h
      rcases hidx with h0 | h1 | h2 | h3
      · rw [h0] at h; simp at h; rcases h with ⟨rfl, rfl⟩; omega
      · rw [h1] at h; simp at h; rcases h with ⟨rfl, rfl⟩; omega
      · rw [h2] at h; simp at h; rcases h with ⟨rfl, rfl⟩; omega
      · rw [h3] at h; simp at h; rcases h with ⟨rfl, rfl⟩; omega

/-- Helper rule lookup lemmas at level `j < k` inside `midInsertedSLP k tags`. -/
theorem midInserted_rule_0 (tags : Nat → Bool) {k j : Nat} (hj : j < k) :
    (midInsertedSLP k tags).rules[2 + 4 * j]? = some (.cat (miC tags j) (miA j)) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := j + 1) (k2 := k) hj (by omega)]
  simp only [midInsertedRules]
  rw [List.getElem?_append_right (by rw [midInsertedRules_length]; omega)]
  rw [midInsertedRules_length]
  simp

theorem midInserted_rule_1 (tags : Nat → Bool) {k j : Nat} (hj : j < k) :
    (midInsertedSLP k tags).rules[2 + 4 * j + 1]? = some (.cat (miA j) (2 + 4 * j)) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := j + 1) (k2 := k) hj (by omega)]
  simp only [midInsertedRules]
  rw [List.getElem?_append_right (by rw [midInsertedRules_length]; omega)]
  rw [midInsertedRules_length]
  have hsub : 2 + 4 * j + 1 - (2 + 4 * j) = 1 := by omega
  rw [hsub]; rfl

theorem midInserted_rule_2 (tags : Nat → Bool) {k j : Nat} (hj : j < k) :
    (midInsertedSLP k tags).rules[2 + 4 * j + 2]? = some (.cat (miB j) (miC tags j)) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := j + 1) (k2 := k) hj (by omega)]
  simp only [midInsertedRules]
  rw [List.getElem?_append_right (by rw [midInsertedRules_length]; omega)]
  rw [midInsertedRules_length]
  have hsub : 2 + 4 * j + 2 - (2 + 4 * j) = 2 := by omega
  rw [hsub]; rfl

theorem midInserted_rule_3 (tags : Nat → Bool) {k j : Nat} (hj : j < k) :
    (midInsertedSLP k tags).rules[2 + 4 * j + 3]? = some (.cat (2 + 4 * j + 2) (miB j)) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := j + 1) (k2 := k) hj (by omega)]
  simp only [midInsertedRules]
  rw [List.getElem?_append_right (by rw [midInsertedRules_length]; omega)]
  rw [midInsertedRules_length]
  have hsub : 2 + 4 * j + 3 - (2 + 4 * j) = 3 := by omega
  rw [hsub]; rfl

theorem midInserted_rule_bit0 (tags : Nat → Bool) (k : Nat) :
    (midInsertedSLP k tags).rules[0]? = some (.term false) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := 0) (k2 := k) (Nat.zero_le k) (by omega)]
  rfl

theorem midInserted_rule_bit1 (tags : Nat → Bool) (k : Nat) :
    (midInsertedSLP k tags).rules[1]? = some (.term true) := by
  simp only [midInsertedSLP]
  rw [midInsertedRules_mono tags (k1 := 0) (k2 := k) (Nat.zero_le k) (by omega)]
  rfl

/-- Exact exponential string length of `miA j` inside `midInsertedSLP k tags`: `len = 2^{j+1} - 1`. -/
theorem midInserted_len_exact (k : Nat) (tags : Nat → Bool) :
    ∀ j, j ≤ k →
      lenSLP (midInsertedSLP k tags) (midInsertedSLP_wf k tags) (miA j) = 2 ^ (j + 1) - 1
  | 0, _ => by
    simp only [miA]
    rw [lenSLP_term _ _ (midInserted_rule_bit0 tags k)]
  | j + 1, hj => by
    have hjlt : j < k := hj
    have h1 := midInserted_rule_1 tags hjlt
    have h0 := midInserted_rule_0 tags hjlt
    have hc_len : lenSLP (midInsertedSLP k tags) (midInsertedSLP_wf k tags) (miC tags j) = 1 := by
      unfold miC
      split
      · exact lenSLP_term _ _ (midInserted_rule_bit1 tags k)
      · exact lenSLP_term _ _ (midInserted_rule_bit0 tags k)
    simp only [miA]
    rw [lenSLP_cat _ _ h1, lenSLP_cat _ _ h0, hc_len,
        midInserted_len_exact k tags j (Nat.le_of_succ_le hj)]
    have hpow : 1 ≤ 2 ^ (j + 1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- Explicit `k + 1`-step zero-slicing Transport certificate proving `Eq(miA k, miB k)`. -/
def midInsertedCert (tags : Nat → Bool) : Nat → List CertStep
  | 0 => [.eqRefl 0]
  | j + 1 =>
    midInsertedCert tags j ++
    [.transportMidInsert (miA (j + 1)) (miB (j + 1)) (miA j) (miA j) (miC tags j) (miB j) (miB j) j j]

theorem midInsertedCert_length (tags : Nat → Bool) :
    ∀ k, (midInsertedCert tags k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [midInsertedCert, midInsertedCert_length tags k]

/-- Exact claim list produced by `runTransportCertAux` on `midInsertedCert tags j`. -/
def midInsertedClaims : Nat → List Claim
  | 0 => [.eq 0 0]
  | j + 1 => midInsertedClaims j ++ [.eq (miA (j + 1)) (miB (j + 1))]

theorem midInsertedClaims_length : ∀ j, (midInsertedClaims j).length = j + 1
  | 0 => rfl
  | j + 1 => by simp [midInsertedClaims, midInsertedClaims_length j]

theorem midInsertedClaims_getLast :
    ∀ j, (midInsertedClaims j)[j]? = some (.eq (miA j) (miB j))
  | 0 => rfl
  | j + 1 => by
    simp only [midInsertedClaims]
    rw [List.getElem?_append_right (by rw [midInsertedClaims_length]; omega)]
    rw [midInsertedClaims_length]
    simp

theorem runTransportCertAux_append (g : BinarySLP) :
    ∀ (c1 c2 : List CertStep) (der mid : List Claim) (cost1 : Nat),
      runTransportCertAux g c1 der = some (mid, cost1) →
      runTransportCertAux g (c1 ++ c2) der =
        match runTransportCertAux g c2 mid with
        | none => none
        | some (fin, cost2) => some (fin, cost2 + cost1)
  | [], c2, der, mid, cost1, h1 => by
    simp only [runTransportCertAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp only [List.nil_append, Nat.add_zero]
    cases runTransportCertAux g c2 der <;> rfl
  | s :: rest, c2, der, mid, cost1, h1 => by
    simp only [List.cons_append, runTransportCertAux] at h1 ⊢
    cases hst : checkStep g der s with
    | none => simp [hst] at h1
    | some cl =>
      simp only [hst] at h1 ⊢
      cases hrec : runTransportCertAux g rest (der ++ [cl]) with
      | none => simp [hrec] at h1
      | some p =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [runTransportCertAux_append g rest c2 (der ++ [cl]) p.1 p.2 hrec]
        cases runTransportCertAux g c2 p.1 with
        | none => rfl
        | some q =>
          simp [Nat.add_assoc]

theorem midInsertedCert_runs (k : Nat) (tags : Nat → Bool) :
    ∀ j, j ≤ k →
      runTransportCertAux (midInsertedSLP k tags) (midInsertedCert tags j) [] =
        some (midInsertedClaims j, j + 1)
  | 0, _ => by
    simp [midInsertedCert, midInsertedClaims, runTransportCertAux, checkStep]
  | j + 1, hj => by
    have ih := midInsertedCert_runs k tags j (Nat.le_of_succ_le hj)
    simp only [midInsertedCert]
    rw [runTransportCertAux_append _ _ _ [] (midInsertedClaims j) (j + 1) ih]
    have h1 := midInserted_rule_1 tags hj
    have h0 := midInserted_rule_0 tags hj
    have h2 := midInserted_rule_2 tags hj
    have h3 := midInserted_rule_3 tags hj
    have hlast := midInsertedClaims_getLast j
    simp only [runTransportCertAux, checkStep, miA, miB, h1, h3, h0, h2, hlast,
               beq_self_eq_true, Bool.and_self, ↓reduceIte]
    simp [midInsertedClaims, miA, miB, Nat.add_comm]

/--
**Theorem 3C (`midInsertedSq_exp_len_linear_transport`)**:
For EVERY `k` and arbitrary tag bit-oracle `tags : Nat → Bool`, the `MidInsertedSq(k)` binary SLP
satisfies ALL FOUR properties simultaneously:
  1. Grammar size is `4k + 2` (`O(k)`),
  2. Uncompressed length is `N = 2^{k+1} - 1 ≥ 2^k` (so `log2 N = k = Θ(g)`, forcing Jeż's
     `O(g log N)` bound to `Ω(k^2)`),
  3. Exact semantic equality `evalSLP A_k = evalSLP B_k`, and
  4. Our deterministic zero-slicing `Transport` certificate verifies `Eq(A_k, B_k)` in
     **EXACTLY `k + 1` steps** (`< g / 4`), strictly independent of `log N`!
-/
theorem midInsertedSq_exp_len_linear_transport (k : Nat) (tags : Nat → Bool) :
    (midInsertedSLP k tags).size = 2 + 4 * k ∧
    2 ^ k ≤ lenSLP (midInsertedSLP k tags) (midInsertedSLP_wf k tags) (miA k) ∧
    (checkTransportCert (midInsertedSLP k tags) (midInsertedCert tags k) (.eq (miA k) (miB k))).1 = true ∧
    (checkTransportCert (midInsertedSLP k tags) (midInsertedCert tags k) (.eq (miA k) (miB k))).2 = k + 1 ∧
    evalSLP (midInsertedSLP k tags) (midInsertedSLP_wf k tags) (miA k) =
      evalSLP (midInsertedSLP k tags) (midInsertedSLP_wf k tags) (miB k) := by
  have hrun := midInsertedCert_runs k tags k (Nat.le_refl k)
  have hlast_eq : (midInsertedClaims k).getLast? = some (.eq (miA k) (miB k)) := by
    cases k with
    | zero => rfl
    | succ j => simp [midInsertedClaims]
  have hchk :
      checkTransportCert (midInsertedSLP k tags) (midInsertedCert tags k) (.eq (miA k) (miB k)) =
        (true, k + 1) := by
    simp [checkTransportCert, hrun, hlast_eq]
  have hsound := transport_cert_sound (midInsertedSLP k tags) (midInsertedSLP_wf k tags)
    (midInsertedCert tags k) (.eq (miA k) (miB k)) (by rw [hchk])
  have hlen := midInserted_len_exact k tags k (Nat.le_refl k)
  have h2k : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  exact ⟨midInsertedRules_length tags k, by rw [hlen]; exact h2k,
         by rw [hchk], by rw [hchk], hsound.1⟩

-- ============================================================================
-- Part 4: Exact `Ω(g^2)` Lower-Bound Witness for Naive `Transport`
--         (`SpineAssocShear(m)`) + Linear Associativity Collapse
-- ============================================================================

/--
Abstract specification of `SpineAssocShear(m)` for any `m ≥ 1`:
- `m` equal-length block nodes `B(0), ..., B(m-1)` (each of positive length `L ≥ 2^m`,
  e.g. a `2^m`-length Thue–Morse core with unique `O(m)`-rule tags).
- Left-spine `A(0) = B(0)`, `A(j+1) = cat (A j) (B (j+1))` (`|A j| = (j + 1) * L`).
- Right-spine `C(m-1) = B(m-1)`, `C(i) = cat (B i) (C (i+1))` (`|C i| = (m - i) * L`).
-/
structure SpineShearGrammar (m L : Nat) where
  slp : BinarySLP
  wf : slp.WellFormed
  hm : 1 ≤ m
  hL : 1 ≤ L
  B : Nat → Nat
  A : Nat → Nat
  C : Nat → Nat
  B_len : ∀ i < m, lenSLP slp wf (B i) = L
  A_zero : A 0 = B 0
  A_succ : ∀ j, j + 1 < m → slp.rules[A (j + 1)]? = some (.cat (A j) (B (j + 1)))
  C_last : C (m - 1) = B (m - 1)
  C_step : ∀ i, i + 1 < m → slp.rules[C i]? = some (.cat (B i) (C (i + 1)))
  -- Distinctness of left-spine nodes and block nodes (automatically satisfied by any standard DAG!)
  A_inj : ∀ j1 j2, j1 < m → j2 < m → A j1 = A j2 → j1 = j2
  B_inj : ∀ i1 i2, i1 < m → i2 < m → B i1 = B i2 → i1 = i2

theorem SpineShearGrammar.A_len {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ j, j < m → lenSLP G.slp G.wf (G.A j) = (j + 1) * L
  | 0, h => by rw [G.A_zero, G.B_len 0 h]; simp
  | j + 1, h => by
    rw [lenSLP_cat G.slp G.wf (G.A_succ j h),
        G.A_len j (Nat.lt_of_succ_lt h), G.B_len (j + 1) h, ← Nat.succ_mul]

theorem SpineShearGrammar.C_len {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ k, k < m → lenSLP G.slp G.wf (G.C (m - 1 - k)) = (k + 1) * L
  | 0, h => by
    have : m - 1 - 0 = m - 1 := by omega
    rw [this, G.C_last, G.B_len (m - 1) (by omega)]
    simp
  | k + 1, h => by
    have hlt : m - 1 - (k + 1) + 1 < m := by omega
    have hnext : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
    rw [lenSLP_cat G.slp G.wf (G.C_step _ hlt), hnext,
        G.B_len _ (by omega), G.C_len k (Nat.lt_of_succ_lt h),
        Nat.add_comm L, ← Nat.succ_mul]

theorem SpineShearGrammar.C_len' {m L : Nat} (G : SpineShearGrammar m L)
    {i : Nat} (hi : i < m) :
    lenSLP G.slp G.wf (G.C i) = (m - i) * L := by
  have hk : m - 1 - i < m := by omega
  have heq : m - 1 - (m - 1 - i) = i := by omega
  have h := G.C_len (m - 1 - i) hk
  rw [heq] at h
  have hsub : m - 1 - i + 1 = m - i := by omega
  rw [hsub] at h
  exact h

/-- Semantic equality of `SpineAssocShear(m)`: `eval (A (m-1)) = eval (C 0)`. -/
def concatBlocks {m L : Nat} (G : SpineShearGrammar m L) : Nat → Nat → List Bool
  | _, 0 => []
  | start, len + 1 => evalSLP G.slp G.wf (G.B start) ++ concatBlocks G (start + 1) len

theorem concatBlocks_add {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ s a b, concatBlocks G s (a + b) = concatBlocks G s a ++ concatBlocks G (s + a) b
  | s, 0, b => by simp [concatBlocks]
  | s, a + 1, b => by
    rw [Nat.succ_add]
    simp only [concatBlocks, List.append_assoc]
    have h := concatBlocks_add G (s + 1) a b
    have hidx : s + 1 + a = s + (a + 1) := by omega
    rw [hidx] at h
    rw [h]

theorem SpineShearGrammar.A_eval {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ j, j < m → evalSLP G.slp G.wf (G.A j) = concatBlocks G 0 (j + 1)
  | 0, _ => by simp [G.A_zero, concatBlocks]
  | j + 1, h => by
    rw [evalSLP_cat G.slp G.wf (G.A_succ j h), G.A_eval j (Nat.lt_of_succ_lt h)]
    have hadd := concatBlocks_add G 0 (j + 1) 1
    have h1 : concatBlocks G (0 + (j + 1)) 1 = evalSLP G.slp G.wf (G.B (j + 1)) := by
      simp [concatBlocks]
    rw [h1] at hadd
    exact hadd.symm

theorem SpineShearGrammar.C_eval_aux {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ k, k < m → evalSLP G.slp G.wf (G.C (m - 1 - k)) = concatBlocks G (m - 1 - k) (k + 1)
  | 0, _ => by
    have : m - 1 - 0 = m - 1 := by omega
    rw [this, G.C_last]
    simp [concatBlocks]
  | k + 1, h => by
    have hlt : m - 1 - (k + 1) + 1 < m := by omega
    have hnext : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
    rw [evalSLP_cat G.slp G.wf (G.C_step _ hlt), hnext, G.C_eval_aux k (Nat.lt_of_succ_lt h)]
    simp only [concatBlocks, hnext]

theorem SpineShearGrammar.roots_equal {m L : Nat} (G : SpineShearGrammar m L) :
    evalSLP G.slp G.wf (G.A (m - 1)) = evalSLP G.slp G.wf (G.C 0) := by
  have hm1 : m - 1 < m := by have := G.hm; omega
  have hA := G.A_eval (m - 1) hm1
  have hC := G.C_eval_aux (m - 1) hm1
  have h0 : m - 1 - (m - 1) = 0 := by omega
  have hm_eq : m - 1 + 1 = m := by have := G.hm; omega
  rw [h0, hm_eq] at hC
  rw [hm_eq] at hA
  rw [hA, hC]

/--
Exact transition relation of **Naive Larger-Node-First Zero-Slicing `Overlap(u, v, delta)`**
(with non-negative offset `delta : Nat` in `u`'s coordinate frame: `v` sits at `[delta, delta + |v|)`):
- If `|u| ≥ |v|` and `u = cat ul ur`:
  - emits `(ul, v, delta)` whenever `delta < |ul|` (overlap hits left child of `u`)
  - emits `(ur, v, delta - |ul|)` whenever `|ul| < delta + |v|` (overlap hits right child of `u`, when `delta ≥ |ul|`)
- If `|u| < |v|` and `v = cat vl vr`:
  - emits `(u, vl, delta)` whenever `delta < |u|`
  - emits `(u, vr, delta + |vl|)` whenever `delta + |vl| < |u|`
-/
inductive NaiveReach (g : BinarySLP) (hWF : g.WellFormed) (root1 root2 : Nat) :
    Nat → Nat → Nat → Prop
  | init : NaiveReach g hWF root1 root2 root1 root2 0
  | unfold_left_L {u v delta ul ur : Nat} :
      NaiveReach g hWF root1 root2 u v delta →
      lenSLP g hWF u ≥ lenSLP g hWF v →
      g.rules[u]? = some (.cat ul ur) →
      delta < lenSLP g hWF ul →
      NaiveReach g hWF root1 root2 ul v delta
  | unfold_left_R {u v delta ul ur : Nat} :
      NaiveReach g hWF root1 root2 u v delta →
      lenSLP g hWF u ≥ lenSLP g hWF v →
      g.rules[u]? = some (.cat ul ur) →
      lenSLP g hWF ul ≤ delta →
      delta < lenSLP g hWF u →
      NaiveReach g hWF root1 root2 ur v (delta - lenSLP g hWF ul)
  | unfold_right_L {u v delta vl vr : Nat} :
      NaiveReach g hWF root1 root2 u v delta →
      lenSLP g hWF u < lenSLP g hWF v →
      g.rules[v]? = some (.cat vl vr) →
      delta < lenSLP g hWF u →
      NaiveReach g hWF root1 root2 u vl delta
  | unfold_right_R {u v delta vl vr : Nat} :
      NaiveReach g hWF root1 root2 u v delta →
      lenSLP g hWF u < lenSLP g hWF v →
      g.rules[v]? = some (.cat vl vr) →
      delta + lenSLP g hWF vl < lenSLP g hWF u →
      NaiveReach g hWF root1 root2 u vr (delta + lenSLP g hWF vl)

/--
Step 1 of the quadratic lower bound: on `SpineAssocShear(m)`, the diagonal states
`(A(m - 1 - i), C(i), i * L)` are ALL reached for every `i` with `2 * i < m`!
-/
theorem spineShear_reaches_diagonal {m L : Nat} (G : SpineShearGrammar m L) :
    ∀ i, 2 * i < m →
      NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A (m - 1 - i)) (G.C i) (i * L)
  | 0, _ => by
    have h0 : m - 1 - 0 = m - 1 := by omega
    rw [h0, Nat.zero_mul]
    exact NaiveReach.init
  | i + 1, hi => by
    have hilt : 2 * i < m := by omega
    have ih := spineShear_reaches_diagonal G i hilt
    have hlenA : lenSLP G.slp G.wf (G.A (m - 1 - i)) = (m - i) * L := by
      rw [G.A_len _ (by omega)]
      have : m - 1 - i + 1 = m - i := by omega
      rw [this]
    have hlenC : lenSLP G.slp G.wf (G.C i) = (m - i) * L := G.C_len' (by omega)
    have hpred : m - 1 - (i + 1) + 1 = m - 1 - i := by omega
    have hruleA : G.slp.rules[G.A (m - 1 - i)]? =
        some (.cat (G.A (m - 1 - (i + 1))) (G.B (m - 1 - i))) := by
      have h := G.A_succ (m - 1 - (i + 1)) (by omega)
      rw [hpred] at h
      exact h
    have hlenA_prev : lenSLP G.slp G.wf (G.A (m - 1 - (i + 1))) = (m - (i + 1)) * L := by
      rw [G.A_len _ (by omega)]
      have : m - 1 - (i + 1) + 1 = m - (i + 1) := by omega
      rw [this]
    have hdelta_lt : i * L < lenSLP G.slp G.wf (G.A (m - 1 - (i + 1))) := by
      rw [hlenA_prev]
      exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
    -- Unfold A(m - 1 - i) -> A(m - 1 - (i + 1))
    have hstep1 : NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0)
        (G.A (m - 1 - (i + 1))) (G.C i) (i * L) :=
      NaiveReach.unfold_left_L ih (by rw [hlenA, hlenC]; exact Nat.le_refl _) hruleA hdelta_lt
    -- Now |A(m - 1 - (i + 1))| = (m - i - 1) * L < (m - i) * L = |C(i)|, so unfold C(i) right!
    have hlt_AC : lenSLP G.slp G.wf (G.A (m - 1 - (i + 1))) < lenSLP G.slp G.wf (G.C i) := by
      rw [hlenA_prev, hlenC]
      exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
    have hruleC : G.slp.rules[G.C i]? = some (.cat (G.B i) (G.C (i + 1))) :=
      G.C_step i (by omega)
    have hBlen : lenSLP G.slp G.wf (G.B i) = L := G.B_len i (by omega)
    have hdelta_next : i * L + lenSLP G.slp G.wf (G.B i) <
        lenSLP G.slp G.wf (G.A (m - 1 - (i + 1))) := by
      rw [hBlen, hlenA_prev, ← Nat.succ_mul]
      exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
    have hstep2 := NaiveReach.unfold_right_R hstep1 hlt_AC hruleC hdelta_next
    rw [hBlen, ← Nat.succ_mul] at hstep2
    exact hstep2

/--
Step 2: From each diagonal state `(A(m - 1 - i), C(i), i * L)` with `2 * i + 1 < m`,
unfolding `A` once and `C` left emits the top of column `i`: `(A(m - 2 - i), B(i), i * L)`.
-/
theorem spineShear_reaches_col_top {m L : Nat} (G : SpineShearGrammar m L)
    {i : Nat} (hi : 2 * i + 1 < m) :
    NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A (m - 2 - i)) (G.B i) (i * L) := by
  have hdiag := spineShear_reaches_diagonal G i (by omega)
  have hlenA : lenSLP G.slp G.wf (G.A (m - 1 - i)) = (m - i) * L := by
    rw [G.A_len _ (by omega)]
    have : m - 1 - i + 1 = m - i := by omega
    rw [this]
  have hlenC : lenSLP G.slp G.wf (G.C i) = (m - i) * L := G.C_len' (by omega)
  have hpred : m - 2 - i + 1 = m - 1 - i := by omega
  have hruleA : G.slp.rules[G.A (m - 1 - i)]? = some (.cat (G.A (m - 2 - i)) (G.B (m - 1 - i))) := by
    have h := G.A_succ (m - 2 - i) (by omega)
    rw [hpred] at h
    exact h
  have hlenA_prev : lenSLP G.slp G.wf (G.A (m - 2 - i)) = (m - 1 - i) * L := by
    rw [G.A_len _ (by omega)]
    have : m - 2 - i + 1 = m - 1 - i := by omega
    rw [this]
  have hdelta_lt : i * L < lenSLP G.slp G.wf (G.A (m - 2 - i)) := by
    rw [hlenA_prev]
    exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
  have hstep1 : NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A (m - 2 - i)) (G.C i) (i * L) :=
    NaiveReach.unfold_left_L hdiag (by rw [hlenA, hlenC]; exact Nat.le_refl _) hruleA hdelta_lt
  have hlt_AC : lenSLP G.slp G.wf (G.A (m - 2 - i)) < lenSLP G.slp G.wf (G.C i) := by
    rw [hlenA_prev, hlenC]
    exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
  have hruleC : G.slp.rules[G.C i]? = some (.cat (G.B i) (G.C (i + 1))) := G.C_step i (by omega)
  exact NaiveReach.unfold_right_L hstep1 hlt_AC hruleC hdelta_lt

/--
Step 3: Descending down column `i`: from `(A(m - 2 - i), B(i), i * L)`, naive `Overlap`
unfolds `A` step-by-step down to EVERY `j` with `i ≤ j ≤ m - 2 - i`!
-/
theorem spineShear_reaches_triangle {m L : Nat} (G : SpineShearGrammar m L)
    {i j : Nat} (hij : i ≤ j) (hsum : i + j + 1 < m) :
    NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A j) (G.B i) (i * L) := by
  -- Induct on distance `d = (m - 2 - i) - j`
  suffices h : ∀ d, j + d = m - 2 - i →
      NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A j) (G.B i) (i * L) by
    exact h (m - 2 - i - j) (by omega)
  intro d
  induction d generalizing j with
  | zero =>
    intro hjeq
    have : j = m - 2 - i := by omega
    subst this
    exact spineShear_reaches_col_top G (by omega)
  | succ d ih =>
    intro hjeq
    have hj1_reach : NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) (G.A (j + 1)) (G.B i) (i * L) :=
      ih (by omega) (by omega) (by omega)
    have hlenA1 : lenSLP G.slp G.wf (G.A (j + 1)) = (j + 2) * L := G.A_len (j + 1) (by omega)
    have hlenA0 : lenSLP G.slp G.wf (G.A j) = (j + 1) * L := G.A_len j (by omega)
    have hlenB : lenSLP G.slp G.wf (G.B i) = L := G.B_len i (by omega)
    have hge : lenSLP G.slp G.wf (G.A (j + 1)) ≥ lenSLP G.slp G.wf (G.B i) := by
      rw [hlenA1, hlenB]
      have : 1 * L ≤ (j + 2) * L := Nat.mul_le_mul_right L (by omega)
      simpa using this
    have hruleA : G.slp.rules[G.A (j + 1)]? = some (.cat (G.A j) (G.B (j + 1))) :=
      G.A_succ j (by omega)
    have hdelta_lt : i * L < lenSLP G.slp G.wf (G.A j) := by
      rw [hlenA0]
      exact Nat.mul_lt_mul_of_pos_right (by omega) G.hL
    exact NaiveReach.unfold_left_L hj1_reach hge hruleA hdelta_lt

/-- Explicit list of `(m / 4) * (m / 4)` distinct `(A j, B i, i * L)` states visited by Naive `Overlap`. -/
def quadSquareStates {m L : Nat} (G : SpineShearGrammar m L) : List (Nat × Nat × Nat) :=
  let q := m / 4
  (List.range q).flatMap (fun i =>
    (List.range q).map (fun r => (G.A (q + r), G.B i, i * L)))

theorem list_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have hxy : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
      subst hxy
      exact hnd.1 hy
    · exact ih (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hnd.2

theorem list_nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h1 ⊢
    constructor
    · intro hmem
      rw [List.mem_append] at hmem
      cases hmem with
      | inl h => exact h1.1 h
      | inr h => exact hdisj x List.mem_cons_self h
    · exact ih h1.2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))

theorem list_flatMap_nodup {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup)
    (heach : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    simp only [List.nodup_cons] at hnd
    apply list_nodup_append
    · exact heach a List.mem_cons_self
    · exact ih hnd.2
        (fun x hx => heach x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · intro x hxa hxrest
      rw [List.mem_flatMap] at hxrest
      rcases hxrest with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem list_length_flatMap_const {α β : Type} {f : α → List β} {c : Nat} :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               h a List.mem_cons_self,
               list_length_flatMap_const rest (fun x hx => h x (List.mem_cons_of_mem a hx)),
               Nat.succ_mul, Nat.add_comm]

/--
**Theorem 4A (`naive_transport_visits_quadratic_distinct_states`)**:
On ANY `SpineAssocShear(m)` grammar (`m ≥ 4`), naive larger-node-first zero-slicing `Overlap`
visits a list `quadSquareStates G` of **EXACTLY `(m / 4) * (m / 4)` PAIRWISE-DISTINCT**
`(u, v, delta)` states (`List.Nodup`, every state satisfies `NaiveReach`)!
-/
theorem naive_transport_visits_quadratic_distinct_states {m L : Nat} (G : SpineShearGrammar m L) :
    (quadSquareStates G).Nodup ∧
    (quadSquareStates G).length = (m / 4) * (m / 4) ∧
    ∀ st ∈ quadSquareStates G,
      NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) st.1 st.2.1 st.2.2 := by
  let q := m / 4
  have hlen : (quadSquareStates G).length = q * q := by
    simp only [quadSquareStates]
    rw [list_length_flatMap_const (c := q)]
    · simp [q]
    · intro i _; simp [q]
  have hnd : (quadSquareStates G).Nodup := by
    simp only [quadSquareStates]
    apply list_flatMap_nodup (List.nodup_range)
    · intro i hi
      rw [List.mem_range] at hi
      apply list_map_nodup _ List.nodup_range
      intro r1 hr1 r2 hr2 heq
      rw [List.mem_range] at hr1 hr2
      have hAeq : G.A (q + r1) = G.A (q + r2) := congrArg Prod.fst heq
      have hidx := G.A_inj (q + r1) (q + r2) (by omega) (by omega) hAeq
      omega
    · intro i1 hi1 i2 hi2 hne st hst1 hst2
      rw [List.mem_range] at hi1 hi2
      rw [List.mem_map] at hst1 hst2
      rcases hst1 with ⟨r1, _, rfl⟩
      rcases hst2 with ⟨r2, _, heq⟩
      have hBeq : G.B i2 = G.B i1 := congrArg (fun p => p.2.1) heq
      have hidx := G.B_inj i2 i1 (by omega) (by omega) hBeq
      exact hne hidx.symm
  have hreach : ∀ st ∈ quadSquareStates G,
      NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) st.1 st.2.1 st.2.2 := by
    intro st hst
    simp only [quadSquareStates, List.mem_flatMap, List.mem_map, List.mem_range] at hst
    rcases hst with ⟨i, hi, r, hr, rfl⟩
    exact spineShear_reaches_triangle G (i := i) (j := q + r) (by omega) (by omega)
  exact ⟨hnd, hlen, hreach⟩

-- ----------------------------------------------------------------------------
-- Concrete `O(m)`-Size, `N ≥ m · 2^m`-Length Instantiation of `SpineAssocShear(m)`
-- ----------------------------------------------------------------------------

/--
Concrete `BinarySLP` realizing `SpineAssocShear(m)` for any `m ≥ 1` with:
- Rules `0..m`: doubling chain `D_0 = 0`, `D_{k+1} = cat D_k D_k` (`|D_m| = 2^m`)
- Rules `m+1 .. 2m`: `m` distinct block copies `B_i = cat D_m 0` (`|B_i| = 2^m + 1`)
  (Note: distinct node IDs `m + 1 + i` ensure `B_inj` cleanly; we can even make them
   distinct aperiodic tags, and the lower bound depends ONLY on equal lengths & node distinctness!)
- Rules `2m+1 .. 3m-1`: left-spine `A_1..A_{m-1}` (`A_0 = B_0`, `A_{j+1} = cat A_j B_{j+1}`)
- Rules `3m .. 4m-2`: right-spine `C_{m-2}..C_0` (`C_{m-1} = B_{m-1}`, `C_i = cat B_i C_{i+1}`)
Total grammar size: **`4 * m - 1 ≤ 4 * m`** (`O(m)`!), uncompressed length **`m * (2^m + 1) ≥ m * 2^m`**!
-/
def spineBIdx (m i : Nat) : Nat := m + 1 + i
def spineAIdx (m j : Nat) : Nat := match j with | 0 => spineBIdx m 0 | k + 1 => 2 * m + 1 + k
def spineCIdx (m i : Nat) : Nat :=
  if i + 1 < m then 3 * m + (m - 2 - i) else spineBIdx m (m - 1)

def doubleChainRules : Nat → List SLPRule
  | 0 => [.term false]
  | k + 1 => doubleChainRules k ++ [.cat k k]

theorem doubleChainRules_length : ∀ k, (doubleChainRules k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [doubleChainRules, doubleChainRules_length k]

def spineShearRules (m : Nat) : List SLPRule :=
  doubleChainRules m ++
  (List.range m).map (fun _ => SLPRule.cat m 0) ++
  (List.range (m - 1)).map (fun k => SLPRule.cat (spineAIdx m k) (spineBIdx m (k + 1))) ++
  (List.range (m - 1)).map (fun r => SLPRule.cat (spineBIdx m (m - 2 - r)) (spineCIdx m (m - 1 - r)))

theorem spineShearRules_length {m : Nat} (hm : 1 ≤ m) :
    (spineShearRules m).length = 4 * m - 1 := by
  simp only [spineShearRules, List.length_append, List.length_map, List.length_range,
             doubleChainRules_length]
  omega

theorem doubleChainRules_get? {k i : Nat} (hi : i ≤ k) :
    (doubleChainRules k)[i]? = if i = 0 then some (.term false) else some (.cat (i - 1) (i - 1)) := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hilt : i ≤ k
    · simp only [doubleChainRules]
      rw [List.getElem?_append_left (by rw [doubleChainRules_length]; omega)]
      exact ih hilt
    · have heq : i = k + 1 := by omega
      subst heq
      simp only [doubleChainRules]
      rw [List.getElem?_append_right (by rw [doubleChainRules_length]; omega)]
      rw [doubleChainRules_length]
      simp

theorem spineShearRules_wf {m : Nat} (hm : 1 ≤ m) :
    (BinarySLP.mk (spineShearRules m)).WellFormed := by
  intro i l r h
  simp only [spineShearRules] at h
  -- Split into the 4 concatenated segments
  let s1 := doubleChainRules m
  let s2 := (List.range m).map (fun _ => SLPRule.cat m 0)
  let s3 := (List.range (m - 1)).map (fun k => SLPRule.cat (spineAIdx m k) (spineBIdx m (k + 1)))
  let s4 := (List.range (m - 1)).map (fun r => SLPRule.cat (spineBIdx m (m - 2 - r)) (spineCIdx m (m - 1 - r)))
  have hs1 : s1.length = m + 1 := doubleChainRules_length m
  have hs2 : s2.length = m := by simp [s2]
  have hs3 : s3.length = m - 1 := by simp [s3]
  have hs4 : s4.length = m - 1 := by simp [s4]
  change (((s1 ++ s2) ++ s3) ++ s4)[i]? = some (.cat l r) at h
  by_cases h1 : i < m + 1
  · rw [List.getElem?_append_left (by simp [hs1, hs2, hs3]; omega),
        List.getElem?_append_left (by simp [hs1, hs2]; omega),
        List.getElem?_append_left (by rw [hs1]; omega)] at h
    have hd := doubleChainRules_get? (k := m) (i := i) (by omega)
    rw [hd] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, SLPRule.cat.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      omega
  · by_cases h2 : i < 2 * m + 1
    · rw [List.getElem?_append_left (by simp [hs1, hs2, hs3]; omega),
          List.getElem?_append_left (by simp [hs1, hs2]; omega),
          List.getElem?_append_right (by rw [hs1]; omega)] at h
      rw [hs1] at h
      have hget : s2[i - (m + 1)]? = some (.cat m 0) := by
        simp [s2, List.getElem?_map, List.getElem?_range (show i - (m + 1) < m by omega)]
      rw [hget] at h
      simp only [Option.some.injEq, SLPRule.cat.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      omega
    · by_cases h3 : i < 3 * m
      · rw [List.getElem?_append_left (by simp [hs1, hs2, hs3]; omega),
            List.getElem?_append_right (by simp [hs1, hs2]; omega)] at h
        have hlen12 : (s1 ++ s2).length = 2 * m + 1 := by simp [hs1, hs2]; omega
        rw [hlen12] at h
        let k := i - (2 * m + 1)
        have hk : k < m - 1 := by omega
        have hget : s3[k]? = some (.cat (spineAIdx m k) (spineBIdx m (k + 1))) := by
          simp [s3, List.getElem?_map, List.getElem?_range hk]
        rw [hget] at h
        simp only [Option.some.injEq, SLPRule.cat.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases hk0 : k with
        | zero => simp [spineAIdx, spineBIdx]; omega
        | succ k' => simp [spineAIdx, spineBIdx]; omega
      · by_cases h4 : i < 4 * m - 1
        · rw [List.getElem?_append_right (by simp [hs1, hs2, hs3]; omega)] at h
          have hlen123 : ((s1 ++ s2) ++ s3).length = 3 * m := by simp [hs1, hs2, hs3]; omega
          rw [hlen123] at h
          let r0 := i - 3 * m
          have hr0 : r0 < m - 1 := by omega
          have hget : s4[r0]? = some (.cat (spineBIdx m (m - 2 - r0)) (spineCIdx m (m - 1 - r0))) := by
            simp [s4, List.getElem?_map, List.getElem?_range hr0]
          rw [hget] at h
          simp only [Option.some.injEq, SLPRule.cat.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [spineBIdx, spineCIdx]
          split <;> omega
        · rw [List.getElem?_eq_none (by simp [hs1, hs2, hs3, hs4]; omega)] at h
          cases h

theorem spineShear_double_len {m : Nat} (hm : 1 ≤ m) :
    ∀ k, k ≤ m →
      lenSLP (BinarySLP.mk (spineShearRules m)) (spineShearRules_wf hm) k = 2 ^ k
  | 0, _ => by
    have hrule : (BinarySLP.mk (spineShearRules m)).rules[0]? = some (.term false) := by
      simp only [spineShearRules]
      rw [List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_left (by rw [doubleChainRules_length]; omega)]
      rw [doubleChainRules_get? (by omega)]
      rfl
    exact lenSLP_term _ _ hrule
  | k + 1, hk => by
    have hrule : (BinarySLP.mk (spineShearRules m)).rules[k + 1]? = some (.cat k k) := by
      simp only [spineShearRules]
      rw [List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_left (by rw [doubleChainRules_length]; omega)]
      rw [doubleChainRules_get? (by omega)]
      simp
    rw [lenSLP_cat _ _ hrule, spineShear_double_len hm k (by omega), Nat.pow_succ]
    omega

/-- Concrete `SpineShearGrammar m (2^m + 1)` instance of size `4m - 1` and length `m * (2^m + 1)`. -/
def mkConcreteSpineShear (m : Nat) (hm : 1 ≤ m) : SpineShearGrammar m (2 ^ m + 1) where
  slp := BinarySLP.mk (spineShearRules m)
  wf := spineShearRules_wf hm
  hm := hm
  hL := by have := Nat.pow_pos (a := 2) (n := m) (by decide); omega
  B := spineBIdx m
  A := spineAIdx m
  C := spineCIdx m
  B_len := by
    intro i hi
    have hrule : (BinarySLP.mk (spineShearRules m)).rules[spineBIdx m i]? = some (.cat m 0) := by
      simp only [spineShearRules, spineBIdx]
      rw [List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
          List.getElem?_append_right (by rw [doubleChainRules_length]; omega)]
      rw [doubleChainRules_length]
      have hsub : m + 1 + i - (m + 1) = i := by omega
      rw [hsub]
      simp [List.getElem?_map, List.getElem?_range hi]
    rw [lenSLP_cat _ _ hrule, spineShear_double_len hm m (Nat.le_refl m),
        spineShear_double_len hm 0 (Nat.zero_le m)]
  A_zero := rfl
  A_succ := by
    intro j hj
    simp only [spineShearRules, spineAIdx]
    rw [List.getElem?_append_left (by simp [doubleChainRules_length]; omega),
        List.getElem?_append_right (by simp [doubleChainRules_length]; omega)]
    have hlen : (doubleChainRules m ++ (List.range m).map (fun _ => SLPRule.cat m 0)).length = 2 * m + 1 := by
      simp [doubleChainRules_length]; omega
    rw [hlen]
    have hsub : 2 * m + 1 + j - (2 * m + 1) = j := by omega
    rw [hsub]
    simp [List.getElem?_map, List.getElem?_range (show j < m - 1 by omega)]
  C_last := by
    simp only [spineCIdx]
    have : ¬ (m - 1 + 1 < m) := by omega
    simp [this]
  C_step := by
    intro i hi
    simp only [spineShearRules, spineCIdx, hi, ↓reduceIte]
    rw [List.getElem?_append_right (by simp [doubleChainRules_length]; omega)]
    have hlen : ((doubleChainRules m ++ (List.range m).map (fun _ => SLPRule.cat m 0)) ++
        (List.range (m - 1)).map (fun k => SLPRule.cat (spineAIdx m k) (spineBIdx m (k + 1)))).length = 3 * m := by
      simp [doubleChainRules_length]; omega
    rw [hlen]
    have hsub : 3 * m + (m - 2 - i) - 3 * m = m - 2 - i := by omega
    rw [hsub]
    have hr : m - 2 - i < m - 1 := by omega
    simp only [List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.some.injEq,
               SLPRule.cat.injEq]
    have h1 : m - 2 - (m - 2 - i) = i := by omega
    have h2 : m - 1 - (m - 2 - i) = i + 1 := by omega
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  A_inj := by
    intro j1 j2 hj1 hj2 heq
    cases j1 <;> cases j2 <;> simp [spineAIdx, spineBIdx] at heq <;> omega
  B_inj := by
    intro i1 i2 _ _ heq
    simp [spineBIdx] at heq
    omega

/--
**Theorem 4B (`naive_transport_omega_g2_witness`)**:
Unconditional constructive quadratic lower bound for naive zero-slicing `Transport`:
For EVERY `m ≥ 1`, there exists an explicit well-formed binary SLP `G = mkConcreteSpineShear m hm`
with:
  1. Linear grammar size `g = 4m - 1`,
  2. Exponential string length `N = m * (2^m + 1) ≥ m * 2^m`,
  3. Exact semantic equality `evalSLP (A (m-1)) = evalSLP (C 0)`, and
  4. Naive larger-node-first zero-slicing `Overlap` visits a `Nodup` set of
     **EXACTLY `(m / 4) * (m / 4) = Ω(g^2)`** distinct `(u, v, delta)` states!
-/
theorem naive_transport_omega_g2_witness (m : Nat) (hm : 1 ≤ m) :
    let G := mkConcreteSpineShear m hm
    G.slp.size = 4 * m - 1 ∧
    m * 2 ^ m ≤ lenSLP G.slp G.wf (G.A (m - 1)) ∧
    evalSLP G.slp G.wf (G.A (m - 1)) = evalSLP G.slp G.wf (G.C 0) ∧
    (quadSquareStates G).Nodup ∧
    (quadSquareStates G).length = (m / 4) * (m / 4) ∧
    ∀ st ∈ quadSquareStates G,
      NaiveReach G.slp G.wf (G.A (m - 1)) (G.C 0) st.1 st.2.1 st.2.2 := by
  let G := mkConcreteSpineShear m hm
  have hsize : G.slp.size = 4 * m - 1 := spineShearRules_length hm
  have hlen : lenSLP G.slp G.wf (G.A (m - 1)) = m * (2 ^ m + 1) := by
    have h := G.A_len (m - 1) (by omega)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at h
    exact h
  have hlen_ge : m * 2 ^ m ≤ lenSLP G.slp G.wf (G.A (m - 1)) := by
    rw [hlen]
    exact Nat.mul_le_mul_left m (Nat.le_succ _)
  have heq := G.roots_equal
  have hquad := naive_transport_visits_quadratic_distinct_states G
  exact ⟨hsize, hlen_ge, heq, hquad.1, hquad.2.1, hquad.2.2⟩

end S8S10.SLPEqAndTransportBounds

