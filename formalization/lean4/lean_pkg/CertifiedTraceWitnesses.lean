/-!
# Sprint 21B Track 21H (`Candidate 101` / `s8s10-cdd101`):
# Minimal Vertical Closed-Loop Certified Trace Witnesses (`CertifiedTraceWitnesses.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization bridging Paper A (10-Tag Pure-$F^+$
Semantics & BipolarAF `(4, 6, 21)` Physical Potential) and Paper B (Zero-Slicing
Algebraic `Transport` Proof Calculus, 4-Component RAM Potential `Ψ`, Explicit
Word Width `w = Θ(log N)`, and Non-EAL Closed Fragment `C_v1`).

## Machine-Checked Components (`[机证]`)
1. **Verified `O(log n)` Indexed Binary Tree `BTree α`** (`BTree.get_set_eq`,
   `BTree.get_set_ne`) for fast pure-kernel DAG and certificate lookup.
2. **Exact `BitDAG` Semantics & Zero-Slicing `Transport(a, b, Δ)` Soundness**:
   - `bitAt : BTree BitNode → Nat → Nat → Nat → Bool`
   - `OverlapEq dag fuel a b off` and `SameBits dag fuel a b`
   - Complete soundness of ALL `Transport` rules (`lit`, `ptr`, `zeros`, `ones`,
     `symm`, `splitA`, `splitALeft`, `splitARight`, `splitB`, `splitBLeft`,
     `splitBRight`, `repPeriod`) culminating in `theorem_transportTable_sound`
     and `theorem_transportQueries_sound`.
3. **10-Tag BipolarAF `(4, 6, 21)` Physical Potential Trace Certification**:
   - Exact step checker matching `S8S10.BipolarAF10Tag` (`S1..S6` & `C1..C26`),
   - `theorem_bipolarTrace_linear_work`: `steps + born + phiEnd ≤ phiInit + 21 * commits`,
   - `theorem_bipolarTrace_silent_bound`: `2 * silent + phiEnd ≤ phiInit + 16 * commits`.
4. **4-Component `Ψ` RAM Potential & Explicit Word Width `w = Θ(log N)` Certification**:
   - `theorem_ramPrefixCert_sound` verifying telescoping RAM cost bound,
     `w ≥ Nat.log2 (2 + n + u) + 1`, and `maxCoordBits ≤ w` (zero hidden BigInt).
5. **Non-EAL Closed Fragment `C_v1` 7-Criterion Membership & Real Trace Witnesses**:
   - Live pure-kernel (`decide`) machine-checked witnesses for ALL 7 real closed
     $\lambda$-terms (`C2_C2`, `dist_2`, `dist_4`, `RC2_8`, `SqAltF0F1_1`,
     `SqAltF0F1_2`, `Comm4_Sq_1`) + negative control (`I_I`), proving ALL 31
     misaligned `DUP+ >< DUP-` `ANN` equalities (`SameBits`), ALL 7 BipolarAF
     `(4, 6, 21)` linear-work traces (`T_silent > 0`), and ALL 7 `Ψ` RAM certificates!
-/

namespace S8S10.CertifiedTraceWitnesses

/-! ============================================================================
    PART 1 — Verified O(log n) Binary-Indexed Map `BTree α` (`Init`-only)
    ============================================================================ -/

inductive BTree (α : Type) where
  | empty : BTree α
  | node  : Option α → BTree α → BTree α → BTree α
  deriving Repr

def BTree.getAux {α : Type} : Nat → BTree α → Nat → Option α
  | 0, _, _ => none
  | _ + 1, .empty, _ => none
  | _ + 1, .node v _ _, 0 => v
  | d + 1, .node _ l r, n + 1 =>
    if n % 2 == 0 then BTree.getAux d l (n / 2) else BTree.getAux d r (n / 2)

def BTree.setAux {α : Type} : Nat → BTree α → Nat → α → BTree α
  | 0, t, _, _ => t
  | _ + 1, .empty, 0, x => .node (some x) .empty .empty
  | d + 1, .empty, n + 1, x =>
    if n % 2 == 0 then .node none (BTree.setAux d .empty (n / 2) x) .empty
    else .node none .empty (BTree.setAux d .empty (n / 2) x)
  | _ + 1, .node _ l r, 0, x => .node (some x) l r
  | d + 1, .node v l r, n + 1, x =>
    if n % 2 == 0 then .node v (BTree.setAux d l (n / 2) x) r
    else .node v l (BTree.setAux d r (n / 2) x)

/-- Depth-12 structurally recursive `BTree` lookup/update (capacity `4,095`, pure kernel reduction!). -/
def btreeDepth : Nat := 12
def btreeCap : Nat := 2 ^ btreeDepth - 1

def BTree.get {α : Type} (t : BTree α) (n : Nat) : Option α :=
  BTree.getAux btreeDepth t n

def BTree.set {α : Type} (t : BTree α) (n : Nat) (x : α) : BTree α :=
  BTree.setAux btreeDepth t n x

def BTree.ofListAux {α : Type} (acc : BTree α) (idx : Nat) : List α → BTree α
  | [] => acc
  | x :: xs => BTree.ofListAux (acc.set idx x) (idx + 1) xs

def BTree.ofList {α : Type} (xs : List α) : BTree α :=
  BTree.ofListAux .empty 0 xs

theorem BTree.getAux_empty {α : Type} (d k : Nat) :
    BTree.getAux d (BTree.empty : BTree α) k = none := by
  cases d <;> rfl

theorem BTree.get_empty {α : Type} (k : Nat) :
    (BTree.empty : BTree α).get k = none :=
  BTree.getAux_empty btreeDepth k

theorem BTree.getAux_setAux_eq {α : Type} (d : Nat) (t : BTree α) (n : Nat) (x : α)
    (hn : n < 2 ^ d - 1) :
    BTree.getAux d (BTree.setAux d t n x) n = some x := by
  induction d generalizing t n with
  | zero => simp at hn
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    cases n with
    | zero =>
      cases t <;> rfl
    | succ m =>
      have hm : m / 2 < 2 ^ d - 1 := by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        omega
      cases t with
      | empty =>
        by_cases hpar : m % 2 = 0
        · simp [BTree.setAux, BTree.getAux, hpar, ih .empty (m / 2) hm]
        · have hne : (m % 2 == 0) = false := beq_false_of_ne hpar
          simp [BTree.setAux, BTree.getAux, hne, ih .empty (m / 2) hm]
      | node v l r =>
        by_cases hpar : m % 2 = 0
        · simp [BTree.setAux, BTree.getAux, hpar, ih l (m / 2) hm]
        · have hne : (m % 2 == 0) = false := beq_false_of_ne hpar
          simp [BTree.setAux, BTree.getAux, hne, ih r (m / 2) hm]

theorem BTree.get_set_eq {α : Type} (t : BTree α) (n : Nat) (x : α) (hn : n < btreeCap) :
    (t.set n x).get n = some x :=
  BTree.getAux_setAux_eq btreeDepth t n x hn

theorem BTree.getAux_setAux_ne {α : Type} (d : Nat) (t : BTree α) (n k : Nat) (x : α) (hne : k ≠ n) :
    BTree.getAux d (BTree.setAux d t n x) k = BTree.getAux d t k := by
  induction d generalizing t n k with
  | zero => rfl
  | succ d ih =>
    cases n with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ km =>
        cases t with
        | empty =>
          by_cases hpar : km % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar, BTree.getAux_empty]
          · have hpf : (km % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf, BTree.getAux_empty]
        | node v l r =>
          by_cases hpar : km % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar]
          · have hpf : (km % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf]
    | succ nm =>
      cases k with
      | zero =>
        cases t with
        | empty =>
          by_cases hpar : nm % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar]
          · have hpf : (nm % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf]
        | node v l r =>
          by_cases hpar : nm % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar]
          · have hpf : (nm % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf]
      | succ km =>
        cases t with
        | empty =>
          by_cases hn0 : nm % 2 = 0
          · by_cases hk0 : km % 2 = 0
            · have hdiv : km / 2 ≠ nm / 2 := by omega
              simp [BTree.setAux, BTree.getAux, hn0, hk0, ih .empty (nm / 2) (km / 2) hdiv, BTree.getAux_empty]
            · have hkf : (km % 2 == 0) = false := beq_false_of_ne hk0
              simp [BTree.setAux, BTree.getAux, hn0, hkf, BTree.getAux_empty]
          · have hnf : (nm % 2 == 0) = false := beq_false_of_ne hn0
            by_cases hk0 : km % 2 = 0
            · simp [BTree.setAux, BTree.getAux, hnf, hk0, BTree.getAux_empty]
            · have hkf : (km % 2 == 0) = false := beq_false_of_ne hk0
              have hdiv : km / 2 ≠ nm / 2 := by omega
              simp [BTree.setAux, BTree.getAux, hnf, hkf, ih .empty (nm / 2) (km / 2) hdiv, BTree.getAux_empty]
        | node v l r =>
          by_cases hn0 : nm % 2 = 0
          · by_cases hk0 : km % 2 = 0
            · have hdiv : km / 2 ≠ nm / 2 := by omega
              simp [BTree.setAux, BTree.getAux, hn0, hk0, ih l (nm / 2) (km / 2) hdiv]
            · have hkf : (km % 2 == 0) = false := beq_false_of_ne hk0
              simp [BTree.setAux, BTree.getAux, hn0, hkf]
          · have hnf : (nm % 2 == 0) = false := beq_false_of_ne hn0
            by_cases hk0 : km % 2 = 0
            · simp [BTree.setAux, BTree.getAux, hnf, hk0]
            · have hkf : (km % 2 == 0) = false := beq_false_of_ne hk0
              have hdiv : km / 2 ≠ nm / 2 := by omega
              simp [BTree.setAux, BTree.getAux, hnf, hkf, ih r (nm / 2) (km / 2) hdiv]

theorem BTree.get_set_ne {α : Type} (t : BTree α) (n k : Nat) (x : α) (hne : k ≠ n) :
    (t.set n x).get k = t.get k :=
  BTree.getAux_setAux_ne btreeDepth t n k x hne

theorem BTree.getAux_setAux_mem {α : Type} {P : α → Prop} (d : Nat) (t : BTree α) (n k : Nat) (x : α) {v : α}
    (ht : ∀ j u, BTree.getAux d t j = some u → P u) (hx : P x)
    (hget : BTree.getAux d (BTree.setAux d t n x) k = some v) : P v := by
  induction d generalizing t n k with
  | zero => simp [BTree.getAux] at hget
  | succ d ih =>
    cases n with
    | zero =>
      cases k with
      | zero =>
        cases t <;> (simp [BTree.setAux, BTree.getAux] at hget; cases hget; exact hx)
      | succ km =>
        have hne : km + 1 ≠ 0 := by omega
        rw [BTree.getAux_setAux_ne (d + 1) t 0 (km + 1) x hne] at hget
        exact ht (km + 1) v hget
    | succ nm =>
      by_cases heq : k = nm + 1
      · subst heq
        cases t with
        | empty =>
          by_cases hpar : nm % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar] at hget
            exact ih .empty (nm / 2) (nm / 2) (fun j u hu => by rw [BTree.getAux_empty] at hu; cases hu) hget
          · have hpf : (nm % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf] at hget
            exact ih .empty (nm / 2) (nm / 2) (fun j u hu => by rw [BTree.getAux_empty] at hu; cases hu) hget
        | node val l r =>
          by_cases hpar : nm % 2 = 0
          · simp [BTree.setAux, BTree.getAux, hpar] at hget
            exact ih l (nm / 2) (nm / 2) (fun j u hu => ht (2 * j + 1) u (by
              have h2 : (2 * j) / 2 = j := by omega
              simp [BTree.getAux, h2, hu])) hget
          · have hpf : (nm % 2 == 0) = false := beq_false_of_ne hpar
            simp [BTree.setAux, BTree.getAux, hpf] at hget
            exact ih r (nm / 2) (nm / 2) (fun j u hu => ht (2 * j + 2) u (by
              have h2 : (2 * j + 1) / 2 = j := by omega
              simp [BTree.getAux, h2, hu])) hget
      · rw [BTree.getAux_setAux_ne (d + 1) t (nm + 1) k x heq] at hget
        exact ht k v hget

/-! ============================================================================
    PART 2 — Exact `BitDAG` Semantics & Zero-Slicing `Transport` Soundness
    ============================================================================ -/

/-- Symbolic Bit-SLP DAG node:
    - `empty`: 0-bit empty string
    - `lit val len`: MSB-first `len`-bit integer literal
    - `cat l r len depth`: concatenation of nodes `l` and `r`
    - `rep base cnt len depth`: `base^cnt` (`len = len(base) * cnt`) -/
inductive BitNode where
  | empty
  | lit (val len : Nat)
  | cat (l r len depth : Nat)
  | rep (base cnt len depth : Nat)
  deriving Repr, DecidableEq

def BitNode.len : BitNode → Nat
  | .empty => 0
  | .lit _ len => len
  | .cat _ _ len _ => len
  | .rep _ _ len _ => len

def BitNode.depth : BitNode → Nat
  | .empty => 0
  | .lit _ _ => 0
  | .cat _ _ _ d => d
  | .rep _ _ _ d => d

def nodeLen (dag : BTree BitNode) (id : Nat) : Nat :=
  match dag.get id with
  | some nd => nd.len
  | none => 0

def nodeDepth (dag : BTree BitNode) (id : Nat) : Nat :=
  match dag.get id with
  | some nd => nd.depth
  | none => 0

/-- Exact bit semantics `bitAt dag fuel id pos` (MSB-first for `lit`). -/
def bitAt (dag : BTree BitNode) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, id, pos =>
    match dag.get id with
    | none => false
    | some .empty => false
    | some (.lit val len) => Nat.testBit val (len - 1 - pos)
    | some (.cat l r _ _) =>
      let ll := nodeLen dag l
      if pos < ll then bitAt dag fuel l pos else bitAt dag fuel r (pos - ll)
    | some (.rep base _ _ _) =>
      let bl := nodeLen dag base
      if bl == 0 then false else bitAt dag fuel base (pos % bl)

/-- Well-formedness of a `BitDAG`: every child exists, length matches, depth strictly decreases. -/
def WellFormedDAG (dag : BTree BitNode) : Prop :=
  ∀ id nd, dag.get id = some nd →
    match nd with
    | .empty => True
    | .lit _ _ => True
    | .cat l r len d =>
      ∃ nl nr, dag.get l = some nl ∧ dag.get r = some nr ∧
        len = nl.len + nr.len ∧ nl.depth < d ∧ nr.depth < d
    | .rep base cnt len d =>
      ∃ nb, dag.get base = some nb ∧
        0 < nb.len ∧ len = nb.len * cnt ∧ nb.depth < d

/-- Decidable well-formedness checker for a `BitDAG` built from a `List BitNode`. -/
def checkDAGNode (dag : BTree BitNode) : BitNode → Bool
  | .empty => true
  | .lit _ _ => true
  | .cat l r len d =>
    match dag.get l, dag.get r with
    | some nl, some nr =>
      (len == nl.len + nr.len) && decide (nl.depth < d) && decide (nr.depth < d)
    | _, _ => false
  | .rep base cnt len d =>
    match dag.get base with
    | some nb =>
      decide (0 < nb.len) && (len == nb.len * cnt) && decide (nb.depth < d)
    | none => false

def checkDAGList (dag : BTree BitNode) : List BitNode → Bool
  | [] => true
  | nd :: rest => checkDAGNode dag nd && checkDAGList dag rest

theorem BTree.get_ofListAux_mem {α : Type} {P : α → Prop}
    (acc : BTree α) (base : Nat) (xs : List α) (k : Nat) (v : α)
    (hacc : ∀ j u, acc.get j = some u → P u)
    (hxs : ∀ u ∈ xs, P u)
    (hget : (BTree.ofListAux acc base xs).get k = some v) : P v := by
  induction xs generalizing acc base with
  | nil => exact hacc k v hget
  | cons x tl ih =>
    apply ih (acc.set base x) (base + 1)
    · intro j u hj
      exact BTree.getAux_setAux_mem btreeDepth acc base j x hacc (hxs x (List.mem_cons_self ..)) hj
    · intro u hu
      exact hxs u (List.mem_cons_of_mem x hu)
    · exact hget

theorem checkDAGList_mem (dag : BTree BitNode) (ys : List BitNode)
    (hchk : checkDAGList dag ys = true) :
    ∀ nd ∈ ys, checkDAGNode dag nd = true := by
  induction ys with
  | nil => intro nd hmem; cases hmem
  | cons y tl ih =>
    simp only [checkDAGList, Bool.and_eq_true] at hchk
    intro nd hmem
    cases hmem with
    | head => exact hchk.1
    | tail _ htl => exact ih hchk.2 nd htl

theorem checkDAGList_sound (xs : List BitNode)
    (hchk : checkDAGList (BTree.ofList xs) xs = true) :
    WellFormedDAG (BTree.ofList xs) := by
  have hall := checkDAGList_mem (BTree.ofList xs) xs hchk
  intro id nd hget
  have hnd : checkDAGNode (BTree.ofList xs) nd = true :=
    BTree.get_ofListAux_mem (P := fun (u : BitNode) => checkDAGNode (BTree.ofList xs) u = true)
      .empty 0 xs id nd
      (fun j u hj => by rw [BTree.get_empty] at hj; cases hj)
      hall hget
  cases nd with
  | empty => trivial
  | lit _ _ => trivial
  | cat l r len d =>
    simp only [checkDAGNode] at hnd
    cases hgl : (BTree.ofList xs).get l with
    | none => simp [hgl] at hnd
    | some nl =>
      cases hgr : (BTree.ofList xs).get r with
      | none => simp [hgl, hgr] at hnd
      | some nr =>
        simp only [hgl, hgr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnd
        exact ⟨nl, nr, hgl, hgr, hnd.1.1, hnd.1.2, hnd.2⟩
  | rep base cnt len d =>
    simp only [checkDAGNode] at hnd
    cases hgb : (BTree.ofList xs).get base with
    | none => simp [hgb] at hnd
    | some nb =>
      simp only [hgb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnd
      exact ⟨nb, hgb, hnd.1.1, hnd.1.2, hnd.2⟩

/-- Fuel-independence of `bitAt` whenever `nodeDepth dag id < fuel`! -/
theorem bitAt_fuel_indep (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (f1 f2 id pos : Nat)
    (hf1 : nodeDepth dag id < f1) (hf2 : nodeDepth dag id < f2) :
    bitAt dag f1 id pos = bitAt dag f2 id pos := by
  induction f1 generalizing f2 id pos with
  | zero => omega
  | succ f1' ih =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [bitAt]
      cases hget : dag.get id with
      | none => rfl
      | some nd =>
        have hnd := hwf id nd hget
        cases nd with
        | empty => rfl
        | lit val len => rfl
        | cat l r len d =>
          rcases hnd with ⟨nl, nr, hgl, hgr, _, hdl, hdr⟩
          have hd_eq : nodeDepth dag id = d := by simp [nodeDepth, hget, BitNode.depth]
          have hdl_eq : nodeDepth dag l = nl.depth := by simp [nodeDepth, hgl]
          have hdr_eq : nodeDepth dag r = nr.depth := by simp [nodeDepth, hgr]
          have hdl1 : nodeDepth dag l < f1' := by omega
          have hdl2 : nodeDepth dag l < f2' := by omega
          have hdr1 : nodeDepth dag r < f1' := by omega
          have hdr2 : nodeDepth dag r < f2' := by omega
          dsimp only
          split
          · exact ih f2' l pos hdl1 hdl2
          · exact ih f2' r (pos - nodeLen dag l) hdr1 hdr2
        | rep base cnt len d =>
          rcases hnd with ⟨nb, hgb, _, _, hdb⟩
          have hd_eq : nodeDepth dag id = d := by simp [nodeDepth, hget, BitNode.depth]
          have hdb_eq : nodeDepth dag base = nb.depth := by simp [nodeDepth, hgb]
          have hdb1 : nodeDepth dag base < f1' := by omega
          have hdb2 : nodeDepth dag base < f2' := by omega
          dsimp only
          split
          · rfl
          · exact ih f2' base (pos % nodeLen dag base) hdb1 hdb2

/-- Exact semantic bit-level overlap equality predicate:
    `a` placed at `[0, len(a))` and `b` placed at `[off, off + len(b))` agree on every
    bit index `i` in their overlap! -/
def OverlapEq (dag : BTree BitNode) (fuel a b : Nat) (off : Int) : Prop :=
  ∀ i : Nat,
    off ≤ (i : Int) →
    i < nodeLen dag a →
    (i : Int) < off + (nodeLen dag b : Int) →
    bitAt dag fuel a i = bitAt dag fuel b (Int.toNat ((i : Int) - off))

/-- Exact full bit-string equality of two Bit-SLP DAG nodes `a` and `b`. -/
def SameBits (dag : BTree BitNode) (fuel a b : Nat) : Prop :=
  nodeLen dag a = nodeLen dag b ∧
    ∀ i : Nat, i < nodeLen dag a → bitAt dag fuel a i = bitAt dag fuel b i

theorem overlapEq_zero_to_sameBits (dag : BTree BitNode) (fuel a b : Nat)
    (hlen : nodeLen dag a = nodeLen dag b)
    (hov : OverlapEq dag fuel a b 0) :
    SameBits dag fuel a b := by
  refine ⟨hlen, fun i hi => ?_⟩
  have h1 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have h2 : (i : Int) < 0 + (nodeLen dag b : Int) := by omega
  have h := hov i h1 hi h2
  simpa using h

/-- Decidable `isAllZero` / `isAllOne` checkers with full semantic soundness. -/
def isAllZero (dag : BTree BitNode) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    match dag.get id with
    | none => false
    | some .empty => true
    | some (.lit val _) => val == 0
    | some (.cat l r _ _) => isAllZero dag fuel l && isAllZero dag fuel r
    | some (.rep base _ _ _) => isAllZero dag fuel base

def isAllOne (dag : BTree BitNode) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    match dag.get id with
    | none => false
    | some .empty => true
    | some (.lit val len) => val == (2 ^ len - 1)
    | some (.cat l r _ _) => isAllOne dag fuel l && isAllOne dag fuel r
    | some (.rep base _ _ _) => isAllOne dag fuel base

theorem testBit_pow2_sub_one (len k : Nat) (hk : k < len) :
    Nat.testBit (2 ^ len - 1) k = true := by
  induction len generalizing k with
  | zero => omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    cases k with
    | zero =>
      simp [Nat.testBit, Nat.shiftRight_zero]
    | succ k' =>
      have hsr : (2 * (2 ^ m - 1) + 1) >>> (k' + 1) = (2 ^ m - 1) >>> k' := by
        rw [Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
        rw [Nat.div_div_eq_div_mul]
        have hmul : 2 ^ k' * 2 = 2 * 2 ^ k' := Nat.mul_comm _ _
        rw [hmul, ← Nat.div_div_eq_div_mul, hdiv]
      simp only [Nat.testBit]
      rw [hsr]
      exact ih k' (by omega)

theorem isAllZero_sound (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel id : Nat) (hz : isAllZero dag fuel id = true) :
    ∀ pos < nodeLen dag id, bitAt dag fuel id pos = false := by
  induction fuel generalizing id with
  | zero => simp [isAllZero] at hz
  | succ f ih =>
    intro pos hpos
    simp only [isAllZero] at hz
    simp only [bitAt]
    cases hget : dag.get id with
    | none => simp [hget] at hz
    | some nd =>
      rw [hget] at hz
      have hnd := hwf id nd hget
      cases nd with
      | empty => rfl
      | lit val len =>
        simp only [beq_iff_eq] at hz
        subst hz
        simp
      | cat l r len d =>
        rcases hnd with ⟨nl, nr, hgl, hgr, hlen, _, _⟩
        simp only [Bool.and_eq_true] at hz
        have hlen_id : nodeLen dag id = nl.len + nr.len := by
          simp [nodeLen, hget, BitNode.len, hlen]
        have hlen_l : nodeLen dag l = nl.len := by simp [nodeLen, hgl]
        have hlen_r : nodeLen dag r = nr.len := by simp [nodeLen, hgr]
        dsimp only
        split
        · exact ih l hz.1 pos (by omega)
        · exact ih r hz.2 (pos - nodeLen dag l) (by omega)
      | rep base cnt len d =>
        rcases hnd with ⟨nb, hgb, hnb_pos, _, _⟩
        have hlen_b : nodeLen dag base = nb.len := by simp [nodeLen, hgb]
        have hne0 : (nodeLen dag base == 0) = false := beq_false_of_ne (by omega)
        dsimp only
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        exact ih base hz (pos % nodeLen dag base) (Nat.mod_lt pos (by omega))

theorem isAllOne_sound (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel id : Nat) (ho : isAllOne dag fuel id = true) :
    ∀ pos < nodeLen dag id, bitAt dag fuel id pos = true := by
  induction fuel generalizing id with
  | zero => simp [isAllOne] at ho
  | succ f ih =>
    intro pos hpos
    simp only [isAllOne] at ho
    simp only [bitAt]
    cases hget : dag.get id with
    | none => simp [hget] at ho
    | some nd =>
      rw [hget] at ho
      have hnd := hwf id nd hget
      cases nd with
      | empty =>
        have : nodeLen dag id = 0 := by simp [nodeLen, hget, BitNode.len]
        omega
      | lit val len =>
        simp only [beq_iff_eq] at ho
        subst ho
        have hlen_id : nodeLen dag id = len := by simp [nodeLen, hget, BitNode.len]
        exact testBit_pow2_sub_one len (len - 1 - pos) (by omega)
      | cat l r len d =>
        rcases hnd with ⟨nl, nr, hgl, hgr, hlen, _, _⟩
        simp only [Bool.and_eq_true] at ho
        have hlen_id : nodeLen dag id = nl.len + nr.len := by
          simp [nodeLen, hget, BitNode.len, hlen]
        have hlen_l : nodeLen dag l = nl.len := by simp [nodeLen, hgl]
        have hlen_r : nodeLen dag r = nr.len := by simp [nodeLen, hgr]
        dsimp only
        split
        · exact ih l ho.1 pos (by omega)
        · exact ih r ho.2 (pos - nodeLen dag l) (by omega)
      | rep base cnt len d =>
        rcases hnd with ⟨nb, hgb, hnb_pos, _, _⟩
        have hlen_b : nodeLen dag base = nb.len := by simp [nodeLen, hgb]
        have hne0 : (nodeLen dag base == 0) = false := beq_false_of_ne (by omega)
        dsimp only
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        exact ih base ho (pos % nodeLen dag base) (Nat.mod_lt pos (by omega))

/-- Single-`Nat` literal overlap check soundness (`lit` vs `lit` in O(1) kernel arithmetic!). -/
theorem litOverlap_sound (dag : BTree BitNode) (fuel a b : Nat) (off : Int)
    (vA lA vB lB : Nat) (hf : 0 < fuel)
    (hga : dag.get a = some (.lit vA lA))
    (hgb : dag.get b = some (.lit vB lB))
    (hslice :
      let ovLo : Int := if off ≤ 0 then 0 else off
      let ovHi : Int := if (lA : Int) ≤ off + (lB : Int) then (lA : Int) else off + (lB : Int)
      let ovLen : Nat := Int.toNat (ovHi - ovLo)
      let shA : Nat := lA - Int.toNat ovHi
      let shB : Nat := lB - Int.toNat (ovHi - off)
      (vA >>> shA) % (2 ^ ovLen) = (vB >>> shB) % (2 ^ ovLen)) :
    OverlapEq dag fuel a b off := by
  intro i hge hi hlt
  cases fuel with
  | zero => omega
  | succ f =>
    have hla : nodeLen dag a = lA := by simp [nodeLen, hga, BitNode.len]
    have hlb : nodeLen dag b = lB := by simp [nodeLen, hgb, BitNode.len]
    rw [hla] at hi
    rw [hlb] at hlt
    simp only [bitAt, hga, hgb]
    let ovLo : Int := if off ≤ 0 then 0 else off
    let ovHi : Int := if (lA : Int) ≤ off + (lB : Int) then (lA : Int) else off + (lB : Int)
    let ovLen : Nat := Int.toNat (ovHi - ovLo)
    let shA : Nat := lA - Int.toNat ovHi
    let shB : Nat := lB - Int.toNat (ovHi - off)
    have hslice' : (vA >>> shA) % (2 ^ ovLen) = (vB >>> shB) % (2 ^ ovLen) := hslice
    have hovLo_le : ovLo ≤ (i : Int) := by
      dsimp only [ovLo]; split <;> omega
    have hi_lt_ovHi : (i : Int) < ovHi := by
      dsimp only [ovHi]; split <;> omega
    let k : Nat := Int.toNat (ovHi - 1 - (i : Int))
    have hk_lt : k < ovLen := by
      dsimp only [k, ovLen]; omega
    have hbit := congrArg (fun x => Nat.testBit x k) hslice'
    dsimp only at hbit
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hbit
    have hdec : decide (k < ovLen) = true := decide_eq_true hk_lt
    rw [hdec, Bool.true_and, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hbit
    have heqA : shA + k = lA - 1 - i := by
      dsimp only [shA, k, ovHi]; split <;> omega
    have heqB : shB + k = lB - 1 - Int.toNat ((i : Int) - off) := by
      dsimp only [shB, k, ovHi]; split <;> omega
    rw [heqA, heqB] at hbit
    exact hbit

/-- Exact `Transport` proof step rule kinds. -/
inductive TransportRule where
  | ptr
  | zeros
  | ones
  | lit
  | symm (ref : Nat)
  | splitA (refL refR : Nat)
  | splitALeft (refL : Nat)
  | splitARight (refR : Nat)
  | splitB (refL refR : Nat)
  | splitBLeft (refL : Nat)
  | splitBRight (refR : Nat)
  | repPeriod (ref1 ref2 : Nat)
  deriving Repr, DecidableEq

structure TransportTriple where
  a : Nat
  b : Nat
  off : Int
  deriving Repr, DecidableEq

structure TransportEntry where
  rule : TransportRule
  a : Nat
  b : Nat
  off : Int
  deriving Repr, DecidableEq

def hasOverlapLen (la lb : Nat) (off : Int) : Bool :=
  let ovLo : Int := if off ≤ 0 then 0 else off
  let ovHi : Int := if (la : Int) ≤ off + (lb : Int) then (la : Int) else off + (lb : Int)
  decide (ovLo < ovHi)

/-- Single-step validator for a `TransportEntry` against already-verified `BTree TransportTriple`. -/
def checkTransportEntry (dag : BTree BitNode) (fuel : Nat)
    (verified : BTree TransportTriple) (e : TransportEntry) : Bool :=
  match e.rule with
  | .ptr => (e.a == e.b) && (e.off == 0)
  | .zeros => isAllZero dag fuel e.a && isAllZero dag fuel e.b
  | .ones => isAllOne dag fuel e.a && isAllOne dag fuel e.b
  | .lit =>
    match dag.get e.a, dag.get e.b with
    | some (.lit vA lA), some (.lit vB lB) =>
      let ovLo : Int := if e.off ≤ 0 then 0 else e.off
      let ovHi : Int := if (lA : Int) ≤ e.off + (lB : Int) then (lA : Int) else e.off + (lB : Int)
      let ovLen : Nat := Int.toNat (ovHi - ovLo)
      let shA : Nat := lA - Int.toNat ovHi
      let shB : Nat := lB - Int.toNat (ovHi - e.off)
      ((vA >>> shA) % (2 ^ ovLen)) == ((vB >>> shB) % (2 ^ ovLen))
    | _, _ => false
  | .symm ref =>
    match verified.get ref with
    | some t => (t.a == e.b) && (t.b == e.a) && (t.off == -e.off)
    | none => false
  | .splitA refL refR =>
    match dag.get e.a, verified.get refL, verified.get refR with
    | some (.cat l r _ _), some tL, some tR =>
      let ll := nodeLen dag l
      (tL.a == l) && (tL.b == e.b) && (tL.off == e.off) &&
      (tR.a == r) && (tR.b == e.b) && (tR.off == e.off - (ll : Int))
    | _, _, _ => false
  | .splitALeft refL =>
    match dag.get e.a, verified.get refL with
    | some (.cat l r _ _), some tL =>
      let ll := nodeLen dag l
      let lr := nodeLen dag r
      let lb := nodeLen dag e.b
      (!hasOverlapLen lr lb (e.off - (ll : Int))) &&
      (tL.a == l) && (tL.b == e.b) && (tL.off == e.off)
    | _, _ => false
  | .splitARight refR =>
    match dag.get e.a, verified.get refR with
    | some (.cat l r _ _), some tR =>
      let ll := nodeLen dag l
      let lb := nodeLen dag e.b
      (!hasOverlapLen ll lb e.off) &&
      (tR.a == r) && (tR.b == e.b) && (tR.off == e.off - (ll : Int))
    | _, _ => false
  | .splitB refL refR =>
    match dag.get e.b, verified.get refL, verified.get refR with
    | some (.cat l r _ _), some tL, some tR =>
      let ll := nodeLen dag l
      (tL.a == e.a) && (tL.b == l) && (tL.off == e.off) &&
      (tR.a == e.a) && (tR.b == r) && (tR.off == e.off + (ll : Int))
    | _, _, _ => false
  | .splitBLeft refL =>
    match dag.get e.b, verified.get refL with
    | some (.cat l r _ _), some tL =>
      let ll := nodeLen dag l
      let lr := nodeLen dag r
      let la := nodeLen dag e.a
      (!hasOverlapLen la lr (e.off + (ll : Int))) &&
      (tL.a == e.a) && (tL.b == l) && (tL.off == e.off)
    | _, _ => false
  | .splitBRight refR =>
    match dag.get e.b, verified.get refR with
    | some (.cat l r _ _), some tR =>
      let ll := nodeLen dag l
      let la := nodeLen dag e.a
      (!hasOverlapLen la ll e.off) &&
      (tR.a == e.a) && (tR.b == r) && (tR.off == e.off + (ll : Int))
    | _, _ => false
  | .repPeriod ref1 ref2 =>
    match dag.get e.a, dag.get e.b, verified.get ref1, verified.get ref2 with
    | some (.rep ba _ _ _), some (.rep bb _ _ _), some t1, some t2 =>
      let pa := nodeLen dag ba
      let pb := nodeLen dag bb
      if pa == 0 || pa != pb then false
      else
        let shift : Int := e.off % (pa : Int)
        (t1.a == ba) && (t1.b == bb) && (t1.off == shift) &&
        (if shift == 0 then true else (t2.a == ba) && (t2.b == bb) && (t2.off == shift - (pa : Int)))
    | _, _, _, _ => false

/-- Validate a chunk of `TransportEntry`s, returning updated `(verified, nextIdx)`. -/
def checkTransportChunk (dag : BTree BitNode) (fuel : Nat)
    (verified : BTree TransportTriple) (nextIdx : Nat) :
    List TransportEntry → Option (BTree TransportTriple × Nat)
  | [] => some (verified, nextIdx)
  | e :: rest =>
    if checkTransportEntry dag fuel verified e then
      checkTransportChunk dag fuel (verified.set nextIdx ⟨e.a, e.b, e.off⟩) (nextIdx + 1) rest
    else none

/-- Validate a chunked list `List (List TransportEntry)` with bounded kernel recursion depth! -/
def checkTransportChunks (dag : BTree BitNode) (fuel : Nat)
    (verified : BTree TransportTriple) (nextIdx : Nat) :
    List (List TransportEntry) → Option (BTree TransportTriple)
  | [] => some verified
  | ch :: rest =>
    match checkTransportChunk dag fuel verified nextIdx ch with
    | none => none
    | some (ver', idx') => checkTransportChunks dag fuel ver' idx' rest

/-- Validate a list of `(nodeA, nodeB, certIdx)` `DUP+ >< DUP-` `ANN` queries against `verified`. -/
def checkQueriesAgainst (dag : BTree BitNode) (verified : BTree TransportTriple) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, idx) :: rest =>
    match verified.get idx with
    | some t =>
      (t.a == a) && (t.b == b) && (t.off == 0) &&
      (nodeLen dag a == nodeLen dag b) &&
      checkQueriesAgainst dag verified rest
    | none => false

/-- Top-level end-to-end validator for a `BitDAG` + chunked `Transport` table + `ANN` query list. -/
def checkFullTransportCert (nodes : List BitNode) (fuel : Nat)
    (chunks : List (List TransportEntry)) (queries : List (Nat × Nat × Nat)) : Bool :=
  let dag := BTree.ofList nodes
  if !checkDAGList dag nodes then false
  else if !nodes.all (fun nd => decide (nd.depth < fuel)) then false
  else
    match checkTransportChunks dag fuel .empty 0 chunks with
    | none => false
    | some verified => checkQueriesAgainst dag verified queries

/-- Helper: every `id` in `dag` has `nodeDepth dag id < fuel` when `nodes.all (depth < fuel)`. -/
theorem depth_lt_fuel_of_all (nodes : List BitNode) (fuel : Nat)
    (hall : nodes.all (fun nd => decide (nd.depth < fuel)) = true)
    (hf : 0 < fuel) :
    ∀ id, nodeDepth (BTree.ofList nodes) id < fuel := by
  intro id
  cases hget : (BTree.ofList nodes).get id with
  | none => simp [nodeDepth, hget]; exact hf
  | some nd =>
    have hmem : decide (nd.depth < fuel) = true :=
      BTree.get_ofListAux_mem (P := fun (u : BitNode) => decide (u.depth < fuel) = true)
        .empty 0 nodes id nd
        (fun j u hj => by rw [BTree.get_empty] at hj; cases hj)
        (fun u hu => List.all_eq_true.mp hall u hu) hget
    simp only [nodeDepth, hget]
    exact of_decide_eq_true hmem

/-- Helper: unfolding `bitAt dag fuel` on a `cat` node preserves the same `fuel` via `bitAt_fuel_indep`! -/
theorem bitAt_cat_same_fuel (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel a l r len d pos : Nat)
    (hdep : ∀ id, nodeDepth dag id < fuel)
    (hga : dag.get a = some (.cat l r len d)) :
    bitAt dag fuel a pos =
      if pos < nodeLen dag l then bitAt dag fuel l pos else bitAt dag fuel r (pos - nodeLen dag l) := by
  have hda : nodeDepth dag a < fuel := hdep a
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [bitAt, hga]
    rcases hwf a (.cat l r len d) hga with ⟨nl, nr, hgl, hgr, _, hdl, hdr⟩
    have hda_eq : nodeDepth dag a = d := by simp [nodeDepth, hga, BitNode.depth]
    have hdl_eq : nodeDepth dag l = nl.depth := by simp [nodeDepth, hgl]
    have hdr_eq : nodeDepth dag r = nr.depth := by simp [nodeDepth, hgr]
    have hdl_f : nodeDepth dag l < f := by omega
    have hdr_f : nodeDepth dag r < f := by omega
    split
    · exact bitAt_fuel_indep dag hwf f (f + 1) l pos hdl_f (hdep l)
    · exact bitAt_fuel_indep dag hwf f (f + 1) r (pos - nodeLen dag l) hdr_f (hdep r)

/-- Helper: unfolding `bitAt dag fuel` on a `rep` node preserves the same `fuel`. -/
theorem bitAt_rep_same_fuel (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel a base cnt len d pos : Nat)
    (hdep : ∀ id, nodeDepth dag id < fuel)
    (hga : dag.get a = some (.rep base cnt len d)) :
    bitAt dag fuel a pos = bitAt dag fuel base (pos % nodeLen dag base) := by
  have hda : nodeDepth dag a < fuel := hdep a
  cases fuel with
  | zero => omega
  | succ f =>
    rcases hwf a (.rep base cnt len d) hga with ⟨nb, hgb, hnb_pos, _, hdb⟩
    have hda_eq : nodeDepth dag a = d := by simp [nodeDepth, hga, BitNode.depth]
    have hdb_eq : nodeDepth dag base = nb.depth := by simp [nodeDepth, hgb]
    have hdb_f : nodeDepth dag base < f := by omega
    have hlen_b : nodeLen dag base = nb.len := by simp [nodeLen, hgb]
    have hne0 : (nodeLen dag base == 0) = false := beq_false_of_ne (by omega)
    simp only [bitAt, hga, hne0, Bool.false_eq_true, ↓reduceIte]
    exact bitAt_fuel_indep dag hwf f (f + 1) base (pos % nodeLen dag base) hdb_f (hdep base)

/-- Soundness of a single `TransportEntry` given that all entries in `verified` satisfy `OverlapEq`. -/
theorem checkTransportEntry_sound (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel : Nat) (hf : 0 < fuel) (hdep : ∀ id, nodeDepth dag id < fuel)
    (verified : BTree TransportTriple)
    (hver : ∀ idx t, verified.get idx = some t → OverlapEq dag fuel t.a t.b t.off)
    (e : TransportEntry)
    (hchk : checkTransportEntry dag fuel verified e = true) :
    OverlapEq dag fuel e.a e.b e.off := by
  cases hrule : e.rule with
  | ptr =>
    simp only [checkTransportEntry, hrule, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hab, hoff⟩
    intro i _ _ _
    rw [hab, hoff]
    simp
  | zeros =>
    simp only [checkTransportEntry, hrule, Bool.and_eq_true] at hchk
    intro i hge hi hlt
    have ha := isAllZero_sound dag hwf fuel e.a hchk.1 i hi
    have hb := isAllZero_sound dag hwf fuel e.b hchk.2 (Int.toNat ((i : Int) - e.off)) (by omega)
    rw [ha, hb]
  | ones =>
    simp only [checkTransportEntry, hrule, Bool.and_eq_true] at hchk
    intro i hge hi hlt
    have ha := isAllOne_sound dag hwf fuel e.a hchk.1 i hi
    have hb := isAllOne_sound dag hwf fuel e.b hchk.2 (Int.toNat ((i : Int) - e.off)) (by omega)
    rw [ha, hb]
  | lit =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hga : dag.get e.a with
    | none => simp [hga] at hchk
    | some na =>
      cases na with
      | lit vA lA =>
        cases hgb : dag.get e.b with
        | none => simp [hga, hgb] at hchk
        | some nb =>
          cases nb with
          | lit vB lB =>
            simp only [hga, hgb, beq_iff_eq] at hchk
            exact litOverlap_sound dag fuel e.a e.b e.off vA lA vB lB hf hga hgb hchk
          | _ => simp [hga, hgb] at hchk
      | _ => simp [hga] at hchk
  | symm ref =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hgr : verified.get ref with
    | none => simp [hgr] at hchk
    | some t =>
      simp only [hgr, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hta, htb⟩, htoff⟩
      have hov := hver ref t hgr
      rw [hta, htb, htoff] at hov
      intro i hge hi hlt
      let j : Nat := Int.toNat ((i : Int) - e.off)
      have hj1 : -e.off ≤ (j : Int) := by dsimp [j]; omega
      have hj2 : j < nodeLen dag e.b := by dsimp [j]; omega
      have hj3 : (j : Int) < -e.off + (nodeLen dag e.a : Int) := by dsimp [j]; omega
      have hsym := hov j hj1 hj2 hj3
      have hback : Int.toNat ((j : Int) - -e.off) = i := by dsimp [j]; omega
      rw [hback] at hsym
      exact hsym.symm
  | splitA refL refR =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hga : dag.get e.a with
    | none => simp [hga] at hchk
    | some na =>
      cases na with
      | cat l r len d =>
        cases hgl : verified.get refL with
        | none => simp [hga, hgl] at hchk
        | some tL =>
          cases hgr : verified.get refR with
          | none => simp [hga, hgl, hgr] at hchk
          | some tR =>
            simp only [hga, hgl, hgr, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨htLa, htLb⟩, htLo⟩, htRa⟩, htRb⟩, htRo⟩
            have hovL := hver refL tL hgl
            have hovR := hver refR tR hgr
            rw [htLa, htLb, htLo] at hovL
            rw [htRa, htRb, htRo] at hovR
            rcases hwf e.a (.cat l r len d) hga with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
            have hlenA : nodeLen dag e.a = nodeLen dag l + nodeLen dag r := by
              simp [nodeLen, hga, hgnl, hgnr, BitNode.len, hlen]
            intro i hge hi hlt
            rw [bitAt_cat_same_fuel dag hwf fuel e.a l r len d i hdep hga]
            split
            · rename_i hlt_l
              exact hovL i hge hlt_l hlt
            · rename_i hge_l
              have hi' : i - nodeLen dag l < nodeLen dag r := by omega
              have hge' : e.off - (nodeLen dag l : Int) ≤ ((i - nodeLen dag l : Nat) : Int) := by omega
              have hlt' : ((i - nodeLen dag l : Nat) : Int) < (e.off - (nodeLen dag l : Int)) + (nodeLen dag e.b : Int) := by omega
              have hres := hovR (i - nodeLen dag l) hge' hi' hlt'
              have hidx : Int.toNat (((i - nodeLen dag l : Nat) : Int) - (e.off - (nodeLen dag l : Int))) =
                  Int.toNat ((i : Int) - e.off) := by omega
              rw [hidx] at hres
              exact hres
      | _ => simp [hga] at hchk
  | splitALeft refL =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hga : dag.get e.a with
    | none => simp [hga] at hchk
    | some na =>
      cases na with
      | cat l r len d =>
        cases hgl : verified.get refL with
        | none => simp [hga, hgl] at hchk
        | some tL =>
          simp only [hga, hgl, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨hnoR, htLa⟩, htLb⟩, htLo⟩
          have hovL := hver refL tL hgl
          rw [htLa, htLb, htLo] at hovL
          rcases hwf e.a (.cat l r len d) hga with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
          have hlenA : nodeLen dag e.a = nodeLen dag l + nodeLen dag r := by
            simp [nodeLen, hga, hgnl, hgnr, BitNode.len, hlen]
          intro i hge hi hlt
          rw [bitAt_cat_same_fuel dag hwf fuel e.a l r len d i hdep hga]
          split
          · rename_i hlt_l
            exact hovL i hge hlt_l hlt
          · rename_i hge_l
            simp only [hasOverlapLen, decide_eq_false_iff_not] at hnoR
            exfalso; apply hnoR; split <;> split <;> omega
      | _ => simp [hga] at hchk
  | splitARight refR =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hga : dag.get e.a with
    | none => simp [hga] at hchk
    | some na =>
      cases na with
      | cat l r len d =>
        cases hgr : verified.get refR with
        | none => simp [hga, hgr] at hchk
        | some tR =>
          simp only [hga, hgr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨hnoL, htRa⟩, htRb⟩, htRo⟩
          have hovR := hver refR tR hgr
          rw [htRa, htRb, htRo] at hovR
          rcases hwf e.a (.cat l r len d) hga with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
          have hlenA : nodeLen dag e.a = nodeLen dag l + nodeLen dag r := by
            simp [nodeLen, hga, hgnl, hgnr, BitNode.len, hlen]
          intro i hge hi hlt
          rw [bitAt_cat_same_fuel dag hwf fuel e.a l r len d i hdep hga]
          split
          · rename_i hlt_l
            simp only [hasOverlapLen, decide_eq_false_iff_not] at hnoL
            exfalso; apply hnoL; split <;> split <;> omega
          · rename_i hge_l
            have hi' : i - nodeLen dag l < nodeLen dag r := by omega
            have hge' : e.off - (nodeLen dag l : Int) ≤ ((i - nodeLen dag l : Nat) : Int) := by omega
            have hlt' : ((i - nodeLen dag l : Nat) : Int) < (e.off - (nodeLen dag l : Int)) + (nodeLen dag e.b : Int) := by omega
            have hres := hovR (i - nodeLen dag l) hge' hi' hlt'
            have hidx : Int.toNat (((i - nodeLen dag l : Nat) : Int) - (e.off - (nodeLen dag l : Int))) =
                Int.toNat ((i : Int) - e.off) := by omega
            rw [hidx] at hres
            exact hres
      | _ => simp [hga] at hchk
  | splitB refL refR =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hgb : dag.get e.b with
    | none => simp [hgb] at hchk
    | some nb =>
      cases nb with
      | cat l r len d =>
        cases hgl : verified.get refL with
        | none => simp [hgb, hgl] at hchk
        | some tL =>
          cases hgr : verified.get refR with
          | none => simp [hgb, hgl, hgr] at hchk
          | some tR =>
            simp only [hgb, hgl, hgr, Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨htLa, htLb⟩, htLo⟩, htRa⟩, htRb⟩, htRo⟩
            have hovL := hver refL tL hgl
            have hovR := hver refR tR hgr
            rw [htLa, htLb, htLo] at hovL
            rw [htRa, htRb, htRo] at hovR
            rcases hwf e.b (.cat l r len d) hgb with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
            have hlenB : nodeLen dag e.b = nodeLen dag l + nodeLen dag r := by
              simp [nodeLen, hgb, hgnl, hgnr, BitNode.len, hlen]
            intro i hge hi hlt
            rw [bitAt_cat_same_fuel dag hwf fuel e.b l r len d (Int.toNat ((i : Int) - e.off)) hdep hgb]
            split
            · rename_i hlt_l
              exact hovL i hge hi (by omega)
            · rename_i hge_l
              have hge' : e.off + (nodeLen dag l : Int) ≤ (i : Int) := by omega
              have hlt' : (i : Int) < (e.off + (nodeLen dag l : Int)) + (nodeLen dag r : Int) := by omega
              have hres := hovR i hge' hi hlt'
              have hidx : Int.toNat ((i : Int) - (e.off + (nodeLen dag l : Int))) =
                  Int.toNat ((i : Int) - e.off) - nodeLen dag l := by omega
              rw [hidx] at hres
              exact hres
      | _ => simp [hgb] at hchk
  | splitBLeft refL =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hgb : dag.get e.b with
    | none => simp [hgb] at hchk
    | some nb =>
      cases nb with
      | cat l r len d =>
        cases hgl : verified.get refL with
        | none => simp [hgb, hgl] at hchk
        | some tL =>
          simp only [hgb, hgl, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨hnoR, htLa⟩, htLb⟩, htLo⟩
          have hovL := hver refL tL hgl
          rw [htLa, htLb, htLo] at hovL
          rcases hwf e.b (.cat l r len d) hgb with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
          have hlenB : nodeLen dag e.b = nodeLen dag l + nodeLen dag r := by
            simp [nodeLen, hgb, hgnl, hgnr, BitNode.len, hlen]
          intro i hge hi hlt
          rw [bitAt_cat_same_fuel dag hwf fuel e.b l r len d (Int.toNat ((i : Int) - e.off)) hdep hgb]
          split
          · rename_i hlt_l
            exact hovL i hge hi (by omega)
          · rename_i hge_l
            simp only [hasOverlapLen, decide_eq_false_iff_not] at hnoR
            exfalso; apply hnoR; split <;> split <;> omega
      | _ => simp [hgb] at hchk
  | splitBRight refR =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hgb : dag.get e.b with
    | none => simp [hgb] at hchk
    | some nb =>
      cases nb with
      | cat l r len d =>
        cases hgr : verified.get refR with
        | none => simp [hgb, hgr] at hchk
        | some tR =>
          simp only [hgb, hgr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨hnoL, htRa⟩, htRb⟩, htRo⟩
          have hovR := hver refR tR hgr
          rw [htRa, htRb, htRo] at hovR
          rcases hwf e.b (.cat l r len d) hgb with ⟨nl, nr, hgnl, hgnr, hlen, _, _⟩
          have hlenB : nodeLen dag e.b = nodeLen dag l + nodeLen dag r := by
            simp [nodeLen, hgb, hgnl, hgnr, BitNode.len, hlen]
          intro i hge hi hlt
          rw [bitAt_cat_same_fuel dag hwf fuel e.b l r len d (Int.toNat ((i : Int) - e.off)) hdep hgb]
          split
          · rename_i hlt_l
            simp only [hasOverlapLen, decide_eq_false_iff_not] at hnoL
            exfalso; apply hnoL; split <;> split <;> omega
          · rename_i hge_l
            have hge' : e.off + (nodeLen dag l : Int) ≤ (i : Int) := by omega
            have hlt' : (i : Int) < (e.off + (nodeLen dag l : Int)) + (nodeLen dag r : Int) := by omega
            have hres := hovR i hge' hi hlt'
            have hidx : Int.toNat ((i : Int) - (e.off + (nodeLen dag l : Int))) =
                Int.toNat ((i : Int) - e.off) - nodeLen dag l := by omega
            rw [hidx] at hres
            exact hres
      | _ => simp [hgb] at hchk
  | repPeriod ref1 ref2 =>
    simp only [checkTransportEntry, hrule] at hchk
    cases hga : dag.get e.a with
    | none => simp [hga] at hchk
    | some na =>
      cases na with
      | empty => simp [hga] at hchk
      | lit _ _ => simp [hga] at hchk
      | cat _ _ _ _ => simp [hga] at hchk
      | rep ba ca la da =>
        cases hgb : dag.get e.b with
        | none => simp [hga, hgb] at hchk
        | some nb =>
          cases nb with
          | empty => simp [hga, hgb] at hchk
          | lit _ _ => simp [hga, hgb] at hchk
          | cat _ _ _ _ => simp [hga, hgb] at hchk
          | rep bb cb lb db =>
            cases hg1 : verified.get ref1 with
            | none => simp [hga, hgb, hg1] at hchk
            | some t1 =>
              cases hg2 : verified.get ref2 with
              | none => simp [hga, hgb, hg1, hg2] at hchk
              | some t2 =>
                simp only [hga, hgb, hg1, hg2] at hchk
                split at hchk
                · cases hchk
                · rename_i hne_pa
                  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hne_pa
                  have hpa_pos : 0 < nodeLen dag ba := by omega
                  have hpa_eq_pb : nodeLen dag ba = nodeLen dag bb := by omega
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  rcases hchk with ⟨⟨⟨ht1a, ht1b⟩, ht1o⟩, hbranch⟩
                  have hov1 := hver ref1 t1 hg1
                  rw [ht1a, ht1b, ht1o] at hov1
                  let pa := nodeLen dag ba
                  let shift : Int := e.off % (pa : Int)
                  have hsh_ge : 0 ≤ shift := Int.emod_nonneg e.off (by omega)
                  have hsh_lt : shift < (pa : Int) := Int.emod_lt_of_pos e.off (by omega)
                  intro i hge hi hlt
                  rw [bitAt_rep_same_fuel dag hwf fuel e.a ba ca la da i hdep hga]
                  rw [bitAt_rep_same_fuel dag hwf fuel e.b bb cb lb db (Int.toNat ((i : Int) - e.off)) hdep hgb]
                  have hrA_lt : i % pa < pa := Nat.mod_lt i hpa_pos
                  have hmod_rel : (((Int.toNat ((i : Int) - e.off) % pa : Nat) : Int)) =
                      (((i % pa : Nat) : Int) - shift) % (pa : Int) := by
                    have h1 : ((Int.toNat ((i : Int) - e.off) : Nat) : Int) = (i : Int) - e.off := by omega
                    have h2 : (((Int.toNat ((i : Int) - e.off) % pa : Nat) : Int)) =
                        ((i : Int) - e.off) % (pa : Int) := by
                      rw [← h1]; exact Int.natCast_emod _ _
                    rw [h2]
                    have h3 : ((i : Int) - e.off) % (pa : Int) =
                        ((i : Int) % (pa : Int) - e.off % (pa : Int)) % (pa : Int) := by
                      rw [Int.sub_emod]
                    rw [h3]
                    have h4 : (i : Int) % (pa : Int) = ((i % pa : Nat) : Int) :=
                      (Int.natCast_emod i pa).symm
                    rw [h4]
                  by_cases hsh0 : e.off % (nodeLen dag ba : Int) = 0
                  · have hsh0' : shift = 0 := hsh0
                    have hmod0 : Int.toNat ((i : Int) - e.off) % pa = i % pa := by
                      have h5 : (((i % pa : Nat) : Int) - 0) % (pa : Int) = ((i % pa : Nat) : Int) := by
                        rw [Int.sub_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
                      rw [hsh0', h5] at hmod_rel
                      omega
                    rw [hpa_eq_pb.symm, hmod0]
                    have hres := hov1 (i % pa) (by omega) hrA_lt (by omega)
                    rw [hsh0] at hres
                    simpa [pa] using hres
                  · simp only [hsh0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbranch
                    rcases hbranch with ⟨⟨ht2a, ht2b⟩, ht2o⟩
                    have hov2 := hver ref2 t2 hg2
                    rw [ht2a, ht2b, ht2o] at hov2
                    by_cases hcmp : shift ≤ ((i % pa : Nat) : Int)
                    · have hmod1 : Int.toNat ((i : Int) - e.off) % pa = Int.toNat (((i % pa : Nat) : Int) - shift) := by
                        have h5 : (((i % pa : Nat) : Int) - shift) % (pa : Int) =
                            ((i % pa : Nat) : Int) - shift :=
                          Int.emod_eq_of_lt (by omega) (by omega)
                        rw [h5] at hmod_rel
                        omega
                      rw [hpa_eq_pb.symm, hmod1]
                      exact hov1 (i % pa) hcmp hrA_lt (by dsimp only [pa, shift] at *; omega)
                    · have hmod2 : Int.toNat ((i : Int) - e.off) % pa =
                          Int.toNat (((i % pa : Nat) : Int) - (shift - (pa : Int))) := by
                        have h5 : (((i % pa : Nat) : Int) - shift) % (pa : Int) =
                            ((i % pa : Nat) : Int) - shift + (pa : Int) := by
                          have hadd : ((i % pa : Nat) : Int) - shift + (pa : Int) =
                              (((i % pa : Nat) : Int) - shift) + 1 * (pa : Int) := by omega
                          rw [← Int.add_mul_emod_self_right (((i % pa : Nat) : Int) - shift) 1 (pa : Int)]
                          rw [← hadd]
                          exact Int.emod_eq_of_lt (by omega) (by omega)
                        rw [h5] at hmod_rel
                        omega
                      rw [hpa_eq_pb.symm, hmod2]
                      exact hov2 (i % pa) (by dsimp only [pa, shift] at *; omega) hrA_lt (by dsimp only [pa, shift] at *; omega)

theorem checkTransportChunk_sound (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel : Nat) (hf : 0 < fuel) (hdep : ∀ id, nodeDepth dag id < fuel)
    (verified : BTree TransportTriple) (nextIdx : Nat) (entries : List TransportEntry)
    (res : BTree TransportTriple) (resIdx : Nat)
    (hver : ∀ idx t, verified.get idx = some t → OverlapEq dag fuel t.a t.b t.off)
    (hrun : checkTransportChunk dag fuel verified nextIdx entries = some (res, resIdx)) :
    ∀ idx t, res.get idx = some t → OverlapEq dag fuel t.a t.b t.off := by
  induction entries generalizing verified nextIdx with
  | nil =>
    simp only [checkTransportChunk, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨hr, _⟩
    subst hr
    exact hver
  | cons e rest ih =>
    simp only [checkTransportChunk] at hrun
    cases hchk : checkTransportEntry dag fuel verified e with
    | false => simp [hchk] at hrun
    | true =>
      simp only [hchk, ↓reduceIte] at hrun
      have he : OverlapEq dag fuel e.a e.b e.off :=
        checkTransportEntry_sound dag hwf fuel hf hdep verified hver e hchk
      apply ih (verified.set nextIdx ⟨e.a, e.b, e.off⟩) (nextIdx + 1) _ hrun
      intro idx t hget
      exact BTree.getAux_setAux_mem btreeDepth verified nextIdx idx ⟨e.a, e.b, e.off⟩ hver he hget

theorem checkTransportChunks_sound (dag : BTree BitNode) (hwf : WellFormedDAG dag)
    (fuel : Nat) (hf : 0 < fuel) (hdep : ∀ id, nodeDepth dag id < fuel)
    (verified : BTree TransportTriple) (nextIdx : Nat) (chunks : List (List TransportEntry))
    (res : BTree TransportTriple)
    (hver : ∀ idx t, verified.get idx = some t → OverlapEq dag fuel t.a t.b t.off)
    (hrun : checkTransportChunks dag fuel verified nextIdx chunks = some res) :
    ∀ idx t, res.get idx = some t → OverlapEq dag fuel t.a t.b t.off := by
  induction chunks generalizing verified nextIdx with
  | nil =>
    simp only [checkTransportChunks, Option.some.injEq] at hrun
    subst hrun
    exact hver
  | cons ch rest ih =>
    simp only [checkTransportChunks] at hrun
    cases hch : checkTransportChunk dag fuel verified nextIdx ch with
    | none => simp [hch] at hrun
    | some p =>
      rcases p with ⟨ver', idx'⟩
      simp only [hch] at hrun
      have hver' := checkTransportChunk_sound dag hwf fuel hf hdep verified nextIdx ch ver' idx' hver hch
      exact ih ver' idx' hver' hrun

theorem checkQueriesAgainst_sound (dag : BTree BitNode) (fuel : Nat)
    (verified : BTree TransportTriple)
    (hver : ∀ idx t, verified.get idx = some t → OverlapEq dag fuel t.a t.b t.off)
    (queries : List (Nat × Nat × Nat))
    (hchk : checkQueriesAgainst dag verified queries = true) :
    ∀ q ∈ queries, SameBits dag fuel q.1 q.2.1 := by
  induction queries with
  | nil => intro q hq; cases hq
  | cons q rest ih =>
    rcases q with ⟨a, b, idx⟩
    simp only [checkQueriesAgainst] at hchk
    cases hg : verified.get idx with
    | none => simp [hg] at hchk
    | some t =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hta, htb⟩, hto⟩, hlen⟩, hrest⟩
      intro q' hq'
      cases hq' with
      | head =>
        have hov := hver idx t hg
        rw [hta, htb, hto] at hov
        exact overlapEq_zero_to_sameBits dag fuel a b hlen hov
      | tail _ htl =>
        exact ih hrest q' htl

/-- **Master Soundness Theorem (`theorem_fullTransportCert_sound` `[机证]`):**
    If `checkFullTransportCert nodes fuel chunks queries = true` (checked purely by
    Lean 4.24.0's kernel via `decide`!), then EVERY exported `DUP+ >< DUP-` `ANN`
    query `(a, b)` denotes bit-for-bit identical Bit-SLP strings (`SameBits`)! -/
theorem theorem_fullTransportCert_sound
    (nodes : List BitNode) (fuel : Nat) (hf : 0 < fuel)
    (chunks : List (List TransportEntry)) (queries : List (Nat × Nat × Nat))
    (hchk : checkFullTransportCert nodes fuel chunks queries = true) :
    ∀ q ∈ queries, SameBits (BTree.ofList nodes) fuel q.1 q.2.1 := by
  unfold checkFullTransportCert at hchk
  dsimp only at hchk
  cases hdag : checkDAGList (BTree.ofList nodes) nodes with
  | false => simp [hdag] at hchk
  | true =>
    cases hall : nodes.all (fun nd => decide (nd.depth < fuel)) with
    | false => simp [hdag, hall] at hchk
    | true =>
      simp only [hdag, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases htab : checkTransportChunks (BTree.ofList nodes) fuel .empty 0 chunks with
      | none => simp [htab] at hchk
      | some verified =>
        simp only [htab] at hchk
        have hwf := checkDAGList_sound nodes hdag
        have hdep := depth_lt_fuel_of_all nodes fuel hall hf
        have hver := checkTransportChunks_sound (BTree.ofList nodes) hwf fuel hf hdep
          .empty 0 chunks verified
          (fun idx t hg => by rw [BTree.get_empty] at hg; cases hg) htab
        exact checkQueriesAgainst_sound (BTree.ofList nodes) fuel verified hver queries hchk

/-! ============================================================================
    PART 3 — 10-Tag `BipolarAF` `(4, 6, 21)` Physical Potential Trace Certificate
    ============================================================================ -/

/-- Exact BipolarAF physical step record (`isCommit = false` => S1..S6; `true` => C1..C26). -/
structure BipolarStep where
  isCommit : Bool
  inPure : Nat
  inTwo : Nat
  outPure : Nat
  outTwo : Nat
  deriving Repr, DecidableEq

/-- Chunked trace (`List (List BipolarStep)`) so pure-kernel checking stays `O(log/chunk)`
    deep without ever hitting Lean 4's default `maxRecDepth`! -/
def bipolarPhi (p t : Nat) : Nat := 4 * p + 6 * t

def checkBipolarStepValid (s : BipolarStep) : Bool :=
  let phiIn := bipolarPhi s.inPure s.inTwo
  let phiOut := bipolarPhi s.outPure s.outTwo
  let born := s.outPure + s.outTwo
  if s.isCommit then
    (s.inPure == 0) && (s.inTwo == 0) &&
    decide (1 + born + phiOut ≤ 21) && decide (phiOut ≤ 16)
  else
    decide (1 + born + phiOut ≤ phiIn) && decide (phiOut + 2 ≤ phiIn)

def runBipolarChunk (p t : Nat) : List BipolarStep → Option (Nat × Nat)
  | [] => some (p, t)
  | s :: rest =>
    if checkBipolarStepValid s && decide (s.inPure ≤ p) && decide (s.inTwo ≤ t) then
      runBipolarChunk (p - s.inPure + s.outPure) (t - s.inTwo + s.outTwo) rest
    else none

def runBipolarChunks (p t : Nat) : List (List BipolarStep) → Option (Nat × Nat)
  | [] => some (p, t)
  | ch :: rest =>
    match runBipolarChunk p t ch with
    | none => none
    | some (p', t') => runBipolarChunks p' t' rest

def chunkLen : List BipolarStep → Nat
  | [] => 0
  | _ :: rest => 1 + chunkLen rest

def chunksSteps : List (List BipolarStep) → Nat
  | [] => 0
  | ch :: rest => chunkLen ch + chunksSteps rest

def countCommitsChunk : List BipolarStep → Nat
  | [] => 0
  | s :: rest => (if s.isCommit then 1 else 0) + countCommitsChunk rest

def countCommitsChunks : List (List BipolarStep) → Nat
  | [] => 0
  | ch :: rest => countCommitsChunk ch + countCommitsChunks rest

def countSilentChunk : List BipolarStep → Nat
  | [] => 0
  | s :: rest => (if s.isCommit then 0 else 1) + countSilentChunk rest

def countSilentChunks : List (List BipolarStep) → Nat
  | [] => 0
  | ch :: rest => countSilentChunk ch + countSilentChunks rest

def totalBornChunk : List BipolarStep → Nat
  | [] => 0
  | s :: rest => (s.outPure + s.outTwo) + totalBornChunk rest

def totalBornChunks : List (List BipolarStep) → Nat
  | [] => 0
  | ch :: rest => totalBornChunk ch + totalBornChunks rest

theorem theorem_bipolarChunk_linear_work
    (p0 t0 pEnd tEnd : Nat) (steps : List BipolarStep)
    (hrun : runBipolarChunk p0 t0 steps = some (pEnd, tEnd)) :
    (chunkLen steps + totalBornChunk steps + bipolarPhi pEnd tEnd ≤
      bipolarPhi p0 t0 + 21 * countCommitsChunk steps) ∧
    (2 * countSilentChunk steps + bipolarPhi pEnd tEnd ≤
      bipolarPhi p0 t0 + 16 * countCommitsChunk steps) := by
  induction steps generalizing p0 t0 with
  | nil =>
    simp only [runBipolarChunk, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨hp, ht⟩
    subst hp; subst ht
    simp [chunkLen, totalBornChunk, countCommitsChunk, countSilentChunk]
  | cons s rest ih =>
    simp only [runBipolarChunk] at hrun
    cases hcond : (checkBipolarStepValid s && decide (s.inPure ≤ p0) && decide (s.inTwo ≤ t0)) with
    | false => simp [hcond] at hrun
    | true =>
      simp only [hcond, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hval, hinP⟩, hinT⟩
      have ⟨hih1, hih2⟩ := ih (p0 - s.inPure + s.outPure) (t0 - s.inTwo + s.outTwo) hrun
      have hphi_upd :
          bipolarPhi (p0 - s.inPure + s.outPure) (t0 - s.inTwo + s.outTwo) +
            bipolarPhi s.inPure s.inTwo =
          bipolarPhi p0 t0 + bipolarPhi s.outPure s.outTwo := by
        unfold bipolarPhi
        omega
      cases hcom : s.isCommit with
      | true =>
        simp only [checkBipolarStepValid, hcom, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hval
        rcases hval with ⟨⟨⟨hinP0, hinT0⟩, hstep21⟩, hphi16⟩
        simp only [chunkLen, totalBornChunk, countCommitsChunk, countSilentChunk, hcom, ↓reduceIte]
        have hphi_in0 : bipolarPhi s.inPure s.inTwo = 0 := by
          simp [bipolarPhi, hinP0, hinT0]
        omega
      | false =>
        simp only [checkBipolarStepValid, hcom, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hval
        rcases hval with ⟨hstepS, hdrop2⟩
        simp only [chunkLen, totalBornChunk, countCommitsChunk, countSilentChunk, hcom,
          Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Theorem (`theorem_bipolarTrace_linear_work` `[机证]`):**
    ANY chunked trace validated by `runBipolarChunks p0 t0 chunks = some (pEnd, tEnd)`
    unconditionally satisfies BOTH the `(4, 6, 21)` linear physical work bound AND the
    sharp `16u` silent bound! -/
theorem theorem_bipolarTrace_linear_work
    (p0 t0 pEnd tEnd : Nat) (chunks : List (List BipolarStep))
    (hrun : runBipolarChunks p0 t0 chunks = some (pEnd, tEnd)) :
    (chunksSteps chunks + totalBornChunks chunks + bipolarPhi pEnd tEnd ≤
      bipolarPhi p0 t0 + 21 * countCommitsChunks chunks) ∧
    (2 * countSilentChunks chunks + bipolarPhi pEnd tEnd ≤
      bipolarPhi p0 t0 + 16 * countCommitsChunks chunks) := by
  induction chunks generalizing p0 t0 with
  | nil =>
    simp only [runBipolarChunks, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨hp, ht⟩
    subst hp; subst ht
    simp [chunksSteps, totalBornChunks, countCommitsChunks, countSilentChunks]
  | cons ch rest ih =>
    simp only [runBipolarChunks] at hrun
    cases hch : runBipolarChunk p0 t0 ch with
    | none => simp [hch] at hrun
    | some st =>
      rcases st with ⟨p1, t1⟩
      simp only [hch] at hrun
      have ⟨hc1, hc2⟩ := theorem_bipolarChunk_linear_work p0 t0 p1 t1 ch hch
      have ⟨hr1, hr2⟩ := ih p1 t1 hrun
      simp only [chunksSteps, totalBornChunks, countCommitsChunks, countSilentChunks]
      omega

/-! ============================================================================
    PART 4 — 4-Component `Ψ` RAM Potential, Word Width `w = Θ(log N)` & `C_v1`
    ============================================================================ -/

/-- Exact finite-prefix certificate summary for a closed $\lambda$-term run. -/
structure PrefixTraceCert where
  nInit : Nat
  uCommits : Nat
  tSilent : Nat
  dupAnn : Nat
  dupComm : Nat
  maxRopeDepth : Nat
  maxBitLen : Nat
  evalCalls : Nat
  transportQueriesCount : Nat
  maxAbsDelta : Nat
  bTotal : Nat
  ramTotal : Nat
  psiInit : Nat
  psiEnd : Nat
  wordWidthMin : Nat
  wordWidthRAM : Nat
  maxCoordBits : Nat
  ramConstC : Nat
  opCostFactor : Nat
  deriving Repr, DecidableEq

/-- Exact checkable `Ψ` RAM potential + explicit `w = Θ(log N)` Word-RAM predicate. -/
def checkRAMPrefixCert (c : PrefixTraceCert) : Bool :=
  let N := c.nInit + c.uCommits
  let logN := Nat.log2 (2 + N) + 1
  (c.wordWidthMin == logN) &&
  decide (logN ≤ c.wordWidthRAM) &&
  decide (c.maxCoordBits ≤ c.wordWidthRAM) &&
  (c.opCostFactor == logN) &&
  decide (c.ramTotal + c.psiEnd ≤ c.psiInit + c.ramConstC * (N + c.bTotal) * logN)

theorem theorem_ramPrefixCert_sound (c : PrefixTraceCert)
    (h : checkRAMPrefixCert c = true) :
    let N := c.nInit + c.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ c.wordWidthRAM ∧
    c.maxCoordBits ≤ c.wordWidthRAM ∧
    c.ramTotal + c.psiEnd ≤ c.psiInit + c.ramConstC * (N + c.bTotal) * logN := by
  unfold checkRAMPrefixCert at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.2⟩

/-- Independently checkable 6-criterion Base Non-EAL Closed Fragment `C_v1^base`
    (External Review §5.1 criteria (i), (ii), (iii), (v), (vi), (vii)). -/
def isInCv1Base (c : PrefixTraceCert) : Bool :=
  decide (0 < c.dupAnn + c.dupComm) &&          -- (i) real DUP+ >< DUP- collisions
  decide (0 < c.dupAnn && 0 < c.dupComm) &&     -- (ii) BOTH ANN and COMM
  decide (2 ≤ c.maxRopeDepth && 1 ≤ c.maxBitLen && 0 < c.evalCalls) && -- (iii) Pure-F+ history
  decide (0 < c.tSilent && c.tSilent ≤ 14 * c.uCommits) && -- (v) T_silent > 0 (<= 14u)
  checkRAMPrefixCert c                          -- (vi) w = Θ(log N) & (vii) finite-prefix cert

/-- Full 7/7 Strict Non-EAL Closed Fragment `C_v1^strict` (adds criterion (iv):
    at least one misaligned `Δ ≠ 0` algebraic `Transport` equivalence). -/
def isInCv1Strict (c : PrefixTraceCert) : Bool :=
  isInCv1Base c &&
  decide (0 < c.transportQueriesCount && 0 < c.maxAbsDelta)

/-! ============================================================================
    PART 5 — Concrete Machine-Checked Trace Witnesses from Real Closed λ-Terms
    ============================================================================ -/

/-! ### Witness `C2_C2` (`n0 = 12`, `u = 25`, `T_silent = 69`, `ann = 3`, `comm = 1`, `|Transport| = 0`) -/

def cert_C2_C2 : PrefixTraceCert :=
  ⟨12, 25, 69, 3, 1, 4, 1, 11, 0, 0, 3, 158, 10, 78, 6, 64, 6, 1, 6⟩

def bipolarSteps_C2_C2 : List (List BipolarStep) :=
  [
    [⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem C2_C2_bipolar_linear_work :
    (chunksSteps bipolarSteps_C2_C2 + totalBornChunks bipolarSteps_C2_C2 +
      bipolarPhi 7 4 ≤
      bipolarPhi 2 0 + 21 * countCommitsChunks bipolarSteps_C2_C2) ∧
    (2 * countSilentChunks bipolarSteps_C2_C2 +
      bipolarPhi 7 4 ≤
      bipolarPhi 2 0 + 16 * countCommitsChunks bipolarSteps_C2_C2) :=
  theorem_bipolarTrace_linear_work 2 0 7 4 bipolarSteps_C2_C2 (by decide)

theorem C2_C2_ram_and_word_width :
    let N := cert_C2_C2.nInit + cert_C2_C2.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_C2_C2.wordWidthRAM ∧
    cert_C2_C2.maxCoordBits ≤ cert_C2_C2.wordWidthRAM ∧
    cert_C2_C2.ramTotal + cert_C2_C2.psiEnd ≤
      cert_C2_C2.psiInit + cert_C2_C2.ramConstC * (N + cert_C2_C2.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_C2_C2 (by decide)

theorem C2_C2_in_Cv1_base : isInCv1Base cert_C2_C2 = true := by decide

/-! ### Witness `dist_2` (`n0 = 72`, `u = 417`, `T_silent = 1508`, `ann = 99`, `comm = 10`, `|Transport| = 0`) -/

def cert_dist_2 : PrefixTraceCert :=
  ⟨72, 417, 1508, 99, 10, 72, 341, 4198, 0, 0, 1539, 15363, 66, 3381, 9, 64, 9, 2, 9⟩

def bipolarSteps_dist_2 : List (List BipolarStep) :=
  [
    [⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,1,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem dist_2_bipolar_linear_work :
    (chunksSteps bipolarSteps_dist_2 + totalBornChunks bipolarSteps_dist_2 +
      bipolarPhi 17 11 ≤
      bipolarPhi 15 0 + 21 * countCommitsChunks bipolarSteps_dist_2) ∧
    (2 * countSilentChunks bipolarSteps_dist_2 +
      bipolarPhi 17 11 ≤
      bipolarPhi 15 0 + 16 * countCommitsChunks bipolarSteps_dist_2) :=
  theorem_bipolarTrace_linear_work 15 0 17 11 bipolarSteps_dist_2 (by decide)

theorem dist_2_ram_and_word_width :
    let N := cert_dist_2.nInit + cert_dist_2.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_dist_2.wordWidthRAM ∧
    cert_dist_2.maxCoordBits ≤ cert_dist_2.wordWidthRAM ∧
    cert_dist_2.ramTotal + cert_dist_2.psiEnd ≤
      cert_dist_2.psiInit + cert_dist_2.ramConstC * (N + cert_dist_2.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_dist_2 (by decide)

theorem dist_2_in_Cv1_base : isInCv1Base cert_dist_2 = true := by decide

/-! ### Witness `dist_4` (`n0 = 76`, `u = 551`, `T_silent = 2026`, `ann = 135`, `comm = 14`, `|Transport| = 0`) -/

def cert_dist_4 : PrefixTraceCert :=
  ⟨76, 551, 2026, 135, 14, 94, 700, 5422, 0, 0, 2005, 20267, 66, 4378, 10, 64, 10, 1, 10⟩

def bipolarSteps_dist_4 : List (List BipolarStep) :=
  [
    [⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,1,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem dist_4_bipolar_linear_work :
    (chunksSteps bipolarSteps_dist_4 + totalBornChunks bipolarSteps_dist_4 +
      bipolarPhi 17 11 ≤
      bipolarPhi 15 0 + 21 * countCommitsChunks bipolarSteps_dist_4) ∧
    (2 * countSilentChunks bipolarSteps_dist_4 +
      bipolarPhi 17 11 ≤
      bipolarPhi 15 0 + 16 * countCommitsChunks bipolarSteps_dist_4) :=
  theorem_bipolarTrace_linear_work 15 0 17 11 bipolarSteps_dist_4 (by decide)

theorem dist_4_ram_and_word_width :
    let N := cert_dist_4.nInit + cert_dist_4.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_dist_4.wordWidthRAM ∧
    cert_dist_4.maxCoordBits ≤ cert_dist_4.wordWidthRAM ∧
    cert_dist_4.ramTotal + cert_dist_4.psiEnd ≤
      cert_dist_4.psiInit + cert_dist_4.ramConstC * (N + cert_dist_4.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_dist_4 (by decide)

theorem dist_4_in_Cv1_base : isInCv1Base cert_dist_4 = true := by decide

/-! ### Witness `RC2^8_NOT_C2g` (`n0 = 70`, `u = 160`, `T_silent = 503`, `ann = 33`, `comm = 4`, `|Transport| = 0`) -/

def cert_RC2_8 : PrefixTraceCert :=
  ⟨70, 160, 503, 33, 4, 26, 524, 738, 0, 0, 276, 2982, 52, 954, 8, 64, 10, 1, 8⟩

def bipolarSteps_RC2_8 : List (List BipolarStep) :=
  [
    [⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨true,0,0,0,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem RC2_8_bipolar_linear_work :
    (chunksSteps bipolarSteps_RC2_8 + totalBornChunks bipolarSteps_RC2_8 +
      bipolarPhi 11 8 ≤
      bipolarPhi 12 0 + 21 * countCommitsChunks bipolarSteps_RC2_8) ∧
    (2 * countSilentChunks bipolarSteps_RC2_8 +
      bipolarPhi 11 8 ≤
      bipolarPhi 12 0 + 16 * countCommitsChunks bipolarSteps_RC2_8) :=
  theorem_bipolarTrace_linear_work 12 0 11 8 bipolarSteps_RC2_8 (by decide)

theorem RC2_8_ram_and_word_width :
    let N := cert_RC2_8.nInit + cert_RC2_8.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_RC2_8.wordWidthRAM ∧
    cert_RC2_8.maxCoordBits ≤ cert_RC2_8.wordWidthRAM ∧
    cert_RC2_8.ramTotal + cert_RC2_8.psiEnd ≤
      cert_RC2_8.psiInit + cert_RC2_8.ramConstC * (N + cert_RC2_8.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_RC2_8 (by decide)

theorem RC2_8_in_Cv1_base : isInCv1Base cert_RC2_8 = true := by decide

/-! ### Witness `SqAltF0F1(1)` (`n0 = 60`, `u = 143`, `T_silent = 480`, `ann = 30`, `comm = 9`, `|Transport| = 17`) -/

def cert_SqAltF0F1_1 : PrefixTraceCert :=
  ⟨60, 143, 480, 30, 9, 31, 92, 1283, 3, 48, 495, 5803, 64, 1360, 8, 64, 8, 2, 8⟩

def bipolarSteps_SqAltF0F1_1 : List (List BipolarStep) :=
  [
    [⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem SqAltF0F1_1_bipolar_linear_work :
    (chunksSteps bipolarSteps_SqAltF0F1_1 + totalBornChunks bipolarSteps_SqAltF0F1_1 +
      bipolarPhi 13 7 ≤
      bipolarPhi 14 0 + 21 * countCommitsChunks bipolarSteps_SqAltF0F1_1) ∧
    (2 * countSilentChunks bipolarSteps_SqAltF0F1_1 +
      bipolarPhi 13 7 ≤
      bipolarPhi 14 0 + 16 * countCommitsChunks bipolarSteps_SqAltF0F1_1) :=
  theorem_bipolarTrace_linear_work 14 0 13 7 bipolarSteps_SqAltF0F1_1 (by decide)

theorem SqAltF0F1_1_ram_and_word_width :
    let N := cert_SqAltF0F1_1.nInit + cert_SqAltF0F1_1.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_SqAltF0F1_1.wordWidthRAM ∧
    cert_SqAltF0F1_1.maxCoordBits ≤ cert_SqAltF0F1_1.wordWidthRAM ∧
    cert_SqAltF0F1_1.ramTotal + cert_SqAltF0F1_1.psiEnd ≤
      cert_SqAltF0F1_1.psiInit + cert_SqAltF0F1_1.ramConstC * (N + cert_SqAltF0F1_1.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_SqAltF0F1_1 (by decide)

theorem SqAltF0F1_1_in_Cv1_base : isInCv1Base cert_SqAltF0F1_1 = true := by decide

theorem SqAltF0F1_1_in_Cv1_strict : isInCv1Strict cert_SqAltF0F1_1 = true := by decide

def dagNodes_SqAltF0F1_1 : List BitNode :=
  [
    .lit 554185007105 45, .lit 4194560 27, .cat 0 1 72 1, .lit 16385 19, .cat 0 3 64 1, .lit 0 8,
    .cat 4 5 72 2, .lit 55529766395905 48, .cat 7 1 75 1, .lit 101 9, .lit 2322172853370881 58, .cat 10 5 66 1,
    .cat 9 11 75 2
  ]

def transportEntries_SqAltF0F1_1 : List (List TransportEntry) :=
  [
    [⟨.ptr, 0, 0, 0⟩, ⟨.splitBLeft 0, 0, 4, 0⟩, ⟨.splitBLeft 1, 0, 6, 0⟩, ⟨.lit, 1, 3, 0⟩, ⟨.splitBRight 3, 1, 4, (-45)⟩, ⟨.lit, 1, 5, 19⟩, ⟨.splitB 4 5, 1, 6, (-45)⟩, ⟨.splitA 2 6, 2, 6, 0⟩, ⟨.lit, 7, 9, 0⟩, ⟨.lit, 7, 10, 9⟩, ⟨.splitBLeft 9, 7, 11, 9⟩, ⟨.splitB 8 10, 7, 12, 0⟩, ⟨.lit, 1, 10, (-39)⟩, ⟨.splitB 12 5, 1, 11, (-39)⟩, ⟨.splitBRight 13, 1, 12, (-48)⟩, ⟨.splitA 11 14, 8, 12, 0⟩, ⟨.symm 15, 12, 8, 0⟩]
  ]

def transportQueries_SqAltF0F1_1 : List (Nat × Nat × Nat) :=
  [(2, 6, 7), (8, 12, 15), (12, 8, 16)]

set_option maxRecDepth 8192 in
theorem SqAltF0F1_1_transport_all_sameBits :
    ∀ q ∈ transportQueries_SqAltF0F1_1,
      SameBits (BTree.ofList dagNodes_SqAltF0F1_1) 4 q.1 q.2.1 :=
  theorem_fullTransportCert_sound dagNodes_SqAltF0F1_1 4 (by decide)
    transportEntries_SqAltF0F1_1 transportQueries_SqAltF0F1_1 (by decide)

/-! ### Witness `SqAltF0F1(2)` (`n0 = 84`, `u = 445`, `T_silent = 1615`, `ann = 105`, `comm = 31`, `|Transport| = 631`) -/

def cert_SqAltF0F1_2 : PrefixTraceCert :=
  ⟨84, 445, 1615, 105, 31, 64, 3579, 5883, 13, 1218, 2825, 17890, 88, 6354, 10, 64, 12, 1, 10⟩

def bipolarSteps_SqAltF0F1_2 : List (List BipolarStep) :=
  [
    [⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem SqAltF0F1_2_bipolar_linear_work :
    (chunksSteps bipolarSteps_SqAltF0F1_2 + totalBornChunks bipolarSteps_SqAltF0F1_2 +
      bipolarPhi 37 19 ≤
      bipolarPhi 20 0 + 21 * countCommitsChunks bipolarSteps_SqAltF0F1_2) ∧
    (2 * countSilentChunks bipolarSteps_SqAltF0F1_2 +
      bipolarPhi 37 19 ≤
      bipolarPhi 20 0 + 16 * countCommitsChunks bipolarSteps_SqAltF0F1_2) :=
  theorem_bipolarTrace_linear_work 20 0 37 19 bipolarSteps_SqAltF0F1_2 (by decide)

theorem SqAltF0F1_2_ram_and_word_width :
    let N := cert_SqAltF0F1_2.nInit + cert_SqAltF0F1_2.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_SqAltF0F1_2.wordWidthRAM ∧
    cert_SqAltF0F1_2.maxCoordBits ≤ cert_SqAltF0F1_2.wordWidthRAM ∧
    cert_SqAltF0F1_2.ramTotal + cert_SqAltF0F1_2.psiEnd ≤
      cert_SqAltF0F1_2.psiInit + cert_SqAltF0F1_2.ramConstC * (N + cert_SqAltF0F1_2.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_SqAltF0F1_2 (by decide)

theorem SqAltF0F1_2_in_Cv1_base : isInCv1Base cert_SqAltF0F1_2 = true := by decide

theorem SqAltF0F1_2_in_Cv1_strict : isInCv1Strict cert_SqAltF0F1_2 = true := by decide

def dagNodes_SqAltF0F1_2 : List BitNode :=
  [
    .lit 1 7, .lit 1 5, .lit 18146371051521 51, .lit 268451841 33, .lit 4429193217 39, .cat 3 4 72 1,
    .cat 2 5 123 2, .lit 134225921 32, .lit 554185007105 44, .cat 8 5 116 2, .cat 7 9 148 3, .cat 6 10 271 4,
    .cat 1 11 276 5, .cat 3 11 304 5, .cat 12 13 580 6, .cat 0 14 587 7, .cat 7 14 612 7, .cat 15 16 1199 8,
    .lit 4194560 27, .cat 17 18 1226 9, .cat 0 19 1233 10, .lit 129 14, .lit 2322172853370881 58, .cat 1 22 63 1,
    .lit 1 14, .cat 23 24 77 2, .cat 25 22 135 3, .cat 0 26 142 4, .lit 1 13, .cat 27 28 155 5,
    .cat 29 26 290 6, .cat 1 30 295 7, .cat 31 24 309 8, .cat 32 30 599 9, .cat 21 33 613 10, .cat 34 28 626 11,
    .cat 35 33 1225 12, .lit 0 8, .cat 36 37 1233 13, .lit 357 11, .cat 0 33 606 10, .cat 40 28 619 11,
    .cat 41 33 1218 12, .cat 42 37 1226 13, .cat 39 43 1237 14, .lit 45697 18, .cat 2 3 84 1, .cat 4 7 71 1,
    .cat 46 47 155 2, .cat 8 3 77 1, .cat 48 49 232 3, .cat 1 50 237 4, .cat 4 3 72 1, .cat 51 52 309 5,
    .cat 53 50 541 6, .cat 45 54 559 7, .cat 55 47 630 8, .cat 56 54 1171 9, .cat 4 18 66 1, .cat 57 58 1237 10,
    .lit 1 3, .lit 12929 15, .cat 61 14 595 7, .cat 62 16 1207 8, .cat 63 18 1234 9, .cat 60 64 1237 10,
    .lit 12929 17, .lit 129 12, .cat 49 47 148 2, .cat 67 68 160 3, .cat 49 52 149 2, .cat 0 68 155 3,
    .cat 70 71 304 4, .cat 69 72 464 5, .cat 66 73 481 6, .cat 68 73 612 6, .cat 74 75 1093 7, .cat 49 58 143 2,
    .cat 76 77 1236 8, .lit 101 10, .cat 79 43 1236 14, .lit 0 2, .cat 81 64 1236 10, .lit 1462305 23,
    .cat 49 47 148 2, .cat 0 84 155 3, .cat 49 52 149 2, .cat 85 86 304 4, .cat 83 87 327 5, .cat 85 84 303 4,
    .cat 88 89 630 6, .cat 1 87 309 5, .cat 90 91 939 7, .cat 49 58 143 2, .cat 85 93 298 4, .cat 92 94 1237 8,
    .cat 91 89 612 6, .cat 66 96 629 7, .cat 91 94 607 6, .cat 97 98 1236 8, .lit 1 4, .lit 4737 13,
    .cat 101 14 593 7, .cat 102 16 1205 8, .cat 103 18 1232 9, .cat 100 104 1236 10, .cat 1 87 309 5, .cat 106 89 612 6,
    .cat 61 107 627 7, .cat 106 94 607 6, .cat 108 109 1234 8, .cat 60 110 1237 9, .cat 61 107 627 7, .cat 112 109 1234 8,
    .cat 60 113 1237 9, .lit 11 6, .lit 641 12, .cat 116 14 592 7, .cat 117 16 1204 8, .cat 118 18 1231 9,
    .cat 115 119 1237 10
  ]

def transportEntries_SqAltF0F1_2 : List (List TransportEntry) :=
  [
    [⟨.lit, 0, 21, 0⟩, ⟨.splitBLeft 0, 0, 34, 0⟩, ⟨.splitBLeft 1, 0, 35, 0⟩, ⟨.splitBLeft 2, 0, 36, 0⟩, ⟨.splitBLeft 3, 0, 38, 0⟩, ⟨.lit, 0, 21, (-7)⟩, ⟨.splitALeft 5, 15, 21, (-7)⟩, ⟨.ptr, 1, 1, 0⟩, ⟨.splitALeft 7, 12, 1, 0⟩, ⟨.lit, 2, 0, 0⟩, ⟨.splitALeft 9, 6, 0, 0⟩, ⟨.lit, 2, 1, 7⟩, ⟨.lit, 2, 22, 12⟩, ⟨.splitB 11 12, 2, 23, 7⟩, ⟨.splitBLeft 13, 2, 25, 7⟩, ⟨.lit, 3, 22, (-39)⟩, ⟨.splitBRight 15, 3, 23, (-44)⟩, ⟨.splitALeft 16, 5, 23, (-44)⟩, ⟨.lit, 3, 24, 19⟩, ⟨.splitALeft 18, 5, 24, 19⟩, ⟨.splitB 17 19, 5, 25, (-44)⟩, ⟨.splitA 14 20, 6, 25, 7⟩, ⟨.lit, 4, 22, 0⟩, ⟨.splitARight 22, 5, 22, 33⟩, ⟨.splitARight 23, 6, 22, 84⟩, ⟨.splitB 21 24, 6, 26, 7⟩, ⟨.splitB 10 25, 6, 27, 0⟩, ⟨.splitBLeft 26, 6, 29, 0⟩, ⟨.lit, 7, 22, (-39)⟩, ⟨.splitBRight 28, 7, 26, (-116)⟩, ⟨.splitBRight 29, 7, 27, (-123)⟩, ⟨.splitALeft 30, 10, 27, (-123)⟩],
    [⟨.lit, 7, 28, 19⟩, ⟨.splitALeft 32, 10, 28, 19⟩, ⟨.splitB 31 33, 10, 29, (-123)⟩, ⟨.splitA 27 34, 11, 29, 0⟩, ⟨.splitARight 35, 12, 29, 5⟩, ⟨.lit, 8, 1, 0⟩, ⟨.lit, 8, 22, 5⟩, ⟨.splitB 37 38, 8, 23, 0⟩, ⟨.splitBLeft 39, 8, 25, 0⟩, ⟨.splitA 40 20, 9, 25, 0⟩, ⟨.splitARight 23, 9, 22, 77⟩, ⟨.splitB 41 42, 9, 26, 0⟩, ⟨.splitARight 43, 10, 26, 32⟩, ⟨.splitARight 44, 11, 26, 155⟩, ⟨.splitARight 45, 12, 26, 160⟩, ⟨.splitB 36 46, 12, 30, 5⟩, ⟨.splitB 8 47, 12, 31, 0⟩, ⟨.splitBLeft 48, 12, 32, 0⟩, ⟨.splitBRight 15, 3, 26, (-116)⟩, ⟨.splitBRight 50, 3, 30, (-271)⟩, ⟨.splitBRight 51, 3, 31, (-276)⟩, ⟨.splitALeft 52, 13, 31, (-276)⟩, ⟨.splitALeft 18, 13, 24, 19⟩, ⟨.splitB 53 54, 13, 32, (-276)⟩, ⟨.splitA 49 55, 14, 32, 0⟩, ⟨.splitARight 56, 15, 32, 7⟩, ⟨.splitB 35 45, 11, 30, 0⟩, ⟨.splitARight 58, 13, 30, 33⟩, ⟨.splitARight 59, 14, 30, 309⟩, ⟨.splitARight 60, 15, 30, 316⟩, ⟨.splitB 57 61, 15, 33, 7⟩, ⟨.splitB 6 62, 15, 34, (-7)⟩],
    [⟨.splitBLeft 63, 15, 35, (-7)⟩, ⟨.splitBRight 29, 7, 30, (-271)⟩, ⟨.splitBRight 65, 7, 33, (-580)⟩, ⟨.splitALeft 66, 16, 33, (-580)⟩, ⟨.splitBRight 67, 16, 34, (-594)⟩, ⟨.splitALeft 32, 16, 28, 19⟩, ⟨.splitB 68 69, 16, 35, (-594)⟩, ⟨.splitA 64 70, 17, 35, (-7)⟩, ⟨.splitB 56 60, 14, 33, 0⟩, ⟨.splitARight 72, 16, 33, 32⟩, ⟨.splitARight 73, 17, 33, 619⟩, ⟨.splitB 71 74, 17, 36, (-7)⟩, ⟨.lit, 18, 22, (-39)⟩, ⟨.splitBRight 76, 18, 26, (-116)⟩, ⟨.splitBRight 77, 18, 30, (-271)⟩, ⟨.splitBRight 78, 18, 33, (-580)⟩, ⟨.splitBRight 79, 18, 36, (-1206)⟩, ⟨.splitA 75 80, 19, 36, (-7)⟩, ⟨.lit, 18, 37, 19⟩, ⟨.splitARight 82, 19, 37, 1218⟩, ⟨.splitB 81 83, 19, 38, (-7)⟩, ⟨.splitA 4 84, 20, 38, 0⟩, ⟨.lit, 39, 45, 0⟩, ⟨.splitBLeft 86, 39, 55, 0⟩, ⟨.splitBLeft 87, 39, 56, 0⟩, ⟨.splitBLeft 88, 39, 57, 0⟩, ⟨.splitBLeft 89, 39, 59, 0⟩, ⟨.lit, 0, 45, (-11)⟩, ⟨.splitBLeft 91, 0, 55, (-11)⟩, ⟨.splitBLeft 7, 1, 51, 0⟩, ⟨.symm 9, 0, 2, 0⟩, ⟨.splitBLeft 94, 0, 46, 0⟩],
    [⟨.symm 14, 25, 2, (-7)⟩, ⟨.symm 16, 23, 3, 44⟩, ⟨.symm 18, 24, 3, (-19)⟩, ⟨.splitA 97 98, 25, 3, 44⟩, ⟨.splitB 96 99, 25, 46, (-7)⟩, ⟨.splitALeft 100, 26, 46, (-7)⟩, ⟨.splitA 95 101, 27, 46, 0⟩, ⟨.symm 22, 22, 4, 0⟩, ⟨.symm 28, 22, 7, 39⟩, ⟨.splitB 103 104, 22, 47, 0⟩, ⟨.splitARight 105, 26, 47, 77⟩, ⟨.splitARight 106, 27, 47, 84⟩, ⟨.splitB 102 107, 27, 48, 0⟩, ⟨.symm 32, 28, 7, (-19)⟩, ⟨.splitBRight 109, 28, 47, (-58)⟩, ⟨.splitBRight 110, 28, 48, (-142)⟩, ⟨.splitA 108 111, 29, 48, 0⟩, ⟨.splitBLeft 112, 29, 50, 0⟩, ⟨.splitBRight 113, 29, 51, (-5)⟩, ⟨.symm 39, 23, 8, 0⟩, ⟨.splitB 115 97, 23, 49, 0⟩, ⟨.splitBRight 98, 24, 49, (-63)⟩, ⟨.splitA 116 117, 25, 49, 0⟩, ⟨.splitALeft 118, 26, 49, 0⟩, ⟨.splitBRight 119, 26, 50, (-155)⟩, ⟨.splitBRight 120, 26, 51, (-160)⟩, ⟨.splitA 114 121, 30, 51, (-5)⟩, ⟨.splitA 93 122, 31, 51, 0⟩, ⟨.symm 15, 22, 3, 39⟩, ⟨.splitB 103 124, 22, 52, 0⟩, ⟨.splitARight 125, 26, 52, 77⟩, ⟨.splitARight 126, 30, 52, 232⟩],
    [⟨.splitARight 127, 31, 52, 237⟩, ⟨.splitB 123 128, 31, 53, 0⟩, ⟨.splitBRight 98, 24, 52, (-58)⟩, ⟨.splitBRight 130, 24, 53, (-295)⟩, ⟨.splitA 129 131, 32, 53, 0⟩, ⟨.splitBLeft 132, 32, 54, 0⟩, ⟨.splitBRight 133, 32, 55, (-18)⟩, ⟨.splitA 113 120, 30, 50, 0⟩, ⟨.splitBRight 135, 30, 54, (-309)⟩, ⟨.splitBRight 136, 30, 55, (-327)⟩, ⟨.splitA 134 137, 33, 55, (-18)⟩, ⟨.splitA 92 138, 40, 55, (-11)⟩, ⟨.splitALeft 139, 41, 55, (-11)⟩, ⟨.splitARight 106, 30, 47, 232⟩, ⟨.splitARight 141, 33, 47, 541⟩, ⟨.splitARight 142, 40, 47, 548⟩, ⟨.splitA 143 110, 41, 47, 548⟩, ⟨.splitB 140 144, 41, 56, (-11)⟩, ⟨.splitBLeft 145, 41, 57, (-11)⟩, ⟨.splitA 133 136, 33, 54, 0⟩, ⟨.splitBRight 147, 33, 57, (-630)⟩, ⟨.splitA 146 148, 42, 57, (-11)⟩, ⟨.splitALeft 149, 43, 57, (-11)⟩, ⟨.symm 76, 22, 18, 39⟩, ⟨.splitB 103 151, 22, 58, 0⟩, ⟨.splitARight 152, 26, 58, 77⟩, ⟨.splitARight 153, 30, 58, 232⟩, ⟨.splitARight 154, 33, 58, 541⟩, ⟨.splitARight 155, 42, 58, 1160⟩, ⟨.symm 82, 37, 18, (-19)⟩, ⟨.splitBRight 157, 37, 58, (-58)⟩, ⟨.splitA 156 158, 43, 58, 1160⟩],
    [⟨.splitB 150 159, 43, 59, (-11)⟩, ⟨.splitA 90 160, 44, 59, 0⟩, ⟨.lit, 60, 45, 0⟩, ⟨.splitBLeft 162, 60, 55, 0⟩, ⟨.splitBLeft 163, 60, 56, 0⟩, ⟨.splitBLeft 164, 60, 57, 0⟩, ⟨.splitBLeft 165, 60, 59, 0⟩, ⟨.lit, 61, 45, (-3)⟩, ⟨.splitBLeft 167, 61, 55, (-3)⟩, ⟨.ptr, 2, 2, 0⟩, ⟨.splitBLeft 169, 2, 46, 0⟩, ⟨.ptr, 3, 3, 0⟩, ⟨.splitALeft 171, 5, 3, 0⟩, ⟨.splitBRight 172, 5, 46, (-51)⟩, ⟨.splitA 170 173, 6, 46, 0⟩, ⟨.ptr, 4, 4, 0⟩, ⟨.splitBLeft 175, 4, 47, 0⟩, ⟨.splitARight 176, 5, 47, 33⟩, ⟨.splitARight 177, 6, 47, 84⟩, ⟨.splitB 174 178, 6, 48, 0⟩, ⟨.splitBLeft 179, 6, 50, 0⟩, ⟨.splitBRight 180, 6, 51, (-5)⟩, ⟨.ptr, 7, 7, 0⟩, ⟨.splitBRight 182, 7, 47, (-39)⟩, ⟨.splitALeft 183, 10, 47, (-39)⟩, ⟨.splitBRight 184, 10, 48, (-123)⟩, ⟨.ptr, 8, 8, 0⟩, ⟨.splitBLeft 186, 8, 49, 0⟩, ⟨.splitBRight 172, 5, 49, (-44)⟩, ⟨.splitA 187 188, 9, 49, 0⟩, ⟨.splitARight 189, 10, 49, 32⟩, ⟨.splitB 185 190, 10, 50, (-123)⟩],
    [⟨.splitBRight 191, 10, 51, (-128)⟩, ⟨.splitA 181 192, 11, 51, (-5)⟩, ⟨.splitA 93 193, 12, 51, 0⟩, ⟨.splitBLeft 175, 4, 52, 0⟩, ⟨.splitARight 195, 5, 52, 33⟩, ⟨.splitARight 196, 9, 52, 77⟩, ⟨.splitARight 197, 10, 52, 109⟩, ⟨.splitARight 198, 11, 52, 232⟩, ⟨.splitARight 199, 12, 52, 237⟩, ⟨.splitB 194 200, 12, 53, 0⟩, ⟨.splitBLeft 201, 12, 54, 0⟩, ⟨.splitBRight 202, 12, 55, (-18)⟩, ⟨.splitBRight 171, 3, 52, (-39)⟩, ⟨.splitALeft 204, 13, 52, (-39)⟩, ⟨.splitBRight 205, 13, 53, (-276)⟩, ⟨.splitA 180 191, 11, 50, 0⟩, ⟨.splitARight 207, 13, 50, 33⟩, ⟨.splitB 206 208, 13, 54, (-276)⟩, ⟨.splitBRight 209, 13, 55, (-294)⟩, ⟨.splitA 203 210, 14, 55, (-18)⟩, ⟨.splitA 168 211, 62, 55, (-3)⟩, ⟨.splitARight 177, 9, 47, 77⟩, ⟨.splitARight 213, 10, 47, 109⟩, ⟨.splitARight 214, 11, 47, 232⟩, ⟨.splitARight 215, 13, 47, 265⟩, ⟨.splitARight 216, 14, 47, 541⟩, ⟨.splitARight 217, 62, 47, 556⟩, ⟨.splitB 212 218, 62, 56, (-3)⟩, ⟨.splitBLeft 219, 62, 57, (-3)⟩, ⟨.splitALeft 183, 16, 47, (-39)⟩, ⟨.splitBRight 221, 16, 56, (-598)⟩, ⟨.splitA 202 209, 14, 54, 0⟩],
    [⟨.splitARight 223, 16, 54, 32⟩, ⟨.splitB 222 224, 16, 57, (-598)⟩, ⟨.splitA 220 225, 63, 57, (-3)⟩, ⟨.splitALeft 226, 64, 57, (-3)⟩, ⟨.splitBLeft 175, 4, 58, 0⟩, ⟨.splitARight 228, 5, 58, 33⟩, ⟨.splitARight 229, 9, 58, 77⟩, ⟨.splitARight 230, 10, 58, 109⟩, ⟨.splitARight 231, 11, 58, 232⟩, ⟨.splitARight 232, 13, 58, 265⟩, ⟨.splitARight 233, 14, 58, 541⟩, ⟨.splitARight 234, 16, 58, 573⟩, ⟨.splitARight 235, 63, 58, 1168⟩, ⟨.ptr, 18, 18, 0⟩, ⟨.splitBRight 237, 18, 58, (-39)⟩, ⟨.splitA 236 238, 64, 58, 1168⟩, ⟨.splitB 227 239, 64, 59, (-3)⟩, ⟨.splitA 166 240, 65, 59, 0⟩, ⟨.lit, 66, 79, 0⟩, ⟨.splitALeft 242, 74, 79, 0⟩, ⟨.splitALeft 243, 76, 79, 0⟩, ⟨.lit, 66, 0, 10⟩, ⟨.splitALeft 245, 74, 0, 10⟩, ⟨.lit, 67, 1, 0⟩, ⟨.splitALeft 247, 69, 1, 0⟩, ⟨.lit, 67, 0, 5⟩, ⟨.splitBLeft 249, 67, 27, 5⟩, ⟨.splitBLeft 250, 67, 29, 5⟩, ⟨.symm 119, 49, 26, 0⟩, ⟨.splitBRight 252, 49, 27, (-7)⟩, ⟨.symm 107, 47, 27, (-84)⟩, ⟨.splitA 253 254, 68, 27, (-7)⟩],
    [⟨.symm 110, 47, 28, 58⟩, ⟨.splitARight 256, 68, 28, 135⟩, ⟨.splitB 255 257, 68, 29, (-7)⟩, ⟨.splitA 251 258, 69, 29, 5⟩, ⟨.splitBLeft 259, 69, 30, 5⟩, ⟨.splitB 248 260, 69, 31, 0⟩, ⟨.splitBLeft 261, 69, 32, 0⟩, ⟨.symm 126, 52, 26, (-77)⟩, ⟨.splitA 252 263, 70, 26, 0⟩, ⟨.splitBRight 264, 70, 30, (-155)⟩, ⟨.splitBRight 265, 70, 31, (-160)⟩, ⟨.splitALeft 266, 72, 31, (-160)⟩, ⟨.symm 130, 52, 24, 58⟩, ⟨.splitARight 268, 70, 24, 135⟩, ⟨.splitALeft 269, 72, 24, 135⟩, ⟨.splitB 267 270, 72, 32, (-160)⟩, ⟨.splitA 262 271, 73, 32, 0⟩, ⟨.splitARight 272, 74, 32, 17⟩, ⟨.ptr, 0, 0, 0⟩, ⟨.splitBLeft 274, 0, 27, 0⟩, ⟨.splitBLeft 275, 0, 29, 0⟩, ⟨.splitA 276 258, 71, 29, 0⟩, ⟨.splitBLeft 277, 71, 30, 0⟩, ⟨.splitARight 278, 72, 30, 149⟩, ⟨.splitARight 279, 73, 30, 309⟩, ⟨.splitARight 280, 74, 30, 326⟩, ⟨.splitB 273 281, 74, 33, 17⟩, ⟨.splitB 246 282, 74, 40, 10⟩, ⟨.splitBLeft 283, 74, 41, 10⟩, ⟨.symm 106, 47, 26, (-77)⟩, ⟨.splitA 252 285, 68, 26, 0⟩, ⟨.splitBRight 286, 68, 30, (-155)⟩],
    [⟨.splitBRight 287, 68, 33, (-464)⟩, ⟨.splitBRight 288, 68, 40, (-471)⟩, ⟨.splitALeft 289, 75, 40, (-471)⟩, ⟨.splitALeft 257, 75, 28, 135⟩, ⟨.splitB 290 291, 75, 41, (-471)⟩, ⟨.splitA 284 292, 76, 41, 10⟩, ⟨.splitB 272 280, 73, 33, 0⟩, ⟨.splitARight 294, 75, 33, 148⟩, ⟨.splitARight 295, 76, 33, 629⟩, ⟨.splitB 293 296, 76, 42, 10⟩, ⟨.splitBLeft 297, 76, 43, 10⟩, ⟨.splitB 244 298, 76, 80, 0⟩, ⟨.symm 153, 58, 26, (-77)⟩, ⟨.splitA 252 300, 77, 26, 0⟩, ⟨.splitBRight 301, 77, 30, (-155)⟩, ⟨.splitBRight 302, 77, 33, (-464)⟩, ⟨.splitBRight 303, 77, 42, (-1083)⟩, ⟨.symm 158, 58, 37, 58⟩, ⟨.splitARight 305, 77, 37, 135⟩, ⟨.splitB 304 306, 77, 43, (-1083)⟩, ⟨.splitBRight 307, 77, 80, (-1093)⟩, ⟨.splitA 299 308, 78, 80, 0⟩, ⟨.lit, 66, 81, 0⟩, ⟨.splitALeft 310, 74, 81, 0⟩, ⟨.splitALeft 311, 76, 81, 0⟩, ⟨.lit, 66, 61, 2⟩, ⟨.splitALeft 313, 74, 61, 2⟩, ⟨.lit, 67, 2, 5⟩, ⟨.splitBLeft 315, 67, 6, 5⟩, ⟨.lit, 8, 2, (-7)⟩, ⟨.splitALeft 317, 49, 2, (-7)⟩, ⟨.symm 188, 49, 5, 44⟩],
    [⟨.splitB 318 319, 49, 6, (-7)⟩, ⟨.symm 178, 47, 6, (-84)⟩, ⟨.splitA 320 321, 68, 6, (-7)⟩, ⟨.splitA 316 322, 69, 6, 5⟩, ⟨.symm 184, 47, 10, 39⟩, ⟨.splitARight 324, 68, 10, 116⟩, ⟨.splitARight 325, 69, 10, 128⟩, ⟨.splitB 323 326, 69, 11, 5⟩, ⟨.splitB 248 327, 69, 12, 0⟩, ⟨.symm 190, 49, 10, (-32)⟩, ⟨.symm 198, 52, 10, (-109)⟩, ⟨.splitA 329 330, 70, 10, (-32)⟩, ⟨.splitBRight 331, 70, 11, (-155)⟩, ⟨.splitBRight 332, 70, 12, (-160)⟩, ⟨.splitALeft 333, 72, 12, (-160)⟩, ⟨.splitA 328 334, 73, 12, 0⟩, ⟨.splitARight 335, 74, 12, 17⟩, ⟨.symm 204, 52, 3, 39⟩, ⟨.splitARight 337, 70, 3, 116⟩, ⟨.splitBLeft 338, 70, 13, 116⟩, ⟨.symm 10, 0, 6, 0⟩, ⟨.splitA 340 322, 71, 6, 0⟩, ⟨.splitARight 325, 71, 10, 123⟩, ⟨.splitB 341 342, 71, 11, 0⟩, ⟨.splitBRight 343, 71, 13, (-33)⟩, ⟨.splitA 339 344, 72, 13, 116⟩, ⟨.splitARight 345, 73, 13, 276⟩, ⟨.splitARight 346, 74, 13, 293⟩, ⟨.splitB 336 347, 74, 14, 17⟩, ⟨.splitB 314 348, 74, 62, 2⟩, ⟨.symm 214, 47, 10, (-109)⟩, ⟨.splitA 329 350, 68, 10, (-32)⟩],
    [⟨.splitBRight 351, 68, 11, (-155)⟩, ⟨.splitBRight 352, 68, 13, (-188)⟩, ⟨.splitBRight 353, 68, 14, (-464)⟩, ⟨.splitBRight 354, 68, 62, (-479)⟩, ⟨.splitALeft 355, 75, 62, (-479)⟩, ⟨.splitA 349 356, 76, 62, 2⟩, ⟨.symm 183, 47, 7, 39⟩, ⟨.splitARight 358, 68, 7, 116⟩, ⟨.splitBLeft 359, 68, 16, 116⟩, ⟨.splitB 335 346, 73, 14, 0⟩, ⟨.splitBRight 361, 73, 16, (-32)⟩, ⟨.splitA 360 362, 75, 16, 116⟩, ⟨.splitARight 363, 76, 16, 597⟩, ⟨.splitB 357 364, 76, 63, 2⟩, ⟨.splitBLeft 365, 76, 64, 2⟩, ⟨.splitB 312 366, 76, 82, 0⟩, ⟨.symm 189, 49, 9, 0⟩, ⟨.symm 230, 58, 9, (-77)⟩, ⟨.splitA 368 369, 77, 9, 0⟩, ⟨.splitBRight 370, 77, 10, (-32)⟩, ⟨.splitBRight 371, 77, 11, (-155)⟩, ⟨.splitBRight 372, 77, 13, (-188)⟩, ⟨.splitBRight 373, 77, 14, (-464)⟩, ⟨.splitBRight 374, 77, 16, (-496)⟩, ⟨.splitBRight 375, 77, 63, (-1091)⟩, ⟨.symm 238, 58, 18, 39⟩, ⟨.splitARight 377, 77, 18, 116⟩, ⟨.splitB 376 378, 77, 64, (-1091)⟩, ⟨.splitBRight 379, 77, 82, (-1093)⟩, ⟨.splitA 367 380, 78, 82, 0⟩, ⟨.lit, 39, 83, 0⟩, ⟨.splitBLeft 382, 39, 88, 0⟩],
    [⟨.splitBLeft 383, 39, 90, 0⟩, ⟨.splitBLeft 384, 39, 92, 0⟩, ⟨.splitBLeft 385, 39, 95, 0⟩, ⟨.lit, 0, 83, (-11)⟩, ⟨.splitBLeft 387, 0, 88, (-11)⟩, ⟨.lit, 1, 83, (-18)⟩, ⟨.splitALeft 389, 31, 83, (-18)⟩, ⟨.splitALeft 390, 32, 83, (-18)⟩, ⟨.symm 275, 27, 0, 0⟩, ⟨.symm 253, 27, 49, 7⟩, ⟨.splitB 393 107, 27, 84, 7⟩, ⟨.splitB 392 394, 27, 85, 0⟩, ⟨.splitBRight 110, 28, 84, (-135)⟩, ⟨.splitBRight 396, 28, 85, (-142)⟩, ⟨.splitA 395 397, 29, 85, 0⟩, ⟨.splitALeft 398, 30, 85, 0⟩, ⟨.splitARight 399, 31, 85, 5⟩, ⟨.splitB 119 126, 26, 86, 0⟩, ⟨.splitARight 401, 30, 86, 155⟩, ⟨.splitARight 402, 31, 86, 160⟩, ⟨.splitB 400 403, 31, 87, 5⟩, ⟨.splitBRight 130, 24, 86, (-135)⟩, ⟨.splitBRight 405, 24, 87, (-290)⟩, ⟨.splitA 404 406, 32, 87, 5⟩, ⟨.splitB 391 407, 32, 88, (-18)⟩, ⟨.splitALeft 408, 33, 88, (-18)⟩, ⟨.splitA 388 409, 40, 88, (-11)⟩, ⟨.splitALeft 410, 41, 88, (-11)⟩, ⟨.splitB 119 106, 26, 84, 0⟩, ⟨.splitARight 412, 30, 84, 155⟩, ⟨.splitB 399 413, 30, 89, 0⟩, ⟨.splitARight 414, 33, 89, 309⟩],
    [⟨.splitARight 415, 40, 89, 316⟩, ⟨.splitBRight 396, 28, 89, (-290)⟩, ⟨.splitA 416 417, 41, 89, 316⟩, ⟨.splitB 411 418, 41, 90, (-11)⟩, ⟨.splitBLeft 419, 41, 92, (-11)⟩, ⟨.splitALeft 7, 31, 1, 0⟩, ⟨.splitB 421 404, 31, 91, 0⟩, ⟨.splitBRight 406, 24, 91, (-295)⟩, ⟨.splitA 422 423, 32, 91, 0⟩, ⟨.splitALeft 424, 33, 91, 0⟩, ⟨.splitBRight 425, 33, 92, (-630)⟩, ⟨.splitA 420 426, 42, 92, (-11)⟩, ⟨.splitALeft 427, 43, 92, (-11)⟩, ⟨.splitB 119 153, 26, 93, 0⟩, ⟨.splitARight 429, 30, 93, 155⟩, ⟨.splitB 399 430, 30, 94, 0⟩, ⟨.splitARight 431, 33, 94, 309⟩, ⟨.splitARight 432, 42, 94, 928⟩, ⟨.splitBRight 158, 37, 93, (-135)⟩, ⟨.splitBRight 434, 37, 94, (-290)⟩, ⟨.splitA 433 435, 43, 94, 928⟩, ⟨.splitB 428 436, 43, 95, (-11)⟩, ⟨.splitA 386 437, 44, 95, 0⟩, ⟨.lit, 60, 83, 0⟩, ⟨.splitBLeft 439, 60, 88, 0⟩, ⟨.splitBLeft 440, 60, 90, 0⟩, ⟨.splitBLeft 441, 60, 92, 0⟩, ⟨.splitBLeft 442, 60, 95, 0⟩, ⟨.lit, 61, 83, (-3)⟩, ⟨.splitBLeft 444, 61, 88, (-3)⟩, ⟨.splitALeft 389, 12, 83, (-18)⟩, ⟨.symm 320, 6, 49, 7⟩],
    [⟨.splitB 447 178, 6, 84, 7⟩, ⟨.splitB 10 448, 6, 85, 0⟩, ⟨.splitBRight 183, 7, 84, (-116)⟩, ⟨.splitALeft 450, 10, 84, (-116)⟩, ⟨.splitBRight 451, 10, 85, (-123)⟩, ⟨.splitA 449 452, 11, 85, 0⟩, ⟨.splitARight 453, 12, 85, 5⟩, ⟨.splitB 190 198, 10, 86, 32⟩, ⟨.splitARight 455, 11, 86, 155⟩, ⟨.splitARight 456, 12, 86, 160⟩, ⟨.splitB 454 457, 12, 87, 5⟩, ⟨.splitB 446 458, 12, 88, (-18)⟩, ⟨.splitBRight 204, 3, 86, (-116)⟩, ⟨.splitBRight 460, 3, 87, (-271)⟩, ⟨.splitALeft 461, 13, 87, (-271)⟩, ⟨.splitBRight 462, 13, 88, (-294)⟩, ⟨.splitA 459 463, 14, 88, (-18)⟩, ⟨.splitA 445 464, 62, 88, (-3)⟩, ⟨.splitB 189 213, 9, 84, 0⟩, ⟨.splitARight 466, 10, 84, 32⟩, ⟨.splitARight 467, 11, 84, 155⟩, ⟨.splitB 453 468, 11, 89, 0⟩, ⟨.splitARight 469, 13, 89, 33⟩, ⟨.splitARight 470, 14, 89, 309⟩, ⟨.splitARight 471, 62, 89, 324⟩, ⟨.splitB 465 472, 62, 90, (-3)⟩, ⟨.splitBLeft 473, 62, 92, (-3)⟩, ⟨.splitBRight 450, 7, 89, (-271)⟩, ⟨.splitALeft 475, 16, 89, (-271)⟩, ⟨.splitBRight 476, 16, 90, (-598)⟩, ⟨.splitB 8 458, 12, 91, 0⟩, ⟨.splitBRight 462, 13, 91, (-276)⟩],
    [⟨.splitA 478 479, 14, 91, 0⟩, ⟨.splitARight 480, 16, 91, 32⟩, ⟨.splitB 477 481, 16, 92, (-598)⟩, ⟨.splitA 474 482, 63, 92, (-3)⟩, ⟨.splitALeft 483, 64, 92, (-3)⟩, ⟨.splitB 189 230, 9, 93, 0⟩, ⟨.splitARight 485, 10, 93, 32⟩, ⟨.splitARight 486, 11, 93, 155⟩, ⟨.splitB 453 487, 11, 94, 0⟩, ⟨.splitARight 488, 13, 94, 33⟩, ⟨.splitARight 489, 14, 94, 309⟩, ⟨.splitARight 490, 16, 94, 341⟩, ⟨.splitARight 491, 63, 94, 936⟩, ⟨.splitBRight 238, 18, 93, (-116)⟩, ⟨.splitBRight 493, 18, 94, (-271)⟩, ⟨.splitA 492 494, 64, 94, 936⟩, ⟨.splitB 484 495, 64, 95, (-3)⟩, ⟨.splitA 443 496, 65, 95, 0⟩, ⟨.splitALeft 242, 97, 79, 0⟩, ⟨.splitBLeft 245, 66, 40, 10⟩, ⟨.splitBLeft 499, 66, 41, 10⟩, ⟨.symm 425, 91, 33, 0⟩, ⟨.splitBRight 501, 91, 40, (-7)⟩, ⟨.symm 416, 89, 40, (-316)⟩, ⟨.splitA 502 503, 96, 40, (-7)⟩, ⟨.symm 417, 89, 28, 290⟩, ⟨.splitARight 505, 96, 28, 599⟩, ⟨.splitB 504 506, 96, 41, (-7)⟩, ⟨.splitA 500 507, 97, 41, 10⟩, ⟨.splitBLeft 508, 97, 42, 10⟩, ⟨.splitBLeft 509, 97, 43, 10⟩, ⟨.splitB 498 510, 97, 80, 0⟩],
    [⟨.symm 432, 94, 33, (-309)⟩, ⟨.splitA 501 512, 98, 33, 0⟩, ⟨.splitBRight 513, 98, 42, (-619)⟩, ⟨.symm 435, 94, 37, 290⟩, ⟨.splitARight 515, 98, 37, 599⟩, ⟨.splitB 514 516, 98, 43, (-619)⟩, ⟨.splitBRight 517, 98, 80, (-629)⟩, ⟨.splitA 511 518, 99, 80, 0⟩, ⟨.lit, 66, 100, 0⟩, ⟨.splitALeft 520, 97, 100, 0⟩, ⟨.lit, 66, 101, 4⟩, ⟨.splitBLeft 522, 66, 102, 4⟩, ⟨.symm 480, 91, 14, 0⟩, ⟨.splitBRight 524, 91, 102, (-13)⟩, ⟨.symm 471, 89, 14, (-309)⟩, ⟨.splitBRight 526, 89, 102, (-322)⟩, ⟨.splitA 525 527, 96, 102, (-13)⟩, ⟨.splitA 523 528, 97, 102, 4⟩, ⟨.symm 476, 89, 16, 271⟩, ⟨.splitARight 530, 96, 16, 580⟩, ⟨.splitARight 531, 97, 16, 597⟩, ⟨.splitB 529 532, 97, 103, 4⟩, ⟨.splitBLeft 533, 97, 104, 4⟩, ⟨.splitB 521 534, 97, 105, 0⟩, ⟨.symm 490, 94, 14, (-309)⟩, ⟨.splitA 524 536, 98, 14, 0⟩, ⟨.splitBRight 537, 98, 16, (-32)⟩, ⟨.splitBRight 538, 98, 103, (-625)⟩, ⟨.symm 494, 94, 18, 271⟩, ⟨.splitARight 540, 98, 18, 580⟩, ⟨.splitB 539 541, 98, 104, (-625)⟩, ⟨.splitBRight 542, 98, 105, (-629)⟩],
    [⟨.splitA 535 543, 99, 105, 0⟩, ⟨.lit, 60, 39, 0⟩, ⟨.splitBLeft 545, 60, 44, 0⟩, ⟨.lit, 61, 39, (-3)⟩, ⟨.splitALeft 547, 108, 39, (-3)⟩, ⟨.splitALeft 548, 110, 39, (-3)⟩, ⟨.lit, 61, 0, 8⟩, ⟨.splitBLeft 550, 61, 40, 8⟩, ⟨.splitBLeft 551, 61, 41, 8⟩, ⟨.symm 421, 1, 31, 0⟩, ⟨.splitBLeft 553, 1, 32, 0⟩, ⟨.symm 407, 87, 32, (-5)⟩, ⟨.splitA 554 555, 106, 32, 0⟩, ⟨.splitBLeft 556, 106, 33, 0⟩, ⟨.splitBRight 557, 106, 40, (-7)⟩, ⟨.splitA 558 503, 107, 40, (-7)⟩, ⟨.splitARight 505, 107, 28, 599⟩, ⟨.splitB 559 560, 107, 41, (-7)⟩, ⟨.splitA 552 561, 108, 41, 8⟩, ⟨.splitBLeft 562, 108, 42, 8⟩, ⟨.splitBLeft 563, 108, 43, 8⟩, ⟨.splitA 557 512, 109, 33, 0⟩, ⟨.splitBRight 565, 109, 42, (-619)⟩, ⟨.splitARight 515, 109, 37, 599⟩, ⟨.splitB 566 567, 109, 43, (-619)⟩, ⟨.splitA 564 568, 110, 43, 8⟩, ⟨.splitB 549 569, 110, 44, (-3)⟩, ⟨.splitA 546 570, 111, 44, 0⟩, ⟨.symm 545, 39, 60, 0⟩, ⟨.symm 547, 39, 61, 3⟩, ⟨.splitBLeft 573, 39, 112, 3⟩, ⟨.splitBLeft 574, 39, 113, 3⟩],
    [⟨.splitB 572 575, 39, 114, 0⟩, ⟨.symm 552, 41, 61, (-8)⟩, ⟨.symm 561, 41, 107, 7⟩, ⟨.splitB 577 578, 41, 112, (-8)⟩, ⟨.splitALeft 579, 42, 112, (-8)⟩, ⟨.splitALeft 580, 43, 112, (-8)⟩, ⟨.symm 568, 43, 109, 619⟩, ⟨.splitB 581 582, 43, 113, (-8)⟩, ⟨.splitBRight 583, 43, 114, (-11)⟩, ⟨.splitA 576 584, 44, 114, 0⟩, ⟨.lit, 60, 115, 0⟩, ⟨.splitBLeft 586, 60, 120, 0⟩, ⟨.lit, 61, 115, (-3)⟩, ⟨.splitALeft 588, 108, 115, (-3)⟩, ⟨.splitALeft 589, 110, 115, (-3)⟩, ⟨.lit, 61, 116, 3⟩, ⟨.splitBLeft 591, 61, 117, 3⟩, ⟨.symm 8, 1, 12, 0⟩, ⟨.symm 458, 87, 12, (-5)⟩, ⟨.splitA 593 594, 106, 12, 0⟩, ⟨.symm 462, 87, 13, 271⟩, ⟨.splitARight 596, 106, 13, 276⟩, ⟨.splitB 595 597, 106, 14, 0⟩, ⟨.splitBRight 598, 106, 117, (-12)⟩, ⟨.splitBRight 526, 89, 117, (-321)⟩, ⟨.splitA 599 600, 107, 117, (-12)⟩, ⟨.splitA 592 601, 108, 117, 3⟩, ⟨.splitARight 530, 107, 16, 580⟩, ⟨.splitARight 603, 108, 16, 595⟩, ⟨.splitB 602 604, 108, 118, 3⟩, ⟨.splitBLeft 605, 108, 119, 3⟩, ⟨.splitA 598 536, 109, 14, 0⟩],
    [⟨.splitBRight 607, 109, 16, (-32)⟩, ⟨.splitBRight 608, 109, 118, (-624)⟩, ⟨.splitARight 540, 109, 18, 580⟩, ⟨.splitB 609 610, 109, 119, (-624)⟩, ⟨.splitA 606 611, 110, 119, 3⟩, ⟨.splitB 590 612, 110, 120, (-3)⟩, ⟨.splitA 587 613, 111, 120, 0⟩, ⟨.symm 586, 115, 60, 0⟩, ⟨.symm 588, 115, 61, 3⟩, ⟨.splitBLeft 616, 115, 112, 3⟩, ⟨.splitBLeft 617, 115, 113, 3⟩, ⟨.splitB 615 618, 115, 114, 0⟩, ⟨.symm 592, 117, 61, (-3)⟩, ⟨.symm 601, 117, 107, 12⟩, ⟨.splitB 620 621, 117, 112, (-3)⟩, ⟨.symm 603, 16, 107, (-580)⟩, ⟨.splitBRight 623, 16, 112, (-595)⟩, ⟨.splitA 622 624, 118, 112, (-3)⟩, ⟨.splitALeft 625, 119, 112, (-3)⟩, ⟨.symm 611, 119, 109, 624⟩, ⟨.splitB 626 627, 119, 113, (-3)⟩, ⟨.splitBRight 628, 119, 114, (-6)⟩, ⟨.splitA 619 629, 120, 114, 0⟩]
  ]

def transportQueries_SqAltF0F1_2 : List (Nat × Nat × Nat) :=
  [(20, 38, 85), (44, 59, 161), (65, 59, 241), (78, 80, 309), (78, 82, 381), (44, 95, 438), (65, 95, 497), (99, 80, 519), (99, 105, 544), (111, 44, 571), (44, 114, 585), (111, 120, 614), (120, 114, 630)]

set_option maxRecDepth 8192 in
theorem SqAltF0F1_2_transport_all_sameBits :
    ∀ q ∈ transportQueries_SqAltF0F1_2,
      SameBits (BTree.ofList dagNodes_SqAltF0F1_2) 16 q.1 q.2.1 :=
  theorem_fullTransportCert_sound dagNodes_SqAltF0F1_2 16 (by decide)
    transportEntries_SqAltF0F1_2 transportQueries_SqAltF0F1_2 (by decide)

/-! ### Witness `Comm4_Sq(1)` (`n0 = 124`, `u = 561`, `T_silent = 2021`, `ann = 127`, `comm = 26`, `|Transport| = 906`) -/

def cert_Comm4_Sq_1 : PrefixTraceCert :=
  ⟨124, 561, 2021, 127, 26, 71, 9307, 6039, 15, 2437, 3192, 21662, 128, 7772, 10, 64, 14, 1, 10⟩

def bipolarSteps_Comm4_Sq_1 : List (List BipolarStep) :=
  [
    [⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,1,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨true,0,0,0,2⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨true,0,0,2,0⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,2,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩],
    [⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩],
    [⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,2,0,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,4,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩],
    [⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,2,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩],
    [⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,1,1,0,1⟩, ⟨false,0,2,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,2⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,2,0,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩],
    [⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,3,0⟩, ⟨false,1,1,0,1⟩, ⟨false,1,1,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩, ⟨false,0,1,1,0⟩, ⟨false,1,0,0,0⟩, ⟨true,0,0,0,1⟩]
  ]

theorem Comm4_Sq_1_bipolar_linear_work :
    (chunksSteps bipolarSteps_Comm4_Sq_1 + totalBornChunks bipolarSteps_Comm4_Sq_1 +
      bipolarPhi 43 22 ≤
      bipolarPhi 30 0 + 21 * countCommitsChunks bipolarSteps_Comm4_Sq_1) ∧
    (2 * countSilentChunks bipolarSteps_Comm4_Sq_1 +
      bipolarPhi 43 22 ≤
      bipolarPhi 30 0 + 16 * countCommitsChunks bipolarSteps_Comm4_Sq_1) :=
  theorem_bipolarTrace_linear_work 30 0 43 22 bipolarSteps_Comm4_Sq_1 (by decide)

theorem Comm4_Sq_1_ram_and_word_width :
    let N := cert_Comm4_Sq_1.nInit + cert_Comm4_Sq_1.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_Comm4_Sq_1.wordWidthRAM ∧
    cert_Comm4_Sq_1.maxCoordBits ≤ cert_Comm4_Sq_1.wordWidthRAM ∧
    cert_Comm4_Sq_1.ramTotal + cert_Comm4_Sq_1.psiEnd ≤
      cert_Comm4_Sq_1.psiInit + cert_Comm4_Sq_1.ramConstC * (N + cert_Comm4_Sq_1.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_Comm4_Sq_1 (by decide)

theorem Comm4_Sq_1_in_Cv1_base : isInCv1Base cert_Comm4_Sq_1 = true := by decide

theorem Comm4_Sq_1_in_Cv1_strict : isInCv1Strict cert_Comm4_Sq_1 = true := by decide

def dagNodes_Comm4_Sq_1 : List BitNode :=
  [
    .lit 1 6, .lit 1 7, .lit 1 5, .lit 17871426031617 50, .lit 67112961 32, .lit 4362080257 38,
    .cat 4 5 70 1, .cat 3 6 120 2, .lit 134225921 33, .lit 279239987201 44, .cat 9 6 114 2, .cat 8 10 147 3,
    .cat 7 11 267 4, .cat 2 12 272 5, .lit 536903681 35, .cat 14 12 302 5, .cat 13 15 574 6, .cat 1 16 581 7,
    .lit 268451841 34, .cat 18 16 608 7, .cat 17 19 1189 8, .cat 0 20 1195 9, .cat 8 20 1222 9, .cat 21 22 2417 10,
    .lit 8389120 29, .cat 23 24 2446 11, .cat 0 25 2452 12, .lit 65 12, .lit 4573972667580417 58, .cat 0 28 64 1,
    .lit 1 12, .cat 29 30 76 2, .cat 31 28 134 3, .cat 0 32 140 4, .lit 1 13, .cat 33 34 153 5,
    .cat 35 32 287 6, .cat 2 36 292 7, .lit 1 15, .cat 37 38 307 8, .cat 39 36 594 9, .cat 1 40 601 10,
    .lit 1 14, .cat 41 42 615 11, .cat 43 40 1209 12, .cat 27 44 1221 13, .cat 45 34 1234 14, .cat 46 44 2443 15,
    .lit 0 9, .cat 47 48 2452 16, .lit 4069 14, .cat 0 44 1215 13, .cat 51 34 1228 14, .cat 52 44 2437 15,
    .cat 53 48 2446 16, .cat 50 54 2460 17, .lit 260417 20, .cat 3 4 82 1, .cat 5 8 71 1, .cat 57 58 153 2,
    .cat 9 4 76 1, .cat 59 60 229 3, .cat 2 61 234 4, .cat 5 14 73 1, .cat 62 63 307 5, .cat 64 61 536 6,
    .cat 1 65 543 7, .cat 5 18 72 1, .cat 66 67 615 8, .cat 68 65 1151 9, .cat 56 69 1171 10, .cat 70 58 1242 11,
    .cat 71 69 2393 12, .cat 5 24 67 1, .cat 72 73 2460 13, .lit 3 4, .lit 63809 16, .cat 76 20 1205 9,
    .cat 77 22 2427 10, .cat 78 24 2456 11, .cat 75 79 2460 12, .lit 129345 17, .lit 65 11, .cat 60 58 147 2,
    .cat 82 83 158 3, .cat 60 63 149 2, .cat 0 83 153 3, .cat 85 86 302 4, .cat 84 87 460 5, .cat 1 88 467 6,
    .cat 60 67 148 2, .cat 90 88 608 6, .cat 89 91 1075 7, .cat 81 92 1092 8, .cat 83 92 1222 8, .cat 93 94 2314 9,
    .cat 60 73 143 2, .cat 95 96 2457 10, .lit 2021 11, .cat 98 54 2457 17, .lit 3 2, .lit 31041 15,
    .cat 101 20 1204 9, .cat 102 22 2426 10, .cat 103 24 2455 11, .cat 100 104 2457 12, .lit 33 12, .cat 60 58 147 2,
    .cat 0 107 153 3, .cat 60 63 149 2, .cat 108 109 302 4, .cat 106 110 314 5, .cat 60 67 148 2, .cat 108 112 301 4,
    .cat 111 113 615 6, .cat 2 110 307 5, .cat 114 115 922 7, .cat 56 116 942 8, .cat 108 107 300 4, .cat 117 118 1242 9,
    .cat 119 116 2164 10, .cat 60 73 143 2, .cat 108 121 296 4, .cat 120 122 2460 11, .lit 15 6, .lit 14657 14,
    .cat 125 20 1203 9, .cat 126 22 2425 10, .cat 127 24 2454 11, .cat 124 128 2460 12, .lit 16556161 24, .cat 115 113 608 6,
    .cat 130 131 632 7, .cat 115 118 607 6, .cat 1 131 615 7, .cat 133 134 1222 8, .cat 132 135 1854 9, .cat 115 122 603 6,
    .cat 136 137 2457 10, .lit 15 4, .lit 6465 13, .cat 140 20 1202 9, .cat 141 22 2424 10, .cat 142 24 2453 11,
    .cat 139 143 2457 12, .cat 2 110 307 5, .cat 145 113 608 6, .cat 1 146 615 7, .cat 145 118 607 6, .cat 147 148 1222 8,
    .cat 56 149 1242 9, .cat 86 121 296 4, .cat 145 151 603 6, .cat 147 152 1218 8, .cat 150 153 2460 10, .lit 63 8,
    .lit 2369 12, .cat 156 20 1201 9, .cat 157 22 2423 10, .cat 158 24 2452 11, .cat 155 159 2460 12, .lit 1 1,
    .cat 76 149 1238 9, .cat 147 152 1218 8, .cat 162 163 2456 10, .cat 161 164 2457 11, .cat 76 149 1238 9, .cat 166 153 2456 10,
    .cat 161 167 2457 11, .lit 63 6, .lit 321 11, .cat 170 20 1200 9, .cat 171 22 2422 10, .cat 172 24 2451 11,
    .cat 169 173 2457 12
  ]

def transportEntries_Comm4_Sq_1 : List (List TransportEntry) :=
  [
    [⟨.lit, 0, 27, 0⟩, ⟨.splitBLeft 0, 0, 45, 0⟩, ⟨.splitBLeft 1, 0, 46, 0⟩, ⟨.splitBLeft 2, 0, 47, 0⟩, ⟨.splitBLeft 3, 0, 49, 0⟩, ⟨.lit, 0, 27, (-6)⟩, ⟨.splitALeft 5, 21, 27, (-6)⟩, ⟨.ptr, 1, 1, 0⟩, ⟨.splitALeft 7, 17, 1, 0⟩, ⟨.ptr, 2, 2, 0⟩, ⟨.splitALeft 9, 13, 2, 0⟩, ⟨.lit, 3, 0, 0⟩, ⟨.splitALeft 11, 7, 0, 0⟩, ⟨.lit, 3, 0, 6⟩, ⟨.lit, 3, 28, 12⟩, ⟨.splitB 13 14, 3, 29, 6⟩, ⟨.splitBLeft 15, 3, 31, 6⟩, ⟨.lit, 4, 28, (-38)⟩, ⟨.splitBRight 17, 4, 29, (-44)⟩, ⟨.splitALeft 18, 6, 29, (-44)⟩, ⟨.lit, 4, 30, 20⟩, ⟨.splitALeft 20, 6, 30, 20⟩, ⟨.splitB 19 21, 6, 31, (-44)⟩, ⟨.splitA 16 22, 7, 31, 6⟩, ⟨.lit, 5, 28, 0⟩, ⟨.splitARight 24, 6, 28, 32⟩, ⟨.splitARight 25, 7, 28, 82⟩, ⟨.splitB 23 26, 7, 32, 6⟩, ⟨.splitB 12 27, 7, 33, 0⟩, ⟨.splitBLeft 28, 7, 35, 0⟩, ⟨.lit, 8, 28, (-38)⟩, ⟨.splitBRight 30, 8, 32, (-114)⟩],
    [⟨.splitBRight 31, 8, 33, (-120)⟩, ⟨.splitALeft 32, 11, 33, (-120)⟩, ⟨.lit, 8, 34, 20⟩, ⟨.splitALeft 34, 11, 34, 20⟩, ⟨.splitB 33 35, 11, 35, (-120)⟩, ⟨.splitA 29 36, 12, 35, 0⟩, ⟨.splitARight 37, 13, 35, 5⟩, ⟨.lit, 9, 0, 0⟩, ⟨.lit, 9, 28, 6⟩, ⟨.splitB 39 40, 9, 29, 0⟩, ⟨.splitBLeft 41, 9, 31, 0⟩, ⟨.splitA 42 22, 10, 31, 0⟩, ⟨.splitARight 25, 10, 28, 76⟩, ⟨.splitB 43 44, 10, 32, 0⟩, ⟨.splitARight 45, 11, 32, 33⟩, ⟨.splitARight 46, 12, 32, 153⟩, ⟨.splitARight 47, 13, 32, 158⟩, ⟨.splitB 38 48, 13, 36, 5⟩, ⟨.splitB 10 49, 13, 37, 0⟩, ⟨.splitBLeft 50, 13, 39, 0⟩, ⟨.lit, 14, 28, (-38)⟩, ⟨.splitBRight 52, 14, 32, (-114)⟩, ⟨.splitBRight 53, 14, 36, (-267)⟩, ⟨.splitBRight 54, 14, 37, (-272)⟩, ⟨.splitALeft 55, 15, 37, (-272)⟩, ⟨.lit, 14, 38, 20⟩, ⟨.splitALeft 57, 15, 38, 20⟩, ⟨.splitB 56 58, 15, 39, (-272)⟩, ⟨.splitA 51 59, 16, 39, 0⟩, ⟨.splitARight 60, 17, 39, 7⟩, ⟨.splitB 37 47, 12, 36, 0⟩, ⟨.splitARight 62, 15, 36, 35⟩],
    [⟨.splitARight 63, 16, 36, 307⟩, ⟨.splitARight 64, 17, 36, 314⟩, ⟨.splitB 61 65, 17, 40, 7⟩, ⟨.splitB 8 66, 17, 41, 0⟩, ⟨.splitBLeft 67, 17, 43, 0⟩, ⟨.lit, 18, 28, (-38)⟩, ⟨.splitBRight 69, 18, 32, (-114)⟩, ⟨.splitBRight 70, 18, 36, (-267)⟩, ⟨.splitBRight 71, 18, 40, (-574)⟩, ⟨.splitBRight 72, 18, 41, (-581)⟩, ⟨.splitALeft 73, 19, 41, (-581)⟩, ⟨.lit, 18, 42, 20⟩, ⟨.splitALeft 75, 19, 42, 20⟩, ⟨.splitB 74 76, 19, 43, (-581)⟩, ⟨.splitA 68 77, 20, 43, 0⟩, ⟨.splitARight 78, 21, 43, 6⟩, ⟨.splitB 60 64, 16, 40, 0⟩, ⟨.splitARight 80, 19, 40, 34⟩, ⟨.splitARight 81, 20, 40, 615⟩, ⟨.splitARight 82, 21, 40, 621⟩, ⟨.splitB 79 83, 21, 44, 6⟩, ⟨.splitB 6 84, 21, 45, (-6)⟩, ⟨.splitBLeft 85, 21, 46, (-6)⟩, ⟨.splitBRight 31, 8, 36, (-267)⟩, ⟨.splitBRight 87, 8, 40, (-574)⟩, ⟨.splitBRight 88, 8, 44, (-1189)⟩, ⟨.splitBRight 89, 8, 45, (-1201)⟩, ⟨.splitALeft 90, 22, 45, (-1201)⟩, ⟨.splitALeft 34, 22, 34, 20⟩, ⟨.splitB 91 92, 22, 46, (-1201)⟩, ⟨.splitA 86 93, 23, 46, (-6)⟩, ⟨.splitB 78 82, 20, 44, 0⟩],
    [⟨.splitARight 95, 22, 44, 33⟩, ⟨.splitARight 96, 23, 44, 1228⟩, ⟨.splitB 94 97, 23, 47, (-6)⟩, ⟨.lit, 24, 28, (-38)⟩, ⟨.splitBRight 99, 24, 32, (-114)⟩, ⟨.splitBRight 100, 24, 36, (-267)⟩, ⟨.splitBRight 101, 24, 40, (-574)⟩, ⟨.splitBRight 102, 24, 44, (-1189)⟩, ⟨.splitBRight 103, 24, 47, (-2423)⟩, ⟨.splitA 98 104, 25, 47, (-6)⟩, ⟨.lit, 24, 48, 20⟩, ⟨.splitARight 106, 25, 48, 2437⟩, ⟨.splitB 105 107, 25, 49, (-6)⟩, ⟨.splitA 4 108, 26, 49, 0⟩, ⟨.lit, 50, 56, 0⟩, ⟨.splitBLeft 110, 50, 70, 0⟩, ⟨.splitBLeft 111, 50, 71, 0⟩, ⟨.splitBLeft 112, 50, 72, 0⟩, ⟨.splitBLeft 113, 50, 74, 0⟩, ⟨.lit, 0, 56, (-14)⟩, ⟨.splitBLeft 115, 0, 70, (-14)⟩, ⟨.splitBLeft 7, 1, 66, 0⟩, ⟨.splitBLeft 9, 2, 62, 0⟩, ⟨.symm 11, 0, 3, 0⟩, ⟨.splitBLeft 119, 0, 57, 0⟩, ⟨.symm 16, 31, 3, (-6)⟩, ⟨.symm 18, 29, 4, 44⟩, ⟨.symm 20, 30, 4, (-20)⟩, ⟨.splitA 122 123, 31, 4, 44⟩, ⟨.splitB 121 124, 31, 57, (-6)⟩, ⟨.splitALeft 125, 32, 57, (-6)⟩, ⟨.splitA 120 126, 33, 57, 0⟩],
    [⟨.symm 24, 28, 5, 0⟩, ⟨.symm 30, 28, 8, 38⟩, ⟨.splitB 128 129, 28, 58, 0⟩, ⟨.splitARight 130, 32, 58, 76⟩, ⟨.splitARight 131, 33, 58, 82⟩, ⟨.splitB 127 132, 33, 59, 0⟩, ⟨.symm 34, 34, 8, (-20)⟩, ⟨.splitBRight 134, 34, 58, (-58)⟩, ⟨.splitBRight 135, 34, 59, (-140)⟩, ⟨.splitA 133 136, 35, 59, 0⟩, ⟨.splitBLeft 137, 35, 61, 0⟩, ⟨.splitBRight 138, 35, 62, (-5)⟩, ⟨.symm 41, 29, 9, 0⟩, ⟨.splitB 140 122, 29, 60, 0⟩, ⟨.splitBRight 123, 30, 60, (-64)⟩, ⟨.splitA 141 142, 31, 60, 0⟩, ⟨.splitALeft 143, 32, 60, 0⟩, ⟨.splitBRight 144, 32, 61, (-153)⟩, ⟨.splitBRight 145, 32, 62, (-158)⟩, ⟨.splitA 139 146, 36, 62, (-5)⟩, ⟨.splitA 118 147, 37, 62, 0⟩, ⟨.symm 52, 28, 14, 38⟩, ⟨.splitB 128 149, 28, 63, 0⟩, ⟨.splitARight 150, 32, 63, 76⟩, ⟨.splitARight 151, 36, 63, 229⟩, ⟨.splitARight 152, 37, 63, 234⟩, ⟨.splitB 148 153, 37, 64, 0⟩, ⟨.symm 57, 38, 14, (-20)⟩, ⟨.splitBRight 155, 38, 63, (-58)⟩, ⟨.splitBRight 156, 38, 64, (-292)⟩, ⟨.splitA 154 157, 39, 64, 0⟩, ⟨.splitBLeft 158, 39, 65, 0⟩],
    [⟨.splitBRight 159, 39, 66, (-7)⟩, ⟨.splitA 138 145, 36, 61, 0⟩, ⟨.splitBRight 161, 36, 65, (-307)⟩, ⟨.splitBRight 162, 36, 66, (-314)⟩, ⟨.splitA 160 163, 40, 66, (-7)⟩, ⟨.splitA 117 164, 41, 66, 0⟩, ⟨.symm 69, 28, 18, 38⟩, ⟨.splitB 128 166, 28, 67, 0⟩, ⟨.splitARight 167, 32, 67, 76⟩, ⟨.splitARight 168, 36, 67, 229⟩, ⟨.splitARight 169, 40, 67, 536⟩, ⟨.splitARight 170, 41, 67, 543⟩, ⟨.splitB 165 171, 41, 68, 0⟩, ⟨.symm 75, 42, 18, (-20)⟩, ⟨.splitBRight 173, 42, 67, (-58)⟩, ⟨.splitBRight 174, 42, 68, (-601)⟩, ⟨.splitA 172 175, 43, 68, 0⟩, ⟨.splitBLeft 176, 43, 69, 0⟩, ⟨.splitBRight 177, 43, 70, (-20)⟩, ⟨.splitA 159 162, 40, 65, 0⟩, ⟨.splitBRight 179, 40, 69, (-615)⟩, ⟨.splitBRight 180, 40, 70, (-635)⟩, ⟨.splitA 178 181, 44, 70, (-20)⟩, ⟨.splitA 116 182, 51, 70, (-14)⟩, ⟨.splitALeft 183, 52, 70, (-14)⟩, ⟨.splitARight 131, 36, 58, 229⟩, ⟨.splitARight 185, 40, 58, 536⟩, ⟨.splitARight 186, 44, 58, 1151⟩, ⟨.splitARight 187, 51, 58, 1157⟩, ⟨.splitA 188 135, 52, 58, 1157⟩, ⟨.splitB 184 189, 52, 71, (-14)⟩, ⟨.splitBLeft 190, 52, 72, (-14)⟩],
    [⟨.splitA 177 180, 44, 69, 0⟩, ⟨.splitBRight 192, 44, 72, (-1242)⟩, ⟨.splitA 191 193, 53, 72, (-14)⟩, ⟨.splitALeft 194, 54, 72, (-14)⟩, ⟨.symm 99, 28, 24, 38⟩, ⟨.splitB 128 196, 28, 73, 0⟩, ⟨.splitARight 197, 32, 73, 76⟩, ⟨.splitARight 198, 36, 73, 229⟩, ⟨.splitARight 199, 40, 73, 536⟩, ⟨.splitARight 200, 44, 73, 1151⟩, ⟨.splitARight 201, 53, 73, 2379⟩, ⟨.symm 106, 48, 24, (-20)⟩, ⟨.splitBRight 203, 48, 73, (-58)⟩, ⟨.splitA 202 204, 54, 73, 2379⟩, ⟨.splitB 195 205, 54, 74, (-14)⟩, ⟨.splitA 114 206, 55, 74, 0⟩, ⟨.lit, 75, 56, 0⟩, ⟨.splitBLeft 208, 75, 70, 0⟩, ⟨.splitBLeft 209, 75, 71, 0⟩, ⟨.splitBLeft 210, 75, 72, 0⟩, ⟨.splitBLeft 211, 75, 74, 0⟩, ⟨.lit, 76, 56, (-4)⟩, ⟨.splitBLeft 213, 76, 70, (-4)⟩, ⟨.ptr, 3, 3, 0⟩, ⟨.splitBLeft 215, 3, 57, 0⟩, ⟨.ptr, 4, 4, 0⟩, ⟨.splitALeft 217, 6, 4, 0⟩, ⟨.splitBRight 218, 6, 57, (-50)⟩, ⟨.splitA 216 219, 7, 57, 0⟩, ⟨.ptr, 5, 5, 0⟩, ⟨.splitARight 221, 6, 5, 32⟩, ⟨.splitBLeft 222, 6, 58, 32⟩],
    [⟨.splitARight 223, 7, 58, 82⟩, ⟨.splitB 220 224, 7, 59, 0⟩, ⟨.splitBLeft 225, 7, 61, 0⟩, ⟨.splitBRight 226, 7, 62, (-5)⟩, ⟨.ptr, 8, 8, 0⟩, ⟨.splitBRight 228, 8, 58, (-38)⟩, ⟨.splitALeft 229, 11, 58, (-38)⟩, ⟨.splitBRight 230, 11, 59, (-120)⟩, ⟨.ptr, 9, 9, 0⟩, ⟨.splitBLeft 232, 9, 60, 0⟩, ⟨.splitBRight 218, 6, 60, (-44)⟩, ⟨.splitA 233 234, 10, 60, 0⟩, ⟨.splitARight 235, 11, 60, 33⟩, ⟨.splitB 231 236, 11, 61, (-120)⟩, ⟨.splitBRight 237, 11, 62, (-125)⟩, ⟨.splitA 227 238, 12, 62, (-5)⟩, ⟨.splitA 118 239, 13, 62, 0⟩, ⟨.splitBLeft 222, 6, 63, 32⟩, ⟨.splitARight 241, 10, 63, 76⟩, ⟨.splitARight 242, 11, 63, 109⟩, ⟨.splitARight 243, 12, 63, 229⟩, ⟨.splitARight 244, 13, 63, 234⟩, ⟨.splitB 240 245, 13, 64, 0⟩, ⟨.splitBLeft 246, 13, 65, 0⟩, ⟨.splitBRight 247, 13, 66, (-7)⟩, ⟨.ptr, 14, 14, 0⟩, ⟨.splitBRight 249, 14, 63, (-38)⟩, ⟨.splitALeft 250, 15, 63, (-38)⟩, ⟨.splitBRight 251, 15, 64, (-272)⟩, ⟨.splitA 226 237, 12, 61, 0⟩, ⟨.splitARight 253, 15, 61, 35⟩, ⟨.splitB 252 254, 15, 65, (-272)⟩],
    [⟨.splitBRight 255, 15, 66, (-279)⟩, ⟨.splitA 248 256, 16, 66, (-7)⟩, ⟨.splitA 117 257, 17, 66, 0⟩, ⟨.splitBLeft 222, 6, 67, 32⟩, ⟨.splitARight 259, 10, 67, 76⟩, ⟨.splitARight 260, 11, 67, 109⟩, ⟨.splitARight 261, 12, 67, 229⟩, ⟨.splitARight 262, 15, 67, 264⟩, ⟨.splitARight 263, 16, 67, 536⟩, ⟨.splitARight 264, 17, 67, 543⟩, ⟨.splitB 258 265, 17, 68, 0⟩, ⟨.splitBLeft 266, 17, 69, 0⟩, ⟨.splitBRight 267, 17, 70, (-20)⟩, ⟨.ptr, 18, 18, 0⟩, ⟨.splitBRight 269, 18, 67, (-38)⟩, ⟨.splitALeft 270, 19, 67, (-38)⟩, ⟨.splitBRight 271, 19, 68, (-581)⟩, ⟨.splitA 247 255, 16, 65, 0⟩, ⟨.splitARight 273, 19, 65, 34⟩, ⟨.splitB 272 274, 19, 69, (-581)⟩, ⟨.splitBRight 275, 19, 70, (-601)⟩, ⟨.splitA 268 276, 20, 70, (-20)⟩, ⟨.splitA 214 277, 77, 70, (-4)⟩, ⟨.splitARight 223, 10, 58, 76⟩, ⟨.splitARight 279, 11, 58, 109⟩, ⟨.splitARight 280, 12, 58, 229⟩, ⟨.splitARight 281, 15, 58, 264⟩, ⟨.splitARight 282, 16, 58, 536⟩, ⟨.splitARight 283, 19, 58, 570⟩, ⟨.splitARight 284, 20, 58, 1151⟩, ⟨.splitARight 285, 77, 58, 1167⟩, ⟨.splitB 278 286, 77, 71, (-4)⟩],
    [⟨.splitBLeft 287, 77, 72, (-4)⟩, ⟨.splitALeft 229, 22, 58, (-38)⟩, ⟨.splitBRight 289, 22, 71, (-1209)⟩, ⟨.splitA 267 275, 20, 69, 0⟩, ⟨.splitARight 291, 22, 69, 33⟩, ⟨.splitB 290 292, 22, 72, (-1209)⟩, ⟨.splitA 288 293, 78, 72, (-4)⟩, ⟨.splitALeft 294, 79, 72, (-4)⟩, ⟨.splitBLeft 221, 5, 73, 0⟩, ⟨.splitARight 296, 6, 73, 32⟩, ⟨.splitARight 297, 10, 73, 76⟩, ⟨.splitARight 298, 11, 73, 109⟩, ⟨.splitARight 299, 12, 73, 229⟩, ⟨.splitARight 300, 15, 73, 264⟩, ⟨.splitARight 301, 16, 73, 536⟩, ⟨.splitARight 302, 19, 73, 570⟩, ⟨.splitARight 303, 20, 73, 1151⟩, ⟨.splitARight 304, 22, 73, 1184⟩, ⟨.splitARight 305, 78, 73, 2389⟩, ⟨.ptr, 24, 24, 0⟩, ⟨.splitBRight 307, 24, 73, (-38)⟩, ⟨.splitA 306 308, 79, 73, 2389⟩, ⟨.splitB 295 309, 79, 74, (-4)⟩, ⟨.splitA 212 310, 80, 74, 0⟩, ⟨.lit, 81, 98, 0⟩, ⟨.splitALeft 312, 93, 98, 0⟩, ⟨.splitALeft 313, 95, 98, 0⟩, ⟨.lit, 81, 0, 11⟩, ⟨.splitALeft 315, 93, 0, 11⟩, ⟨.splitALeft 7, 89, 1, 0⟩, ⟨.lit, 82, 2, 0⟩, ⟨.splitALeft 318, 84, 2, 0⟩],
    [⟨.lit, 82, 0, 5⟩, ⟨.splitBLeft 320, 82, 33, 5⟩, ⟨.splitBLeft 321, 82, 35, 5⟩, ⟨.symm 144, 60, 32, 0⟩, ⟨.splitBRight 323, 60, 33, (-6)⟩, ⟨.symm 132, 58, 33, (-82)⟩, ⟨.splitA 324 325, 83, 33, (-6)⟩, ⟨.symm 135, 58, 34, 58⟩, ⟨.splitARight 327, 83, 34, 134⟩, ⟨.splitB 326 328, 83, 35, (-6)⟩, ⟨.splitA 322 329, 84, 35, 5⟩, ⟨.splitBLeft 330, 84, 36, 5⟩, ⟨.splitB 319 331, 84, 37, 0⟩, ⟨.splitBLeft 332, 84, 39, 0⟩, ⟨.symm 151, 63, 32, (-76)⟩, ⟨.splitA 323 334, 85, 32, 0⟩, ⟨.splitBRight 335, 85, 36, (-153)⟩, ⟨.splitBRight 336, 85, 37, (-158)⟩, ⟨.splitALeft 337, 87, 37, (-158)⟩, ⟨.symm 156, 63, 38, 58⟩, ⟨.splitARight 339, 85, 38, 134⟩, ⟨.splitALeft 340, 87, 38, 134⟩, ⟨.splitB 338 341, 87, 39, (-158)⟩, ⟨.splitA 333 342, 88, 39, 0⟩, ⟨.splitARight 343, 89, 39, 7⟩, ⟨.ptr, 0, 0, 0⟩, ⟨.splitBLeft 345, 0, 33, 0⟩, ⟨.splitBLeft 346, 0, 35, 0⟩, ⟨.splitA 347 329, 86, 35, 0⟩, ⟨.splitBLeft 348, 86, 36, 0⟩, ⟨.splitARight 349, 87, 36, 149⟩, ⟨.splitARight 350, 88, 36, 307⟩],
    [⟨.splitARight 351, 89, 36, 314⟩, ⟨.splitB 344 352, 89, 40, 7⟩, ⟨.splitB 317 353, 89, 41, 0⟩, ⟨.splitBLeft 354, 89, 43, 0⟩, ⟨.symm 168, 67, 32, (-76)⟩, ⟨.splitA 323 356, 90, 32, 0⟩, ⟨.splitBRight 357, 90, 36, (-153)⟩, ⟨.splitBRight 358, 90, 40, (-460)⟩, ⟨.splitBRight 359, 90, 41, (-467)⟩, ⟨.splitALeft 360, 91, 41, (-467)⟩, ⟨.symm 174, 67, 42, 58⟩, ⟨.splitARight 362, 90, 42, 134⟩, ⟨.splitALeft 363, 91, 42, 134⟩, ⟨.splitB 361 364, 91, 43, (-467)⟩, ⟨.splitA 355 365, 92, 43, 0⟩, ⟨.splitARight 366, 93, 43, 17⟩, ⟨.splitB 343 351, 88, 40, 0⟩, ⟨.splitARight 368, 91, 40, 148⟩, ⟨.splitARight 369, 92, 40, 615⟩, ⟨.splitARight 370, 93, 40, 632⟩, ⟨.splitB 367 371, 93, 44, 17⟩, ⟨.splitB 316 372, 93, 51, 11⟩, ⟨.splitBLeft 373, 93, 52, 11⟩, ⟨.symm 131, 58, 32, (-76)⟩, ⟨.splitA 323 375, 83, 32, 0⟩, ⟨.splitBRight 376, 83, 36, (-153)⟩, ⟨.splitBRight 377, 83, 40, (-460)⟩, ⟨.splitBRight 378, 83, 44, (-1075)⟩, ⟨.splitBRight 379, 83, 51, (-1081)⟩, ⟨.splitALeft 380, 94, 51, (-1081)⟩, ⟨.splitALeft 328, 94, 34, 134⟩, ⟨.splitB 381 382, 94, 52, (-1081)⟩],
    [⟨.splitA 374 383, 95, 52, 11⟩, ⟨.splitB 366 370, 92, 44, 0⟩, ⟨.splitARight 385, 94, 44, 147⟩, ⟨.splitARight 386, 95, 44, 1239⟩, ⟨.splitB 384 387, 95, 53, 11⟩, ⟨.splitBLeft 388, 95, 54, 11⟩, ⟨.splitB 314 389, 95, 99, 0⟩, ⟨.symm 198, 73, 32, (-76)⟩, ⟨.splitA 323 391, 96, 32, 0⟩, ⟨.splitBRight 392, 96, 36, (-153)⟩, ⟨.splitBRight 393, 96, 40, (-460)⟩, ⟨.splitBRight 394, 96, 44, (-1075)⟩, ⟨.splitBRight 395, 96, 53, (-2303)⟩, ⟨.symm 204, 73, 48, 58⟩, ⟨.splitARight 397, 96, 48, 134⟩, ⟨.splitB 396 398, 96, 54, (-2303)⟩, ⟨.splitBRight 399, 96, 99, (-2314)⟩, ⟨.splitA 390 400, 97, 99, 0⟩, ⟨.lit, 81, 100, 0⟩, ⟨.splitALeft 402, 93, 100, 0⟩, ⟨.splitALeft 403, 95, 100, 0⟩, ⟨.lit, 81, 101, 2⟩, ⟨.splitALeft 405, 93, 101, 2⟩, ⟨.lit, 82, 3, 5⟩, ⟨.splitBLeft 407, 82, 7, 5⟩, ⟨.lit, 9, 3, (-6)⟩, ⟨.splitALeft 409, 60, 3, (-6)⟩, ⟨.symm 234, 60, 6, 44⟩, ⟨.splitB 410 411, 60, 7, (-6)⟩, ⟨.symm 224, 58, 7, (-82)⟩, ⟨.splitA 412 413, 83, 7, (-6)⟩, ⟨.splitA 408 414, 84, 7, 5⟩],
    [⟨.symm 230, 58, 11, 38⟩, ⟨.splitARight 416, 83, 11, 114⟩, ⟨.splitARight 417, 84, 11, 125⟩, ⟨.splitB 415 418, 84, 12, 5⟩, ⟨.splitB 319 419, 84, 13, 0⟩, ⟨.symm 236, 60, 11, (-33)⟩, ⟨.symm 243, 63, 11, (-109)⟩, ⟨.splitA 421 422, 85, 11, (-33)⟩, ⟨.splitBRight 423, 85, 12, (-153)⟩, ⟨.splitBRight 424, 85, 13, (-158)⟩, ⟨.splitALeft 425, 87, 13, (-158)⟩, ⟨.splitA 420 426, 88, 13, 0⟩, ⟨.splitARight 427, 89, 13, 7⟩, ⟨.symm 250, 63, 14, 38⟩, ⟨.splitARight 429, 85, 14, 114⟩, ⟨.splitBLeft 430, 85, 15, 114⟩, ⟨.symm 12, 0, 7, 0⟩, ⟨.splitA 432 414, 86, 7, 0⟩, ⟨.splitARight 417, 86, 11, 120⟩, ⟨.splitB 433 434, 86, 12, 0⟩, ⟨.splitBRight 435, 86, 15, (-35)⟩, ⟨.splitA 431 436, 87, 15, 114⟩, ⟨.splitARight 437, 88, 15, 272⟩, ⟨.splitARight 438, 89, 15, 279⟩, ⟨.splitB 428 439, 89, 16, 7⟩, ⟨.splitB 317 440, 89, 17, 0⟩, ⟨.symm 261, 67, 11, (-109)⟩, ⟨.splitA 421 442, 90, 11, (-33)⟩, ⟨.splitBRight 443, 90, 12, (-153)⟩, ⟨.splitBRight 444, 90, 15, (-188)⟩, ⟨.splitBRight 445, 90, 16, (-460)⟩, ⟨.splitBRight 446, 90, 17, (-467)⟩],
    [⟨.splitALeft 447, 91, 17, (-467)⟩, ⟨.splitA 441 448, 92, 17, 0⟩, ⟨.splitARight 449, 93, 17, 17⟩, ⟨.symm 270, 67, 18, 38⟩, ⟨.splitARight 451, 90, 18, 114⟩, ⟨.splitBLeft 452, 90, 19, 114⟩, ⟨.splitB 427 438, 88, 16, 0⟩, ⟨.splitBRight 454, 88, 19, (-34)⟩, ⟨.splitA 453 455, 91, 19, 114⟩, ⟨.splitARight 456, 92, 19, 581⟩, ⟨.splitARight 457, 93, 19, 598⟩, ⟨.splitB 450 458, 93, 20, 17⟩, ⟨.splitB 406 459, 93, 102, 2⟩, ⟨.symm 280, 58, 11, (-109)⟩, ⟨.splitA 421 461, 83, 11, (-33)⟩, ⟨.splitBRight 462, 83, 12, (-153)⟩, ⟨.splitBRight 463, 83, 15, (-188)⟩, ⟨.splitBRight 464, 83, 16, (-460)⟩, ⟨.splitBRight 465, 83, 19, (-494)⟩, ⟨.splitBRight 466, 83, 20, (-1075)⟩, ⟨.splitBRight 467, 83, 102, (-1090)⟩, ⟨.splitALeft 468, 94, 102, (-1090)⟩, ⟨.splitA 460 469, 95, 102, 2⟩, ⟨.symm 229, 58, 8, 38⟩, ⟨.splitARight 471, 83, 8, 114⟩, ⟨.splitBLeft 472, 83, 22, 114⟩, ⟨.splitB 449 457, 92, 20, 0⟩, ⟨.splitBRight 474, 92, 22, (-33)⟩, ⟨.splitA 473 475, 94, 22, 114⟩, ⟨.splitARight 476, 95, 22, 1206⟩, ⟨.splitB 470 477, 95, 103, 2⟩, ⟨.splitBLeft 478, 95, 104, 2⟩],
    [⟨.splitB 404 479, 95, 105, 0⟩, ⟨.symm 235, 60, 10, 0⟩, ⟨.symm 298, 73, 10, (-76)⟩, ⟨.splitA 481 482, 96, 10, 0⟩, ⟨.splitBRight 483, 96, 11, (-33)⟩, ⟨.splitBRight 484, 96, 12, (-153)⟩, ⟨.splitBRight 485, 96, 15, (-188)⟩, ⟨.splitBRight 486, 96, 16, (-460)⟩, ⟨.splitBRight 487, 96, 19, (-494)⟩, ⟨.splitBRight 488, 96, 20, (-1075)⟩, ⟨.splitBRight 489, 96, 22, (-1108)⟩, ⟨.splitBRight 490, 96, 103, (-2312)⟩, ⟨.symm 308, 73, 24, 38⟩, ⟨.splitARight 492, 96, 24, 114⟩, ⟨.splitB 491 493, 96, 104, (-2312)⟩, ⟨.splitBRight 494, 96, 105, (-2314)⟩, ⟨.splitA 480 495, 97, 105, 0⟩, ⟨.splitBLeft 110, 50, 117, 0⟩, ⟨.splitBLeft 497, 50, 119, 0⟩, ⟨.splitBLeft 498, 50, 120, 0⟩, ⟨.splitBLeft 499, 50, 123, 0⟩, ⟨.splitBLeft 115, 0, 117, (-14)⟩, ⟨.lit, 1, 106, 0⟩, ⟨.splitBLeft 502, 1, 111, 0⟩, ⟨.lit, 2, 106, (-7)⟩, ⟨.splitALeft 504, 37, 106, (-7)⟩, ⟨.splitALeft 505, 39, 106, (-7)⟩, ⟨.symm 346, 33, 0, 0⟩, ⟨.symm 324, 33, 60, 6⟩, ⟨.splitB 508 132, 33, 107, 6⟩, ⟨.splitB 507 509, 33, 108, 0⟩, ⟨.splitBRight 135, 34, 107, (-134)⟩],
    [⟨.splitBRight 511, 34, 108, (-140)⟩, ⟨.splitA 510 512, 35, 108, 0⟩, ⟨.splitALeft 513, 36, 108, 0⟩, ⟨.splitARight 514, 37, 108, 5⟩, ⟨.splitB 144 151, 32, 109, 0⟩, ⟨.splitARight 516, 36, 109, 153⟩, ⟨.splitARight 517, 37, 109, 158⟩, ⟨.splitB 515 518, 37, 110, 5⟩, ⟨.splitBRight 156, 38, 109, (-134)⟩, ⟨.splitBRight 520, 38, 110, (-287)⟩, ⟨.splitA 519 521, 39, 110, 5⟩, ⟨.splitB 506 522, 39, 111, (-7)⟩, ⟨.splitALeft 523, 40, 111, (-7)⟩, ⟨.splitA 503 524, 41, 111, 0⟩, ⟨.splitB 144 168, 32, 112, 0⟩, ⟨.splitARight 526, 36, 112, 153⟩, ⟨.splitB 514 527, 36, 113, 0⟩, ⟨.splitARight 528, 40, 113, 307⟩, ⟨.splitARight 529, 41, 113, 314⟩, ⟨.splitB 525 530, 41, 114, 0⟩, ⟨.splitBRight 174, 42, 112, (-134)⟩, ⟨.splitBRight 532, 42, 113, (-287)⟩, ⟨.splitBRight 533, 42, 114, (-601)⟩, ⟨.splitA 531 534, 43, 114, 0⟩, ⟨.splitBLeft 535, 43, 116, 0⟩, ⟨.splitBRight 536, 43, 117, (-20)⟩, ⟨.splitALeft 9, 37, 2, 0⟩, ⟨.splitB 538 519, 37, 115, 0⟩, ⟨.splitBRight 521, 38, 115, (-292)⟩, ⟨.splitA 539 540, 39, 115, 0⟩, ⟨.splitALeft 541, 40, 115, 0⟩, ⟨.splitBRight 542, 40, 116, (-615)⟩],
    [⟨.splitBRight 543, 40, 117, (-635)⟩, ⟨.splitA 537 544, 44, 117, (-20)⟩, ⟨.splitA 501 545, 51, 117, (-14)⟩, ⟨.splitALeft 546, 52, 117, (-14)⟩, ⟨.splitB 144 131, 32, 107, 0⟩, ⟨.splitARight 548, 36, 107, 153⟩, ⟨.splitB 514 549, 36, 118, 0⟩, ⟨.splitARight 550, 40, 118, 307⟩, ⟨.splitARight 551, 44, 118, 922⟩, ⟨.splitARight 552, 51, 118, 928⟩, ⟨.splitBRight 511, 34, 118, (-287)⟩, ⟨.splitA 553 554, 52, 118, 928⟩, ⟨.splitB 547 555, 52, 119, (-14)⟩, ⟨.splitBLeft 556, 52, 120, (-14)⟩, ⟨.splitA 536 543, 44, 116, 0⟩, ⟨.splitBRight 558, 44, 120, (-1242)⟩, ⟨.splitA 557 559, 53, 120, (-14)⟩, ⟨.splitALeft 560, 54, 120, (-14)⟩, ⟨.splitB 144 198, 32, 121, 0⟩, ⟨.splitARight 562, 36, 121, 153⟩, ⟨.splitB 514 563, 36, 122, 0⟩, ⟨.splitARight 564, 40, 122, 307⟩, ⟨.splitARight 565, 44, 122, 922⟩, ⟨.splitARight 566, 53, 122, 2150⟩, ⟨.splitBRight 204, 48, 121, (-134)⟩, ⟨.splitBRight 568, 48, 122, (-287)⟩, ⟨.splitA 567 569, 54, 122, 2150⟩, ⟨.splitB 561 570, 54, 123, (-14)⟩, ⟨.splitA 500 571, 55, 123, 0⟩, ⟨.lit, 124, 56, 0⟩, ⟨.splitBLeft 573, 124, 117, 0⟩, ⟨.splitBLeft 574, 124, 119, 0⟩],
    [⟨.splitBLeft 575, 124, 120, 0⟩, ⟨.splitBLeft 576, 124, 123, 0⟩, ⟨.lit, 125, 56, (-6)⟩, ⟨.splitBLeft 578, 125, 117, (-6)⟩, ⟨.splitALeft 504, 13, 106, (-7)⟩, ⟨.symm 412, 7, 60, 6⟩, ⟨.splitB 581 224, 7, 107, 6⟩, ⟨.splitB 12 582, 7, 108, 0⟩, ⟨.splitBRight 229, 8, 107, (-114)⟩, ⟨.splitALeft 584, 11, 107, (-114)⟩, ⟨.splitBRight 585, 11, 108, (-120)⟩, ⟨.splitA 583 586, 12, 108, 0⟩, ⟨.splitARight 587, 13, 108, 5⟩, ⟨.splitB 236 243, 11, 109, 33⟩, ⟨.splitARight 589, 12, 109, 153⟩, ⟨.splitARight 590, 13, 109, 158⟩, ⟨.splitB 588 591, 13, 110, 5⟩, ⟨.splitB 580 592, 13, 111, (-7)⟩, ⟨.splitBRight 250, 14, 109, (-114)⟩, ⟨.splitBRight 594, 14, 110, (-267)⟩, ⟨.splitALeft 595, 15, 110, (-267)⟩, ⟨.splitBRight 596, 15, 111, (-279)⟩, ⟨.splitA 593 597, 16, 111, (-7)⟩, ⟨.splitA 503 598, 17, 111, 0⟩, ⟨.splitB 236 261, 11, 112, 33⟩, ⟨.splitARight 600, 12, 112, 153⟩, ⟨.splitB 587 601, 12, 113, 0⟩, ⟨.splitARight 602, 15, 113, 35⟩, ⟨.splitARight 603, 16, 113, 307⟩, ⟨.splitARight 604, 17, 113, 314⟩, ⟨.splitB 599 605, 17, 114, 0⟩, ⟨.splitBLeft 606, 17, 116, 0⟩],
    [⟨.splitBRight 607, 17, 117, (-20)⟩, ⟨.splitBRight 270, 18, 112, (-114)⟩, ⟨.splitBRight 609, 18, 113, (-267)⟩, ⟨.splitALeft 610, 19, 113, (-267)⟩, ⟨.splitBRight 611, 19, 114, (-581)⟩, ⟨.splitB 10 592, 13, 115, 0⟩, ⟨.splitBRight 596, 15, 115, (-272)⟩, ⟨.splitA 613 614, 16, 115, 0⟩, ⟨.splitARight 615, 19, 115, 34⟩, ⟨.splitB 612 616, 19, 116, (-581)⟩, ⟨.splitBRight 617, 19, 117, (-601)⟩, ⟨.splitA 608 618, 20, 117, (-20)⟩, ⟨.splitA 579 619, 126, 117, (-6)⟩, ⟨.splitB 235 279, 10, 107, 0⟩, ⟨.splitARight 621, 11, 107, 33⟩, ⟨.splitARight 622, 12, 107, 153⟩, ⟨.splitB 587 623, 12, 118, 0⟩, ⟨.splitARight 624, 15, 118, 35⟩, ⟨.splitARight 625, 16, 118, 307⟩, ⟨.splitARight 626, 19, 118, 341⟩, ⟨.splitARight 627, 20, 118, 922⟩, ⟨.splitARight 628, 126, 118, 936⟩, ⟨.splitB 620 629, 126, 119, (-6)⟩, ⟨.splitBLeft 630, 126, 120, (-6)⟩, ⟨.splitBRight 584, 8, 118, (-267)⟩, ⟨.splitALeft 632, 22, 118, (-267)⟩, ⟨.splitBRight 633, 22, 119, (-1209)⟩, ⟨.splitA 607 617, 20, 116, 0⟩, ⟨.splitARight 635, 22, 116, 33⟩, ⟨.splitB 634 636, 22, 120, (-1209)⟩, ⟨.splitA 631 637, 127, 120, (-6)⟩, ⟨.splitALeft 638, 128, 120, (-6)⟩],
    [⟨.splitB 235 298, 10, 121, 0⟩, ⟨.splitARight 640, 11, 121, 33⟩, ⟨.splitARight 641, 12, 121, 153⟩, ⟨.splitB 587 642, 12, 122, 0⟩, ⟨.splitARight 643, 15, 122, 35⟩, ⟨.splitARight 644, 16, 122, 307⟩, ⟨.splitARight 645, 19, 122, 341⟩, ⟨.splitARight 646, 20, 122, 922⟩, ⟨.splitARight 647, 22, 122, 955⟩, ⟨.splitARight 648, 127, 122, 2158⟩, ⟨.splitBRight 308, 24, 121, (-114)⟩, ⟨.splitBRight 650, 24, 122, (-267)⟩, ⟨.splitA 649 651, 128, 122, 2158⟩, ⟨.splitB 639 652, 128, 123, (-6)⟩, ⟨.splitA 577 653, 129, 123, 0⟩, ⟨.lit, 130, 98, 0⟩, ⟨.splitALeft 655, 132, 98, 0⟩, ⟨.splitALeft 656, 136, 98, 0⟩, ⟨.lit, 130, 0, 11⟩, ⟨.splitALeft 658, 132, 0, 11⟩, ⟨.lit, 130, 1, 17⟩, ⟨.splitBLeft 660, 130, 41, 17⟩, ⟨.splitBLeft 661, 130, 43, 17⟩, ⟨.symm 542, 115, 40, 0⟩, ⟨.splitBRight 663, 115, 41, (-7)⟩, ⟨.symm 530, 113, 41, (-314)⟩, ⟨.splitA 664 665, 131, 41, (-7)⟩, ⟨.symm 533, 113, 42, 287⟩, ⟨.splitARight 667, 131, 42, 594⟩, ⟨.splitB 666 668, 131, 43, (-7)⟩, ⟨.splitA 662 669, 132, 43, 17⟩, ⟨.splitBLeft 670, 132, 44, 17⟩],
    [⟨.splitB 659 671, 132, 51, 11⟩, ⟨.splitBLeft 672, 132, 52, 11⟩, ⟨.symm 551, 118, 40, (-307)⟩, ⟨.splitA 663 674, 133, 40, 0⟩, ⟨.splitBRight 675, 133, 44, (-615)⟩, ⟨.splitBRight 676, 133, 51, (-621)⟩, ⟨.splitALeft 677, 135, 51, (-621)⟩, ⟨.symm 554, 118, 34, 287⟩, ⟨.splitARight 679, 133, 34, 594⟩, ⟨.splitALeft 680, 135, 34, 594⟩, ⟨.splitB 678 681, 135, 52, (-621)⟩, ⟨.splitA 673 682, 136, 52, 11⟩, ⟨.splitBLeft 7, 1, 41, 0⟩, ⟨.splitBLeft 684, 1, 43, 0⟩, ⟨.splitA 685 669, 134, 43, 0⟩, ⟨.splitBLeft 686, 134, 44, 0⟩, ⟨.splitARight 687, 135, 44, 607⟩, ⟨.splitARight 688, 136, 44, 1239⟩, ⟨.splitB 683 689, 136, 53, 11⟩, ⟨.splitBLeft 690, 136, 54, 11⟩, ⟨.splitB 657 691, 136, 99, 0⟩, ⟨.symm 565, 122, 40, (-307)⟩, ⟨.splitA 663 693, 137, 40, 0⟩, ⟨.splitBRight 694, 137, 44, (-615)⟩, ⟨.splitBRight 695, 137, 53, (-1843)⟩, ⟨.symm 569, 122, 48, 287⟩, ⟨.splitARight 697, 137, 48, 594⟩, ⟨.splitB 696 698, 137, 54, (-1843)⟩, ⟨.splitBRight 699, 137, 99, (-1854)⟩, ⟨.splitA 692 700, 138, 99, 0⟩, ⟨.lit, 130, 139, 0⟩, ⟨.splitALeft 702, 132, 139, 0⟩],
    [⟨.splitALeft 703, 136, 139, 0⟩, ⟨.lit, 130, 140, 4⟩, ⟨.splitALeft 705, 132, 140, 4⟩, ⟨.splitBLeft 660, 130, 17, 17⟩, ⟨.symm 615, 115, 16, 0⟩, ⟨.splitBRight 708, 115, 17, (-7)⟩, ⟨.symm 605, 113, 17, (-314)⟩, ⟨.splitA 709 710, 131, 17, (-7)⟩, ⟨.splitA 707 711, 132, 17, 17⟩, ⟨.symm 611, 113, 19, 267⟩, ⟨.splitARight 713, 131, 19, 574⟩, ⟨.splitARight 714, 132, 19, 598⟩, ⟨.splitB 712 715, 132, 20, 17⟩, ⟨.splitB 706 716, 132, 141, 4⟩, ⟨.symm 626, 118, 16, (-307)⟩, ⟨.splitA 708 718, 133, 16, 0⟩, ⟨.splitBRight 719, 133, 19, (-34)⟩, ⟨.splitBRight 720, 133, 20, (-615)⟩, ⟨.splitBRight 721, 133, 141, (-628)⟩, ⟨.splitALeft 722, 135, 141, (-628)⟩, ⟨.splitA 717 723, 136, 141, 4⟩, ⟨.symm 632, 118, 8, 267⟩, ⟨.splitARight 725, 133, 8, 574⟩, ⟨.splitBLeft 726, 133, 22, 574⟩, ⟨.symm 8, 1, 17, 0⟩, ⟨.splitA 728 711, 134, 17, 0⟩, ⟨.splitARight 714, 134, 19, 581⟩, ⟨.splitB 729 730, 134, 20, 0⟩, ⟨.splitBRight 731, 134, 22, (-33)⟩, ⟨.splitA 727 732, 135, 22, 574⟩, ⟨.splitARight 733, 136, 22, 1206⟩, ⟨.splitB 724 734, 136, 142, 4⟩],
    [⟨.splitBLeft 735, 136, 143, 4⟩, ⟨.splitB 704 736, 136, 144, 0⟩, ⟨.symm 645, 122, 16, (-307)⟩, ⟨.splitA 708 738, 137, 16, 0⟩, ⟨.splitBRight 739, 137, 19, (-34)⟩, ⟨.splitBRight 740, 137, 20, (-615)⟩, ⟨.splitBRight 741, 137, 22, (-648)⟩, ⟨.splitBRight 742, 137, 142, (-1850)⟩, ⟨.symm 651, 122, 24, 267⟩, ⟨.splitARight 744, 137, 24, 574⟩, ⟨.splitB 743 745, 137, 143, (-1850)⟩, ⟨.splitBRight 746, 137, 144, (-1854)⟩, ⟨.splitA 737 747, 138, 144, 0⟩, ⟨.splitBLeft 110, 50, 150, 0⟩, ⟨.splitBLeft 749, 50, 154, 0⟩, ⟨.splitALeft 115, 51, 56, (-14)⟩, ⟨.splitALeft 751, 52, 56, (-14)⟩, ⟨.symm 684, 41, 1, 0⟩, ⟨.splitB 538 519, 37, 145, 0⟩, ⟨.splitBRight 521, 38, 145, (-292)⟩, ⟨.splitA 754 755, 39, 145, 0⟩, ⟨.splitALeft 756, 40, 145, 0⟩, ⟨.splitARight 757, 41, 145, 7⟩, ⟨.splitB 758 530, 41, 146, 7⟩, ⟨.splitB 753 759, 41, 147, 0⟩, ⟨.splitBRight 533, 42, 146, (-594)⟩, ⟨.splitBRight 761, 42, 147, (-601)⟩, ⟨.splitA 760 762, 43, 147, 0⟩, ⟨.splitALeft 763, 44, 147, 0⟩, ⟨.splitARight 764, 51, 147, 6⟩, ⟨.splitB 757 551, 40, 148, 0⟩, ⟨.splitARight 766, 44, 148, 615⟩],
    [⟨.splitARight 767, 51, 148, 621⟩, ⟨.splitB 765 768, 51, 149, 6⟩, ⟨.splitBRight 554, 34, 148, (-594)⟩, ⟨.splitBRight 770, 34, 149, (-1209)⟩, ⟨.splitA 769 771, 52, 149, 6⟩, ⟨.splitB 752 772, 52, 150, (-14)⟩, ⟨.splitALeft 773, 53, 150, (-14)⟩, ⟨.splitALeft 774, 54, 150, (-14)⟩, ⟨.symm 349, 36, 86, 0⟩, ⟨.splitB 776 563, 36, 151, 0⟩, ⟨.splitARight 777, 40, 151, 307⟩, ⟨.splitB 757 778, 40, 152, 0⟩, ⟨.splitARight 779, 44, 152, 615⟩, ⟨.splitB 764 780, 44, 153, 0⟩, ⟨.splitARight 781, 53, 153, 1228⟩, ⟨.splitBRight 568, 48, 151, (-287)⟩, ⟨.splitBRight 783, 48, 152, (-594)⟩, ⟨.splitBRight 784, 48, 153, (-1209)⟩, ⟨.splitA 782 785, 54, 153, 1228⟩, ⟨.splitB 775 786, 54, 154, (-14)⟩, ⟨.splitA 750 787, 55, 154, 0⟩, ⟨.lit, 155, 56, 0⟩, ⟨.splitBLeft 789, 155, 150, 0⟩, ⟨.splitBLeft 790, 155, 154, 0⟩, ⟨.lit, 156, 56, (-8)⟩, ⟨.splitALeft 792, 157, 56, (-8)⟩, ⟨.splitB 10 592, 13, 145, 0⟩, ⟨.splitBRight 596, 15, 145, (-272)⟩, ⟨.splitA 794 795, 16, 145, 0⟩, ⟨.splitARight 796, 17, 145, 7⟩, ⟨.splitB 797 605, 17, 146, 7⟩, ⟨.splitB 8 798, 17, 147, 0⟩],
    [⟨.splitBRight 610, 18, 146, (-574)⟩, ⟨.splitALeft 800, 19, 146, (-574)⟩, ⟨.splitBRight 801, 19, 147, (-581)⟩, ⟨.splitA 799 802, 20, 147, 0⟩, ⟨.splitARight 803, 157, 147, 12⟩, ⟨.splitB 796 626, 16, 148, 0⟩, ⟨.splitARight 805, 19, 148, 34⟩, ⟨.splitARight 806, 20, 148, 615⟩, ⟨.splitARight 807, 157, 148, 627⟩, ⟨.splitB 804 808, 157, 149, 12⟩, ⟨.splitB 793 809, 157, 150, (-8)⟩, ⟨.splitBRight 632, 8, 148, (-574)⟩, ⟨.splitBRight 811, 8, 149, (-1189)⟩, ⟨.splitALeft 812, 22, 149, (-1189)⟩, ⟨.splitBRight 813, 22, 150, (-1209)⟩, ⟨.splitA 810 814, 158, 150, (-8)⟩, ⟨.splitALeft 815, 159, 150, (-8)⟩, ⟨.symm 435, 12, 86, 0⟩, ⟨.splitB 817 642, 12, 151, 0⟩, ⟨.splitARight 818, 15, 151, 35⟩, ⟨.splitARight 819, 16, 151, 307⟩, ⟨.splitB 796 820, 16, 152, 0⟩, ⟨.splitARight 821, 19, 152, 34⟩, ⟨.splitARight 822, 20, 152, 615⟩, ⟨.splitB 803 823, 20, 153, 0⟩, ⟨.splitARight 824, 22, 153, 33⟩, ⟨.splitARight 825, 158, 153, 1234⟩, ⟨.splitBRight 650, 24, 151, (-267)⟩, ⟨.splitBRight 827, 24, 152, (-574)⟩, ⟨.splitBRight 828, 24, 153, (-1189)⟩, ⟨.splitA 826 829, 159, 153, 1234⟩, ⟨.splitB 816 830, 159, 154, (-8)⟩],
    [⟨.splitA 791 831, 160, 154, 0⟩, ⟨.lit, 98, 161, 0⟩, ⟨.lit, 98, 76, 1⟩, ⟨.splitBLeft 834, 98, 162, 1⟩, ⟨.splitBLeft 835, 98, 164, 1⟩, ⟨.splitB 833 836, 98, 165, 0⟩, ⟨.lit, 0, 76, (-10)⟩, ⟨.splitALeft 838, 51, 76, (-10)⟩, ⟨.splitALeft 839, 52, 76, (-10)⟩, ⟨.splitB 840 772, 52, 162, (-10)⟩, ⟨.splitALeft 841, 53, 162, (-10)⟩, ⟨.splitALeft 842, 54, 162, (-10)⟩, ⟨.splitB 764 780, 44, 163, 0⟩, ⟨.splitARight 844, 53, 163, 1228⟩, ⟨.splitBRight 784, 48, 163, (-1209)⟩, ⟨.splitA 845 846, 54, 163, 1228⟩, ⟨.splitB 843 847, 54, 164, (-10)⟩, ⟨.splitBRight 848, 54, 165, (-11)⟩, ⟨.splitA 837 849, 99, 165, 0⟩, ⟨.symm 833, 161, 98, 0⟩, ⟨.splitBLeft 851, 161, 99, 0⟩, ⟨.symm 834, 76, 98, (-1)⟩, ⟨.splitALeft 853, 166, 98, (-1)⟩, ⟨.splitALeft 854, 167, 98, (-1)⟩, ⟨.symm 840, 76, 52, 10⟩, ⟨.symm 772, 149, 52, (-6)⟩, ⟨.splitA 856 857, 166, 52, 10⟩, ⟨.splitBLeft 858, 166, 53, 10⟩, ⟨.splitBLeft 859, 166, 54, 10⟩, ⟨.symm 786, 153, 54, (-1228)⟩, ⟨.splitA 860 861, 167, 54, 10⟩, ⟨.splitB 855 862, 167, 99, (-1)⟩],
    [⟨.splitA 852 863, 168, 99, 0⟩, ⟨.ones, 169, 161, 0⟩, ⟨.lit, 169, 76, 1⟩, ⟨.splitBLeft 866, 169, 162, 1⟩, ⟨.splitBLeft 867, 169, 164, 1⟩, ⟨.splitB 865 868, 169, 165, 0⟩, ⟨.lit, 170, 76, (-5)⟩, ⟨.splitALeft 870, 171, 76, (-5)⟩, ⟨.splitARight 803, 171, 147, 11⟩, ⟨.splitARight 807, 171, 148, 626⟩, ⟨.splitB 872 873, 171, 149, 11⟩, ⟨.splitB 871 874, 171, 162, (-5)⟩, ⟨.splitBRight 813, 22, 162, (-1205)⟩, ⟨.splitA 875 876, 172, 162, (-5)⟩, ⟨.splitALeft 877, 173, 162, (-5)⟩, ⟨.splitB 803 823, 20, 163, 0⟩, ⟨.splitARight 879, 22, 163, 33⟩, ⟨.splitARight 880, 172, 163, 1233⟩, ⟨.splitBRight 828, 24, 163, (-1189)⟩, ⟨.splitA 881 882, 173, 163, 1233⟩, ⟨.splitB 878 883, 173, 164, (-5)⟩, ⟨.splitBRight 884, 173, 165, (-6)⟩, ⟨.splitA 869 885, 174, 165, 0⟩, ⟨.symm 865, 161, 169, 0⟩, ⟨.splitBLeft 887, 161, 174, 0⟩, ⟨.symm 866, 76, 169, (-1)⟩, ⟨.splitALeft 889, 166, 169, (-1)⟩, ⟨.splitALeft 890, 167, 169, (-1)⟩, ⟨.symm 871, 76, 171, 5⟩, ⟨.symm 874, 149, 171, (-11)⟩, ⟨.splitA 892 893, 166, 171, 5⟩, ⟨.symm 813, 149, 22, 1189⟩],
    [⟨.splitARight 895, 166, 22, 1205⟩, ⟨.splitB 894 896, 166, 172, 5⟩, ⟨.splitBLeft 897, 166, 173, 5⟩, ⟨.symm 825, 153, 22, (-33)⟩, ⟨.splitBRight 899, 153, 172, (-1233)⟩, ⟨.symm 829, 153, 24, 1189⟩, ⟨.splitB 900 901, 153, 173, (-1233)⟩, ⟨.splitA 898 902, 167, 173, 5⟩, ⟨.splitB 891 903, 167, 174, (-1)⟩, ⟨.splitA 888 904, 168, 174, 0⟩]
  ]

def transportQueries_Comm4_Sq_1 : List (Nat × Nat × Nat) :=
  [(26, 49, 109), (55, 74, 207), (80, 74, 311), (97, 99, 401), (97, 105, 496), (55, 123, 572), (129, 123, 654), (138, 99, 701), (138, 144, 748), (55, 154, 788), (160, 154, 832), (99, 165, 850), (168, 99, 864), (174, 165, 886), (168, 174, 905)]

set_option maxRecDepth 8192 in
theorem Comm4_Sq_1_transport_all_sameBits :
    ∀ q ∈ transportQueries_Comm4_Sq_1,
      SameBits (BTree.ofList dagNodes_Comm4_Sq_1) 19 q.1 q.2.1 :=
  theorem_fullTransportCert_sound dagNodes_Comm4_Sq_1 19 (by decide)
    transportEntries_Comm4_Sq_1 transportQueries_Comm4_Sq_1 (by decide)

/-! ### Witness `I_I_neg_ctrl` (`n0 = 4`, `u = 3`, `T_silent = 0`, `ann = 0`, `comm = 0`, `|Transport| = 0`) -/

def cert_I_I_neg : PrefixTraceCert :=
  ⟨4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 2, 2, 4, 64, 3, 1, 4⟩

def bipolarSteps_I_I_neg : List (List BipolarStep) :=
  [
    [⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩, ⟨true,0,0,0,0⟩]
  ]

theorem I_I_neg_bipolar_linear_work :
    (chunksSteps bipolarSteps_I_I_neg + totalBornChunks bipolarSteps_I_I_neg +
      bipolarPhi 0 0 ≤
      bipolarPhi 0 0 + 21 * countCommitsChunks bipolarSteps_I_I_neg) ∧
    (2 * countSilentChunks bipolarSteps_I_I_neg +
      bipolarPhi 0 0 ≤
      bipolarPhi 0 0 + 16 * countCommitsChunks bipolarSteps_I_I_neg) :=
  theorem_bipolarTrace_linear_work 0 0 0 0 bipolarSteps_I_I_neg (by decide)

theorem I_I_neg_ram_and_word_width :
    let N := cert_I_I_neg.nInit + cert_I_I_neg.uCommits
    let logN := Nat.log2 (2 + N) + 1
    logN ≤ cert_I_I_neg.wordWidthRAM ∧
    cert_I_I_neg.maxCoordBits ≤ cert_I_I_neg.wordWidthRAM ∧
    cert_I_I_neg.ramTotal + cert_I_I_neg.psiEnd ≤
      cert_I_I_neg.psiInit + cert_I_I_neg.ramConstC * (N + cert_I_I_neg.bTotal) * logN :=
  theorem_ramPrefixCert_sound cert_I_I_neg (by decide)

theorem I_I_neg_rejected_by_Cv1 : isInCv1Base cert_I_I_neg = false := by decide

/-! ============================================================================
    PART 6 — Master Minimal Vertical Closed-Loop Certification Theorem
    ============================================================================ -/

theorem theorem_minimal_vertical_closed_loop_complete :
    (isInCv1Base cert_C2_C2 = true ∧
    isInCv1Base cert_dist_2 = true ∧
    isInCv1Base cert_dist_4 = true ∧
    isInCv1Base cert_RC2_8 = true ∧
    isInCv1Base cert_SqAltF0F1_1 = true ∧
    isInCv1Base cert_SqAltF0F1_2 = true ∧
    isInCv1Base cert_Comm4_Sq_1 = true) ∧
    (isInCv1Strict cert_SqAltF0F1_1 = true ∧
    isInCv1Strict cert_SqAltF0F1_2 = true ∧
    isInCv1Strict cert_Comm4_Sq_1 = true) ∧
    ((∀ q ∈ transportQueries_SqAltF0F1_1, SameBits (BTree.ofList dagNodes_SqAltF0F1_1) 4 q.1 q.2.1) ∧
    (∀ q ∈ transportQueries_SqAltF0F1_2, SameBits (BTree.ofList dagNodes_SqAltF0F1_2) 16 q.1 q.2.1) ∧
    (∀ q ∈ transportQueries_Comm4_Sq_1, SameBits (BTree.ofList dagNodes_Comm4_Sq_1) 19 q.1 q.2.1)) ∧
    isInCv1Base cert_I_I_neg = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨C2_C2_in_Cv1_base, dist_2_in_Cv1_base, dist_4_in_Cv1_base, RC2_8_in_Cv1_base, SqAltF0F1_1_in_Cv1_base, SqAltF0F1_2_in_Cv1_base, Comm4_Sq_1_in_Cv1_base⟩
  · exact ⟨SqAltF0F1_1_in_Cv1_strict, SqAltF0F1_2_in_Cv1_strict, Comm4_Sq_1_in_Cv1_strict⟩
  · exact ⟨SqAltF0F1_1_transport_all_sameBits, SqAltF0F1_2_transport_all_sameBits, Comm4_Sq_1_transport_all_sameBits⟩
  · exact I_I_neg_rejected_by_Cv1

end S8S10.CertifiedTraceWitnesses
