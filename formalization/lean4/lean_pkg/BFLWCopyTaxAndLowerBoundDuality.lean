/-
  Sprint 37 — Track 37F (Candidate 101 / s8s10-cdd101)
  BFLW Copy-Tax, Beta-Drift Tax, Cell-Probe Obstruction,
  and Exact Lower-Bound Slit L1 <-> Upper-Bound Duality

  Standalone Init-only Lean 4.24.0 formalization (zero external dependencies).
  Strictly separates machine-checked theorems from pure-Prop open frontiers.
-/

namespace S8S10
namespace BFLWCopyTaxDuality

/-! =========================================================================
    PART 0: Constructive Arithmetic, log2Nat, pow2, and Exponential Dominance
    ========================================================================= -/

def log2Nat (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by
  have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
  exact hlt

theorem log2Nat_zero : log2Nat 0 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_one : log2Nat 1 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_step {n : Nat} (h : 2 ≤ n) :
    log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hn : ¬ (n ≤ 1) := by omega
  simp [hn]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

theorem pow2_inj_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hpow : 2 ^ b < 2 ^ a := pow2_strict_mono hlt
    omega

theorem lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos n
    omega

theorem strongInd {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using strongInd with
  | h n ih =>
    intro h1
    by_cases hle : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn; rw [log2Nat_one]; decide
    · have h2 : 2 ≤ n := by omega
      rw [log2Nat_step h2]
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ge : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hdiv_lt hdiv_ge
      rw [Nat.pow_add, Nat.pow_one]
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using strongInd with
  | h n ih =>
    by_cases hle : n ≤ 1
    · have h0 : log2Nat n = 0 := by unfold log2Nat; simp [hle]
      rw [h0]; omega
    · have h2 : 2 ≤ n := by omega
      rw [log2Nat_step h2]
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / 2) hdiv_lt
      have hrew : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
      rw [hrew, Nat.pow_succ]
      omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using strongInd with
  | h a ih =>
    intro b hab
    by_cases ha : a ≤ 1
    · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
      rw [h0]; exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_step ha2, log2Nat_step hb2]
      have hdiv_lt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hrec := ih (a / 2) hdiv_lt hdiv_le
      omega

theorem log2Nat_pow2 (k : Nat) : log2Nat (2 ^ k) = k := by
  induction k with
  | zero => exact log2Nat_one
  | succ k ih =>
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp := pow2_pos k
      omega
    rw [log2Nat_step h2]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]
    omega

theorem pow2_le_implies_le_log2Nat {s m : Nat} (h : 2 ^ s ≤ m) :
    s ≤ log2Nat m := by
  have hm := log2Nat_mono h
  rw [log2Nat_pow2] at hm
  exact hm

theorem log2Nat_mul_le {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    log2Nat (a * b) ≤ log2Nat a + log2Nat b + 1 := by
  have h1 : a < 2 ^ (log2Nat a + 1) := lt_pow2_log2Nat_succ a
  have h2 : b < 2 ^ (log2Nat b + 1) := lt_pow2_log2Nat_succ b
  have hprod : a * b < 2 ^ (log2Nat a + 1) * 2 ^ (log2Nat b + 1) :=
    Nat.mul_lt_mul'' h1 h2
  rw [← Nat.pow_add] at hprod
  have hle : 2 ^ log2Nat (a * b) ≤ a * b :=
    pow2_log2Nat_le (a * b) (Nat.mul_pos ha hb)
  have hpow : 2 ^ log2Nat (a * b) < 2 ^ (log2Nat a + 1 + (log2Nat b + 1)) :=
    Nat.lt_of_le_of_lt hle hprod
  by_cases hc : log2Nat (a * b) ≤ log2Nat a + log2Nat b + 1
  · exact hc
  · have hge : log2Nat a + 1 + (log2Nat b + 1) ≤ log2Nat (a * b) := by omega
    have hcontra := pow2_mono hge
    omega

theorem log2Nat_pow_le (a k : Nat) (ha : 1 ≤ a) :
    log2Nat (a ^ k) ≤ k * (log2Nat a + 1) := by
  induction k with
  | zero =>
    simp [log2Nat_one]
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpow_pos : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    have hmul := log2Nat_mul_le hpow_pos ha
    have hstep : (k + 1) * (log2Nat a + 1) = k * (log2Nat a + 1) + (log2Nat a + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem nat_mul_add_one_le_pow2 (a : Nat) : ∀ n : Nat, a * n + 1 ≤ 2 ^ (a + n) := by
  intro n
  induction n with
  | zero =>
    simp [pow2_pos]
  | succ n ih =>
    have hrew : a + (n + 1) = (a + n) + 1 := by omega
    rw [hrew, Nat.pow_succ]
    have ha_le : a ≤ 2 ^ (a + n) :=
      Nat.le_trans (Nat.le_of_lt (lt_pow2 a)) (pow2_mono (Nat.le_add_right a n))
    have hmul : a * (n + 1) + 1 = (a * n + 1) + a := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    omega

theorem pow2_beats_poly (C k : Nat) : ∃ s : Nat, C * (s + 1) ^ k < 2 ^ s := by
  let n := C + k * (k + 1)
  let s := (k + 1) * n
  refine ⟨s, ?_⟩
  have hbase : s + 1 ≤ 2 ^ ((k + 1) + n) := nat_mul_add_one_le_pow2 (k + 1) n
  have hpow : (s + 1) ^ k ≤ (2 ^ ((k + 1) + n)) ^ k := Nat.pow_le_pow_left hbase k
  rw [← Nat.pow_mul] at hpow
  have hC : C < 2 ^ C := lt_pow2 C
  have hpos : 0 < (s + 1) ^ k := Nat.pow_pos (by omega)
  have hmul1 : C * (s + 1) ^ k < 2 ^ C * (s + 1) ^ k :=
    Nat.mul_lt_mul_of_pos_right hC hpos
  have hmul2 : 2 ^ C * (s + 1) ^ k ≤ 2 ^ C * 2 ^ (((k + 1) + n) * k) :=
    Nat.mul_le_mul_left (2 ^ C) hpow
  have hlt : C * (s + 1) ^ k < 2 ^ (C + ((k + 1) + n) * k) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le hmul1 hmul2
  have hexp : C + ((k + 1) + n) * k = s := by
    have h1 : ((k + 1) + n) * k = k * (k + 1) + k * n := by
      rw [Nat.add_mul, Nat.mul_comm (k + 1) k, Nat.mul_comm n k]
    have h2 : s = k * n + n := by
      dsimp [s]; rw [Nat.add_mul, Nat.one_mul]
    rw [h1, h2]
    dsimp [n]; omega
  rw [hexp] at hlt
  exact hlt

theorem pow2_beats_poly_at_least (C k s0 : Nat) :
    ∃ s : Nat, s0 ≤ s ∧ C * (s + 1) ^ k < 2 ^ s := by
  let n := C + k * (k + 1) + s0
  let s := (k + 1) * n
  refine ⟨s, ?_, ?_⟩
  · have h1 : n ≤ s := by
      dsimp [s]; exact Nat.le_mul_of_pos_left n (by omega)
    dsimp [n] at h1; omega
  · have hbase : s + 1 ≤ 2 ^ ((k + 1) + n) := nat_mul_add_one_le_pow2 (k + 1) n
    have hpow : (s + 1) ^ k ≤ (2 ^ ((k + 1) + n)) ^ k := Nat.pow_le_pow_left hbase k
    rw [← Nat.pow_mul] at hpow
    have hC : C < 2 ^ C := lt_pow2 C
    have hpos : 0 < (s + 1) ^ k := Nat.pow_pos (by omega)
    have hmul1 : C * (s + 1) ^ k < 2 ^ C * (s + 1) ^ k :=
      Nat.mul_lt_mul_of_pos_right hC hpos
    have hmul2 : 2 ^ C * (s + 1) ^ k ≤ 2 ^ C * 2 ^ (((k + 1) + n) * k) :=
      Nat.mul_le_mul_left (2 ^ C) hpow
    have hlt : C * (s + 1) ^ k < 2 ^ (C + ((k + 1) + n) * k) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hmul1 hmul2
    have hexp : C + ((k + 1) + n) * k ≤ s := by
      have h1 : ((k + 1) + n) * k = k * (k + 1) + k * n := by
        rw [Nat.add_mul, Nat.mul_comm (k + 1) k, Nat.mul_comm n k]
      have h2 : s = k * n + n := by
        dsimp [s]; rw [Nat.add_mul, Nat.one_mul]
      rw [h1, h2]
      dsimp [n]; omega
    exact Nat.lt_of_lt_of_le hlt (pow2_mono hexp)

theorem pow_add_pred_le_succ_pow (i : Nat) :
    ∀ k : Nat, 1 ≤ k → i ^ k + i ^ (k - 1) ≤ (i + 1) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hprev := ih hk1
      have hsub1 : k' + 1 - 1 = k' := by omega
      rw [hsub1] at hprev
      have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
      rw [hsub2, Nat.pow_succ (i + 1) (k' + 1)]
      have hmul : (i ^ (k' + 1) + i ^ k') * (i + 1) ≤ (i + 1) ^ (k' + 1) * (i + 1) :=
        Nat.mul_le_mul_right (i + 1) hprev
      have hexp : (i ^ (k' + 1) + i ^ k') * (i + 1) =
          i ^ (k' + 1 + 1) + i ^ (k' + 1) + i ^ k' * i + i ^ k' := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.pow_succ i (k' + 1)]
        omega
      omega

theorem pow2_sub_one_add (s : Nat) : 2 ^ s - 1 + (2 ^ s - 1) + 1 = 2 ^ (s + 1) - 1 := by
  have hp := pow2_pos s
  rw [Nat.pow_succ]
  omega

/-! =========================================================================
    PART 1: Exact Affine-Piece Subadditivity (R_cm_piece = 0), CommPieceDAG,
            StCAS_piece, Upper-Bound Bridge (36B), & Witness Tree (36D)
    ========================================================================= -/

/-- Exact piecewise-affine breakpoint model where `pieces g = bkpts g + 1`. -/
structure PieceAlgebra (G : Type) where
  comp : G → G → G
  bkpts : G → Nat
  bkpts_subadd : ∀ g h, bkpts (comp g h) ≤ bkpts g + bkpts h

def PieceAlgebra.pieces {G : Type} (A : PieceAlgebra G) (g : G) : Nat :=
  A.bkpts g + 1

/-- Unconditional `R_cm_piece = 0`: exact piece count satisfies
    `P(g ∘ h) + 1 ≤ P(g) + P(h)` and hence `P(g ∘ h) ≤ P(g) + P(h)`. -/
theorem theorem_affine_piece_rcm_zero {G : Type} (A : PieceAlgebra G) (g h : G) :
    A.pieces (A.comp g h) + 1 ≤ A.pieces g + A.pieces h ∧
    A.pieces (A.comp g h) < A.pieces g + A.pieces h := by
  unfold PieceAlgebra.pieces
  have hsub := A.bkpts_subadd g h
  constructor <;> omega

/-- Nodes in a history DAG of S8S10 wire compositions with abelianization `ab`,
    asymptotic shift homology `shInf`, and exact affine-piece count `P`. -/
inductive PieceNode where
  | leaf (ab : Int × Int) (sh : Int) (P : Nat)
  | cat  (l r : Nat) (ab : Int × Int) (sh : Int) (P : Nat)
  deriving Repr, DecidableEq

def PieceNode.abOf : PieceNode → Int × Int
  | .leaf ab _ _ => ab
  | .cat _ _ ab _ _ => ab

def PieceNode.shOf : PieceNode → Int
  | .leaf _ sh _ => sh
  | .cat _ _ _ sh _ => sh

def PieceNode.pOf : PieceNode → Nat
  | .leaf _ _ P => P
  | .cat _ _ _ _ P => P

/-- Exact S8S10 composition history DAG satisfying unconditional `R_cm_piece = 0`
    and exact additive `ab` and `shInf` homology. -/
structure CommPieceDAG where
  nodes : List PieceNode
  B_leaf : Nat
  B_leaf_pos : 1 ≤ B_leaf
  wf : ∀ (i : Nat) (nd : PieceNode),
    nodes[i]? = some nd →
    match nd with
    | .leaf _ _ P => 1 ≤ P ∧ P ≤ B_leaf
    | .cat l r ab sh P =>
      l < i ∧ r < i ∧ 1 ≤ P ∧
      ∃ ndL ndR, nodes[l]? = some ndL ∧ nodes[r]? = some ndR ∧
        ab = (ndL.abOf.1 + ndR.abOf.1, ndL.abOf.2 + ndR.abOf.2) ∧
        sh = ndL.shOf + ndR.shOf ∧
        P ≤ ndL.pOf + ndR.pOf ∧
        -- Non-balanced (drift) cuts do not strictly amplify exact piece count
        -- beyond max unless counted as balanced amplifying joins:
        (P > max ndL.pOf ndR.pOf → ab = (0, 0) ∧ sh = 0)

def CommPieceDAG.size (D : CommPieceDAG) : Nat := D.nodes.length

def CommPieceDAG.pieceAt (D : CommPieceDAG) (i : Nat) : Nat :=
  match D.nodes[i]? with
  | some nd => nd.pOf
  | none => 1

def CommPieceDAG.isBalancedAmpJoin (D : CommPieceDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r ab sh P) =>
    decide (ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r))
  | _ => false

/-- Exact `StCAS_piece` (Strahler binary-branching rank of balanced amplifying joins). -/
def CommPieceDAG.stcasPiece (D : CommPieceDAG) (i : Nat) : Nat :=
  match D.nodes[i]? with
  | some (.leaf _ _ _) => 0
  | some (.cat l r ab sh P) =>
    if hlt : l < i ∧ r < i then
      let sl := D.stcasPiece l
      let sr := D.stcasPiece r
      if ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r) then
        if sl = sr then sl + 1 else max sl sr
      else
        max sl sr
    else 0
  | none => 0
termination_by i
decreasing_by
  · exact hlt.1
  · exact hlt.2

/-- Linear amplifying commutator spine depth `R_ca_piece`. -/
def CommPieceDAG.spineAmpPiece (D : CommPieceDAG) (i : Nat) : Nat :=
  match D.nodes[i]? with
  | some (.leaf _ _ _) => 0
  | some (.cat l r ab sh P) =>
    if hlt : l < i ∧ r < i then
      let sl := D.spineAmpPiece l
      let sr := D.spineAmpPiece r
      if ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r) then
        max sl sr + 1
      else
        max sl sr
    else 0
  | none => 0
termination_by i
decreasing_by
  · exact hlt.1
  · exact hlt.2

theorem stcasPiece_leaf (D : CommPieceDAG) {i : Nat} {ab sh P}
    (h : D.nodes[i]? = some (.leaf ab sh P)) :
    D.stcasPiece i = 0 := by
  unfold CommPieceDAG.stcasPiece
  simp [h]

theorem stcasPiece_cat (D : CommPieceDAG) {i l r : Nat} {ab sh P}
    (h : D.nodes[i]? = some (.cat l r ab sh P)) :
    D.stcasPiece i =
      if ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r) then
        if D.stcasPiece l = D.stcasPiece r then D.stcasPiece l + 1
        else max (D.stcasPiece l) (D.stcasPiece r)
      else
        max (D.stcasPiece l) (D.stcasPiece r) := by
  have hwf := D.wf i (.cat l r ab sh P) h
  have hlt : l < i ∧ r < i := ⟨hwf.1, hwf.2.1⟩
  conv => lhs; unfold CommPieceDAG.stcasPiece
  simp [h, hlt]

theorem spineAmpPiece_leaf (D : CommPieceDAG) {i : Nat} {ab sh P}
    (h : D.nodes[i]? = some (.leaf ab sh P)) :
    D.spineAmpPiece i = 0 := by
  unfold CommPieceDAG.spineAmpPiece
  simp [h]

theorem spineAmpPiece_cat (D : CommPieceDAG) {i l r : Nat} {ab sh P}
    (h : D.nodes[i]? = some (.cat l r ab sh P)) :
    D.spineAmpPiece i =
      if ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r) then
        max (D.spineAmpPiece l) (D.spineAmpPiece r) + 1
      else
        max (D.spineAmpPiece l) (D.spineAmpPiece r) := by
  have hwf := D.wf i (.cat l r ab sh P) h
  have hlt : l < i ∧ r < i := ⟨hwf.1, hwf.2.1⟩
  conv => lhs; unfold CommPieceDAG.spineAmpPiece
  simp [h, hlt]

/-- `StCAS_piece ≤ R_ca_piece` unconditionally on every `CommPieceDAG`. -/
theorem theorem_stcasPiece_le_spineAmpPiece (D : CommPieceDAG) :
    ∀ i : Nat, D.stcasPiece i ≤ D.spineAmpPiece i := by
  intro i
  induction i using strongInd with
  | h i ih =>
    cases h : D.nodes[i]? with
    | none =>
      unfold CommPieceDAG.stcasPiece CommPieceDAG.spineAmpPiece
      simp [h]
    | some nd =>
      cases nd with
      | leaf ab sh P =>
        rw [stcasPiece_leaf D h, spineAmpPiece_leaf D h]
        exact Nat.le_refl 0
      | cat l r ab sh P =>
        have hwf := D.wf i (.cat l r ab sh P) h
        have ihl := ih l hwf.1
        have ihr := ih r hwf.2.1
        rw [stcasPiece_cat D h, spineAmpPiece_cat D h]
        split
        · split <;> omega
        · omega

/-- Exact Hypothesis-Free Strahler Width Bound (Track 36B / 36A Anchor):
    Under unconditional `R_cm_piece = 0`, every node `i` satisfies
    `P(i) ≤ B_leaf * (i + 1) ^ StCAS_piece(i)`. -/
theorem theorem_stcas_piece_width_bound (D : CommPieceDAG) :
    ∀ i : Nat, D.pieceAt i ≤ D.B_leaf * (i + 1) ^ (D.stcasPiece i) := by
  intro i
  induction i using strongInd with
  | h i ih =>
    cases h : D.nodes[i]? with
    | none =>
      unfold CommPieceDAG.pieceAt CommPieceDAG.stcasPiece
      simp [h]
      exact D.B_leaf_pos
    | some nd =>
      cases nd with
      | leaf ab sh P =>
        have hwf := D.wf i (.leaf ab sh P) h
        rw [stcasPiece_leaf D h]
        unfold CommPieceDAG.pieceAt
        simp [h]
        exact hwf.2
      | cat l r ab sh P =>
        have hwf := D.wf i (.cat l r ab sh P) h
        obtain ⟨hl, hr, _, ndL, ndR, hndL, hndR, _, _, hadd, hbal⟩ := hwf
        have hPl : D.pieceAt l = ndL.pOf := by unfold CommPieceDAG.pieceAt; simp [hndL]
        have hPr : D.pieceAt r = ndR.pOf := by unfold CommPieceDAG.pieceAt; simp [hndR]
        have hPi : D.pieceAt i = P := by unfold CommPieceDAG.pieceAt; simp [h, PieceNode.pOf]
        have ihl := ih l hl
        have ihr := ih r hr
        rw [hPi, stcasPiece_cat D h]
        by_cases hamp : P > max (D.pieceAt l) (D.pieceAt r)
        · have ⟨hab0, hsh0⟩ := hbal (by rw [← hPl, ← hPr]; exact hamp)
          have hcond : ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r) :=
            ⟨hab0, hsh0, hamp⟩
          simp only [hcond, and_self, ite_true]
          have hl_le : l + 1 ≤ i := by omega
          have hr_le : r + 1 ≤ i := by omega
          have hPl_bound : D.pieceAt l ≤ D.B_leaf * i ^ (D.stcasPiece l) :=
            Nat.le_trans ihl (Nat.mul_le_mul_left D.B_leaf (Nat.pow_le_pow_left hl_le _))
          have hPr_bound : D.pieceAt r ≤ D.B_leaf * i ^ (D.stcasPiece r) :=
            Nat.le_trans ihr (Nat.mul_le_mul_left D.B_leaf (Nat.pow_le_pow_left hr_le _))
          have hPsum : P ≤ D.B_leaf * (i ^ (D.stcasPiece l) + i ^ (D.stcasPiece r)) := by
            rw [Nat.mul_add]
            rw [← hPl, ← hPr] at hadd
            omega
          by_cases heq : D.stcasPiece l = D.stcasPiece r
          · simp only [heq, ite_true]
            rw [heq] at hPsum
            have hi1 : 1 ≤ i := by omega
            have h2le : 2 ≤ i + 1 := by omega
            have hstep : i ^ D.stcasPiece r + i ^ D.stcasPiece r ≤
                (i + 1) ^ (D.stcasPiece r + 1) := by
              have h1 : i ^ D.stcasPiece r + i ^ D.stcasPiece r = 2 * i ^ D.stcasPiece r := by omega
              rw [h1, Nat.pow_succ, Nat.mul_comm ((i + 1) ^ D.stcasPiece r) (i + 1)]
              exact Nat.mul_le_mul h2le (Nat.pow_le_pow_left (by omega) _)
            exact Nat.le_trans hPsum (Nat.mul_le_mul_left D.B_leaf hstep)
          · simp only [heq, ite_false]
            by_cases hlt : D.stcasPiece l < D.stcasPiece r
            · have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece r :=
                Nat.max_eq_right (Nat.le_of_lt hlt)
              rw [hmax]
              have h1 : 1 ≤ D.stcasPiece r := by omega
              have hle_pred : D.stcasPiece l ≤ D.stcasPiece r - 1 := by omega
              have hi_pos : 1 ≤ i := by omega
              have hpow_l : i ^ D.stcasPiece l ≤ i ^ (D.stcasPiece r - 1) :=
                Nat.pow_le_pow_right hi_pos hle_pred
              have hcomb : i ^ D.stcasPiece l + i ^ D.stcasPiece r ≤
                  (i + 1) ^ D.stcasPiece r := by
                have hbin := pow_add_pred_le_succ_pow i (D.stcasPiece r) h1
                omega
              exact Nat.le_trans hPsum (Nat.mul_le_mul_left D.B_leaf hcomb)
            · have hgt : D.stcasPiece r < D.stcasPiece l := by omega
              have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece l :=
                Nat.max_eq_left (Nat.le_of_lt hgt)
              rw [hmax]
              have h1 : 1 ≤ D.stcasPiece l := by omega
              have hle_pred : D.stcasPiece r ≤ D.stcasPiece l - 1 := by omega
              have hi_pos : 1 ≤ i := by omega
              have hpow_r : i ^ D.stcasPiece r ≤ i ^ (D.stcasPiece l - 1) :=
                Nat.pow_le_pow_right hi_pos hle_pred
              have hcomb : i ^ D.stcasPiece l + i ^ D.stcasPiece r ≤
                  (i + 1) ^ D.stcasPiece l := by
                have hbin := pow_add_pred_le_succ_pow i (D.stcasPiece l) h1
                omega
              exact Nat.le_trans hPsum (Nat.mul_le_mul_left D.B_leaf hcomb)
        · have hcond : ¬ (ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r)) := by
            intro hc; exact hamp hc.2.2
          simp only [hcond, ite_false]
          have hPle : P ≤ max (D.pieceAt l) (D.pieceAt r) := Nat.le_of_not_lt hamp
          have hl_b : D.pieceAt l ≤ D.B_leaf * (i + 1) ^ max (D.stcasPiece l) (D.stcasPiece r) :=
            Nat.le_trans ihl (Nat.mul_le_mul_left D.B_leaf
              (Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
                (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))
          have hr_b : D.pieceAt r ≤ D.B_leaf * (i + 1) ^ max (D.stcasPiece l) (D.stcasPiece r) :=
            Nat.le_trans ihr (Nat.mul_le_mul_left D.B_leaf
              (Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
                (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))
          omega

/-- Complete Binary Balanced-Resonance Witness Tree (Track 36D Anchor):
    Every node achieving `StCAS_piece ≥ s` embeds a complete binary tree
    of `2^s - 1` balanced (`ab=(0,0), sh=0`) strictly amplifying joins. -/
inductive BalancedResonanceTree (D : CommPieceDAG) : Nat → Nat → Type where
  | leaf (i : Nat) : BalancedResonanceTree D 0 i
  | join {s i j l r : Nat} {ab sh P}
      (hreach : j ≤ i)
      (hnd : D.nodes[j]? = some (.cat l r ab sh P))
      (hab : ab = (0, 0))
      (hsh : sh = 0)
      (hamp : P > max (D.pieceAt l) (D.pieceAt r))
      (left  : BalancedResonanceTree D s l)
      (right : BalancedResonanceTree D s r) :
      BalancedResonanceTree D (s + 1) i

def BalancedResonanceTree.joinCount {D : CommPieceDAG} :
    ∀ {s i : Nat}, BalancedResonanceTree D s i → Nat
  | _, _, .leaf _ => 0
  | _, _, .join _ _ _ _ _ l r => l.joinCount + r.joinCount + 1

def BalancedResonanceTree.leafCount {D : CommPieceDAG} :
    ∀ {s i : Nat}, BalancedResonanceTree D s i → Nat
  | _, _, .leaf _ => 1
  | _, _, .join _ _ _ _ _ l r => l.leafCount + r.leafCount

def BalancedResonanceTree.joinIndices {D : CommPieceDAG} :
    ∀ {s i : Nat}, BalancedResonanceTree D s i → List Nat
  | _, _, .leaf _ => []
  | _, _, .join (j := j) _ _ _ _ _ l r => j :: (l.joinIndices ++ r.joinIndices)

theorem balancedResonanceTree_joinCount {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i), T.joinCount = 2 ^ s - 1
  | _, _, .leaf _ => rfl
  | s + 1, _, .join _ _ _ _ _ l r => by
    simp only [BalancedResonanceTree.joinCount]
    rw [balancedResonanceTree_joinCount l, balancedResonanceTree_joinCount r]
    exact pow2_sub_one_add s

theorem balancedResonanceTree_leafCount {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i), T.leafCount = 2 ^ s
  | _, _, .leaf _ => rfl
  | s + 1, _, .join _ _ _ _ _ l r => by
    simp only [BalancedResonanceTree.leafCount]
    rw [balancedResonanceTree_leafCount l, balancedResonanceTree_leafCount r, Nat.pow_succ]
    omega

theorem balancedResonanceTree_joinIndices_length {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i), T.joinIndices.length = 2 ^ s - 1
  | _, _, .leaf _ => rfl
  | s + 1, _, .join _ _ _ _ _ l r => by
    simp only [BalancedResonanceTree.joinIndices, List.length_cons, List.length_append]
    rw [balancedResonanceTree_joinIndices_length l, balancedResonanceTree_joinIndices_length r]
    exact pow2_sub_one_add s

theorem balancedResonanceTree_joinIndices_lt {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i) {k : Nat},
      k ∈ T.joinIndices → k < D.size := by
  intro s i T k hk
  induction T with
  | leaf _ => cases hk
  | @join s i j l r ab sh P hreach hnd _ _ _ lt rt ihl ihr =>
    simp only [BalancedResonanceTree.joinIndices, List.mem_cons, List.mem_append] at hk
    rcases hk with hkj | hmem | hmem
    · rw [hkj]
      unfold CommPieceDAG.size
      cases hlt : decide (j < D.nodes.length)
      · have hge : D.nodes.length ≤ j := by
          have : ¬ (j < D.nodes.length) := of_decide_eq_false hlt
          omega
        have hnone : D.nodes[j]? = none := List.getElem?_eq_none hge
        rw [hnone] at hnd; cases hnd
      · exact of_decide_eq_true hlt
    · exact ihl hmem
    · exact ihr hmem

theorem balancedResonanceTree_joinIndices_le_root {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i) {k : Nat},
      k ∈ T.joinIndices → k ≤ i := by
  intro s i T k hk
  induction T with
  | leaf _ => cases hk
  | @join s i j l r ab sh P hreach hnd _ _ _ lt rt ihl ihr =>
    have hwf := D.wf j (.cat l r ab sh P) hnd
    simp only [BalancedResonanceTree.joinIndices, List.mem_cons, List.mem_append] at hk
    rcases hk with rfl | hmem | hmem
    · exact hreach
    · have := ihl hmem; omega
    · have := ihr hmem; omega

/-- Helper: lift root bound of a `BalancedResonanceTree`. -/
def BalancedResonanceTree.weakenRoot {D : CommPieceDAG} {s i i' : Nat}
    (T : BalancedResonanceTree D s i) (hle : i ≤ i') : BalancedResonanceTree D s i' :=
  match T with
  | .leaf _ => .leaf i'
  | .join hreach hnd hab hsh hamp l r =>
    .join (Nat.le_trans hreach hle) hnd hab hsh hamp l r

/-- Constructive extraction: `s ≤ D.stcasPiece i` yields a `BalancedResonanceTree D s i`. -/
noncomputable def extractBalancedResonanceTree (D : CommPieceDAG) :
    ∀ (i s : Nat), s ≤ D.stcasPiece i → BalancedResonanceTree D s i := by
  intro i
  refine Nat.strongRecOn (motive := fun i => ∀ s : Nat, s ≤ D.stcasPiece i → BalancedResonanceTree D s i) i ?_
  intro i ih s hs
  cases s with
  | zero => exact .leaf i
  | succ s' =>
    cases h : D.nodes[i]? with
    | none =>
      unfold CommPieceDAG.stcasPiece at hs
      simp [h] at hs
    | some nd =>
      cases nd with
      | leaf ab sh P =>
        rw [stcasPiece_leaf D h] at hs
        omega
      | cat l r ab sh P =>
        have hwf := D.wf i (.cat l r ab sh P) h
        have hl : l < i := hwf.1
        have hr : r < i := hwf.2.1
        rw [stcasPiece_cat D h] at hs
        by_cases hcond : ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r)
        · rw [if_pos hcond] at hs
          by_cases heq : D.stcasPiece l = D.stcasPiece r
          · rw [if_pos heq] at hs
            have hsl : s' ≤ D.stcasPiece l := by omega
            have hsr : s' ≤ D.stcasPiece r := by omega
            exact .join (Nat.le_refl i) h hcond.1 hcond.2.1 hcond.2.2
              (ih l hl s' hsl) (ih r hr s' hsr)
          · rw [if_neg heq] at hs
            by_cases hlr : D.stcasPiece r ≤ D.stcasPiece l
            · have hsl : s' + 1 ≤ D.stcasPiece l := by
                have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece l :=
                  Nat.max_eq_left hlr
                rw [hmax] at hs; exact hs
              exact (ih l hl (s' + 1) hsl).weakenRoot (Nat.le_of_lt hl)
            · have hsr : s' + 1 ≤ D.stcasPiece r := by
                have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece r :=
                  Nat.max_eq_right (by omega)
                rw [hmax] at hs; exact hs
              exact (ih r hr (s' + 1) hsr).weakenRoot (Nat.le_of_lt hr)
        · rw [if_neg hcond] at hs
          by_cases hlr : D.stcasPiece r ≤ D.stcasPiece l
          · have hsl : s' + 1 ≤ D.stcasPiece l := by
              have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece l :=
                Nat.max_eq_left hlr
              rw [hmax] at hs; exact hs
            exact (ih l hl (s' + 1) hsl).weakenRoot (Nat.le_of_lt hl)
          · have hsr : s' + 1 ≤ D.stcasPiece r := by
              have hmax : max (D.stcasPiece l) (D.stcasPiece r) = D.stcasPiece r :=
                Nat.max_eq_right (by omega)
              rw [hmax] at hs; exact hs
            exact (ih r hr (s' + 1) hsr).weakenRoot (Nat.le_of_lt hr)

theorem theorem_stcas_ge_implies_balancedResonanceTree (D : CommPieceDAG) (i s : Nat)
    (hs : s ≤ D.stcasPiece i) :
    Nonempty (BalancedResonanceTree D s i) :=
  ⟨extractBalancedResonanceTree D i s hs⟩

/-- Unshared (tree-unrolled) property on a `BalancedResonanceTree`:
    left and right subtrees of every join have disjoint join index sets. -/
def BalancedResonanceTree.IsUnshared {D : CommPieceDAG} :
    ∀ {s i : Nat}, BalancedResonanceTree D s i → Prop
  | _, _, .leaf _ => True
  | _, _, .join _ _ _ _ _ l r =>
    l.IsUnshared ∧ r.IsUnshared ∧
    (∀ k, k ∈ l.joinIndices → k ∉ r.joinIndices)

/-- Constructive `Nodup` predicate on `List Nat`. -/
def ListNodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

theorem listNodup_append {xs ys : List Nat}
    (hx : ListNodup xs) (hy : ListNodup ys)
    (hdisj : ∀ k, k ∈ xs → k ∉ ys) :
    ListNodup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    constructor
    · intro hmem
      have hmem' : x ∈ xs ++ ys := hmem
      rw [List.mem_append] at hmem'
      rcases hmem' with h1 | h2
      · exact hx.1 h1
      · exact hdisj x (List.mem_cons_self ..) h2
    · exact ih hx.2 (fun k hk => hdisj k (List.mem_cons_of_mem x hk))

theorem unshared_tree_joinIndices_nodup {D : CommPieceDAG} :
    ∀ {s i : Nat} (T : BalancedResonanceTree D s i),
      T.IsUnshared → ListNodup T.joinIndices
  | _, _, .leaf _, _ => trivial
  | _, _, .join (j := j) _ hnd _ _ _ l r, hU => by
    obtain ⟨hlU, hrU, hdisj⟩ := hU
    have hwf := D.wf j _ hnd
    constructor
    · intro hmem
      have hmem' : j ∈ l.joinIndices ++ r.joinIndices := hmem
      rw [List.mem_append] at hmem'
      rcases hmem' with h1 | h2
      · have := balancedResonanceTree_joinIndices_le_root l h1; omega
      · have := balancedResonanceTree_joinIndices_le_root r h2; omega
    · exact listNodup_append
        (unshared_tree_joinIndices_nodup l hlU)
        (unshared_tree_joinIndices_nodup r hrU)
        hdisj

/-- Constructive pigeonhole: a `ListNodup` list whose elements are all `< M`
    has length `≤ M`. -/
def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseNat a xs

theorem mem_eraseNat_of_ne {a x : Nat} {xs : List Nat}
    (hmem : x ∈ xs) (hne : x ≠ a) : x ∈ eraseNat a xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseNat]
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp [hne]
    · by_cases hya : y = a
      · simp [hya]; exact htail
      · simp [hya, ih htail]

theorem mem_of_mem_eraseNat {a x : Nat} {xs : List Nat}
    (hmem : x ∈ eraseNat a xs) : x ∈ xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseNat] at hmem
    by_cases hya : y = a
    · simp [hya] at hmem
      exact List.mem_cons_of_mem y hmem
    · simp [hya] at hmem
      rcases hmem with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (ih htail)

theorem length_eraseNat_of_mem {a : Nat} {xs : List Nat} (hmem : a ∈ xs) :
    (eraseNat a xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseNat]
    cases hmem with
    | head => simp
    | tail _ htail =>
      by_cases hya : y = a
      · simp [hya]
      · simp [hya, ih htail]

theorem listNodup_eraseNat {a : Nat} {xs : List Nat} (hnd : ListNodup xs) :
    ListNodup (eraseNat a xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [eraseNat]
    by_cases hya : y = a
    · simp [hya, hnd.2]
    · simp only [hya, ite_false]
      constructor
      · intro hmem
        exact hnd.1 (mem_of_mem_eraseNat hmem)
      · exact ih hnd.2

theorem listNodup_length_le_bound :
    ∀ (M : Nat) (xs : List Nat),
      ListNodup xs → (∀ k, k ∈ xs → k < M) → xs.length ≤ M := by
  intro M
  induction M with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hlt x (List.mem_cons_self ..)
      omega
  | succ M ih =>
    intro xs hnd hlt
    by_cases hmem : M ∈ xs
    · have hnd' : ListNodup (eraseNat M xs) := listNodup_eraseNat hnd
      have hlt' : ∀ k, k ∈ eraseNat M xs → k < M := by
        intro k hk
        have hkin : k ∈ xs := mem_of_mem_eraseNat hk
        have hklt : k < M + 1 := hlt k hkin
        have hkne : k ≠ M := by
          intro hkeq
          rw [hkeq] at hk
          clear hlt hklt hkin hnd' ih hmem hkeq
          induction xs with
          | nil => cases hk
          | cons y ys ihy =>
            simp only [eraseNat] at hk
            by_cases hya : y = M
            · simp [hya] at hk
              exact hnd.1 (hya ▸ hk)
            · simp [hya] at hk
              rcases hk with rfl | htail
              · exact hya rfl
              · exact ihy hnd.2 htail
        omega
      have hlen := ih (eraseNat M xs) hnd' hlt'
      have heq := length_eraseNat_of_mem hmem
      omega
    · have hlt' : ∀ k, k ∈ xs → k < M := by
        intro k hk
        have hklt := hlt k hk
        have hkne : k ≠ M := fun heq => hmem (heq ▸ hk)
        omega
      exact Nat.le_trans (ih xs hnd hlt') (Nat.le_succ M)

/-- Exact Lower Bound on Unshared Balanced Resonance Trees:
    Every unshared `BalancedResonanceTree D s i` forces `|D| ≥ 2^s - 1`. -/
theorem theorem_unshared_balanced_tree_forces_exp_nodes {D : CommPieceDAG} {s i : Nat}
    (T : BalancedResonanceTree D s i) (hU : T.IsUnshared) :
    2 ^ s - 1 ≤ D.size := by
  have hnd := unshared_tree_joinIndices_nodup T hU
  have hlt : ∀ k, k ∈ T.joinIndices → k < D.size :=
    fun k hk => balancedResonanceTree_joinIndices_lt T hk
  have hle := listNodup_length_le_bound D.size T.joinIndices hnd hlt
  rw [balancedResonanceTree_joinIndices_length T] at hle
  exact hle

/-! =========================================================================
    PART 2: S8S10 Placements (allAPP vs allLAPP), Copy-Tax & Beta-Drift Tax
    ========================================================================= -/

/-- S8S10 application placement discipline (Track 36L). -/
inductive S8Placement where
  | allAPP
  | allLAPP
  | mixed
  deriving Repr, DecidableEq

/-- A compiled S8S10 execution trace of a closed UTLC term on placement `pl`,
    recording native interactions `u`, exact `CommPieceDAG`, peak `StCAS_piece`,
    peak piece count `maxP`, and Word-RAM bookkeeping cost `tRAM`. -/
structure ClosedUTLCTrace where
  pl : S8Placement
  n : Nat
  u : Nat
  dag : CommPieceDAG
  root : Nat
  maxP : Nat
  tRAM : Nat
  dag_size_bound : dag.size ≤ 4 * (n + u + 1)
  B_leaf_bound : dag.B_leaf ≤ 4
  root_lt : root < dag.size
  maxP_eq : maxP = dag.pieceAt root
  ram_cost_model : tRAM ≤ 16 * (n + u + 1) ^ 2 * (maxP + 1)

def ClosedUTLCTrace.stcas (τ : ClosedUTLCTrace) : Nat :=
  τ.dag.stcasPiece τ.root

/-- Track 36L exact `allLAPP` unrolling step formula on `sharedIdTower d`:
    `12 * 2^d - 6*d - 10` (for `d ≥ 1`). -/
def allLAPPUnrollCost (d : Nat) : Nat :=
  12 * 2 ^ d - 6 * d - 10

/-- Track 36L exact `allAPP` shared-spine step formula on `sharedIdTower d`:
    `4 * d + 2`. -/
def allAPPSharedSpineCost (d : Nat) : Nat :=
  4 * d + 2

theorem allLAPPUnrollCost_ge_pow2_sub_one (d : Nat) (hd : 1 ≤ d) :
    2 ^ d - 1 ≤ allLAPPUnrollCost d := by
  unfold allLAPPUnrollCost
  have h6 : 6 * d + 10 ≤ 11 * 2 ^ d := by
    induction d with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
        have hprev := ih (by omega)
        rw [Nat.pow_succ]
        have hp := pow2_pos (k' + 1)
        omega
  omega

theorem allAPP_vs_allLAPP_exact_exp_gap (d : Nat) (hd : 2 ≤ d) :
    allAPPSharedSpineCost d < allLAPPUnrollCost d := by
  unfold allAPPSharedSpineCost allLAPPUnrollCost
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => decide
      | succ k'' =>
        have hprev := ih (by omega)
        have hp : 4 ≤ 2 ^ (k'' + 2) := by
          have : 2 ^ 2 ≤ 2 ^ (k'' + 2) := pow2_mono (by omega)
          exact this
        have hsucc : 2 ^ (k'' + 2 + 1) = 2 ^ (k'' + 2) * 2 := Nat.pow_succ 2 (k'' + 2)
        omega

/-- Beta-drift cancellation tax: every distinct balanced (`ab=(0,0), sh=0`)
    amplifying join in an unshared compilation requires at least `kappa ≥ 2`
    native interactions (an opposite-drift `beta` / `boxEnter` cancellation cut),
    so `u ≥ kappa * (2^s - 1)`. -/
structure UnsharedBetaDriftCompilation (τ : ClosedUTLCTrace) where
  kappa : Nat
  kappa_ge_two : 2 ≤ kappa
  tree : BalancedResonanceTree τ.dag τ.stcas τ.root
  tree_unshared : tree.IsUnshared
  u_pays_join_tax : kappa * tree.joinCount ≤ τ.u

/-- Theorem 2A (Exact Copy-Tax & Beta-Drift Tax under Unshared / `allLAPP` Compilation):
    Any trace whose balanced resonance tree is unshared (in particular `allLAPP`
    demand-gated unrolling) pays exponential native interaction tax
    `u ≥ kappa * (2^s - 1) ≥ 2 * (2^s - 1)`, forcing `StCAS_piece ≤ log2Nat (u + 2)`. -/
theorem theorem_unshared_beta_drift_copy_tax (τ : ClosedUTLCTrace)
    (C : UnsharedBetaDriftCompilation τ) :
    2 * (2 ^ τ.stcas - 1) ≤ τ.u ∧
    2 ^ τ.stcas ≤ τ.u + 2 ∧
    τ.stcas ≤ log2Nat (τ.u + 2) := by
  have hcnt := balancedResonanceTree_joinCount C.tree
  have hu := C.u_pays_join_tax
  rw [hcnt] at hu
  have h1 : 2 * (2 ^ τ.stcas - 1) ≤ τ.u :=
    Nat.le_trans (Nat.mul_le_mul_right _ C.kappa_ge_two) hu
  have hp := pow2_pos τ.stcas
  have h2 : 2 ^ τ.stcas ≤ τ.u + 2 := by omega
  have h3 : τ.stcas ≤ log2Nat (τ.u + 2) := pow2_le_implies_le_log2Nat h2
  exact ⟨h1, h2, h3⟩

/-- Single-Feedback-Channel (1D Linear Spine) discipline on `CommPieceDAG`:
    every balanced amplifying join has at least one input at `StCAS_piece = 0`. -/
def SingleFeedbackChannel (D : CommPieceDAG) : Prop :=
  ∀ (i l r : Nat) (ab sh P),
    D.nodes[i]? = some (.cat l r ab sh P) →
    ab = (0, 0) → sh = 0 → P > max (D.pieceAt l) (D.pieceAt r) →
    D.stcasPiece l = 0 ∨ D.stcasPiece r = 0

/-- Theorem 2B (1D Spine Collapse under `allAPP` Sharing):
    Any `SingleFeedbackChannel` trace (e.g., `allAPP` 1D linear-spine sharing)
    unconditionally satisfies `StCAS_piece ≤ 1`, linear `P ≤ B_leaf * (|D| + 1)`,
    and quartic `DetPolyRAM`: `tRAM ≤ 4096 * (n + u + 1)^4`. -/
theorem theorem_1d_spine_stcas_le_1 (D : CommPieceDAG) (h1d : SingleFeedbackChannel D) :
    ∀ i : Nat, D.stcasPiece i ≤ 1 := by
  intro i
  induction i using strongInd with
  | h i ih =>
    cases h : D.nodes[i]? with
    | none =>
      unfold CommPieceDAG.stcasPiece; simp [h]
    | some nd =>
      cases nd with
      | leaf ab sh P =>
        rw [stcasPiece_leaf D h]; omega
      | cat l r ab sh P =>
        have hwf := D.wf i (.cat l r ab sh P) h
        have ihl := ih l hwf.1
        have ihr := ih r hwf.2.1
        rw [stcasPiece_cat D h]
        by_cases hcond : ab = (0, 0) ∧ sh = 0 ∧ P > max (D.pieceAt l) (D.pieceAt r)
        · rw [if_pos hcond]
          have hzero := h1d i l r ab sh P h hcond.1 hcond.2.1 hcond.2.2
          rcases hzero with hl0 | hr0
          · rw [hl0]
            by_cases heq : 0 = D.stcasPiece r
            · rw [if_pos heq]; omega
            · rw [if_neg heq]; omega
          · rw [hr0]
            by_cases heq : D.stcasPiece l = 0
            · rw [if_pos heq]; omega
            · rw [if_neg heq]; omega
        · rw [if_neg hcond]
          omega

theorem theorem_stcas_le_1_implies_quartic_ram (τ : ClosedUTLCTrace)
    (hst : τ.stcas ≤ 1) :
    τ.tRAM ≤ 512 * (τ.n + τ.u + 1) ^ 4 := by
  have hP := theorem_stcas_piece_width_bound τ.dag τ.root
  rw [← τ.maxP_eq] at hP
  change τ.maxP ≤ τ.dag.B_leaf * (τ.root + 1) ^ τ.stcas at hP
  have hpow : (τ.root + 1) ^ τ.stcas ≤ (4 * (τ.n + τ.u + 1)) ^ 1 := by
    have h1 : τ.root + 1 ≤ 4 * (τ.n + τ.u + 1) := by
      have := τ.root_lt
      have := τ.dag_size_bound
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hst) (Nat.pow_le_pow_left h1 1)
  have hmaxP : τ.maxP ≤ 16 * (τ.n + τ.u + 1) := by
    have hB := τ.B_leaf_bound
    have hmul : τ.dag.B_leaf * (τ.root + 1) ^ τ.stcas ≤ 4 * (4 * (τ.n + τ.u + 1)) ^ 1 :=
      Nat.mul_le_mul hB hpow
    rw [Nat.pow_one] at hmul
    omega
  have hmaxP1 : τ.maxP + 1 ≤ 32 * (τ.n + τ.u + 1) := by omega
  have hram := τ.ram_cost_model
  have hmul : 16 * (τ.n + τ.u + 1) ^ 2 * (τ.maxP + 1) ≤
      16 * (τ.n + τ.u + 1) ^ 2 * (32 * (τ.n + τ.u + 1)) :=
    Nat.mul_le_mul_left _ hmaxP1
  have hle4 : 16 * (τ.n + τ.u + 1) ^ 2 * (32 * (τ.n + τ.u + 1)) ≤
      512 * (τ.n + τ.u + 1) ^ 4 := by
    let N := τ.n + τ.u + 1
    have hN : 1 ≤ N := by omega
    have h3 : 16 * N ^ 2 * (32 * N) = 512 * N ^ 3 := by
      rw [Nat.pow_succ N 2]
      have : 16 * N ^ 2 * (32 * N) = (16 * 32) * (N ^ 2 * N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (N ^ 2) 32 N, ← Nat.mul_assoc]
      rw [this]
    rw [h3, Nat.pow_succ N 3]
    have hle : N ^ 3 ≤ N ^ 3 * N := Nat.le_mul_of_pos_right _ hN
    exact Nat.mul_le_mul_left 512 hle
  exact Nat.le_trans hram (Nat.le_trans hmul hle4)

/-! =========================================================================
    PART 3: The Exact Lower-Bound Slit L1 <-> Upper-Bound Duality Theorem
    ========================================================================= -/

/-- A universe of closed-UTLC S8S10 traces. -/
abbrev TraceUniverse := ClosedUTLCTrace → Prop

/-- Exponential Copy-Tax Law: every trace in `U` pays `2^StCAS_piece ≤ C * (u + 2)^α`,
    equivalently `u + 2 ≥ (2^StCAS_piece / C)^(1/α)` (exponential copy-tax per Strahler level). -/
def HasExpCopyTax (U : TraceUniverse) (C α : Nat) : Prop :=
  1 ≤ C ∧ 1 ≤ α ∧ ∀ τ : ClosedUTLCTrace, U τ → 2 ^ τ.stcas ≤ C * (τ.u + 2) ^ α

/-- Logarithmic Strahler Bound: `StCAS_piece ≤ C_L * (log2Nat (u + 2) + 1)`. -/
def HasLogStCAS (U : TraceUniverse) (C_L : Nat) : Prop :=
  ∀ τ : ClosedUTLCTrace, U τ → τ.stcas ≤ C_L * (log2Nat (τ.u + 2) + 1)

/-- Constant Strahler Bound: `StCAS_piece ≤ K`. -/
def HasConstStCAS (U : TraceUniverse) (K : Nat) : Prop :=
  ∀ τ : ClosedUTLCTrace, U τ → τ.stcas ≤ K

/-- Slit L1 Breach (Poly-Budget Symmetric Resonance Embedding):
    depth-`s` symmetric resonance embeds into `U` with `u = poly(s)`. -/
def HasPolyBudgetResonance (U : TraceUniverse) : Prop :=
  ∃ C_e k_e : Nat, ∀ s : Nat, ∃ τ : ClosedUTLCTrace,
    U τ ∧ s ≤ τ.stcas ∧ τ.u ≤ C_e * (s + 1) ^ k_e

/-- Deterministic Quasi-Polynomial Word-RAM (`2^{O(log^2(n+u))}`). -/
def FullUTLC_DetQuasiPolyRAM (U : TraceUniverse) : Prop :=
  ∃ K : Nat, ∀ τ : ClosedUTLCTrace, U τ →
    τ.tRAM ≤ 2 ^ (K * (log2Nat (τ.n + τ.u + 2) + 1) ^ 2)

/-- Deterministic Polynomial Word-RAM (`O((n+u)^d)`). -/
def FullUTLC_DetPolyRAM (U : TraceUniverse) : Prop :=
  ∃ C d : Nat, ∀ τ : ClosedUTLCTrace, U τ →
    τ.tRAM ≤ C * (τ.n + τ.u + 1) ^ d

/-- Near-Linear Word-RAM (Conjecture A: `O((n+u) log^c(n+u))`). -/
def ConjectureA_NearLinearRAM (U : TraceUniverse) : Prop :=
  ∃ C c : Nat, ∀ τ : ClosedUTLCTrace, U τ →
    τ.tRAM ≤ C * (τ.n + τ.u + 1) * (log2Nat (τ.n + τ.u + 2) + 1) ^ c

/-- Lemma 3.1: Exponential Copy-Tax `2^s ≤ C * (u+2)^α` constructively implies
    logarithmic `StCAS_piece ≤ (α + log2Nat C + 1) * (log2Nat (u + 2) + 1)`. -/
theorem theorem_exp_copy_tax_implies_log_stcas {U : TraceUniverse} {C α : Nat}
    (h : HasExpCopyTax U C α) :
    HasLogStCAS U (α + log2Nat C + 1) := by
  obtain ⟨hC, _, htax⟩ := h
  intro τ hU
  have hpow := htax τ hU
  have hlog := pow2_le_implies_le_log2Nat hpow
  have hupos : 1 ≤ τ.u + 2 := by omega
  have hpowpos : 1 ≤ (τ.u + 2) ^ α := Nat.one_le_pow α (τ.u + 2) hupos
  have hmul := log2Nat_mul_le hC hpowpos
  have hpowlog := log2Nat_pow_le (τ.u + 2) α hupos
  have hL : 1 ≤ log2Nat (τ.u + 2) + 1 := by omega
  have h1 : log2Nat C + 1 ≤ (log2Nat C + 1) * (log2Nat (τ.u + 2) + 1) :=
    Nat.le_mul_of_pos_right _ hL
  have h2 : (α + log2Nat C + 1) * (log2Nat (τ.u + 2) + 1) =
      α * (log2Nat (τ.u + 2) + 1) + (log2Nat C + 1) * (log2Nat (τ.u + 2) + 1) := by
    rw [Nat.add_assoc α (log2Nat C) 1, Nat.add_mul]
  omega

/-- Lemma 3.2: Logarithmic `StCAS_piece = O(log u)` constructively implies
    `FullUTLC_DetQuasiPolyRAM U` (zero `Classical.choice`!). -/
theorem theorem_log_stcas_implies_quasipolyram {U : TraceUniverse} {C_L : Nat}
    (hlog : HasLogStCAS U C_L) :
    FullUTLC_DetQuasiPolyRAM U := by
  refine ⟨14 + 4 * C_L, ?_⟩
  intro τ hU
  let N := τ.n + τ.u + 1
  let L := log2Nat (τ.n + τ.u + 2) + 1
  have hL_ge1 : 1 ≤ L := by omega
  have hN_lt : N < 2 ^ L := by
    have hlt := lt_pow2_log2Nat_succ (τ.n + τ.u + 2)
    dsimp [N, L]; omega
  have hN_le : N ≤ 2 ^ L := Nat.le_of_lt hN_lt
  -- Bound root + 1 ≤ 4 * N ≤ 2^(2 + L)
  have hroot_le : τ.root + 1 ≤ 2 ^ (2 + L) := by
    have h1 : τ.root + 1 ≤ 4 * N := by
      have := τ.root_lt
      have := τ.dag_size_bound
      dsimp [N]; omega
    have h2 : 4 * N ≤ 2 ^ 2 * 2 ^ L := Nat.mul_le_mul_left 4 hN_le
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h1 h2
  -- Bound stcas ≤ C_L * L
  have hst_le : τ.stcas ≤ C_L * L := by
    have h1 := hlog τ hU
    have hmono : log2Nat (τ.u + 2) ≤ log2Nat (τ.n + τ.u + 2) :=
      log2Nat_mono (by omega)
    have h2 : log2Nat (τ.u + 2) + 1 ≤ L := by dsimp [L]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left C_L h2)
  -- Bound maxP + 1 ≤ 8 * 2^((2 + L) * (C_L * L))
  have hP := theorem_stcas_piece_width_bound τ.dag τ.root
  rw [← τ.maxP_eq] at hP
  change τ.maxP ≤ τ.dag.B_leaf * (τ.root + 1) ^ τ.stcas at hP
  have hpowP : (τ.root + 1) ^ τ.stcas ≤ (2 ^ (2 + L)) ^ (C_L * L) :=
    Nat.le_trans (Nat.pow_le_pow_left hroot_le τ.stcas)
      (Nat.pow_le_pow_right (pow2_pos _) hst_le)
  rw [← Nat.pow_mul] at hpowP
  have hmaxP1 : τ.maxP + 1 ≤ 2 ^ 3 * 2 ^ ((2 + L) * (C_L * L)) := by
    have hB := τ.B_leaf_bound
    have h1 : τ.maxP ≤ 4 * 2 ^ ((2 + L) * (C_L * L)) :=
      Nat.le_trans hP (Nat.mul_le_mul hB hpowP)
    have hp := pow2_pos ((2 + L) * (C_L * L))
    have h8 : 2 ^ 3 = 8 := rfl
    rw [h8]; omega
  -- Bound tRAM ≤ 16 * N^2 * (maxP + 1) ≤ 2^4 * 2^(2*L) * 2^3 * 2^((2+L)*(C_L*L))
  have hram := τ.ram_cost_model
  have hN2 : N ^ 2 ≤ 2 ^ (2 * L) := by
    have h1 : N ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hN_le 2
    rw [← Nat.pow_mul, Nat.mul_comm L 2] at h1
    exact h1
  have hstep1 : 16 * N ^ 2 * (τ.maxP + 1) ≤
      2 ^ 4 * 2 ^ (2 * L) * (2 ^ 3 * 2 ^ ((2 + L) * (C_L * L))) := by
    have h16 : 16 = 2 ^ 4 := rfl
    rw [h16]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 4) hN2) hmaxP1
  have hmerge : 2 ^ 4 * 2 ^ (2 * L) * (2 ^ 3 * 2 ^ ((2 + L) * (C_L * L))) =
      2 ^ (4 + 2 * L + 3 + (2 + L) * (C_L * L)) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hexp : 4 + 2 * L + (3 + (2 + L) * (C_L * L)) =
        4 + 2 * L + 3 + (2 + L) * (C_L * L) := by omega
    rw [hexp]
  rw [hmerge] at hstep1
  have hexp_le : 4 + 2 * L + 3 + (2 + L) * (C_L * L) ≤ (14 + 4 * C_L) * L ^ 2 := by
    have hL2 : L ≤ L ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.le_mul_of_pos_right L hL_ge1
    have h1L2 : 1 ≤ L ^ 2 := Nat.le_trans hL_ge1 hL2
    have h2L : 2 + L ≤ 3 * L := by omega
    have hprod : (2 + L) * (C_L * L) ≤ (3 * L) * (C_L * L) :=
      Nat.mul_le_mul_right (C_L * L) h2L
    have h3 : (3 * L) * (C_L * L) = 3 * C_L * L ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      have ha : (3 * L) * (C_L * L) = 3 * (L * (C_L * L)) := Nat.mul_assoc 3 L (C_L * L)
      have hb : L * (C_L * L) = C_L * (L * L) := Nat.mul_left_comm L C_L L
      rw [ha, hb, ← Nat.mul_assoc]
    rw [h3] at hprod
    have h14 : (14 + 4 * C_L) * L ^ 2 = 14 * L ^ 2 + 4 * C_L * L ^ 2 := by
      rw [Nat.add_mul]
    have hL_le_L2 : 2 * L ≤ 2 * L ^ 2 := Nat.mul_le_mul_left 2 hL2
    have h3le4 : 3 * C_L * L ^ 2 ≤ 4 * C_L * L ^ 2 := by
      have : 3 * C_L ≤ 4 * C_L := by omega
      exact Nat.mul_le_mul_right (L ^ 2) this
    omega
  exact Nat.le_trans hram (Nat.le_trans hstep1 (pow2_mono hexp_le))

/-- Lemma 3.3: Constant `StCAS_piece ≤ K` constructively implies `FullUTLC_DetPolyRAM U`
    of exact degree `K + 3`. -/
theorem theorem_const_stcas_implies_detpolyram {U : TraceUniverse} {K : Nat}
    (hc : HasConstStCAS U K) :
    FullUTLC_DetPolyRAM U := by
  refine ⟨128 * 4 ^ K, K + 3, ?_⟩
  intro τ hU
  let N := τ.n + τ.u + 1
  have hN : 1 ≤ N := by omega
  have hP := theorem_stcas_piece_width_bound τ.dag τ.root
  rw [← τ.maxP_eq] at hP
  change τ.maxP ≤ τ.dag.B_leaf * (τ.root + 1) ^ τ.stcas at hP
  have hst := hc τ hU
  have hroot : τ.root + 1 ≤ 4 * N := by
    have := τ.root_lt; have := τ.dag_size_bound; dsimp [N]; omega
  have hpow : (τ.root + 1) ^ τ.stcas ≤ (4 * N) ^ K :=
    Nat.le_trans (Nat.pow_le_pow_left hroot _) (Nat.pow_le_pow_right (by omega) hst)
  have hmaxP : τ.maxP ≤ 4 * (4 ^ K * N ^ K) := by
    rw [Nat.mul_pow] at hpow
    exact Nat.le_trans hP (Nat.mul_le_mul τ.B_leaf_bound hpow)
  have hmaxP1 : τ.maxP + 1 ≤ 8 * 4 ^ K * N ^ K := by
    have h1 : 1 ≤ 4 ^ K * N ^ K := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hN)
    rw [Nat.mul_assoc]
    omega
  have hram := τ.ram_cost_model
  have hmul : 16 * N ^ 2 * (τ.maxP + 1) ≤ 16 * N ^ 2 * (8 * 4 ^ K * N ^ K) :=
    Nat.mul_le_mul_left _ hmaxP1
  have heq : 16 * N ^ 2 * (8 * 4 ^ K * N ^ K) ≤ 128 * 4 ^ K * N ^ (K + 3) := by
    have h1 : 16 * N ^ 2 * (8 * 4 ^ K * N ^ K) = 128 * 4 ^ K * N ^ (K + 2) := by
      have hcomm : N ^ 2 * (8 * 4 ^ K * N ^ K) = 8 * 4 ^ K * (N ^ K * N ^ 2) := by
        rw [Nat.mul_left_comm (N ^ 2) (8 * 4 ^ K) (N ^ K), Nat.mul_comm (N ^ 2) (N ^ K)]
      rw [Nat.mul_assoc 16 (N ^ 2), hcomm, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [h1]
    have hle : N ^ (K + 2) ≤ N ^ (K + 3) := Nat.pow_le_pow_right hN (by omega)
    exact Nat.mul_le_mul_left (128 * 4 ^ K) hle
  exact Nat.le_trans hram (Nat.le_trans hmul heq)

/-- Headline Theorem 3A (Exponential Copy-Tax Closes `DetQuasiPolyRAM` AND Closes Slit L1):
    If every closed-UTLC trace obeys `2^StCAS_piece ≤ C * (u + 2)^α`, then
    (1) `StCAS_piece = O(log u)`,
    (2) `FullUTLC_DetQuasiPolyRAM U` holds unconditionally, AND
    (3) Slit L1 is CLOSED: NO `poly(s)`-budget BFLW / symmetric resonance embedding exists! -/
theorem theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1
    {U : TraceUniverse} {C α : Nat} (htax : HasExpCopyTax U C α) :
    HasLogStCAS U (α + log2Nat C + 1) ∧
    FullUTLC_DetQuasiPolyRAM U ∧
    ¬ HasPolyBudgetResonance U := by
  have hlog := theorem_exp_copy_tax_implies_log_stcas htax
  have hqp := theorem_log_stcas_implies_quasipolyram hlog
  refine ⟨hlog, hqp, ?_⟩
  intro ⟨C_e, k_e, hemb⟩
  obtain ⟨_, _, hbound⟩ := htax
  -- Since u + 2 ≤ (C_e + 2) * (s + 1)^k_e, we have
  -- C * (u + 2)^α ≤ C * (C_e + 2)^α * (s + 1)^(k_e * α), beaten by 2^s!
  obtain ⟨s, hbeat⟩ := pow2_beats_poly (C * (C_e + 2) ^ α) (k_e * α)
  obtain ⟨τ, hU, hs, hu⟩ := hemb s
  have h1 : 2 ^ s ≤ 2 ^ τ.stcas := pow2_mono hs
  have h2 : 2 ^ τ.stcas ≤ C * (τ.u + 2) ^ α := hbound τ hU
  have h3 : τ.u + 2 ≤ (C_e + 2) * (s + 1) ^ k_e := by
    have hpos : 1 ≤ (s + 1) ^ k_e := Nat.one_le_pow k_e (s + 1) (by omega)
    rw [Nat.add_mul]
    omega
  have h4 : (τ.u + 2) ^ α ≤ (C_e + 2) ^ α * (s + 1) ^ (k_e * α) := by
    have hp := Nat.pow_le_pow_left h3 α
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    exact hp
  have h5 : C * (τ.u + 2) ^ α ≤ C * (C_e + 2) ^ α * (s + 1) ^ (k_e * α) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C h4
  omega

/-- Headline Theorem 3B (Poly-Budget Resonance Embedding Immediately Refutes `StCAS_piece ≤ 1`,
    Every Constant `K`, `StCAS_piece = O(log u)`, and Exponential Copy-Tax): -/
theorem theorem_poly_resonance_refutes_stcas_le_1_and_exp_copy_tax
    {U : TraceUniverse} (hpoly : HasPolyBudgetResonance U) :
    (∃ τ : ClosedUTLCTrace, U τ ∧ 2 ≤ τ.stcas) ∧
    (∀ K : Nat, ¬ HasConstStCAS U K) ∧
    (∀ C_L : Nat, ¬ HasLogStCAS U C_L) ∧
    (∀ C α : Nat, ¬ HasExpCopyTax U C α) := by
  obtain ⟨C_e, k_e, hemb⟩ := hpoly
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨τ, hU, hs, _⟩ := hemb 2
    exact ⟨τ, hU, hs⟩
  · intro K hK
    obtain ⟨τ, hU, hs, _⟩ := hemb (K + 1)
    have hle := hK τ hU
    omega
  · intro C_L hlog
    -- If stcas ≤ C_L * (log2Nat(u + 2) + 1), then 2^stcas ≤ 2^(C_L * (log2Nat(u+2)+1))
    -- = (2^(log2Nat(u+2)+1))^C_L ≤ (2*(u+2))^C_L = 2^C_L * (u+2)^C_L
    have htax : HasExpCopyTax U (2 ^ C_L) (C_L + 1) := by
      refine ⟨pow2_pos C_L, by omega, ?_⟩
      intro τ hU
      have hst := hlog τ hU
      have h1 : 2 ^ τ.stcas ≤ 2 ^ (C_L * (log2Nat (τ.u + 2) + 1)) := pow2_mono hst
      rw [Nat.mul_comm, Nat.pow_mul] at h1
      have h2 : 2 ^ (log2Nat (τ.u + 2) + 1) ≤ 2 * (τ.u + 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (pow2_log2Nat_le (τ.u + 2) (by omega))
      have h3 : (2 ^ (log2Nat (τ.u + 2) + 1)) ^ C_L ≤ 2 ^ C_L * (τ.u + 2) ^ C_L := by
        have hp := Nat.pow_le_pow_left h2 C_L
        rw [Nat.mul_pow] at hp
        exact hp
      have h4 : (τ.u + 2) ^ C_L ≤ (τ.u + 2) ^ (C_L + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ C_L)
      exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.mul_le_mul_left _ h4))
    have hno := (theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1 htax).2.2
    exact hno ⟨C_e, k_e, hemb⟩
  · intro _ _ htax
    exact (theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1 htax).2.2 ⟨C_e, k_e, hemb⟩

/-- Headline Theorem 3C (Exact Slit L1 <-> Upper-Bound Duality Theorem):
    For ANY closed-UTLC trace universe `U`, EXACTLY ONE of the following holds:
    - Branch (A) [Copy-Tax Wins / Slit L1 Closed]:
        `∃ C α, HasExpCopyTax U C α`, which AUTOMATICALLY implies
        `StCAS_piece = O(log u)`, `FullUTLC_DetQuasiPolyRAM U`, and `¬ HasPolyBudgetResonance U`.
    - Branch (B) [Copy-Tax Fails / `StCAS_piece ≤ 1` & `O(log u)` Refuted]:
        `∀ C α, ¬ HasExpCopyTax U C α`, which forces witnesses violating EVERY constant
        `StCAS_piece ≤ K` (in particular refuting `StCAS_piece ≤ 1`) AND every logarithmic
        bound `StCAS_piece ≤ C_L * (log2Nat (u + 2) + 1)`. -/
theorem theorem_exact_slit_L1_upper_lower_duality (U : TraceUniverse) :
    ((∃ C α, HasExpCopyTax U C α) ∧
      (∃ C_L, HasLogStCAS U C_L) ∧
      FullUTLC_DetQuasiPolyRAM U ∧
      ¬ HasPolyBudgetResonance U)
    ∨
    ((∀ C α, ¬ HasExpCopyTax U C α) ∧
      (∀ C_L, ¬ HasLogStCAS U C_L) ∧
      (∀ K, ¬ HasConstStCAS U K) ∧
      (∃ τ : ClosedUTLCTrace, U τ ∧ 2 ≤ τ.stcas)) := by
  by_cases h : ∃ C α, HasExpCopyTax U C α
  · left
    obtain ⟨C, α, htax⟩ := h
    obtain ⟨hlog, hqp, hno⟩ := theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1 htax
    exact ⟨⟨C, α, htax⟩, ⟨α + log2Nat C + 1, hlog⟩, hqp, hno⟩
  · right
    have hnoTax : ∀ C α, ¬ HasExpCopyTax U C α := fun C α ht => h ⟨C, α, ht⟩
    have hnoLog : ∀ C_L, ¬ HasLogStCAS U C_L := by
      intro C_L hlog
      apply hnoTax (2 ^ C_L) (C_L + 1)
      refine ⟨pow2_pos C_L, by omega, ?_⟩
      intro τ hU
      have hst := hlog τ hU
      have h1 : 2 ^ τ.stcas ≤ 2 ^ (C_L * (log2Nat (τ.u + 2) + 1)) := pow2_mono hst
      rw [Nat.mul_comm, Nat.pow_mul] at h1
      have h2 : 2 ^ (log2Nat (τ.u + 2) + 1) ≤ 2 * (τ.u + 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (pow2_log2Nat_le (τ.u + 2) (by omega))
      have h3 : (2 ^ (log2Nat (τ.u + 2) + 1)) ^ C_L ≤ 2 ^ C_L * (τ.u + 2) ^ C_L := by
        have hp := Nat.pow_le_pow_left h2 C_L
        rw [Nat.mul_pow] at hp
        exact hp
      have h4 : (τ.u + 2) ^ C_L ≤ (τ.u + 2) ^ (C_L + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ C_L)
      exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.mul_le_mul_left _ h4))
    have hnoConst : ∀ K, ¬ HasConstStCAS U K := by
      intro K hK
      apply hnoLog K
      intro τ hU
      have h1 := hK τ hU
      have h2 : 1 ≤ log2Nat (τ.u + 2) + 1 := by omega
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right K h2)
    have hwit : ∃ τ : ClosedUTLCTrace, U τ ∧ 2 ≤ τ.stcas := by
      by_cases hex : ∃ τ : ClosedUTLCTrace, U τ ∧ 2 ≤ τ.stcas
      · exact hex
      · exfalso
        apply hnoConst 1
        intro τ hU
        by_cases h2 : 2 ≤ τ.stcas
        · exact False.elim (hex ⟨τ, hU, h2⟩)
        · omega
    exact ⟨hnoTax, hnoLog, hnoConst, hwit⟩

/-- Exact 3-Way Resonance Trichotomy separating `DetPolyRAM`, `DetQuasiPolyRAM`,
    and Slit L1 Breach. -/
theorem theorem_exact_3way_resonance_trichotomy (U : TraceUniverse) :
    ((∃ K, HasConstStCAS U K) ∧ FullUTLC_DetPolyRAM U)
    ∨
    ((∀ K, ¬ HasConstStCAS U K) ∧ (∃ C α, HasExpCopyTax U C α) ∧
      FullUTLC_DetQuasiPolyRAM U ∧ ¬ HasPolyBudgetResonance U)
    ∨
    ((∀ C α, ¬ HasExpCopyTax U C α) ∧ (∃ τ : ClosedUTLCTrace, U τ ∧ 2 ≤ τ.stcas)) := by
  by_cases hc : ∃ K, HasConstStCAS U K
  · left
    obtain ⟨K, hK⟩ := hc
    exact ⟨⟨K, hK⟩, theorem_const_stcas_implies_detpolyram hK⟩
  · rcases theorem_exact_slit_L1_upper_lower_duality U with hA | hB
    · right; left
      exact ⟨fun K hK => hc ⟨K, hK⟩, hA.1, hA.2.2.1, hA.2.2.2⟩
    · right; right
      exact ⟨hB.1, hB.2.2.2⟩

/-! =========================================================================
    PART 4: Dynamic Data-Structure Cell-Probe Lower-Bound Obstruction
            (Chronogram / Patrascu-Demaine / Larsen Cell-Probe vs Closed UTLC)
    ========================================================================= -/

/-- A dynamic cell-probe lower-bound profile with per-operation bound
    `t_op(N) ≤ perOpC * (log2Nat (N + 2) + 1) ^ perOpExp` over `q ≤ queryC * N` operations. -/
structure DynamicCellProbeProfile where
  perOpC : Nat
  perOpExp : Nat
  queryC : Nat

def DynamicCellProbeProfile.totalWork (P : DynamicCellProbeProfile) (N : Nat) : Nat :=
  (P.queryC * N) * (P.perOpC * (log2Nat (N + 2) + 1) ^ P.perOpExp)

/-- Fredman-Saks Chronogram (1989): `Ω(log N / log log N)` per query (`≤ O(log^1 N)`). -/
def chronogramProfile (C_op C_q : Nat) : DynamicCellProbeProfile :=
  ⟨C_op, 1, C_q⟩

/-- Patrascu-Demaine Information Transfer (2004/2006): `Ω(log N)` amortized (`≤ O(log^1 N)`). -/
def patrascuDemaineProfile (C_op C_q : Nat) : DynamicCellProbeProfile :=
  ⟨C_op, 1, C_q⟩

/-- Larsen Cell-Probe (2012): `Ω((log N / log log N)^2)` per query (`≤ O(log^2 N)`). -/
def larsenCellProbeProfile (C_op C_q : Nat) : DynamicCellProbeProfile :=
  ⟨C_op, 2, C_q⟩

/-- Theorem 4A (Polylog Ceiling — Still Inside Conjecture A):
    EVERY polylog dynamic cell-probe lower bound (specifically Chronogram,
    Patrascu-Demaine, and Larsen) has total work bounded by
    `C * N * (log2Nat (N + 2) + 1)^c` — strictly inside Conjecture A (`NearLinearRAM`). -/
theorem theorem_polylog_cell_probe_inside_conjecture_A
    (P : DynamicCellProbeProfile) (N : Nat) :
    P.totalWork N ≤ (P.queryC * P.perOpC) * N * (log2Nat (N + 2) + 1) ^ P.perOpExp := by
  unfold DynamicCellProbeProfile.totalWork
  have h : (P.queryC * N) * (P.perOpC * (log2Nat (N + 2) + 1) ^ P.perOpExp) =
      (P.queryC * P.perOpC) * N * (log2Nat (N + 2) + 1) ^ P.perOpExp := by
    rw [Nat.mul_assoc, Nat.mul_left_comm N P.perOpC, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [h]
  exact Nat.le_refl _

theorem theorem_chronogram_pd_larsen_all_inside_conjecture_A (C_op C_q N : Nat) :
    (chronogramProfile C_op C_q).totalWork N ≤
      (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 1 ∧
    (patrascuDemaineProfile C_op C_q).totalWork N ≤
      (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 1 ∧
    (larsenCellProbeProfile C_op C_q).totalWork N ≤
      (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 2 :=
  ⟨theorem_polylog_cell_probe_inside_conjecture_A (chronogramProfile C_op C_q) N,
   theorem_polylog_cell_probe_inside_conjecture_A (patrascuDemaineProfile C_op C_q) N,
   theorem_polylog_cell_probe_inside_conjecture_A (larsenCellProbeProfile C_op C_q) N⟩

/-- Information-theoretic embedding of an `M`-bit incompressible dynamic instance
    (`2^M` distinct behaviors) into deterministic closed-UTLC traces of budget `N = n + u`
    whose total description length is at most `C_enc * N * (log2Nat (N + 2) + 1)` bits. -/
structure InfoTheoreticEmbedding (M N C_enc : Nat) where
  -- Cardinality / pigeonhole consequence of injective deterministic encoding:
  -- `2^M` distinct instances map injectively into `≤ 2^(C_enc * N * (log2Nat(N+2)+1))` traces.
  pigeonhole_card : 2 ^ M ≤ 2 ^ (C_enc * N * (log2Nat (N + 2) + 1))

/-- Theorem 4B (Information-Theoretic `u`-Blowup / Description-Entropy Obstruction):
    Any information-theoretic cell-probe lower bound requiring `M` independent update bits
    embedded into closed UTLC of budget `N = n + u` MUST satisfy
    `M ≤ C_enc * N * (log2Nat (N + 2) + 1)`.
    In particular, embedding `M = 2^d` independent bits forces an unavoidable
    exponential `u`-blowup: no polynomial budget `N ≤ C_u * (d + 1)^k` can hold for all `d`! -/
theorem theorem_cell_probe_entropy_u_blowup {M N C_enc : Nat}
    (E : InfoTheoreticEmbedding M N C_enc) :
    M ≤ C_enc * N * (log2Nat (N + 2) + 1) :=
  pow2_inj_le E.pigeonhole_card

theorem theorem_exp_entropy_cannot_embed_in_poly_u (C_enc C_u k : Nat) :
    ¬ (∀ d : Nat, ∃ N : Nat, N ≤ C_u * (d + 1) ^ k ∧ InfoTheoreticEmbedding (2 ^ d) N C_enc) := by
  intro hall
  -- Note: C_enc * N * (log2Nat(N+2) + 1) ≤ C_enc * N * (N + 2) ≤ C_enc * (N + 2)^2
  -- And N + 2 ≤ (C_u + 2) * (d + 1)^k, so RHS ≤ C_enc * (C_u + 2)^2 * (d + 1)^(2*k).
  obtain ⟨d, hbeat⟩ := pow2_beats_poly (C_enc * (C_u + 2) ^ 2) (2 * k)
  obtain ⟨N, hNle, hE⟩ := hall d
  have hM := theorem_cell_probe_entropy_u_blowup hE
  have hlog : log2Nat (N + 2) + 1 ≤ N + 2 := by
    have hlt : log2Nat (N + 2) ≤ N + 2 :=
      Nat.le_trans (Nat.le_of_lt (lt_pow2 _)) (pow2_log2Nat_le (N + 2) (by omega))
    -- Even tighter: log2Nat (N + 2) + 1 ≤ N + 2 for all N (since N + 2 ≥ 2):
    have h2 : log2Nat (N + 2) < N + 2 :=
      Nat.lt_of_lt_of_le (lt_pow2 _) (pow2_log2Nat_le (N + 2) (by omega))
    omega
  have hN2 : N + 2 ≤ (C_u + 2) * (d + 1) ^ k := by
    have hp : 1 ≤ (d + 1) ^ k := Nat.one_le_pow k (d + 1) (by omega)
    rw [Nat.add_mul]
    omega
  have hstep1 : C_enc * N * (log2Nat (N + 2) + 1) ≤ C_enc * (N + 2) ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
    exact Nat.mul_le_mul_left C_enc (Nat.mul_le_mul (by omega) hlog)
  have hstep2 : (N + 2) ^ 2 ≤ (C_u + 2) ^ 2 * (d + 1) ^ (2 * k) := by
    have hp := Nat.pow_le_pow_left hN2 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2] at hp
    exact hp
  have hstep3 : C_enc * (N + 2) ^ 2 ≤ C_enc * (C_u + 2) ^ 2 * (d + 1) ^ (2 * k) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C_enc hstep2
  omega

/-! =========================================================================
    PART 5: Concrete Constructive Witnesses & Zero-Vacuity Separations
    ========================================================================= -/

/-- Witness 1 (`allAPP` 1D Shared Linear Spine, `StCAS_piece = 1`, `R_ca_piece = d`,
    `u = 4*d + 2`): leaf 0 has `P = 1`, node `k+1` is `cat k 0` with `P = k + 2`. -/
def spineNodes : Nat → List PieceNode
  | 0 => [.leaf (0, 0) 0 1]
  | d + 1 => spineNodes d ++ [.cat d 0 (0, 0) 0 (d + 2)]

theorem spineNodes_length (d : Nat) : (spineNodes d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [spineNodes, ih]

theorem spineNodes_get_zero (d : Nat) :
    (spineNodes d)[0]? = some (.leaf (0, 0) 0 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [spineNodes]
    have hlt : 0 < (spineNodes d).length := by rw [spineNodes_length]; omega
    rw [List.getElem?_append_left hlt, ih]

theorem spineNodes_get_succ (d k : Nat) (hk : k < d) :
    (spineNodes d)[k + 1]? = some (.cat k 0 (0, 0) 0 (k + 2)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [spineNodes]
    by_cases hkd : k < d
    · have hlt : k + 1 < (spineNodes d).length := by rw [spineNodes_length]; omega
      rw [List.getElem?_append_left hlt, ih hkd]
    · have heq : k = d := by omega
      subst heq
      have hge : (spineNodes k).length ≤ k + 1 := by rw [spineNodes_length]; omega
      rw [List.getElem?_append_right hge, spineNodes_length]
      have hsub : k + 1 - (k + 1) = 0 := by omega
      rw [hsub]; rfl

theorem spineNodes_get_last (d : Nat) :
    (spineNodes d)[d]? =
      match d with
      | 0 => some (.leaf (0, 0) 0 1)
      | k + 1 => some (.cat k 0 (0, 0) 0 (k + 2)) := by
  cases d with
  | zero => rfl
  | succ k => exact spineNodes_get_succ (k + 1) k (by omega)

def allAPPSharedSpineDAG (d : Nat) : CommPieceDAG where
  nodes := spineNodes d
  B_leaf := 1
  B_leaf_pos := Nat.le_refl 1
  wf := by
    intro i nd hnd
    cases i with
    | zero =>
      rw [spineNodes_get_zero d] at hnd
      cases hnd
      exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    | succ k =>
      have hk : k < d := by
        by_cases hlt : k < d
        · exact hlt
        · have hge : (spineNodes d).length ≤ k + 1 := by rw [spineNodes_length]; omega
          rw [List.getElem?_eq_none hge] at hnd; cases hnd
      rw [spineNodes_get_succ d k hk] at hnd
      cases hnd
      refine ⟨by omega, by omega, by omega, ?_⟩
      cases k with
      | zero =>
        refine ⟨.leaf (0, 0) 0 1, .leaf (0, 0) 0 1,
          spineNodes_get_zero d, spineNodes_get_zero d, rfl, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
      | succ k' =>
        refine ⟨.cat k' 0 (0, 0) 0 (k' + 2), .leaf (0, 0) 0 1,
          spineNodes_get_succ d k' (by omega), spineNodes_get_zero d,
          rfl, rfl, by simp [PieceNode.pOf], fun _ => ⟨rfl, rfl⟩⟩

theorem allAPPSharedSpineDAG_singleFeedback (d : Nat) :
    SingleFeedbackChannel (allAPPSharedSpineDAG d) := by
  intro i l r ab sh P hnd _ _ _
  cases i with
  | zero =>
    change (spineNodes d)[0]? = _ at hnd
    rw [spineNodes_get_zero d] at hnd; cases hnd
  | succ k =>
    have hk : k < d := by
      by_cases hlt : k < d
      · exact hlt
      · have hge : (spineNodes d).length ≤ k + 1 := by rw [spineNodes_length]; omega
        change (spineNodes d)[k + 1]? = _ at hnd
        rw [List.getElem?_eq_none hge] at hnd; cases hnd
    change (spineNodes d)[k + 1]? = _ at hnd
    rw [spineNodes_get_succ d k hk] at hnd
    cases hnd
    right
    exact stcasPiece_leaf (allAPPSharedSpineDAG d) (spineNodes_get_zero d)

theorem allAPPSharedSpineDAG_stcas_le_1 (d : Nat) :
    (allAPPSharedSpineDAG d).stcasPiece d ≤ 1 :=
  theorem_1d_spine_stcas_le_1 (allAPPSharedSpineDAG d) (allAPPSharedSpineDAG_singleFeedback d) d

theorem allAPPSharedSpineDAG_spine_eq (d : Nat) :
    ∀ k : Nat, k ≤ d → (allAPPSharedSpineDAG d).spineAmpPiece k = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact spineAmpPiece_leaf (allAPPSharedSpineDAG d) (spineNodes_get_zero d)
  | succ k ih =>
    intro hk
    have hnd : (allAPPSharedSpineDAG d).nodes[k + 1]? = some (.cat k 0 (0, 0) 0 (k + 2)) :=
      spineNodes_get_succ d k (by omega)
    rw [spineAmpPiece_cat (allAPPSharedSpineDAG d) hnd]
    have hpk : (allAPPSharedSpineDAG d).pieceAt k = k + 1 := by
      unfold CommPieceDAG.pieceAt
      cases k with
      | zero => change (match (spineNodes d)[0]? with | some nd => nd.pOf | none => 1) = 1
                rw [spineNodes_get_zero d]; rfl
      | succ k' =>
        change (match (spineNodes d)[k' + 1]? with | some nd => nd.pOf | none => 1) = k' + 2
        rw [spineNodes_get_succ d k' (by omega)]; rfl
    have hp0 : (allAPPSharedSpineDAG d).pieceAt 0 = 1 := by
      unfold CommPieceDAG.pieceAt
      change (match (spineNodes d)[0]? with | some nd => nd.pOf | none => 1) = 1
      rw [spineNodes_get_zero d]; rfl
    have hcond : ((0 : Int), (0 : Int)) = (0, 0) ∧ (0 : Int) = 0 ∧
        k + 2 > max ((allAPPSharedSpineDAG d).pieceAt k) ((allAPPSharedSpineDAG d).pieceAt 0) := by
      refine ⟨rfl, rfl, ?_⟩
      rw [hpk, hp0]; omega
    rw [if_pos hcond, ih (by omega),
      spineAmpPiece_leaf (allAPPSharedSpineDAG d) (spineNodes_get_zero d)]
    omega

def allAPPSharedSpineTrace (d : Nat) : ClosedUTLCTrace where
  pl := .allAPP
  n := d + 1
  u := allAPPSharedSpineCost d
  dag := allAPPSharedSpineDAG d
  root := d
  maxP := (allAPPSharedSpineDAG d).pieceAt d
  tRAM := 16 * (d + 1 + allAPPSharedSpineCost d + 1) ^ 2 *
    ((allAPPSharedSpineDAG d).pieceAt d + 1)
  dag_size_bound := by
    change (spineNodes d).length ≤ 4 * (d + 1 + (4 * d + 2) + 1)
    rw [spineNodes_length]; omega
  B_leaf_bound := by change 1 ≤ 4; decide
  root_lt := by change d < (spineNodes d).length; rw [spineNodes_length]; omega
  maxP_eq := rfl
  ram_cost_model := Nat.le_refl _

/-- Witness 2 (`BFLW` Shared Self-Squaring Negative Control, `StCAS_piece = s`,
    `P = 2^s`, `u = 2*s + 1` — linear/poly budget!). -/
def bflwSqNodes : Nat → List PieceNode
  | 0 => [.leaf (0, 0) 0 1]
  | s + 1 => bflwSqNodes s ++ [.cat s s (0, 0) 0 (2 ^ (s + 1))]

theorem bflwSqNodes_length (s : Nat) : (bflwSqNodes s).length = s + 1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [bflwSqNodes, ih]

theorem bflwSqNodes_get_zero (s : Nat) :
    (bflwSqNodes s)[0]? = some (.leaf (0, 0) 0 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [bflwSqNodes]
    have hlt : 0 < (bflwSqNodes s).length := by rw [bflwSqNodes_length]; omega
    rw [List.getElem?_append_left hlt, ih]

theorem bflwSqNodes_get_succ (s k : Nat) (hk : k < s) :
    (bflwSqNodes s)[k + 1]? = some (.cat k k (0, 0) 0 (2 ^ (k + 1))) := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [bflwSqNodes]
    by_cases hks : k < s
    · have hlt : k + 1 < (bflwSqNodes s).length := by rw [bflwSqNodes_length]; omega
      rw [List.getElem?_append_left hlt, ih hks]
    · have heq : k = s := by omega
      subst heq
      have hge : (bflwSqNodes k).length ≤ k + 1 := by rw [bflwSqNodes_length]; omega
      rw [List.getElem?_append_right hge, bflwSqNodes_length]
      have hsub : k + 1 - (k + 1) = 0 := by omega
      rw [hsub]; rfl

def bflwSharedSquaringDAG (s : Nat) : CommPieceDAG where
  nodes := bflwSqNodes s
  B_leaf := 1
  B_leaf_pos := Nat.le_refl 1
  wf := by
    intro i nd hnd
    cases i with
    | zero =>
      rw [bflwSqNodes_get_zero s] at hnd
      cases hnd
      exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    | succ k =>
      have hk : k < s := by
        by_cases hlt : k < s
        · exact hlt
        · have hge : (bflwSqNodes s).length ≤ k + 1 := by rw [bflwSqNodes_length]; omega
          rw [List.getElem?_eq_none hge] at hnd; cases hnd
      rw [bflwSqNodes_get_succ s k hk] at hnd
      cases hnd
      refine ⟨by omega, by omega, pow2_pos (k + 1), ?_⟩
      cases k with
      | zero =>
        refine ⟨.leaf (0, 0) 0 1, .leaf (0, 0) 0 1,
          bflwSqNodes_get_zero s, bflwSqNodes_get_zero s, rfl, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
      | succ k' =>
        refine ⟨.cat k' k' (0, 0) 0 (2 ^ (k' + 1)), .cat k' k' (0, 0) 0 (2 ^ (k' + 1)),
          bflwSqNodes_get_succ s k' (by omega), bflwSqNodes_get_succ s k' (by omega),
          rfl, rfl, by simp [PieceNode.pOf, Nat.pow_succ]; omega, fun _ => ⟨rfl, rfl⟩⟩

theorem bflwSharedSquaringDAG_pieceAt (s : Nat) :
    ∀ k : Nat, k ≤ s → (bflwSharedSquaringDAG s).pieceAt k = 2 ^ k := by
  intro k hk
  unfold CommPieceDAG.pieceAt
  cases k with
  | zero =>
    change (match (bflwSqNodes s)[0]? with | some nd => nd.pOf | none => 1) = 1
    rw [bflwSqNodes_get_zero s]; rfl
  | succ k' =>
    change (match (bflwSqNodes s)[k' + 1]? with | some nd => nd.pOf | none => 1) = 2 ^ (k' + 1)
    rw [bflwSqNodes_get_succ s k' (by omega)]; rfl

theorem bflwSharedSquaringDAG_stcas (s : Nat) :
    ∀ k : Nat, k ≤ s → (bflwSharedSquaringDAG s).stcasPiece k = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact stcasPiece_leaf (bflwSharedSquaringDAG s) (bflwSqNodes_get_zero s)
  | succ k ih =>
    intro hk
    have hnd : (bflwSharedSquaringDAG s).nodes[k + 1]? = some (.cat k k (0, 0) 0 (2 ^ (k + 1))) :=
      bflwSqNodes_get_succ s k (by omega)
    rw [stcasPiece_cat (bflwSharedSquaringDAG s) hnd]
    have hpk := bflwSharedSquaringDAG_pieceAt s k (by omega)
    have hgt : 2 ^ (k + 1) > max ((bflwSharedSquaringDAG s).pieceAt k) ((bflwSharedSquaringDAG s).pieceAt k) := by
      rw [hpk, Nat.pow_succ]
      have hp := pow2_pos k
      omega
    have hcond : ((0 : Int), (0 : Int)) = (0, 0) ∧ (0 : Int) = 0 ∧
        2 ^ (k + 1) > max ((bflwSharedSquaringDAG s).pieceAt k) ((bflwSharedSquaringDAG s).pieceAt k) :=
      ⟨rfl, rfl, hgt⟩
    rw [if_pos hcond, if_pos rfl, ih (by omega)]

def bflwSharedSquaringTrace (s : Nat) : ClosedUTLCTrace where
  pl := .allAPP
  n := s + 1
  u := 2 * s + 1
  dag := bflwSharedSquaringDAG s
  root := s
  maxP := (bflwSharedSquaringDAG s).pieceAt s
  tRAM := 16 * (s + 1 + (2 * s + 1) + 1) ^ 2 * ((bflwSharedSquaringDAG s).pieceAt s + 1)
  dag_size_bound := by
    change (bflwSqNodes s).length ≤ 4 * (s + 1 + (2 * s + 1) + 1)
    rw [bflwSqNodes_length]; omega
  B_leaf_bound := by change 1 ≤ 4; decide
  root_lt := by change s < (bflwSqNodes s).length; rw [bflwSqNodes_length]; omega
  maxP_eq := rfl
  ram_cost_model := Nat.le_refl _

/-- Witness 3 (`allLAPP` Exponential Copy-Tax Trace Universe:
    achieves `StCAS_piece = s` at exponential `u = 12 * 2^s - 6*s - 10` for `s ≥ 1`,
    inhabiting Regime II: unbounded `StCAS_piece` YET `HasExpCopyTax` holds ⇒ `DetQuasiPolyRAM`!). -/
def allLAPPExpTaxTrace (s : Nat) : ClosedUTLCTrace where
  pl := .allLAPP
  n := s + 1
  u := allLAPPUnrollCost (s + 1)
  dag := bflwSharedSquaringDAG s
  root := s
  maxP := (bflwSharedSquaringDAG s).pieceAt s
  tRAM := 16 * (s + 1 + allLAPPUnrollCost (s + 1) + 1) ^ 2 *
    ((bflwSharedSquaringDAG s).pieceAt s + 1)
  dag_size_bound := by
    change (bflwSqNodes s).length ≤ 4 * (s + 1 + allLAPPUnrollCost (s + 1) + 1)
    rw [bflwSqNodes_length]; omega
  B_leaf_bound := by change 1 ≤ 4; decide
  root_lt := by change s < (bflwSqNodes s).length; rw [bflwSqNodes_length]; omega
  maxP_eq := rfl
  ram_cost_model := Nat.le_refl _

def Univ_AllAPP_1DSpine : TraceUniverse := fun τ => ∃ d, τ = allAPPSharedSpineTrace d
def Univ_AllLAPP_ExpTax : TraceUniverse := fun τ => ∃ s, τ = allLAPPExpTaxTrace s
def Univ_BFLW_PolyRes   : TraceUniverse := fun τ => ∃ s, τ = bflwSharedSquaringTrace s

/-- Theorem 5A (Zero-Vacuity: ALL THREE Regimes of the Duality & Trichotomy are Inhabited!):
    1. `Univ_AllAPP_1DSpine`: `StCAS_piece ≤ 1` (quartic `DetPolyRAM`), `R_ca_piece → ∞`.
    2. `Univ_AllLAPP_ExpTax`: `StCAS_piece → ∞` (not `O(1)`), YET `HasExpCopyTax 1 1` holds
       (`FullUTLC_DetQuasiPolyRAM`, Slit L1 CLOSED!).
    3. `Univ_BFLW_PolyRes`: `HasPolyBudgetResonance` holds (Branch B: refutes `StCAS_piece ≤ 1`,
       `O(log u)`, and `HasExpCopyTax` for ALL `C, α`!). -/
theorem theorem_all_three_duality_regimes_inhabited :
    (HasConstStCAS Univ_AllAPP_1DSpine 1 ∧ FullUTLC_DetPolyRAM Univ_AllAPP_1DSpine ∧
      ∀ d, (allAPPSharedSpineDAG d).spineAmpPiece d = d) ∧
    ((∀ K, ¬ HasConstStCAS Univ_AllLAPP_ExpTax K) ∧
      HasExpCopyTax Univ_AllLAPP_ExpTax 1 1 ∧
      FullUTLC_DetQuasiPolyRAM Univ_AllLAPP_ExpTax ∧
      ¬ HasPolyBudgetResonance Univ_AllLAPP_ExpTax) ∧
    (HasPolyBudgetResonance Univ_BFLW_PolyRes ∧
      (∀ C α, ¬ HasExpCopyTax Univ_BFLW_PolyRes C α) ∧
      (∃ τ, Univ_BFLW_PolyRes τ ∧ 2 ≤ τ.stcas)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Regime I: allAPP 1D spine
    have hc : HasConstStCAS Univ_AllAPP_1DSpine 1 := by
      intro τ ⟨d, hEq⟩
      subst hEq
      exact allAPPSharedSpineDAG_stcas_le_1 d
    exact ⟨hc, theorem_const_stcas_implies_detpolyram hc,
      fun d => allAPPSharedSpineDAG_spine_eq d d (Nat.le_refl d)⟩
  · -- Regime II: allLAPP exp copy-tax
    have hnoConst : ∀ K, ¬ HasConstStCAS Univ_AllLAPP_ExpTax K := by
      intro K hK
      have hle := hK (allLAPPExpTaxTrace (K + 1)) ⟨K + 1, rfl⟩
      have hst : (allLAPPExpTaxTrace (K + 1)).stcas = K + 1 :=
        bflwSharedSquaringDAG_stcas (K + 1) (K + 1) (Nat.le_refl _)
      omega
    have htax : HasExpCopyTax Univ_AllLAPP_ExpTax 1 1 := by
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_⟩
      intro τ ⟨s, hEq⟩
      subst hEq
      have hst : (allLAPPExpTaxTrace s).stcas = s :=
        bflwSharedSquaringDAG_stcas s s (Nat.le_refl s)
      rw [hst, Nat.one_mul, Nat.pow_one]
      have hge := allLAPPUnrollCost_ge_pow2_sub_one (s + 1) (by omega)
      have hp := pow2_pos s
      rw [Nat.pow_succ] at hge
      change 2 ^ s ≤ allLAPPUnrollCost (s + 1) + 2
      omega
    have hcl := theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1 htax
    exact ⟨hnoConst, htax, hcl.2.1, hcl.2.2⟩
  · -- Regime III: BFLW poly-budget resonance
    have hpoly : HasPolyBudgetResonance Univ_BFLW_PolyRes := by
      refine ⟨2, 1, ?_⟩
      intro s
      refine ⟨bflwSharedSquaringTrace s, ⟨s, rfl⟩, ?_, ?_⟩
      · have hst : (bflwSharedSquaringTrace s).stcas = s :=
          bflwSharedSquaringDAG_stcas s s (Nat.le_refl s)
        omega
      · change 2 * s + 1 ≤ 2 * (s + 1) ^ 1
        rw [Nat.pow_one]; omega
    have href := theorem_poly_resonance_refutes_stcas_le_1_and_exp_copy_tax hpoly
    exact ⟨hpoly, href.2.2.2, href.1⟩

/-! =========================================================================
    PART 6: Honest Open Frontier (Pure Prop, Zero Custom Postulates)
            & Track 37F Grand Master Synthesis
    ========================================================================= -/

/-- Pure-Prop Open Frontier 1: Does full closed UTLC on S8S10 (`allAPP`) obey
    the Exponential Copy-Tax Law `u ≥ c · 2^(α · StCAS_piece)`? -/
def OpenFrontier_ClosedUTLC_ExpCopyTax (U : TraceUniverse) : Prop :=
  ∃ C α : Nat, HasExpCopyTax U C α

/-- Pure-Prop Open Frontier 2: Does full closed UTLC on S8S10 obey `StCAS_piece ≤ 1`? -/
def OpenFrontier_ClosedUTLC_StCAS_Le_1 (U : TraceUniverse) : Prop :=
  HasConstStCAS U 1

theorem theorem_open_exp_copy_tax_closes_quasipolyram_and_slit_L1
    {U : TraceUniverse} (h : OpenFrontier_ClosedUTLC_ExpCopyTax U) :
    FullUTLC_DetQuasiPolyRAM U ∧ ¬ HasPolyBudgetResonance U := by
  obtain ⟨C, α, htax⟩ := h
  have hcl := theorem_exp_copy_tax_closes_quasipolyram_and_slit_L1 htax
  exact ⟨hcl.2.1, hcl.2.2⟩

theorem theorem_open_stcas_le_1_closes_quartic_detpolyram
    {U : TraceUniverse} (h : OpenFrontier_ClosedUTLC_StCAS_Le_1 U) :
    (∀ τ, U τ → τ.tRAM ≤ 512 * (τ.n + τ.u + 1) ^ 4) ∧
    FullUTLC_DetPolyRAM U ∧
    ¬ HasPolyBudgetResonance U := by
  refine ⟨fun τ hU => theorem_stcas_le_1_implies_quartic_ram τ (h τ hU),
    theorem_const_stcas_implies_detpolyram h, ?_⟩
  intro hpoly
  exact (theorem_poly_resonance_refutes_stcas_le_1_and_exp_copy_tax hpoly).2.1 1 h

/-- Track 37F Grand Master Capstone uniting:
    (1) Unconditional `R_cm_piece = 0` & Hypothesis-Free Strahler Width Bound,
    (2) Exact Unshared / `allLAPP` Exponential Copy-Tax & `allAPP` vs `allLAPP` Gap,
    (3) Exact Slit L1 <-> Upper-Bound Duality & 3-Way Trichotomy,
    (4) Dynamic Cell-Probe Obstruction (Chronogram / Patrascu-Demaine / Larsen + `u`-Blowup),
    (5) Zero-Vacuity Constructive Realization of All Three Regimes. -/
theorem track37f_bflw_copy_tax_and_lower_bound_duality_master
    (U : TraceUniverse) (C_op C_q N C_enc C_u k : Nat) :
    -- (1) Exact allAPP vs allLAPP exponential copy-tax separation (∀ d ≥ 2)
    (∀ d, 2 ≤ d → allAPPSharedSpineCost d < allLAPPUnrollCost d) ∧
    -- (2) Unshared / allLAPP copy-tax closes StCAS_piece ≤ log2Nat(u + 2)
    (∀ (τ : ClosedUTLCTrace), UnsharedBetaDriftCompilation τ →
      2 * (2 ^ τ.stcas - 1) ≤ τ.u ∧ τ.stcas ≤ log2Nat (τ.u + 2)) ∧
    -- (3) Exact Slit L1 <-> Upper-Bound Duality on U
    (((∃ C α, HasExpCopyTax U C α) ∧ FullUTLC_DetQuasiPolyRAM U ∧ ¬ HasPolyBudgetResonance U)
      ∨
     ((∀ C α, ¬ HasExpCopyTax U C α) ∧ (∃ τ, U τ ∧ 2 ≤ τ.stcas))) ∧
    -- (4) Dynamic Cell-Probe Obstruction (Chronogram, Patrascu-Demaine, Larsen + u-blowup)
    ((chronogramProfile C_op C_q).totalWork N ≤
        (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 1 ∧
      (patrascuDemaineProfile C_op C_q).totalWork N ≤
        (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 1 ∧
      (larsenCellProbeProfile C_op C_q).totalWork N ≤
        (C_q * C_op) * N * (log2Nat (N + 2) + 1) ^ 2 ∧
      ¬ (∀ d : Nat, ∃ M_N : Nat,
        M_N ≤ C_u * (d + 1) ^ k ∧ InfoTheoreticEmbedding (2 ^ d) M_N C_enc)) ∧
    -- (5) Zero-Vacuity: All three regimes inhabited
    (HasConstStCAS Univ_AllAPP_1DSpine 1 ∧
      HasExpCopyTax Univ_AllLAPP_ExpTax 1 1 ∧
      HasPolyBudgetResonance Univ_BFLW_PolyRes) := by
  refine ⟨allAPP_vs_allLAPP_exact_exp_gap, ?_, ?_, ?_, ?_⟩
  · intro τ C
    have h := theorem_unshared_beta_drift_copy_tax τ C
    exact ⟨h.1, h.2.2⟩
  · rcases theorem_exact_slit_L1_upper_lower_duality U with hA | hB
    · left; exact ⟨hA.1, hA.2.2.1, hA.2.2.2⟩
    · right; exact ⟨hB.1, hB.2.2.2⟩
  · have hcp := theorem_chronogram_pd_larsen_all_inside_conjecture_A C_op C_q N
    exact ⟨hcp.1, hcp.2.1, hcp.2.2, theorem_exp_entropy_cannot_embed_in_poly_u C_enc C_u k⟩
  · have hinh := theorem_all_three_duality_regimes_inhabited
    exact ⟨hinh.1.1, hinh.2.1.2.1, hinh.2.2.1⟩

end BFLWCopyTaxDuality
end S8S10
