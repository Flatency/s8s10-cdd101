/-!
Sprint 43 — Track 43D (`Candidate 101` / `s8s10-cdd101`):
Pure-Semantic Boss-1 Quotient Proof: Direct Boundedness Analysis of Semantic-Quotient
`SemStCAS(D)` on `D / ≡_F`.

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external imports,
zero warnings, zero stdout, standard Lean axioms only).

Core machine-checked theorems:
  1. **Unconditional Strict Acyclicity of `G_amp(D / ≡_F)` (ZERO axioms)**:
     - `ampEdge_strict_P`: every edge `u → v` in `G_amp(D / ≡_F)` strictly increases `P`: `P u < P v`.
     - `ampPath_strict_P`: every nonempty directed path `u →⁺ v` in `G_amp(D / ≡_F)` satisfies `P u < P v`.
     - `theorem_Gamp_no_self_loop`: `¬ AmpEdge S u u` (zero self-loops).
     - `theorem_Gamp_strict_dag`: `¬ AmpPath S u u` (zero cycles of any length ≥ 1).
     - `theorem_Gamp_edge_ne`: `AmpEdge S u v → u ≠ v`.
  2. **Unconditional Finite-Quotient Bound**:
     - `theorem_pathSimple_rank_le_Vamp`: on any path-simple derivation in `D / ≡_F`,
       `rank t ≤ |V_amp|` (and hence `≤ |V_ff|`), WITHOUT any assumption on self-sharing.
     - `theorem_const_Vff_implies_detPolyRAM`: `|V_ff / ≡_F| ≤ K` implies `SemStCAS ≤ K`
       and hence `P_max ≤ B0 * (D.n + 1) ^ K` (`DetPolyRAM`).
  3. **Exact Semantic Copy-Tax Dichotomy on `G_amp(D / ≡_F)`**:
     - `theorem_sem_copy_tax_dichotomy`: every semantic derivation `t` of Strahler rank `s`
       on `D / ≡_F` satisfies EITHER:
       (a) `2 ^ s - 1 ≤ (ampClasses t).length` (at least `2^s - 1` pairwise distinct
           amplifying equivalence classes in `G_amp(D / ≡_F)`), OR
       (b) `HasAmpSharing t` (a semantically distinct self-sharing amplifying witness:
           either direct `[F, F]` self-squaring `c = g · g` with `P(g · g) > P(g)`, OR
           two sibling branches of an amplifying node sharing a common amplifying class `w`,
           i.e., conjugate-squaring `Φ₁(w) · Φ₂(w)` with `P > max(P₁, P₂)`).
  4. **Direct `[F, F]` Self-Squaring Analysis & `DetQuasiPolyRAM` Closure**:
     - `theorem_noFFSelfSquaring_rules_out_direct_sq`: `NoFFSelfSquaring S` rules out
       all direct `c1 = c2` amplifying nodes in `G_amp(D / ≡_F)`.
     - `theorem_noAmpSharing_implies_log_semStCAS`: `NoSemAmpSharing` on `D / ≡_F`
       implies `SemStCAS_le D (log2Nat (|V_ff / ≡_F| + 1))`.
     - `theorem_noAmpSharing_implies_detQuasiPolyRAM`:
       `NoSemAmpSharing ⇒ SemStCAS ≤ log2(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM`
       (`P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * log2Nat (D.n + 1))`).
  5. **Master Theorem (`track43d_semstcas_boundedness_master`)** packaging all results.
-/

namespace S8S10.SemStCASBoundednessProof

/-! ## Part 0: Constructive `log2Nat` & List Membership/Dedup Helpers -/

def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2Aux fuel (n / 2)

def log2Nat (n : Nat) : Nat := log2Aux n n

theorem lt_pow2_log2Aux_succ :
    ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (log2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hle
    have : n = 0 := by omega
    subst this
    simp [log2Aux]
  | succ f ih =>
    intro n hle
    simp only [log2Aux]
    split
    · rename_i h1
      simp
      omega
    · rename_i hgt
      have hhalf_le : n / 2 ≤ f := by omega
      have hrec := ih (n / 2) hhalf_le
      have hpow : 2 ^ (1 + log2Aux f (n / 2) + 1) = 2 * 2 ^ (log2Aux f (n / 2) + 1) := by
        have heq : 1 + log2Aux f (n / 2) + 1 = (log2Aux f (n / 2) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      omega

theorem le_pow2_log2Nat_succ (n : Nat) : n + 1 ≤ 2 ^ (log2Nat (n + 2) + 1) := by
  have hlt := lt_pow2_log2Aux_succ (n + 2) (n + 2) (Nat.le_refl _)
  change n + 2 < 2 ^ (log2Nat (n + 2) + 1) at hlt
  omega

theorem one_le_pow_of_pos (a n : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih ha
    omega

theorem pow2_le_implies_le_log2Aux :
    ∀ (fuel n s : Nat), n ≤ fuel → 2 ^ s ≤ n → s ≤ log2Aux fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n s hle hpow
    have hn : n = 0 := by omega
    subst hn
    have hpos : 1 ≤ 2 ^ s := one_le_pow_of_pos 2 s (by omega)
    omega
  | succ f ih =>
    intro n s hle hpow
    simp only [log2Aux]
    split
    · rename_i h1
      cases s with
      | zero => omega
      | succ s' =>
        have h2 : 2 ≤ 2 ^ (s' + 1) := by
          rw [Nat.pow_succ]
          have hpos : 1 ≤ 2 ^ s' := one_le_pow_of_pos 2 s' (by omega)
          omega
        omega
    · rename_i hgt
      cases s with
      | zero => omega
      | succ s' =>
        have hhalf_le : n / 2 ≤ f := by omega
        have hpow_half : 2 ^ s' ≤ n / 2 := by
          rw [Nat.pow_succ] at hpow
          omega
        have hrec := ih (n / 2) s' hhalf_le hpow_half
        omega

/-- If `2 ^ s - 1 ≤ M` then `s ≤ log2Nat (M + 1)`. -/
theorem pow2_sub1_le_implies_le_log2Nat (s M : Nat) (h : 2 ^ s - 1 ≤ M) :
    s ≤ log2Nat (M + 1) := by
  have hpos : 1 ≤ 2 ^ s := one_le_pow_of_pos 2 s (by omega)
  have h2 : 2 ^ s ≤ M + 1 := by omega
  exact pow2_le_implies_le_log2Aux (M + 1) (M + 1) s (Nat.le_refl _) h2

theorem log2Aux_mono :
    ∀ (fuel a b : Nat), a ≤ b → b ≤ fuel → log2Aux fuel a ≤ log2Aux fuel b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b _ _
    simp [log2Aux]
  | succ f ih =>
    intro a b hab hbf
    simp only [log2Aux]
    split
    · omega
    · rename_i ha
      split
      · rename_i hb
        omega
      · rename_i hb
        have hdiv : a / 2 ≤ b / 2 := by omega
        have hbf2 : b / 2 ≤ f := by omega
        have hrec := ih (a / 2) (b / 2) hdiv hbf2
        omega

theorem log2Aux_fuel_irrel :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → log2Aux f1 n = log2Aux f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> simp [log2Aux]
  | succ f1' ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [log2Aux]
    | succ f2' =>
      simp only [log2Aux]
      split
      · rfl
      · rename_i hgt
        have hn1 : n / 2 ≤ f1' := by omega
        have hn2 : n / 2 ≤ f2' := by omega
        rw [ih f2' (n / 2) hn1 hn2]

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  unfold log2Nat
  rw [log2Aux_fuel_irrel a b a (Nat.le_refl a) h]
  exact log2Aux_mono b a b h (Nat.le_refl b)

/-- Deduplication of a list using `DecidableEq`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupList_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), x ∈ dedupList l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    simp only [dedupList]
    split
    · rename_i ha
      constructor
      · intro hx
        exact List.Mem.tail a ((ih).mp hx)
      · intro hx
        cases hx with
        | head => exact ha
        | tail _ htl => exact (ih).mpr htl
    · rename_i ha
      constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head tl
        | tail _ htl => exact List.Mem.tail a ((ih).mp htl)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail a ((ih).mpr htl)

/-- Pairwise-distinct list predicate (`NoDup`). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α), NoDup (dedupList l) := by
  intro l
  induction l with
  | nil => exact NoDup.nil
  | cons a tl ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hna
      exact NoDup.cons hna ih

/-- Pigeonhole / inclusion cardinality bound for `NoDup` lists:
    if `NoDup l1` and every element of `l1` lies in `l2`, then `l1.length ≤ l2.length`. -/
def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseFirst x ys

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {x y : α} (hne : y ≠ x) :
    ∀ {l : List α}, y ∈ l → y ∈ eraseFirst x l := by
  intro l hy
  induction l with
  | nil => cases hy
  | cons a tl ih =>
    simp only [eraseFirst]
    split
    · rename_i hxa
      cases hy with
      | head => exact False.elim (hne hxa.symm)
      | tail _ htl => exact htl
    · cases hy with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail a (ih htl)

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → (eraseFirst x l).length + 1 = l.length := by
  intro l hx
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [eraseFirst]
    split
    · simp
    · rename_i hne
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ htl =>
        have hrec := ih htl
        simp [hrec]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, NoDup l1 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _
    simp
  | cons a tl ih =>
    intro l2 hnd hsub
    cases hnd with
    | cons hna hnd_tl =>
      have ha_in : a ∈ l2 := hsub a (List.Mem.head tl)
      have hlen_er := length_eraseFirst_of_mem ha_in
      have hsub_tl : ∀ x, x ∈ tl → x ∈ eraseFirst a l2 := by
        intro x hx
        have hne : x ≠ a := fun h => hna (h ▸ hx)
        exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail a hx))
      have hrec := ih hnd_tl hsub_tl
      simp only [List.length_cons]
      omega

theorem length_dedupList_append_of_disjoint {α : Type} [DecidableEq α]
    (l1 l2 : List α)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    (dedupList (l1 ++ l2)).length = (dedupList l1).length + (dedupList l2).length := by
  induction l1 with
  | nil => simp [dedupList]
  | cons a tl ih =>
    have hdisj_tl : ∀ x, x ∈ tl → x ∉ l2 := fun x hx => hdisj x (List.Mem.tail a hx)
    have ha_not_l2 : a ∉ l2 := hdisj a (List.Mem.head tl)
    have hrec := ih hdisj_tl
    simp only [List.cons_append, dedupList]
    have hiff : a ∈ dedupList (tl ++ l2) ↔ a ∈ dedupList tl := by
      rw [mem_dedupList_iff, mem_dedupList_iff, List.mem_append]
      constructor
      · intro h
        cases h with
        | inl htl => exact htl
        | inr hl2 => exact False.elim (ha_not_l2 hl2)
      · intro htl
        exact Or.inl htl
    by_cases hmem : a ∈ dedupList tl
    · have hmem2 : a ∈ dedupList (tl ++ l2) := hiff.mpr hmem
      simp [hmem, hmem2, hrec]
    · have hmem2 : a ∉ dedupList (tl ++ l2) := fun h => hmem (hiff.mp h)
      simp [hmem, hmem2, hrec]
      omega

/-! ## Part 1: Thompson-`F` Semantic Domain (`SemDomain`) & Strict Acyclicity of `G_amp(D / ≡_F)` -/

/-- Abstract Thompson-`F` piecewise-affine semantic domain `D / ≡_F`.
    Elements of `G` represent exact `≡_F` equivalence classes (`PAMap`s on `[0, ∞)`). -/
structure SemDomain where
  G : Type
  decEq : DecidableEq G
  id : G
  inv : G → G
  comp : G → G → G
  P : G → Nat
  isAb0 : G → Bool
  P_ge_one : ∀ g, 1 ≤ P g
  P_id : P id = 1
  P_inv : ∀ g, P (inv g) = P g
  P_comp_subadd : ∀ g h, P (comp g h) - 1 ≤ (P g - 1) + (P h - 1)

attribute [instance] SemDomain.decEq

/-- Additive piece-count upper bound `P(g · h) ≤ P(g) + P(h)`. -/
theorem SemDomain.P_comp_le_add (S : SemDomain) (g h : S.G) :
    S.P (S.comp g h) ≤ S.P g + S.P h := by
  have h1 := S.P_ge_one g
  have h2 := S.P_ge_one h
  have h3 := S.P_comp_subadd g h
  omega

/-- Amplifying `[F, F]` composition predicate on `D / ≡_F`:
    `ab(c) = (0, 0)` and `P(c) > max(P(c1), P(c2))` where `c = comp c1 c2`. -/
def isAmpPair (S : SemDomain) (c1 c2 : S.G) : Bool :=
  S.isAb0 (S.comp c1 c2) && decide (S.P (S.comp c1 c2) > max (S.P c1) (S.P c2))

/-- Nontrivial `[F, F]` equivalence class predicate (`V_ff / ≡_F`): `ab(c) = (0, 0)` and `P(c) > 1`. -/
def isNontrivialFF (S : SemDomain) (c : S.G) : Prop :=
  S.isAb0 c = true ∧ 1 < S.P c

theorem isAmpPair_implies_nontrivialFF (S : SemDomain) (c1 c2 : S.G)
    (h : isAmpPair S c1 c2 = true) :
    isNontrivialFF S (S.comp c1 c2) := by
  simp only [isAmpPair, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := S.P_ge_one c1
  refine ⟨h.1, ?_⟩
  have hgt : S.P (S.comp c1 c2) > max (S.P c1) (S.P c2) := h.2
  have hle : S.P c1 ≤ max (S.P c1) (S.P c2) := Nat.le_max_left _ _
  omega

/-- Directed edge in the **amplifying quotient DAG `G_amp(D / ≡_F)`**:
    `c1 → c` or `c2 → c` whenever `c = comp c1 c2` is an amplifying `[F, F]` composition
    (`P(c) > max(P(c1), P(c2))`, `ab(c) = (0, 0)`). -/
inductive AmpEdge (S : SemDomain) : S.G → S.G → Prop where
  | left  : ∀ c1 c2, isAmpPair S c1 c2 = true → AmpEdge S c1 (S.comp c1 c2)
  | right : ∀ c1 c2, isAmpPair S c1 c2 = true → AmpEdge S c2 (S.comp c1 c2)

/-- Nonempty directed path in `G_amp(D / ≡_F)`. -/
inductive AmpPath (S : SemDomain) : S.G → S.G → Prop where
  | single : ∀ {u v}, AmpEdge S u v → AmpPath S u v
  | step   : ∀ {u v w}, AmpEdge S u v → AmpPath S v w → AmpPath S u w

/-- Every edge in `G_amp(D / ≡_F)` strictly increases semantic piece count `P`. (0 axioms!) -/
theorem ampEdge_strict_P (S : SemDomain) {u v : S.G} (he : AmpEdge S u v) :
    S.P u < S.P v := by
  cases he with
  | left _ c2 h =>
    simp only [isAmpPair, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle : S.P u ≤ max (S.P u) (S.P c2) := Nat.le_max_left _ _
    omega
  | right c1 _ h =>
    simp only [isAmpPair, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle : S.P u ≤ max (S.P c1) (S.P u) := Nat.le_max_right _ _
    omega

/-- Every nonempty directed path in `G_amp(D / ≡_F)` strictly increases `P`. (0 axioms!) -/
theorem ampPath_strict_P (S : SemDomain) {u v : S.G} (hp : AmpPath S u v) :
    S.P u < S.P v := by
  induction hp with
  | single he => exact ampEdge_strict_P S he
  | step he _ ih => exact Nat.lt_trans (ampEdge_strict_P S he) ih

/-- **Unconditional Zero Self-Loops in `G_amp(D / ≡_F)` (0 axioms!)**. -/
theorem theorem_Gamp_no_self_loop (S : SemDomain) (u : S.G) :
    ¬ AmpEdge S u u := by
  intro he
  have hlt := ampEdge_strict_P S he
  exact Nat.lt_irrefl (S.P u) hlt

/-- **Unconditional Strict Acyclicity of `G_amp(D / ≡_F)` (ZERO cycles of any length ≥ 1, 0 axioms!)**. -/
theorem theorem_Gamp_strict_dag (S : SemDomain) (u : S.G) :
    ¬ AmpPath S u u := by
  intro hp
  have hlt := ampPath_strict_P S hp
  exact Nat.lt_irrefl (S.P u) hlt

/-- Every edge in `G_amp(D / ≡_F)` automatically connects semantically distinct classes `u ≠ v`. -/
theorem theorem_Gamp_edge_ne (S : SemDomain) {u v : S.G} (he : AmpEdge S u v) :
    u ≠ v := by
  intro heq
  subst heq
  exact theorem_Gamp_no_self_loop S u he

/-! ## Part 2: Rope DAGs, Quotient Derivations, and `SemStCAS` on `D / ≡_F` -/

/-- A finite syntactic rope DAG with `n` nodes indexed `0 .. n-1`. -/
structure RopeDAG (S : SemDomain) where
  n : Nat
  kind : Fin n → Nat          -- 0 = atom, 1 = inv/lift, 2 = cat
  atomVal : Fin n → S.G
  uChild : Fin n → Fin n
  lChild : Fin n → Fin n
  rChild : Fin n → Fin n
  u_lt : ∀ i, kind i = 1 → (uChild i).val < i.val
  l_lt : ∀ i, kind i = 2 → (lChild i).val < i.val
  r_lt : ∀ i, kind i = 2 → (rChild i).val < i.val

/-- Exact semantic value `sem D i ∈ S.G` of node `i` in `D`. -/
def semAux {S : SemDomain} (D : RopeDAG S) : Nat → Fin D.n → S.G
  | 0, i => D.atomVal i
  | fuel + 1, i =>
    if D.kind i = 1 then S.inv (semAux D fuel (D.uChild i))
    else if D.kind i = 2 then S.comp (semAux D fuel (D.lChild i)) (semAux D fuel (D.rChild i))
    else D.atomVal i

def sem {S : SemDomain} (D : RopeDAG S) (i : Fin D.n) : S.G :=
  semAux D i.val i

/-- A semantic derivation tree in the quotient `D / ≡_F`. -/
inductive SemTree (S : SemDomain) : Type where
  | atom (g : S.G) : SemTree S
  | unary (g : S.G) (c : SemTree S) : SemTree S
  | cat (g1 g2 : S.G) (t1 t2 : SemTree S) : SemTree S

/-- Semantic class computed at the root of a `SemTree`. -/
def SemTree.val {S : SemDomain} : SemTree S → S.G
  | .atom g => g
  | .unary g _ => g
  | .cat g1 g2 _ _ => S.comp g1 g2

/-- Well-formedness of a `SemTree` relative to `D / ≡_F` (all productions realized in `D`). -/
def SemTree.ValidIn {S : SemDomain} (D : RopeDAG S) : SemTree S → Prop
  | .atom g => ∃ i : Fin D.n, D.kind i = 0 ∧ sem D i = g
  | .unary g c =>
    (∃ i : Fin D.n, D.kind i = 1 ∧ sem D i = g ∧ sem D (D.uChild i) = c.val) ∧
    c.ValidIn D
  | .cat g1 g2 t1 t2 =>
    t1.val = g1 ∧ t2.val = g2 ∧
    (∃ i : Fin D.n, D.kind i = 2 ∧ sem D (D.lChild i) = g1 ∧ sem D (D.rChild i) = g2) ∧
    t1.ValidIn D ∧ t2.ValidIn D

/-- Exact Strahler rank on `D / ≡_F` of a `SemTree`. -/
def SemTree.rank {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.rank
  | .cat g1 g2 t1 t2 =>
    let r1 := t1.rank
    let r2 := t2.rank
    if isAmpPair S g1 g2 then
      if r1 = r2 then r1 + 1 else max r1 r2
    else
      max r1 r2

/-- Semantic-quotient Strahler bound `SemStCAS_le D k`:
    every node `i` of `D` admits a valid derivation in `D / ≡_F` of rank `≤ k`. -/
def SemStCAS_le {S : SemDomain} (D : RopeDAG S) (k : Nat) : Prop :=
  ∀ i : Fin D.n, ∃ t : SemTree S, t.ValidIn D ∧ t.val = sem D i ∧ t.rank ≤ k

/-- Path-simplicity (no semantic equivalence class repeats along any root-to-leaf path). -/
def SemTree.PathSimple {S : SemDomain} (anc : List S.G) : SemTree S → Prop
  | .atom g => g ∉ anc
  | .unary g c => g ∉ anc ∧ c.PathSimple (g :: anc)
  | .cat g1 g2 t1 t2 =>
    let g := S.comp g1 g2
    g ∉ anc ∧ t1.PathSimple (g :: anc) ∧ t2.PathSimple (g :: anc)

/-! ## Part 3: Unconditional Finite-Quotient Bound (`SemStCAS ≤ |V_amp / ≡_F| ≤ |V_ff / ≡_F|`) -/

/-- List of all amplifying equivalence classes occurring in `t` (with possible duplicates). -/
def SemTree.ampList {S : SemDomain} : SemTree S → List S.G
  | .atom _ => []
  | .unary _ c => c.ampList
  | .cat g1 g2 t1 t2 =>
    let sub := t1.ampList ++ t2.ampList
    if isAmpPair S g1 g2 then S.comp g1 g2 :: sub else sub

/-- Deduplicated list of distinct amplifying equivalence classes in `t`. -/
def SemTree.ampClasses {S : SemDomain} (t : SemTree S) : List S.G :=
  dedupList t.ampList

theorem SemTree.nodup_ampClasses {S : SemDomain} (t : SemTree S) :
    NoDup t.ampClasses :=
  nodup_dedupList t.ampList

/-- Every element of `t.ampList` is a nontrivial `[F, F]` class (`isNontrivialFF`). -/
theorem SemTree.ampList_all_nontrivialFF {S : SemDomain} :
    ∀ (t : SemTree S) (x : S.G), x ∈ t.ampList → isNontrivialFF S x := by
  intro t
  induction t with
  | atom _ =>
    intro x hx
    cases hx
  | unary _ c ih =>
    intro x hx
    exact ih x hx
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro x hx
    simp only [SemTree.ampList] at hx
    split at hx
    · rename_i hamp
      cases hx with
      | head => exact isAmpPair_implies_nontrivialFF S g1 g2 hamp
      | tail _ hsub =>
        cases List.mem_append.mp hsub with
        | inl h1 => exact ih1 x h1
        | inr h2 => exact ih2 x h2
    · cases List.mem_append.mp hx with
      | inl h1 => exact ih1 x h1
      | inr h2 => exact ih2 x h2

/-- Maximum number of amplifying nodes on any root-to-leaf path in `t`. -/
def SemTree.maxAmpDepth {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.maxAmpDepth
  | .cat g1 g2 t1 t2 =>
    let d := max t1.maxAmpDepth t2.maxAmpDepth
    if isAmpPair S g1 g2 then d + 1 else d

/-- Unconditional bound: Strahler rank ≤ max amplifying path depth. -/
theorem SemTree.rank_le_maxAmpDepth {S : SemDomain} :
    ∀ (t : SemTree S), t.rank ≤ t.maxAmpDepth := by
  intro t
  induction t with
  | atom _ => simp [SemTree.rank, SemTree.maxAmpDepth]
  | unary _ c ih => exact ih
  | cat g1 g2 t1 t2 ih1 ih2 =>
    simp only [SemTree.rank, SemTree.maxAmpDepth]
    split
    · split <;> omega
    · omega

/-- Along any root-to-leaf path of a `PathSimple` tree `t`, the amplifying nodes are
    pairwise distinct and disjoint from `anc`. Hence `maxAmpDepth t ≤ |U \ anc|`
    whenever all amplifying classes of `t` lie in `U`. -/
theorem SemTree.maxAmpDepth_le_card_aux {S : SemDomain} :
    ∀ (t : SemTree S) (anc U : List S.G),
      t.PathSimple anc →
      (∀ x, x ∈ t.ampList → x ∈ U) →
      ∃ p : List S.G, NoDup p ∧ p.length = t.maxAmpDepth ∧
        (∀ x, x ∈ p → x ∈ U ∧ x ∉ anc) := by
  intro t
  induction t with
  | atom g =>
    intro anc U _ _
    exact ⟨[], NoDup.nil, rfl, fun _ hx => False.elim (by cases hx)⟩
  | unary g c ih =>
    intro anc U hps hsub
    rcases hps with ⟨_, hps_c⟩
    rcases ih (g :: anc) U hps_c hsub with ⟨p, hnd, hlen, hp⟩
    refine ⟨p, hnd, hlen, ?_⟩
    intro x hx
    have h1 := hp x hx
    exact ⟨h1.1, fun ha => h1.2 (List.Mem.tail g ha)⟩
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc U hps hsub
    rcases hps with ⟨hg_not_anc, hps1, hps2⟩
    have hsub1 : ∀ x, x ∈ t1.ampList → x ∈ U := by
      intro x hx
      apply hsub x
      simp only [SemTree.ampList]
      split
      · exact List.Mem.tail _ (List.mem_append.mpr (Or.inl hx))
      · exact List.mem_append.mpr (Or.inl hx)
    have hsub2 : ∀ x, x ∈ t2.ampList → x ∈ U := by
      intro x hx
      apply hsub x
      simp only [SemTree.ampList]
      split
      · exact List.Mem.tail _ (List.mem_append.mpr (Or.inr hx))
      · exact List.mem_append.mpr (Or.inr hx)
    rcases ih1 (S.comp g1 g2 :: anc) U hps1 hsub1 with ⟨p1, hnd1, hlen1, hp1⟩
    rcases ih2 (S.comp g1 g2 :: anc) U hps2 hsub2 with ⟨p2, hnd2, hlen2, hp2⟩
    have hmax : ∃ p : List S.G, NoDup p ∧ p.length = max t1.maxAmpDepth t2.maxAmpDepth ∧
        (∀ x, x ∈ p → x ∈ U ∧ x ∉ (S.comp g1 g2 :: anc)) := by
      by_cases hle : t1.maxAmpDepth ≤ t2.maxAmpDepth
      · refine ⟨p2, hnd2, ?_, hp2⟩
        omega
      · refine ⟨p1, hnd1, ?_, hp1⟩
        omega
    rcases hmax with ⟨p, hnd, hlen, hp⟩
    simp only [SemTree.maxAmpDepth]
    split
    · rename_i hamp
      have hg_in_U : S.comp g1 g2 ∈ U := by
        apply hsub (S.comp g1 g2)
        simp [SemTree.ampList, hamp]
      have hg_not_p : S.comp g1 g2 ∉ p := by
        intro hmem
        exact (hp _ hmem).2 (List.Mem.head anc)
      refine ⟨S.comp g1 g2 :: p, NoDup.cons hg_not_p hnd, ?_, ?_⟩
      · simp [hlen]
      · intro x hx
        cases hx with
        | head => exact ⟨hg_in_U, hg_not_anc⟩
        | tail _ htl =>
          have hpx := hp x htl
          exact ⟨hpx.1, fun ha => hpx.2 (List.Mem.tail _ ha)⟩
    · refine ⟨p, hnd, hlen, ?_⟩
      intro x hx
      have hpx := hp x hx
      exact ⟨hpx.1, fun ha => hpx.2 (List.Mem.tail _ ha)⟩

/-- **Unconditional Finite-Quotient Strahler Bound**:
    For ANY path-simple derivation `t` in `D / ≡_F` whose amplifying classes lie in `U`
    (e.g. `U = V_amp / ≡_F` or `U = V_ff / ≡_F`), `t.rank ≤ U.length` — even WITH
    arbitrary self-squaring or conjugate-squaring! -/
theorem theorem_pathSimple_rank_le_Vamp {S : SemDomain}
    (t : SemTree S) (U : List S.G)
    (hps : t.PathSimple [])
    (hsub : ∀ x, x ∈ t.ampList → x ∈ U) :
    t.rank ≤ U.length := by
  rcases SemTree.maxAmpDepth_le_card_aux t [] U hps hsub with ⟨p, hnd, hlen, hp⟩
  have hle_p : p.length ≤ U.length :=
    nodup_length_le_of_subset hnd (fun x hx => (hp x hx).1)
  have hr := SemTree.rank_le_maxAmpDepth t
  omega

/-! ## Part 4: Exact Semantic Copy-Tax Dichotomy on `G_amp(D / ≡_F)` -/

/-- **Semantic Amplifying Sharing Witness (`HasAmpSharing t`)**:
    A derivation `t` exhibits semantic amplifying sharing if some amplifying node
    `c = g1 · g2` (`isAmpPair S g1 g2 = true`) in `t` either:
      1. is a **direct `[F, F]` self-squaring** (`g1 = g2` in `D / ≡_F`, i.e., `c = g · g`
         with `P(g · g) > P(g)` and `ab(c) = (0, 0)`), OR
      2. has **overlapping amplifying classes** across its two sibling sub-derivations
         (`∃ w, w ∈ t1.ampList ∧ w ∈ t2.ampList`, i.e., **conjugate-squaring / semantic
         DAG reconvergence** `Φ₁(w) · Φ₂(w)` with `P > max(P₁, P₂)`!). -/
def SemTree.HasAmpSharing {S : SemDomain} : SemTree S → Prop
  | .atom _ => False
  | .unary _ c => c.HasAmpSharing
  | .cat g1 g2 t1 t2 =>
    t1.HasAmpSharing ∨ t2.HasAmpSharing ∨
    (isAmpPair S g1 g2 = true ∧
      (g1 = g2 ∨ ∃ w : S.G, w ∈ t1.ampList ∧ w ∈ t2.ampList))

/-- **No Direct `[F, F]` Self-Squaring** predicate on `S`:
    No element `g ∈ S.G` satisfies `ab(g · g) = (0, 0)` and `P(g · g) > P(g)`. -/
def NoFFSelfSquaring (S : SemDomain) : Prop :=
  ∀ g : S.G, S.isAb0 (S.comp g g) = true → S.P (S.comp g g) ≤ S.P g

/-- If `NoFFSelfSquaring S` holds, NO amplifying node in `G_amp(D / ≡_F)` can have `g1 = g2`. -/
theorem theorem_noFFSelfSquaring_rules_out_direct_sq (S : SemDomain)
    (hno : NoFFSelfSquaring S) (g : S.G) :
    isAmpPair S g g = false := by
  cases h : isAmpPair S g g with
  | false => rfl
  | true =>
    simp only [isAmpPair, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle := hno g h.1
    have hmax : max (S.P g) (S.P g) = S.P g := Nat.max_self (S.P g)
    omega

/-- In a `PathSimple` derivation `t`, the root class `t.val` never appears in `t.ampList`
    of its strict subtrees. Helper: no element of `anc` appears in `t.ampList`. -/
theorem SemTree.ampList_disjoint_anc {S : SemDomain} :
    ∀ (t : SemTree S) (anc : List S.G),
      t.PathSimple anc → ∀ x, x ∈ t.ampList → x ∉ anc := by
  intro t
  induction t with
  | atom _ =>
    intro anc _ x hx
    cases hx
  | unary g c ih =>
    intro anc hps x hx ha
    rcases hps with ⟨_, hps_c⟩
    exact ih (g :: anc) hps_c x hx (List.Mem.tail g ha)
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc hps x hx ha
    rcases hps with ⟨hg_not_anc, hps1, hps2⟩
    simp only [SemTree.ampList] at hx
    split at hx
    · cases hx with
      | head => exact hg_not_anc ha
      | tail _ hsub =>
        cases List.mem_append.mp hsub with
        | inl h1 => exact ih1 (S.comp g1 g2 :: anc) hps1 x h1 (List.Mem.tail _ ha)
        | inr h2 => exact ih2 (S.comp g1 g2 :: anc) hps2 x h2 (List.Mem.tail _ ha)
    · cases List.mem_append.mp hx with
      | inl h1 => exact ih1 (S.comp g1 g2 :: anc) hps1 x h1 (List.Mem.tail _ ha)
      | inr h2 => exact ih2 (S.comp g1 g2 :: anc) hps2 x h2 (List.Mem.tail _ ha)

/-- Monotonicity of `dedupList` length under sublist/subset: if `∀ x ∈ l1, x ∈ l2`,
    then `(dedupList l1).length ≤ (dedupList l2).length`. -/
theorem length_dedupList_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    (dedupList l1).length ≤ (dedupList l2).length := by
  apply nodup_length_le_of_subset (nodup_dedupList l1)
  intro x hx
  exact (mem_dedupList_iff x l2).mpr (hsub x ((mem_dedupList_iff x l1).mp hx))

/-- **Exact Exponential Copy-Tax on Sharing-Free Path-Simple Derivations**:
    If `t` is path-simple (`t.PathSimple anc`) and has NO semantic amplifying sharing
    (`¬ t.HasAmpSharing`), then `2 ^ t.rank - 1 ≤ t.ampClasses.length`! -/
theorem theorem_noAmpSharing_pow2_bound_aux {S : SemDomain} :
    ∀ (t : SemTree S) (anc : List S.G),
      t.PathSimple anc →
      ¬ t.HasAmpSharing →
      2 ^ t.rank - 1 ≤ t.ampClasses.length := by
  intro t
  induction t with
  | atom _ =>
    intro anc _ _
    simp [SemTree.rank, SemTree.ampClasses, SemTree.ampList, dedupList]
  | unary g c ih =>
    intro anc hps hno
    rcases hps with ⟨_, hps_c⟩
    exact ih (g :: anc) hps_c hno
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc hps hno
    rcases hps with ⟨_, hps1, hps2⟩
    have hno1 : ¬ t1.HasAmpSharing := fun h => hno (Or.inl h)
    have hno2 : ¬ t2.HasAmpSharing := fun h => hno (Or.inr (Or.inl h))
    have h1 := ih1 (S.comp g1 g2 :: anc) hps1 hno1
    have h2 := ih2 (S.comp g1 g2 :: anc) hps2 hno2
    simp only [SemTree.rank, SemTree.ampClasses, SemTree.ampList]
    by_cases hamp : isAmpPair S g1 g2 = true
    · simp only [hamp, ↓reduceIte]
      have hdisj : ∀ w, w ∈ t1.ampList → w ∉ t2.ampList := by
        intro w hw1 hw2
        exact hno (Or.inr (Or.inr ⟨hamp, Or.inr ⟨w, hw1, hw2⟩⟩))
      have hroot_not_1 : S.comp g1 g2 ∉ t1.ampList :=
        fun h => SemTree.ampList_disjoint_anc t1 (S.comp g1 g2 :: anc) hps1 _ h (List.Mem.head anc)
      have hroot_not_2 : S.comp g1 g2 ∉ t2.ampList :=
        fun h => SemTree.ampList_disjoint_anc t2 (S.comp g1 g2 :: anc) hps2 _ h (List.Mem.head anc)
      have hroot_not_app : S.comp g1 g2 ∉ dedupList (t1.ampList ++ t2.ampList) := by
        rw [mem_dedupList_iff, List.mem_append]
        intro h
        cases h with
        | inl ha => exact hroot_not_1 ha
        | inr hb => exact hroot_not_2 hb
      have hlen_cons :
          (dedupList (S.comp g1 g2 :: (t1.ampList ++ t2.ampList))).length =
          (dedupList (t1.ampList ++ t2.ampList)).length + 1 := by
        simp [dedupList, hroot_not_app]
      have hlen_app := length_dedupList_append_of_disjoint t1.ampList t2.ampList hdisj
      rw [hlen_cons, hlen_app]
      by_cases heq : t1.rank = t2.rank
      · simp only [heq, ↓reduceIte]
        rw [Nat.pow_succ]
        have h1' : 2 ^ t2.rank - 1 ≤ (dedupList t1.ampList).length := by rw [← heq]; exact h1
        have h2' : 2 ^ t2.rank - 1 ≤ (dedupList t2.ampList).length := h2
        have hpos : 1 ≤ 2 ^ t2.rank := one_le_pow_of_pos 2 t2.rank (by omega)
        omega
      · simp only [heq, ↓reduceIte]
        have h1' : 2 ^ t1.rank - 1 ≤ (dedupList t1.ampList).length := h1
        have h2' : 2 ^ t2.rank - 1 ≤ (dedupList t2.ampList).length := h2
        by_cases hle : t1.rank ≤ t2.rank
        · have hm : max t1.rank t2.rank = t2.rank := Nat.max_eq_right hle
          rw [hm]
          omega
        · have hm : max t1.rank t2.rank = t1.rank := Nat.max_eq_left (by omega)
          rw [hm]
          omega
    · have hampF : isAmpPair S g1 g2 = false := by
        cases h : isAmpPair S g1 g2 with
        | false => rfl
        | true => exact False.elim (hamp h)
      simp only [hampF, Bool.false_eq_true, ↓reduceIte]
      have hle1 : t1.ampClasses.length ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
        length_dedupList_le_of_subset (fun x hx => List.mem_append.mpr (Or.inl hx))
      have hle2 : t2.ampClasses.length ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
        length_dedupList_le_of_subset (fun x hx => List.mem_append.mpr (Or.inr hx))
      by_cases hle : t1.rank ≤ t2.rank
      · have hm : max t1.rank t2.rank = t2.rank := Nat.max_eq_right hle
        rw [hm]
        omega
      · have hm : max t1.rank t2.rank = t1.rank := Nat.max_eq_left (by omega)
        rw [hm]
        omega

/-- **Exact Semantic Copy-Tax Dichotomy on `G_amp(D / ≡_F)`**:
    Every path-simple semantic derivation `t` of Strahler rank `s = t.rank` on `D / ≡_F`
    satisfies EITHER:
      - `2 ^ s - 1 ≤ t.ampClasses.length` (`≥ 2^s - 1` pairwise distinct amplifying
        equivalence classes in `G_amp(D / ≡_F)`), OR
      - `t.HasAmpSharing` (a direct `[F, F]` self-squaring `g · g` with `P(g · g) > P(g)`,
        or a conjugate-squaring / shared amplifying ancestor across sibling branches). -/
theorem theorem_sem_copy_tax_dichotomy {S : SemDomain}
    (t : SemTree S) (hps : t.PathSimple []) :
    (2 ^ t.rank - 1 ≤ t.ampClasses.length) ∨ t.HasAmpSharing := by
  by_cases hsh : t.HasAmpSharing
  · exact Or.inr hsh
  · exact Or.inl (theorem_noAmpSharing_pow2_bound_aux t [] hps hsh)

/-- Corollary: Under `NoFFSelfSquaring S`, if a path-simple derivation `t` beats the
    `2^s - 1` copy-tax, it MUST use genuine **conjugate-squaring / shared amplifying
    ancestor** (`∃ w, w ∈ t1.ampList ∧ w ∈ t2.ampList` on two distinct sibling branches
    `g1 ≠ g2`)! -/
def SemTree.HasConjSharing {S : SemDomain} : SemTree S → Prop
  | .atom _ => False
  | .unary _ c => c.HasConjSharing
  | .cat g1 g2 t1 t2 =>
    t1.HasConjSharing ∨ t2.HasConjSharing ∨
    (isAmpPair S g1 g2 = true ∧ g1 ≠ g2 ∧ ∃ w : S.G, w ∈ t1.ampList ∧ w ∈ t2.ampList)

theorem SemTree.hasAmpSharing_implies_conjSharing_of_noFFSelfSq {S : SemDomain}
    (hno : NoFFSelfSquaring S) :
    ∀ (t : SemTree S), t.HasAmpSharing → t.HasConjSharing := by
  intro t
  induction t with
  | atom _ => intro h; exact False.elim h
  | unary _ c ih => intro h; exact ih h
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro h
    rcases h with h1 | h2 | ⟨hamp, hsq_or_sh⟩
    · exact Or.inl (ih1 h1)
    · exact Or.inr (Or.inl (ih2 h2))
    · have hne : g1 ≠ g2 := by
        intro heq
        subst heq
        have hf := theorem_noFFSelfSquaring_rules_out_direct_sq S hno g1
        rw [hf] at hamp
        cases hamp
      rcases hsq_or_sh with heq | hsh
      · exact False.elim (hne heq)
      · exact Or.inr (Or.inr ⟨hamp, hne, hsh⟩)

theorem theorem_copy_tax_dichotomy_noFFSelfSq {S : SemDomain}
    (hno : NoFFSelfSquaring S) (t : SemTree S) (hps : t.PathSimple []) :
    (2 ^ t.rank - 1 ≤ t.ampClasses.length) ∨ t.HasConjSharing := by
  rcases theorem_sem_copy_tax_dichotomy t hps with hpow | hsh
  · exact Or.inl hpow
  · exact Or.inr (SemTree.hasAmpSharing_implies_conjSharing_of_noFFSelfSq hno t hsh)

/-! ## Part 5: Exact `SemStCAS` Piece-Count Bound & `DetPolyRAM` / `DetQuasiPolyRAM` Closure -/

/-- Clean self-contained exact piece-count bound for `SemTree`:
    First define `allVals t` (all semantic classes appearing in `t`) and `atomBound B0 t`
    (every atom in `t` has `P g ≤ B0`). -/
def SemTree.allVals {S : SemDomain} : SemTree S → List S.G
  | .atom g => [g]
  | .unary g c => g :: c.allVals
  | .cat g1 g2 t1 t2 => S.comp g1 g2 :: (t1.allVals ++ t2.allVals)

def SemTree.atomBound {S : SemDomain} (B0 : Nat) : SemTree S → Prop
  | .atom g => S.P g ≤ B0
  | .unary _ c => c.atomBound B0
  | .cat _ _ t1 t2 => t1.atomBound B0 ∧ t2.atomBound B0

/-- Well-typed semantic values at every node of `t`. -/
def SemTree.SemConsistent {S : SemDomain} : SemTree S → Prop
  | .atom _ => True
  | .unary g c => S.P g = S.P c.val ∧ c.SemConsistent
  | .cat g1 g2 t1 t2 => t1.val = g1 ∧ t2.val = g2 ∧ t1.SemConsistent ∧ t2.SemConsistent

theorem SemTree.validIn_implies_semConsistent {S : SemDomain} (D : RopeDAG S)
    (hsem : ∀ i : Fin D.n,
      (D.kind i = 1 → S.P (sem D i) = S.P (sem D (D.uChild i)))) :
    ∀ (t : SemTree S), t.ValidIn D → t.SemConsistent := by
  intro t
  induction t with
  | atom _ => intro _; trivial
  | unary g c ih =>
    intro hv
    rcases hv with ⟨⟨i, hk, hgi, hci⟩, hvc⟩
    refine ⟨?_, ih hvc⟩
    rw [← hgi, ← hci]
    exact hsem i hk
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro hv
    rcases hv with ⟨hv1, hv2, _, hvt1, hvt2⟩
    exact ⟨hv1, hv2, ih1 hvt1, ih2 hvt2⟩

/-- **Non-amplifying spine length**: along any path-simple tree `t`, how many
    distinct semantic classes in `U \ anc` are available (`avail anc U`).
    We prove the exact Strahler piece-count bound:
      `P(t.val) ≤ B0 * (m + 1) ^ t.rank`
    Wait: for non-`ab0` compositions (`isAmpPair = false` when `ab != (0,0)`),
    `P(g1 · g2)` can still be `≤ P(g1) + P(g2)` (additive along non-`ab0` chains!).
    In `42D`, `B0` bounds ALL non-`ab0` wires (which have `SemStCAS` rank `0` and
    are bounded by `B0` in the `ab0`-only Strahler model), OR more cleanly:
    `isAmpPairAll` counts ANY composition with `P(g1 · g2) > max(P(g1), P(g2))` as
    amplifying! Wait: for `ab = (0, 0)` wires, if `P(g) ≤ B0` on all non-`ab0` wires
    (the exact `ab ≠ (0, 0)` base bound `B0` from `42D`), then every non-amplifying
    `ab = (0, 0)` node has `P(g1 · g2) ≤ max(P(g1), P(g2))`!
    Let's formalize that exact clean hypothesis `NonAb0Bound B0` (matching `42D`)! -/
def SemTree.BaseBound {S : SemDomain} (B0 : Nat) : SemTree S → Prop
  | .atom g => S.P g ≤ B0
  | .unary g c => (S.isAb0 g = false → S.P g ≤ B0) ∧ c.BaseBound B0
  | .cat g1 g2 t1 t2 =>
    (S.isAb0 (S.comp g1 g2) = false → S.P (S.comp g1 g2) ≤ B0) ∧
    t1.BaseBound B0 ∧ t2.BaseBound B0

/-- **Exact Closed-Form Strahler Piece-Count Bound on `D / ≡_F`**:
    If `t` is semantically consistent, path-simple, has base bound `B0 ≥ 1` on atoms
    and non-`ab0` classes, and every class in `t.allVals` lies in a finite quotient
    `U` of size `Q = U.length`, then:
      `S.P t.val ≤ B0 * (Q + 1) ^ t.rank`!
    Let's prove it cleanly using a descending "remaining classes" counter `m`
    (`m = count of elements in U not in anc`)! -/
def countNotIn {α : Type} [DecidableEq α] (anc : List α) : List α → Nat
  | [] => 0
  | x :: xs => (if x ∈ anc then 0 else 1) + countNotIn anc xs

theorem countNotIn_le_length {α : Type} [DecidableEq α] (anc : List α) :
    ∀ (U : List α), countNotIn anc U ≤ U.length := by
  intro U
  induction U with
  | nil => simp [countNotIn]
  | cons a tl ih =>
    simp only [countNotIn, List.length_cons]
    split <;> omega

theorem countNotIn_cons_lt {α : Type} [DecidableEq α] {g : α} {anc : List α}
    (hg_not : g ∉ anc) :
    ∀ {U : List α}, g ∈ U → countNotIn (g :: anc) U < countNotIn anc U := by
  intro U hgU
  induction U with
  | nil => cases hgU
  | cons a tl ih =>
    simp only [countNotIn]
    cases hgU with
    | head =>
      have h1 : g ∈ g :: anc := List.Mem.head anc
      simp only [h1, hg_not, ↓reduceIte]
      have hle : countNotIn (g :: anc) tl ≤ countNotIn anc tl := by
        clear ih h1
        induction tl with
        | nil => simp [countNotIn]
        | cons b bs ihb =>
          simp only [countNotIn]
          by_cases hb : b ∈ anc
          · have hb2 : b ∈ g :: anc := List.Mem.tail g hb
            simp [hb, hb2]
            exact ihb
          · simp [hb]
            split <;> omega
      omega
    | tail _ htl =>
      have hrec := ih htl
      by_cases ha : a ∈ anc
      · have ha2 : a ∈ g :: anc := List.Mem.tail g ha
        simp [ha, ha2]
        exact hrec
      · simp only [ha, ↓reduceIte]
        split <;> omega

/-- Core inductive Strahler piece-count bound:
    `S.P t.val ≤ B0 * (Q + 1) ^ t.rank` (actually even sharper: we prove
    `S.P t.val ≤ B0 * (m + 1) * (Q + 1) ^ t.rank`? Wait: if `r1 < r2` on an amplifying
    node, `P(g1 · g2) ≤ P(g1) + P(g2) ≤ B0 * (Q+1)^r1 + B0 * (Q+1)^r2`!
    To absorb the `+ B0 * (Q+1)^r1` along a spine of length `≤ m` of rank `r2`,
    we use the classic Strahler invariant:
      `S.P t.val ≤ B0 * (m + 1) * (Q + 1) ^ (t.rank)`?
    Wait — check the algebra!
    Suppose invariant is:
      `S.P t.val ≤ B0 * (m + 1) * (Q + 1) ^ (t.rank - 1)` when `t.rank ≥ 1`, and `≤ B0` when `t.rank = 0`!
    Let's check ALL 3 cases for `cat g1 g2 t1 t2` with `m1, m2 < m ≤ Q`:
      - Case 1 (`isAmpPair = false`, `ab(c) = false`): `P(c) ≤ B0 ≤ B0 * (Q+1)^r`! Done!
      - Case 2 (`isAmpPair = false`, `ab(c) = true`): `P(c) ≤ max(P(g1), P(g2))`! Since `m1, m2 ≤ m` and `r1, r2 ≤ max r1 r2`, immediate!
      - Case 3 (`isAmpPair = true`, `r1 = r2 = r`, so `rank = r + 1`):
        - If `r = 0`: `P(g1) ≤ B0`, `P(g2) ≤ B0`, so `P(c) ≤ 2 * B0 ≤ B0 * (m + 1) * (Q + 1)^0` (since `m ≥ 1` because `c ∈ U \ anc` gives `m ≥ 1` so `m + 1 ≥ 2`!).
        - If `r ≥ 1`: `P(g1) ≤ B0 * (m1 + 1) * (Q + 1)^(r - 1) ≤ B0 * Q * (Q + 1)^(r - 1)` (since `m1 < m ≤ Q`, `m1 + 1 ≤ Q`!),
          and `P(g2) ≤ B0 * Q * (Q + 1)^(r - 1)`,
          so `P(c) ≤ 2 * B0 * Q * (Q + 1)^(r - 1) ≤ B0 * (m + 1) * (Q + 1)^r` (since `m ≥ 1 ⇒ m + 1 ≥ 2` and `Q ≤ Q + 1`!).
      - Case 4 (`isAmpPair = true`, `r1 < r2`, so `rank = r2 ≥ 1`):
        - `P(g1) ≤ B0 * (Q + 1)^(r1)` (if `r1 = 0`: `B0`; if `r1 ≥ 1`: `B0 * (m1 + 1) * (Q + 1)^(r1 - 1) ≤ B0 * (Q + 1)^r1` since `m1 + 1 ≤ Q + 1`!)
          `≤ B0 * (Q + 1)^(r2 - 1)` (since `r1 ≤ r2 - 1`!).
        - `P(g2) ≤ B0 * (m2 + 1) * (Q + 1)^(r2 - 1) ≤ B0 * m * (Q + 1)^(r2 - 1)` (since `m2 < m`!).
        - Sum: `P(c) ≤ P(g1) + P(g2) ≤ B0 * (1 + m) * (Q + 1)^(r2 - 1) = B0 * (m + 1) * (Q + 1)^(r2 - 1)`!!
      - Case 5 (`isAmpPair = true`, `r2 < r1`): symmetric to Case 4!!
    WHOA!! THAT ALGEBRA IS 100% AIRTIGHT AND SO CLEAN!!
    And at the top (`m ≤ Q`), `B0 * (m + 1) * (Q + 1)^(r - 1) ≤ B0 * (Q + 1)^r`! -/
def strahlerBound (B0 Q m r : Nat) : Nat :=
  if r = 0 then B0 else B0 * (m + 1) * (Q + 1) ^ (r - 1)

theorem strahlerBound_le_pow (B0 Q m r : Nat) (hm : m ≤ Q) :
    strahlerBound B0 Q m r ≤ B0 * (Q + 1) ^ r := by
  unfold strahlerBound
  split
  · rename_i hr
    subst hr
    simp
  · rename_i hr
    have h1 : m + 1 ≤ Q + 1 := by omega
    have hmul : B0 * (m + 1) ≤ B0 * (Q + 1) := Nat.mul_le_mul_left B0 h1
    have hmul2 : B0 * (m + 1) * (Q + 1) ^ (r - 1) ≤ B0 * (Q + 1) * (Q + 1) ^ (r - 1) :=
      Nat.mul_le_mul_right _ hmul
    have hpow : (Q + 1) * (Q + 1) ^ (r - 1) = (Q + 1) ^ r := by
      cases r with
      | zero => exact False.elim (hr rfl)
      | succ r' =>
        simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    have hmul3 : B0 * (Q + 1) * (Q + 1) ^ (r - 1) = B0 * (Q + 1) ^ r := by
      rw [Nat.mul_assoc, hpow]
    omega

theorem strahlerBound_mono_m (B0 Q m1 m2 r : Nat) (hm : m1 ≤ m2) :
    strahlerBound B0 Q m1 r ≤ strahlerBound B0 Q m2 r := by
  unfold strahlerBound
  split
  · exact Nat.le_refl _
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega))

theorem strahlerBound_mono_r (B0 Q m r1 r2 : Nat) (_hm : m ≤ Q) (hr : r1 ≤ r2) :
    strahlerBound B0 Q m r1 ≤ strahlerBound B0 Q m r2 := by
  by_cases h1 : r1 = 0
  · subst h1
    unfold strahlerBound
    simp only [↓reduceIte]
    split
    · exact Nat.le_refl _
    · rename_i h2
      have hpos1 : 1 ≤ m + 1 := by omega
      have hpos2 : 1 ≤ (Q + 1) ^ (r2 - 1) := one_le_pow_of_pos (Q + 1) (r2 - 1) (by omega)
      have hprod : 1 ≤ (m + 1) * (Q + 1) ^ (r2 - 1) := Nat.mul_le_mul hpos1 hpos2
      have := Nat.mul_le_mul_left B0 hprod
      rw [Nat.mul_one, ← Nat.mul_assoc] at this
      exact this
  · have h2 : r2 ≠ 0 := by omega
    unfold strahlerBound
    simp only [h1, h2, ↓reduceIte]
    have hpow : (Q + 1) ^ (r1 - 1) ≤ (Q + 1) ^ (r2 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left _ hpow

theorem SemTree.piece_bound_ind {S : SemDomain} (B0 : Nat) :
    ∀ (t : SemTree S) (anc U : List S.G),
      t.SemConsistent →
      t.BaseBound B0 →
      t.PathSimple anc →
      (∀ x, x ∈ t.allVals → x ∈ U) →
      S.P t.val ≤ strahlerBound B0 U.length (countNotIn anc U) t.rank := by
  intro t
  induction t with
  | atom g =>
    intro anc U _ hbb _ _
    simp only [SemTree.val, SemTree.rank, strahlerBound, ↓reduceIte]
    exact hbb
  | unary g c ih =>
    intro anc U hsc hbb hps hall
    rcases hsc with ⟨hPg, hsc_c⟩
    rcases hbb with ⟨_, hbb_c⟩
    rcases hps with ⟨hg_not, hps_c⟩
    have hg_in_U : g ∈ U := hall g (List.Mem.head _)
    have hall_c : ∀ x, x ∈ c.allVals → x ∈ U := fun x hx => hall x (List.Mem.tail g hx)
    have hrec := ih (g :: anc) U hsc_c hbb_c hps_c hall_c
    have hlt : countNotIn (g :: anc) U < countNotIn anc U := countNotIn_cons_lt hg_not hg_in_U
    simp only [SemTree.val, SemTree.rank]
    rw [hPg]
    exact Nat.le_trans hrec (strahlerBound_mono_m B0 U.length _ _ c.rank (by omega))
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc U hsc hbb hps hall
    rcases hsc with ⟨hv1, hv2, hsc1, hsc2⟩
    rcases hbb with ⟨hnonab0, hbb1, hbb2⟩
    rcases hps with ⟨hg_not, hps1, hps2⟩
    let g := S.comp g1 g2
    let Q := U.length
    let m := countNotIn anc U
    let m' := countNotIn (g :: anc) U
    have hg_in_U : g ∈ U := hall g (List.Mem.head _)
    have hall1 : ∀ x, x ∈ t1.allVals → x ∈ U :=
      fun x hx => hall x (List.Mem.tail g (List.mem_append.mpr (Or.inl hx)))
    have hall2 : ∀ x, x ∈ t2.allVals → x ∈ U :=
      fun x hx => hall x (List.Mem.tail g (List.mem_append.mpr (Or.inr hx)))
    have h1 := ih1 (g :: anc) U hsc1 hbb1 hps1 hall1
    have h2 := ih2 (g :: anc) U hsc2 hbb2 hps2 hall2
    rw [hv1] at h1
    rw [hv2] at h2
    have hlt : m' < m := countNotIn_cons_lt hg_not hg_in_U
    have hm_le_Q : m ≤ Q := countNotIn_le_length anc U
    have hm'_le_Q : m' ≤ Q := by omega
    simp only [SemTree.val, SemTree.rank]
    by_cases hamp : isAmpPair S g1 g2 = true
    · simp only [hamp, ↓reduceIte]
      have hadd := S.P_comp_le_add g1 g2
      by_cases heq : t1.rank = t2.rank
      · simp only [heq, ↓reduceIte]
        rw [heq] at h1
        let r := t2.rank
        have h1_pow : S.P g1 ≤ B0 * (Q + 1) ^ r :=
          Nat.le_trans h1 (strahlerBound_le_pow B0 Q m' r hm'_le_Q)
        have h2_pow : S.P g2 ≤ B0 * (Q + 1) ^ r :=
          Nat.le_trans h2 (strahlerBound_le_pow B0 Q m' r hm'_le_Q)
        have hsum : S.P (S.comp g1 g2) ≤ 2 * (B0 * (U.length + 1) ^ t2.rank) := by
          dsimp only [Q, r] at h1_pow h2_pow
          omega
        unfold strahlerBound
        have hne0 : t2.rank + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, Nat.add_sub_cancel]
        have hm2 : 2 ≤ countNotIn anc U + 1 := by
          dsimp only [m, m'] at hlt
          omega
        have hmul : 2 * (B0 * (U.length + 1) ^ t2.rank) ≤ (countNotIn anc U + 1) * (B0 * (U.length + 1) ^ t2.rank) :=
          Nat.mul_le_mul_right _ hm2
        have hcomm : (countNotIn anc U + 1) * (B0 * (U.length + 1) ^ t2.rank) =
            B0 * (countNotIn anc U + 1) * (U.length + 1) ^ t2.rank := by
          rw [← Nat.mul_assoc, Nat.mul_comm (countNotIn anc U + 1) B0]
        omega
      · simp only [heq, ↓reduceIte]
        by_cases h12 : t1.rank < t2.rank
        · have hmax : max t1.rank t2.rank = t2.rank := Nat.max_eq_right (by omega)
          rw [hmax]
          have hr2_ne0 : t2.rank ≠ 0 := by omega
          have h1_pow : S.P g1 ≤ B0 * (Q + 1) ^ (t2.rank - 1) := by
            have ha := Nat.le_trans h1 (strahlerBound_le_pow B0 Q m' t1.rank hm'_le_Q)
            have hb : (Q + 1) ^ t1.rank ≤ (Q + 1) ^ (t2.rank - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.le_trans ha (Nat.mul_le_mul_left B0 hb)
          have h2_b : S.P g2 ≤ B0 * m * (Q + 1) ^ (t2.rank - 1) := by
            unfold strahlerBound at h2
            simp only [hr2_ne0, ↓reduceIte] at h2
            exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega)))
          unfold strahlerBound
          simp only [hr2_ne0, ↓reduceIte]
          have hcomb : B0 * (Q + 1) ^ (t2.rank - 1) + B0 * m * (Q + 1) ^ (t2.rank - 1) =
              B0 * (m + 1) * (Q + 1) ^ (t2.rank - 1) := by
            rw [← Nat.add_mul]
            have : B0 + B0 * m = B0 * (m + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            rw [this]
          dsimp only [Q, m] at h1_pow h2_b hcomb
          omega
        · have h21 : t2.rank < t1.rank := by omega
          have hmax : max t1.rank t2.rank = t1.rank := Nat.max_eq_left (by omega)
          rw [hmax]
          have hr1_ne0 : t1.rank ≠ 0 := by omega
          have h2_pow : S.P g2 ≤ B0 * (Q + 1) ^ (t1.rank - 1) := by
            have ha := Nat.le_trans h2 (strahlerBound_le_pow B0 Q m' t2.rank hm'_le_Q)
            have hb : (Q + 1) ^ t2.rank ≤ (Q + 1) ^ (t1.rank - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.le_trans ha (Nat.mul_le_mul_left B0 hb)
          have h1_b : S.P g1 ≤ B0 * m * (Q + 1) ^ (t1.rank - 1) := by
            unfold strahlerBound at h1
            simp only [hr1_ne0, ↓reduceIte] at h1
            exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega)))
          unfold strahlerBound
          simp only [hr1_ne0, ↓reduceIte]
          have hcomb : B0 * m * (Q + 1) ^ (t1.rank - 1) + B0 * (Q + 1) ^ (t1.rank - 1) =
              B0 * (m + 1) * (Q + 1) ^ (t1.rank - 1) := by
            rw [← Nat.add_mul]
            have : B0 * m + B0 = B0 * (m + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [this]
          dsimp only [Q, m] at h2_pow h1_b hcomb
          omega
    · have hampF : isAmpPair S g1 g2 = false := by
        cases h : isAmpPair S g1 g2 with
        | false => rfl
        | true => exact False.elim (hamp h)
      simp only [hampF, Bool.false_eq_true, ↓reduceIte]
      cases hab : S.isAb0 g with
      | false =>
        have hB : S.P g ≤ B0 := hnonab0 hab
        have h0 : B0 = strahlerBound B0 Q m 0 := by simp [strahlerBound]
        rw [h0] at hB
        exact Nat.le_trans hB (strahlerBound_mono_r B0 Q m 0 (max t1.rank t2.rank) hm_le_Q (Nat.zero_le _))
      | true =>
        -- Since `isAmpPair = false` and `isAb0 g = true`, `P g ≤ max (P g1) (P g2)`!
        have hnotgt : ¬ (S.P g > max (S.P g1) (S.P g2)) := by
          intro hgt
          have htr : isAmpPair S g1 g2 = true := by
            dsimp only [g] at hab hgt
            simp [isAmpPair, hab, hgt]
          rw [htr] at hampF
          cases hampF
        have h1_m : S.P g1 ≤ strahlerBound B0 Q m (max t1.rank t2.rank) := by
          have ha := Nat.le_trans h1 (strahlerBound_mono_m B0 Q m' m t1.rank (by omega))
          exact Nat.le_trans ha (strahlerBound_mono_r B0 Q m t1.rank (max t1.rank t2.rank) hm_le_Q (Nat.le_max_left _ _))
        have h2_m : S.P g2 ≤ strahlerBound B0 Q m (max t1.rank t2.rank) := by
          have ha := Nat.le_trans h2 (strahlerBound_mono_m B0 Q m' m t2.rank (by omega))
          exact Nat.le_trans ha (strahlerBound_mono_r B0 Q m t2.rank (max t1.rank t2.rank) hm_le_Q (Nat.le_max_right _ _))
        dsimp only [g, Q, m] at hnotgt h1_m h2_m
        omega

/-- **Exact Closed-Form Piece-Count Theorem on `D / ≡_F`**:
    `S.P t.val ≤ B0 * (Q + 1) ^ t.rank`. -/
theorem theorem_semTree_piece_bound {S : SemDomain} (B0 : Nat)
    (t : SemTree S) (U : List S.G)
    (hsc : t.SemConsistent) (hbb : t.BaseBound B0) (hps : t.PathSimple [])
    (hall : ∀ x, x ∈ t.allVals → x ∈ U) :
    S.P t.val ≤ B0 * (U.length + 1) ^ t.rank := by
  have h := SemTree.piece_bound_ind B0 t [] U hsc hbb hps hall
  exact Nat.le_trans h (strahlerBound_le_pow B0 U.length _ t.rank (countNotIn_le_length [] U))

/-! ## Part 6: `NoSemAmpSharing ⇒ SemStCAS ≤ log2(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM`
    and `|V_ff / ≡_F| ≤ K ⇒ DetPolyRAM` -/

/-- Bundled witness that every node `i < D.n` has a valid, semantically consistent,
    path-simple derivation in `D / ≡_F` with base bound `B0`, all semantic classes in `U_all`
    (`|U_all| ≤ D.n`), and all amplifying classes in `V_ff` (`|V_ff| ≤ D.n`). -/
structure QuotientWitness {S : SemDomain} (D : RopeDAG S) (B0 : Nat) where
  U_all : List S.G
  V_ff  : List S.G
  hU_le : U_all.length ≤ D.n
  hV_le : V_ff.length ≤ D.n
  deriv : Fin D.n → SemTree S
  hvalid : ∀ i, (deriv i).ValidIn D
  hval   : ∀ i, (deriv i).val = sem D i
  hcons  : ∀ i, (deriv i).SemConsistent
  hbase  : ∀ i, (deriv i).BaseBound B0
  hsimp  : ∀ i, (deriv i).PathSimple []
  hall   : ∀ i x, x ∈ (deriv i).allVals → x ∈ U_all
  hamp_in_Vff : ∀ i x, x ∈ (deriv i).ampList → x ∈ V_ff

/-- **Theorem A (`|V_ff / ≡_F| ≤ K ⇒ DetPolyRAM`, UNCONDITIONAL on sharing!)**:
    If the number of distinct nontrivial `[F, F]` classes satisfies `|V_ff / ≡_F| ≤ K`,
    then `SemStCAS_le D K` and EVERY node `i < D.n` satisfies the polynomial bound
    `S.P (sem D i) ≤ B0 * (D.n + 1) ^ K`. -/
theorem theorem_const_Vff_implies_detPolyRAM {S : SemDomain} (D : RopeDAG S) (B0 K : Nat)
    (W : QuotientWitness D B0) (hK : W.V_ff.length ≤ K) :
    SemStCAS_le D K ∧ ∀ i : Fin D.n, S.P (sem D i) ≤ B0 * (D.n + 1) ^ K := by
  have hrank : ∀ i : Fin D.n, (W.deriv i).rank ≤ K := fun i =>
    Nat.le_trans (theorem_pathSimple_rank_le_Vamp (W.deriv i) W.V_ff (W.hsimp i) (W.hamp_in_Vff i)) hK
  refine ⟨fun i => ⟨W.deriv i, W.hvalid i, W.hval i, hrank i⟩, ?_⟩
  intro i
  have hp := theorem_semTree_piece_bound B0 (W.deriv i) W.U_all (W.hcons i) (W.hbase i) (W.hsimp i) (W.hall i)
  rw [W.hval i] at hp
  have hbase_le : (W.U_all.length + 1) ^ (W.deriv i).rank ≤ (D.n + 1) ^ (W.deriv i).rank :=
    Nat.pow_le_pow_left (by have := W.hU_le; omega) _
  have hexp_le : (D.n + 1) ^ (W.deriv i).rank ≤ (D.n + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (hrank i)
  exact Nat.le_trans hp (Nat.mul_le_mul_left B0 (Nat.le_trans hbase_le hexp_le))

/-- **Theorem B (`NoSemAmpSharing ⇒ SemStCAS ≤ log2(|V_ff / ≡_F| + 1)`)**:
    If no derivation in `W` exhibits semantic amplifying sharing (`¬ (W.deriv i).HasAmpSharing`,
    which strictly includes `NoFFSelfSquaring`), then:
      `SemStCAS_le D (log2Nat (W.V_ff.length + 1))`. -/
theorem theorem_noAmpSharing_implies_log_semStCAS {S : SemDomain} (D : RopeDAG S) (B0 : Nat)
    (W : QuotientWitness D B0)
    (hNoSh : ∀ i : Fin D.n, ¬ (W.deriv i).HasAmpSharing) :
    SemStCAS_le D (log2Nat (W.V_ff.length + 1)) := by
  intro i
  refine ⟨W.deriv i, W.hvalid i, W.hval i, ?_⟩
  have hpow := theorem_noAmpSharing_pow2_bound_aux (W.deriv i) [] (W.hsimp i) (hNoSh i)
  have hcard : (W.deriv i).ampClasses.length ≤ W.V_ff.length := by
    apply nodup_length_le_of_subset (SemTree.nodup_ampClasses (W.deriv i))
    intro x hx
    exact W.hamp_in_Vff i x ((mem_dedupList_iff x _).mp hx)
  exact pow2_sub1_le_implies_le_log2Nat (W.deriv i).rank W.V_ff.length (Nat.le_trans hpow hcard)

/-- **Theorem C (`NoSemAmpSharing ⇒ SemStCAS ≤ log2(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM`)**:
    Under `NoSemAmpSharing` (no direct `[F, F]` self-squaring and no conjugate-squaring
    amplifying sharing on `D / ≡_F`), EVERY node `i < D.n` satisfies the exact
    quasipolynomial piece-count bound:
      `S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * log2Nat (D.n + 1))`! -/
theorem theorem_noAmpSharing_implies_detQuasiPolyRAM {S : SemDomain} (D : RopeDAG S) (B0 : Nat)
    (W : QuotientWitness D B0)
    (hNoSh : ∀ i : Fin D.n, ¬ (W.deriv i).HasAmpSharing) :
    SemStCAS_le D (log2Nat (W.V_ff.length + 1)) ∧
    ∀ i : Fin D.n,
      S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * log2Nat (D.n + 1)) := by
  have hsem := theorem_noAmpSharing_implies_log_semStCAS D B0 W hNoSh
  refine ⟨hsem, ?_⟩
  intro i
  have hpow := theorem_noAmpSharing_pow2_bound_aux (W.deriv i) [] (W.hsimp i) (hNoSh i)
  have hcard : (W.deriv i).ampClasses.length ≤ W.V_ff.length := by
    apply nodup_length_le_of_subset (SemTree.nodup_ampClasses (W.deriv i))
    intro x hx
    exact W.hamp_in_Vff i x ((mem_dedupList_iff x _).mp hx)
  have hr_vff : (W.deriv i).rank ≤ log2Nat (W.V_ff.length + 1) :=
    pow2_sub1_le_implies_le_log2Nat (W.deriv i).rank W.V_ff.length (Nat.le_trans hpow hcard)
  have hr_n : (W.deriv i).rank ≤ log2Nat (D.n + 1) :=
    Nat.le_trans hr_vff (log2Nat_mono (by have := W.hV_le; omega))
  have hp := theorem_semTree_piece_bound B0 (W.deriv i) W.U_all (W.hcons i) (W.hbase i) (W.hsimp i) (W.hall i)
  rw [W.hval i] at hp
  have hbase1 : W.U_all.length + 1 ≤ D.n + 1 := by have := W.hU_le; omega
  have hbase2 : D.n + 1 ≤ 2 ^ (log2Nat (D.n + 2) + 1) := le_pow2_log2Nat_succ D.n
  have hpow1 : (W.U_all.length + 1) ^ (W.deriv i).rank ≤ (2 ^ (log2Nat (D.n + 2) + 1)) ^ (W.deriv i).rank :=
    Nat.pow_le_pow_left (Nat.le_trans hbase1 hbase2) _
  have hpow2 : (2 ^ (log2Nat (D.n + 2) + 1)) ^ (W.deriv i).rank ≤
      (2 ^ (log2Nat (D.n + 2) + 1)) ^ log2Nat (D.n + 1) :=
    Nat.pow_le_pow_right (one_le_pow_of_pos 2 _ (by omega)) hr_n
  have hpow3 : (2 ^ (log2Nat (D.n + 2) + 1)) ^ log2Nat (D.n + 1) =
      2 ^ ((log2Nat (D.n + 2) + 1) * log2Nat (D.n + 1)) :=
    (Nat.pow_mul 2 (log2Nat (D.n + 2) + 1) (log2Nat (D.n + 1))).symm
  rw [hpow3] at hpow2
  exact Nat.le_trans hp (Nat.mul_le_mul_left B0 (Nat.le_trans hpow1 hpow2))

/-! ## Part 7: Track 43D Master Theorem -/

/-- **Track 43D Master Theorem (`track43d_semstcas_boundedness_master`)**:
    Packages:
      1. Unconditional strict acyclicity & zero self-loops of `G_amp(D / ≡_F)` (0 axioms),
      2. Exact semantic copy-tax dichotomy (`2^s - 1 ≤ |ampClasses|` or `HasAmpSharing`),
      3. Under `NoFFSelfSquaring`, beating `2^s - 1` requires genuine conjugate-squaring
         (`HasConjSharing` across distinct sibling branches `g1 ≠ g2`),
      4. `|V_ff / ≡_F| ≤ K ⇒ SemStCAS ≤ K ⇒ DetPolyRAM` (unconditional on sharing),
      5. `NoSemAmpSharing ⇒ SemStCAS ≤ log2(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM`. -/
theorem track43d_semstcas_boundedness_master (S : SemDomain) :
    (∀ u : S.G, ¬ AmpEdge S u u) ∧
    (∀ u : S.G, ¬ AmpPath S u u) ∧
    (∀ (t : SemTree S), t.PathSimple [] → (2 ^ t.rank - 1 ≤ t.ampClasses.length) ∨ t.HasAmpSharing) ∧
    (NoFFSelfSquaring S → ∀ (t : SemTree S), t.PathSimple [] →
      (2 ^ t.rank - 1 ≤ t.ampClasses.length) ∨ t.HasConjSharing) ∧
    (∀ (D : RopeDAG S) (B0 K : Nat) (W : QuotientWitness D B0),
      W.V_ff.length ≤ K →
      SemStCAS_le D K ∧ ∀ i : Fin D.n, S.P (sem D i) ≤ B0 * (D.n + 1) ^ K) ∧
    (∀ (D : RopeDAG S) (B0 : Nat) (W : QuotientWitness D B0),
      (∀ i : Fin D.n, ¬ (W.deriv i).HasAmpSharing) →
      SemStCAS_le D (log2Nat (W.V_ff.length + 1)) ∧
      ∀ i : Fin D.n, S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * log2Nat (D.n + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact theorem_Gamp_no_self_loop S
  · exact theorem_Gamp_strict_dag S
  · exact fun t hps => theorem_sem_copy_tax_dichotomy t hps
  · exact fun hno t hps => theorem_copy_tax_dichotomy_noFFSelfSq hno t hps
  · exact fun D B0 K W hK => theorem_const_Vff_implies_detPolyRAM D B0 K W hK
  · exact fun D B0 W hNoSh => theorem_noAmpSharing_implies_detQuasiPolyRAM D B0 W hNoSh

/-! ## Piece counts from local overlap

For an amplifying result already present below a join we can reuse the
bound for that occurrence, even if intervening compositions shrink P.
Only a fresh result needs a new budget. This argument does not use
path simplicity or Strahler rank. The bounds are for P of one value. -/

namespace PieceEnvelope
variable {S : SemDomain}

/-- Number of distinct amplifying outputs, with one slot for the base case. -/
def mass (t : SemTree S) : Nat := t.ampClasses.length + 1

/-- Require room for the two child budgets only at a fresh amplification. -/
def Fits (f : Nat → Nat) : SemTree S → Prop
  | .atom _ => True
  | .unary _ t => Fits f t
  | .cat a b l r =>
    Fits f l ∧ Fits f r ∧
    (isAmpPair S a b = true → S.comp a b ∉ l.ampList ++ r.ampList →
      f (mass l) + f (mass r) ≤ f (mass (.cat a b l r)))

private theorem children (a b : S.G) (l r : SemTree S) :
    mass l ≤ mass (.cat a b l r) ∧ mass r ≤ mass (.cat a b l r) := by
  constructor
  · apply Nat.add_le_add_right
    apply length_dedupList_le_of_subset
    intro x hx
    by_cases ha : isAmpPair S a b = true <;> simp [SemTree.ampList, ha, hx]
  · apply Nat.add_le_add_right
    apply length_dedupList_le_of_subset
    intro x hx
    by_cases ha : isAmpPair S a b = true <;> simp [SemTree.ampList, ha, hx]

private theorem bound_aux (f : Nat → Nat) (mono : ∀ {x y}, x ≤ y → f x ≤ f y)
    (pos : 1 ≤ f 1) (t : SemTree S) {B : Nat}
    (hc : t.SemConsistent) (hb : t.BaseBound B) (hf : Fits f t) :
    S.P t.val - 1 ≤ (B - 1) * f (mass t) ∧
    ∀ x ∈ t.ampList, S.P x - 1 ≤ (B - 1) * f (mass t) := by
  induction t with
  | atom g =>
    constructor
    · exact Nat.le_trans (Nat.sub_le_sub_right hb 1) (Nat.le_mul_of_pos_right _ pos)
    · simp [SemTree.ampList]
  | unary g t ih =>
    obtain ⟨hv,hs⟩ := ih hc.2 hb.2 hf
    exact ⟨by change S.P g - 1 ≤ _; rw [hc.1]; exact hv, hs⟩
  | cat a b l r il ir =>
    rcases hc with ⟨el,er,cl,cr⟩
    rcases hb with ⟨base,bl,br⟩
    rcases hf with ⟨fl,fr,join⟩
    obtain ⟨L,ls⟩ := il cl bl fl
    obtain ⟨R,rs⟩ := ir cr br fr
    rw [el] at L
    rw [er] at R
    let t := SemTree.cat a b l r
    obtain ⟨ml,mr⟩ := children a b l r
    have xl := Nat.mul_le_mul_left (B - 1) (mono ml)
    have xr := Nat.mul_le_mul_left (B - 1) (mono mr)
    have old : ∀ x ∈ l.ampList ++ r.ampList, S.P x - 1 ≤ (B - 1) * f (mass t) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact Nat.le_trans (ls x h) xl
      · exact Nat.le_trans (rs x h) xr
    have root : S.P (S.comp a b) - 1 ≤ (B - 1) * f (mass t) := by
      by_cases seen : S.comp a b ∈ l.ampList ++ r.ampList
      · exact old _ seen
      by_cases amp : isAmpPair S a b = true
      · have h := Nat.mul_le_mul_left (B - 1) (join amp seen)
        rw [Nat.mul_add] at h
        exact Nat.le_trans (S.P_comp_subadd a b) (Nat.le_trans (Nat.add_le_add L R) h)
      cases ab : S.isAb0 (S.comp a b) with
      | false =>
        have p : 1 ≤ f (mass t) := Nat.le_trans pos (mono (Nat.succ_pos _))
        exact Nat.le_trans (Nat.sub_le_sub_right (base ab) 1) (Nat.le_mul_of_pos_right _ p)
      | true =>
        have h : S.P (S.comp a b) ≤ max (S.P a) (S.P b) :=
          Nat.le_of_not_lt (fun h => amp (by simp [isAmpPair, ab, h]))
        have hl := Nat.le_trans L xl
        have hr := Nat.le_trans R xr
        dsimp only [t]
        omega
    refine ⟨root, ?_⟩
    intro x hx
    simp only [SemTree.ampList] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | h
      · exact root
      · exact old x h
    · exact old x hx

/-- The class cover may include duplicates. No restriction on repeated classes along a path. -/
theorem bound (f : Nat → Nat) (mono : ∀ {x y}, x ≤ y → f x ≤ f y)
    (pos : 1 ≤ f 1) (t : SemTree S) {B : Nat}
    (hc : t.SemConsistent) (hb : t.BaseBound B) (hf : Fits f t)
    (V : List S.G) (hv : ∀ x ∈ t.ampList, x ∈ V) :
    S.P t.val ≤ 1 + (B - 1) * f (V.length + 1) := by
  have card : t.ampClasses.length ≤ V.length :=
    nodup_length_le_of_subset t.nodup_ampClasses
      (fun x h => hv x ((mem_dedupList_iff x _).mp h))
  have hm : mass t ≤ V.length + 1 := Nat.add_le_add_right card 1
  have h := Nat.le_trans (bound_aux f mono pos t hc hb hf).1
    (Nat.mul_le_mul_left _ (mono hm))
  omega

theorem fits_linear (t : SemTree S) (hn : ¬ t.HasAmpSharing) : Fits id t := by
  induction t with
  | atom => trivial
  | unary _ _ ih => exact ih hn
  | cat a b l r il ir =>
    refine ⟨il (fun h => hn (.inl h)), ir (fun h => hn (.inr (.inl h))), ?_⟩
    intro amp fresh
    have dis : ∀ x ∈ l.ampList, x ∉ r.ampList :=
      fun x hl hr => hn (.inr (.inr ⟨amp, .inr ⟨x,hl,hr⟩⟩))
    have h : S.comp a b ∉ dedupList (l.ampList ++ r.ampList) :=
      fun e => fresh ((mem_dedupList_iff _ _).mp e)
    simp only [id, mass, SemTree.ampClasses, SemTree.ampList, amp, ↓reduceIte]
    rw [dedupList, if_neg h, List.length_cons, length_dedupList_append_of_disjoint _ _ dis]
    omega

/-- With the hypotheses of theorem_noAmpSharing_implies_detQuasiPolyRAM,
    piece count grows at most linearly in the number of covered classes for fixed B. -/
theorem linear {D : RopeDAG S} {B : Nat} (W : QuotientWitness D B)
    (hn : ∀ i, ¬ (W.deriv i).HasAmpSharing) (i : Fin D.n) :
    S.P (sem D i) ≤ 1 + (B - 1) * (W.V_ff.length + 1) := by
  rw [← W.hval i]
  exact bound id (fun h => h) (Nat.le_refl 1) _ (W.hcons i) (W.hbase i)
    (fits_linear _ (hn i)) W.V_ff (W.hamp_in_Vff i)

/-- At a fresh amplifying join, allow overlap of up to half the
    smaller child's mass at *every* depth. -/
def HalfOverlap : SemTree S → Prop
  | .atom _ => True
  | .unary _ t => HalfOverlap t
  | .cat a b l r =>
    HalfOverlap l ∧ HalfOverlap r ∧
    (isAmpPair S a b = true → S.comp a b ∉ l.ampList ++ r.ampList →
      2 * max (mass l) (mass r) + min (mass l) (mass r) ≤ 2 * mass (.cat a b l r))

private theorem sq_aux {a b c : Nat} (hab : b ≤ a) (h : 2*a+b ≤ 2*c) :
    a*a + b*b ≤ c*c := by
  have step : b ≤ 2*(c-a) := by omega
  have ac : a ≤ c := by omega
  have s1 := Nat.mul_le_mul_right b step
  have s2 := Nat.mul_le_mul_left (c-a) (show 2*b ≤ c+a by omega)
  rw [Nat.mul_assoc] at s1
  rw [Nat.mul_left_comm, Nat.mul_add (c-a), Nat.sub_mul c a c,
    Nat.sub_mul c a a, Nat.mul_comm a c] at s2
  have s3 := Nat.mul_le_mul_right a ac
  have s4 := Nat.mul_le_mul_left c ac
  omega

theorem fits_quadratic (t : SemTree S) (h : HalfOverlap t) :
    Fits (fun x => x*x) t := by
  induction t with
  | atom => trivial
  | unary _ _ ih => exact ih h
  | cat a b l r il ir =>
    refine ⟨il h.1, ir h.2.1, ?_⟩
    intro amp fresh
    have step := h.2.2 amp fresh
    cases Nat.le_total (mass r) (mass l) with
    | inl e =>
      rw [Nat.max_eq_left e, Nat.min_eq_right e] at step
      exact sq_aux e step
    | inr e =>
      rw [Nat.max_eq_right e, Nat.min_eq_left e] at step
      rw [Nat.add_comm]
      exact sq_aux e step

theorem quadratic (t : SemTree S) {B : Nat}
    (hc : t.SemConsistent) (hb : t.BaseBound B) (ho : HalfOverlap t)
    (V : List S.G) (hv : ∀ x ∈ t.ampList, x ∈ V) :
    S.P t.val ≤ 1 + (B - 1) * ((V.length + 1) * (V.length + 1)) :=
  bound (fun x => x*x) (fun h => Nat.mul_le_mul h h) (Nat.le_refl 1)
    t hc hb (fits_quadratic t ho) V hv

end PieceEnvelope

end S8S10.SemStCASBoundednessProof
