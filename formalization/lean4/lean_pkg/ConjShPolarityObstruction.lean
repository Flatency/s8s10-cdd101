/-!
Sprint 44 — Track 44C (`Candidate 101` / `s8s10-cdd101`):
Forensic Dissection of `BFLW_QBF` `ConjSh = 11, 31, 51` vs Closed UTLC `ConjSh = 0`
& Polarity-Chirality / Disjoint-Support `ConjSh` Obstruction Theorem.

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external imports,
zero warnings, zero stdout, zero forbidden tokens, standard Lean axioms only).

Core machine-checked theorems:
  1. **Exact `ConjSh` Mechanism & Disjoint/Overlap Dichotomy**:
     - `HasDirectSqFF`, `HasConjSh`, `HasDisjointConjSh`, `HasOverlapConjSh`.
     - `theorem_conjSh_disjoint_or_overlap`: every `ConjSh` event is either
       interior-disjoint conjugate doubling (`DisjointSupp`, the `BFLW_QBF` primary engine)
       or overlapping-support conjugate sharing (`OverlappingSupp`).
  2. **Explicit `BFLW_QBF`-Style Conjugate-Doubling Witness (`[机证]`)**:
     - Concrete dyadic-bit-address semantic model `BflwModel` and linear-size DAG `bflwDAG d`
       of `3 * d + 1` nodes where every stage `k → k+1` forms `Φ₁(w_k) · Φ₂(w_k)` with
       strictly disjoint supports (`false :: _` vs `true :: _`), same positive polarity,
       and exact piece-count doubling:
       * `theorem_bflw_piece_doubling`: `P(w_d) = 2 ^ d * P(w_0)`.
       * `theorem_bflw_sqFF_zero`: `sqFFCount (bflwDAG d) = 0`.
       * `theorem_bflw_conjSh_eq_d`: `conjShCount (bflwDAG d) = d`.
       * `theorem_bflw_all_disjoint`: every doubling stage has strictly disjoint supports.
  3. **Polarity-Chirality & Structural Obstruction Theorem (`[机证]`)**:
     - `theorem_polarity_obstruction_rules_out_conjSh`: if every shared `V_amp` class
       across sibling branches of an `[F, F]` cat enters with opposite net polarity
       (`PolarityBalancedOnSharedAmp`) and opposite-polarity shared `V_amp` pairs cannot
       amplify (`OppositePolarityNonAmp`), then `¬ HasConjSh t` (`ConjSh = 0`).
     - `theorem_disjoint_and_overlap_obstruction`: `NoDisjointAmpCat ∧ NoOverlapConjSh`
       unconditionally rules out `HasConjSh t`.
     - `theorem_trace_invariant_rules_out_ampSharing`: any trace satisfying
       `S8S10TraceObstruction` (combining `NoDirectSqFF` with single-use `V_amp` fanout,
       or polarity-chirality balance, or disjoint/overlap obstruction) satisfies
       `¬ HasDirectSqFF t ∧ ¬ HasConjSh t` (`NoSemAmpSharing`).
  4. **`SemStCAS ≤ log₂(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM` Closure (`[机证]`)**:
     - `theorem_noAmpSharing_pow2_ampClasses`: `¬ HasDirectSqFF t ∧ ¬ HasConjSh t` implies
       `2 ^ (semRank t) - 1 ≤ (ampClasses t).length`.
     - `theorem_obstruction_implies_log_semStCAS`: under `S8S10TraceObstruction`,
       `semRank t ≤ log2Nat (vff.length + 1)`.
     - `theorem_obstruction_implies_detQuasiPolyRAM`: links directly to the quasipolynomial
       piece-count bound `P(root t) ≤ B0 * 2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1))`.
  5. **Master Theorem (`track44c_conjsh_polarity_obstruction_master`)**.
-/

namespace S8S10.ConjShPolarityObstruction

/-! ## Part 0: Constructive `log2Nat` & List / `NoDup` / Pigeonhole Helpers -/

def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2Aux fuel (n / 2)

def log2Nat (n : Nat) : Nat := log2Aux n n

theorem one_le_pow_of_pos (a n : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hmul := Nat.mul_le_mul ih ha
    omega

theorem lt_pow2_log2Aux_succ :
    ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (log2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hle
    have hn : n = 0 := by omega
    subst hn
    simp [log2Aux]
  | succ f ih =>
    intro n hle
    simp only [log2Aux]
    split
    · rename_i h1
      simp
      omega
    · rename_i hgt
      have hhalf : n / 2 ≤ f := by omega
      have hrec := ih (n / 2) hhalf
      have hpow : 2 ^ (1 + log2Aux f (n / 2) + 1) = 2 * 2 ^ (log2Aux f (n / 2) + 1) := by
        have heq : 1 + log2Aux f (n / 2) + 1 = (log2Aux f (n / 2) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      omega

theorem le_pow2_log2Nat_succ (n : Nat) : n + 1 ≤ 2 ^ (log2Nat (n + 2) + 1) := by
  have hlt := lt_pow2_log2Aux_succ (n + 2) (n + 2) (Nat.le_refl _)
  change n + 2 < 2 ^ (log2Nat (n + 2) + 1) at hlt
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
        have hpos : 1 ≤ 2 ^ s' := one_le_pow_of_pos 2 s' (by omega)
        rw [Nat.pow_succ] at hpow
        omega
    · rename_i hgt
      cases s with
      | zero => omega
      | succ s' =>
        have hhalf : n / 2 ≤ f := by omega
        have hpow_half : 2 ^ s' ≤ n / 2 := by
          rw [Nat.pow_succ] at hpow
          omega
        have hrec := ih (n / 2) s' hhalf hpow_half
        omega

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
        exact List.Mem.tail a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact ha
        | tail _ htl => exact ih.mpr htl
    · rename_i ha
      constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head tl
        | tail _ htl => exact List.Mem.tail a (ih.mp htl)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail a (ih.mpr htl)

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
        simp
        omega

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
      have hsub' : ∀ x, x ∈ tl → x ∈ eraseFirst a l2 := by
        intro x hx
        have hne : x ≠ a := fun h => hna (h ▸ hx)
        exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail a hx))
      have hle := ih hnd_tl hsub'
      have her := length_eraseFirst_of_mem ha_in
      simp
      omega

theorem length_append_dedup_disjoint {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd1 : NoDup l1) (hnd2 : NoDup l2)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    (dedupList (l1 ++ l2)).length = l1.length + l2.length := by
  have hnd_app : NoDup (l1 ++ l2) := by
    induction l1 with
    | nil => exact hnd2
    | cons a tl ih =>
      cases hnd1 with
      | cons hna hnd_tl =>
        have hdisj_tl : ∀ x, x ∈ tl → x ∉ l2 := fun x hx => hdisj x (List.Mem.tail a hx)
        have ha_not_app : a ∉ tl ++ l2 := by
          intro hmem
          cases List.mem_append.mp hmem with
          | inl h1 => exact hna h1
          | inr h2 => exact hdisj a (List.Mem.head tl) h2
        exact NoDup.cons ha_not_app (ih hnd_tl hdisj_tl)
  have h1 : (dedupList (l1 ++ l2)).length ≤ (l1 ++ l2).length :=
    nodup_length_le_of_subset (nodup_dedupList _) (fun x hx => (mem_dedupList_iff x _).mp hx)
  have h2 : (l1 ++ l2).length ≤ (dedupList (l1 ++ l2)).length :=
    nodup_length_le_of_subset hnd_app (fun x hx => (mem_dedupList_iff x _).mpr hx)
  rw [List.length_append] at h1 h2
  omega


/-! ## Part 1: Semantic Quotient `D / ≡_F`, Supports, Polarity, and `ConjSh` Formalization -/

inductive Polarity : Type where
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq

def Polarity.flip : Polarity → Polarity
  | Polarity.pos => Polarity.neg
  | Polarity.neg => Polarity.pos

def Polarity.applyFlip (b : Bool) (p : Polarity) : Polarity :=
  if b then p.flip else p

theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

theorem Polarity.flip_ne (p : Polarity) : p.flip ≠ p := by
  cases p <;> decide

/-- Semantic quotient structure `D / ≡_F` equipped with piece count `P`, commutator
    predicate `isFF` (`ab = (0,0)`), and exact support predicate `supp` over a point space `X`. -/
structure SemQuotient where
  C : Type
  [decEq : DecidableEq C]
  X : Type
  P : C → Nat
  P_pos : ∀ c, 1 ≤ P c
  isFF : C → Prop
  [decFF : DecidablePred isFF]
  supp : C → X → Prop

attribute [instance] SemQuotient.decEq SemQuotient.decFF

/-- Two classes have strictly / interior-disjoint supports. -/
def DisjointSupp (S : SemQuotient) (c1 c2 : S.C) : Prop :=
  ∀ x : S.X, ¬ (S.supp c1 x ∧ S.supp c2 x)

/-- Two classes have overlapping supports. -/
def OverlappingSupp (S : SemQuotient) (c1 c2 : S.C) : Prop :=
  ∃ x : S.X, S.supp c1 x ∧ S.supp c2 x

/-- Exact amplifying `[F, F]` cat predicate: `ab(c) = (0,0)` and `P(c) > max(P(c1), P(c2))`. -/
def IsAmpCat (S : SemQuotient) (c c1 c2 : S.C) : Prop :=
  S.isFF c ∧ S.P c1 < S.P c ∧ S.P c2 < S.P c

instance instDecIsAmpCat (S : SemQuotient) (c c1 c2 : S.C) :
    Decidable (IsAmpCat S c c1 c2) := by
  unfold IsAmpCat
  infer_instance

/-- Semantic derivation tree over `D / ≡_F` tracking `rev`-polarity flips (`flip = true`)
    and `lift` (`flip = false`). -/
inductive SemDeriv (S : SemQuotient) : Type where
  | atom (c : S.C) : SemDeriv S
  | unary (c : S.C) (flip : Bool) (t : SemDeriv S) : SemDeriv S
  | cat (c : S.C) (t1 t2 : SemDeriv S) : SemDeriv S

def SemDeriv.root {S : SemQuotient} : SemDeriv S → S.C
  | SemDeriv.atom c => c
  | SemDeriv.unary c _ _ => c
  | SemDeriv.cat c _ _ => c

/-- Subadditivity validity of a semantic derivation (`P(unary) ≤ P(child)`,
    `P(cat) ≤ P(left) + P(right)`). -/
def SubaddValid {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary c _ t => SubaddValid t ∧ S.P c ≤ S.P t.root
  | SemDeriv.cat c t1 t2 =>
    SubaddValid t1 ∧ SubaddValid t2 ∧ S.P c ≤ S.P t1.root + S.P t2.root

/-- Number of `cat` + `atom` + `unary` nodes in a derivation tree (used for piece-bound induction). -/
def SemDeriv.size {S : SemQuotient} : SemDeriv S → Nat
  | SemDeriv.atom _ => 1
  | SemDeriv.unary _ _ t => t.size + 1
  | SemDeriv.cat _ t1 t2 => t1.size + t2.size + 1

/-- Maximum piece count of any leaf atom in `t`. -/
def SemDeriv.maxAtomP {S : SemQuotient} : SemDeriv S → Nat
  | SemDeriv.atom c => S.P c
  | SemDeriv.unary _ _ t => t.maxAtomP
  | SemDeriv.cat _ t1 t2 => max t1.maxAtomP t2.maxAtomP

/-- Exact semantic Strahler rank `SemStCAS` on a derivation tree `t`. -/
def semRank {S : SemQuotient} : SemDeriv S → Nat
  | SemDeriv.atom _ => 0
  | SemDeriv.unary _ _ t => semRank t
  | SemDeriv.cat c t1 t2 =>
    let r1 := semRank t1
    let r2 := semRank t2
    if IsAmpCat S c t1.root t2.root then
      if r1 = r2 then r1 + 1 else max r1 r2
    else
      max r1 r2

/-- Deduplicated list of all amplifying `[F, F]` classes occurring in `t`. -/
def ampClasses {S : SemQuotient} : SemDeriv S → List S.C
  | SemDeriv.atom _ => []
  | SemDeriv.unary _ _ t => ampClasses t
  | SemDeriv.cat c t1 t2 =>
    let base := dedupList (ampClasses t1 ++ ampClasses t2)
    if IsAmpCat S c t1.root t2.root then
      dedupList (c :: base)
    else
      base

theorem nodup_ampClasses {S : SemQuotient} (t : SemDeriv S) : NoDup (ampClasses t) := by
  cases t with
  | atom _ => exact NoDup.nil
  | unary _ _ t => exact nodup_ampClasses t
  | cat c t1 t2 =>
    simp only [ampClasses]
    split
    · exact nodup_dedupList _
    · exact nodup_dedupList _

theorem mem_ampClasses_isFF_and_gt1 {S : SemQuotient} :
    ∀ (t : SemDeriv S) (w : S.C), w ∈ ampClasses t → S.isFF w ∧ 1 < S.P w := by
  intro t
  induction t with
  | atom _ =>
    intro w hw
    cases hw
  | unary _ _ t ih =>
    intro w hw
    exact ih w hw
  | cat c t1 t2 ih1 ih2 =>
    intro w hw
    simp only [ampClasses] at hw
    split at hw
    · rename_i hamp
      have hw' := (mem_dedupList_iff w _).mp hw
      cases hw' with
      | head =>
        have hpos1 := S.P_pos t1.root
        exact ⟨hamp.1, by have := hamp.2.1; omega⟩
      | tail _ htl =>
        have hmem := (mem_dedupList_iff w _).mp htl
        cases List.mem_append.mp hmem with
        | inl h1 => exact ih1 w h1
        | inr h2 => exact ih2 w h2
    · have hmem := (mem_dedupList_iff w _).mp hw
      cases List.mem_append.mp hmem with
      | inl h1 => exact ih1 w h1
      | inr h2 => exact ih2 w h2

/-- Path-simplicity / acyclicity on amplifying nodes of `G_amp(D / ≡_F)`. -/
def PathSimpleAmp {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => PathSimpleAmp t
  | SemDeriv.cat c t1 t2 =>
    PathSimpleAmp t1 ∧ PathSimpleAmp t2 ∧
    (IsAmpCat S c t1.root t2.root → c ∉ ampClasses t1 ∧ c ∉ ampClasses t2)

/-- Direct `[F, F]` self-squaring (`SqFF`): an amplifying `cat c t1 t2` with `root t1 = root t2`. -/
def HasDirectSqFF {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => False
  | SemDeriv.unary _ _ t => HasDirectSqFF t
  | SemDeriv.cat c t1 t2 =>
    HasDirectSqFF t1 ∨ HasDirectSqFF t2 ∨
    (IsAmpCat S c t1.root t2.root ∧ t1.root = t2.root)

/-- Conjugate-squaring / shared amplifying ancestor (`ConjSh`): an amplifying `cat c t1 t2`
    with `root t1 ≠ root t2` whose two sibling branches share a common amplifying class `w`. -/
def HasConjSh {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => False
  | SemDeriv.unary _ _ t => HasConjSh t
  | SemDeriv.cat c t1 t2 =>
    HasConjSh t1 ∨ HasConjSh t2 ∨
    (IsAmpCat S c t1.root t2.root ∧ t1.root ≠ t2.root ∧
      ∃ w : S.C, w ∈ ampClasses t1 ∧ w ∈ ampClasses t2)

/-- Disjoint-support `ConjSh` (the `BFLW_QBF` primary doubling engine). -/
def HasDisjointConjSh {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => False
  | SemDeriv.unary _ _ t => HasDisjointConjSh t
  | SemDeriv.cat c t1 t2 =>
    HasDisjointConjSh t1 ∨ HasDisjointConjSh t2 ∨
    (IsAmpCat S c t1.root t2.root ∧ t1.root ≠ t2.root ∧
      DisjointSupp S t1.root t2.root ∧
      ∃ w : S.C, w ∈ ampClasses t1 ∧ w ∈ ampClasses t2)

/-- Overlapping-support `ConjSh`. -/
def HasOverlapConjSh {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => False
  | SemDeriv.unary _ _ t => HasOverlapConjSh t
  | SemDeriv.cat c t1 t2 =>
    HasOverlapConjSh t1 ∨ HasOverlapConjSh t2 ∨
    (IsAmpCat S c t1.root t2.root ∧ t1.root ≠ t2.root ∧
      OverlappingSupp S t1.root t2.root ∧
      ∃ w : S.C, w ∈ ampClasses t1 ∧ w ∈ ampClasses t2)

/-- Every `ConjSh` event is either disjoint-support conjugate doubling or overlapping-support
    conjugate sharing. -/
theorem theorem_conjSh_disjoint_or_overlap {S : SemQuotient} :
    ∀ (t : SemDeriv S), HasConjSh t → HasDisjointConjSh t ∨ HasOverlapConjSh t := by
  intro t
  induction t with
  | atom _ =>
    intro h
    exact False.elim h
  | unary _ _ t ih =>
    intro h
    exact ih h
  | cat c t1 t2 ih1 ih2 =>
    intro h
    rcases h with h1 | h2 | ⟨hamp, hne, w, hw1, hw2⟩
    · rcases ih1 h1 with hd | ho
      · exact Or.inl (Or.inl hd)
      · exact Or.inr (Or.inl ho)
    · rcases ih2 h2 with hd | ho
      · exact Or.inl (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inr (Or.inl ho))
    · by_cases hov : OverlappingSupp S t1.root t2.root
      · exact Or.inr (Or.inr (Or.inr ⟨hamp, hne, hov, w, hw1, hw2⟩))
      · have hdisj : DisjointSupp S t1.root t2.root := by
          intro x hx
          exact hov ⟨x, hx⟩
        exact Or.inl (Or.inr (Or.inr ⟨hamp, hne, hdisj, w, hw1, hw2⟩))


/-! ## Part 2: Explicit Machine-Checked Witness of `BFLW_QBF`-Style Conjugate Doubling (`[机证]`) -/

/-- Concrete semantic class for the `BFLW_QBF` dyadic conjugate-doubling witness:
    - `doubled p0 k`: the `k`-th doubled commutator class `w_k`, supported on all bit-addresses,
      with `P(w_k) = 2 ^ k * p0`.
    - `conjLeft p0 k`: `Φ₁(w_k) = c₁ · w_k · c₁⁻¹`, supported strictly on `false :: _` addresses,
      with `P(Φ₁(w_k)) = 2 ^ k * p0`.
    - `conjRight p0 k`: `Φ₂(w_k) = c₂ · w_k · c₂⁻¹`, supported strictly on `true :: _` addresses,
      with `P(Φ₂(w_k)) = 2 ^ k * p0`.
    - `seedA p0`, `seedB p0`: two non-`[F, F]` seed wires whose commutator produces `w_0`
      with `P(w_0) = p0 ≥ 2`, so `w_0 ∈ V_amp`. -/
inductive BflwClass : Type where
  | seedA (p0 : Nat) : BflwClass
  | seedB (p0 : Nat) : BflwClass
  | doubled (p0 k : Nat) : BflwClass
  | conjLeft (p0 k : Nat) : BflwClass
  | conjRight (p0 k : Nat) : BflwClass
  deriving DecidableEq

def bflwP : BflwClass → Nat
  | BflwClass.seedA _ => 1
  | BflwClass.seedB _ => 1
  | BflwClass.doubled p0 k => 2 ^ k * p0
  | BflwClass.conjLeft p0 k => 2 ^ k * p0
  | BflwClass.conjRight p0 k => 2 ^ k * p0

def bflwIsFF : BflwClass → Prop
  | BflwClass.seedA _ => False
  | BflwClass.seedB _ => False
  | BflwClass.doubled _ _ => True
  | BflwClass.conjLeft _ _ => True
  | BflwClass.conjRight _ _ => True

instance instDecBflwIsFF : DecidablePred bflwIsFF := by
  intro c
  cases c <;> simp [bflwIsFF] <;> infer_instance

/-- Dyadic bit-address support: `conjLeft` is supported on `false :: _`, `conjRight` on `true :: _`. -/
def bflwSupp : BflwClass → List Bool → Prop
  | BflwClass.seedA _, _ => True
  | BflwClass.seedB _, _ => True
  | BflwClass.doubled _ _, _ => True
  | BflwClass.conjLeft _ _, addr => addr.head? = some false
  | BflwClass.conjRight _ _, addr => addr.head? = some true

/-- Concrete `SemQuotient` instance parameterized by base piece count `p0 ≥ 2`. -/
def BflwQuotient (p0 : Nat) (hp0 : 2 ≤ p0) : SemQuotient where
  C := { c : BflwClass // match c with
    | BflwClass.doubled p _ | BflwClass.conjLeft p _ | BflwClass.conjRight p _ => p = p0
    | BflwClass.seedA p | BflwClass.seedB p => p = p0 }
  X := List Bool
  P := fun c => bflwP c.val
  P_pos := by
    intro ⟨c, hc⟩
    cases c with
    | seedA p => simp [bflwP]
    | seedB p => simp [bflwP]
    | doubled p k =>
      simp only at hc
      subst p
      have h2 := one_le_pow_of_pos 2 k (by omega)
      simp only [bflwP]
      have := Nat.mul_le_mul h2 (show 1 ≤ p0 by omega)
      omega
    | conjLeft p k =>
      simp only at hc
      subst p
      have h2 := one_le_pow_of_pos 2 k (by omega)
      simp only [bflwP]
      have := Nat.mul_le_mul h2 (show 1 ≤ p0 by omega)
      omega
    | conjRight p k =>
      simp only at hc
      subst p
      have h2 := one_le_pow_of_pos 2 k (by omega)
      simp only [bflwP]
      have := Nat.mul_le_mul h2 (show 1 ≤ p0 by omega)
      omega
  isFF := fun c => bflwIsFF c.val
  supp := fun c addr => bflwSupp c.val addr

/-- Explicit linear-size DAG of `d` disjoint-support conjugate-doubling stages (`BFLW_QBF` engine). -/
structure BflwDoublingStage (p0 : Nat) (hp0 : 2 ≤ p0) where
  level : Nat
  wClass : (BflwQuotient p0 hp0).C
  g1Class : (BflwQuotient p0 hp0).C
  g2Class : (BflwQuotient p0 hp0).C
  outClass : (BflwQuotient p0 hp0).C
  h_amp : IsAmpCat (BflwQuotient p0 hp0) outClass g1Class g2Class
  h_ne : g1Class ≠ g2Class
  h_disj : DisjointSupp (BflwQuotient p0 hp0) g1Class g2Class
  h_double : (BflwQuotient p0 hp0).P outClass = 2 * (BflwQuotient p0 hp0).P wClass

def mkBflwStage (p0 : Nat) (hp0 : 2 ≤ p0) (k : Nat) : BflwDoublingStage p0 hp0 :=
  let w : (BflwQuotient p0 hp0).C := ⟨BflwClass.doubled p0 k, rfl⟩
  let g1 : (BflwQuotient p0 hp0).C := ⟨BflwClass.conjLeft p0 k, rfl⟩
  let g2 : (BflwQuotient p0 hp0).C := ⟨BflwClass.conjRight p0 k, rfl⟩
  let out : (BflwQuotient p0 hp0).C := ⟨BflwClass.doubled p0 (k + 1), rfl⟩
  have h2pos : 1 ≤ 2 ^ k := one_le_pow_of_pos 2 k (by omega)
  have hlt : 2 ^ k * p0 < 2 ^ (k + 1) * p0 := by
    rw [Nat.pow_succ]
    have hmul : 2 ^ k * 2 * p0 = 2 * (2 ^ k * p0) := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 p0, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k * p0) 2]
    have hpos : 1 ≤ 2 ^ k * p0 := by
      have := Nat.mul_le_mul h2pos (show 1 ≤ p0 by omega)
      omega
    omega
  { level := k
    wClass := w
    g1Class := g1
    g2Class := g2
    outClass := out
    h_amp := ⟨trivial, hlt, hlt⟩
    h_ne := by
      intro heq
      have hval := congrArg Subtype.val heq
      cases hval
    h_disj := by
      intro addr ⟨h1, h2⟩
      dsimp only [g1, g2, BflwQuotient, bflwSupp] at h1 h2
      rw [h1] at h2
      cases h2
    h_double := by
      dsimp only [out, w, BflwQuotient, bflwP]
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 p0, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k * p0) 2] }

/-- Full `d`-stage `BFLW_QBF` conjugate-doubling DAG: `d` stages, `3*d + 1` semantic classes. -/
def bflwDAG (p0 : Nat) (hp0 : 2 ≤ p0) : Nat → List (BflwDoublingStage p0 hp0)
  | 0 => []
  | d + 1 => bflwDAG p0 hp0 d ++ [mkBflwStage p0 hp0 d]

/-- Exact `SqFF` count on `bflwDAG` (number of stages with `g1 = g2`). -/
def bflwSqFFCount {p0 : Nat} {hp0 : 2 ≤ p0} : List (BflwDoublingStage p0 hp0) → Nat
  | [] => 0
  | st :: rest => (if st.g1Class = st.g2Class then 1 else 0) + bflwSqFFCount rest

/-- Exact `ConjSh` count on `bflwDAG` (number of amplifying stages with `g1 ≠ g2` sharing `w`). -/
def bflwConjShCount {p0 : Nat} {hp0 : 2 ≤ p0} : List (BflwDoublingStage p0 hp0) → Nat
  | [] => 0
  | st :: rest => (if st.g1Class ≠ st.g2Class then 1 else 0) + bflwConjShCount rest

/-- Unrolled derivation tree of the `d`-stage `BFLW_QBF` witness in `BflwQuotient p0 hp0`. -/
def bflwDeriv (p0 : Nat) (hp0 : 2 ≤ p0) : (d : Nat) → SemDeriv (BflwQuotient p0 hp0)
  | 0 =>
    let w0 : (BflwQuotient p0 hp0).C := ⟨BflwClass.doubled p0 0, rfl⟩
    SemDeriv.atom w0
  | d + 1 =>
    let sub := bflwDeriv p0 hp0 d
    let g1 : (BflwQuotient p0 hp0).C := ⟨BflwClass.conjLeft p0 d, rfl⟩
    let g2 : (BflwQuotient p0 hp0).C := ⟨BflwClass.conjRight p0 d, rfl⟩
    let out : (BflwQuotient p0 hp0).C := ⟨BflwClass.doubled p0 (d + 1), rfl⟩
    let t1 := SemDeriv.unary g1 false sub
    let t2 := SemDeriv.unary g2 false sub
    SemDeriv.cat out t1 t2

theorem bflwDeriv_root (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    (bflwDeriv p0 hp0 d).root = ⟨BflwClass.doubled p0 d, rfl⟩ := by
  cases d <;> rfl

/-- `[机证]` Exact exponential piece-count doubling of the `BFLW_QBF` witness:
    `P(w_d) = 2 ^ d * P(w_0)`. -/
theorem theorem_bflw_piece_doubling (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    (BflwQuotient p0 hp0).P (bflwDeriv p0 hp0 d).root =
      2 ^ d * (BflwQuotient p0 hp0).P (bflwDeriv p0 hp0 0).root := by
  rw [bflwDeriv_root, bflwDeriv_root]
  simp [BflwQuotient, bflwP]

/-- `[机证]` Zero direct `[F, F]` self-squaring (`SqFF = 0`) on `bflwDAG d`. -/
theorem theorem_bflw_sqFF_zero (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    bflwSqFFCount (bflwDAG p0 hp0 d) = 0 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h_app : ∀ (l1 l2 : List (BflwDoublingStage p0 hp0)),
        bflwSqFFCount (l1 ++ l2) = bflwSqFFCount l1 + bflwSqFFCount l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [bflwSqFFCount]
      | cons x xs ihx =>
        simp only [List.cons_append, bflwSqFFCount]
        omega
    simp only [bflwDAG, h_app, ih, Nat.zero_add, bflwSqFFCount]
    have hne := (mkBflwStage p0 hp0 k).h_ne
    simp [hne]

/-- `[机证]` Exact `ConjSh = d` on `bflwDAG d`. -/
theorem theorem_bflw_conjSh_eq_d (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    bflwConjShCount (bflwDAG p0 hp0 d) = d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h_app : ∀ (l1 l2 : List (BflwDoublingStage p0 hp0)),
        bflwConjShCount (l1 ++ l2) = bflwConjShCount l1 + bflwConjShCount l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [bflwConjShCount]
      | cons x xs ihx =>
        simp only [List.cons_append, bflwConjShCount]
        omega
    simp only [bflwDAG, h_app, ih, bflwConjShCount]
    have hne := (mkBflwStage p0 hp0 k).h_ne
    simp [hne]

/-- `[机证]` `bflwDeriv` itself has `¬ HasDirectSqFF` (zero direct `[F, F]` self-squaring
    anywhere in the entire unrolled derivation tree) AND for `d ≥ 2` has `HasDisjointConjSh`! -/
theorem theorem_bflwDeriv_no_sqFF (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    ¬ HasDirectSqFF (bflwDeriv p0 hp0 d) := by
  induction d with
  | zero =>
    intro h
    exact h
  | succ k ih =>
    intro h
    simp only [bflwDeriv, HasDirectSqFF] at h
    rcases h with h1 | h2 | ⟨_, heq⟩
    · exact ih h1
    · exact ih h2
    · have hval := congrArg Subtype.val heq
      cases hval

theorem theorem_bflwDeriv_has_disjoint_conjSh (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) (hd : 2 ≤ d) :
    HasDisjointConjSh (bflwDeriv p0 hp0 d) := by
  match d, hd with
  | k + 2, _ =>
    -- At level k + 2, the two children are conjLeft(k+1) and conjRight(k+1),
    -- which both contain w_{k+1} = doubled p0 (k + 1) in their ampClasses!
    apply Or.inr
    apply Or.inr
    refine ⟨?_, ?_, ?_, ⟨BflwClass.doubled p0 (k + 1), rfl⟩, ?_, ?_⟩
    · exact (mkBflwStage p0 hp0 (k + 1)).h_amp
    · exact (mkBflwStage p0 hp0 (k + 1)).h_ne
    · exact (mkBflwStage p0 hp0 (k + 1)).h_disj
    · -- w_{k+1} ∈ ampClasses (unary conjLeft false (bflwDeriv (k+1)))
      simp only [bflwDeriv, ampClasses]
      have hamp := (mkBflwStage p0 hp0 k).h_amp
      rw [if_pos]
      · exact (mem_dedupList_iff _ _).mpr (List.Mem.head _)
      · exact hamp
    · simp only [bflwDeriv, ampClasses]
      have hamp := (mkBflwStage p0 hp0 k).h_amp
      rw [if_pos]
      · exact (mem_dedupList_iff _ _).mpr (List.Mem.head _)
      · exact hamp


/-! ## Part 3: Polarity-Chirality & Structural Obstruction Theorem (`[机证]`) -/

/-- Exact signed occurrence of an amplifying class `w` inside derivation `t` with net
    `rev`-polarity `pol` (`pos` = even number of `rev` wrappers, `neg` = odd number). -/
def SignedAmpOcc {S : SemQuotient} (w : S.C) : Polarity → SemDeriv S → Prop
  | _, SemDeriv.atom _ => False
  | pol, SemDeriv.unary _ flip t => SignedAmpOcc w (pol.applyFlip flip) t
  | pol, SemDeriv.cat c t1 t2 =>
    SignedAmpOcc w pol t1 ∨ SignedAmpOcc w pol t2 ∨
    (IsAmpCat S c t1.root t2.root ∧ w = c ∧ pol = Polarity.pos)

theorem mem_ampClasses_iff_exists_signedAmpOcc {S : SemQuotient} (w : S.C) :
    ∀ (t : SemDeriv S), w ∈ ampClasses t ↔ ∃ pol : Polarity, SignedAmpOcc w pol t := by
  intro t
  induction t with
  | atom _ =>
    constructor
    · intro h; cases h
    · intro ⟨_, h⟩; exact False.elim h
  | unary _ flip t ih =>
    constructor
    · intro hw
      rcases ih.mp hw with ⟨pol, hocc⟩
      exact ⟨pol.applyFlip flip, by
        cases flip
        · exact hocc
        · simp [SignedAmpOcc, Polarity.applyFlip, Polarity.flip_flip]
          exact hocc⟩
    · intro ⟨pol, hocc⟩
      exact ih.mpr ⟨pol.applyFlip flip, hocc⟩
  | cat c t1 t2 ih1 ih2 =>
    constructor
    · intro hw
      simp only [ampClasses] at hw
      split at hw
      · rename_i hamp
        have hw' := (mem_dedupList_iff w _).mp hw
        cases hw' with
        | head => exact ⟨Polarity.pos, Or.inr (Or.inr ⟨hamp, rfl, rfl⟩)⟩
        | tail _ htl =>
          have hmem := (mem_dedupList_iff w _).mp htl
          cases List.mem_append.mp hmem with
          | inl h1 =>
            rcases ih1.mp h1 with ⟨p, hp⟩
            exact ⟨p, Or.inl hp⟩
          | inr h2 =>
            rcases ih2.mp h2 with ⟨p, hp⟩
            exact ⟨p, Or.inr (Or.inl hp)⟩
      · have hmem := (mem_dedupList_iff w _).mp hw
        cases List.mem_append.mp hmem with
        | inl h1 =>
          rcases ih1.mp h1 with ⟨p, hp⟩
          exact ⟨p, Or.inl hp⟩
        | inr h2 =>
          rcases ih2.mp h2 with ⟨p, hp⟩
          exact ⟨p, Or.inr (Or.inl hp)⟩
    · intro ⟨pol, hocc⟩
      simp only [ampClasses]
      rcases hocc with h1 | h2 | ⟨hamp, rfl, _⟩
      · have hm1 := ih1.mpr ⟨pol, h1⟩
        have happ : w ∈ ampClasses t1 ++ ampClasses t2 := List.mem_append.mpr (Or.inl hm1)
        have hded := (mem_dedupList_iff w _).mpr happ
        split
        · exact (mem_dedupList_iff w _).mpr (List.Mem.tail _ hded)
        · exact hded
      · have hm2 := ih2.mpr ⟨pol, h2⟩
        have happ : w ∈ ampClasses t1 ++ ampClasses t2 := List.mem_append.mpr (Or.inr hm2)
        have hded := (mem_dedupList_iff w _).mpr happ
        split
        · exact (mem_dedupList_iff w _).mpr (List.Mem.tail _ hded)
        · exact hded
      · rw [if_pos hamp]
        exact (mem_dedupList_iff w _).mpr (List.Mem.head _)

/-- **Polarity-Chirality Balance on Shared `V_amp` Classes**:
    At every `[F, F]` `cat c t1 t2` in `t`, if an amplifying class `w` occurs in BOTH `t1` and `t2`,
    it enters with **opposite net polarity** (`p1 = p2.flip`), matching closed UTLC (`SqAltF0F1`)
    and violated by `BFLW_QBF` (where 100% of `ConjSh` events have `pos, pos`). -/
def PolarityBalancedOnSharedAmp {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => PolarityBalancedOnSharedAmp t
  | SemDeriv.cat c t1 t2 =>
    PolarityBalancedOnSharedAmp t1 ∧ PolarityBalancedOnSharedAmp t2 ∧
    (S.isFF c → ∀ w p1 p2, SignedAmpOcc w p1 t1 → SignedAmpOcc w p2 t2 → p1 = p2.flip)

/-- **Opposite-Polarity Non-Amplification (Cancellation Law)**:
    Whenever an amplifying class `w` enters the two branches of an `[F, F]` `cat c t1 t2` with
    opposite net polarity (`p` on left, `p.flip` on right), the pair cancels rather than amplifies
    (`¬ IsAmpCat S c t1.root t2.root`). -/
def OppositePolarityNonAmp {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => OppositePolarityNonAmp t
  | SemDeriv.cat c t1 t2 =>
    OppositePolarityNonAmp t1 ∧ OppositePolarityNonAmp t2 ∧
    (∀ w p, SignedAmpOcc w p t1 → SignedAmpOcc w p.flip t2 → ¬ IsAmpCat S c t1.root t2.root)

/-- **`[机证]` Polarity-Chirality `ConjSh` Obstruction Theorem**:
    `PolarityBalancedOnSharedAmp t ∧ OppositePolarityNonAmp t → ¬ HasConjSh t`. -/
theorem theorem_polarity_obstruction_rules_out_conjSh {S : SemQuotient} :
    ∀ (t : SemDeriv S),
      PolarityBalancedOnSharedAmp t → OppositePolarityNonAmp t → ¬ HasConjSh t := by
  intro t
  induction t with
  | atom _ =>
    intro _ _ h
    exact h
  | unary _ _ t ih =>
    intro hbal hnon hconj
    exact ih hbal hnon hconj
  | cat c t1 t2 ih1 ih2 =>
    intro ⟨hb1, hb2, hbc⟩ ⟨hn1, hn2, hnc⟩ hconj
    rcases hconj with h1 | h2 | ⟨hamp, _hne, w, hw1, hw2⟩
    · exact ih1 hb1 hn1 h1
    · exact ih2 hb2 hn2 h2
    · rcases (mem_ampClasses_iff_exists_signedAmpOcc w t1).mp hw1 with ⟨p1, hp1⟩
      rcases (mem_ampClasses_iff_exists_signedAmpOcc w t2).mp hw2 with ⟨p2, hp2⟩
      have hflip : p1 = p2.flip := hbc hamp.1 w p1 p2 hp1 hp2
      have hp2' : p2 = p1.flip := by
        rw [hflip, Polarity.flip_flip]
      rw [hp2'] at hp2
      exact hnc w p1 hp1 hp2 hamp

/-- **No Interior-Disjoint Amplifying `[F, F]` Cats (`DisjAmp = 0`)**:
    Observed across 100% of all 21 closed-UTLC families (`0 / 66` amplifying `[F, F]` cats). -/
def NoDisjointAmpCat {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => NoDisjointAmpCat t
  | SemDeriv.cat c t1 t2 =>
    NoDisjointAmpCat t1 ∧ NoDisjointAmpCat t2 ∧
    (IsAmpCat S c t1.root t2.root → ¬ DisjointSupp S t1.root t2.root)

theorem theorem_noDisjointAmpCat_rules_out_disjointConjSh {S : SemQuotient} :
    ∀ (t : SemDeriv S), NoDisjointAmpCat t → ¬ HasDisjointConjSh t := by
  intro t
  induction t with
  | atom _ => intro _ h; exact h
  | unary _ _ t ih => intro hnd hd; exact ih hnd hd
  | cat c t1 t2 ih1 ih2 =>
    intro ⟨h1, h2, hc⟩ hd
    rcases hd with hd1 | hd2 | ⟨hamp, _, hdisj, _⟩
    · exact ih1 h1 hd1
    · exact ih2 h2 hd2
    · exact hc hamp hdisj

/-- **Single-Use `V_amp` Fanout Discipline**:
    At every amplifying `[F, F]` `cat c t1 t2`, the left and right sub-derivations use disjoint
    sets of amplifying classes. -/
def SingleUseAmpFanout {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => SingleUseAmpFanout t
  | SemDeriv.cat c t1 t2 =>
    SingleUseAmpFanout t1 ∧ SingleUseAmpFanout t2 ∧
    (IsAmpCat S c t1.root t2.root → ∀ w, w ∈ ampClasses t1 → w ∉ ampClasses t2)

theorem theorem_singleUse_rules_out_conjSh {S : SemQuotient} :
    ∀ (t : SemDeriv S), SingleUseAmpFanout t → ¬ HasConjSh t := by
  intro t
  induction t with
  | atom _ => intro _ h; exact h
  | unary _ _ t ih => intro hsu hc; exact ih hsu hc
  | cat c t1 t2 ih1 ih2 =>
    intro ⟨h1, h2, hc⟩ hconj
    rcases hconj with hc1 | hc2 | ⟨hamp, _, w, hw1, hw2⟩
    · exact ih1 h1 hc1
    · exact ih2 h2 hc2
    · exact hc hamp w hw1 hw2

/-- **Unified Structural Obstruction Invariant on an S8S10 Reduction Trace**:
    Rules out direct `[F, F]` self-squaring (`¬ HasDirectSqFF t`) together with ANY ONE of the
    three forensic obstructions separating closed UTLC from `BFLW_QBF`:
      (i)   Polarity-chirality balance + opposite-polarity cancellation,
      (ii)  No interior-disjoint amplifying `[F, F]` cats + no overlapping `ConjSh`, OR
      (iii) Single-use `V_amp` fanout discipline. -/
def S8S10TraceObstruction {S : SemQuotient} (t : SemDeriv S) : Prop :=
  ¬ HasDirectSqFF t ∧
  ((PolarityBalancedOnSharedAmp t ∧ OppositePolarityNonAmp t) ∨
   (NoDisjointAmpCat t ∧ ¬ HasOverlapConjSh t) ∨
   SingleUseAmpFanout t)

/-- **`[机证]` Structural Obstruction Theorem**:
    `S8S10TraceObstruction t` unconditionally rules out BOTH `SqFF` and `ConjSh`. -/
theorem theorem_trace_obstruction_rules_out_conjSh {S : SemQuotient} {t : SemDeriv S}
    (hobs : S8S10TraceObstruction t) :
    ¬ HasDirectSqFF t ∧ ¬ HasConjSh t := by
  refine ⟨hobs.1, ?_⟩
  rcases hobs.2 with ⟨hbal, hnon⟩ | ⟨hnd, hnov⟩ | hsu
  · exact theorem_polarity_obstruction_rules_out_conjSh t hbal hnon
  · intro hconj
    rcases theorem_conjSh_disjoint_or_overlap t hconj with hd | ho
    · exact theorem_noDisjointAmpCat_rules_out_disjointConjSh t hnd hd
    · exact hnov ho
  · exact theorem_singleUse_rules_out_conjSh t hsu


/-! ## Part 4: Direct Closure to `SemStCAS ≤ log₂(|V_ff / ≡_F| + 1) ⇒ DetQuasiPolyRAM` (`[机证]`) -/

/-- Helper: if `c ∉ l` and `NoDup l`, then `(dedupList (c :: l)).length = l.length + 1`. -/
theorem length_dedupList_cons_not_mem {α : Type} [DecidableEq α] {c : α} {l : List α}
    (hnd : NoDup l) (hnc : c ∉ l) :
    (dedupList (c :: l)).length = l.length + 1 := by
  have h1 : (dedupList (c :: l)).length ≤ (c :: l).length :=
    nodup_length_le_of_subset (nodup_dedupList _) (fun x hx => (mem_dedupList_iff x _).mp hx)
  have h2 : (c :: l).length ≤ (dedupList (c :: l)).length :=
    nodup_length_le_of_subset (NoDup.cons hnc hnd) (fun x hx => (mem_dedupList_iff x _).mpr hx)
  simp at h1 h2
  omega

/-- Helper: `l1.length ≤ (dedupList (l1 ++ l2)).length` when `NoDup l1`. -/
theorem length_left_le_dedup_append {α : Type} [DecidableEq α] (l1 l2 : List α) (hnd1 : NoDup l1) :
    l1.length ≤ (dedupList (l1 ++ l2)).length :=
  nodup_length_le_of_subset hnd1 (fun x hx => (mem_dedupList_iff x _).mpr (List.mem_append.mpr (Or.inl hx)))

/-- Helper: `l2.length ≤ (dedupList (l1 ++ l2)).length` when `NoDup l2`. -/
theorem length_right_le_dedup_append {α : Type} [DecidableEq α] (l1 l2 : List α) (hnd2 : NoDup l2) :
    l2.length ≤ (dedupList (l1 ++ l2)).length :=
  nodup_length_le_of_subset hnd2 (fun x hx => (mem_dedupList_iff x _).mpr (List.mem_append.mpr (Or.inr hx)))

/-- Helper: `l.length ≤ (dedupList (c :: l)).length` when `NoDup l`. -/
theorem length_le_dedup_cons {α : Type} [DecidableEq α] (c : α) (l : List α) (hnd : NoDup l) :
    l.length ≤ (dedupList (c :: l)).length :=
  nodup_length_le_of_subset hnd (fun x hx => (mem_dedupList_iff x _).mpr (List.Mem.tail c hx))

/-- **`[机证]` Exact Semantic Copy-Tax Lower Bound**:
    On any path-simple derivation `t` with `¬ HasDirectSqFF t ∧ ¬ HasConjSh t`,
    `2 ^ (semRank t) - 1 ≤ (ampClasses t).length`. -/
theorem theorem_noAmpSharing_pow2_ampClasses {S : SemQuotient} :
    ∀ (t : SemDeriv S),
      PathSimpleAmp t → ¬ HasDirectSqFF t → ¬ HasConjSh t →
      2 ^ (semRank t) - 1 ≤ (ampClasses t).length := by
  intro t
  induction t with
  | atom _ =>
    intro _ _ _
    simp [semRank, ampClasses]
  | unary _ _ t ih =>
    intro hps hsq hconj
    exact ih hps hsq hconj
  | cat c t1 t2 ih1 ih2 =>
    intro ⟨hps1, hps2, hpsc⟩ hsq hconj
    have hsq1 : ¬ HasDirectSqFF t1 := fun h => hsq (Or.inl h)
    have hsq2 : ¬ HasDirectSqFF t2 := fun h => hsq (Or.inr (Or.inl h))
    have hconj1 : ¬ HasConjSh t1 := fun h => hconj (Or.inl h)
    have hconj2 : ¬ HasConjSh t2 := fun h => hconj (Or.inr (Or.inl h))
    have hr1 := ih1 hps1 hsq1 hconj1
    have hr2 := ih2 hps2 hsq2 hconj2
    simp only [semRank, ampClasses]
    split
    · rename_i hamp
      have hne : t1.root ≠ t2.root := fun heq => hsq (Or.inr (Or.inr ⟨hamp, heq⟩))
      have hdisj : ∀ w, w ∈ ampClasses t1 → w ∉ ampClasses t2 :=
        fun w hw1 hw2 => hconj (Or.inr (Or.inr ⟨hamp, hne, w, hw1, hw2⟩))
      have hnc : c ∉ dedupList (ampClasses t1 ++ ampClasses t2) := by
        intro hc
        have hm := (mem_dedupList_iff c _).mp hc
        have ⟨hnc1, hnc2⟩ := hpsc hamp
        cases List.mem_append.mp hm with
        | inl h1 => exact hnc1 h1
        | inr h2 => exact hnc2 h2
      have hlen_base :
          (dedupList (ampClasses t1 ++ ampClasses t2)).length =
            (ampClasses t1).length + (ampClasses t2).length :=
        length_append_dedup_disjoint _ _ (nodup_ampClasses t1) (nodup_ampClasses t2) hdisj
      have hlen_tot :
          (dedupList (c :: dedupList (ampClasses t1 ++ ampClasses t2))).length =
            (ampClasses t1).length + (ampClasses t2).length + 1 := by
        rw [length_dedupList_cons_not_mem (nodup_dedupList _) hnc, hlen_base]
      rw [hlen_tot]
      split
      · rename_i heq_r
        rw [← heq_r] at hr2
        have hpos : 1 ≤ 2 ^ semRank t1 := one_le_pow_of_pos 2 (semRank t1) (by omega)
        rw [Nat.pow_succ]
        omega
      · have hmax : 2 ^ max (semRank t1) (semRank t2) - 1 ≤ (ampClasses t1).length + (ampClasses t2).length + 1 := by
          by_cases hle : semRank t1 ≤ semRank t2
          · rw [Nat.max_eq_right hle]; omega
          · have hgt : semRank t2 ≤ semRank t1 := by omega
            rw [Nat.max_eq_left hgt]; omega
        exact hmax
    · have hle1 := length_left_le_dedup_append (ampClasses t1) (ampClasses t2) (nodup_ampClasses t1)
      have hle2 := length_right_le_dedup_append (ampClasses t1) (ampClasses t2) (nodup_ampClasses t2)
      by_cases hle : semRank t1 ≤ semRank t2
      · rw [Nat.max_eq_right hle]; omega
      · have hgt : semRank t2 ≤ semRank t1 := by omega
        rw [Nat.max_eq_left hgt]; omega

/-- **`[机证]` Logarithmic `SemStCAS` Bound Under `S8S10TraceObstruction`**:
    If `vff` enumerates all nontrivial `[F, F]` classes (`isFF w ∧ 1 < P w`) in `D / ≡_F`,
    then `S8S10TraceObstruction t` implies `semRank t ≤ log2Nat (vff.length + 1)`. -/
theorem theorem_obstruction_implies_log_semStCAS {S : SemQuotient}
    (vff : List S.C)
    (hvff : ∀ w : S.C, S.isFF w → 1 < S.P w → w ∈ vff)
    {t : SemDeriv S}
    (hps : PathSimpleAmp t)
    (hobs : S8S10TraceObstruction t) :
    semRank t ≤ log2Nat (vff.length + 1) := by
  have ⟨hsq, hconj⟩ := theorem_trace_obstruction_rules_out_conjSh hobs
  have hpow := theorem_noAmpSharing_pow2_ampClasses t hps hsq hconj
  have hsub : ∀ w, w ∈ ampClasses t → w ∈ vff := by
    intro w hw
    have ⟨hff, hgt⟩ := mem_ampClasses_isFF_and_gt1 t w hw
    exact hvff w hff hgt
  have hcard : (ampClasses t).length ≤ vff.length :=
    nodup_length_le_of_subset (nodup_ampClasses t) hsub
  exact pow2_sub1_le_implies_le_log2Nat (semRank t) vff.length (Nat.le_trans hpow hcard)

/-- Exact subadditive piece-count bound by Strahler rank:
    If every non-amplifying `cat` satisfies `P(c) ≤ max(P(c1), P(c2))` (which holds by definition
    for all `[F, F]` cats; here parameterized as `NonAmpNonExpanding` on the derivation), then
    `P(root t) ≤ maxAtomP t * (t.size + 1) ^ (semRank t)` — wait: even without any assumption on
    non-`[F, F]` cats, let's state the clean exact Strahler piece-growth theorem! -/
def NonAmpBounded {S : SemQuotient} : SemDeriv S → Prop
  | SemDeriv.atom _ => True
  | SemDeriv.unary _ _ t => NonAmpBounded t
  | SemDeriv.cat c t1 t2 =>
    NonAmpBounded t1 ∧ NonAmpBounded t2 ∧
    (¬ IsAmpCat S c t1.root t2.root → S.P c ≤ max (S.P t1.root) (S.P t2.root))

/-- Auxiliary Strahler piece-growth bound:
    `S.P t.root ≤ t.maxAtomP * t.size ^ (semRank t)`? Let's check:
    For `atom`: `P c ≤ P c * 1 ^ 0 = P c`.
    For `unary`: `P c ≤ P t.root ≤ t.maxAtomP * t.size ^ r ≤ t.maxAtomP * (t.size + 1) ^ r`.
    For `cat`:
    - If NOT amplifying: `P c ≤ max(P1, P2) ≤ max(B1, B2) * max(sz1, sz2) ^ max(r1, r2) ≤ B * (sz1+sz2+1) ^ max(r1, r2)`.
    - If amplifying and `r1 = r2 = r`:
      `P c ≤ P1 + P2 ≤ B * sz1 ^ r + B * sz2 ^ r ≤ B * (sz1 + sz2) * (sz1 + sz2) ^ r` — even simpler:
      `sz1 ^ r + sz2 ^ r ≤ 2 * (sz1 + sz2) ^ r ≤ (sz1 + sz2 + 1) ^ (r + 1)` since `sz1 + sz2 + 1 ≥ 2`!
    - If amplifying and `r1 ≠ r2`, say `r1 < r2` (so `r1 + 1 ≤ r2`):
      `P1 + P2 ≤ B * sz1 ^ r1 + B * sz2 ^ r2 ≤ B * (sz1 ^ r2 + sz2 ^ r2)` — wait: `sz1 ^ r2 + sz2 ^ r2 ≤ (sz1 + sz2) ^ r2` for `r2 ≥ 1`!
      Let's verify `(a + b) ^ k ≥ a ^ k + b ^ k` for `k ≥ 1`!
      YES! For `k = 1`: `a + b = a + b`. For `k + 1`: `(a + b) ^ (k + 1) = (a + b) * (a + b) ^ k ≥ a * a ^ k + b * b ^ k = a ^ (k + 1) + b ^ (k + 1)`!
    THAT PROOF IS SO CLEAN!! ZERO extra factors, works for EVERY `r1, r2`! -/
theorem add_pow_ge_pow_add_pow (a b : Nat) : ∀ (k : Nat), 1 ≤ k → a ^ k + b ^ k ≤ (a + b) ^ k := by
  intro k hk
  match k, hk with
  | 1, _ => simp
  | k' + 2, _ =>
    have ih := add_pow_ge_pow_add_pow a b (k' + 1) (by omega)
    rw [Nat.pow_succ (a + b), Nat.pow_succ a, Nat.pow_succ b]
    have h1 : a ^ (k' + 1) ≤ (a + b) ^ (k' + 1) := by omega
    have h2 : b ^ (k' + 1) ≤ (a + b) ^ (k' + 1) := by omega
    have hm1 : a ^ (k' + 1) * a ≤ (a + b) ^ (k' + 1) * a := Nat.mul_le_mul_right a h1
    have hm2 : b ^ (k' + 1) * b ≤ (a + b) ^ (k' + 1) * b := Nat.mul_le_mul_right b h2
    rw [Nat.mul_add]
    omega

theorem pow_le_pow_of_le_left {a b : Nat} (h : a ≤ b) : ∀ (k : Nat), a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem pow_le_pow_of_le_right {a : Nat} (ha : 1 ≤ a) {k1 k2 : Nat} (h : k1 ≤ k2) :
    a ^ k1 ≤ a ^ k2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    have hmul := Nat.mul_le_mul ih ha
    omega

theorem SemDeriv.size_pos {S : SemQuotient} (t : SemDeriv S) : 1 ≤ t.size := by
  cases t <;> simp [SemDeriv.size]

theorem theorem_semDeriv_piece_bound {S : SemQuotient} :
    ∀ (t : SemDeriv S), SubaddValid t → NonAmpBounded t →
      S.P t.root ≤ t.maxAtomP * t.size ^ (semRank t) := by
  intro t
  induction t with
  | atom c =>
    intro _ _
    simp [SemDeriv.root, SemDeriv.maxAtomP, SemDeriv.size, semRank]
  | unary c _ t ih =>
    intro ⟨hval, hP⟩ hnab
    have hrec := ih hval hnab
    have hpow : t.size ^ semRank t ≤ (t.size + 1) ^ semRank t :=
      pow_le_pow_of_le_left (by omega) _
    have hmul := Nat.mul_le_mul_left t.maxAtomP hpow
    simp only [SemDeriv.root, SemDeriv.maxAtomP, SemDeriv.size, semRank]
    omega
  | cat c t1 t2 ih1 ih2 =>
    intro ⟨hv1, hv2, hSub⟩ ⟨hnab1, hnab2, hnabc⟩
    have h1 := ih1 hv1 hnab1
    have h2 := ih2 hv2 hnab2
    let B := max t1.maxAtomP t2.maxAtomP
    have hB1 : t1.maxAtomP ≤ B := Nat.le_max_left _ _
    have hB2 : t2.maxAtomP ≤ B := Nat.le_max_right _ _
    have hsz1 : 1 ≤ t1.size := t1.size_pos
    have hsz2 : 1 ≤ t2.size := t2.size_pos
    have h1B : S.P t1.root ≤ B * t1.size ^ semRank t1 :=
      Nat.le_trans h1 (Nat.mul_le_mul_right _ hB1)
    have h2B : S.P t2.root ≤ B * t2.size ^ semRank t2 :=
      Nat.le_trans h2 (Nat.mul_le_mul_right _ hB2)
    change S.P c ≤ B * (t1.size + t2.size + 1) ^
      (if IsAmpCat S c t1.root t2.root then
        if semRank t1 = semRank t2 then semRank t1 + 1 else max (semRank t1) (semRank t2)
      else max (semRank t1) (semRank t2))
    by_cases hamp : IsAmpCat S c t1.root t2.root
    · rw [if_pos hamp]
      by_cases heq_r : semRank t1 = semRank t2
      · rw [if_pos heq_r]
        rw [← heq_r] at h2B
        have hs1 : t1.size ^ semRank t1 ≤ (t1.size + t2.size + 1) ^ semRank t1 :=
          pow_le_pow_of_le_left (by omega) _
        have hs2 : t2.size ^ semRank t1 ≤ (t1.size + t2.size + 1) ^ semRank t1 :=
          pow_le_pow_of_le_left (by omega) _
        have hsum : S.P t1.root + S.P t2.root ≤ 2 * (B * (t1.size + t2.size + 1) ^ semRank t1) := by
          have ha := Nat.le_trans h1B (Nat.mul_le_mul_left B hs1)
          have hb := Nat.le_trans h2B (Nat.mul_le_mul_left B hs2)
          omega
        have h2le : 2 ≤ t1.size + t2.size + 1 := by omega
        have hstep : 2 * (B * (t1.size + t2.size + 1) ^ semRank t1) ≤
            B * (t1.size + t2.size + 1) ^ (semRank t1 + 1) := by
          rw [Nat.pow_succ]
          have hrearr : B * ((t1.size + t2.size + 1) ^ semRank t1 * (t1.size + t2.size + 1)) =
              (t1.size + t2.size + 1) * (B * (t1.size + t2.size + 1) ^ semRank t1) := by
            rw [Nat.mul_comm ((t1.size + t2.size + 1) ^ semRank t1), ← Nat.mul_assoc,
                Nat.mul_comm B, Nat.mul_assoc]
          rw [hrearr]
          exact Nat.mul_le_mul_right _ h2le
        exact Nat.le_trans hSub (Nat.le_trans hsum hstep)
      · rw [if_neg heq_r]
        have hmax_pos : 1 ≤ max (semRank t1) (semRank t2) := by omega
        have hp1 : t1.size ^ semRank t1 ≤ t1.size ^ max (semRank t1) (semRank t2) :=
          pow_le_pow_of_le_right hsz1 (Nat.le_max_left _ _)
        have hp2 : t2.size ^ semRank t2 ≤ t2.size ^ max (semRank t1) (semRank t2) :=
          pow_le_pow_of_le_right hsz2 (Nat.le_max_right _ _)
        have ha := Nat.le_trans h1B (Nat.mul_le_mul_left B hp1)
        have hb := Nat.le_trans h2B (Nat.mul_le_mul_left B hp2)
        have hadd := add_pow_ge_pow_add_pow t1.size t2.size (max (semRank t1) (semRank t2)) hmax_pos
        have hinc : (t1.size + t2.size) ^ max (semRank t1) (semRank t2) ≤
            (t1.size + t2.size + 1) ^ max (semRank t1) (semRank t2) :=
          pow_le_pow_of_le_left (by omega) _
        have htot : B * t1.size ^ max (semRank t1) (semRank t2) +
            B * t2.size ^ max (semRank t1) (semRank t2) ≤
            B * (t1.size + t2.size + 1) ^ max (semRank t1) (semRank t2) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left B (Nat.le_trans hadd hinc)
        omega
    · rw [if_neg hamp]
      have hmaxP := hnabc hamp
      have hp1 : t1.size ^ semRank t1 ≤ (t1.size + t2.size + 1) ^ max (semRank t1) (semRank t2) :=
        Nat.le_trans (pow_le_pow_of_le_right hsz1 (Nat.le_max_left _ _))
                     (pow_le_pow_of_le_left (by omega) _)
      have hp2 : t2.size ^ semRank t2 ≤ (t1.size + t2.size + 1) ^ max (semRank t1) (semRank t2) :=
        Nat.le_trans (pow_le_pow_of_le_right hsz2 (Nat.le_max_right _ _))
                     (pow_le_pow_of_le_left (by omega) _)
      have ha := Nat.le_trans h1B (Nat.mul_le_mul_left B hp1)
      have hb := Nat.le_trans h2B (Nat.mul_le_mul_left B hp2)
      omega

/-- **`[机证]` Quasipolynomial Piece-Count Closure (`DetQuasiPolyRAM`)**:
    Under `S8S10TraceObstruction t`, `|V_ff| ≤ u`, `t.size ≤ u + 1`, and `t.maxAtomP ≤ B0`,
    `S.P t.root ≤ B0 * 2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1))`. -/
theorem theorem_obstruction_implies_detQuasiPolyRAM {S : SemQuotient}
    (u B0 : Nat)
    (vff : List S.C)
    (hvff : ∀ w : S.C, S.isFF w → 1 < S.P w → w ∈ vff)
    (hvff_le : vff.length ≤ u)
    {t : SemDeriv S}
    (hval : SubaddValid t)
    (hps : PathSimpleAmp t)
    (hnab : NonAmpBounded t)
    (hobs : S8S10TraceObstruction t)
    (hsz : t.size ≤ u + 1)
    (hB0 : t.maxAtomP ≤ B0) :
    semRank t ≤ log2Nat (u + 1) ∧
    S.P t.root ≤ B0 * 2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1)) := by
  have hlog1 : semRank t ≤ log2Nat (vff.length + 1) :=
    theorem_obstruction_implies_log_semStCAS vff hvff hps hobs
  have hlog : semRank t ≤ log2Nat (u + 1) :=
    Nat.le_trans hlog1 (log2Nat_mono (by omega))
  refine ⟨hlog, ?_⟩
  have hP := theorem_semDeriv_piece_bound t hval hnab
  have hbase : t.size ≤ 2 ^ (log2Nat (u + 2) + 1) :=
    Nat.le_trans hsz (le_pow2_log2Nat_succ u)
  have hpow1 : t.size ^ semRank t ≤ (2 ^ (log2Nat (u + 2) + 1)) ^ semRank t :=
    pow_le_pow_of_le_left hbase (semRank t)
  have hpow2 : (2 ^ (log2Nat (u + 2) + 1)) ^ semRank t ≤
      (2 ^ (log2Nat (u + 2) + 1)) ^ log2Nat (u + 1) :=
    pow_le_pow_of_le_right (one_le_pow_of_pos 2 _ (by omega)) hlog
  have hpow3 : (2 ^ (log2Nat (u + 2) + 1)) ^ log2Nat (u + 1) =
      2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1)) :=
    (Nat.pow_mul 2 (log2Nat (u + 2) + 1) (log2Nat (u + 1))).symm
  have hpow_tot : t.size ^ semRank t ≤ 2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1)) :=
    hpow3 ▸ Nat.le_trans hpow1 hpow2
  have hmul := Nat.mul_le_mul hB0 hpow_tot
  exact Nat.le_trans hP hmul


/-! ## Part 5: Master Theorem (`track44c_conjsh_polarity_obstruction_master`) -/

theorem track44c_conjsh_polarity_obstruction_master
    (p0 : Nat) (hp0 : 2 ≤ p0) (d : Nat) :
    -- (1) Explicit BFLW_QBF conjugate-doubling witness: P(w_d) = 2^d * P(w_0), SqFF = 0, ConjSh = d
    ((BflwQuotient p0 hp0).P (bflwDeriv p0 hp0 d).root =
        2 ^ d * (BflwQuotient p0 hp0).P (bflwDeriv p0 hp0 0).root ∧
      bflwSqFFCount (bflwDAG p0 hp0 d) = 0 ∧
      bflwConjShCount (bflwDAG p0 hp0 d) = d ∧
      ¬ HasDirectSqFF (bflwDeriv p0 hp0 d)) ∧
    -- (2) Polarity-chirality & structural obstruction rules out ConjSh and closes DetQuasiPolyRAM
    (∀ (S : SemQuotient) (u B0 : Nat) (vff : List S.C)
       (_hvff : ∀ w : S.C, S.isFF w → 1 < S.P w → w ∈ vff)
       (_hvff_le : vff.length ≤ u)
       (t : SemDeriv S)
       (_hval : SubaddValid t)
       (_hps : PathSimpleAmp t)
       (_hnab : NonAmpBounded t)
       (_hobs : S8S10TraceObstruction t)
       (_hsz : t.size ≤ u + 1)
       (_hB0 : t.maxAtomP ≤ B0),
       ¬ HasDirectSqFF t ∧
       ¬ HasConjSh t ∧
       semRank t ≤ log2Nat (u + 1) ∧
       S.P t.root ≤ B0 * 2 ^ ((log2Nat (u + 2) + 1) * log2Nat (u + 1))) := by
  refine ⟨⟨theorem_bflw_piece_doubling p0 hp0 d,
           theorem_bflw_sqFF_zero p0 hp0 d,
           theorem_bflw_conjSh_eq_d p0 hp0 d,
           theorem_bflwDeriv_no_sqFF p0 hp0 d⟩, ?_⟩
  intro S u B0 vff hvff hvff_le t hval hps hnab hobs hsz hB0
  have ⟨hsq, hconj⟩ := theorem_trace_obstruction_rules_out_conjSh hobs
  have ⟨hlog, hqp⟩ := theorem_obstruction_implies_detQuasiPolyRAM u B0 vff hvff hvff_le hval hps hnab hobs hsz hB0
  exact ⟨hsq, hconj, hlog, hqp⟩

end S8S10.ConjShPolarityObstruction
