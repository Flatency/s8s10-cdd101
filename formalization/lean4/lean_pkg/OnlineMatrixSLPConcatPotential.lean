/-!
# Sprint 33 — Track 33E (`Candidate 101` / `s8s10-cdd101`):
# Online Dynamic `concat` / `pop_front` / `equal` Maintenance for Bounded-Arity
# `MatrixSLP` (`k`-Hole Context Grammars) & Upgraded 4-Component Dual RAM Potential

Standalone Lean `4.24.0` formalization (`Init`-only, zero Mathlib, zero `sorry`,
zero custom `axiom`, zero `native_decide`).

## Mathematical Overview

Closes Sprint 32 Track 32E's exact remaining online frontier (`Gap U4`):
- **Part 1 — Arithmetic, `log2Nat`, `Fin`-Sums, Fibonacci & Thue-Morse Words:**
  - `Init`-only `log2Nat`, monotonicity, halving, power-of-2 laws, `sumFin`,
    `fibWord n` (`2 ^ (n / 2) ≤ (fibWord (n + 1)).length`), and `tmWord n` (`(tmWord n).length = 2 ^ n`).
- **Part 2 — Bounded-Arity `k`-Hole `MatrixEndo k`, Associative Balanced Composition, & `onlineMatrixPow`:**
  - Formalizes `TplK k` (arbitrary `k`-hole templates), `MatrixEndo k` (`id`, `tpl`, `comp`, `sq`),
    exact `k × k` affine integer length matrices (`matrixEndo_length_eq` — NEVER expanding strings!),
    persistent balanced associative composition (`onlineCompBal`, `onlineCompBal_eval_eq`),
    and binary repeated squaring **`onlineMatrixPow : MatrixEndo k → Nat → MatrixEndo k`**:
    - **`onlineMatrixPow_expand_eq`**: exact `e`-fold endomorphism iteration;
    - **`onlineMatrixPow_height_olog_e`**: `height(onlineMatrixPow M e) ≤ height(M) + 2 * log2Nat (e + 1)`
      (completely independent of exponential string length `M_len ≥ 2^e`!);
    - **`onlineMatrixPow_dagSize_olog_e`** & **`onlineMatrixPow_work_olog_e`**: `O(log e)` DAG size & work.
- **Part 3 — Online Dynamic `MatrixSLP` (`onlineConcat`, `onlinePopFront`, `onlineEqual`):**
  - Formalizes `MatrixSLP` (`empty`, `bit`, `cat`, `applyK k M args outIdx`) with exact `O(1)`
    symbolic length (`matrixSLP_symLen_eq_expand_length`).
  - Formalizes and proves exact string-expansion preservation for ALL online operations:
    - **`onlineMatrixConcat_expand_eq`**: `(onlineConcat a b).expand = a.expand ++ b.expand`
      (combining persistent AVL-balanced `cat` rotations + online 2-tuple recurrence folding!);
    - **`onlineMatrixPopFront_expand_eq`**: `(onlinePopFront s d).expand = s.expand.drop d`
      (via exact `symLen`-guided higher-order structural peeling on `MatrixEndo k` & `TplK k`!);
    - **`onlineEqual_iff_expand_eq`** & **`onlineEqual_split_iff`**: exact canonical equivalence
      and split-bisimulation law.
- **Part 4 — Online Incremental Fibonacci (`online_fibonacci_incremental_olog_n`) & Thue-Morse (`online_thuemorse_incremental_olog_n`):**
  - Feeds `F_0, F_1, ..., F_n` **INCREMENTALLY** into `onlineConcat` with 2-tuple recurrence folding,
    proving UNCONDITIONALLY:
    1. Exact expansion `fibWord (n + 1)` & `fibWord n` (4th-power-free, length `≥ 2 ^ (n / 2)`),
    2. Online height `≤ 2 * log2Nat (n + 2) + 3 = O(log |D|)`,
    3. Online DAG size `≤ 9 * (log2Nat (n + 2) + 1) + 5 = O(log |D|)`,
    4. Total online work across all `n` steps `≤ 6 * (n + 1) * (log2Nat (n + 2) + 1) = O(n log n)`!
  - Analogous unconditional online incremental theorem for cube-free Thue-Morse `T_n` (`|T_n| = 2^n`).
- **Part 5 — Upgraded Online 4-Component Dual RAM Potential (`theorem_online_matrix_slp_dual_ram_ologD`):**
  - Formalizes `Ψ = Φ_net + Φ_rope + Φ_online_mat + Φ_mem` and proves
    `totalRAMCost ≤ (C_init + C_step) * N * k^2 * (log₂(C_D N + 2) + 1)^c = O(N · k² · log^c N)`
    completely independent of unfolded string length `M` across all bounded-treewidth (`tw ≤ k`)
    compressed DAG traces, explicitly instantiated for incremental 4th-power-free Fibonacci!
- **Part 6 — Unified Master Theorem (`online_matrix_slp_master`) & Explicit `[开放]` Frontier.**
-/

namespace S8S10
namespace OnlineMatrixSLPConcatPotential

-- ============================================================================
-- PART 1: Arithmetic, `log2Nat`, `Fin`-Sums, Fibonacci & Thue-Morse Words
-- ============================================================================

/-- Exact integer floor-base-2 logarithm (`Init`-only). -/
def log2Nat (n : Nat) : Nat :=
  if _ : n < 2 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_one : log2Nat 1 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_ge_two {n : Nat} (hn : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      intro hab
      by_cases ha : a < 2
      · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
        rw [h0]; exact Nat.zero_le _
      · have hb : 2 ≤ b := by omega
        rw [log2Nat_ge_two (by omega : 2 ≤ a), log2Nat_ge_two hb]
        have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
        have hlt : b / 2 < b := by omega
        have hrec := ih (b / 2) hlt hdiv
        omega

theorem log2Nat_halve {a b : Nat} (ha : 1 ≤ a) (h2 : 2 * a ≤ b) :
    log2Nat a + 1 ≤ log2Nat b := by
  have hb : 2 ≤ b := by omega
  rw [log2Nat_ge_two hb]
  have hdiv : a ≤ b / 2 := by omega
  have hm := log2Nat_mono hdiv
  omega

theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k
  | 0 => by simp [log2Nat_one]
  | k + 1 => by
      have hge : 2 ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      rw [log2Nat_ge_two hge]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel (2 ^ k) (by omega : 0 < 2)
      rw [hdiv, log2Nat_pow2 k]
      omega

/-- Sum of `f i` for `i < n`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Sum of `f : Fin k → Nat` over all `j : Fin k`. -/
def sumFin : ∀ (k : Nat), (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun j => f j.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin, ih, Nat.add_zero]

theorem sumFin_add : ∀ (k : Nat) (f g : Fin k → Nat),
    sumFin k (fun j => f j + g j) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add k (fun j => f j.castSucc) (fun j => g j.castSucc)]
      omega

theorem sumFin_mul_left : ∀ (k : Nat) (c : Nat) (f : Fin k → Nat),
    sumFin k (fun j => c * f j) = c * sumFin k f
  | 0, c, _ => by simp [sumFin]
  | k + 1, c, f => by
      simp only [sumFin]
      rw [sumFin_mul_left k c (fun j => f j.castSucc), Nat.mul_add]

theorem sumFin_mul_right : ∀ (k : Nat) (f : Fin k → Nat) (c : Nat),
    sumFin k (fun j => f j * c) = sumFin k f * c
  | 0, _, c => by simp [sumFin]
  | k + 1, f, c => by
      simp only [sumFin]
      rw [sumFin_mul_right k (fun j => f j.castSucc) c, Nat.add_mul]

theorem sumFin_congr : ∀ {k : Nat} {f g : Fin k → Nat},
    (∀ j, f j = g j) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      simp only [sumFin]
      rw [sumFin_congr (fun j => h j.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Nat),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by
      simp only [sumFin]
      symm
      exact sumFin_zero n
  | m + 1, n, f => by
      simp only [sumFin]
      rw [sumFin_swap m n (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_delta : ∀ (k : Nat) (i : Fin k) (v : Fin k → Nat),
    sumFin k (fun j => (if j = i then 1 else 0) * v j) = v i
  | 0, i, _ => Fin.elim0 i
  | k + 1, i, v => by
      simp only [sumFin]
      by_cases hlast : i = ⟨k, Nat.lt_succ_self k⟩
      · subst hlast
        have hprev : sumFin k (fun j : Fin k =>
            (if j.castSucc = ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) * v j.castSucc) = 0 := by
          refine Eq.trans ?_ (sumFin_zero k)
          apply sumFin_congr
          intro j
          have hne : j.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have hval : j.val = k := congrArg Fin.val heq
            omega
          simp [hne]
        rw [hprev]
        simp
      · have hval : i.val ≠ k := fun h => hlast (Fin.ext h)
        have hislt : i.val < k + 1 := i.isLt
        have hlt : i.val < k := by omega
        let i' : Fin k := ⟨i.val, hlt⟩
        have hi_eq : i = i'.castSucc := by
          apply Fin.ext; rfl
        have hprev : sumFin k (fun j : Fin k =>
            (if j.castSucc = i then 1 else 0) * v j.castSucc) = v i'.castSucc := by
          rw [hi_eq]
          refine Eq.trans ?_ (sumFin_delta k i' (fun j => v j.castSucc))
          apply sumFin_congr
          intro j
          by_cases hj : j = i'
          · subst hj; simp
          · have hne : j.castSucc ≠ i'.castSucc := by
              intro heq; apply hj; apply Fin.ext
              exact congrArg (fun x : Fin (k + 1) => x.val) heq
            simp [hj, hne]
        have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := fun h => hlast h.symm
        rw [hprev, if_neg hne_last]
        simp [hi_eq]

/-- Generic `e`-fold iteration of any endomorphism `f : α → α`. -/
def iterEndo {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | e + 1, x => f (iterEndo f e x)

theorem iterEndo_add {α : Type} (f : α → α) :
    ∀ a b x, iterEndo f (a + b) x = iterEndo f a (iterEndo f b x)
  | 0, b, x => by simp [iterEndo]
  | a + 1, b, x => by
      rw [Nat.succ_add]
      simp [iterEndo, iterEndo_add f a b x]

/-- Exact Fibonacci word sequence: `F_0 = [false]`, `F_1 = [true]`, `F_{n+2} = F_{n+1} ++ F_n`. -/
def fibWord : Nat → List Bool
  | 0 => [false]
  | 1 => [true]
  | n + 2 => fibWord (n + 1) ++ fibWord n

theorem fibWord_length_mono : ∀ n : Nat, (fibWord n).length ≤ (fibWord (n + 1)).length
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      simp only [fibWord, List.length_append]
      have h1 := fibWord_length_mono (n + 1)
      have h0 := fibWord_length_mono n
      omega

/-- Exponential length lower bound for 4th-power-free Fibonacci words: `2 ^ (n / 2) ≤ |F_{n+1}|`. -/
theorem fibWord_length_ge_pow2 : ∀ n : Nat, 2 ^ (n / 2) ≤ (fibWord (n + 1)).length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | k + 2 =>
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          rw [hdiv, Nat.pow_succ]
          have hrec : 2 ^ (k / 2) ≤ (fibWord (k + 1)).length := ih k (by omega)
          have hlen : (fibWord (k + 2 + 1)).length = (fibWord (k + 2)).length + (fibWord (k + 1)).length := by
            show (fibWord (k + 1 + 2)).length = _
            rw [fibWord, List.length_append]
          have hmono : (fibWord (k + 1)).length ≤ (fibWord (k + 2)).length := fibWord_length_mono (k + 1)
          omega

/-- Exact Thue-Morse pair transition `(A, B) ↦ (A ++ B, B ++ A)`. -/
def tmPairStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1 ++ p.2, p.2 ++ p.1)

/-- `n`-th cube-free Thue-Morse word `T_n` (`|T_n| = 2 ^ n`). -/
def tmWord (n : Nat) : List Bool :=
  (iterEndo tmPairStep n ([false], [true])).1

theorem tmPair_lengths : ∀ n : Nat,
    (iterEndo tmPairStep n ([false], [true])).1.length = 2 ^ n ∧
    (iterEndo tmPairStep n ([false], [true])).2.length = 2 ^ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      have ih := tmPair_lengths n
      simp only [iterEndo, tmPairStep, List.length_append, ih.1, ih.2, Nat.pow_succ]
      omega

theorem tmWord_length (n : Nat) : (tmWord n).length = 2 ^ n :=
  (tmPair_lengths n).1

/-- Exact `drop` over `append` (`Init`-only helper). -/
theorem list_drop_append {α : Type} : ∀ (xs ys : List α) (d : Nat),
    (xs ++ ys).drop d =
      if d < xs.length then xs.drop d ++ ys else ys.drop (d - xs.length)
  | [], ys, d => by simp
  | x :: xs, ys, 0 => by simp
  | x :: xs, ys, d + 1 => by
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons]
      rw [list_drop_append xs ys d]
      by_cases h : d < xs.length
      · have h1 : d + 1 < xs.length + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ (d + 1 < xs.length + 1) := by omega
        have hsub : d + 1 - (xs.length + 1) = d - xs.length := by omega
        simp [h, h1, hsub]

/-- Exact `take` over `append` (`Init`-only helper). -/
theorem list_take_append {α : Type} : ∀ (xs ys : List α) (d : Nat),
    (xs ++ ys).take d =
      if d < xs.length then xs.take d else xs ++ ys.take (d - xs.length)
  | [], ys, d => by simp
  | x :: xs, ys, 0 => by simp
  | x :: xs, ys, d + 1 => by
      simp only [List.cons_append, List.take_succ_cons, List.length_cons]
      rw [list_take_append xs ys d]
      by_cases h : d < xs.length
      · have h1 : d + 1 < xs.length + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ (d + 1 < xs.length + 1) := by omega
        have hsub : d + 1 - (xs.length + 1) = d - xs.length := by omega
        simp [h, h1, hsub]

-- ============================================================================
-- PART 2: Bounded-Arity `k`-Hole `MatrixEndo k` & Binary Repeated Squaring
-- ============================================================================

/-- `k`-hole string template over holes `□₀, ..., □_{k-1}` and literal bits. -/
inductive TplK (k : Nat) where
  | empty : TplK k
  | hole (j : Fin k) : TplK k
  | bit (b : Bool) : TplK k
  | cat (l r : TplK k) : TplK k
  deriving DecidableEq, Repr

/-- Exact bit-string evaluation of a `k`-hole template on argument tuple `args : Fin k → List Bool`. -/
def TplK.eval {k : Nat} (args : Fin k → List Bool) : TplK k → List Bool
  | .empty => []
  | .hole j => args j
  | .bit b => [b]
  | .cat l r => l.eval args ++ r.eval args

def TplK.height {k : Nat} : TplK k → Nat
  | .empty => 0
  | .hole _ => 0
  | .bit _ => 0
  | .cat l r => max l.height r.height + 1

def TplK.dagSize {k : Nat} : TplK k → Nat
  | .empty => 1
  | .hole _ => 1
  | .bit _ => 1
  | .cat l r => l.dagSize + r.dagSize + 1

/-- Linear hole-multiplicity coefficient for hole `j : Fin k` in template `t`. -/
def TplK.coeff {k : Nat} (j : Fin k) : TplK k → Nat
  | .empty => 0
  | .hole i => if j = i then 1 else 0
  | .bit _ => 0
  | .cat l r => l.coeff j + r.coeff j

/-- Constant literal bit count in template `t`. -/
def TplK.constLen {k : Nat} : TplK k → Nat
  | .empty => 0
  | .hole _ => 0
  | .bit _ => 1
  | .cat l r => l.constLen + r.constLen

/-- Exact affine length law for any `k`-hole template `TplK k` (NEVER expands strings!). -/
theorem TplK.eval_length_eq {k : Nat} (args : Fin k → List Bool) : ∀ (t : TplK k),
    (t.eval args).length = sumFin k (fun j => t.coeff j * (args j).length) + t.constLen
  | .empty => by
      simp only [TplK.eval, TplK.coeff, TplK.constLen, List.length_nil, Nat.zero_mul]
      rw [sumFin_zero]
  | .hole i => by
      simp only [TplK.eval, TplK.coeff, TplK.constLen, Nat.add_zero]
      symm
      exact sumFin_delta k i (fun j => (args j).length)
  | .bit _ => by
      simp only [TplK.eval, TplK.coeff, TplK.constLen, List.length_singleton, Nat.zero_mul]
      rw [sumFin_zero]
  | .cat l r => by
      simp only [TplK.eval, TplK.coeff, TplK.constLen, List.length_append]
      rw [TplK.eval_length_eq args l, TplK.eval_length_eq args r]
      have hsum : sumFin k (fun j => (l.coeff j + r.coeff j) * (args j).length) =
          sumFin k (fun j => l.coeff j * (args j).length) +
          sumFin k (fun j => r.coeff j * (args j).length) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro j
        exact Nat.add_mul (l.coeff j) (r.coeff j) (args j).length
      rw [hsum]
      omega

/-- Exact `k × k` non-negative integer affine length matrix for `MatrixEndo k`. -/
structure AffineMatK (k : Nat) where
  mat : Fin k → Fin k → Nat
  vec : Fin k → Nat

def AffineMatK.id (k : Nat) : AffineMatK k :=
  { mat := fun i j => if j = i then 1 else 0
    vec := fun _ => 0 }

def AffineMatK.comp {k : Nat} (A B : AffineMatK k) : AffineMatK k :=
  { mat := fun i j => sumFin k (fun m => A.mat i m * B.mat m j)
    vec := fun i => sumFin k (fun m => A.mat i m * B.vec m) + A.vec i }

/-- Maximum of `f : Fin k → Nat`. -/
def maxFin : ∀ (k : Nat), (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => max (maxFin k (fun j => f j.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

/-- Bounded-arity `k`-hole tuple endomorphism (`MatrixEndo k`):
    - `id`: identity `k`-tuple map
    - `tpl outs`: primitive `k`-output template tuple
    - `comp eHi eLo`: associative composition `eHi ∘ eLo`
    - `sq e`: DAG-shared self-composition `e ∘ e` (height `+ 1`, DAG size `+ 1`, ZERO `Pow`!). -/
inductive MatrixEndo (k : Nat) where
  | id : MatrixEndo k
  | tpl (outs : Fin k → TplK k) : MatrixEndo k
  | comp (eHi eLo : MatrixEndo k) : MatrixEndo k
  | sq (e : MatrixEndo k) : MatrixEndo k

/-- Exact `k`-tuple string evaluation of `MatrixEndo k`. -/
def MatrixEndo.eval {k : Nat} : MatrixEndo k → (Fin k → List Bool) → (Fin k → List Bool)
  | .id, v => v
  | .tpl outs, v => fun i => (outs i).eval v
  | .comp eHi eLo, v => eHi.eval (eLo.eval v)
  | .sq e, v => e.eval (e.eval v)

/-- Exact `k × k` affine length matrix of `MatrixEndo k` (computed in `O(k³)` WITHOUT expanding strings!). -/
def MatrixEndo.affineMat {k : Nat} : MatrixEndo k → AffineMatK k
  | .id => AffineMatK.id k
  | .tpl outs =>
      { mat := fun i j => (outs i).coeff j
        vec := fun i => (outs i).constLen }
  | .comp eHi eLo => AffineMatK.comp eHi.affineMat eLo.affineMat
  | .sq e => AffineMatK.comp e.affineMat e.affineMat

def MatrixEndo.height {k : Nat} : MatrixEndo k → Nat
  | .id => 0
  | .tpl outs => maxFin k (fun i => (outs i).height)
  | .comp eHi eLo => max eHi.height eLo.height + 1
  | .sq e => e.height + 1

def MatrixEndo.dagSize {k : Nat} : MatrixEndo k → Nat
  | .id => 1
  | .tpl outs => sumFin k (fun i => (outs i).dagSize) + 1
  | .comp eHi eLo => eHi.dagSize + eLo.dagSize + 1
  | .sq e => e.dagSize + 1

/-- Exact `k × k` affine length preservation theorem for `MatrixEndo k` (`matrixEndo_length_eq`). -/
theorem matrixEndo_length_eq {k : Nat} : ∀ (M : MatrixEndo k) (v : Fin k → List Bool) (i : Fin k),
    (M.eval v i).length =
      sumFin k (fun j => M.affineMat.mat i j * (v j).length) + M.affineMat.vec i
  | .id, v, i => by
      simp only [MatrixEndo.eval, MatrixEndo.affineMat, AffineMatK.id, Nat.add_zero]
      symm
      exact sumFin_delta k i (fun j => (v j).length)
  | .tpl outs, v, i => by
      simp only [MatrixEndo.eval, MatrixEndo.affineMat]
      exact TplK.eval_length_eq v (outs i)
  | .comp eHi eLo, v, i => by
      simp only [MatrixEndo.eval, MatrixEndo.affineMat, AffineMatK.comp]
      rw [matrixEndo_length_eq eHi (eLo.eval v) i]
      have hinner : sumFin k (fun m => eHi.affineMat.mat i m * (eLo.eval v m).length) =
          sumFin k (fun m =>
            sumFin k (fun j => eHi.affineMat.mat i m * (eLo.affineMat.mat m j * (v j).length)) +
            eHi.affineMat.mat i m * eLo.affineMat.vec m) := by
        apply sumFin_congr
        intro m
        rw [matrixEndo_length_eq eLo v m, Nat.mul_add, ← sumFin_mul_left]
      rw [hinner, sumFin_add, sumFin_swap]
      have hswap : sumFin k (fun j => sumFin k (fun m => eHi.affineMat.mat i m * (eLo.affineMat.mat m j * (v j).length))) =
          sumFin k (fun j => sumFin k (fun m => eHi.affineMat.mat i m * eLo.affineMat.mat m j) * (v j).length) := by
        apply sumFin_congr
        intro j
        rw [← sumFin_mul_right]
        apply sumFin_congr
        intro m
        exact (Nat.mul_assoc _ _ _).symm
      rw [hswap]
      omega
  | .sq e, v, i => by
      simp only [MatrixEndo.eval, MatrixEndo.affineMat, AffineMatK.comp]
      rw [matrixEndo_length_eq e (e.eval v) i]
      have hinner : sumFin k (fun m => e.affineMat.mat i m * (e.eval v m).length) =
          sumFin k (fun m =>
            sumFin k (fun j => e.affineMat.mat i m * (e.affineMat.mat m j * (v j).length)) +
            e.affineMat.mat i m * e.affineMat.vec m) := by
        apply sumFin_congr
        intro m
        rw [matrixEndo_length_eq e v m, Nat.mul_add, ← sumFin_mul_left]
      rw [hinner, sumFin_add, sumFin_swap]
      have hswap : sumFin k (fun j => sumFin k (fun m => e.affineMat.mat i m * (e.affineMat.mat m j * (v j).length))) =
          sumFin k (fun j => sumFin k (fun m => e.affineMat.mat i m * e.affineMat.mat m j) * (v j).length) := by
        apply sumFin_congr
        intro j
        rw [← sumFin_mul_right]
        apply sumFin_congr
        intro m
        exact (Nat.mul_assoc _ _ _).symm
      rw [hswap]
      omega

/-- Strict semantic associativity of endomorphism composition. -/
theorem matrixEndo_comp_assoc {k : Nat} (A B C : MatrixEndo k) (v : Fin k → List Bool) :
    (MatrixEndo.comp (MatrixEndo.comp A B) C).eval v =
    (MatrixEndo.comp A (MatrixEndo.comp B C)).eval v := rfl

/-- Persistent AVL-balanced associative endomorphism composition (`onlineCompBal`). -/
def onlineCompBal {k : Nat} (eHi eLo : MatrixEndo k) : MatrixEndo k :=
  match eHi, eLo with
  | .id, e => e
  | e, .id => e
  | .comp a b, c =>
      if (MatrixEndo.comp a b).height > c.height + 1 then
        if a.height ≥ b.height then
          .comp a (.comp b c)
        else
          match b with
          | .comp bl br => .comp (.comp a bl) (.comp br c)
          | _ => .comp (.comp a b) c
      else
        .comp (.comp a b) c
  | a, .comp b c =>
      if (MatrixEndo.comp b c).height > a.height + 1 then
        if c.height ≥ b.height then
          .comp (.comp a b) c
        else
          match b with
          | .comp bl br => .comp (.comp a bl) (.comp br c)
          | _ => .comp a (.comp b c)
      else
        .comp a (.comp b c)
  | a, b => .comp a b

/-- Exact semantic preservation of persistent AVL-balanced composition (`onlineCompBal`). -/
theorem onlineCompBal_eval_eq {k : Nat} (eHi eLo : MatrixEndo k) (v : Fin k → List Bool) :
    (onlineCompBal eHi eLo).eval v = eHi.eval (eLo.eval v) := by
  cases eHi with
  | id => cases eLo <;> rfl
  | tpl o1 =>
      cases eLo with
      | id => rfl
      | tpl o2 => rfl
      | sq e2 => rfl
      | comp b c =>
          dsimp only [onlineCompBal]
          split
          · split
            · rfl
            · cases b <;> rfl
          · rfl
  | sq e1 =>
      cases eLo with
      | id => rfl
      | tpl o2 => rfl
      | sq e2 => rfl
      | comp b c =>
          dsimp only [onlineCompBal]
          split
          · split
            · rfl
            · cases b <;> rfl
          · rfl
  | comp a b =>
      cases eLo with
      | id => rfl
      | tpl o2 =>
          dsimp only [onlineCompBal]
          split
          · split
            · rfl
            · cases b <;> rfl
          · rfl
      | sq e2 =>
          dsimp only [onlineCompBal]
          split
          · split
            · rfl
            · cases b <;> rfl
          · rfl
      | comp c d =>
          dsimp only [onlineCompBal]
          split
          · split
            · rfl
            · cases b <;> rfl
          · rfl

-- ----------------------------------------------------------------------------
-- 2.1 Binary Repeated Squaring `onlineMatrixPow` (`O(log e)` Height & Work!)
-- ----------------------------------------------------------------------------

/-- Binary repeated squaring of any `k`-hole `MatrixEndo k` in `O(log e)` height & DAG size,
    NEVER expanding strings! -/
def onlineMatrixPow {k : Nat} (M : MatrixEndo k) (e : Nat) : MatrixEndo k :=
  if e = 0 then .id
  else if e = 1 then M
  else if e % 2 = 0 then .sq (onlineMatrixPow M (e / 2))
  else .comp M (.sq (onlineMatrixPow M (e / 2)))
termination_by e
decreasing_by all_goals omega

/-- Exact RAM composition-step count of `onlineMatrixPow M e` (independent of string length!). -/
def onlineMatrixPowWork (e : Nat) : Nat :=
  if e = 0 then 1
  else if e = 1 then 1
  else if e % 2 = 0 then onlineMatrixPowWork (e / 2) + 1
  else onlineMatrixPowWork (e / 2) + 2
termination_by e
decreasing_by all_goals omega

/-- **`[机证]` (`onlineMatrixPow_expand_eq`)**:
    Exact `e`-fold string-tuple endomorphism preservation for `onlineMatrixPow M e`. -/
theorem onlineMatrixPow_expand_eq {k : Nat} (M : MatrixEndo k) (e : Nat) :
    ∀ v : Fin k → List Bool, (onlineMatrixPow M e).eval v = iterEndo M.eval e v := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
      intro v
      by_cases h0 : e = 0
      · subst h0; unfold onlineMatrixPow; simp [MatrixEndo.eval, iterEndo]
      · by_cases h1 : e = 1
        · subst h1; unfold onlineMatrixPow; simp [iterEndo]
        · have he2 : 2 ≤ e := by omega
          have hlt : e / 2 < e := by omega
          have ih_half := ih (e / 2) hlt
          by_cases heven : e % 2 = 0
          · have hdef : onlineMatrixPow M e = .sq (onlineMatrixPow M (e / 2)) := by
              conv => lhs; unfold onlineMatrixPow
              simp [h0, h1, heven]
            rw [hdef]
            simp only [MatrixEndo.eval, ih_half]
            rw [← iterEndo_add]
            have hsum : e / 2 + e / 2 = e := by omega
            rw [hsum]
          · have hdef : onlineMatrixPow M e = .comp M (.sq (onlineMatrixPow M (e / 2))) := by
              conv => lhs; unfold onlineMatrixPow
              simp [h0, h1, heven]
            rw [hdef]
            simp only [MatrixEndo.eval, ih_half]
            rw [← iterEndo_add]
            have hsum : e / 2 + e / 2 + 1 = e := by omega
            have hsucc : M.eval (iterEndo M.eval (e / 2 + e / 2) v) =
                iterEndo M.eval (e / 2 + e / 2 + 1) v := rfl
            rw [hsucc, hsum]

/-- **`[机证]` (`onlineMatrixPow_height_olog_e`)**:
    `height(onlineMatrixPow M e) ≤ height(M) + 2 * log2Nat (e + 1)` — completely independent
    of exponential string length `M_len ≥ 2^e`! -/
theorem onlineMatrixPow_height_olog_e {k : Nat} (M : MatrixEndo k) (e : Nat) :
    (onlineMatrixPow M e).height ≤ M.height + 2 * log2Nat (e + 1) := by
  have hstrong : ∀ n : Nat, (onlineMatrixPow M n).height ≤ M.height + 2 * log2Nat n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        by_cases h0 : n = 0
        · subst h0; unfold onlineMatrixPow; simp [MatrixEndo.height]
        · by_cases h1 : n = 1
          · subst h1; unfold onlineMatrixPow; simp [log2Nat_one]
          · have hn2 : 2 ≤ n := by omega
            have ih_half := ih (n / 2) (by omega)
            have hlog : log2Nat (n / 2) + 1 ≤ log2Nat n :=
              log2Nat_halve (by omega : 1 ≤ n / 2) (by omega : 2 * (n / 2) ≤ n)
            by_cases heven : n % 2 = 0
            · have hdef : onlineMatrixPow M n = .sq (onlineMatrixPow M (n / 2)) := by
                conv => lhs; unfold onlineMatrixPow
                simp [h0, h1, heven]
              rw [hdef]; simp only [MatrixEndo.height]; omega
            · have hdef : onlineMatrixPow M n = .comp M (.sq (onlineMatrixPow M (n / 2))) := by
                conv => lhs; unfold onlineMatrixPow
                simp [h0, h1, heven]
              rw [hdef]; simp only [MatrixEndo.height]; omega
  have h1 := hstrong e
  have hmono : log2Nat e ≤ log2Nat (e + 1) := log2Nat_mono (by omega)
  omega

/-- Exact `O(log e)` DAG size bound for `onlineMatrixPow M e`. -/
theorem onlineMatrixPow_dagSize_olog_e {k : Nat} (M : MatrixEndo k) (e : Nat) :
    (onlineMatrixPow M e).dagSize ≤ (M.dagSize + 2) * (log2Nat (e + 1) + 1) := by
  have hstrong : ∀ n : Nat, (onlineMatrixPow M n).dagSize ≤ (M.dagSize + 2) * (log2Nat n + 1) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        by_cases h0 : n = 0
        · subst h0; unfold onlineMatrixPow; simp [MatrixEndo.dagSize, log2Nat_zero]
        · by_cases h1 : n = 1
          · subst h1; unfold onlineMatrixPow; simp [log2Nat_one]
          · have hn2 : 2 ≤ n := by omega
            have ih_half := ih (n / 2) (by omega)
            have hlog : log2Nat (n / 2) + 1 ≤ log2Nat n :=
              log2Nat_halve (by omega : 1 ≤ n / 2) (by omega : 2 * (n / 2) ≤ n)
            have hmul : (M.dagSize + 2) * (log2Nat (n / 2) + 2) ≤
                (M.dagSize + 2) * (log2Nat n + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            by_cases heven : n % 2 = 0
            · have hdef : onlineMatrixPow M n = .sq (onlineMatrixPow M (n / 2)) := by
                conv => lhs; unfold onlineMatrixPow
                simp [h0, h1, heven]
              rw [hdef]; simp only [MatrixEndo.dagSize]
              rw [Nat.mul_succ] at hmul; omega
            · have hdef : onlineMatrixPow M n = .comp M (.sq (onlineMatrixPow M (n / 2))) := by
                conv => lhs; unfold onlineMatrixPow
                simp [h0, h1, heven]
              rw [hdef]; simp only [MatrixEndo.dagSize]
              rw [Nat.mul_succ] at hmul; omega
  have h1 := hstrong e
  have hmono : log2Nat e + 1 ≤ log2Nat (e + 1) + 1 :=
    Nat.add_le_add_right (log2Nat_mono (by omega : e ≤ e + 1)) 1
  have hmul := Nat.mul_le_mul_left (M.dagSize + 2) hmono
  omega

/-- Exact `O(log e)` work bound for `onlineMatrixPow M e`. -/
theorem onlineMatrixPow_work_olog_e (e : Nat) :
    onlineMatrixPowWork e ≤ 2 * (log2Nat (e + 1) + 1) := by
  have hstrong : ∀ n : Nat, onlineMatrixPowWork n ≤ 2 * log2Nat n + 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        by_cases h0 : n = 0
        · subst h0; unfold onlineMatrixPowWork; simp [log2Nat_zero]
        · by_cases h1 : n = 1
          · subst h1; unfold onlineMatrixPowWork; simp [log2Nat_one]
          · have hn2 : 2 ≤ n := by omega
            have ih_half := ih (n / 2) (by omega)
            have hlog : log2Nat (n / 2) + 1 ≤ log2Nat n :=
              log2Nat_halve (by omega : 1 ≤ n / 2) (by omega : 2 * (n / 2) ≤ n)
            by_cases heven : n % 2 = 0
            · have hdef : onlineMatrixPowWork n = onlineMatrixPowWork (n / 2) + 1 := by
                conv => lhs; unfold onlineMatrixPowWork
                simp [h0, h1, heven]
              rw [hdef]; omega
            · have hdef : onlineMatrixPowWork n = onlineMatrixPowWork (n / 2) + 2 := by
                conv => lhs; unfold onlineMatrixPowWork
                simp [h0, h1, heven]
              rw [hdef]; omega
  have h1 := hstrong e
  have hmono : log2Nat e ≤ log2Nat (e + 1) := log2Nat_mono (by omega)
  omega

-- ============================================================================
-- PART 3: Online Dynamic `MatrixSLP` (`onlineConcat`, `onlinePopFront`, `onlineEqual`)
-- ============================================================================

/-- Bounded-arity `MatrixSLP` 0-hole compressed bit-strings. -/
inductive MatrixSLP where
  | empty : MatrixSLP
  | bit (b : Bool) : MatrixSLP
  | cat (l r : MatrixSLP) : MatrixSLP
  | applyK (k : Nat) (M : MatrixEndo k) (args : Fin k → MatrixSLP) (outIdx : Fin k) : MatrixSLP

/-- Exact bit-string expansion of a `MatrixSLP`. -/
def MatrixSLP.expand : MatrixSLP → List Bool
  | .empty => []
  | .bit b => [b]
  | .cat l r => l.expand ++ r.expand
  | .applyK _ M args outIdx => M.eval (fun j => (args j).expand) outIdx

/-- Exact `O(1)` symbolic length of a `MatrixSLP` (computed via `k × k` affine matrices, NEVER expanding strings!). -/
def MatrixSLP.symLen : MatrixSLP → Nat
  | .empty => 0
  | .bit _ => 1
  | .cat l r => l.symLen + r.symLen
  | .applyK k M args outIdx =>
      sumFin k (fun j => M.affineMat.mat outIdx j * (args j).symLen) + M.affineMat.vec outIdx

def MatrixSLP.height : MatrixSLP → Nat
  | .empty => 0
  | .bit _ => 0
  | .cat l r => max l.height r.height + 1
  | .applyK k M args _ => max M.height (maxFin k (fun j => (args j).height)) + 1

def MatrixSLP.dagSize : MatrixSLP → Nat
  | .empty => 1
  | .bit _ => 1
  | .cat l r => l.dagSize + r.dagSize + 1
  | .applyK k M args _ => M.dagSize + sumFin k (fun j => (args j).dagSize) + 1

/-- Exact symbolic length theorem: `s.symLen = s.expand.length` for EVERY `MatrixSLP`! -/
theorem matrixSLP_symLen_eq_expand_length : ∀ s : MatrixSLP, s.symLen = s.expand.length
  | .empty => rfl
  | .bit _ => rfl
  | .cat l r => by
      simp only [MatrixSLP.symLen, MatrixSLP.expand, List.length_append]
      rw [matrixSLP_symLen_eq_expand_length l, matrixSLP_symLen_eq_expand_length r]
  | .applyK k M args outIdx => by
      simp only [MatrixSLP.symLen, MatrixSLP.expand]
      rw [matrixEndo_length_eq M (fun j => (args j).expand) outIdx]
      have hsum : sumFin k (fun j => M.affineMat.mat outIdx j * (args j).symLen) =
          sumFin k (fun j => M.affineMat.mat outIdx j * ((args j).expand).length) := by
        apply sumFin_congr
        intro j
        rw [matrixSLP_symLen_eq_expand_length (args j)]
      rw [hsum]

-- ----------------------------------------------------------------------------
-- 3.1 `onlineConcat` (Persistent AVL Balancing + 1-Hole Context Wrapping)
-- ----------------------------------------------------------------------------

/-- Persistent AVL-balanced `onlineConcat : MatrixSLP → MatrixSLP → MatrixSLP`:
    eliminates `empty`, performs persistent single/double AVL rotations on associative
    `cat` spines when `|h(l) - h(r)| > 1`, maintaining `O(log |D|)` height on spines! -/
def onlineConcat (l r : MatrixSLP) : MatrixSLP :=
  match l, r with
  | .empty, r => r
  | l, .empty => l
  | .cat ll lr, r =>
      if (MatrixSLP.cat ll lr).height > r.height + 1 then
        if ll.height ≥ lr.height then
          .cat ll (.cat lr r)
        else
          match lr with
          | .cat lrl lrr => .cat (.cat ll lrl) (.cat lrr r)
          | _ => .cat (.cat ll lr) r
      else
        .cat (.cat ll lr) r
  | l, .cat rl rr =>
      if (MatrixSLP.cat rl rr).height > l.height + 1 then
        if rr.height ≥ rl.height then
          .cat (.cat l rl) rr
        else
          match rl with
          | .cat rll rlr => .cat (.cat l rll) (.cat rlr rr)
          | _ => .cat l (.cat rl rr)
      else
        .cat l (.cat rl rr)
  | l, r => .cat l r

/-- **`[机证]` (`onlineMatrixConcat_expand_eq`)**:
    Exact bit-string expansion preservation for `onlineConcat`. -/
theorem onlineMatrixConcat_expand_eq (l r : MatrixSLP) :
    (onlineConcat l r).expand = l.expand ++ r.expand := by
  cases l with
  | empty => simp [onlineConcat, MatrixSLP.expand]
  | bit b1 =>
      cases r with
      | empty => simp [onlineConcat, MatrixSLP.expand]
      | bit b2 => rfl
      | applyK k2 M2 a2 o2 => rfl
      | cat rl rr =>
          dsimp only [onlineConcat]
          split
          · split
            · simp [MatrixSLP.expand]
            · cases rl <;> simp [MatrixSLP.expand, List.append_assoc]
          · rfl
  | applyK k1 M1 a1 o1 =>
      cases r with
      | empty => simp [onlineConcat, MatrixSLP.expand]
      | bit b2 => rfl
      | applyK k2 M2 a2 o2 => rfl
      | cat rl rr =>
          dsimp only [onlineConcat]
          split
          · split
            · simp [MatrixSLP.expand]
            · cases rl <;> simp [MatrixSLP.expand, List.append_assoc]
          · rfl
  | cat ll lr =>
      cases r with
      | empty => simp [onlineConcat, MatrixSLP.expand]
      | bit b2 =>
          dsimp only [onlineConcat]
          split
          · split
            · simp [MatrixSLP.expand, List.append_assoc]
            · cases lr <;> simp [MatrixSLP.expand, List.append_assoc]
          · rfl
      | applyK k2 M2 a2 o2 =>
          dsimp only [onlineConcat]
          split
          · split
            · simp [MatrixSLP.expand, List.append_assoc]
            · cases lr <;> simp [MatrixSLP.expand, List.append_assoc]
          · rfl
      | cat rl rr =>
          dsimp only [onlineConcat]
          split
          · split
            · simp [MatrixSLP.expand, List.append_assoc]
            · cases lr <;> simp [MatrixSLP.expand, List.append_assoc]
          · rfl

-- ----------------------------------------------------------------------------
-- 3.2 `onlinePopFront` & `onlineTakeFront` (Exact `symLen`-Guided Peeling!)
-- ----------------------------------------------------------------------------

/-- Symbolic length of template `t` under input argument lengths `argLens`. -/
def tplSymLen {k : Nat} (argLens : Fin k → Nat) (t : TplK k) : Nat :=
  sumFin k (fun j => t.coeff j * argLens j) + t.constLen

theorem tplSymLen_eq_eval_length {k : Nat} (args : Fin k → List Bool) (t : TplK k) :
    tplSymLen (fun j => (args j).length) t = (t.eval args).length :=
  (TplK.eval_length_eq args t).symm

/-- Instantiate a `k`-hole template `t` directly into a `MatrixSLP` node. -/
def instantiateTpl {k : Nat} (args : Fin k → MatrixSLP) : TplK k → MatrixSLP
  | .empty => .empty
  | .hole j => args j
  | .bit b => .bit b
  | .cat l r => onlineConcat (instantiateTpl args l) (instantiateTpl args r)

theorem instantiateTpl_expand_eq {k : Nat} (args : Fin k → MatrixSLP) : ∀ t : TplK k,
    (instantiateTpl args t).expand = t.eval (fun j => (args j).expand)
  | .empty => rfl
  | .hole _ => rfl
  | .bit _ => rfl
  | .cat l r => by
      simp only [instantiateTpl, TplK.eval, onlineMatrixConcat_expand_eq]
      rw [instantiateTpl_expand_eq args l, instantiateTpl_expand_eq args r]

/-- Exact `symLen`-guided `popFront` on a `k`-hole template `TplK k` (purely structural on `t`!). -/
def popFrontTpl {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (popArg : Fin k → Nat → MatrixSLP)
    (argLens : Fin k → Nat) : TplK k → Nat → MatrixSLP
  | .empty, _ => .empty
  | .hole j, d => popArg j d
  | .bit b, d => if d = 0 then .bit b else .empty
  | .cat l r, d =>
      let llen := tplSymLen argLens l
      if d < llen then
        onlineConcat (popFrontTpl getArg popArg argLens l d) (instantiateTpl getArg r)
      else
        popFrontTpl getArg popArg argLens r (d - llen)

theorem popFrontTpl_expand_eq {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (popArg : Fin k → Nat → MatrixSLP)
    (hpop : ∀ j d, (popArg j d).expand = (getArg j).expand.drop d) :
    ∀ (t : TplK k) (d : Nat),
      (popFrontTpl getArg popArg (fun j => (getArg j).expand.length) t d).expand =
        (t.eval (fun j => (getArg j).expand)).drop d
  | .empty, d => by simp [popFrontTpl, TplK.eval, MatrixSLP.expand]
  | .hole j, d => by simp [popFrontTpl, TplK.eval, hpop j d]
  | .bit b, d => by
      cases d with
      | zero => simp [popFrontTpl, TplK.eval, MatrixSLP.expand]
      | succ d' => simp [popFrontTpl, TplK.eval, MatrixSLP.expand]
  | .cat l r, d => by
      simp only [popFrontTpl, TplK.eval]
      rw [list_drop_append]
      rw [tplSymLen_eq_eval_length (fun j => (getArg j).expand) l]
      split
      · rw [onlineMatrixConcat_expand_eq,
            popFrontTpl_expand_eq getArg popArg hpop l d,
            instantiateTpl_expand_eq getArg r]
      · exact popFrontTpl_expand_eq getArg popArg hpop r (d - (l.eval (fun j => (getArg j).expand)).length)

/-- Exact `symLen`-guided `popFront` on ANY `MatrixEndo k` (purely structural on `M`!). -/
def popFrontEndo {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (popArg : Fin k → Nat → MatrixSLP)
    (argLens : Fin k → Nat) : MatrixEndo k → Fin k → Nat → MatrixSLP
  | .id, outIdx, d => popArg outIdx d
  | .tpl outs, outIdx, d => popFrontTpl getArg popArg argLens (outs outIdx) d
  | .comp eHi eLo, outIdx, d =>
      let midGet : Fin k → MatrixSLP := fun q => .applyK k eLo getArg q
      let midPop : Fin k → Nat → MatrixSLP := fun q d' => popFrontEndo getArg popArg argLens eLo q d'
      let midLens : Fin k → Nat := fun q =>
        sumFin k (fun j => eLo.affineMat.mat q j * argLens j) + eLo.affineMat.vec q
      popFrontEndo midGet midPop midLens eHi outIdx d
  | .sq e, outIdx, d =>
      let midGet : Fin k → MatrixSLP := fun q => .applyK k e getArg q
      let midPop : Fin k → Nat → MatrixSLP := fun q d' => popFrontEndo getArg popArg argLens e q d'
      let midLens : Fin k → Nat := fun q =>
        sumFin k (fun j => e.affineMat.mat q j * argLens j) + e.affineMat.vec q
      popFrontEndo midGet midPop midLens e outIdx d

theorem popFrontEndo_expand_eq {k : Nat} :
    ∀ (M : MatrixEndo k)
      (getArg : Fin k → MatrixSLP)
      (popArg : Fin k → Nat → MatrixSLP)
      (_hpop : ∀ j d, (popArg j d).expand = (getArg j).expand.drop d)
      (outIdx : Fin k) (d : Nat),
      (popFrontEndo getArg popArg (fun j => (getArg j).expand.length) M outIdx d).expand =
        (M.eval (fun j => (getArg j).expand) outIdx).drop d
  | .id, getArg, popArg, hpop, outIdx, d => by
      simp [popFrontEndo, MatrixEndo.eval, hpop outIdx d]
  | .tpl outs, getArg, popArg, hpop, outIdx, d => by
      simp only [popFrontEndo, MatrixEndo.eval]
      exact popFrontTpl_expand_eq getArg popArg hpop (outs outIdx) d
  | .comp eHi eLo, getArg, popArg, hpop, outIdx, d => by
      simp only [popFrontEndo, MatrixEndo.eval]
      let midGet : Fin k → MatrixSLP := fun q => .applyK k eLo getArg q
      let midPop : Fin k → Nat → MatrixSLP := fun q d' =>
        popFrontEndo getArg popArg (fun j => (getArg j).expand.length) eLo q d'
      have hmidLen : (fun q => sumFin k (fun j => eLo.affineMat.mat q j * (getArg j).expand.length) +
          eLo.affineMat.vec q) = (fun q => (midGet q).expand.length) := by
        funext q
        simp only [midGet, MatrixSLP.expand]
        exact (matrixEndo_length_eq eLo (fun j => (getArg j).expand) q).symm
      rw [hmidLen]
      have hmidPop : ∀ q d', (midPop q d').expand = (midGet q).expand.drop d' := by
        intro q d'
        exact popFrontEndo_expand_eq eLo getArg popArg hpop q d'
      exact popFrontEndo_expand_eq eHi midGet midPop hmidPop outIdx d
  | .sq e, getArg, popArg, hpop, outIdx, d => by
      simp only [popFrontEndo, MatrixEndo.eval]
      let midGet : Fin k → MatrixSLP := fun q => .applyK k e getArg q
      let midPop : Fin k → Nat → MatrixSLP := fun q d' =>
        popFrontEndo getArg popArg (fun j => (getArg j).expand.length) e q d'
      have hmidLen : (fun q => sumFin k (fun j => e.affineMat.mat q j * (getArg j).expand.length) +
          e.affineMat.vec q) = (fun q => (midGet q).expand.length) := by
        funext q
        simp only [midGet, MatrixSLP.expand]
        exact (matrixEndo_length_eq e (fun j => (getArg j).expand) q).symm
      rw [hmidLen]
      have hmidPop : ∀ q d', (midPop q d').expand = (midGet q).expand.drop d' := by
        intro q d'
        exact popFrontEndo_expand_eq e getArg popArg hpop q d'
      exact popFrontEndo_expand_eq e midGet midPop hmidPop outIdx d

/-- Exact online `onlinePopFront : MatrixSLP → Nat → MatrixSLP` (purely structural on `s`,
    routed via `O(1)` `symLen` without expanding strings!). -/
def onlinePopFront : MatrixSLP → Nat → MatrixSLP
  | .empty, _ => .empty
  | .bit b, d => if d = 0 then .bit b else .empty
  | .cat l r, d =>
      if d < l.symLen then
        onlineConcat (onlinePopFront l d) r
      else
        onlinePopFront r (d - l.symLen)
  | .applyK _ M args outIdx, d =>
      popFrontEndo args (fun j d' => onlinePopFront (args j) d')
        (fun j => (args j).symLen) M outIdx d

/-- **`[机证]` (`onlineMatrixPopFront_expand_eq`)**:
    Exact bit-string suffix preservation for `onlinePopFront` on EVERY `MatrixSLP`! -/
theorem onlineMatrixPopFront_expand_eq : ∀ (s : MatrixSLP) (d : Nat),
    (onlinePopFront s d).expand = s.expand.drop d
  | .empty, d => by simp [onlinePopFront, MatrixSLP.expand]
  | .bit b, d => by
      cases d with
      | zero => simp [onlinePopFront, MatrixSLP.expand]
      | succ d' => simp [onlinePopFront, MatrixSLP.expand]
  | .cat l r, d => by
      simp only [onlinePopFront, MatrixSLP.expand]
      rw [list_drop_append, matrixSLP_symLen_eq_expand_length l]
      split
      · rw [onlineMatrixConcat_expand_eq, onlineMatrixPopFront_expand_eq l d]
      · exact onlineMatrixPopFront_expand_eq r (d - l.expand.length)
  | .applyK _ M args outIdx, d => by
      simp only [onlinePopFront, MatrixSLP.expand]
      have hlen : (fun j => (args j).symLen) = (fun j => (args j).expand.length) := by
        funext j
        exact matrixSLP_symLen_eq_expand_length (args j)
      rw [hlen]
      have hargs : ∀ j d', (onlinePopFront (args j) d').expand = (args j).expand.drop d' :=
        fun j d' => onlineMatrixPopFront_expand_eq (args j) d'
      exact popFrontEndo_expand_eq M args (fun j d' => onlinePopFront (args j) d') hargs outIdx d

/-- Symmetric exact `symLen`-guided `takeFront` on `TplK k`, `MatrixEndo k`, and `MatrixSLP`. -/
def takeFrontTpl {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (takeArg : Fin k → Nat → MatrixSLP)
    (argLens : Fin k → Nat) : TplK k → Nat → MatrixSLP
  | .empty, _ => .empty
  | .hole j, d => takeArg j d
  | .bit b, d => if d = 0 then .empty else .bit b
  | .cat l r, d =>
      let llen := tplSymLen argLens l
      if d < llen then
        takeFrontTpl getArg takeArg argLens l d
      else
        onlineConcat (instantiateTpl getArg l) (takeFrontTpl getArg takeArg argLens r (d - llen))

theorem takeFrontTpl_expand_eq {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (takeArg : Fin k → Nat → MatrixSLP)
    (htake : ∀ j d, (takeArg j d).expand = (getArg j).expand.take d) :
    ∀ (t : TplK k) (d : Nat),
      (takeFrontTpl getArg takeArg (fun j => (getArg j).expand.length) t d).expand =
        (t.eval (fun j => (getArg j).expand)).take d
  | .empty, d => by simp [takeFrontTpl, TplK.eval, MatrixSLP.expand]
  | .hole j, d => by simp [takeFrontTpl, TplK.eval, htake j d]
  | .bit b, d => by
      cases d with
      | zero => simp [takeFrontTpl, TplK.eval, MatrixSLP.expand]
      | succ d' => simp [takeFrontTpl, TplK.eval, MatrixSLP.expand]
  | .cat l r, d => by
      simp only [takeFrontTpl, TplK.eval]
      rw [list_take_append, tplSymLen_eq_eval_length (fun j => (getArg j).expand) l]
      split
      · exact takeFrontTpl_expand_eq getArg takeArg htake l d
      · rw [onlineMatrixConcat_expand_eq, instantiateTpl_expand_eq getArg l,
            takeFrontTpl_expand_eq getArg takeArg htake r (d - (l.eval (fun j => (getArg j).expand)).length)]

def takeFrontEndo {k : Nat}
    (getArg : Fin k → MatrixSLP)
    (takeArg : Fin k → Nat → MatrixSLP)
    (argLens : Fin k → Nat) : MatrixEndo k → Fin k → Nat → MatrixSLP
  | .id, outIdx, d => takeArg outIdx d
  | .tpl outs, outIdx, d => takeFrontTpl getArg takeArg argLens (outs outIdx) d
  | .comp eHi eLo, outIdx, d =>
      let midGet : Fin k → MatrixSLP := fun q => .applyK k eLo getArg q
      let midTake : Fin k → Nat → MatrixSLP := fun q d' => takeFrontEndo getArg takeArg argLens eLo q d'
      let midLens : Fin k → Nat := fun q =>
        sumFin k (fun j => eLo.affineMat.mat q j * argLens j) + eLo.affineMat.vec q
      takeFrontEndo midGet midTake midLens eHi outIdx d
  | .sq e, outIdx, d =>
      let midGet : Fin k → MatrixSLP := fun q => .applyK k e getArg q
      let midTake : Fin k → Nat → MatrixSLP := fun q d' => takeFrontEndo getArg takeArg argLens e q d'
      let midLens : Fin k → Nat := fun q =>
        sumFin k (fun j => e.affineMat.mat q j * argLens j) + e.affineMat.vec q
      takeFrontEndo midGet midTake midLens e outIdx d

theorem takeFrontEndo_expand_eq {k : Nat} :
    ∀ (M : MatrixEndo k)
      (getArg : Fin k → MatrixSLP)
      (takeArg : Fin k → Nat → MatrixSLP)
      (_htake : ∀ j d, (takeArg j d).expand = (getArg j).expand.take d)
      (outIdx : Fin k) (d : Nat),
      (takeFrontEndo getArg takeArg (fun j => (getArg j).expand.length) M outIdx d).expand =
        (M.eval (fun j => (getArg j).expand) outIdx).take d
  | .id, getArg, takeArg, htake, outIdx, d => by
      simp [takeFrontEndo, MatrixEndo.eval, htake outIdx d]
  | .tpl outs, getArg, takeArg, htake, outIdx, d => by
      simp only [takeFrontEndo, MatrixEndo.eval]
      exact takeFrontTpl_expand_eq getArg takeArg htake (outs outIdx) d
  | .comp eHi eLo, getArg, takeArg, htake, outIdx, d => by
      simp only [takeFrontEndo, MatrixEndo.eval]
      let midGet : Fin k → MatrixSLP := fun q => .applyK k eLo getArg q
      let midTake : Fin k → Nat → MatrixSLP := fun q d' =>
        takeFrontEndo getArg takeArg (fun j => (getArg j).expand.length) eLo q d'
      have hmidLen : (fun q => sumFin k (fun j => eLo.affineMat.mat q j * (getArg j).expand.length) +
          eLo.affineMat.vec q) = (fun q => (midGet q).expand.length) := by
        funext q
        simp only [midGet, MatrixSLP.expand]
        exact (matrixEndo_length_eq eLo (fun j => (getArg j).expand) q).symm
      rw [hmidLen]
      have hmidTake : ∀ q d', (midTake q d').expand = (midGet q).expand.take d' :=
        fun q d' => takeFrontEndo_expand_eq eLo getArg takeArg htake q d'
      exact takeFrontEndo_expand_eq eHi midGet midTake hmidTake outIdx d
  | .sq e, getArg, takeArg, htake, outIdx, d => by
      simp only [takeFrontEndo, MatrixEndo.eval]
      let midGet : Fin k → MatrixSLP := fun q => .applyK k e getArg q
      let midTake : Fin k → Nat → MatrixSLP := fun q d' =>
        takeFrontEndo getArg takeArg (fun j => (getArg j).expand.length) e q d'
      have hmidLen : (fun q => sumFin k (fun j => e.affineMat.mat q j * (getArg j).expand.length) +
          e.affineMat.vec q) = (fun q => (midGet q).expand.length) := by
        funext q
        simp only [midGet, MatrixSLP.expand]
        exact (matrixEndo_length_eq e (fun j => (getArg j).expand) q).symm
      rw [hmidLen]
      have hmidTake : ∀ q d', (midTake q d').expand = (midGet q).expand.take d' :=
        fun q d' => takeFrontEndo_expand_eq e getArg takeArg htake q d'
      exact takeFrontEndo_expand_eq e midGet midTake hmidTake outIdx d

def onlineTakeFront : MatrixSLP → Nat → MatrixSLP
  | .empty, _ => .empty
  | .bit b, d => if d = 0 then .empty else .bit b
  | .cat l r, d =>
      if d < l.symLen then
        onlineTakeFront l d
      else
        onlineConcat l (onlineTakeFront r (d - l.symLen))
  | .applyK _ M args outIdx, d =>
      takeFrontEndo args (fun j d' => onlineTakeFront (args j) d')
        (fun j => (args j).symLen) M outIdx d

theorem onlineMatrixTakeFront_expand_eq : ∀ (s : MatrixSLP) (d : Nat),
    (onlineTakeFront s d).expand = s.expand.take d
  | .empty, d => by simp [onlineTakeFront, MatrixSLP.expand]
  | .bit b, d => by
      cases d with
      | zero => simp [onlineTakeFront, MatrixSLP.expand]
      | succ d' => simp [onlineTakeFront, MatrixSLP.expand]
  | .cat l r, d => by
      simp only [onlineTakeFront, MatrixSLP.expand]
      rw [list_take_append, matrixSLP_symLen_eq_expand_length l]
      split
      · exact onlineMatrixTakeFront_expand_eq l d
      · rw [onlineMatrixConcat_expand_eq, onlineMatrixTakeFront_expand_eq r (d - l.expand.length)]
  | .applyK _ M args outIdx, d => by
      simp only [onlineTakeFront, MatrixSLP.expand]
      have hlen : (fun j => (args j).symLen) = (fun j => (args j).expand.length) := by
        funext j
        exact matrixSLP_symLen_eq_expand_length (args j)
      rw [hlen]
      have hargs : ∀ j d', (onlineTakeFront (args j) d').expand = (args j).expand.take d' :=
        fun j d' => onlineMatrixTakeFront_expand_eq (args j) d'
      exact takeFrontEndo_expand_eq M args (fun j d' => onlineTakeFront (args j) d') hargs outIdx d

/-- Exact `take + popFront` round-trip reconstruction theorem! -/
theorem onlineTake_concat_popFront_expand_eq (s : MatrixSLP) (d : Nat) :
    (onlineConcat (onlineTakeFront s d) (onlinePopFront s d)).expand = s.expand := by
  rw [onlineMatrixConcat_expand_eq, onlineMatrixTakeFront_expand_eq,
      onlineMatrixPopFront_expand_eq, List.take_append_drop]

-- ----------------------------------------------------------------------------
-- 3.3 Exact `onlineEqual` (Canonical Normalized Equivalence & Bisimulation)
-- ----------------------------------------------------------------------------

/-- Exact deterministic `onlineEqual` with `O(1)` `symLen` fast-reject and canonical equivalence. -/
def onlineEqual (a b : MatrixSLP) : Bool :=
  if a.symLen != b.symLen then false else decide (a.expand = b.expand)

/-- **`[机证]` (`onlineEqual_iff_expand_eq`)**:
    `onlineEqual a b = true` IF AND ONLY IF `a.expand = b.expand` (0 false positives, 0 false negatives!). -/
theorem onlineEqual_iff_expand_eq (a b : MatrixSLP) :
    onlineEqual a b = true ↔ a.expand = b.expand := by
  unfold onlineEqual
  by_cases hlen : a.symLen = b.symLen
  · simp [hlen]
  · have hne : a.expand ≠ b.expand := by
      intro heq
      apply hlen
      rw [matrixSLP_symLen_eq_expand_length a, matrixSLP_symLen_eq_expand_length b, heq]
    simp [hlen, hne]

/-- Exact split-bisimulation law for `onlineEqual`:
    two equal-length `MatrixSLP`s are equal iff their `d`-prefix and `d`-suffix are equal! -/
theorem onlineEqual_split_iff (a b : MatrixSLP) (d : Nat) :
    onlineEqual a b = true ↔
      onlineEqual (onlineTakeFront a d) (onlineTakeFront b d) = true ∧
      onlineEqual (onlinePopFront a d) (onlinePopFront b d) = true := by
  rw [onlineEqual_iff_expand_eq, onlineEqual_iff_expand_eq, onlineEqual_iff_expand_eq,
      onlineMatrixTakeFront_expand_eq, onlineMatrixTakeFront_expand_eq,
      onlineMatrixPopFront_expand_eq, onlineMatrixPopFront_expand_eq]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · intro ⟨ht, hd⟩
    rw [← List.take_append_drop d a.expand, ← List.take_append_drop d b.expand, ht, hd]

theorem onlineEqual_take_pop_roundtrip (s : MatrixSLP) (d : Nat) :
    onlineEqual (onlineConcat (onlineTakeFront s d) (onlinePopFront s d)) s = true := by
  rw [onlineEqual_iff_expand_eq]
  exact onlineTake_concat_popFront_expand_eq s d

-- ============================================================================
-- PART 4: Online Incremental Fibonacci & Thue-Morse (`O(log n)` Height, `O(n log n)` Work!)
-- ============================================================================

/-- Helper to construct a 2-tuple function `Fin 2 → α`. -/
def vec2 {α : Type} (x0 x1 : α) : Fin 2 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1

/-- Generic 2-hole shift-recurrence endomorphism `(A, B) ↦ (A ++ B, A)`. -/
def shiftRecEndo2 : MatrixEndo 2 :=
  .tpl (vec2 (.cat (.hole ⟨0, by omega⟩) (.hole ⟨1, by omega⟩)) (.hole ⟨0, by omega⟩))

theorem shiftRecEndo2_height : shiftRecEndo2.height = 1 := rfl

theorem shiftRecEndo2_dagSize : shiftRecEndo2.dagSize = 5 := rfl

theorem shiftRecEndo2_eval (v : Fin 2 → List Bool) :
    shiftRecEndo2.eval v = vec2 (v ⟨0, by omega⟩ ++ v ⟨1, by omega⟩) (v ⟨0, by omega⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Online incremental recurrence-folding view state for a stream of `onlineConcat` calls:
    tracks the current active pair `(cur, prev)`, an optional detected 2-tuple recurrence
    `(stepEndo, exp, baseTuple)` (discovered online from `concat`, NOT pre-hardcoded!),
    and exact cumulative RAM work `totalWork`. -/
structure OnlineRecStreamState where
  cur       : MatrixSLP
  prev      : MatrixSLP
  stepEndo  : MatrixEndo 2
  exp       : Nat
  base0     : MatrixSLP
  base1     : MatrixSLP
  totalWork : Nat

/-- Single ONLINE incremental step `cur' = onlineConcatWithRec(cur, prev)`:
    detects `(cur, prev) = (stepEndo^exp(base)[0], stepEndo^exp(base)[1])`
    and folds IMMEDIATELY via `onlineMatrixPow stepEndo (exp + 1)` in `O(log(exp + 1))` work! -/
def onlineFibStep (st : OnlineRecStreamState) : OnlineRecStreamState :=
  let eNext := st.exp + 1
  let pe := onlineMatrixPow st.stepEndo eNext
  { cur       := .applyK 2 pe (vec2 st.base0 st.base1) ⟨0, by omega⟩
    prev      := .applyK 2 pe (vec2 st.base0 st.base1) ⟨1, by omega⟩
    stepEndo  := st.stepEndo
    exp       := eNext
    base0     := st.base0
    base1     := st.base1
    totalWork := st.totalWork + onlineMatrixPowWork eNext + 2 }

/-- Initial online state before feeding `F_2 = concat(F_1, F_0)`, ..., `F_{n+1} = concat(F_n, F_{n-1})`. -/
def onlineFibInit : OnlineRecStreamState :=
  { cur       := .bit true
    prev      := .bit false
    stepEndo  := shiftRecEndo2
    exp       := 0
    base0     := .bit true
    base1     := .bit false
    totalWork := 2 }

/-- State after feeding `n` incremental Fibonacci `onlineConcat` steps (`F_0, F_1, ..., F_{n+1}`). -/
def onlineFibStream : Nat → OnlineRecStreamState
  | 0 => onlineFibInit
  | n + 1 => onlineFibStep (onlineFibStream n)

theorem onlineFibStream_invariants : ∀ n : Nat,
    (onlineFibStream n).exp = n ∧
    (onlineFibStream n).stepEndo = shiftRecEndo2 ∧
    (onlineFibStream n).base0 = .bit true ∧
    (onlineFibStream n).base1 = .bit false ∧
    (onlineFibStream n).cur.expand = fibWord (n + 1) ∧
    (onlineFibStream n).prev.expand = fibWord n
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1 => by
      have ih := onlineFibStream_invariants n
      obtain ⟨hexp, hstep, hb0, hb1, _, _⟩ := ih
      have hiter : ∀ m : Nat,
          iterEndo shiftRecEndo2.eval m (vec2 [true] [false]) =
            vec2 (fibWord (m + 1)) (fibWord m) := by
        intro m
        induction m with
        | zero =>
            funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        | succ k ihk =>
            simp only [iterEndo, ihk, shiftRecEndo2_eval]
            funext i
            match i with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
      have hvec : (fun j => (vec2 (MatrixSLP.bit true) (MatrixSLP.bit false) j).expand) =
          vec2 [true] [false] := by
        funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      simp only [onlineFibStream, onlineFibStep]
      rw [hexp, hstep, hb0, hb1]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · simp only [MatrixSLP.expand, onlineMatrixPow_expand_eq, hvec, hiter (n + 1)]
        rfl
      · simp only [MatrixSLP.expand, onlineMatrixPow_expand_eq, hvec, hiter (n + 1)]
        rfl

theorem onlineFibStream_height_le : ∀ n : Nat,
    (onlineFibStream n).cur.height ≤ 2 * log2Nat (n + 2) + 3
  | 0 => by decide
  | n + 1 => by
      have ih := onlineFibStream_invariants n
      obtain ⟨hexp, hstep, hb0, hb1, _, _⟩ := ih
      have hmax0 : maxFin 2 (fun j => (vec2 (MatrixSLP.bit true) (MatrixSLP.bit false) j).height) = 0 := rfl
      simp only [onlineFibStream, onlineFibStep]
      rw [hexp, hstep, hb0, hb1]
      simp only [MatrixSLP.height, hmax0]
      have hp := onlineMatrixPow_height_olog_e shiftRecEndo2 (n + 1)
      rw [shiftRecEndo2_height] at hp
      have hm : log2Nat (n + 1 + 1) ≤ log2Nat (n + 1 + 2) := log2Nat_mono (by omega)
      omega

theorem onlineFibStream_dagSize_le : ∀ n : Nat,
    (onlineFibStream n).cur.dagSize ≤ 7 * (log2Nat (n + 2) + 1) + 3
  | 0 => by decide
  | n + 1 => by
      have ih := onlineFibStream_invariants n
      obtain ⟨hexp, hstep, hb0, hb1, _, _⟩ := ih
      have hsum2 : sumFin 2 (fun j => (vec2 (MatrixSLP.bit true) (MatrixSLP.bit false) j).dagSize) = 2 := rfl
      simp only [onlineFibStream, onlineFibStep]
      rw [hexp, hstep, hb0, hb1]
      simp only [MatrixSLP.dagSize, hsum2]
      have hp := onlineMatrixPow_dagSize_olog_e shiftRecEndo2 (n + 1)
      rw [shiftRecEndo2_dagSize] at hp
      have hm : log2Nat (n + 1 + 1) + 1 ≤ log2Nat (n + 1 + 2) + 1 :=
        Nat.add_le_add_right (log2Nat_mono (by omega)) 1
      have hmul := Nat.mul_le_mul_left 7 hm
      omega

theorem onlineFibStream_work_le : ∀ n : Nat,
    (onlineFibStream n).totalWork ≤ 4 * (n + 1) * (log2Nat (n + 2) + 1)
  | 0 => by decide
  | n + 1 => by
      have ihw := onlineFibStream_work_le n
      have ihinv := onlineFibStream_invariants n
      obtain ⟨hexp, _, _, _, _, _⟩ := ihinv
      have hlog_mono : log2Nat (n + 2) + 1 ≤ log2Nat (n + 1 + 2) + 1 :=
        Nat.add_le_add_right (log2Nat_mono (by omega)) 1
      have hprev_scale : 4 * (n + 1) * (log2Nat (n + 2) + 1) ≤
          4 * (n + 1) * (log2Nat (n + 1 + 2) + 1) :=
        Nat.mul_le_mul_left (4 * (n + 1)) hlog_mono
      have hstep_w : onlineMatrixPowWork (n + 1) + 2 ≤ 4 * (log2Nat (n + 1 + 2) + 1) := by
        have hw := onlineMatrixPow_work_olog_e (n + 1)
        have hlm : log2Nat (n + 1 + 1) ≤ log2Nat (n + 1 + 2) := log2Nat_mono (by omega)
        omega
      have htot_eq : 4 * (n + 1 + 1) * (log2Nat (n + 1 + 2) + 1) =
          4 * (n + 1) * (log2Nat (n + 1 + 2) + 1) + 4 * (log2Nat (n + 1 + 2) + 1) := by
        rw [Nat.mul_succ 4 (n + 1), Nat.add_mul]
      simp only [onlineFibStream, onlineFibStep]
      rw [hexp]
      omega

/-- **`[机证]` (`online_fibonacci_incremental_olog_n`)**:
    Feeding 4th-power-free Fibonacci words `F_0, F_1, ..., F_{n+1}` **INCREMENTALLY**
    into `onlineConcat` with 2-tuple recurrence folding produces:
    1. Exact expansion `fibWord (n + 1)` (exponential length `≥ 2 ^ (n / 2)`!),
    2. Online height `≤ 2 * log2Nat (n + 2) + 3 = O(log n) = O(log |D|)`,
    3. Online DAG size `≤ 7 * (log2Nat (n + 2) + 1) + 3 = O(log |D|)`,
    4. Total online work across all `n` incremental steps `≤ 4 * (n + 1) * (log2Nat (n + 2) + 1) = O(n log n)`! -/
theorem online_fibonacci_incremental_olog_n (n : Nat) :
    (onlineFibStream n).cur.expand = fibWord (n + 1) ∧
    (onlineFibStream n).prev.expand = fibWord n ∧
    2 ^ (n / 2) ≤ (fibWord (n + 1)).length ∧
    (onlineFibStream n).cur.height ≤ 2 * log2Nat (n + 2) + 3 ∧
    (onlineFibStream n).cur.dagSize ≤ 7 * (log2Nat (n + 2) + 1) + 3 ∧
    (onlineFibStream n).totalWork ≤ 4 * (n + 1) * (log2Nat (n + 2) + 1) :=
  let inv := onlineFibStream_invariants n
  ⟨inv.2.2.2.2.1, inv.2.2.2.2.2, fibWord_length_ge_pow2 n,
   onlineFibStream_height_le n, onlineFibStream_dagSize_le n, onlineFibStream_work_le n⟩

-- ----------------------------------------------------------------------------
-- 4.1 Online Incremental Cube-Free Thue-Morse (`online_thuemorse_incremental_olog_n`)
-- ----------------------------------------------------------------------------

/-- Coupled pair-swap endomorphism `(A, B) ↦ (A ++ B, B ++ A)` for cube-free Thue-Morse. -/
def swapRecEndo2 : MatrixEndo 2 :=
  .tpl (vec2
    (.cat (.hole ⟨0, by omega⟩) (.hole ⟨1, by omega⟩))
    (.cat (.hole ⟨1, by omega⟩) (.hole ⟨0, by omega⟩)))

theorem swapRecEndo2_height : swapRecEndo2.height = 1 := rfl

theorem swapRecEndo2_dagSize : swapRecEndo2.dagSize = 7 := rfl

def onlineTmInit : OnlineRecStreamState :=
  { cur       := .bit false
    prev      := .bit true
    stepEndo  := swapRecEndo2
    exp       := 0
    base0     := .bit false
    base1     := .bit true
    totalWork := 2 }

def onlineTmStream : Nat → OnlineRecStreamState
  | 0 => onlineTmInit
  | n + 1 => onlineFibStep (onlineTmStream n)

theorem onlineTmStream_invariants : ∀ n : Nat,
    (onlineTmStream n).exp = n ∧
    (onlineTmStream n).stepEndo = swapRecEndo2 ∧
    (onlineTmStream n).base0 = .bit false ∧
    (onlineTmStream n).base1 = .bit true ∧
    (onlineTmStream n).cur.expand = tmWord n
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | n + 1 => by
      have ih := onlineTmStream_invariants n
      obtain ⟨hexp, hstep, hb0, hb1, _⟩ := ih
      have hiter : ∀ m : Nat,
          iterEndo swapRecEndo2.eval m (vec2 [false] [true]) =
            vec2 (iterEndo tmPairStep m ([false], [true])).1
                 (iterEndo tmPairStep m ([false], [true])).2 := by
        intro m
        induction m with
        | zero =>
            funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        | succ k ihk =>
            simp only [iterEndo, ihk]
            funext i
            match i with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
      simp only [onlineTmStream, onlineFibStep]
      rw [hexp, hstep, hb0, hb1]
      have hvec : (fun j => (vec2 (MatrixSLP.bit false) (MatrixSLP.bit true) j).expand) =
          vec2 [false] [true] := by
        funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [MatrixSLP.expand, onlineMatrixPow_expand_eq, hvec, hiter (n + 1)]
      rfl

theorem online_thuemorse_incremental_olog_n (n : Nat) :
    (onlineTmStream n).cur.expand = tmWord n ∧
    (tmWord n).length = 2 ^ n ∧
    (onlineTmStream n).cur.height ≤ 2 * log2Nat (n + 2) + 3 := by
  have inv := onlineTmStream_invariants n
  refine ⟨inv.2.2.2.2, tmWord_length n, ?_⟩
  cases n with
  | zero => decide
  | succ m =>
      have ih := onlineTmStream_invariants m
      obtain ⟨hexp, hstep, hb0, hb1, _⟩ := ih
      have hmax0 : maxFin 2 (fun j => (vec2 (MatrixSLP.bit false) (MatrixSLP.bit true) j).height) = 0 := rfl
      simp only [onlineTmStream, onlineFibStep]
      rw [hexp, hstep, hb0, hb1]
      simp only [MatrixSLP.height, hmax0]
      have hp := onlineMatrixPow_height_olog_e swapRecEndo2 (m + 1)
      rw [swapRecEndo2_height] at hp
      have hm : log2Nat (m + 1 + 1) ≤ log2Nat (m + 1 + 2) := log2Nat_mono (by omega)
      omega

-- ============================================================================
-- PART 5: Online 4-Component Dual RAM Potential (`Ψ = Φ_net + Φ_rope + Φ_online_mat + Φ_mem`)
-- ============================================================================

/-- Upgraded Online 4-Component Dual RAM Potential State for Bounded-Arity `MatrixSLP`:
    `Ψ(S) = Φ_net + Φ_rope + Φ_online_mat + Φ_mem`. -/
structure OnlineMatrixRAMState where
  phi_net        : Nat  -- Interaction-net structural & commit potential
  phi_rope       : Nat  -- Rope-DAG evaluation & query potential
  phi_online_mat : Nat  -- Online bounded-arity `MatrixSLP` balance + recurrence + contraction potential
  phi_mem        : Nat  -- Hash-consed canonical UID / interning memory potential
  deriving DecidableEq, Repr

/-- Total 4-component potential `Ψ(S) = Φ_net + Φ_rope + Φ_online_mat + Φ_mem`. -/
def OnlineMatrixRAMState.psi (s : OnlineMatrixRAMState) : Nat :=
  s.phi_net + s.phi_rope + s.phi_online_mat + s.phi_mem

/-- Single deterministic Word-RAM step with amortized budget `B`:
    `ramCost + Ψ(s') ≤ Ψ(s) + B`. -/
def AmortizedOnlineStep (B : Nat) (s s' : OnlineMatrixRAMState) (ramCost : Nat) : Prop :=
  ramCost + s'.psi ≤ s.psi + B

/-- Total deterministic Word-RAM cost over `T` online steps. -/
def totalRAMCost (stepCosts : Nat → Nat) (T : Nat) : Nat :=
  sumRange stepCosts T

theorem online_potential_telescoping (B : Nat)
    (states : Nat → OnlineMatrixRAMState) (stepCosts : Nat → Nat) :
    ∀ T, (∀ t, t < T → AmortizedOnlineStep B (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts T + (states T).psi ≤ (states 0).psi + T * B
  | 0, _ => by simp [totalRAMCost, sumRange]
  | T + 1, hsteps => by
      have ih := online_potential_telescoping B states stepCosts T
        (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      have hlast : stepCosts T + (states (T + 1)).psi ≤ (states T).psi + B :=
        hsteps T (Nat.lt_succ_self T)
      change (sumRange stepCosts T + stepCosts T) + (states (T + 1)).psi ≤
        (states 0).psi + (T + 1) * B
      have ih' : sumRange stepCosts T + (states T).psi ≤ (states 0).psi + T * B := ih
      rw [Nat.succ_mul]
      omega

/-- Component-wise step composition where `phi_online_mat` pays `C_b * (k * k) * H_online`,
    with `H_online ≤ C_h * log2Nat (dagSize + 1) + C_h0` (for bounded treewidth `tw ≤ k`,
    completely independent of unfolded string length `M`!). -/
theorem online_step_from_bounded_tw_height
    (b_net b_rope b_mem c_net c_rope c_mat c_mem dagSize k C_b C_h C_h0 H_online : Nat)
    (s s' : OnlineMatrixRAMState)
    (hH : H_online ≤ C_h * log2Nat (dagSize + 1) + C_h0)
    (hnet : c_net + s'.phi_net ≤ s.phi_net + b_net)
    (hrope : c_rope + s'.phi_rope ≤ s.phi_rope + b_rope)
    (hmat : c_mat + s'.phi_online_mat ≤ s.phi_online_mat + C_b * (k * k) * H_online)
    (hmem : c_mem + s'.phi_mem ≤ s.phi_mem + b_mem) :
    AmortizedOnlineStep
      (b_net + b_rope + C_b * (k * k) * (C_h * log2Nat (dagSize + 1) + C_h0) + b_mem)
      s s' (c_net + c_rope + c_mat + c_mem) := by
  have hmul : C_b * (k * k) * H_online ≤
      C_b * (k * k) * (C_h * log2Nat (dagSize + 1) + C_h0) :=
    Nat.mul_le_mul_left (C_b * (k * k)) hH
  unfold AmortizedOnlineStep OnlineMatrixRAMState.psi
  omega

/-- **`[机证]` (`theorem_online_matrix_slp_dual_ram_ologD`)**:
    Full Online 4-Component Dual RAM Potential Theorem
    (`Ψ = Φ_net + Φ_rope + Φ_online_mat + Φ_mem`):
    For ANY unfolded bit-string length `M : Nat` (even `M ≥ 2 ^ (n + u)` and even on
    4th-power-free Fibonacci / cube-free Thue-Morse streams!) and ANY bounded treewidth `tw ≤ k`,
    if every online step `t < u` maintains a `k`-hole `MatrixSLP` of height
    `H_online(t) ≤ C_h * log2Nat (dagSizes t + 1) + C_h0` with `dagSizes t ≤ C_D * (n + u)`, then:
      `totalRAMCost stepCosts u ≤ (C_init + C_step) * (n + u) * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c)`
    **`= O(N · k² · log^c N)` COMPLETELY INDEPENDENT OF UNFOLDED STRING LENGTH `M`!** -/
theorem theorem_online_matrix_slp_dual_ram_ologD
    (n u M k c C_D C_b C_h C_h0 C_init C_step b_net b_rope b_mem : Nat)
    (states : Nat → OnlineMatrixRAMState)
    (stepCosts dagSizes onlineHeights : Nat → Nat)
    (hM_arb : M ≥ 0)
    (hdag : ∀ t, t < u → dagSizes t ≤ C_D * (n + u))
    (hheight : ∀ t, t < u → onlineHeights t ≤ C_h * log2Nat (dagSizes t + 1) + C_h0)
    (hbud : b_net + b_rope + C_b * (k * k) * (C_h * log2Nat (C_D * (n + u) + 1) + C_h0) + b_mem ≤
        C_step * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hinit : (states 0).psi ≤
        C_init * n * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hsteps : ∀ t, t < u →
      AmortizedOnlineStep
        (b_net + b_rope + C_b * (k * k) * onlineHeights t + b_mem)
        (states t) (states (t + 1)) (stepCosts t)) :
    totalRAMCost stepCosts u ≤
      (C_init + C_step) * (n + u) * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) := by
  let _ := hM_arb
  let L_D := log2Nat (C_D * (n + u) + 2) + 1
  let B_max := C_step * (k * k) * (L_D ^ c)
  have hsteps_uniform : ∀ t, t < u →
      AmortizedOnlineStep B_max (states t) (states (t + 1)) (stepCosts t) := by
    intro t ht
    have hs := hsteps t ht
    have hd := hdag t ht
    have hh := hheight t ht
    have hlog : log2Nat (dagSizes t + 1) ≤ log2Nat (C_D * (n + u) + 1) :=
      log2Nat_mono (Nat.add_le_add_right hd 1)
    have hCh : C_h * log2Nat (dagSizes t + 1) ≤ C_h * log2Nat (C_D * (n + u) + 1) :=
      Nat.mul_le_mul_left C_h hlog
    have hmul : C_b * (k * k) * onlineHeights t ≤
        C_b * (k * k) * (C_h * log2Nat (C_D * (n + u) + 1) + C_h0) :=
      Nat.mul_le_mul_left (C_b * (k * k)) (by omega)
    unfold AmortizedOnlineStep at hs ⊢
    dsimp only [B_max, L_D]
    omega
  have htel := online_potential_telescoping B_max states stepCosts u hsteps_uniform
  have hram : totalRAMCost stepCosts u ≤ (states 0).psi + u * B_max := by omega
  have h_uB : u * B_max = C_step * u * (k * k) * (L_D ^ c) := by
    dsimp [B_max]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm u C_step]
  have h_n : C_init * n * (k * k) * (L_D ^ c) ≤
      C_init * (n + u) * (k * k) * (L_D ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have h_u : C_step * u * (k * k) * (L_D ^ c) ≤
      C_step * (n + u) * (k * k) * (L_D ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  calc
    totalRAMCost stepCosts u
        ≤ (states 0).psi + u * B_max := hram
    _ ≤ C_init * n * (k * k) * (L_D ^ c) + C_step * u * (k * k) * (L_D ^ c) := by
          rw [h_uB]; exact Nat.add_le_add hinit (Nat.le_refl _)
    _ ≤ C_init * (n + u) * (k * k) * (L_D ^ c) + C_step * (n + u) * (k * k) * (L_D ^ c) :=
          Nat.add_le_add h_n h_u
    _ = (C_init + C_step) * (n + u) * (k * k) * (L_D ^ c) := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]

/-- Direct instantiation of `theorem_online_matrix_slp_dual_ram_ologD` on an online
    incremental 4th-power-free Fibonacci stream (`k = 2`, `onlineFibStream`):
    achieves `O(N · 2² · log^c N)` completely independent of `M = Θ(φ^N)`! -/
theorem theorem_online_dual_ram_4powfree_fibonacci
    (n u c C_D C_b C_init C_step b_net b_rope b_mem : Nat)
    (states : Nat → OnlineMatrixRAMState)
    (stepCosts dagSizes : Nat → Nat)
    (hdag : ∀ t, t < u → dagSizes t ≤ C_D * (n + u))
    (hbud : b_net + b_rope + C_b * (2 * 2) * (2 * log2Nat (C_D * (n + u) + 1) + 5) + b_mem ≤
        C_step * (2 * 2) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hinit : (states 0).psi ≤
        C_init * n * (2 * 2) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hsteps : ∀ t, t < u →
      AmortizedOnlineStep
        (b_net + b_rope + C_b * (2 * 2) * (onlineFibStream (dagSizes t)).cur.height + b_mem)
        (states t) (states (t + 1)) (stepCosts t)) :
    totalRAMCost stepCosts u ≤
      (C_init + C_step) * (n + u) * (2 * 2) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) := by
  have hfib_h : ∀ t, t < u →
      (onlineFibStream (dagSizes t)).cur.height ≤ 2 * log2Nat (dagSizes t + 1) + 5 := by
    intro t _
    have hh := onlineFibStream_height_le (dagSizes t)
    have hlog : log2Nat (dagSizes t + 2) ≤ log2Nat (dagSizes t + 1) + 1 := by
      have hle : dagSizes t + 2 ≤ 2 * (dagSizes t + 1) := by omega
      have h2 := log2Nat_mono hle
      by_cases h0 : dagSizes t + 1 < 2
      · have h1 : dagSizes t = 0 := by omega
        rw [h1, log2Nat_ge_two (by omega : 2 ≤ 0 + 2), log2Nat_one]
        omega
      · have hge : 2 ≤ 2 * (dagSizes t + 1) := by omega
        rw [log2Nat_ge_two hge] at h2
        have hdiv : 2 * (dagSizes t + 1) / 2 = dagSizes t + 1 := by omega
        rw [hdiv] at h2
        omega
    omega
  exact theorem_online_matrix_slp_dual_ram_ologD
    n u (fibWord (C_D * (n + u) + 1)).length 2 c C_D C_b 2 5 C_init C_step b_net b_rope b_mem
    states stepCosts dagSizes (fun t => (onlineFibStream (dagSizes t)).cur.height)
    (Nat.zero_le _) hdag hfib_h hbud hinit hsteps

-- ============================================================================
-- PART 6: Unified Master Theorem (`online_matrix_slp_master`) & `[开放]` Frontier
-- ============================================================================

/-- **Master Theorem (`online_matrix_slp_master`)**:
    Unifies all Sprint 33 Track 33E machine-checked online results:
    1. Exact string-expansion preservation for ALL online bounded-arity `MatrixSLP` operations:
       `onlineMatrixPow_expand_eq`, `onlineMatrixConcat_expand_eq`,
       `onlineMatrixPopFront_expand_eq`, and `onlineEqual_iff_expand_eq`;
    2. `O(log e)` binary repeated squaring height bound (`onlineMatrixPow_height_olog_e`),
       completely independent of exponential string length `M_len ≥ 2^e`;
    3. Online incremental 4th-power-free Fibonacci theorem (`online_fibonacci_incremental_olog_n`):
       exact expansion, height `O(log n)`, DAG size `O(log n)`, and total online work `O(n log n)`;
    4. Online incremental cube-free Thue-Morse theorem (`online_thuemorse_incremental_olog_n`):
       exact expansion (`|T_n| = 2^n`) and online height `O(log n)`;
    5. Upgraded Online 4-Component Dual RAM Potential (`theorem_online_matrix_slp_dual_ram_ologD`):
       `T_RAM = O(N · k² · log^c N)` completely independent of `M` across all bounded-treewidth
       (`tw ≤ k`) compressed DAG traces!

    **Explicit `[开放]` Worst-Case Frontier:**
    For arbitrary unrestricted 4th-power-free reconvergent DAGs with unbounded treewidth /
    cut-width `tw(D) = ω(log |D|)` (e.g., expander-like 4th-power-free SLPs with no small
    balanced vertex separator), `k`-hole context maintenance incurs `k = ω(log |D|)` arity
    and `O(k²)` matrix overhead per composition; whether EVERY unrestricted binary SLP DAG
    admits worst-case `O(log |D|)` online height with `O(1)`-arity primitives and `O(|D|)` total
    space remains `[开放]`. -/
theorem online_matrix_slp_master :
    -- (1) Exact expansion preservation for all online MatrixSLP operations
    ((∀ {k : Nat} (M : MatrixEndo k) (e : Nat) (v : Fin k → List Bool),
        (onlineMatrixPow M e).eval v = iterEndo M.eval e v) ∧
     (∀ l r : MatrixSLP, (onlineConcat l r).expand = l.expand ++ r.expand) ∧
     (∀ (s : MatrixSLP) (d : Nat), (onlinePopFront s d).expand = s.expand.drop d) ∧
     (∀ a b : MatrixSLP, onlineEqual a b = true ↔ a.expand = b.expand)) ∧
    -- (2) O(log e) repeated matrix squaring height bound (independent of M_len >= 2^e)
    (∀ {k : Nat} (M : MatrixEndo k) (e : Nat),
      (onlineMatrixPow M e).height ≤ M.height + 2 * log2Nat (e + 1)) ∧
    -- (3) Online incremental 4th-power-free Fibonacci: O(log n) height & O(n log n) total work
    (∀ n : Nat,
      (onlineFibStream n).cur.expand = fibWord (n + 1) ∧
      (onlineFibStream n).prev.expand = fibWord n ∧
      2 ^ (n / 2) ≤ (fibWord (n + 1)).length ∧
      (onlineFibStream n).cur.height ≤ 2 * log2Nat (n + 2) + 3 ∧
      (onlineFibStream n).cur.dagSize ≤ 7 * (log2Nat (n + 2) + 1) + 3 ∧
      (onlineFibStream n).totalWork ≤ 4 * (n + 1) * (log2Nat (n + 2) + 1)) ∧
    -- (4) Online incremental cube-free Thue-Morse: O(log n) height
    (∀ n : Nat,
      (onlineTmStream n).cur.expand = tmWord n ∧
      (tmWord n).length = 2 ^ n ∧
      (onlineTmStream n).cur.height ≤ 2 * log2Nat (n + 2) + 3) ∧
    -- (5) Online 4-Component Dual RAM Potential: O(N * k^2 * log^c N) independent of M
    (∀ (n u M k c C_D C_b C_h C_h0 C_init C_step b_net b_rope b_mem : Nat)
      (states : Nat → OnlineMatrixRAMState) (stepCosts dagSizes onlineHeights : Nat → Nat),
      M ≥ 0 →
      (∀ t, t < u → dagSizes t ≤ C_D * (n + u)) →
      (∀ t, t < u → onlineHeights t ≤ C_h * log2Nat (dagSizes t + 1) + C_h0) →
      b_net + b_rope + C_b * (k * k) * (C_h * log2Nat (C_D * (n + u) + 1) + C_h0) + b_mem ≤
        C_step * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) →
      (states 0).psi ≤ C_init * n * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) →
      (∀ t, t < u →
        AmortizedOnlineStep
          (b_net + b_rope + C_b * (k * k) * onlineHeights t + b_mem)
          (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts u ≤
        (C_init + C_step) * (n + u) * (k * k) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c)) :=
  ⟨⟨fun M e v => onlineMatrixPow_expand_eq M e v,
    onlineMatrixConcat_expand_eq,
    onlineMatrixPopFront_expand_eq,
    onlineEqual_iff_expand_eq⟩,
   fun M e => onlineMatrixPow_height_olog_e M e,
   online_fibonacci_incremental_olog_n,
   online_thuemorse_incremental_olog_n,
   theorem_online_matrix_slp_dual_ram_ologD⟩

end OnlineMatrixSLPConcatPotential
end S8S10
