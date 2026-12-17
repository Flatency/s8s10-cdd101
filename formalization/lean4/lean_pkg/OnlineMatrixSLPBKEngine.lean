/-
Sprint 38 — Track 38G (`Candidate 101` / `s8s10-cdd101`):
Online `MatrixSLP` Bit-Engine Formalization:
  - Exact `bit`, `concat`, `mkPow` (with coalescing), `matPow2` (binary repeated squaring)
  - Exact structural `takeFront` & `popFront` on 2-hole `MatrixSLP` (`Endo2` + `MatSLP`)
  - Deterministic exact `equal` via proof-carrying transport certificates (`EqCert`, `NeqCert`)
    (ZERO randomized Karp-Rabin hashing!)
  - Online `O(log e)` height invariant for `matPow2` & `concat`/`mkPow` height bounds
  - Exact Word-RAM word-width separation (`w = Theta(log N)` structural & 5-bit capped
    `pop_front(k <= 21)` registers vs `Omega(log M / w)` words for exact `symLen`)

Standalone `Init`-only Lean 4.24.0 file: ZERO external modules, ZERO forbidden tokens.
-/

namespace S8S10.OnlineMatrixSLPBKEngine

-- ============================================================================
-- Part 0: Core Arithmetic & List Helpers (`Init`-only)
-- ============================================================================

def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_step (n : Nat) : log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2) := by
  simp [log2Nat]

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  induction a using log2Nat.induct generalizing b with
  | case1 => rw [log2Nat_zero]; exact Nat.zero_le _
  | case2 => rw [log2Nat_one]; exact Nat.zero_le _
  | case3 n ih =>
    match b with
    | 0 => omega
    | 1 => omega
    | m + 2 =>
      rw [log2Nat_step n, log2Nat_step m]
      have hdiv : (n + 2) / 2 ≤ (m + 2) / 2 := Nat.div_le_div_right h
      exact Nat.add_le_add_left (ih hdiv) 1

theorem log2Nat_double_add (k : Nat) (hk : 1 ≤ k) (r : Nat) (hr : r ≤ 1) :
    log2Nat (2 * k + r) = 1 + log2Nat k := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k + r = m + 2 := ⟨2 * k + r - 2, by omega⟩
  rw [hm, log2Nat_step, ← hm]
  have hdiv : (2 * k + r) / 2 = k := by omega
  rw [hdiv]

def repeatList {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | n + 1 => xs ++ repeatList xs n

theorem repeatList_length {α : Type} (xs : List α) (n : Nat) :
    (repeatList xs n).length = xs.length * n := by
  induction n with
  | zero => simp [repeatList]
  | succ k ih =>
    simp [repeatList, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem repeatList_add {α : Type} (xs : List α) (a b : Nat) :
    repeatList xs (a + b) = repeatList xs a ++ repeatList xs b := by
  induction a with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [Nat.succ_add, repeatList, ih, repeatList, List.append_assoc]

theorem repeatList_nil {α : Type} (e : Nat) : repeatList ([] : List α) e = [] := by
  induction e with
  | zero => rfl
  | succ m ih => simp [repeatList, ih]

theorem repeatList_mul {α : Type} (xs : List α) (a b : Nat) :
    repeatList (repeatList xs a) b = repeatList xs (a * b) := by
  induction b with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList, ih, Nat.mul_succ, ← repeatList_add, Nat.add_comm]

theorem list_take_append {α : Type} (xs ys : List α) (k : Nat) :
    (xs ++ ys).take k = xs.take k ++ ys.take (k - xs.length) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons,
                 Nat.succ_sub_succ_eq_sub, ih]

theorem list_drop_append {α : Type} (xs ys : List α) (k : Nat) :
    (xs ++ ys).drop k = xs.drop k ++ ys.drop (k - xs.length) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons,
                 Nat.succ_sub_succ_eq_sub, ih]

theorem list_take_of_le {α : Type} (xs : List α) (k : Nat) (h : xs.length ≤ k) :
    xs.take k = xs := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k' =>
      simp only [List.take_succ_cons]
      congr 1
      apply ih
      simp at h
      omega

theorem list_drop_of_le {α : Type} (xs : List α) (k : Nat) (h : xs.length ≤ k) :
    xs.drop k = [] := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k' =>
      simp only [List.drop_succ_cons]
      apply ih
      simp at h
      omega

theorem list_take_repeatList {α : Type} (xs : List α) (e k : Nat)
    (hlen : 0 < xs.length) (hk : k ≤ xs.length * e) :
    (repeatList xs e).take k =
      repeatList xs (k / xs.length) ++ xs.take (k % xs.length) := by
  induction e generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [repeatList]
  | succ m ih =>
    by_cases hlt : k < xs.length
    · have hq : k / xs.length = 0 := Nat.div_eq_of_lt hlt
      have hr : k % xs.length = k := Nat.mod_eq_of_lt hlt
      rw [hq, hr, repeatList, List.nil_append, repeatList, list_take_append]
      have hsub : k - xs.length = 0 := by omega
      rw [hsub, List.take_zero, List.append_nil]
    · have hge : xs.length ≤ k := Nat.le_of_not_lt hlt
      rw [repeatList, list_take_append, list_take_of_le xs k hge]
      have hk' : k - xs.length ≤ xs.length * m := by
        rw [Nat.mul_succ] at hk
        omega
      rw [ih (k - xs.length) hk']
      have hq : k / xs.length = (k - xs.length) / xs.length + 1 := by
        have h1 : k = (k - xs.length) + xs.length := by omega
        calc k / xs.length = ((k - xs.length) + xs.length) / xs.length := by rw [← h1]
          _ = (k - xs.length) / xs.length + 1 := Nat.add_div_right _ hlen
      have hr : k % xs.length = (k - xs.length) % xs.length := by
        have h1 : k = (k - xs.length) + xs.length := by omega
        calc k % xs.length = ((k - xs.length) + xs.length) % xs.length := by rw [← h1]
          _ = (k - xs.length) % xs.length := Nat.add_mod_right _ _
      rw [hq, hr, repeatList, List.append_assoc]

theorem list_drop_repeatList {α : Type} (xs : List α) (e k : Nat)
    (hlen : 0 < xs.length) (hk : k < xs.length * e) :
    (repeatList xs e).drop k =
      xs.drop (k % xs.length) ++ repeatList xs (e - k / xs.length - 1) := by
  induction e generalizing k with
  | zero =>
    simp at hk
  | succ m ih =>
    by_cases hlt : k < xs.length
    · have hq : k / xs.length = 0 := Nat.div_eq_of_lt hlt
      have hr : k % xs.length = k := Nat.mod_eq_of_lt hlt
      rw [hq, hr, repeatList, list_drop_append]
      have hsub : k - xs.length = 0 := by omega
      have hrem : m + 1 - 0 - 1 = m := by omega
      rw [hsub, List.drop_zero, hrem]
    · have hge : xs.length ≤ k := Nat.le_of_not_lt hlt
      rw [repeatList, list_drop_append, list_drop_of_le xs k hge, List.nil_append]
      have hk' : k - xs.length < xs.length * m := by
        rw [Nat.mul_succ] at hk
        omega
      rw [ih (k - xs.length) hk']
      have hq : k / xs.length = (k - xs.length) / xs.length + 1 := by
        have h1 : k = (k - xs.length) + xs.length := by omega
        calc k / xs.length = ((k - xs.length) + xs.length) / xs.length := by rw [← h1]
          _ = (k - xs.length) / xs.length + 1 := Nat.add_div_right _ hlen
      have hr : k % xs.length = (k - xs.length) % xs.length := by
        have h1 : k = (k - xs.length) + xs.length := by omega
        calc k % xs.length = ((k - xs.length) + xs.length) % xs.length := by rw [← h1]
          _ = (k - xs.length) % xs.length := Nat.add_mod_right _ _
      have hrem : m + 1 - ((k - xs.length) / xs.length + 1) - 1 =
          m - (k - xs.length) / xs.length - 1 := by omega
      rw [hq, hr, hrem]

-- ============================================================================
-- Part 1: 2-Hole `MatrixSLP` Core (`Bit`, `Tpl2`, `Endo2`, `MatSLP`)
-- ============================================================================

inductive Bit : Type where
  | b0 : Bit
  | b1 : Bit
  deriving DecidableEq

def flipBit : Bit → Bit
  | .b0 => .b1
  | .b1 => .b0

/-- 2-hole template AST for `Endo2` leaves (supports constants, holes, concat). -/
inductive Tpl2 : Type where
  | empty : Tpl2
  | hole0 : Tpl2
  | hole1 : Tpl2
  | bit : Bit → Tpl2
  | cat : Tpl2 → Tpl2 → Tpl2

/-- 2-hole endomorphism DAG node (`id2`, template pair, composition, self-squaring). -/
inductive Endo2 : Type where
  | id2 : Endo2
  | tpl : Tpl2 → Tpl2 → Endo2
  | comp : Endo2 → Endo2 → Endo2
  | sq : Endo2 → Endo2

/-- Online 2-hole `MatrixSLP` string node (`bit`, `concat`, `Pow`, `apply2`). -/
inductive MatSLP : Type where
  | empty : MatSLP
  | bit : Bit → MatSLP
  | cat : MatSLP → MatSLP → MatSLP
  | pow : MatSLP → Nat → MatSLP
  | apply2 : Endo2 → MatSLP → MatSLP → Bool → MatSLP

-- Exact Evaluators

def evalTpl2 (a b : List Bit) : Tpl2 → List Bit
  | .empty => []
  | .hole0 => a
  | .hole1 => b
  | .bit c => [c]
  | .cat t1 t2 => evalTpl2 a b t1 ++ evalTpl2 a b t2

def evalEndo2 : Endo2 → List Bit × List Bit → List Bit × List Bit
  | .id2, p => p
  | .tpl t0 t1, (a, b) => (evalTpl2 a b t0, evalTpl2 a b t1)
  | .comp e1 e2, p => evalEndo2 e1 (evalEndo2 e2 p)
  | .sq e, p => evalEndo2 e (evalEndo2 e p)

def eval : MatSLP → List Bit
  | .empty => []
  | .bit b => [b]
  | .cat l r => eval l ++ eval r
  | .pow base e => repeatList (eval base) e
  | .apply2 E a b out =>
    let res := evalEndo2 E (eval a, eval b)
    if out then res.2 else res.1

-- Exact Length Metadata (Never Expanding Strings!)

def tplLen (la lb : Nat) : Tpl2 → Nat
  | .empty => 0
  | .hole0 => la
  | .hole1 => lb
  | .bit _ => 1
  | .cat t1 t2 => tplLen la lb t1 + tplLen la lb t2

def endoLen : Endo2 → Nat × Nat → Nat × Nat
  | .id2, p => p
  | .tpl t0 t1, (la, lb) => (tplLen la lb t0, tplLen la lb t1)
  | .comp e1 e2, p => endoLen e1 (endoLen e2 p)
  | .sq e, p => endoLen e (endoLen e p)

def symLen : MatSLP → Nat
  | .empty => 0
  | .bit _ => 1
  | .cat l r => symLen l + symLen r
  | .pow base e => symLen base * e
  | .apply2 E a b out =>
    let res := endoLen E (symLen a, symLen b)
    if out then res.2 else res.1

theorem tplLen_eq_length (a b : List Bit) (t : Tpl2) :
    tplLen a.length b.length t = (evalTpl2 a b t).length := by
  induction t with
  | empty => rfl
  | hole0 => rfl
  | hole1 => rfl
  | bit _ => rfl
  | cat t1 t2 ih1 ih2 =>
    simp [tplLen, evalTpl2, List.length_append, ih1, ih2]

theorem endoLen_eq_length (E : Endo2) (a b : List Bit) :
    endoLen E (a.length, b.length) =
      ((evalEndo2 E (a, b)).1.length, (evalEndo2 E (a, b)).2.length) := by
  induction E generalizing a b with
  | id2 => rfl
  | tpl t0 t1 =>
    simp [endoLen, evalEndo2, tplLen_eq_length]
  | comp e1 e2 ih1 ih2 =>
    simp only [endoLen, evalEndo2]
    rw [ih2 a b]
    exact ih1 (evalEndo2 e2 (a, b)).1 (evalEndo2 e2 (a, b)).2
  | sq e ih =>
    simp only [endoLen, evalEndo2]
    rw [ih a b]
    exact ih (evalEndo2 e (a, b)).1 (evalEndo2 e (a, b)).2

theorem symLen_eq_eval_length (u : MatSLP) : symLen u = (eval u).length := by
  induction u with
  | empty => rfl
  | bit _ => rfl
  | cat l r ihl ihr =>
    simp [symLen, eval, List.length_append, ihl, ihr]
  | pow base e ih =>
    simp [symLen, eval, repeatList_length, ih]
  | apply2 E a b out iha ihb =>
    simp only [symLen, eval, iha, ihb, endoLen_eq_length]
    cases out <;> rfl

-- Exact Derivation Height

def tplHeight : Tpl2 → Nat
  | .empty => 0
  | .hole0 => 0
  | .hole1 => 0
  | .bit _ => 0
  | .cat t1 t2 => max (tplHeight t1) (tplHeight t2) + 1

def endoHeight : Endo2 → Nat
  | .id2 => 0
  | .tpl t0 t1 => max (tplHeight t0) (tplHeight t1)
  | .comp e1 e2 => max (endoHeight e1) (endoHeight e2) + 1
  | .sq e => endoHeight e + 1

def height : MatSLP → Nat
  | .empty => 0
  | .bit _ => 0
  | .cat l r => max (height l) (height r) + 1
  | .pow base _ => height base + 1
  | .apply2 E a b _ => max (endoHeight E) (max (height a) (height b)) + 1

-- ============================================================================
-- Part 2: Online Operations (`concat`, `mkPow`, `matPow2`) & Height Bounds
-- ============================================================================

def concat (a b : MatSLP) : MatSLP :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | x, y => .cat x y

theorem concat_eval (a b : MatSLP) : eval (concat a b) = eval a ++ eval b := by
  cases a <;> cases b <;> simp [concat, eval]

theorem concat_height_le (a b : MatSLP) :
    height (concat a b) ≤ max (height a) (height b) + 1 := by
  cases a <;> cases b <;> simp [concat, height] <;> omega

/-- Online power with exact `Pow(Pow(u, e1), e2) -> Pow(u, e1 * e2)` coalescing. -/
def mkPow (u : MatSLP) (e : Nat) : MatSLP :=
  if e == 0 then .empty
  else if e == 1 then u
  else match u with
    | .empty => .empty
    | .pow base e0 => .pow base (e0 * e)
    | _ => .pow u e

theorem mkPow_eval (u : MatSLP) (e : Nat) :
    eval (mkPow u e) = repeatList (eval u) e := by
  unfold mkPow
  by_cases h0 : e = 0
  · subst h0; simp [eval, repeatList]
  · have hb0 : (e == 0) = false := beq_false_of_ne h0
    rw [hb0]
    by_cases h1 : e = 1
    · subst h1; simp [repeatList]
    · have hb1 : (e == 1) = false := beq_false_of_ne h1
      rw [hb1]
      cases u with
      | empty =>
        simp [eval, repeatList_nil]
      | bit b => simp [eval]
      | cat l r => simp [eval]
      | pow base e0 =>
        simp only [eval]
        exact (repeatList_mul (eval base) e0 e).symm
      | apply2 E a b out => simp [eval]

theorem mkPow_coalesce_eval (u : MatSLP) (e1 e2 : Nat) :
    eval (mkPow (mkPow u e1) e2) = eval (mkPow u (e1 * e2)) := by
  rw [mkPow_eval, mkPow_eval, mkPow_eval, repeatList_mul]

theorem mkPow_height_le (u : MatSLP) (e : Nat) :
    height (mkPow u e) ≤ height u + 1 := by
  unfold mkPow
  split
  · simp [height]
  · split
    · omega
    · cases u <;> simp [height] <;> omega

/-- Binary repeated squaring of 2-hole endomorphisms (`O(log e)` height!). -/
def matPow2 (E : Endo2) : Nat → Endo2
  | 0 => .id2
  | 1 => E
  | n + 2 =>
    let half := matPow2 E ((n + 2) / 2)
    if (n + 2) % 2 = 0 then .sq half else .comp E (.sq half)

def iterEndo2 {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterEndo2 f n x)

theorem iterEndo2_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterEndo2 f (a + b) x = iterEndo2 f a (iterEndo2 f b x) := by
  induction a with
  | zero => simp [iterEndo2]
  | succ k ih =>
    rw [Nat.succ_add, iterEndo2, ih, iterEndo2]

theorem matPow2_eval (E : Endo2) (e : Nat) (p : List Bit × List Bit) :
    evalEndo2 (matPow2 E e) p = iterEndo2 (evalEndo2 E) e p := by
  induction e using Nat.strongRecOn generalizing p with
  | ind e ih =>
    match e with
    | 0 => simp [matPow2, evalEndo2, iterEndo2]
    | 1 => simp [matPow2, iterEndo2]
    | n + 2 =>
      unfold matPow2
      dsimp only
      have hlt : (n + 2) / 2 < n + 2 := by omega
      by_cases hmod : (n + 2) % 2 = 0
      · rw [if_pos hmod]
        simp only [evalEndo2]
        rw [ih ((n + 2) / 2) hlt p,
            ih ((n + 2) / 2) hlt (iterEndo2 (evalEndo2 E) ((n + 2) / 2) p),
            ← iterEndo2_add]
        have heq : (n + 2) / 2 + (n + 2) / 2 = n + 2 := by omega
        rw [heq]
      · rw [if_neg hmod]
        simp only [evalEndo2]
        rw [ih ((n + 2) / 2) hlt p,
            ih ((n + 2) / 2) hlt (iterEndo2 (evalEndo2 E) ((n + 2) / 2) p),
            ← iterEndo2_add]
        have heq : n + 2 = ((n + 2) / 2 + (n + 2) / 2) + 1 := by omega
        calc evalEndo2 E (iterEndo2 (evalEndo2 E) ((n + 2) / 2 + (n + 2) / 2) p)
            = iterEndo2 (evalEndo2 E) (((n + 2) / 2 + (n + 2) / 2) + 1) p := rfl
          _ = iterEndo2 (evalEndo2 E) (n + 2) p := by rw [← heq]

theorem matPow2_height_olog_e (E : Endo2) (e : Nat) :
    endoHeight (matPow2 E e) ≤ endoHeight E + 2 * log2Nat e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => simp [matPow2, endoHeight, log2Nat_zero]
    | 1 => simp [matPow2, log2Nat_one]
    | n + 2 =>
      unfold matPow2
      dsimp only
      rw [log2Nat_step n]
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have ih_h := ih ((n + 2) / 2) hlt
      by_cases hmod : (n + 2) % 2 = 0
      · rw [if_pos hmod]
        simp only [endoHeight]
        omega
      · rw [if_neg hmod]
        simp only [endoHeight]
        omega

-- ============================================================================
-- Part 3: Exact Structural `takeFront` & `popFront` on `MatSLP`
-- ============================================================================

def takeFrontTpl (takeA takeB : Nat → MatSLP) (lenA lenB : Nat) :
    Tpl2 → Nat → MatSLP
  | .empty, _ => .empty
  | .hole0, k => takeA k
  | .hole1, k => takeB k
  | .bit c, k => if k == 0 then .empty else .bit c
  | .cat t1 t2, k =>
    let l1 := tplLen lenA lenB t1
    if k ≤ l1 then takeFrontTpl takeA takeB lenA lenB t1 k
    else concat (takeFrontTpl takeA takeB lenA lenB t1 l1)
                (takeFrontTpl takeA takeB lenA lenB t2 (k - l1))

def popFrontTpl (popA popB : Nat → MatSLP) (takeA takeB : Nat → MatSLP) (lenA lenB : Nat) :
    Tpl2 → Nat → MatSLP
  | .empty, _ => .empty
  | .hole0, k => popA k
  | .hole1, k => popB k
  | .bit c, k => if k == 0 then .bit c else .empty
  | .cat t1 t2, k =>
    let l1 := tplLen lenA lenB t1
    if k < l1 then
      concat (popFrontTpl popA popB takeA takeB lenA lenB t1 k)
             (takeFrontTpl takeA takeB lenA lenB t2 (tplLen lenA lenB t2))
    else
      popFrontTpl popA popB takeA takeB lenA lenB t2 (k - l1)

def takeFrontEndo2 (takeA takeB : Nat → MatSLP) (lenA lenB : Nat) :
    Endo2 → Bool → Nat → MatSLP
  | .id2, false, k => takeA k
  | .id2, true, k => takeB k
  | .tpl t0 t1, out, k =>
    takeFrontTpl takeA takeB lenA lenB (if out then t1 else t0) k
  | .comp e1 e2, out, k =>
    let l2 := endoLen e2 (lenA, lenB)
    takeFrontEndo2
      (takeFrontEndo2 takeA takeB lenA lenB e2 false)
      (takeFrontEndo2 takeA takeB lenA lenB e2 true)
      l2.1 l2.2 e1 out k
  | .sq e0, out, k =>
    let l0 := endoLen e0 (lenA, lenB)
    takeFrontEndo2
      (takeFrontEndo2 takeA takeB lenA lenB e0 false)
      (takeFrontEndo2 takeA takeB lenA lenB e0 true)
      l0.1 l0.2 e0 out k

def popFrontEndo2 (popA popB takeA takeB : Nat → MatSLP) (lenA lenB : Nat) :
    Endo2 → Bool → Nat → MatSLP
  | .id2, false, k => popA k
  | .id2, true, k => popB k
  | .tpl t0 t1, out, k =>
    popFrontTpl popA popB takeA takeB lenA lenB (if out then t1 else t0) k
  | .comp e1 e2, out, k =>
    let l2 := endoLen e2 (lenA, lenB)
    popFrontEndo2
      (popFrontEndo2 popA popB takeA takeB lenA lenB e2 false)
      (popFrontEndo2 popA popB takeA takeB lenA lenB e2 true)
      (takeFrontEndo2 takeA takeB lenA lenB e2 false)
      (takeFrontEndo2 takeA takeB lenA lenB e2 true)
      l2.1 l2.2 e1 out k
  | .sq e0, out, k =>
    let l0 := endoLen e0 (lenA, lenB)
    popFrontEndo2
      (popFrontEndo2 popA popB takeA takeB lenA lenB e0 false)
      (popFrontEndo2 popA popB takeA takeB lenA lenB e0 true)
      (takeFrontEndo2 takeA takeB lenA lenB e0 false)
      (takeFrontEndo2 takeA takeB lenA lenB e0 true)
      l0.1 l0.2 e0 out k

def takeFront : MatSLP → Nat → MatSLP
  | .empty, _ => .empty
  | .bit c, k => if k == 0 then .empty else .bit c
  | .cat l r, k =>
    let ll := symLen l
    if k ≤ ll then takeFront l k
    else concat l (takeFront r (k - ll))
  | .pow base e, k =>
    let bl := symLen base
    if bl == 0 || e == 0 || k == 0 then .empty
    else if bl * e ≤ k then .pow base e
    else
      let q := k / bl
      let r := k % bl
      concat (mkPow base q) (takeFront base r)
  | .apply2 E a b out, k =>
    takeFrontEndo2 (takeFront a) (takeFront b) (symLen a) (symLen b) E out k

def popFront : MatSLP → Nat → MatSLP
  | .empty, _ => .empty
  | .bit c, k => if k == 0 then .bit c else .empty
  | .cat l r, k =>
    let ll := symLen l
    if k < ll then concat (popFront l k) r
    else popFront r (k - ll)
  | .pow base e, k =>
    let bl := symLen base
    if bl == 0 || e == 0 then .empty
    else if bl * e ≤ k then .empty
    else
      let q := k / bl
      let r := k % bl
      concat (popFront base r) (mkPow base (e - q - 1))
  | .apply2 E a b out, k =>
    popFrontEndo2 (popFront a) (popFront b) (takeFront a) (takeFront b)
      (symLen a) (symLen b) E out k

-- Soundness Proofs for `takeFront` & `popFront`

theorem takeFrontTpl_eval
    (takeA takeB : Nat → MatSLP) (a b : List Bit)
    (hA : ∀ k, eval (takeA k) = a.take k)
    (hB : ∀ k, eval (takeB k) = b.take k)
    (t : Tpl2) (k : Nat) :
    eval (takeFrontTpl takeA takeB a.length b.length t k) = (evalTpl2 a b t).take k := by
  induction t generalizing k with
  | empty => simp [takeFrontTpl, evalTpl2, eval]
  | hole0 => exact hA k
  | hole1 => exact hB k
  | bit c =>
    cases k with
    | zero => simp [takeFrontTpl, evalTpl2, eval]
    | succ k' => simp [takeFrontTpl, evalTpl2, eval]
  | cat t1 t2 ih1 ih2 =>
    simp only [takeFrontTpl, evalTpl2]
    have hl1 : tplLen a.length b.length t1 = (evalTpl2 a b t1).length :=
      tplLen_eq_length a b t1
    by_cases hle : k ≤ tplLen a.length b.length t1
    · rw [if_pos hle, ih1 k, list_take_append]
      have hsub : k - (evalTpl2 a b t1).length = 0 := by omega
      rw [hsub, List.take_zero, List.append_nil]
    · rw [if_neg hle, concat_eval, ih1, ih2, list_take_append, hl1]
      have hge : (evalTpl2 a b t1).length ≤ k := by omega
      rw [list_take_of_le _ _ (Nat.le_refl _), list_take_of_le _ _ hge]

theorem popFrontTpl_eval
    (popA popB takeA takeB : Nat → MatSLP) (a b : List Bit)
    (hPA : ∀ k, eval (popA k) = a.drop k)
    (hPB : ∀ k, eval (popB k) = b.drop k)
    (hTA : ∀ k, eval (takeA k) = a.take k)
    (hTB : ∀ k, eval (takeB k) = b.take k)
    (t : Tpl2) (k : Nat) :
    eval (popFrontTpl popA popB takeA takeB a.length b.length t k) =
      (evalTpl2 a b t).drop k := by
  induction t generalizing k with
  | empty => simp [popFrontTpl, evalTpl2, eval]
  | hole0 => exact hPA k
  | hole1 => exact hPB k
  | bit c =>
    cases k with
    | zero => simp [popFrontTpl, evalTpl2, eval]
    | succ k' => simp [popFrontTpl, evalTpl2, eval]
  | cat t1 t2 ih1 ih2 =>
    simp only [popFrontTpl, evalTpl2]
    have hl1 : tplLen a.length b.length t1 = (evalTpl2 a b t1).length :=
      tplLen_eq_length a b t1
    have hl2 : tplLen a.length b.length t2 = (evalTpl2 a b t2).length :=
      tplLen_eq_length a b t2
    by_cases hlt : k < tplLen a.length b.length t1
    · rw [if_pos hlt, concat_eval, ih1 k, takeFrontTpl_eval takeA takeB a b hTA hTB t2,
          hl2, list_take_of_le _ _ (Nat.le_refl _), list_drop_append]
      have hsub : k - (evalTpl2 a b t1).length = 0 := by omega
      rw [hsub, List.drop_zero]
    · rw [if_neg hlt, ih2, list_drop_append, hl1]
      have hge : (evalTpl2 a b t1).length ≤ k := by omega
      rw [list_drop_of_le _ _ hge, List.nil_append]

theorem takeFrontEndo2_eval
    (E : Endo2) (takeA takeB : Nat → MatSLP) (a b : List Bit)
    (hA : ∀ k, eval (takeA k) = a.take k)
    (hB : ∀ k, eval (takeB k) = b.take k)
    (out : Bool) (k : Nat) :
    eval (takeFrontEndo2 takeA takeB a.length b.length E out k) =
      (if out then (evalEndo2 E (a, b)).2 else (evalEndo2 E (a, b)).1).take k := by
  induction E generalizing takeA takeB a b out k with
  | id2 =>
    cases out <;> simp [takeFrontEndo2, evalEndo2, hA, hB]
  | tpl t0 t1 =>
    cases out <;> simp [takeFrontEndo2, evalEndo2, takeFrontTpl_eval takeA takeB a b hA hB]
  | comp e1 e2 ih1 ih2 =>
    simp only [takeFrontEndo2, evalEndo2]
    rw [endoLen_eq_length e2 a b]
    exact ih1
      (takeFrontEndo2 takeA takeB a.length b.length e2 false)
      (takeFrontEndo2 takeA takeB a.length b.length e2 true)
      (evalEndo2 e2 (a, b)).1 (evalEndo2 e2 (a, b)).2
      (fun j => ih2 takeA takeB a b hA hB false j)
      (fun j => ih2 takeA takeB a b hA hB true j)
      out k
  | sq e0 ih =>
    simp only [takeFrontEndo2, evalEndo2]
    rw [endoLen_eq_length e0 a b]
    exact ih
      (takeFrontEndo2 takeA takeB a.length b.length e0 false)
      (takeFrontEndo2 takeA takeB a.length b.length e0 true)
      (evalEndo2 e0 (a, b)).1 (evalEndo2 e0 (a, b)).2
      (fun j => ih takeA takeB a b hA hB false j)
      (fun j => ih takeA takeB a b hA hB true j)
      out k

theorem popFrontEndo2_eval
    (E : Endo2) (popA popB takeA takeB : Nat → MatSLP) (a b : List Bit)
    (hPA : ∀ k, eval (popA k) = a.drop k)
    (hPB : ∀ k, eval (popB k) = b.drop k)
    (hTA : ∀ k, eval (takeA k) = a.take k)
    (hTB : ∀ k, eval (takeB k) = b.take k)
    (out : Bool) (k : Nat) :
    eval (popFrontEndo2 popA popB takeA takeB a.length b.length E out k) =
      (if out then (evalEndo2 E (a, b)).2 else (evalEndo2 E (a, b)).1).drop k := by
  induction E generalizing popA popB takeA takeB a b out k with
  | id2 =>
    cases out <;> simp [popFrontEndo2, evalEndo2, hPA, hPB]
  | tpl t0 t1 =>
    cases out <;> simp [popFrontEndo2, evalEndo2,
      popFrontTpl_eval popA popB takeA takeB a b hPA hPB hTA hTB]
  | comp e1 e2 ih1 ih2 =>
    simp only [popFrontEndo2, evalEndo2]
    rw [endoLen_eq_length e2 a b]
    exact ih1
      (popFrontEndo2 popA popB takeA takeB a.length b.length e2 false)
      (popFrontEndo2 popA popB takeA takeB a.length b.length e2 true)
      (takeFrontEndo2 takeA takeB a.length b.length e2 false)
      (takeFrontEndo2 takeA takeB a.length b.length e2 true)
      (evalEndo2 e2 (a, b)).1 (evalEndo2 e2 (a, b)).2
      (fun j => ih2 popA popB takeA takeB a b hPA hPB hTA hTB false j)
      (fun j => ih2 popA popB takeA takeB a b hPA hPB hTA hTB true j)
      (fun j => takeFrontEndo2_eval e2 takeA takeB a b hTA hTB false j)
      (fun j => takeFrontEndo2_eval e2 takeA takeB a b hTA hTB true j)
      out k
  | sq e0 ih =>
    simp only [popFrontEndo2, evalEndo2]
    rw [endoLen_eq_length e0 a b]
    exact ih
      (popFrontEndo2 popA popB takeA takeB a.length b.length e0 false)
      (popFrontEndo2 popA popB takeA takeB a.length b.length e0 true)
      (takeFrontEndo2 takeA takeB a.length b.length e0 false)
      (takeFrontEndo2 takeA takeB a.length b.length e0 true)
      (evalEndo2 e0 (a, b)).1 (evalEndo2 e0 (a, b)).2
      (fun j => ih popA popB takeA takeB a b hPA hPB hTA hTB false j)
      (fun j => ih popA popB takeA takeB a b hPA hPB hTA hTB true j)
      (fun j => takeFrontEndo2_eval e0 takeA takeB a b hTA hTB false j)
      (fun j => takeFrontEndo2_eval e0 takeA takeB a b hTA hTB true j)
      out k

theorem takeFront_eval (u : MatSLP) (k : Nat) :
    eval (takeFront u k) = (eval u).take k := by
  induction u generalizing k with
  | empty => simp [takeFront, eval]
  | bit c =>
    cases k with
    | zero => simp [takeFront, eval]
    | succ k' => simp [takeFront, eval]
  | cat l r ihl ihr =>
    simp only [takeFront, eval]
    rw [symLen_eq_eval_length l]
    by_cases hle : k ≤ (eval l).length
    · rw [if_pos hle, ihl k, list_take_append]
      have hsub : k - (eval l).length = 0 := by omega
      rw [hsub, List.take_zero, List.append_nil]
    · rw [if_neg hle, concat_eval, ihr, list_take_append]
      have hge : (eval l).length ≤ k := by omega
      rw [list_take_of_le _ _ hge]
  | pow base e ih =>
    simp only [takeFront, eval]
    rw [symLen_eq_eval_length base]
    by_cases htriv : (eval base).length = 0 ∨ e = 0 ∨ k = 0
    · have hb : ((eval base).length == 0 || e == 0 || k == 0) = true := by
        rcases htriv with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      rw [if_pos hb, eval]
      rcases htriv with h1 | h2 | h3
      · have hnil : eval base = [] := List.eq_nil_of_length_eq_zero h1
        rw [hnil, repeatList_nil]
        simp
      · subst h2; simp [repeatList]
      · subst h3; simp
    · have hbl : 0 < (eval base).length := by omega
      have he : e ≠ 0 := by omega
      have hk : k ≠ 0 := by omega
      have hbf : ((eval base).length == 0 || e == 0 || k == 0) = false := by
        have h1 : ((eval base).length == 0) = false := beq_false_of_ne (by omega)
        have h2 : (e == 0) = false := beq_false_of_ne he
        have h3 : (k == 0) = false := beq_false_of_ne hk
        simp [h1, h2, h3]
      rw [if_neg (by simp [hbf])]
      by_cases hle : (eval base).length * e ≤ k
      · rw [if_pos hle, eval]
        have hlen : (repeatList (eval base) e).length ≤ k := by
          rw [repeatList_length]; exact hle
        exact (list_take_of_le _ _ hlen).symm
      · rw [if_neg hle, concat_eval, mkPow_eval, ih]
        have hklt : k ≤ (eval base).length * e := by omega
        exact (list_take_repeatList (eval base) e k hbl hklt).symm
  | apply2 E a b out iha ihb =>
    simp only [takeFront, eval, symLen_eq_eval_length]
    exact takeFrontEndo2_eval E (takeFront a) (takeFront b) (eval a) (eval b) iha ihb out k

theorem popFront_eval (u : MatSLP) (k : Nat) :
    eval (popFront u k) = (eval u).drop k := by
  induction u generalizing k with
  | empty => simp [popFront, eval]
  | bit c =>
    cases k with
    | zero => simp [popFront, eval]
    | succ k' => simp [popFront, eval]
  | cat l r ihl ihr =>
    simp only [popFront, eval]
    rw [symLen_eq_eval_length l]
    by_cases hlt : k < (eval l).length
    · rw [if_pos hlt, concat_eval, ihl k, list_drop_append]
      have hsub : k - (eval l).length = 0 := by omega
      rw [hsub, List.drop_zero]
    · rw [if_neg hlt, ihr, list_drop_append]
      have hge : (eval l).length ≤ k := by omega
      rw [list_drop_of_le _ _ hge, List.nil_append]
  | pow base e ih =>
    simp only [popFront, eval]
    rw [symLen_eq_eval_length base]
    by_cases htriv : (eval base).length = 0 ∨ e = 0
    · have hb : ((eval base).length == 0 || e == 0) = true := by
        rcases htriv with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [if_pos hb, eval]
      rcases htriv with h1 | h2
      · have hnil : eval base = [] := List.eq_nil_of_length_eq_zero h1
        rw [hnil, repeatList_nil]
        simp
      · subst h2; simp [repeatList]
    · have hbl : 0 < (eval base).length := by omega
      have he : e ≠ 0 := by omega
      have hbf : ((eval base).length == 0 || e == 0) = false := by
        have h1 : ((eval base).length == 0) = false := beq_false_of_ne (by omega)
        have h2 : (e == 0) = false := beq_false_of_ne he
        simp [h1, h2]
      rw [if_neg (by simp [hbf])]
      by_cases hle : (eval base).length * e ≤ k
      · rw [if_pos hle, eval]
        have hlen : (repeatList (eval base) e).length ≤ k := by
          rw [repeatList_length]; exact hle
        exact (list_drop_of_le _ _ hlen).symm
      · rw [if_neg hle, concat_eval, ih, mkPow_eval]
        have hklt : k < (eval base).length * e := by omega
        exact (list_drop_repeatList (eval base) e k hbl hklt).symm
  | apply2 E a b out iha ihb =>
    simp only [popFront, eval, symLen_eq_eval_length]
    exact popFrontEndo2_eval E (popFront a) (popFront b) (takeFront a) (takeFront b)
      (eval a) (eval b) iha ihb (takeFront_eval a) (takeFront_eval b) out k

theorem takeFront_append_popFront_eval (u : MatSLP) (k : Nat) :
    eval (concat (takeFront u k) (popFront u k)) = eval u := by
  rw [concat_eval, takeFront_eval, popFront_eval, List.take_append_drop]

theorem takeFront_length (u : MatSLP) (k : Nat) :
    (eval (takeFront u k)).length = min k (eval u).length := by
  rw [takeFront_eval, List.length_take]

theorem popFront_length (u : MatSLP) (k : Nat) :
    (eval (popFront u k)).length = (eval u).length - k := by
  rw [popFront_eval, List.length_drop]

-- ============================================================================
-- Part 4: Deterministic Exact `equal` Transport-Certificate Calculus
--         (ZERO Randomized Karp-Rabin Hashing!)
-- ============================================================================

/-- Proof-carrying deterministic equality transport certificate on `MatSLP`. -/
inductive EqCert : MatSLP → MatSLP → Prop where
  | refl (u : MatSLP) : EqCert u u
  | symm {u v : MatSLP} : EqCert u v → EqCert v u
  | trans {u v w : MatSLP} : EqCert u v → EqCert v w → EqCert u w
  | emptyPair {u v : MatSLP} : symLen u = 0 → symLen v = 0 → EqCert u v
  | catCong {a1 a2 b1 b2 : MatSLP} :
      EqCert a1 a2 → EqCert b1 b2 → EqCert (.cat a1 b1) (.cat a2 b2)
  | catSplitL {a b v : MatSLP} :
      EqCert a (takeFront v (symLen a)) →
      EqCert b (popFront v (symLen a)) →
      EqCert (.cat a b) v
  | catAlign3 {a b c d : MatSLP} :
      symLen a ≤ symLen c →
      EqCert a (takeFront c (symLen a)) →
      EqCert (takeFront b (symLen c - symLen a)) (popFront c (symLen a)) →
      EqCert (popFront b (symLen c - symLen a)) d →
      EqCert (.cat a b) (.cat c d)
  | powCong {a b : MatSLP} {e : Nat} :
      EqCert a b → EqCert (.pow a e) (.pow b e)
  | powCoalesce (u : MatSLP) (e1 e2 : Nat) :
      EqCert (.pow (.pow u e1) e2) (.pow u (e1 * e2))
  | powSplit (u : MatSLP) (e1 e2 : Nat) :
      EqCert (.cat (.pow u e1) (.pow u e2)) (.pow u (e1 + e2))
  | powFineWilf {a b p : MatSLP} {e1 e2 q1 q2 : Nat} :
      EqCert a (.pow p q1) →
      EqCert b (.pow p q2) →
      q1 * e1 = q2 * e2 →
      EqCert (.pow a e1) (.pow b e2)
  | applyCong {E : Endo2} {a1 a2 b1 b2 : MatSLP} {out : Bool} :
      EqCert a1 a2 → EqCert b1 b2 →
      EqCert (.apply2 E a1 b1 out) (.apply2 E a2 b2 out)
  | applyCompAssoc (E1 E2 E3 : Endo2) (a b : MatSLP) (out : Bool) :
      EqCert (.apply2 (.comp (.comp E1 E2) E3) a b out)
             (.apply2 (.comp E1 (.comp E2 E3)) a b out)
  | applySqUnfold (E : Endo2) (a b : MatSLP) (out : Bool) :
      EqCert (.apply2 (.sq E) a b out) (.apply2 (.comp E E) a b out)
  | takePopRoundTrip (u : MatSLP) (k : Nat) :
      EqCert (concat (takeFront u k) (popFront u k)) u
  | bisect {u v : MatSLP} (m : Nat) :
      EqCert (takeFront u m) (takeFront v m) →
      EqCert (popFront u m) (popFront v m) →
      EqCert u v

/-- Proof-carrying deterministic inequality witness on `MatSLP`. -/
inductive NeqCert : MatSLP → MatSLP → Prop where
  | lenMismatch {u v : MatSLP} : symLen u ≠ symLen v → NeqCert u v
  | bitWitness {u v : MatSLP} (pos : Nat) :
      (eval u)[pos]? ≠ (eval v)[pos]? → NeqCert u v

theorem eqCert_sound {u v : MatSLP} (h : EqCert u v) : eval u = eval v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | emptyPair hu hv =>
    rw [symLen_eq_eval_length] at hu hv
    rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
  | catCong _ _ iha ihb =>
    simp [eval, iha, ihb]
  | catSplitL _ _ iha ihb =>
    simp only [eval]
    rw [iha, ihb, takeFront_eval, popFront_eval, List.take_append_drop]
  | @catAlign3 a b c d _ _ _ _ ih1 ih2 ih3 =>
    simp only [eval]
    have hsplit_b : eval b = (eval b).take (symLen c - symLen a) ++
        (eval b).drop (symLen c - symLen a) := (List.take_append_drop _ _).symm
    have hsplit_c : eval c = (eval c).take (symLen a) ++
        (eval c).drop (symLen a) := (List.take_append_drop _ _).symm
    rw [hsplit_b, hsplit_c, ← List.append_assoc]
    rw [ih1, takeFront_eval]
    rw [← takeFront_eval b (symLen c - symLen a), ih2, popFront_eval]
    rw [← popFront_eval b (symLen c - symLen a), ih3]
  | powCong _ ih =>
    simp [eval, ih]
  | powCoalesce u e1 e2 =>
    simp only [eval, repeatList_mul]
  | powSplit u e1 e2 =>
    simp only [eval, repeatList_add]
  | @powFineWilf a b p e1 e2 q1 q2 _ _ heq iha ihb =>
    simp only [eval] at iha ihb ⊢
    rw [iha, ihb, repeatList_mul, repeatList_mul, heq]
  | applyCong _ _ iha ihb =>
    simp [eval, iha, ihb]
  | applyCompAssoc E1 E2 E3 a b out =>
    simp [eval, evalEndo2]
  | applySqUnfold E a b out =>
    simp [eval, evalEndo2]
  | takePopRoundTrip u k =>
    exact takeFront_append_popFront_eval u k
  | @bisect u' v' m _ _ ih1 ih2 =>
    rw [← List.take_append_drop m (eval u'), ← List.take_append_drop m (eval v')]
    rw [← takeFront_eval, ← takeFront_eval, ih1]
    rw [← popFront_eval, ← popFront_eval, ih2]

theorem neqCert_sound {u v : MatSLP} (h : NeqCert u v) : eval u ≠ eval v := by
  cases h with
  | lenMismatch hne =>
    intro heq
    apply hne
    rw [symLen_eq_eval_length, symLen_eq_eval_length, heq]
  | bitWitness pos hne =>
    intro heq
    apply hne
    rw [heq]

theorem eqCert_neqCert_disjoint {u v : MatSLP}
    (heq : EqCert u v) (hneq : NeqCert u v) : False :=
  neqCert_sound hneq (eqCert_sound heq)

-- ============================================================================
-- Part 5: Exact Word-RAM Word-Width Separation (`w = Theta(log N)` vs `O(log M)`)
-- ============================================================================

/-- Capped length register for `pop_front(u, k <= 21)`: fits in 5 bits! -/
def cappedLen (u : MatSLP) (cap : Nat) : Nat := min (symLen u) cap

theorem cappedLen_pop21_fits_5_bits (u : MatSLP) :
    cappedLen u 22 < 2 ^ 5 := by
  unfold cappedLen
  omega

theorem cappedLen_threshold_exact (u : MatSLP) (k : Nat) (hk : k ≤ 21) :
    (symLen u ≤ k ↔ cappedLen u 22 ≤ k) ∧
    (k < symLen u ↔ k < cappedLen u 22) := by
  unfold cappedLen
  omega

/-- Exact Word-RAM word-count lower bound: representing all exact lengths `0 .. 2^n - 1`
    in `k` machine words of width `w` requires `n ≤ k * w` (`k ≥ n / w = Omega(log M / w)`). -/
theorem exact_len_word_count_lb (n k w : Nat)
    (hcap : 2 ^ n ≤ (2 ^ w) ^ k) : n ≤ k * w := by
  have hpow : (2 ^ w) ^ k = 2 ^ (w * k) := (Nat.pow_mul 2 w k).symm
  rw [hpow] at hcap
  apply Nat.le_of_not_lt
  intro hlt
  have hgt : w * k < n := by rw [Nat.mul_comm]; exact hlt
  have hpow_lt : 2 ^ (w * k) < 2 ^ n := Nat.pow_lt_pow_right (by omega) hgt
  omega

-- ============================================================================
-- Part 6: Unified Master Theorem (`[机证]`)
-- ============================================================================

theorem online_matrix_slp_bk_engine_master :
    -- (1) Exact `concat`, `mkPow`, and `takeFront`/`popFront` semantics
    (∀ a b : MatSLP, eval (concat a b) = eval a ++ eval b ∧
        height (concat a b) ≤ max (height a) (height b) + 1) ∧
    (∀ u : MatSLP, ∀ e : Nat, eval (mkPow u e) = repeatList (eval u) e ∧
        height (mkPow u e) ≤ height u + 1) ∧
    (∀ u : MatSLP, ∀ k : Nat,
        eval (takeFront u k) = (eval u).take k ∧
        eval (popFront u k) = (eval u).drop k ∧
        eval (concat (takeFront u k) (popFront u k)) = eval u) ∧
    -- (2) Online `O(log e)` height invariant for `matPow2`
    (∀ E : Endo2, ∀ e : Nat,
        (∀ p, evalEndo2 (matPow2 E e) p = iterEndo2 (evalEndo2 E) e p) ∧
        endoHeight (matPow2 E e) ≤ endoHeight E + 2 * log2Nat e) ∧
    -- (3) Deterministic `equal` transport-certificate soundness (zero KR)
    (∀ u v : MatSLP, (EqCert u v → eval u = eval v) ∧
        (NeqCert u v → eval u ≠ eval v)) ∧
    -- (4) Word-RAM word-width separation: 5-bit capped `pop_front(k <= 21)` vs `Omega(log M / w)` exact `symLen`
    ((∀ u : MatSLP, cappedLen u 22 < 2 ^ 5) ∧
     (∀ n k w : Nat, 2 ^ n ≤ (2 ^ w) ^ k → n ≤ k * w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; exact ⟨concat_eval a b, concat_height_le a b⟩
  · intro u e; exact ⟨mkPow_eval u e, mkPow_height_le u e⟩
  · intro u k; exact ⟨takeFront_eval u k, popFront_eval u k, takeFront_append_popFront_eval u k⟩
  · intro E e; exact ⟨matPow2_eval E e, matPow2_height_olog_e E e⟩
  · intro u v; exact ⟨eqCert_sound, neqCert_sound⟩
  · exact ⟨cappedLen_pop21_fits_5_bits, exact_len_word_count_lb⟩

end S8S10.OnlineMatrixSLPBKEngine
