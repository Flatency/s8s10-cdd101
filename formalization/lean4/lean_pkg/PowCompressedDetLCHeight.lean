/-!
# Sprint 67 — Track 67C1 (`s8s10-cdd101`):
# `PowDetLC` Run-Length / Power-Compressed Canonical Rope Height Prover
# (Standalone `Init`-Only Lean `4.24.0`, 100% Constructive, ZERO Non-Constructive Choice!)

Breaks the `H_max = Ω(log M)` height barrier on periodic and power-tower strings using
Run-Length / Power-Compressed Canonical `PowDetLC` ropes (`leaf c | cat l r | pow base exp`),
where `powHeight (pow base exp) = powHeight base + 1` is completely independent of `exp`
(`O(1)` height even for `exp = 2^{2^k}`!).

Core machine-checked pillars in this module:
1. **Algebraic `PowNode` & Okasaki RB-Interned `PowStore`**:
   - Exact semantics `evalPow : PowNode α → List α`, canonical primitive-root invariant
     (`2 ≤ exp`, `base` not itself a `pow`), exact height `powHeight (pow b e) = powHeight b + 1`,
     and hash-consed DAG store `PowStore` with verified `O(log (|st| + 1))` Okasaki Red-Black
     BST interning (`rbHeight ≤ 2 · natLog2 (size + 1)`).
2. **Exact Sound Primitives in `O(H_pow · polylog)` RAM (`theorem_powDetLC_primitives_sound_and_height_cost`)**:
   - `powRepeat` (merges nested powers `pow (pow b e1) e2 = pow b (e1 * e2)` with `ΔH = 0` on
     existing powers and `ΔH ≤ 1` overall, in `O(log |st|)` RAM!),
   - `powConcat` (coalesces adjacent identical bases `pow b e1 ++ pow b e2 = pow b (e1 + e2)`
     in `O(log |st|)` RAM!),
   - `powSplit` (splits inside `pow b e` via `q = idx / len(b)` and `rem = idx % len(b)` into
     `pow b q ++ prefix(b, rem)` and `suffix(b, rem) ++ pow b (e - q - 1)`, with height growth
     `≤ H_pow + 1` and `O((H_pow + 1) · log(|st| + H_pow + 2))` RAM!),
   - `powCharAt` (unconditional `O(H_pow)` random access, `0` store mutations),
   - `powLCPTopDown` (zero-allocation top-down synchronized descent skipping equal `pow` blocks
     in `O(1)` via `min(e1, e2)` — unconditional soundness + exact `O(1)` same-base & `O(H_pow)`
     aligned/split/locally-consistent complexity!),
   - `powTrailingOnes`, `powStripTrailingOnes`, and `powCompareToOne` (exact Thompson-`F` dyadic
     primitives in `O(H_pow)` / `O(1)`!).
3. **Exponential Height Separation & `66C` Tri-Linear Bridge Collapse
   (`theorem_powDetLC_exp_height_separation_over_plain_detLC`)**:
   - Concrete power-tower families `powExpTower k` (length `2^{2^k}`, `PowDetLC` height `≤ 2` vs
     plain `DetLC` height `Ω(2^k)`), `powQuadTower k` (length `2^{k^2}`, `PowDetLC` height `≤ 2`
     vs plain `DetLC` height `Ω(k^2)`), and non-collapsing nested distinct-period family
     `nestedPeriodicFamily k` (length `≥ 2^{2^k - 1}`, `PowDetLC` height `2 · k` vs plain `DetLC`
     height `Ω(2^k)`),
   - Exact collapse of `66C`'s tri-linear Conjecture A bridge from `O(N^3 · log^4 N)` straight
     down to `O((n + u) · W · log W · polylog N)`!
4. **Zero-Assumption (`∅`) Executable Witnesses & Grand Capstone
   (`track67c1_pow_compressed_detlc_height_master`)**:
   - Kernel-certified `rfl` witnesses on `2^{20}`-length (`1,048,576`) and `2^{32}`-length
     (`4,294,967,296`) ropes in `O(1)` height with literally ZERO foundational assumptions!
-/

namespace S8S10.PowCompressedDetLCHeight

/-! ============================================================================
    SECTION 1: Constructive Preliminaries (`natLog2`, `repeatList`, `listLCPNat`,
               Trailing-Ones Algebra, & Exact Dyadic Rationals `DyadPos`)
    ============================================================================ -/

/-- Self-contained strong induction on `Nat` (100% constructive, `Init`-only). -/
theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ r ih =>
      intro m hm
      by_cases hlt : m < r
      · exact ih m hlt
      · have heq : m = r := by omega
        subst heq
        exact step m ih
  exact hall (n + 1) n (Nat.lt_succ_self n)

theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

theorem nat_pow_mono_exp {a k1 k2 : Nat} (ha : 1 ≤ a) (h : k1 ≤ k2) : a ^ k1 ≤ a ^ k2 :=
  Nat.pow_le_pow_right ha h

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow2_lt_pow2_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  have h2 : 2 ^ a < 2 ^ (a + 1) := by rw [Nat.pow_succ]; have := pow2_pos a; omega
  exact Nat.lt_of_lt_of_le h2 h1

theorem le_of_pow2_le_pow2 {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by omega
    have hpow := pow2_lt_pow2_of_lt hlt
    exact False.elim (by omega)

theorem lt_of_pow2_lt_pow2 {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hle : b ≤ a := by omega
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
    exact False.elim (by omega)

theorem nat_beq_eq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true :=
  decide_eq_true h

theorem nat_beq_ne {a b : Nat} (h : a ≠ b) : ¬ ((a == b) = true) :=
  fun ht => h (of_decide_eq_true ht)

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (of_decide_eq_true hb))

theorem list_head?_append_of_ne_nil {α : Type} {xs ys : List α} (hne : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

theorem list_getLast?_cons_of_ne_nil {α : Type} (x : α) {xs : List α} (hne : xs ≠ []) :
    (x :: xs).getLast? = xs.getLast? := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

/-! ### Constructive Base-2 Logarithm (`natLog2`) -/

def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat :=
  natLog2Aux n n

private theorem natLog2Aux_pow_bound : ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero => intro n hn; simp [natLog2Aux]; omega
  | succ f ih =>
    intro n hn
    unfold natLog2Aux
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]
      have hsub := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := by
        rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) :=
  natLog2Aux_pow_bound n n (Nat.le_refl n)

private theorem natLog2Aux_pow_lower : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n → 2 ^ (natLog2Aux fuel n) ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro n hn h1; omega
  | succ f ih =>
    intro n hn h1
    unfold natLog2Aux
    by_cases hle1 : n ≤ 1
    · rw [if_pos hle1]; simp; omega
    · rw [if_neg hle1]
      have hsub := ih (n / 2) (by omega) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 ^ (natLog2Aux f (n / 2)) * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_lower {n : Nat} (h1 : 1 ≤ n) : 2 ^ (natLog2 n) ≤ n :=
  natLog2Aux_pow_lower n n (Nat.le_refl n) h1

private theorem natLog2Aux_mono : ∀ (fuel1 fuel2 a b : Nat), a ≤ fuel1 → b ≤ fuel2 → a ≤ b →
    natLog2Aux fuel1 a ≤ natLog2Aux fuel2 b := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ a _ ha _ _; simp [natLog2Aux]
  | succ f1 ih =>
    intro fuel2 a b ha hb hab
    cases fuel2 with
    | zero => unfold natLog2Aux; rw [if_pos (by omega)]; exact Nat.zero_le _
    | succ f2 =>
      unfold natLog2Aux
      by_cases ha1 : a ≤ 1
      · rw [if_pos ha1]; exact Nat.zero_le _
      · have hb1 : ¬ b ≤ 1 := by omega
        rw [if_neg ha1, if_neg hb1]
        have hsub := ih f2 (a / 2) (b / 2) (by omega) (by omega) (by omega)
        omega

theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b :=
  natLog2Aux_mono a b a b (Nat.le_refl _) (Nat.le_refl _) h

theorem natLog2_le_self (n : Nat) : natLog2 n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    have hlin : ∀ k : Nat, k < 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ r ihr => rw [Nat.pow_succ]; omega
    have := hlin (natLog2 (m + 1))
    omega

theorem natLog2_pow2 (k : Nat) : natLog2 (2 ^ k) = k := by
  have h1 : 2 ^ natLog2 (2 ^ k) ≤ 2 ^ k := natLog2_pow_lower (pow2_pos k)
  have h2 : 2 ^ k < 2 ^ (natLog2 (2 ^ k) + 1) := natLog2_pow_bound (2 ^ k)
  have hle := le_of_pow2_le_pow2 h1
  have hlt := lt_of_pow2_lt_pow2 h2
  omega

theorem natLog2_ge_of_pow2_le {n k : Nat} (h : 2 ^ k ≤ n) : k ≤ natLog2 n := by
  have h1 := natLog2_mono h
  rw [natLog2_pow2] at h1
  exact h1

theorem natLog2_le_of_lt_pow2 {n k : Nat} (hlt : n < 2 ^ k) : natLog2 n ≤ k := by
  cases n with
  | zero => simp [natLog2, natLog2Aux]
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    exact le_of_pow2_le_pow2 (Nat.le_of_lt (Nat.lt_of_le_of_lt hlow hlt))

theorem natLog2_two_mul_le (n : Nat) : natLog2 (2 * n) ≤ natLog2 n + 1 := by
  have hlt : 2 * n < 2 ^ (natLog2 n + 2) := by
    have hb := natLog2_pow_bound n
    rw [show natLog2 n + 2 = (natLog2 n + 1) + 1 by omega, Nat.pow_succ]
    omega
  cases n with
  | zero => simp [natLog2, natLog2Aux]
  | succ m =>
    have hlow := natLog2_pow_lower (n := 2 * (m + 1)) (by omega)
    have hlt2 := lt_of_pow2_lt_pow2 (Nat.lt_of_le_of_lt hlow hlt)
    omega

theorem natLog2_mul_le (a b : Nat) : natLog2 (a * b) ≤ natLog2 a + natLog2 b + 1 := by
  cases a with
  | zero => simp [natLog2, natLog2Aux]
  | succ a' =>
    cases b with
    | zero => simp [natLog2, natLog2Aux]
    | succ b' =>
      have ha := natLog2_pow_bound (a' + 1)
      have hb := natLog2_pow_bound (b' + 1)
      have hmul : (a' + 1) * (b' + 1) < 2 ^ (natLog2 (a' + 1) + 1) * 2 ^ (natLog2 (b' + 1) + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt ha hb
      rw [← Nat.pow_add] at hmul
      have hlow := natLog2_pow_lower (n := (a' + 1) * (b' + 1)) (by
        have h1 : 1 * 1 ≤ (a' + 1) * (b' + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hlt := lt_of_pow2_lt_pow2 (Nat.lt_of_le_of_lt hlow hmul)
      omega

theorem natLog2_pow_le (a d : Nat) : natLog2 (a ^ d) ≤ d * (natLog2 a + 1) := by
  induction d with
  | zero => simp [natLog2, natLog2Aux]
  | succ m ih =>
    rw [Nat.pow_succ]
    have h1 := natLog2_mul_le (a ^ m) a
    rw [Nat.succ_mul]
    omega

/-! ### Exact List Repetition (`repeatList`) & Division/Remainder Splitting -/

def repeatList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, xs => xs ++ repeatList k xs

theorem repeatList_zero {α : Type} (xs : List α) : repeatList 0 xs = [] := rfl

theorem repeatList_one {α : Type} (xs : List α) : repeatList 1 xs = xs := by
  simp [repeatList]

theorem repeatList_nil {α : Type} (k : Nat) : repeatList k ([] : List α) = [] := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repeatList, ih]

theorem repeatList_length {α : Type} (k : Nat) (xs : List α) :
    (repeatList k xs).length = k * xs.length := by
  induction k with
  | zero => simp [repeatList]
  | succ m ih =>
    simp only [repeatList, List.length_append, ih, Nat.succ_mul]
    omega

theorem repeatList_add {α : Type} (a b : Nat) (xs : List α) :
    repeatList (a + b) xs = repeatList a xs ++ repeatList b xs := by
  induction a with
  | zero => simp [repeatList]
  | succ m ih => simp [repeatList, Nat.succ_add, ih, List.append_assoc]

theorem repeatList_mul {α : Type} (e1 e2 : Nat) (xs : List α) :
    repeatList e2 (repeatList e1 xs) = repeatList (e1 * e2) xs := by
  induction e2 with
  | zero => simp [repeatList]
  | succ m ih =>
    calc repeatList (m + 1) (repeatList e1 xs)
        = repeatList e1 xs ++ repeatList m (repeatList e1 xs) := rfl
      _ = repeatList e1 xs ++ repeatList (e1 * m) xs := by rw [ih]
      _ = repeatList (e1 + e1 * m) xs := (repeatList_add e1 (e1 * m) xs).symm
      _ = repeatList (e1 * (m + 1)) xs := by rw [Nat.mul_succ, Nat.add_comm]

theorem repeatList_singleton {α : Type} (k : Nat) (x : α) :
    repeatList k [x] = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repeatList, List.replicate_succ, ih]

theorem repeatList_take_exact_mul {α : Type} (e q : Nat) (xs : List α) (hq : q ≤ e) :
    (repeatList e xs).take (q * xs.length) = repeatList q xs := by
  have he : e = q + (e - q) := by omega
  have hrep : repeatList e xs = repeatList q xs ++ repeatList (e - q) xs := by
    rw [← repeatList_add, ← he]
  have hlen : (repeatList q xs).length = q * xs.length := repeatList_length q xs
  calc (repeatList e xs).take (q * xs.length)
      = (repeatList q xs ++ repeatList (e - q) xs).take (q * xs.length) := by rw [hrep]
    _ = (repeatList q xs).take (q * xs.length) := List.take_append_of_le_length (by omega)
    _ = (repeatList q xs).take (repeatList q xs).length := by rw [hlen]
    _ = repeatList q xs := List.take_length

theorem repeatList_drop_exact_mul {α : Type} (e q : Nat) (xs : List α) (hq : q ≤ e) :
    (repeatList e xs).drop (q * xs.length) = repeatList (e - q) xs := by
  have he : e = q + (e - q) := by omega
  have hrep : repeatList e xs = repeatList q xs ++ repeatList (e - q) xs := by
    rw [← repeatList_add, ← he]
  have hlen : (repeatList q xs).length = q * xs.length := repeatList_length q xs
  calc (repeatList e xs).drop (q * xs.length)
      = (repeatList q xs ++ repeatList (e - q) xs).drop (q * xs.length) := by rw [hrep]
    _ = (repeatList q xs).drop (q * xs.length) ++
          (repeatList (e - q) xs).drop (q * xs.length - (repeatList q xs).length) :=
        List.drop_append
    _ = (repeatList q xs).drop (repeatList q xs).length ++
          (repeatList (e - q) xs).drop (q * xs.length - q * xs.length) := by rw [hlen]
    _ = [] ++ (repeatList (e - q) xs).drop 0 := by rw [List.drop_length, Nat.sub_self]
    _ = repeatList (e - q) xs := by simp

theorem repeatList_take_div_mod {α : Type} (e : Nat) (xs : List α) (idx : Nat)
    (hpos : 0 < xs.length) (hlt : idx < e * xs.length) :
    (repeatList e xs).take idx =
      repeatList (idx / xs.length) xs ++ xs.take (idx % xs.length) := by
  let q := idx / xs.length
  let r := idx % xs.length
  have hdiv : q * xs.length + r = idx := by
    dsimp only [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx xs.length
  have hrlt : r < xs.length := Nat.mod_lt idx hpos
  have hqlt : q < e := by
    by_cases hge : e ≤ q
    · have hm := Nat.mul_le_mul_right xs.length hge
      omega
    · omega
  have he : e = q + (1 + (e - q - 1)) := by omega
  have hrep : repeatList e xs = repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs) := by
    calc repeatList e xs
        = repeatList (q + (1 + (e - q - 1))) xs := congrArg (fun k => repeatList k xs) he
      _ = repeatList q xs ++ repeatList (1 + (e - q - 1)) xs := repeatList_add _ _ _
      _ = repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs) := by rw [repeatList_add, repeatList_one]
  have hqlen : (repeatList q xs).length = q * xs.length := repeatList_length q xs
  calc (repeatList e xs).take idx
      = (repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs)).take (q * xs.length + r) := by
        rw [hrep, hdiv]
    _ = (repeatList q xs).take (q * xs.length + r) ++
          (xs ++ repeatList (e - q - 1) xs).take (q * xs.length + r - (repeatList q xs).length) :=
        List.take_append
    _ = repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs).take r := by
        rw [List.take_of_length_le (by omega), hqlen, show q * xs.length + r - q * xs.length = r by omega]
    _ = repeatList q xs ++ xs.take r := by
        rw [List.take_append_of_le_length (by omega)]

theorem repeatList_drop_div_mod {α : Type} (e : Nat) (xs : List α) (idx : Nat)
    (hpos : 0 < xs.length) (hlt : idx < e * xs.length) :
    (repeatList e xs).drop idx =
      xs.drop (idx % xs.length) ++ repeatList (e - idx / xs.length - 1) xs := by
  let q := idx / xs.length
  let r := idx % xs.length
  have hdiv : q * xs.length + r = idx := by
    dsimp only [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx xs.length
  have hrlt : r < xs.length := Nat.mod_lt idx hpos
  have hqlt : q < e := by
    by_cases hge : e ≤ q
    · have hm := Nat.mul_le_mul_right xs.length hge
      omega
    · omega
  have he : e = q + (1 + (e - q - 1)) := by omega
  have hrep : repeatList e xs = repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs) := by
    calc repeatList e xs
        = repeatList (q + (1 + (e - q - 1))) xs := congrArg (fun k => repeatList k xs) he
      _ = repeatList q xs ++ repeatList (1 + (e - q - 1)) xs := repeatList_add _ _ _
      _ = repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs) := by rw [repeatList_add, repeatList_one]
  have hqlen : (repeatList q xs).length = q * xs.length := repeatList_length q xs
  calc (repeatList e xs).drop idx
      = (repeatList q xs ++ (xs ++ repeatList (e - q - 1) xs)).drop (q * xs.length + r) := by
        rw [hrep, hdiv]
    _ = (repeatList q xs).drop (q * xs.length + r) ++
          (xs ++ repeatList (e - q - 1) xs).drop (q * xs.length + r - (repeatList q xs).length) :=
        List.drop_append
    _ = [] ++ (xs ++ repeatList (e - q - 1) xs).drop r := by
        rw [List.drop_of_length_le (by omega), hqlen, show q * xs.length + r - q * xs.length = r by omega]
    _ = xs.drop r ++ repeatList (e - q - 1) xs := by
        rw [List.nil_append, List.drop_append_of_le_length (by omega)]

theorem repeatList_getElem?_mod {α : Type} (e : Nat) (xs : List α) (idx : Nat)
    (hpos : 0 < xs.length) (hlt : idx < e * xs.length) :
    (repeatList e xs)[idx]? = xs[idx % xs.length]? := by
  have hdrop := repeatList_drop_div_mod e xs idx hpos hlt
  have h1 : ((repeatList e xs).drop idx).head? = (repeatList e xs)[idx]? := List.head?_drop
  have h2 : (xs.drop (idx % xs.length)).head? = xs[idx % xs.length]? := List.head?_drop
  have hrlt : idx % xs.length < xs.length := Nat.mod_lt idx hpos
  have hne : xs.drop (idx % xs.length) ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    rw [List.length_drop, List.length_nil] at hl
    omega
  rw [← h1, hdrop, list_head?_append_of_ne_nil hne, h2]

/-! ### Exact Longest Common Prefix (`listLCPNat`) -/

def listLCPNat : List Nat → List Nat → Nat
  | a :: as, b :: bs => if a == b then 1 + listLCPNat as bs else 0
  | _, _ => 0

theorem listLCPNat_nil_left (b : List Nat) : listLCPNat [] b = 0 := by
  cases b <;> rfl

theorem listLCPNat_nil_right (a : List Nat) : listLCPNat a [] = 0 := by
  cases a <;> rfl

theorem listLCPNat_self (a : List Nat) : listLCPNat a a = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold listLCPNat
    rw [if_pos (nat_beq_true rfl), ih, List.length_cons]
    omega

theorem listLCPNat_le_left (a b : List Nat) : listLCPNat a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [listLCPNat]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLCPNat]
    | cons y ys =>
      unfold listLCPNat
      by_cases h : x = y
      · rw [if_pos (nat_beq_true h)]; have := ih ys; simp only [List.length_cons]; omega
      · rw [if_neg (nat_beq_ne h)]; exact Nat.zero_le _

theorem listLCPNat_le_right (a b : List Nat) : listLCPNat a b ≤ b.length := by
  induction a generalizing b with
  | nil => simp [listLCPNat]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLCPNat]
    | cons y ys =>
      unfold listLCPNat
      by_cases h : x = y
      · rw [if_pos (nat_beq_true h)]; have := ih ys; simp only [List.length_cons]; omega
      · rw [if_neg (nat_beq_ne h)]; exact Nat.zero_le _

theorem listLCPNat_append_left (p a b : List Nat) :
    listLCPNat (p ++ a) (p ++ b) = p.length + listLCPNat a b := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    have hstep : listLCPNat (x :: (xs ++ a)) (x :: (xs ++ b)) = 1 + listLCPNat (xs ++ a) (xs ++ b) := by
      change (if (x == x) = true then 1 + listLCPNat (xs ++ a) (xs ++ b) else 0) = _
      rw [if_pos (nat_beq_true rfl)]
    rw [hstep, ih]; omega

theorem listLCPNat_eq_zero_of_head_ne {a b : Nat} {as bs : List Nat} (hne : a ≠ b) :
    listLCPNat (a :: as) (b :: bs) = 0 := by
  unfold listLCPNat
  rw [if_neg (nat_beq_ne hne)]

theorem listLCPNat_take_self (xs : List Nat) (k : Nat) (hk : k ≤ xs.length) :
    listLCPNat xs (xs.take k) = k := by
  have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  have hnil : xs.take k = xs.take k ++ [] := (List.append_nil _).symm
  calc listLCPNat xs (xs.take k)
      = listLCPNat (xs.take k ++ xs.drop k) (xs.take k ++ []) := by rw [← hsp, ← hnil]
    _ = (xs.take k).length + listLCPNat (xs.drop k) [] := listLCPNat_append_left _ _ _
    _ = k := by rw [listLCPNat_nil_right, Nat.add_zero, List.length_take]; omega

theorem listLCPNat_repeatList_min (b : List Nat) (e1 e2 : Nat) (t1 t2 : List Nat) :
    listLCPNat (repeatList e1 b ++ t1) (repeatList e2 b ++ t2) =
      min e1 e2 * b.length +
        listLCPNat (repeatList (e1 - min e1 e2) b ++ t1) (repeatList (e2 - min e1 e2) b ++ t2) := by
  have h1 : e1 = min e1 e2 + (e1 - min e1 e2) := by omega
  have h2 : e2 = min e1 e2 + (e2 - min e1 e2) := by omega
  have hl : repeatList e1 b ++ t1 = repeatList (min e1 e2) b ++ (repeatList (e1 - min e1 e2) b ++ t1) := by
    rw [← List.append_assoc, ← repeatList_add, ← h1]
  have hr : repeatList e2 b ++ t2 = repeatList (min e1 e2) b ++ (repeatList (e2 - min e1 e2) b ++ t2) := by
    rw [← List.append_assoc, ← repeatList_add, ← h2]
  rw [hl, hr, listLCPNat_append_left, repeatList_length]

/-! ### Trailing-Ones Algebra, `AllBits`, `NoTrailingOnes`, & Exact Dyadic Rationals (`DyadPos`) -/

def AllBits (xs : List Nat) : Prop := ∀ a ∈ xs, a = 0 ∨ a = 1
def NoTrailingOnes (xs : List Nat) : Prop := xs.getLast? ≠ some 1

theorem noTrailingOnes_nil : NoTrailingOnes [] := by simp [NoTrailingOnes]

theorem allBits_nil : AllBits [] := fun _ h => False.elim (by cases h)

theorem allBits_append {a b : List Nat} (ha : AllBits a) (hb : AllBits b) : AllBits (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ha x h1
  · exact hb x h2

theorem allBits_take {xs : List Nat} (h : AllBits xs) (k : Nat) : AllBits (xs.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem allBits_drop {xs : List Nat} (h : AllBits xs) (k : Nat) : AllBits (xs.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem allBits_repeatList {xs : List Nat} (h : AllBits xs) (e : Nat) : AllBits (repeatList e xs) := by
  induction e with
  | zero => exact allBits_nil
  | succ k ih => exact allBits_append h ih

def allOneList : List Nat → Bool
  | [] => true
  | x :: xs => (x == 1) && allOneList xs

theorem allOneList_nil : allOneList [] = true := rfl

theorem allOneList_append (a b : List Nat) :
    allOneList (a ++ b) = (allOneList a && allOneList b) := by
  induction a with
  | nil => simp [allOneList]
  | cons x xs ih => simp [allOneList, ih, Bool.and_assoc]

theorem allOneList_repeatList (e : Nat) (xs : List Nat) (he : 1 ≤ e) :
    allOneList (repeatList e xs) = allOneList xs := by
  induction e with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    cases m with
    | zero => simp [repeatList]
    | succ k =>
      have hstep : repeatList (k + 2) xs = xs ++ repeatList (k + 1) xs := rfl
      rw [hstep, allOneList_append, ih (by omega)]
      cases allOneList xs <;> rfl

theorem allOneList_eq_true_iff_replicate (xs : List Nat) :
    allOneList xs = true ↔ xs = List.replicate xs.length 1 := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x xs ih =>
    unfold allOneList
    constructor
    · intro h
      cases hx : (x == 1) with
      | false => rw [hx] at h; cases h
      | true =>
        rw [hx, Bool.true_and] at h
        have hx1 : x = 1 := of_decide_eq_true hx
        subst hx1
        have htl := ih.mp h
        simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
        exact htl
    · intro h
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at h
      rcases h with ⟨hx1, htl⟩
      subst hx1
      rw [nat_beq_true rfl, Bool.true_and]
      exact ih.mpr htl

def trailingOnesCount : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if allOneList xs then
      if x == 1 then 1 + xs.length else xs.length
    else trailingOnesCount xs

theorem trailingOnesCount_allOne {xs : List Nat} (h : allOneList xs = true) :
    trailingOnesCount xs = xs.length := by
  cases xs with
  | nil => rfl
  | cons x tl =>
    unfold allOneList at h
    cases hx : (x == 1) with
    | false => rw [hx] at h; cases h
    | true =>
      rw [hx, Bool.true_and] at h
      unfold trailingOnesCount
      rw [if_pos h, if_pos hx, List.length_cons]
      omega

theorem trailingOnesCount_le_length (xs : List Nat) : trailingOnesCount xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    unfold trailingOnesCount
    by_cases h1 : allOneList tl = true
    · rw [if_pos h1]
      by_cases hx : (x == 1) = true
      · rw [if_pos hx, List.length_cons]; omega
      · rw [if_neg hx, List.length_cons]; omega
    · rw [if_neg h1, List.length_cons]; omega

theorem trailingOnesCount_append_of_allOne (a b : List Nat) (hb : allOneList b = true) :
    trailingOnesCount (a ++ b) = trailingOnesCount a + b.length := by
  induction a with
  | nil =>
    simp only [List.nil_append, trailingOnesCount, Nat.zero_add]
    exact trailingOnesCount_allOne hb
  | cons x xs ih =>
    simp only [List.cons_append]
    have hl : trailingOnesCount (x :: (xs ++ b)) =
        if allOneList (xs ++ b) then
          if x == 1 then 1 + (xs ++ b).length else (xs ++ b).length
        else trailingOnesCount (xs ++ b) := rfl
    have hr : trailingOnesCount (x :: xs) =
        if allOneList xs then
          if x == 1 then 1 + xs.length else xs.length
        else trailingOnesCount xs := rfl
    rw [hl, hr, allOneList_append, hb, Bool.and_true]
    by_cases hxs : allOneList xs = true
    · rw [if_pos hxs, if_pos hxs]
      by_cases hx : (x == 1) = true
      · rw [if_pos hx, if_pos hx, List.length_append]; omega
      · rw [if_neg hx, if_neg hx, List.length_append]
    · rw [if_neg hxs, if_neg hxs]; exact ih

theorem trailingOnesCount_append_of_not_allOne (a b : List Nat) (hb : allOneList b = false) :
    trailingOnesCount (a ++ b) = trailingOnesCount b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    have hl : trailingOnesCount (x :: (xs ++ b)) =
        if allOneList (xs ++ b) then
          if x == 1 then 1 + (xs ++ b).length else (xs ++ b).length
        else trailingOnesCount (xs ++ b) := rfl
    have hfalse : allOneList (xs ++ b) = false := by
      rw [allOneList_append, hb, Bool.and_false]
    rw [hl, if_neg (by rw [hfalse]; decide)]
    exact ih

theorem trailingOnesCount_repeatList_of_not_allOne (e : Nat) (xs : List Nat)
    (he : 1 ≤ e) (hxs : allOneList xs = false) :
    trailingOnesCount (repeatList e xs) = trailingOnesCount xs := by
  induction e with
  | zero => exact False.elim (by omega)
  | succ m _ =>
    cases m with
    | zero => simp [repeatList]
    | succ k =>
      have h1 : repeatList (k + 2) xs = repeatList (k + 1) xs ++ xs := by
        rw [show k + 2 = (k + 1) + 1 by omega, repeatList_add, repeatList_one]
      rw [h1, trailingOnesCount_append_of_not_allOne _ _ hxs]

theorem trailingOnesCount_spec (xs : List Nat) :
    xs = xs.take (xs.length - trailingOnesCount xs) ++ List.replicate (trailingOnesCount xs) 1 ∧
    NoTrailingOnes (xs.take (xs.length - trailingOnesCount xs)) := by
  induction xs with
  | nil => exact ⟨rfl, noTrailingOnes_nil⟩
  | cons x tl ih =>
    have htr : trailingOnesCount (x :: tl) =
        if allOneList tl then
          if x == 1 then 1 + tl.length else tl.length
        else trailingOnesCount tl := rfl
    rw [htr]
    by_cases htl : allOneList tl = true
    · rw [if_pos htl]
      have hrep := (allOneList_eq_true_iff_replicate tl).mp htl
      by_cases hx : (x == 1) = true
      · rw [if_pos hx]
        have hx1 : x = 1 := of_decide_eq_true hx
        subst hx1
        have hsub : (1 :: tl).length - (1 + tl.length) = 0 := by simp only [List.length_cons]; omega
        rw [hsub, List.take_zero, List.nil_append]
        constructor
        · rw [show 1 + tl.length = tl.length + 1 by omega, List.replicate_succ]
          exact congrArg (List.cons 1) hrep
        · exact noTrailingOnes_nil
      · rw [if_neg hx]
        have hxne : x ≠ 1 := fun h => hx (nat_beq_true h)
        have hsub : (x :: tl).length - tl.length = 1 := by simp only [List.length_cons]; omega
        rw [hsub, List.take_succ_cons, List.take_zero]
        constructor
        · exact congrArg (List.cons x) hrep
        · unfold NoTrailingOnes
          simp only [List.getLast?_singleton]
          intro h; exact hxne (Option.some.inj h)
    · rw [if_neg htl]
      have hle := trailingOnesCount_le_length tl
      have hne_all : trailingOnesCount tl < tl.length := by
        by_cases hlt : trailingOnesCount tl < tl.length
        · exact hlt
        · have heq : trailingOnesCount tl = tl.length := by omega
          have hsp := ih.1
          rw [heq, Nat.sub_self, List.take_zero, List.nil_append] at hsp
          have htrue : allOneList tl = true := (allOneList_eq_true_iff_replicate tl).mpr hsp
          exact False.elim (htl htrue)
      have hsub : (x :: tl).length - trailingOnesCount tl = (tl.length - trailingOnesCount tl) + 1 := by
        simp only [List.length_cons]; omega
      rw [hsub, List.take_succ_cons]
      constructor
      · simp only [List.cons_append, List.cons.injEq, true_and]
        exact ih.1
      · have hpos : 0 < tl.length - trailingOnesCount tl := by omega
        have hne_take : tl.take (tl.length - trailingOnesCount tl) ≠ [] := by
          intro hnil
          have hl := congrArg List.length hnil
          rw [List.length_take, List.length_nil] at hl
          omega
        unfold NoTrailingOnes
        rw [list_getLast?_cons_of_ne_nil x hne_take]
        exact ih.2

/-- Exact positive dyadic rational `num / 2 ^ exp` (100% constructive, zero quotient needed!). -/
structure DyadPos where
  num : Nat
  exp : Nat
  deriving DecidableEq, Repr

def DyadPos.one : DyadPos := ⟨1, 0⟩
def DyadPos.half (x : DyadPos) : DyadPos := ⟨x.num, x.exp + 1⟩
def DyadPos.addNat (k : Nat) (x : DyadPos) : DyadPos := ⟨k * 2 ^ x.exp + x.num, x.exp⟩

def DyadPos.eqVal (x y : DyadPos) : Prop := x.num * 2 ^ y.exp = y.num * 2 ^ x.exp
def DyadPos.ltVal (x y : DyadPos) : Prop := x.num * 2 ^ y.exp < y.num * 2 ^ x.exp
def DyadPos.leVal (x y : DyadPos) : Prop := x.num * 2 ^ y.exp ≤ y.num * 2 ^ x.exp

theorem DyadPos.eqVal_refl (x : DyadPos) : x.eqVal x := rfl

theorem DyadPos.eqVal_symm {x y : DyadPos} (h : x.eqVal y) : y.eqVal x := h.symm

theorem DyadPos.eqVal_half {x y : DyadPos} (h : x.eqVal y) : x.half.eqVal y.half := by
  unfold DyadPos.eqVal DyadPos.half at *
  dsimp only at *
  rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, h]

theorem DyadPos.eqVal_addNat (k : Nat) {x y : DyadPos} (h : x.eqVal y) :
    (x.addNat k).eqVal (y.addNat k) := by
  unfold DyadPos.eqVal DyadPos.addNat at *
  dsimp only at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have h1 : k * 2 ^ x.exp * 2 ^ y.exp = k * 2 ^ y.exp * 2 ^ x.exp := by ac_rfl
  rw [h1]

def decBit (a : Nat) : Bool := decide (a ≠ 0)
def decBits (xs : List Nat) : List Bool := xs.map decBit

def fracPosVal : List Bool → DyadPos
  | [] => DyadPos.one
  | false :: rest => (fracPosVal rest).half
  | true :: rest => ((fracPosVal rest).addNat 1).half

theorem fracPosVal_pos (bs : List Bool) : 0 < (fracPosVal bs).num := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    cases b with
    | false => exact ih
    | true =>
      change 0 < 1 * 2 ^ (fracPosVal tl).exp + (fracPosVal tl).num
      omega

theorem fracPosVal_le_one (bs : List Bool) : (fracPosVal bs).leVal DyadPos.one := by
  induction bs with
  | nil => exact Nat.le_refl 1
  | cons b tl ih =>
    unfold DyadPos.leVal DyadPos.one at ih ⊢
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at ih ⊢
    cases b with
    | false =>
      change (fracPosVal tl).num ≤ 2 ^ ((fracPosVal tl).exp + 1)
      rw [Nat.pow_succ]; omega
    | true =>
      change 1 * 2 ^ (fracPosVal tl).exp + (fracPosVal tl).num ≤ 2 ^ ((fracPosVal tl).exp + 1)
      rw [Nat.pow_succ]; omega

theorem fracPosVal_replicate_true (m : Nat) :
    (fracPosVal (List.replicate m true)).eqVal DyadPos.one := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    unfold DyadPos.eqVal DyadPos.one at ih ⊢
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at ih ⊢
    change 1 * 2 ^ (fracPosVal (List.replicate k true)).exp + (fracPosVal (List.replicate k true)).num =
      2 ^ ((fracPosVal (List.replicate k true)).exp + 1)
    rw [Nat.pow_succ, ih]; omega

theorem fracPosVal_congr_append {p q1 q2 : List Bool} (h : (fracPosVal q1).eqVal (fracPosVal q2)) :
    (fracPosVal (p ++ q1)).eqVal (fracPosVal (p ++ q2)) := by
  induction p with
  | nil => exact h
  | cons b tl ih =>
    cases b with
    | false => exact DyadPos.eqVal_half ih
    | true => exact DyadPos.eqVal_half (DyadPos.eqVal_addNat 1 ih)

theorem fracPosVal_append_replicate_true (p : List Bool) (m : Nat) :
    (fracPosVal (p ++ List.replicate m true)).eqVal (fracPosVal p) := by
  have h0 : (fracPosVal (List.replicate m true)).eqVal (fracPosVal []) := fracPosVal_replicate_true m
  have h := fracPosVal_congr_append (p := p) h0
  rw [List.append_nil] at h
  exact h

theorem fracPosVal_eq_one_iff_all_true (bs : List Bool) :
    (fracPosVal bs).eqVal DyadPos.one ↔ bs.all (fun b => b) = true := by
  induction bs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [List.all_cons, Bool.false_and]
      constructor
      · intro h
        have hle := fracPosVal_le_one tl
        unfold DyadPos.eqVal DyadPos.one at h
        unfold DyadPos.leVal DyadPos.one at hle
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at h hle
        change (fracPosVal tl).num = 2 ^ ((fracPosVal tl).exp + 1) at h
        rw [Nat.pow_succ] at h
        have hp := pow2_pos (fracPosVal tl).exp
        exact False.elim (by omega)
      · intro h; cases h
    | true =>
      simp only [List.all_cons, Bool.true_and, ← ih]
      unfold DyadPos.eqVal DyadPos.one
      simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      change 1 * 2 ^ (fracPosVal tl).exp + (fracPosVal tl).num = 2 ^ ((fracPosVal tl).exp + 1) ↔
        (fracPosVal tl).num = 2 ^ (fracPosVal tl).exp
      rw [Nat.pow_succ]
      constructor <;> intro h <;> omega

theorem decBits_all_true_iff_allOne {xs : List Nat} (hb : AllBits xs) :
    (decBits xs).all (fun b => b) = true ↔ allOneList xs = true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x tl ih =>
    have hx : x = 0 ∨ x = 1 := hb x List.mem_cons_self
    have htl : AllBits tl := fun a ha => hb a (List.mem_cons_of_mem _ ha)
    simp only [decBits, List.map_cons, List.all_cons, allOneList]
    rcases hx with rfl | rfl
    · simp only [decBit]
      constructor
      · intro h; cases h
      · intro h; cases h
    · simp only [decBit]
      have h1 : decide (1 ≠ 0) = true := rfl
      have h2 : (1 == 1) = true := rfl
      rw [h1, h2, Bool.true_and, Bool.true_and]
      exact ih htl

theorem decBits_append (a b : List Nat) : decBits (a ++ b) = decBits a ++ decBits b :=
  List.map_append

theorem decBits_replicate_one (m : Nat) : decBits (List.replicate m 1) = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, decBits, List.map_cons]
    exact congrArg (List.cons true) ih

/-! ============================================================================
    SECTION 2: Algebraic `PowNode α`, Okasaki Red-Black BST Interning (`PowRBMap`),
               and Canonical Interned `PowDetLC` Store (`PowStore`)
    ============================================================================ -/

/-! ### Part 2.1: Polymorphic Algebraic `PowNode α` -/

/-- Run-Length / Power-Compressed Canonical Rope Node (`leaf c | cat l r | pow base exp`). -/
inductive PowNode (α : Type) where
  | leaf (c : α)
  | cat  (l r : PowNode α)
  | pow  (base : PowNode α) (exp : Nat)
  deriving DecidableEq, Repr

/-- Plain bounded-fanout `DetLC` tree (WITHOUT `pow` run-length compression):
    every internal node has `1 ≤ ch.length ≤ F` children (`F = 2` binary doubling,
    `F = 11` Cole-Vishkin deterministic coin-tossing blocks). -/
inductive PlainDetLCNode (α : Type) where
  | leaf (c : α)
  | blk (ch : List (PlainDetLCNode α))

/-- Exact string semantics `evalPow : PowNode α → List α`. -/
def evalPow {α : Type} : PowNode α → List α
  | .leaf c => [c]
  | .cat l r => evalPow l ++ evalPow r
  | .pow base exp => repeatList exp (evalPow base)

/-- Exact expanded length `powLen : PowNode α → Nat`. -/
def powLen {α : Type} : PowNode α → Nat
  | .leaf _ => 1
  | .cat l r => powLen l + powLen r
  | .pow base exp => exp * powLen base

/-- **Exact `PowDetLC` height**: `powHeight (pow base exp) = powHeight base + 1`
    — **COMPLETELY INDEPENDENT OF `exp` (`O(1)` height even for `exp = 2^{2^k}`!)**. -/
def powHeight {α : Type} : PowNode α → Nat
  | .leaf _ => 0
  | .cat l r => max (powHeight l) (powHeight r) + 1
  | .pow base _ => powHeight base + 1

def PowNode.isPow {α : Type} : PowNode α → Bool
  | .pow _ _ => true
  | _ => false

/-- **Canonical Primitive-Root Invariant (`PowCanon`)**:
    Every `pow base exp` node satisfies `2 ≤ exp` and `base` is NOT itself a `pow` node
    (nested powers are always coalesced via `pow (pow b e1) e2 = pow b (e1 * e2)`!). -/
def PowCanon {α : Type} : PowNode α → Prop
  | .leaf _ => True
  | .cat l r => PowCanon l ∧ PowCanon r
  | .pow base exp => 2 ≤ exp ∧ base.isPow = false ∧ PowCanon base

theorem powLen_eq_evalPow_length {α : Type} (t : PowNode α) :
    powLen t = (evalPow t).length := by
  induction t with
  | leaf _ => rfl
  | cat l r ihl ihr => simp only [powLen, evalPow, List.length_append, ihl, ihr]
  | pow b e ih => simp only [powLen, evalPow, repeatList_length, ih]

theorem powCanon_len_pos {α : Type} {t : PowNode α} (hc : PowCanon t) :
    0 < powLen t := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | cat l r ihl ihr =>
    simp only [powLen]
    have h1 := ihl hc.1
    have h2 := ihr hc.2
    omega
  | pow b e ih =>
    simp only [powLen]
    have hb := ih hc.2.2
    have he := hc.1
    have hm : 2 * 1 ≤ e * powLen b := Nat.mul_le_mul he hb
    omega

theorem powHeight_pow_eq {α : Type} (b : PowNode α) (e : Nat) :
    powHeight (.pow b e) = powHeight b + 1 := rfl

theorem powHeight_pow_indep_exp {α : Type} (b : PowNode α) (e1 e2 : Nat) :
    powHeight (.pow b e1) = powHeight (.pow b e2) := rfl

theorem evalPow_pow_merge {α : Type} (b : PowNode α) (e1 e2 : Nat) :
    evalPow (.pow (.pow b e1) e2) = evalPow (.pow b (e1 * e2)) := by
  simp only [evalPow, repeatList_mul]

theorem evalPow_pow_coalesce {α : Type} (b : PowNode α) (e1 e2 : Nat) :
    evalPow (.pow b e1) ++ evalPow (.pow b e2) = evalPow (.pow b (e1 + e2)) := by
  simp only [evalPow, repeatList_add]

/-! ### Part 2.2: Deterministic Zero-Hashing Okasaki Red-Black BST (`PowRBMap`) -/

def natCmp (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

theorem natCmp_eq_iff (a b : Nat) : natCmp a b = .eq ↔ a = b := by
  unfold natCmp
  by_cases h1 : a < b
  · rw [if_pos h1]; exact ⟨(fun h => nomatch h), (fun h => False.elim (by omega))⟩
  · rw [if_neg h1]
    by_cases h2 : b < a
    · rw [if_pos h2]; exact ⟨(fun h => nomatch h), (fun h => False.elim (by omega))⟩
    · rw [if_neg h2]; exact ⟨(fun _ => by omega), (fun _ => rfl)⟩

theorem natCmp_lt_iff (a b : Nat) : natCmp a b = .lt ↔ a < b := by
  unfold natCmp
  by_cases h1 : a < b
  · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : b < a
    · rw [if_pos h2]; exact ⟨(fun h => nomatch h), (fun h => False.elim (h1 h))⟩
    · rw [if_neg h2]; exact ⟨(fun h => nomatch h), (fun h => False.elim (h1 h))⟩

theorem natCmp_gt_iff (a b : Nat) : natCmp a b = .gt ↔ b < a := by
  unfold natCmp
  by_cases h1 : a < b
  · rw [if_pos h1]; exact ⟨(fun h => nomatch h), (fun h => False.elim (by omega))⟩
  · rw [if_neg h1]
    by_cases h2 : b < a
    · rw [if_pos h2]; exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [if_neg h2]; exact ⟨(fun h => nomatch h), (fun h => False.elim (h2 h))⟩

/-- Structural intern key for `PowStore` entries (uniquely determines `len`, `ht`, and `allOne`!). -/
inductive PowKey where
  | leaf (c : Nat)
  | cat  (l r : Nat)
  | pow  (base exp : Nat)
  deriving DecidableEq, Repr

def PowKey.tag : PowKey → Nat
  | .leaf _ => 0
  | .cat _ _ => 1
  | .pow _ _ => 2

def powKeyCmp (k1 k2 : PowKey) : Ordering :=
  match k1, k2 with
  | .leaf a, .leaf b => natCmp a b
  | .cat l1 r1, .cat l2 r2 =>
    match natCmp l1 l2 with
    | .eq => natCmp r1 r2
    | o => o
  | .pow b1 e1, .pow b2 e2 =>
    match natCmp b1 b2 with
    | .eq => natCmp e1 e2
    | o => o
  | _, _ => natCmp k1.tag k2.tag

private theorem pairCmp_eq_iff (a1 b1 a2 b2 : Nat) :
    (match natCmp a1 a2 with | .eq => natCmp b1 b2 | o => o) = .eq ↔ a1 = a2 ∧ b1 = b2 := by
  cases hc : natCmp a1 a2 with
  | lt => have := (natCmp_lt_iff a1 a2).mp hc; exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => False.elim (by omega)⟩
  | gt => have := (natCmp_gt_iff a1 a2).mp hc; exact ⟨(fun h => nomatch h), fun ⟨h, _⟩ => False.elim (by omega)⟩
  | eq => have ha := (natCmp_eq_iff a1 a2).mp hc; dsimp only; rw [natCmp_eq_iff]; exact ⟨fun hb => ⟨ha, hb⟩, fun ⟨_, hb⟩ => hb⟩

private theorem pairCmp_antisymm (a1 b1 a2 b2 : Nat) :
    (match natCmp a1 a2 with | .eq => natCmp b1 b2 | o => o) = .lt ↔
    (match natCmp a2 a1 with | .eq => natCmp b2 b1 | o => o) = .gt := by
  cases h1 : natCmp a1 a2 with
  | lt => rw [(natCmp_gt_iff a2 a1).mpr ((natCmp_lt_iff a1 a2).mp h1)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | gt => rw [(natCmp_lt_iff a2 a1).mpr ((natCmp_gt_iff a1 a2).mp h1)]; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | eq => have ha := (natCmp_eq_iff a1 a2).mp h1; subst ha; rw [(natCmp_eq_iff a1 a1).mpr rfl]; dsimp only; rw [natCmp_lt_iff, natCmp_gt_iff]

private theorem pairCmp_lt_trans {a1 b1 a2 b2 a3 b3 : Nat}
    (h1 : (match natCmp a1 a2 with | .eq => natCmp b1 b2 | o => o) = .lt)
    (h2 : (match natCmp a2 a3 with | .eq => natCmp b2 b3 | o => o) = .lt) :
    (match natCmp a1 a3 with | .eq => natCmp b1 b3 | o => o) = .lt := by
  cases hl1 : natCmp a1 a2 with
  | gt => rw [hl1] at h1; cases h1
  | lt =>
    have hlt1 := (natCmp_lt_iff a1 a2).mp hl1
    cases hl2 : natCmp a2 a3 with
    | gt => rw [hl2] at h2; cases h2
    | lt => have hlt2 := (natCmp_lt_iff a2 a3).mp hl2; rw [(natCmp_lt_iff a1 a3).mpr (by omega)]
    | eq => have heq2 := (natCmp_eq_iff a2 a3).mp hl2; subst heq2; rw [(natCmp_lt_iff a1 a2).mpr hlt1]
  | eq =>
    rw [hl1] at h1; have heq1 := (natCmp_eq_iff a1 a2).mp hl1; have hr1 := (natCmp_lt_iff b1 b2).mp h1; subst heq1
    cases hl2 : natCmp a1 a3 with
    | gt => rw [hl2] at h2; cases h2
    | lt => rfl
    | eq => rw [hl2] at h2; have hr2 := (natCmp_lt_iff b2 b3).mp h2; rw [(natCmp_lt_iff b1 b3).mpr (by omega)]

theorem powKeyCmp_eq_iff (k1 k2 : PowKey) : powKeyCmp k1 k2 = .eq ↔ k1 = k2 := by
  cases k1 <;> cases k2
  · change natCmp _ _ = .eq ↔ _; rw [natCmp_eq_iff]; exact ⟨congrArg PowKey.leaf, PowKey.leaf.inj⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · unfold powKeyCmp; rw [pairCmp_eq_iff]; exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · unfold powKeyCmp; rw [pairCmp_eq_iff]; exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => by cases h; exact ⟨rfl, rfl⟩⟩

theorem powKeyCmp_refl (k : PowKey) : powKeyCmp k k = .eq := (powKeyCmp_eq_iff k k).mpr rfl

theorem powKeyCmp_antisymm (k1 k2 : PowKey) : powKeyCmp k1 k2 = .lt ↔ powKeyCmp k2 k1 = .gt := by
  cases k1 <;> cases k2
  · change natCmp _ _ = .lt ↔ natCmp _ _ = .gt; rw [natCmp_lt_iff, natCmp_gt_iff]
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact pairCmp_antisymm _ _ _ _
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact pairCmp_antisymm _ _ _ _

theorem powKeyCmp_lt_trans {a b c : PowKey}
    (h1 : powKeyCmp a b = .lt) (h2 : powKeyCmp b c = .lt) : powKeyCmp a c = .lt := by
  cases a <;> cases b <;> cases c
  · change natCmp _ _ = .lt at h1 h2 ⊢; rw [natCmp_lt_iff] at h1 h2 ⊢; omega
  · rfl
  · rfl
  · cases h2
  · rfl
  · rfl
  · cases h2
  · cases h2
  · rfl
  · cases h1
  · cases h1
  · cases h1
  · cases h2
  · exact pairCmp_lt_trans h1 h2
  · rfl
  · cases h2
  · cases h2
  · rfl
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · cases h2
  · cases h2
  · exact pairCmp_lt_trans h1 h2

inductive RBColor where
  | red
  | black
  deriving DecidableEq, Repr

inductive PowRBMap where
  | empty
  | node (col : RBColor) (l : PowRBMap) (k : PowKey) (v : Nat) (r : PowRBMap)
  deriving DecidableEq, Repr

def rbSize : PowRBMap → Nat
  | .empty => 0
  | .node _ l _ _ r => rbSize l + 1 + rbSize r

def rbHeight : PowRBMap → Nat
  | .empty => 0
  | .node _ l _ _ r => max (rbHeight l) (rbHeight r) + 1

def rbIsBlack : PowRBMap → Prop
  | .empty => True
  | .node .black _ _ _ _ => True
  | .node .red _ _ _ _ => False

def rbLookup : PowRBMap → PowKey → Option Nat × Nat
  | .empty, _ => (none, 1)
  | .node _ l k v r, q =>
    match powKeyCmp q k with
    | .eq => (some v, 1)
    | .lt =>
      let (res, w) := rbLookup l q
      (res, w + 1)
    | .gt =>
      let (res, w) := rbLookup r q
      (res, w + 1)

def rbBalanceL : RBColor → PowRBMap → PowKey → Nat → PowRBMap → PowRBMap
  | .black, .node .red (.node .red a kx vx b) ky vy c, kz, vz, d =>
    .node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)
  | .black, .node .red a kx vx (.node .red b ky vy c), kz, vz, d =>
    .node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)
  | col, l, k, v, r => .node col l k v r

def rbBalanceR : RBColor → PowRBMap → PowKey → Nat → PowRBMap → PowRBMap
  | .black, a, kx, vx, .node .red (.node .red b ky vy c) kz vz d =>
    .node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)
  | .black, a, kx, vx, .node .red b ky vy (.node .red c kz vz d) =>
    .node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)
  | col, l, k, v, r => .node col l k v r

def rbIns : PowRBMap → PowKey → Nat → PowRBMap × Nat
  | .empty, k, v => (.node .red .empty k v .empty, 1)
  | .node col l k v r, q, val =>
    match powKeyCmp q k with
    | .eq => (.node col l k val r, 1)
    | .lt =>
      let (l', w) := rbIns l q val
      (rbBalanceL col l' k v r, w + 1)
    | .gt =>
      let (r', w) := rbIns r q val
      (rbBalanceR col l k v r', w + 1)

def rbMakeBlack : PowRBMap → PowRBMap
  | .empty => .empty
  | .node _ l k v r => .node .black l k v r

def rbInsert (t : PowRBMap) (k : PowKey) (v : Nat) : PowRBMap × Nat :=
  let (t', w) := rbIns t k v
  (rbMakeBlack t', w + 1)

/-- Strict Red-Black balance invariant (`RBSub t bh`): uniform black-height `bh` and no red-red edge. -/
def RBSub : PowRBMap → Nat → Prop
  | .empty, bh => bh = 0
  | .node .black l _ _ r, bh => ∃ bh', bh = bh' + 1 ∧ RBSub l bh' ∧ RBSub r bh'
  | .node .red l _ _ r, bh => rbIsBlack l ∧ rbIsBlack r ∧ RBSub l bh ∧ RBSub r bh

/-- Almost-valid Red-Black invariant after `rbIns` (at most one red-red violation at root). -/
def RBAlmost : PowRBMap → Nat → Prop
  | .empty, bh => bh = 0
  | .node .black l _ _ r, bh => ∃ bh', bh = bh' + 1 ∧ RBSub l bh' ∧ RBSub r bh'
  | .node .red l _ _ r, bh => RBSub l bh ∧ RBSub r bh

/-- Strict BST ordering invariant (`RBBST lo hi t`). -/
def loBound (lo : Option PowKey) (k : PowKey) : Prop :=
  match lo with | none => True | some a => powKeyCmp a k = .lt

def hiBound (hi : Option PowKey) (k : PowKey) : Prop :=
  match hi with | none => True | some b => powKeyCmp k b = .lt

def keyInBounds (lo hi : Option PowKey) (k : PowKey) : Prop :=
  loBound lo k ∧ hiBound hi k

def RBBST (lo hi : Option PowKey) : PowRBMap → Prop
  | .empty => True
  | .node _ l k _ r => keyInBounds lo hi k ∧ RBBST lo (some k) l ∧ RBBST (some k) hi r

def RBMapWF (t : PowRBMap) : Prop :=
  RBBST none none t ∧ rbIsBlack t ∧ ∃ bh, RBSub t bh

theorem rbSub_size_lower : ∀ (t : PowRBMap) (bh : Nat), RBSub t bh → 2 ^ bh ≤ rbSize t + 1 := by
  intro t
  induction t with
  | empty => intro bh h; subst h; decide
  | node col l k v r ihl ihr =>
    intro bh h
    cases col with
    | black =>
      rcases h with ⟨bh', rfl, hl, hr⟩
      have s1 := ihl bh' hl
      have s2 := ihr bh' hr
      simp only [rbSize, Nat.pow_succ]; omega
    | red =>
      rcases h with ⟨_, _, hl, hr⟩
      have s1 := ihl bh hl
      have s2 := ihr bh hr
      simp only [rbSize]; omega

theorem rbSub_height_upper : ∀ (t : PowRBMap) (bh : Nat), RBSub t bh →
    (rbIsBlack t → rbHeight t ≤ 2 * bh) ∧ rbHeight t ≤ 2 * bh + 1 := by
  intro t
  induction t with
  | empty => intro bh h; subst h; exact ⟨fun _ => Nat.le_refl 0, Nat.zero_le 1⟩
  | node col l k v r ihl ihr =>
    intro bh h
    cases col with
    | black =>
      rcases h with ⟨bh', rfl, hl, hr⟩
      have h1 := (ihl bh' hl).2
      have h2 := (ihr bh' hr).2
      simp only [rbHeight]
      exact ⟨fun _ => by omega, by omega⟩
    | red =>
      rcases h with ⟨hbl, hbr, hl, hr⟩
      have h1 := (ihl bh hl).1 hbl
      have h2 := (ihr bh hr).1 hbr
      simp only [rbHeight]
      exact ⟨fun hf => False.elim hf, by omega⟩

theorem rbMapWF_height_le_two_log2 {t : PowRBMap} (hwf : RBMapWF t) :
    rbHeight t ≤ 2 * natLog2 (rbSize t + 1) := by
  rcases hwf with ⟨_, hblk, bh, hsub⟩
  have h1 := (rbSub_height_upper t bh hsub).1 hblk
  have h2 := rbSub_size_lower t bh hsub
  have h3 := natLog2_ge_of_pow2_le h2
  omega

theorem rbLookup_work_le (t : PowRBMap) (q : PowKey) :
    (rbLookup t q).2 ≤ rbHeight t + 1 := by
  induction t with
  | empty => exact Nat.le_refl 1
  | node _ l k v r ihl ihr =>
    unfold rbLookup rbHeight
    cases powKeyCmp q k with
    | eq => dsimp only; omega
    | lt => dsimp only; have := ihl; omega
    | gt => dsimp only; have := ihr; omega

theorem rbIns_work_le (t : PowRBMap) (q : PowKey) (val : Nat) :
    (rbIns t q val).2 ≤ rbHeight t + 1 := by
  induction t with
  | empty => exact Nat.le_refl 1
  | node _ l k v r ihl ihr =>
    unfold rbIns rbHeight
    cases powKeyCmp q k with
    | eq => dsimp only; omega
    | lt => dsimp only; have := ihl; omega
    | gt => dsimp only; have := ihr; omega

theorem rbInsert_work_le (t : PowRBMap) (q : PowKey) (val : Nat) :
    (rbInsert t q val).2 ≤ rbHeight t + 2 := by
  unfold rbInsert; dsimp only
  have := rbIns_work_le t q val
  omega

private theorem rbSub_to_almost {t : PowRBMap} {bh : Nat} (h : RBSub t bh) : RBAlmost t bh := by
  cases t with
  | empty => exact h
  | node col _ _ _ _ =>
    cases col with
    | black => exact h
    | red => exact ⟨h.2.2.1, h.2.2.2⟩

private theorem rbBalanceL_black_sub {l r : PowRBMap} {k : PowKey} {v bh : Nat}
    (hl : RBAlmost l bh) (hr : RBSub r bh) :
    RBSub (rbBalanceL .black l k v r) (bh + 1) := by
  cases l with
  | empty => exact ⟨bh, rfl, hl, hr⟩
  | node lc ll lk lv lr =>
    cases lc with
    | black => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hl with ⟨hll, hlr⟩
      cases ll with
      | node llc lll llk llv llr =>
        cases llc with
        | red =>
          rcases hll with ⟨_, _, h3, h4⟩
          simp only [rbBalanceL, RBSub]
          exact ⟨trivial, trivial, ⟨bh, rfl, h3, h4⟩, ⟨bh, rfl, hlr, hr⟩⟩
        | black =>
          cases lr with
          | node lrc lrl lrk lrv lrr =>
            cases lrc with
            | red =>
              rcases hlr with ⟨_, _, h3, h4⟩
              simp only [rbBalanceL, RBSub]
              exact ⟨trivial, trivial, ⟨bh, rfl, hll, h3⟩, ⟨bh, rfl, h4, hr⟩⟩
            | black => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
          | empty => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
      | empty =>
        cases lr with
        | node lrc lrl lrk lrv lrr =>
          cases lrc with
          | red =>
            rcases hlr with ⟨_, _, h3, h4⟩
            simp only [rbBalanceL, RBSub]
            exact ⟨trivial, trivial, ⟨bh, rfl, hll, h3⟩, ⟨bh, rfl, h4, hr⟩⟩
          | black => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
        | empty => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩

private theorem rbBalanceR_black_sub {l r : PowRBMap} {k : PowKey} {v bh : Nat}
    (hl : RBSub l bh) (hr : RBAlmost r bh) :
    RBSub (rbBalanceR .black l k v r) (bh + 1) := by
  cases r with
  | empty => exact ⟨bh, rfl, hl, hr⟩
  | node rc rl rk rv rr =>
    cases rc with
    | black => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hr with ⟨hrl, hrr⟩
      cases rl with
      | node rlc rll rlk rlv rlr =>
        cases rlc with
        | red =>
          rcases hrl with ⟨_, _, h3, h4⟩
          simp only [rbBalanceR, RBSub]
          exact ⟨trivial, trivial, ⟨bh, rfl, hl, h3⟩, ⟨bh, rfl, h4, hrr⟩⟩
        | black =>
          cases rr with
          | node rrc rrl rrk rrv rrr =>
            cases rrc with
            | red =>
              rcases hrr with ⟨_, _, h3, h4⟩
              simp only [rbBalanceR, RBSub]
              exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h3, h4⟩⟩
            | black => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
          | empty => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
      | empty =>
        cases rr with
        | node rrc rrl rrk rrv rrr =>
          cases rrc with
          | red =>
            rcases hrr with ⟨_, _, h3, h4⟩
            simp only [rbBalanceR, RBSub]
            exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h3, h4⟩⟩
          | black => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
        | empty => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩

private theorem rbBalanceL_size (col : RBColor) (l : PowRBMap) (k : PowKey) (v : Nat) (r : PowRBMap) :
    rbSize (rbBalanceL col l k v r) = rbSize l + 1 + rbSize r := by
  unfold rbBalanceL; split <;> simp only [rbSize] <;> omega

private theorem rbBalanceR_size (col : RBColor) (l : PowRBMap) (k : PowKey) (v : Nat) (r : PowRBMap) :
    rbSize (rbBalanceR col l k v r) = rbSize l + 1 + rbSize r := by
  unfold rbBalanceR; split <;> simp only [rbSize] <;> omega

private theorem lo_trans {lo : Option PowKey} {a b : PowKey}
    (h1 : loBound lo a) (h2 : powKeyCmp a b = .lt) : loBound lo b := by
  cases lo with
  | none => trivial
  | some x => exact powKeyCmp_lt_trans h1 h2

private theorem hi_trans {hi : Option PowKey} {a b : PowKey}
    (h1 : powKeyCmp a b = .lt) (h2 : hiBound hi b) : hiBound hi a := by
  cases hi with
  | none => trivial
  | some y => exact powKeyCmp_lt_trans h1 h2

private theorem rbBalanceL_bst {lo hi : Option PowKey} {col : RBColor} {l r : PowRBMap} {k : PowKey} {v : Nat}
    (hk : keyInBounds lo hi k) (hl : RBBST lo (some k) l) (hr : RBBST (some k) hi r) :
    RBBST lo hi (rbBalanceL col l k v r) := by
  cases col with
  | red => exact ⟨hk, hl, hr⟩
  | black =>
    cases l with
    | empty => exact ⟨hk, hl, hr⟩
    | node lc ll lk lv lr =>
      cases lc with
      | black => exact ⟨hk, hl, hr⟩
      | red =>
        rcases hl with ⟨⟨hlo_lk, hlk_k⟩, hll, hlr⟩
        cases ll with
        | node llc lll llk llv llr =>
          cases llc with
          | red =>
            rcases hll with ⟨⟨hlo_llk, hllk_lk⟩, hlll, hllr⟩
            simp only [rbBalanceL, RBBST]
            exact ⟨⟨hlo_lk, hi_trans hlk_k hk.2⟩,
                   ⟨⟨hlo_llk, hllk_lk⟩, hlll, hllr⟩,
                   ⟨⟨hlk_k, hk.2⟩, hlr, hr⟩⟩
          | black =>
            cases lr with
            | node lrc lrl lrk lrv lrr =>
              cases lrc with
              | red =>
                rcases hlr with ⟨⟨hlk_lrk, hlrk_k⟩, hlrl, hlrr⟩
                simp only [rbBalanceL, RBBST]
                exact ⟨⟨lo_trans hlo_lk hlk_lrk, hi_trans hlrk_k hk.2⟩,
                       ⟨⟨hlo_lk, hlk_lrk⟩, hll, hlrl⟩,
                       ⟨⟨hlrk_k, hk.2⟩, hlrr, hr⟩⟩
              | black => exact ⟨hk, ⟨⟨hlo_lk, hlk_k⟩, hll, hlr⟩, hr⟩
            | empty => exact ⟨hk, ⟨⟨hlo_lk, hlk_k⟩, hll, hlr⟩, hr⟩
        | empty =>
          cases lr with
          | node lrc lrl lrk lrv lrr =>
            cases lrc with
            | red =>
              rcases hlr with ⟨⟨hlk_lrk, hlrk_k⟩, hlrl, hlrr⟩
              simp only [rbBalanceL, RBBST]
              exact ⟨⟨lo_trans hlo_lk hlk_lrk, hi_trans hlrk_k hk.2⟩,
                     ⟨⟨hlo_lk, hlk_lrk⟩, hll, hlrl⟩,
                     ⟨⟨hlrk_k, hk.2⟩, hlrr, hr⟩⟩
            | black => exact ⟨hk, ⟨⟨hlo_lk, hlk_k⟩, hll, hlr⟩, hr⟩
          | empty => exact ⟨hk, ⟨⟨hlo_lk, hlk_k⟩, hll, hlr⟩, hr⟩

private theorem rbBalanceR_bst {lo hi : Option PowKey} {col : RBColor} {l r : PowRBMap} {k : PowKey} {v : Nat}
    (hk : keyInBounds lo hi k) (hl : RBBST lo (some k) l) (hr : RBBST (some k) hi r) :
    RBBST lo hi (rbBalanceR col l k v r) := by
  cases col with
  | red => exact ⟨hk, hl, hr⟩
  | black =>
    cases r with
    | empty => exact ⟨hk, hl, hr⟩
    | node rc rl rk rv rr =>
      cases rc with
      | black => exact ⟨hk, hl, hr⟩
      | red =>
        rcases hr with ⟨⟨hk_rk, hrk_hi⟩, hrl, hrr⟩
        cases rl with
        | node rlc rll rlk rlv rlr =>
          cases rlc with
          | red =>
            rcases hrl with ⟨⟨hk_rlk, hrlk_rk⟩, hrll, hrlr⟩
            simp only [rbBalanceR, RBBST]
            exact ⟨⟨lo_trans hk.1 hk_rlk, hi_trans hrlk_rk hrk_hi⟩,
                   ⟨⟨hk.1, hk_rlk⟩, hl, hrll⟩,
                   ⟨⟨hrlk_rk, hrk_hi⟩, hrlr, hrr⟩⟩
          | black =>
            cases rr with
            | node rrc rrl rrk rrv rrr =>
              cases rrc with
              | red =>
                rcases hrr with ⟨⟨hrk_rrk, hrrk_hi⟩, hrrl, hrrr⟩
                simp only [rbBalanceR, RBBST]
                exact ⟨⟨lo_trans hk.1 hk_rk, hrk_hi⟩,
                       ⟨⟨hk.1, hk_rk⟩, hl, hrl⟩,
                       ⟨⟨hrk_rrk, hrrk_hi⟩, hrrl, hrrr⟩⟩
              | black => exact ⟨hk, hl, ⟨⟨hk_rk, hrk_hi⟩, hrl, hrr⟩⟩
            | empty => exact ⟨hk, hl, ⟨⟨hk_rk, hrk_hi⟩, hrl, hrr⟩⟩
        | empty =>
          cases rr with
          | node rrc rrl rrk rrv rrr =>
            cases rrc with
            | red =>
              rcases hrr with ⟨⟨hrk_rrk, hrrk_hi⟩, hrrl, hrrr⟩
              simp only [rbBalanceR, RBBST]
              exact ⟨⟨lo_trans hk.1 hk_rk, hrk_hi⟩,
                     ⟨⟨hk.1, hk_rk⟩, hl, hrl⟩,
                     ⟨⟨hrk_rrk, hrrk_hi⟩, hrrl, hrrr⟩⟩
            | black => exact ⟨hk, hl, ⟨⟨hk_rk, hrk_hi⟩, hrl, hrr⟩⟩
          | empty => exact ⟨hk, hl, ⟨⟨hk_rk, hrk_hi⟩, hrl, hrr⟩⟩

private theorem rbLookup_node (col : RBColor) (l : PowRBMap) (k : PowKey) (v : Nat) (r : PowRBMap) (q : PowKey) :
    (rbLookup (.node col l k v r) q).1 =
      match powKeyCmp q k with
      | .eq => some v
      | .lt => (rbLookup l q).1
      | .gt => (rbLookup r q).1 := by
  change (match powKeyCmp q k with
    | .eq => (some v, 1)
    | .lt => let (res, w) := rbLookup l q; (res, w + 1)
    | .gt => let (res, w) := rbLookup r q; (res, w + 1)).1 = _
  cases powKeyCmp q k with
  | eq => rfl
  | lt => rcases rbLookup l q with ⟨_, _⟩; rfl
  | gt => rcases rbLookup r q with ⟨_, _⟩; rfl

private theorem rbLookup_rot_LL (a b c d : PowRBMap) (kx ky kz q : PowKey) (vx vy vz : Nat)
    (hxy : powKeyCmp kx ky = .lt) (hyz : powKeyCmp ky kz = .lt) :
    (rbLookup (.node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)) q).1 =
    (rbLookup (.node .black (.node .red (.node .red a kx vx b) ky vy c) kz vz d) q).1 := by
  simp only [rbLookup_node]
  cases hqy : powKeyCmp q ky with
  | eq =>
    have hq := (powKeyCmp_eq_iff q ky).mp hqy; subst hq
    rw [hyz]
  | lt =>
    have hqz := powKeyCmp_lt_trans hqy hyz
    rw [hqz]
  | gt =>
    cases powKeyCmp q kz <;> rfl

private theorem rbLookup_rot_LR (a b c d : PowRBMap) (kx ky kz q : PowKey) (vx vy vz : Nat)
    (hxy : powKeyCmp kx ky = .lt) (hyz : powKeyCmp ky kz = .lt) :
    (rbLookup (.node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)) q).1 =
    (rbLookup (.node .black (.node .red a kx vx (.node .red b ky vy c)) kz vz d) q).1 := by
  simp only [rbLookup_node]
  cases hqy : powKeyCmp q ky with
  | eq =>
    have hq := (powKeyCmp_eq_iff q ky).mp hqy; subst hq
    rw [hyz, (powKeyCmp_antisymm kx q).mp hxy]
  | lt =>
    have hqz := powKeyCmp_lt_trans hqy hyz
    rw [hqz]
  | gt =>
    have hyq := (powKeyCmp_antisymm ky q).mpr hqy
    have hxq := powKeyCmp_lt_trans hxy hyq
    cases powKeyCmp q kz with
    | eq => rfl
    | lt => rw [(powKeyCmp_antisymm kx q).mp hxq]
    | gt => rfl

private theorem rbLookup_rot_RL (a b c d : PowRBMap) (kx ky kz q : PowKey) (vx vy vz : Nat)
    (hxy : powKeyCmp kx ky = .lt) (hyz : powKeyCmp ky kz = .lt) :
    (rbLookup (.node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)) q).1 =
    (rbLookup (.node .black a kx vx (.node .red (.node .red b ky vy c) kz vz d)) q).1 := by
  simp only [rbLookup_node]
  cases hqy : powKeyCmp q ky with
  | eq =>
    have hq := (powKeyCmp_eq_iff q ky).mp hqy; subst hq
    rw [(powKeyCmp_antisymm kx q).mp hxy, hyz]
  | lt =>
    have hqz := powKeyCmp_lt_trans hqy hyz
    cases powKeyCmp q kx with
    | eq => rfl
    | lt => rfl
    | gt => rw [hqz]
  | gt =>
    have hyq := (powKeyCmp_antisymm ky q).mpr hqy
    have hxq := powKeyCmp_lt_trans hxy hyq
    rw [(powKeyCmp_antisymm kx q).mp hxq]

private theorem rbLookup_rot_RR (a b c d : PowRBMap) (kx ky kz q : PowKey) (vx vy vz : Nat)
    (hxy : powKeyCmp kx ky = .lt) (hyz : powKeyCmp ky kz = .lt) :
    (rbLookup (.node .red (.node .black a kx vx b) ky vy (.node .black c kz vz d)) q).1 =
    (rbLookup (.node .black a kx vx (.node .red b ky vy (.node .red c kz vz d))) q).1 := by
  simp only [rbLookup_node]
  cases hqy : powKeyCmp q ky with
  | eq =>
    have hq := (powKeyCmp_eq_iff q ky).mp hqy; subst hq
    rw [(powKeyCmp_antisymm kx q).mp hxy]
  | lt =>
    cases powKeyCmp q kx <;> rfl
  | gt =>
    have hyq := (powKeyCmp_antisymm ky q).mpr hqy
    have hxq := powKeyCmp_lt_trans hxy hyq
    rw [(powKeyCmp_antisymm kx q).mp hxq]

private theorem rbBalanceL_lookup {lo : Option PowKey} {col : RBColor} {l r : PowRBMap} {k : PowKey} {v : Nat}
    (hl : RBBST lo (some k) l) (q : PowKey) :
    (rbLookup (rbBalanceL col l k v r) q).1 = (rbLookup (.node col l k v r) q).1 := by
  cases col with
  | red => rfl
  | black =>
    cases l with
    | empty => rfl
    | node lc ll lk lv lr =>
      cases lc with
      | black => rfl
      | red =>
        rcases hl with ⟨⟨_, hlk_k⟩, hll, hlr⟩
        cases ll with
        | node llc lll llk llv llr =>
          cases llc with
          | red =>
            rcases hll with ⟨⟨_, hllk_lk⟩, _, _⟩
            simp only [rbBalanceL]
            exact rbLookup_rot_LL lll llr lr r llk lk k q llv lv v hllk_lk hlk_k
          | black =>
            cases lr with
            | node lrc lrl lrk lrv lrr =>
              cases lrc with
              | red =>
                rcases hlr with ⟨⟨hlk_lrk, hlrk_k⟩, _, _⟩
                simp only [rbBalanceL]
                exact rbLookup_rot_LR (.node .black lll llk llv llr) lrl lrr r lk lrk k q lv lrv v hlk_lrk hlrk_k
              | black => rfl
            | empty => rfl
        | empty =>
          cases lr with
          | node lrc lrl lrk lrv lrr =>
            cases lrc with
            | red =>
              rcases hlr with ⟨⟨hlk_lrk, hlrk_k⟩, _, _⟩
              simp only [rbBalanceL]
              exact rbLookup_rot_LR .empty lrl lrr r lk lrk k q lv lrv v hlk_lrk hlrk_k
            | black => rfl
          | empty => rfl

private theorem rbBalanceR_lookup {hi : Option PowKey} {col : RBColor} {l r : PowRBMap} {k : PowKey} {v : Nat}
    (hr : RBBST (some k) hi r) (q : PowKey) :
    (rbLookup (rbBalanceR col l k v r) q).1 = (rbLookup (.node col l k v r) q).1 := by
  cases col with
  | red => rfl
  | black =>
    cases r with
    | empty => rfl
    | node rc rl rk rv rr =>
      cases rc with
      | black => rfl
      | red =>
        rcases hr with ⟨⟨hk_rk, _⟩, hrl, hrr⟩
        cases rl with
        | node rlc rll rlk rlv rlr =>
          cases rlc with
          | red =>
            rcases hrl with ⟨⟨hk_rlk, hrlk_rk⟩, _, _⟩
            simp only [rbBalanceR]
            exact rbLookup_rot_RL l rll rlr rr k rlk rk q v rlv rv hk_rlk hrlk_rk
          | black =>
            cases rr with
            | node rrc rrl rrk rrv rrr =>
              cases rrc with
              | red =>
                rcases hrr with ⟨⟨hrk_rrk, _⟩, _, _⟩
                simp only [rbBalanceR]
                exact rbLookup_rot_RR l (.node .black rll rlk rlv rlr) rrl rrr k rk rrk q v rv rrv hk_rk hrk_rrk
              | black => rfl
            | empty => rfl
        | empty =>
          cases rr with
          | node rrc rrl rrk rrv rrr =>
            cases rrc with
            | red =>
              rcases hrr with ⟨⟨hrk_rrk, _⟩, _, _⟩
              simp only [rbBalanceR]
              exact rbLookup_rot_RR l .empty rrl rrr k rk rrk q v rv rrv hk_rk hrk_rrk
            | black => rfl
          | empty => rfl

private theorem rbIns_spec : ∀ (t : PowRBMap) (lo hi : Option PowKey) (bh : Nat) (k : PowKey) (val : Nat),
    RBBST lo hi t → RBSub t bh → keyInBounds lo hi k →
    let t' := (rbIns t k val).1
    RBBST lo hi t' ∧
    (rbIsBlack t → RBSub t' bh) ∧
    RBAlmost t' bh ∧
    (rbSize t' = if (rbLookup t k).1.isSome then rbSize t else rbSize t + 1) ∧
    (∀ q, (rbLookup t' q).1 = if q == k then some val else (rbLookup t q).1) := by
  intro t
  induction t with
  | empty =>
    intro lo hi bh k val _ hsub hk
    subst hsub
    dsimp only [rbIns, rbSize]
    refine ⟨⟨hk, trivial, trivial⟩, fun _ => ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ?_⟩
    intro q
    rw [rbLookup_node]
    cases hq : powKeyCmp q k with
    | eq =>
      have heq := (powKeyCmp_eq_iff q k).mp hq
      subst heq; simp only [beq_self_eq_true, ↓reduceIte]
    | lt =>
      have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq; cases hq
      rw [beq_false_of_ne hne]; rfl
    | gt =>
      have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq; cases hq
      rw [beq_false_of_ne hne]; rfl
  | node col l rk rv r ihl ihr =>
    intro lo hi bh k val hbst hsub hk
    rcases hbst with ⟨hrk, hl_bst, hr_bst⟩
    unfold rbIns
    cases hcmp : powKeyCmp k rk with
    | eq =>
      have heq := (powKeyCmp_eq_iff k rk).mp hcmp
      subst heq; dsimp only
      have hlu_k : (rbLookup (.node col l k rv r) k).1 = some rv := by
        rw [rbLookup_node, powKeyCmp_refl]
      have hsub_val : RBSub (.node col l k val r) bh := by
        cases col <;> exact hsub
      refine ⟨⟨hrk, hl_bst, hr_bst⟩, fun _ => hsub_val, rbSub_to_almost hsub_val, ?_, ?_⟩
      · rw [hlu_k]; rfl
      · intro q
        rw [rbLookup_node, rbLookup_node]
        cases hq : powKeyCmp q k with
        | eq =>
          have hqk := (powKeyCmp_eq_iff q k).mp hq
          subst hqk; simp only [beq_self_eq_true, ↓reduceIte]
        | lt =>
          have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq; cases hq
          rw [beq_false_of_ne hne]; rfl
        | gt =>
          have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq; cases hq
          rw [beq_false_of_ne hne]; rfl
    | lt =>
      dsimp only
      have hk_l : keyInBounds lo (some rk) k := ⟨hk.1, hcmp⟩
      have hlu_k : (rbLookup (.node col l rk rv r) k).1 = (rbLookup l k).1 := by
        rw [rbLookup_node, hcmp]
      cases col with
      | black =>
        rcases hsub with ⟨bh', rfl, hl_sub, hr_sub⟩
        have ih := ihl lo (some rk) bh' k val hl_bst hl_sub hk_l
        rcases ih with ⟨hl'_bst, _, hl'_alm, hl'_sz, hl'_lu⟩
        have hsub' := rbBalanceL_black_sub (k := rk) (v := rv) hl'_alm hr_sub
        refine ⟨rbBalanceL_bst hrk hl'_bst hr_bst, fun _ => hsub', rbSub_to_almost hsub', ?_, ?_⟩
        · rw [rbBalanceL_size, hl'_sz, hlu_k]
          cases (rbLookup l k).1 <;> simp only [Option.isSome, rbSize, Bool.false_eq_true, ↓reduceIte] <;> omega
        · intro q
          rw [rbBalanceL_lookup hl'_bst q, rbLookup_node, rbLookup_node]
          cases hq : powKeyCmp q rk with
          | eq =>
            have hqr := (powKeyCmp_eq_iff q rk).mp hq
            have hne : q ≠ k := fun h => by subst h; rw [hqr, powKeyCmp_refl] at hcmp; cases hcmp
            rw [beq_false_of_ne hne]; rfl
          | lt => exact hl'_lu q
          | gt =>
            have hrk_q := (powKeyCmp_antisymm rk q).mpr hq
            have hk_q := powKeyCmp_lt_trans hcmp hrk_q
            have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hk_q; cases hk_q
            rw [beq_false_of_ne hne]; rfl
      | red =>
        rcases hsub with ⟨hbl, hbr, hl_sub, hr_sub⟩
        have ih := ihl lo (some rk) bh k val hl_bst hl_sub hk_l
        rcases ih with ⟨hl'_bst, hl'_sub_of_blk, _, hl'_sz, hl'_lu⟩
        have hl'_sub := hl'_sub_of_blk hbl
        dsimp only [rbBalanceL]
        refine ⟨⟨hrk, hl'_bst, hr_bst⟩, fun hf => False.elim hf, ⟨hl'_sub, hr_sub⟩, ?_, ?_⟩
        · rw [hlu_k]; simp only [rbSize]; rw [hl'_sz]
          cases (rbLookup l k).1 <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] <;> omega
        · intro q
          rw [rbLookup_node, rbLookup_node]
          cases hq : powKeyCmp q rk with
          | eq =>
            have hqr := (powKeyCmp_eq_iff q rk).mp hq
            have hne : q ≠ k := fun h => by subst h; rw [hqr, powKeyCmp_refl] at hcmp; cases hcmp
            rw [beq_false_of_ne hne]; rfl
          | lt => exact hl'_lu q
          | gt =>
            have hrk_q := (powKeyCmp_antisymm rk q).mpr hq
            have hk_q := powKeyCmp_lt_trans hcmp hrk_q
            have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hk_q; cases hk_q
            rw [beq_false_of_ne hne]; rfl
    | gt =>
      dsimp only
      have hrk_k : powKeyCmp rk k = .lt := (powKeyCmp_antisymm rk k).mpr hcmp
      have hk_r : keyInBounds (some rk) hi k := ⟨hrk_k, hk.2⟩
      have hlu_k : (rbLookup (.node col l rk rv r) k).1 = (rbLookup r k).1 := by
        rw [rbLookup_node, hcmp]
      cases col with
      | black =>
        rcases hsub with ⟨bh', rfl, hl_sub, hr_sub⟩
        have ih := ihr (some rk) hi bh' k val hr_bst hr_sub hk_r
        rcases ih with ⟨hr'_bst, _, hr'_alm, hr'_sz, hr'_lu⟩
        have hsub' := rbBalanceR_black_sub (k := rk) (v := rv) hl_sub hr'_alm
        refine ⟨rbBalanceR_bst hrk hl_bst hr'_bst, fun _ => hsub', rbSub_to_almost hsub', ?_, ?_⟩
        · rw [rbBalanceR_size, hr'_sz, hlu_k]
          cases (rbLookup r k).1 <;> simp only [Option.isSome, rbSize, Bool.false_eq_true, ↓reduceIte] <;> omega
        · intro q
          rw [rbBalanceR_lookup hr'_bst q, rbLookup_node, rbLookup_node]
          cases hq : powKeyCmp q rk with
          | eq =>
            have hqr := (powKeyCmp_eq_iff q rk).mp hq
            have hne : q ≠ k := fun h => by subst h; rw [hqr, powKeyCmp_refl] at hrk_k; cases hrk_k
            rw [beq_false_of_ne hne]; rfl
          | lt =>
            have hq_k := powKeyCmp_lt_trans hq hrk_k
            have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq_k; cases hq_k
            rw [beq_false_of_ne hne]; rfl
          | gt => exact hr'_lu q
      | red =>
        rcases hsub with ⟨hbl, hbr, hl_sub, hr_sub⟩
        have ih := ihr (some rk) hi bh k val hr_bst hr_sub hk_r
        rcases ih with ⟨hr'_bst, hr'_sub_of_blk, _, hr'_sz, hr'_lu⟩
        have hr'_sub := hr'_sub_of_blk hbr
        dsimp only [rbBalanceR]
        refine ⟨⟨hrk, hl_bst, hr'_bst⟩, fun hf => False.elim hf, ⟨hl_sub, hr'_sub⟩, ?_, ?_⟩
        · rw [hlu_k]; simp only [rbSize]; rw [hr'_sz]
          cases (rbLookup r k).1 <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] <;> omega
        · intro q
          rw [rbLookup_node, rbLookup_node]
          cases hq : powKeyCmp q rk with
          | eq =>
            have hqr := (powKeyCmp_eq_iff q rk).mp hq
            have hne : q ≠ k := fun h => by subst h; rw [hqr, powKeyCmp_refl] at hrk_k; cases hrk_k
            rw [beq_false_of_ne hne]; rfl
          | lt =>
            have hq_k := powKeyCmp_lt_trans hq hrk_k
            have hne : q ≠ k := fun h => by subst h; rw [powKeyCmp_refl] at hq_k; cases hq_k
            rw [beq_false_of_ne hne]; rfl
          | gt => exact hr'_lu q

theorem rbInsert_spec {t : PowRBMap} (hwf : RBMapWF t) (k : PowKey) (val : Nat) :
    let res := rbInsert t k val
    RBMapWF res.1 ∧
    rbSize res.1 = (if (rbLookup t k).1.isSome then rbSize t else rbSize t + 1) ∧
    (∀ q, (rbLookup res.1 q).1 = if q == k then some val else (rbLookup t q).1) ∧
    res.2 ≤ 2 * natLog2 (rbSize t + 1) + 2 := by
  rcases hwf with ⟨hbst, hblk, bh, hsub⟩
  have hins := rbIns_spec t none none bh k val hbst hsub ⟨trivial, trivial⟩
  rcases hins with ⟨hbst', _, halm', hsz', hlu'⟩
  have hht := rbMapWF_height_le_two_log2 ⟨hbst, hblk, bh, hsub⟩
  have hwk := rbInsert_work_le t k val
  unfold rbInsert
  rcases h : rbIns t k val with ⟨t', w⟩
  rw [h] at hbst' halm' hsz' hlu'
  have hw_le : w + 1 ≤ 2 * natLog2 (rbSize t + 1) + 2 := by
    have : (rbInsert t k val).2 = w + 1 := by unfold rbInsert; rw [h]
    omega
  dsimp only
  cases t' with
  | empty =>
    refine ⟨⟨trivial, trivial, 0, rfl⟩, hsz', hlu', hw_le⟩
  | node col l rk rv r =>
    dsimp only [rbMakeBlack]
    have hsub_mb : ∃ bh', RBSub (.node .black l rk rv r) bh' := by
      cases col with
      | black => exact ⟨bh, halm'⟩
      | red => exact ⟨bh + 1, ⟨bh, rfl, halm'.1, halm'.2⟩⟩
    have hlu_mb : ∀ q, (rbLookup (.node .black l rk rv r) q).1 =
        (rbLookup (.node col l rk rv r) q).1 := fun q => by
      rw [rbLookup_node, rbLookup_node]
    refine ⟨⟨hbst', trivial, hsub_mb⟩, hsz', fun q => by rw [hlu_mb q]; exact hlu' q, hw_le⟩

/-! ### Part 2.3: Canonical Interned `PowDetLC` DAG Store (`PowEntry`, `PowStore`, `PowRope`) -/

/-- Store entry carrying cached `O(1)` metadata (`len`, `ht`, `allOne`). -/
inductive PowEntry where
  | leaf (c : Nat)
  | cat  (l r len ht : Nat) (allOne : Bool)
  | pow  (base exp len ht : Nat) (allOne : Bool)
  deriving DecidableEq, Repr

def PowEntry.key : PowEntry → PowKey
  | .leaf c => .leaf c
  | .cat l r _ _ _ => .cat l r
  | .pow b e _ _ _ => .pow b e

def PowEntry.len : PowEntry → Nat
  | .leaf _ => 1
  | .cat _ _ len _ _ => len
  | .pow _ _ len _ _ => len

def PowEntry.ht : PowEntry → Nat
  | .leaf _ => 0
  | .cat _ _ _ ht _ => ht
  | .pow _ _ _ ht _ => ht

def PowEntry.allOne : PowEntry → Bool
  | .leaf c => c == 1
  | .cat _ _ _ _ ao => ao
  | .pow _ _ _ _ ao => ao

def PowEntry.isPow : PowEntry → Bool
  | .pow _ _ _ _ _ => true
  | _ => false

/-- Append-only hash-consed DAG store for `PowDetLC` with deterministic RB-tree interning. -/
structure PowStore where
  nodes : List PowEntry
  index : PowRBMap
  deriving DecidableEq, Repr

def PowStore.empty : PowStore := ⟨[], .empty⟩
def PowStore.length (st : PowStore) : Nat := st.nodes.length

/-- A `PowRope` is `none` (empty string `[]`) or `some u` (non-empty node ID `u` in `st`). -/
abbrev PowRope := Option Nat

/-- Concrete `PowDetLC`-compressed Thompson-`F` dyadic point `slot + 0.frac 111... ∈ (slot, slot + 1]`. -/
structure PowBitDyadic where
  slot : Nat
  frac : PowRope
  deriving DecidableEq, Repr

/-- Single-step dispatch result for the zero-allocation top-down `PowDetLC` LCP engine. -/
inductive PowLCPStepResult where
  | done (acc work : Nat)
  | cont (s1 s2 : List (Nat × Nat)) (acc work : Nat)

def entryLen (st : PowStore) (u : Nat) : Nat :=
  match st.nodes[u]? with
  | some e => e.len
  | none => 0

def entryHeight (st : PowStore) (u : Nat) : Nat :=
  match st.nodes[u]? with
  | some e => e.ht
  | none => 0

def entryAllOne (st : PowStore) (u : Nat) : Bool :=
  match st.nodes[u]? with
  | some e => e.allOne
  | none => true

def entryIsPow (st : PowStore) (u : Nat) : Bool :=
  match st.nodes[u]? with
  | some e => e.isPow
  | none => false

def ropeLen (st : PowStore) : PowRope → Nat
  | none => 0
  | some u => entryLen st u

def ropeHeight (st : PowStore) : PowRope → Nat
  | none => 0
  | some u => entryHeight st u

def ropeAllOne (st : PowStore) : PowRope → Bool
  | none => true
  | some u => entryAllOne st u

def RopeValid (st : PowStore) : PowRope → Prop
  | none => True
  | some u => u < st.length

/-- Fuel-indexed decoding from DAG store node `u` to algebraic `PowNode Nat`. -/
def decodePowFuel : Nat → PowStore → Nat → PowNode Nat
  | 0, _, _ => .leaf 0
  | fuel + 1, st, u =>
    match st.nodes[u]? with
    | some (.leaf c) => .leaf c
    | some (.cat l r _ _ _) => .cat (decodePowFuel fuel st l) (decodePowFuel fuel st r)
    | some (.pow b e _ _ _) => .pow (decodePowFuel fuel st b) e
    | none => .leaf 0

def decodePow (st : PowStore) (u : Nat) : PowNode Nat :=
  decodePowFuel (u + 1) st u

def evalEntry (st : PowStore) (u : Nat) : List Nat :=
  evalPow (decodePow st u)

def evalRope (st : PowStore) : PowRope → List Nat
  | none => []
  | some u => evalEntry st u

/-- Exact well-formedness & canonical primitive-root invariant for `PowStore`:
    1. Every node `u < st.length` has children strictly `< u` (acyclic DAG);
    2. Cached `len`, `ht`, and `allOne` match exact recursive formulas;
    3. Every `.pow b e _ _ _` satisfies `2 ≤ e` and `entryIsPow st b = false`! -/
def PowEntryWF (st : PowStore) (u : Nat) : PowEntry → Prop
  | .leaf _ => True
  | .cat l r len ht ao =>
    l < u ∧ r < u ∧
    len = entryLen st l + entryLen st r ∧
    ht = max (entryHeight st l) (entryHeight st r) + 1 ∧
    ao = (entryAllOne st l && entryAllOne st r)
  | .pow b e len ht ao =>
    b < u ∧ 2 ≤ e ∧ entryIsPow st b = false ∧
    len = e * entryLen st b ∧
    ht = entryHeight st b + 1 ∧
    ao = entryAllOne st b

def PowStoreWF (st : PowStore) : Prop :=
  ∀ u (hu : u < st.length), PowEntryWF st u st.nodes[u]

/-- Exact Red-Black interning invariant (`PowStoreInterned st`):
    - `st.index` is a valid RB-tree of size `st.length`,
    - Every key present in `st.nodes` maps to its unique ID `u`,
    - No two distinct IDs share the same structural key! -/
def PowStoreInterned (st : PowStore) : Prop :=
  RBMapWF st.index ∧
  rbSize st.index = st.length ∧
  (∀ u (hu : u < st.length), (rbLookup st.index st.nodes[u].key).1 = some u) ∧
  (∀ k u, (rbLookup st.index k).1 = some u → ∃ hu : u < st.length, st.nodes[u].key = k)

def PowStoreExtends (s1 s2 : PowStore) : Prop :=
  s1.length ≤ s2.length ∧ ∀ u, u < s1.length → s2.nodes[u]? = s1.nodes[u]?

theorem powStoreExtends_refl (st : PowStore) : PowStoreExtends st st :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem powStoreExtends_trans {s1 s2 s3 : PowStore}
    (h12 : PowStoreExtends s1 s2) (h23 : PowStoreExtends s2 s3) :
    PowStoreExtends s1 s3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun u hu => by rw [h23.2 u (Nat.lt_of_lt_of_le hu h12.1), h12.2 u hu]⟩

theorem powStore_empty_wf : PowStoreWF PowStore.empty := by
  intro u hu; cases hu

theorem powStore_empty_interned : PowStoreInterned PowStore.empty := by
  refine ⟨⟨trivial, trivial, 0, rfl⟩, rfl, fun u hu => ?_, fun k u h => ?_⟩
  · cases hu
  · cases h

/-- Explicit `O(log (S + 1))` interning work budget. -/
def internBudget (S : Nat) : Nat := 4 * natLog2 (S + 1) + 5

theorem internBudget_mono {S1 S2 : Nat} (h : S1 ≤ S2) : internBudget S1 ≤ internBudget S2 := by
  unfold internBudget
  have hm := natLog2_mono (Nat.add_le_add_right h 1)
  omega

/-- Deterministic `O(log |st|)` interning into `PowStore` using Okasaki RB-tree lookup + insert. -/
def powIntern (st : PowStore) (e : PowEntry) : PowStore × Nat × Nat :=
  let (lu, w1) := rbLookup st.index e.key
  match lu with
  | some u => (st, u, w1 + 1)
  | none =>
    let newId := st.length
    let (idx', w2) := rbInsert st.index e.key newId
    (⟨st.nodes ++ [e], idx'⟩, newId, w1 + w2 + 2)

private theorem list_getElem?_eq_some {α : Type} {xs : List α} {u : Nat} (hu : u < xs.length) :
    xs[u]? = some xs[u] :=
  List.getElem?_eq_getElem hu

theorem entryLen_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {u : Nat} (hu : u < s1.length) :
    entryLen s2 u = entryLen s1 u := by
  unfold entryLen; rw [hext.2 u hu]

theorem entryHeight_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {u : Nat} (hu : u < s1.length) :
    entryHeight s2 u = entryHeight s1 u := by
  unfold entryHeight; rw [hext.2 u hu]

theorem entryAllOne_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {u : Nat} (hu : u < s1.length) :
    entryAllOne s2 u = entryAllOne s1 u := by
  unfold entryAllOne; rw [hext.2 u hu]

theorem entryIsPow_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {u : Nat} (hu : u < s1.length) :
    entryIsPow s2 u = entryIsPow s1 u := by
  unfold entryIsPow; rw [hext.2 u hu]

theorem ropeValid_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {r : PowRope} (hr : RopeValid s1 r) :
    RopeValid s2 r := by
  cases r with
  | none => trivial
  | some u => exact Nat.lt_of_lt_of_le hr hext.1

theorem ropeLen_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {r : PowRope} (hr : RopeValid s1 r) :
    ropeLen s2 r = ropeLen s1 r := by
  cases r with
  | none => rfl
  | some u => exact entryLen_extends hext hr

theorem ropeHeight_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {r : PowRope} (hr : RopeValid s1 r) :
    ropeHeight s2 r = ropeHeight s1 r := by
  cases r with
  | none => rfl
  | some u => exact entryHeight_extends hext hr

theorem ropeAllOne_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2) {r : PowRope} (hr : RopeValid s1 r) :
    ropeAllOne s2 r = ropeAllOne s1 r := by
  cases r with
  | none => rfl
  | some u => exact entryAllOne_extends hext hr

private theorem decodePowFuel_succ (f : Nat) (st : PowStore) (u : Nat) :
    decodePowFuel (f + 1) st u =
      match st.nodes[u]? with
      | some (.leaf c) => .leaf c
      | some (.cat l r _ _ _) => .cat (decodePowFuel f st l) (decodePowFuel f st r)
      | some (.pow b e _ _ _) => .pow (decodePowFuel f st b) e
      | none => .leaf 0 := rfl

theorem decodePowFuel_indep : ∀ (f1 f2 : Nat) (st : PowStore) (u : Nat),
    PowStoreWF st → u < st.length → u < f1 → u < f2 →
    decodePowFuel f1 st u = decodePowFuel f2 st u := by
  intro f1
  induction f1 with
  | zero => intro _ _ u _ _ h1 _; omega
  | succ f1' ih =>
    intro f2 st u hwf hu h1 h2
    cases f2 with
    | zero => omega
    | succ f2' =>
      rw [decodePowFuel_succ, decodePowFuel_succ]
      have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
      have hnd := hwf u hu
      rw [hget]
      cases he : st.nodes[u] with
      | leaf c => rfl
      | cat l r len ht ao =>
        rw [he] at hnd
        rcases hnd with ⟨hl_lt, hr_lt, _⟩
        dsimp only
        rw [ih f2' st l hwf (Nat.lt_trans hl_lt hu) (by omega) (by omega),
            ih f2' st r hwf (Nat.lt_trans hr_lt hu) (by omega) (by omega)]
      | pow b e len ht ao =>
        rw [he] at hnd
        rcases hnd with ⟨hb_lt, _⟩
        dsimp only
        rw [ih f2' st b hwf (Nat.lt_trans hb_lt hu) (by omega) (by omega)]

theorem decodePow_leaf {st : PowStore} {u c : Nat} (h : st.nodes[u]? = some (.leaf c)) :
    decodePow st u = .leaf c := by
  unfold decodePow; rw [decodePowFuel_succ, h]

theorem decodePow_cat {st : PowStore} (hwf : PowStoreWF st) {u l r len ht : Nat} {ao : Bool}
    (hu : u < st.length) (h : st.nodes[u]? = some (.cat l r len ht ao)) :
    decodePow st u = .cat (decodePow st l) (decodePow st r) := by
  have hnd := hwf u hu
  have heq : st.nodes[u] = .cat l r len ht ao := by
    have h1 := list_getElem?_eq_some hu; rw [h] at h1; exact Option.some.inj h1.symm
  rw [heq] at hnd
  rcases hnd with ⟨hl_lt, hr_lt, _⟩
  unfold decodePow
  rw [decodePowFuel_succ, h]; dsimp only
  rw [decodePowFuel_indep u (l + 1) st l hwf (Nat.lt_trans hl_lt hu) hl_lt (Nat.lt_succ_self l),
      decodePowFuel_indep u (r + 1) st r hwf (Nat.lt_trans hr_lt hu) hr_lt (Nat.lt_succ_self r)]

theorem decodePow_pow {st : PowStore} (hwf : PowStoreWF st) {u b e len ht : Nat} {ao : Bool}
    (hu : u < st.length) (h : st.nodes[u]? = some (.pow b e len ht ao)) :
    decodePow st u = .pow (decodePow st b) e := by
  have hnd := hwf u hu
  have heq : st.nodes[u] = .pow b e len ht ao := by
    have h1 := list_getElem?_eq_some hu; rw [h] at h1; exact Option.some.inj h1.symm
  rw [heq] at hnd
  rcases hnd with ⟨hb_lt, _⟩
  unfold decodePow
  rw [decodePowFuel_succ, h]; dsimp only
  rw [decodePowFuel_indep u (b + 1) st b hwf (Nat.lt_trans hb_lt hu) hb_lt (Nat.lt_succ_self b)]

theorem decodePowFuel_extends {s1 s2 : PowStore} (hwf1 : PowStoreWF s1) (hext : PowStoreExtends s1 s2) :
    ∀ f u, u < s1.length → decodePowFuel f s2 u = decodePowFuel f s1 u := by
  intro f
  induction f with
  | zero => intro _ _; rfl
  | succ f' ih =>
    intro u hu
    have hnd := hwf1 u hu
    have h1 : s1.nodes[u]? = some s1.nodes[u] := list_getElem?_eq_some hu
    have h2 : s2.nodes[u]? = some s1.nodes[u] := by rw [hext.2 u hu, h1]
    rw [decodePowFuel_succ, decodePowFuel_succ, h2, h1]
    cases he : s1.nodes[u] with
    | leaf _ => rfl
    | cat l r len ht ao =>
      rw [he] at hnd; rcases hnd with ⟨hl_lt, hr_lt, _⟩
      dsimp only
      rw [ih l (Nat.lt_trans hl_lt hu), ih r (Nat.lt_trans hr_lt hu)]
    | pow b e len ht ao =>
      rw [he] at hnd; rcases hnd with ⟨hb_lt, _⟩
      dsimp only
      rw [ih b (Nat.lt_trans hb_lt hu)]

theorem decodePow_extends {s1 s2 : PowStore} (hwf1 : PowStoreWF s1) (hext : PowStoreExtends s1 s2)
    {u : Nat} (hu : u < s1.length) : decodePow s2 u = decodePow s1 u :=
  decodePowFuel_extends hwf1 hext (u + 1) u hu

theorem evalEntry_extends {s1 s2 : PowStore} (hwf1 : PowStoreWF s1) (hext : PowStoreExtends s1 s2)
    {u : Nat} (hu : u < s1.length) : evalEntry s2 u = evalEntry s1 u := by
  unfold evalEntry; rw [decodePow_extends hwf1 hext hu]

theorem evalRope_extends {s1 s2 : PowStore} (hwf1 : PowStoreWF s1) (hext : PowStoreExtends s1 s2)
    {r : PowRope} (hr : RopeValid s1 r) : evalRope s2 r = evalRope s1 r := by
  cases r with
  | none => rfl
  | some u => exact evalEntry_extends hwf1 hext hr

theorem evalEntry_leaf {st : PowStore} {u c : Nat} (h : st.nodes[u]? = some (.leaf c)) :
    evalEntry st u = [c] := by
  unfold evalEntry; rw [decodePow_leaf h]; rfl

theorem evalEntry_cat {st : PowStore} (hwf : PowStoreWF st) {u l r len ht : Nat} {ao : Bool}
    (hu : u < st.length) (h : st.nodes[u]? = some (.cat l r len ht ao)) :
    evalEntry st u = evalEntry st l ++ evalEntry st r := by
  unfold evalEntry; rw [decodePow_cat hwf hu h]; rfl

theorem evalEntry_pow {st : PowStore} (hwf : PowStoreWF st) {u b e len ht : Nat} {ao : Bool}
    (hu : u < st.length) (h : st.nodes[u]? = some (.pow b e len ht ao)) :
    evalEntry st u = repeatList e (evalEntry st b) := by
  unfold evalEntry; rw [decodePow_pow hwf hu h]; rfl

theorem decodePow_isPow_eq {st : PowStore} (hwf : PowStoreWF st) {u : Nat} (hu : u < st.length) :
    (decodePow st u).isPow = entryIsPow st u := by
  have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  unfold entryIsPow; rw [hget]
  cases he : st.nodes[u] with
  | leaf c =>
    rw [he] at hget; rw [decodePow_leaf hget]; rfl
  | cat l r len ht ao =>
    rw [he] at hget; rw [decodePow_cat hwf hu hget]; rfl
  | pow b e len ht ao =>
    rw [he] at hget; rw [decodePow_pow hwf hu hget]; rfl

/-- **Store-to-Tree Exact Coherence**: Every valid entry in a well-formed `PowStore` decodes to a
    strictly canonical `PowNode Nat`, and its cached `O(1)` fields (`len`, `ht`, `allOne`) match
    `powLen`, `powHeight`, and `allOneList (evalPow _)` identically! -/
theorem powStore_node_coherence {st : PowStore} (hwf : PowStoreWF st) :
    ∀ u, u < st.length →
      PowCanon (decodePow st u) ∧
      entryLen st u = powLen (decodePow st u) ∧
      entryHeight st u = powHeight (decodePow st u) ∧
      entryAllOne st u = allOneList (evalEntry st u) := by
  intro u
  refine nat_strong_ind (P := fun n => n < st.length →
      PowCanon (decodePow st n) ∧
      entryLen st n = powLen (decodePow st n) ∧
      entryHeight st n = powHeight (decodePow st n) ∧
      entryAllOne st n = allOneList (evalEntry st n)) (fun n ih hn => ?_) u
  have hnd := hwf n hn
  have hget : st.nodes[n]? = some st.nodes[n] := list_getElem?_eq_some hn
  cases he : st.nodes[n] with
  | leaf c =>
    rw [he] at hget
    have hd := decodePow_leaf hget
    refine ⟨by rw [hd]; trivial, ?_, ?_, ?_⟩
    · unfold entryLen; rw [hget, hd]; rfl
    · unfold entryHeight; rw [hget, hd]; rfl
    · unfold entryAllOne evalEntry; rw [hget, hd]; simp [PowEntry.allOne, evalPow, allOneList]
  | cat l r len ht ao =>
    rw [he] at hnd hget
    rcases hnd with ⟨hl, hr, hlen, hht, hao⟩
    have hd := decodePow_cat hwf hn hget
    have ihl := ih l hl (Nat.lt_trans hl hn)
    have ihr := ih r hr (Nat.lt_trans hr hn)
    refine ⟨by rw [hd]; exact ⟨ihl.1, ihr.1⟩, ?_, ?_, ?_⟩
    · unfold entryLen; rw [hget, hd]; simp only [PowEntry.len, powLen]
      rw [hlen, ihl.2.1, ihr.2.1]
    · unfold entryHeight; rw [hget, hd]; simp only [PowEntry.ht, powHeight]
      rw [hht, ihl.2.2.1, ihr.2.2.1]
    · unfold entryAllOne evalEntry; rw [hget, hd]; simp only [PowEntry.allOne, evalPow, allOneList_append]
      rw [hao, ihl.2.2.2, ihr.2.2.2]; rfl
  | pow b e len ht ao =>
    rw [he] at hnd hget
    rcases hnd with ⟨hb, he2, hnotp, hlen, hht, hao⟩
    have hd := decodePow_pow hwf hn hget
    have ihb := ih b hb (Nat.lt_trans hb hn)
    have hisp : (decodePow st b).isPow = false := by
      rw [decodePow_isPow_eq hwf (Nat.lt_trans hb hn)]; exact hnotp
    refine ⟨by rw [hd]; exact ⟨he2, hisp, ihb.1⟩, ?_, ?_, ?_⟩
    · unfold entryLen; rw [hget, hd]; simp only [PowEntry.len, powLen]
      rw [hlen, ihb.2.1]
    · unfold entryHeight; rw [hget, hd]; simp only [PowEntry.ht, powHeight]
      rw [hht, ihb.2.2.1]
    · unfold entryAllOne evalEntry; rw [hget, hd]
      simp only [PowEntry.allOne, evalPow, allOneList_repeatList e _ (by omega)]
      rw [hao, ihb.2.2.2]; rfl

theorem entryLen_eq_evalEntry_length {st : PowStore} (hwf : PowStoreWF st) {u : Nat} (hu : u < st.length) :
    entryLen st u = (evalEntry st u).length := by
  have hc := powStore_node_coherence hwf u hu
  rw [hc.2.1, powLen_eq_evalPow_length]; rfl

theorem entryLen_pos {st : PowStore} (hwf : PowStoreWF st) {u : Nat} (hu : u < st.length) :
    0 < entryLen st u := by
  have hc := powStore_node_coherence hwf u hu
  rw [hc.2.1]; exact powCanon_len_pos hc.1

theorem ropeLen_eq_evalRope_length {st : PowStore} (hwf : PowStoreWF st) {r : PowRope} (hr : RopeValid st r) :
    ropeLen st r = (evalRope st r).length := by
  cases r with
  | none => rfl
  | some u => exact entryLen_eq_evalEntry_length hwf hr

theorem ropeAllOne_eq_allOneList {st : PowStore} (hwf : PowStoreWF st) {r : PowRope} (hr : RopeValid st r) :
    ropeAllOne st r = allOneList (evalRope st r) := by
  cases r with
  | none => rfl
  | some u => exact (powStore_node_coherence hwf u hr).2.2.2

/-- Exact metadata uniqueness: if two well-formed entries in `st` have the same `PowKey`,
    they are identically equal `PowEntry` values! -/
theorem powEntryWF_eq_of_key_eq {st : PowStore} {u1 u2 : Nat} {e1 e2 : PowEntry}
    (h1 : PowEntryWF st u1 e1) (h2 : PowEntryWF st u2 e2) (hk : e1.key = e2.key) : e1 = e2 := by
  cases e1 with
  | leaf c1 =>
    cases e2 with
    | leaf c2 => simp only [PowEntry.key] at hk; cases hk; rfl
    | cat _ _ _ _ _ => simp only [PowEntry.key] at hk; cases hk
    | pow _ _ _ _ _ => simp only [PowEntry.key] at hk; cases hk
  | cat l1 r1 len1 ht1 ao1 =>
    cases e2 with
    | leaf _ => simp only [PowEntry.key] at hk; cases hk
    | cat l2 r2 len2 ht2 ao2 =>
      simp only [PowEntry.key] at hk; cases hk
      rcases h1 with ⟨_, _, hlen1, hht1, hao1⟩
      rcases h2 with ⟨_, _, hlen2, hht2, hao2⟩
      rw [hlen1, ← hlen2, hht1, ← hht2, hao1, ← hao2]
    | pow _ _ _ _ _ => simp only [PowEntry.key] at hk; cases hk
  | pow b1 x1 len1 ht1 ao1 =>
    cases e2 with
    | leaf _ => simp only [PowEntry.key] at hk; cases hk
    | cat _ _ _ _ _ => simp only [PowEntry.key] at hk; cases hk
    | pow b2 x2 len2 ht2 ao2 =>
      simp only [PowEntry.key] at hk; cases hk
      rcases h1 with ⟨_, _, _, hlen1, hht1, hao1⟩
      rcases h2 with ⟨_, _, _, hlen2, hht2, hao2⟩
      rw [hlen1, ← hlen2, hht1, ← hht2, hao1, ← hao2]

private theorem powEntryWF_extends {s1 s2 : PowStore} (hext : PowStoreExtends s1 s2)
    {u : Nat} {e : PowEntry} (hu : u ≤ s1.length) (h : PowEntryWF s1 u e) : PowEntryWF s2 u e := by
  cases e with
  | leaf _ => trivial
  | cat l r len ht ao =>
    rcases h with ⟨hl, hr, hlen, hht, hao⟩
    have hl1 : l < s1.length := Nat.lt_of_lt_of_le hl hu
    have hr1 : r < s1.length := Nat.lt_of_lt_of_le hr hu
    refine ⟨hl, hr, ?_, ?_, ?_⟩
    · rw [entryLen_extends hext hl1, entryLen_extends hext hr1]; exact hlen
    · rw [entryHeight_extends hext hl1, entryHeight_extends hext hr1]; exact hht
    · rw [entryAllOne_extends hext hl1, entryAllOne_extends hext hr1]; exact hao
  | pow b e len ht ao =>
    rcases h with ⟨hb, he2, hnp, hlen, hht, hao⟩
    have hb1 : b < s1.length := Nat.lt_of_lt_of_le hb hu
    refine ⟨hb, he2, ?_, ?_, ?_, ?_⟩
    · rw [entryIsPow_extends hext hb1]; exact hnp
    · rw [entryLen_extends hext hb1]; exact hlen
    · rw [entryHeight_extends hext hb1]; exact hht
    · rw [entryAllOne_extends hext hb1]; exact hao

/-- **Exact Soundness & `O(log |st|)` RAM Bound for `powIntern`**:
    Interning any well-formed entry `e` preserves `PowStoreWF`, `PowStoreInterned`, `PowStoreExtends`,
    places `e` at the returned ID `u`, adds at most `1` node, and costs `≤ internBudget st.length`! -/
theorem powIntern_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (e : PowEntry) (he : PowEntryWF st st.length e) :
    let res := powIntern st e
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    res.2.1 < res.1.length ∧
    res.1.nodes[res.2.1]? = some e ∧
    res.1.length ≤ st.length + 1 ∧
    res.2.2 ≤ internBudget st.length := by
  rcases hint with ⟨hrb_wf, hrb_sz, hrb_in, hrb_out⟩
  have hht := rbMapWF_height_le_two_log2 hrb_wf
  rw [hrb_sz] at hht
  have hlu_wk := rbLookup_work_le st.index e.key
  unfold powIntern
  rcases hlu : rbLookup st.index e.key with ⟨lu, w1⟩
  have hw1_le : w1 ≤ rbHeight st.index + 1 := by rw [hlu] at hlu_wk; exact hlu_wk
  cases lu with
  | some u =>
    dsimp only
    have hlu1 : (rbLookup st.index e.key).1 = some u := by rw [hlu]
    rcases hrb_out e.key u hlu1 with ⟨hu_lt, hk_eq⟩
    have hu_wf := hwf u hu_lt
    have he_eq : st.nodes[u] = e := powEntryWF_eq_of_key_eq hu_wf he hk_eq
    have hget : st.nodes[u]? = some e := by rw [list_getElem?_eq_some hu_lt, he_eq]
    refine ⟨hwf, ⟨hrb_wf, hrb_sz, hrb_in, hrb_out⟩, powStoreExtends_refl st,
            hu_lt, hget, Nat.le_add_right _ _, ?_⟩
    unfold internBudget; omega
  | none =>
    dsimp only
    let newId := st.length
    rcases hins_eq : rbInsert st.index e.key newId with ⟨idx', w2⟩
    dsimp only
    let st' : PowStore := ⟨st.nodes ++ [e], idx'⟩
    have hins := rbInsert_spec hrb_wf e.key newId
    rw [hins_eq] at hins
    dsimp only at hins
    rcases hins with ⟨hrb_wf', hrb_sz', hrb_lu', hins_wk⟩
    rw [hrb_sz] at hins_wk
    have hlu1 : (rbLookup st.index e.key).1 = none := by rw [hlu]
    have hlen' : st'.length = st.length + 1 := by
      unfold PowStore.length; dsimp only [st']; rw [List.length_append, List.length_singleton]
    have hext : PowStoreExtends st st' := by
      refine ⟨by omega, fun u hu => ?_⟩
      dsimp only [st']
      rw [List.getElem?_append_left hu]
    have hget_new : st'.nodes[newId]? = some e := by
      dsimp only [st', newId, PowStore.length]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hwf' : PowStoreWF st' := by
      intro u hu
      have hu_lt : u < st.length + 1 := by rw [← hlen']; exact hu
      by_cases hold : u < st.length
      · have heq : st'.nodes[u] = st.nodes[u] := by
          have h1 := list_getElem?_eq_some hu
          have h2 := hext.2 u hold
          have h3 := list_getElem?_eq_some hold
          rw [h2, h3] at h1; exact Option.some.inj h1.symm
        rw [heq]
        exact powEntryWF_extends hext (Nat.le_of_lt hold) (hwf u hold)
      · have hueq : u = st.length := by omega
        have heq : st'.nodes[u] = e := by
          have h1 : st'.nodes[u]? = some st'.nodes[u] := list_getElem?_eq_some hu
          have h2 : st'.nodes[u]? = some e := by rw [hueq]; exact hget_new
          rw [h2] at h1; exact Option.some.inj h1.symm
        rw [heq]
        have hpe := powEntryWF_extends hext (Nat.le_refl _) he
        rw [← hueq] at hpe
        exact hpe
    have hint' : PowStoreInterned st' := by
      refine ⟨hrb_wf', ?_, ?_, ?_⟩
      · rw [hrb_sz', hlu1, hrb_sz, hlen']; rfl
      · intro u hu
        have hu_lt : u < st.length + 1 := by rw [← hlen']; exact hu
        by_cases hold : u < st.length
        · have heq : st'.nodes[u] = st.nodes[u] := by
            have h1 := list_getElem?_eq_some hu
            have h2 := hext.2 u hold
            have h3 := list_getElem?_eq_some hold
            rw [h2, h3] at h1; exact Option.some.inj h1.symm
          rw [heq, hrb_lu']
          have hne : st.nodes[u].key ≠ e.key := by
            intro hkeq
            have h1 := hrb_in u hold
            rw [hkeq, hlu1] at h1; cases h1
          rw [if_neg (by rw [beq_false_of_ne hne]; decide)]
          exact hrb_in u hold
        · have hueq : u = st.length := by omega
          have heq : st'.nodes[u] = e := by
            have h1 : st'.nodes[u]? = some st'.nodes[u] := list_getElem?_eq_some hu
            have h2 : st'.nodes[u]? = some e := by rw [hueq]; exact hget_new
            rw [h2] at h1; exact Option.some.inj h1.symm
          rw [heq, hrb_lu', if_pos (beq_self_eq_true _)]
          exact congrArg some hueq.symm
      · intro k u hlu_k
        rw [hrb_lu'] at hlu_k
        by_cases hkeq : k = e.key
        · subst hkeq; rw [if_pos (beq_self_eq_true _)] at hlu_k
          have hu_eq : u = newId := (Option.some.inj hlu_k).symm
          subst hu_eq
          have hnew_lt : newId < st'.length := by rw [hlen']; exact Nat.lt_succ_self _
          refine ⟨hnew_lt, ?_⟩
          have h1 : st'.nodes[newId]? = some st'.nodes[newId] := list_getElem?_eq_some hnew_lt
          rw [hget_new] at h1
          exact congrArg PowEntry.key (Option.some.inj h1.symm)
        · rw [if_neg (by rw [beq_false_of_ne hkeq]; decide)] at hlu_k
          rcases hrb_out k u hlu_k with ⟨hu_old, hk_old⟩
          have hu_new : u < st'.length := Nat.lt_of_lt_of_le hu_old hext.1
          refine ⟨hu_new, ?_⟩
          have h1 := list_getElem?_eq_some hu_new
          have h2 := hext.2 u hu_old
          have h3 := list_getElem?_eq_some hu_old
          rw [h2, h3] at h1
          have heq : st'.nodes[u] = st.nodes[u] := Option.some.inj h1.symm
          rw [heq]; exact hk_old
    refine ⟨hwf', hint', hext, by rw [hlen']; exact Nat.lt_succ_self _, hget_new,
            by change st'.length ≤ st.length + 1; omega, ?_⟩
    unfold internBudget; omega

/-! ============================================================================
    SECTION 3: Exact Sound `PowDetLC` Primitives in `O(H_pow · polylog)` RAM
               (`powLeaf`, `powRepeat`, `powConcat`, `powCharAt`, `powSplit`,
                `powLCPTopDown`, `powTrailingOnes`, `powStripTrailingOnes`,
                `powCompareToOne`, & Headline Theorem 1)
    ============================================================================ -/

/-! ### Part 3.1: `powLeaf`, `powRepeat` (Nested Power Merging!), & `powConcat` (Base Coalescing!) -/

def powLeaf (st : PowStore) (c : Nat) : PowStore × PowRope × Nat :=
  let (st', u, w) := powIntern st (.leaf c)
  (st', some u, w + 1)

theorem powLeaf_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st) (c : Nat) :
    let res := powLeaf st c
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧
    evalRope res.1 res.2.1 = [c] ∧
    ropeHeight res.1 res.2.1 = 0 ∧
    res.1.length ≤ st.length + 1 ∧
    res.2.2 ≤ internBudget st.length + 1 := by
  have hi := powIntern_spec hwf hint (.leaf c) trivial
  unfold powLeaf
  rcases h : powIntern st (.leaf c) with ⟨st', u, w⟩
  rw [h] at hi; dsimp only at hi ⊢
  rcases hi with ⟨hwf', hint', hext, hu, hget, hlen, hw⟩
  refine ⟨hwf', hint', hext, hu, evalEntry_leaf hget, ?_, hlen, by omega⟩
  unfold ropeHeight entryHeight; dsimp only; rw [hget]; rfl

/-- **Power-Compressed Repetition (`powRepeat`)**:
    Merges nested powers `pow (pow b e1) e2 = pow b (e1 * e2)` with **ZERO height growth (`ΔH = 0`)**
    on existing powers and `ΔH ≤ 1` overall, in `O(log |st|)` RAM — completely independent of `e`! -/
def powRepeat (st : PowStore) (r : PowRope) (e : Nat) : PowStore × PowRope × Nat :=
  match r with
  | none => (st, none, 1)
  | some u =>
    if e == 0 then (st, none, 1)
    else if e == 1 then (st, some u, 1)
    else
      match st.nodes[u]? with
      | some (.pow b e1 _ _ _) =>
        let e' := e1 * e
        let (st', id, w) := powIntern st (.pow b e' (e' * entryLen st b) (entryHeight st b + 1) (entryAllOne st b))
        (st', some id, w + 2)
      | _ =>
        let (st', id, w) := powIntern st (.pow u e (e * entryLen st u) (entryHeight st u + 1) (entryAllOne st u))
        (st', some id, w + 2)

theorem powRepeat_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (r : PowRope) (hr : RopeValid st r) (e : Nat) :
    let res := powRepeat st r e
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧
    evalRope res.1 res.2.1 = repeatList e (evalRope st r) ∧
    ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
    (match r with
     | none => ropeHeight res.1 res.2.1 = 0
     | some u => entryIsPow st u = true → ropeHeight res.1 res.2.1 ≤ ropeHeight st r) ∧
    res.1.length ≤ st.length + 1 ∧
    res.2.2 ≤ internBudget st.length + 2 := by
  cases r with
  | none =>
    unfold powRepeat; dsimp only
    refine ⟨hwf, hint, powStoreExtends_refl st, trivial, (repeatList_nil e).symm,
            Nat.zero_le _, rfl, Nat.le_add_right _ _, by unfold internBudget; omega⟩
  | some u =>
    by_cases he0 : e = 0
    · subst he0
      have hpr0 : powRepeat st (some u) 0 = (st, none, 1) := rfl
      rw [hpr0]; dsimp only
      refine ⟨hwf, hint, powStoreExtends_refl st, trivial, rfl,
              Nat.zero_le _, fun _ => Nat.zero_le _, Nat.le_add_right _ _, by unfold internBudget; omega⟩
    · by_cases he1 : e = 1
      · subst he1
        have hpr1 : powRepeat st (some u) 1 = (st, some u, 1) := rfl
        rw [hpr1]; dsimp only
        refine ⟨hwf, hint, powStoreExtends_refl st, hr, (repeatList_one _).symm,
                Nat.le_succ _, fun _ => Nat.le_refl _, Nat.le_add_right _ _, by unfold internBudget; omega⟩
      · have he2 : 2 ≤ e := by omega
        have hbf0 : (e == 0) = false := nat_beq_false he0
        have hbf1 : (e == 1) = false := nat_beq_false he1
        have hgetu : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hr
        have hnd := hwf u hr
        unfold powRepeat; dsimp only
        rw [if_neg (by rw [hbf0]; decide), if_neg (by rw [hbf1]; decide), hgetu]
        cases hnode : st.nodes[u] with
        | pow b e1 len1 ht1 ao1 =>
          rw [hnode] at hnd hgetu; dsimp only
          rcases hnd with ⟨hb_lt, he1_2, hb_np, _, hht1, _⟩
          have hb_st : b < st.length := Nat.lt_trans hb_lt hr
          have he'_2 : 2 ≤ e1 * e := by
            have hm : 2 * 2 ≤ e1 * e := Nat.mul_le_mul he1_2 he2
            omega
          let entry := PowEntry.pow b (e1 * e) ((e1 * e) * entryLen st b) (entryHeight st b + 1) (entryAllOne st b)
          have hewf : PowEntryWF st st.length entry :=
            ⟨hb_st, he'_2, hb_np, rfl, rfl, rfl⟩
          have hi := powIntern_spec hwf hint entry hewf
          rcases h : powIntern st entry with ⟨st', id, w⟩
          rw [h] at hi; dsimp only at hi ⊢
          rcases hi with ⟨hwf', hint', hext, hid, hget_id, hlen', hw⟩
          have hev_id : evalEntry st' id = repeatList e (evalEntry st u) := by
            rw [evalEntry_pow hwf' hid hget_id, evalEntry_extends hwf hext hb_st,
                evalEntry_pow hwf hr hgetu, repeatList_mul]
          have hht_id : entryHeight st' id = entryHeight st u := by
            unfold entryHeight; rw [hget_id, hgetu]; dsimp only [PowEntry.ht]; exact hht1.symm
          refine ⟨hwf', hint', hext, hid, hev_id, ?_, fun _ => ?_, hlen', by omega⟩
          · change entryHeight st' id ≤ entryHeight st u + 1; omega
          · change entryHeight st' id ≤ entryHeight st u; omega
        | leaf c =>
          rw [hnode] at hgetu; dsimp only
          have hu_np : entryIsPow st u = false := by unfold entryIsPow; rw [hgetu]; rfl
          let entry := PowEntry.pow u e (e * entryLen st u) (entryHeight st u + 1) (entryAllOne st u)
          have hewf : PowEntryWF st st.length entry := ⟨hr, he2, hu_np, rfl, rfl, rfl⟩
          have hi := powIntern_spec hwf hint entry hewf
          rcases h : powIntern st entry with ⟨st', id, w⟩
          rw [h] at hi; dsimp only at hi ⊢
          rcases hi with ⟨hwf', hint', hext, hid, hget_id, hlen', hw⟩
          have hev_id : evalEntry st' id = repeatList e (evalEntry st u) := by
            rw [evalEntry_pow hwf' hid hget_id, evalEntry_extends hwf hext hr]
          have hht_id : entryHeight st' id = entryHeight st u + 1 := by
            unfold entryHeight; rw [hget_id]; rfl
          refine ⟨hwf', hint', hext, hid, hev_id, ?_, (fun htr => by rw [hu_np] at htr; cases htr), hlen', by omega⟩
          change entryHeight st' id ≤ entryHeight st u + 1; omega
        | cat l r len1 ht1 ao1 =>
          rw [hnode] at hgetu; dsimp only
          have hu_np : entryIsPow st u = false := by unfold entryIsPow; rw [hgetu]; rfl
          let entry := PowEntry.pow u e (e * entryLen st u) (entryHeight st u + 1) (entryAllOne st u)
          have hewf : PowEntryWF st st.length entry := ⟨hr, he2, hu_np, rfl, rfl, rfl⟩
          have hi := powIntern_spec hwf hint entry hewf
          rcases h : powIntern st entry with ⟨st', id, w⟩
          rw [h] at hi; dsimp only at hi ⊢
          rcases hi with ⟨hwf', hint', hext, hid, hget_id, hlen', hw⟩
          have hev_id : evalEntry st' id = repeatList e (evalEntry st u) := by
            rw [evalEntry_pow hwf' hid hget_id, evalEntry_extends hwf hext hr]
          have hht_id : entryHeight st' id = entryHeight st u + 1 := by
            unfold entryHeight; rw [hget_id]; rfl
          refine ⟨hwf', hint', hext, hid, hev_id, ?_, (fun htr => by rw [hu_np] at htr; cases htr), hlen', by omega⟩
          change entryHeight st' id ≤ entryHeight st u + 1; omega

/-- Canonical `(primitive_base, exponent)` view of any node `u` in `st` (`O(1)` RAM). -/
def powUnwrap (st : PowStore) (u : Nat) : Nat × Nat :=
  match st.nodes[u]? with
  | some (.pow b e _ _ _) => (b, e)
  | _ => (u, 1)

theorem powUnwrap_spec {st : PowStore} (hwf : PowStoreWF st) {u : Nat} (hu : u < st.length) :
    let (b, e) := powUnwrap st u
    b < st.length ∧ 1 ≤ e ∧ entryIsPow st b = false ∧
    evalEntry st u = repeatList e (evalEntry st b) ∧
    entryHeight st b ≤ entryHeight st u ∧
    (entryIsPow st u = true → entryHeight st b + 1 = entryHeight st u) := by
  have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  have hnd := hwf u hu
  unfold powUnwrap; rw [hget]
  cases hnode : st.nodes[u] with
  | pow b e len ht ao =>
    rw [hnode] at hnd hget
    rcases hnd with ⟨hb_lt, he2, hb_np, _, hht, _⟩
    dsimp only
    refine ⟨Nat.lt_trans hb_lt hu, by omega, hb_np, evalEntry_pow hwf hu hget, ?_, ?_⟩
    · have hhu : entryHeight st u = ht := by unfold entryHeight; rw [hget]; rfl
      rw [hhu, hht]; omega
    · intro _; unfold entryHeight; rw [hget]; dsimp only [PowEntry.ht]; exact hht.symm
  | leaf c =>
    rw [hnode] at hget; dsimp only
    have hnp : entryIsPow st u = false := by unfold entryIsPow; rw [hget]; rfl
    exact ⟨hu, Nat.le_refl 1, hnp, (repeatList_one _).symm, Nat.le_refl _, fun h => by rw [hnp] at h; cases h⟩
  | cat l r len ht ao =>
    rw [hnode] at hget; dsimp only
    have hnp : entryIsPow st u = false := by unfold entryIsPow; rw [hget]; rfl
    exact ⟨hu, Nat.le_refl 1, hnp, (repeatList_one _).symm, Nat.le_refl _, fun h => by rw [hnp] at h; cases h⟩

/-- **Power-Coalescing Concatenation (`powConcat`)**:
    Coalesces adjacent identical bases `pow b e1 ++ pow b e2 = pow b (e1 + e2)` (including
    `b ++ b = pow b 2`, `b ++ pow b e = pow b (e + 1)`, `pow b e ++ b = pow b (e + 1)`)
    in `O(log |st|)` RAM! -/
def powConcat (st : PowStore) (r1 r2 : PowRope) : PowStore × PowRope × Nat :=
  match r1, r2 with
  | none, r2 => (st, r2, 1)
  | r1, none => (st, r1, 1)
  | some u1, some u2 =>
    let (b1, e1) := powUnwrap st u1
    let (b2, e2) := powUnwrap st u2
    if b1 == b2 then
      let e' := e1 + e2
      let (st', id, w) := powIntern st (.pow b1 e' (e' * entryLen st b1) (entryHeight st b1 + 1) (entryAllOne st b1))
      (st', some id, w + 3)
    else
      let (st', id, w) := powIntern st
        (.cat u1 u2 (entryLen st u1 + entryLen st u2)
          (max (entryHeight st u1) (entryHeight st u2) + 1)
          (entryAllOne st u1 && entryAllOne st u2))
      (st', some id, w + 3)

theorem powConcat_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (r1 r2 : PowRope) (h1 : RopeValid st r1) (h2 : RopeValid st r2) :
    let res := powConcat st r1 r2
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧
    evalRope res.1 res.2.1 = evalRope st r1 ++ evalRope st r2 ∧
    ropeHeight res.1 res.2.1 ≤ max (ropeHeight st r1) (ropeHeight st r2) + 1 ∧
    res.1.length ≤ st.length + 1 ∧
    res.2.2 ≤ internBudget st.length + 3 := by
  cases r1 with
  | none =>
    have hpc : powConcat st none r2 = (st, r2, 1) := by cases r2 <;> rfl
    rw [hpc]; dsimp only
    refine ⟨hwf, hint, powStoreExtends_refl st, h2, (List.nil_append _).symm, by omega,
            Nat.le_add_right _ _, by unfold internBudget; omega⟩
  | some u1 =>
    cases r2 with
    | none =>
      have hpc : powConcat st (some u1) none = (st, some u1, 1) := rfl
      rw [hpc]; dsimp only
      refine ⟨hwf, hint, powStoreExtends_refl st, h1, (List.append_nil _).symm, by omega,
              Nat.le_add_right _ _, by unfold internBudget; omega⟩
    | some u2 =>
      have hu1 := powUnwrap_spec hwf h1
      have hu2 := powUnwrap_spec hwf h2
      have hpc_eq : powConcat st (some u1) (some u2) =
          let (b1, e1) := powUnwrap st u1
          let (b2, e2) := powUnwrap st u2
          if b1 == b2 then
            let e' := e1 + e2
            let (st', id, w) := powIntern st (.pow b1 e' (e' * entryLen st b1) (entryHeight st b1 + 1) (entryAllOne st b1))
            (st', some id, w + 3)
          else
            let (st', id, w) := powIntern st
              (.cat u1 u2 (entryLen st u1 + entryLen st u2)
                (max (entryHeight st u1) (entryHeight st u2) + 1)
                (entryAllOne st u1 && entryAllOne st u2))
            (st', some id, w + 3) := rfl
      rw [hpc_eq]
      rcases h1u : powUnwrap st u1 with ⟨b1, e1⟩
      rcases h2u : powUnwrap st u2 with ⟨b2, e2⟩
      rw [h1u] at hu1; rw [h2u] at hu2; dsimp only at hu1 hu2 ⊢
      rcases hu1 with ⟨hb1_lt, he1_pos, hb1_np, hev1, hht1, _⟩
      rcases hu2 with ⟨hb2_lt, he2_pos, hb2_np, hev2, hht2, _⟩
      by_cases hbeq : b1 = b2
      · subst hbeq
        rw [if_pos (nat_beq_true rfl)]; dsimp only
        let entry := PowEntry.pow b1 (e1 + e2) ((e1 + e2) * entryLen st b1) (entryHeight st b1 + 1) (entryAllOne st b1)
        have hewf : PowEntryWF st st.length entry := ⟨hb1_lt, by omega, hb1_np, rfl, rfl, rfl⟩
        have hi := powIntern_spec hwf hint entry hewf
        rcases h : powIntern st entry with ⟨st', id, w⟩
        rw [h] at hi; dsimp only at hi ⊢
        rcases hi with ⟨hwf', hint', hext, hid, hget_id, hlen', hw⟩
        have hev : evalEntry st' id = evalEntry st u1 ++ evalEntry st u2 := by
          rw [evalEntry_pow hwf' hid hget_id, evalEntry_extends hwf hext hb1_lt, repeatList_add, ← hev1, ← hev2]
        have hht_id : entryHeight st' id = entryHeight st b1 + 1 := by
          unfold entryHeight; rw [hget_id]; rfl
        refine ⟨hwf', hint', hext, hid, hev, ?_, hlen', by omega⟩
        change entryHeight st' id ≤ max (entryHeight st u1) (entryHeight st u2) + 1; omega
      · rw [if_neg (nat_beq_ne hbeq)]; dsimp only
        let entry := PowEntry.cat u1 u2 (entryLen st u1 + entryLen st u2)
          (max (entryHeight st u1) (entryHeight st u2) + 1)
          (entryAllOne st u1 && entryAllOne st u2)
        have hewf : PowEntryWF st st.length entry := ⟨h1, h2, rfl, rfl, rfl⟩
        have hi := powIntern_spec hwf hint entry hewf
        rcases h : powIntern st entry with ⟨st', id, w⟩
        rw [h] at hi; dsimp only at hi ⊢
        rcases hi with ⟨hwf', hint', hext, hid, hget_id, hlen', hw⟩
        have hev : evalEntry st' id = evalEntry st u1 ++ evalEntry st u2 := by
          rw [evalEntry_cat hwf' hid hget_id, evalEntry_extends hwf hext h1, evalEntry_extends hwf hext h2]
        have hht_id : entryHeight st' id = max (entryHeight st u1) (entryHeight st u2) + 1 := by
          unfold entryHeight; rw [hget_id]; rfl
        refine ⟨hwf', hint', hext, hid, hev, ?_, hlen', by omega⟩
        change entryHeight st' id ≤ max (entryHeight st u1) (entryHeight st u2) + 1; omega

/-! ### Part 3.2: Zero-Allocation `O(H_pow)` Random Access (`powCharAt`) -/

def powCharAtFuel : Nat → PowStore → Nat → Nat → Option Nat × Nat
  | 0, _, _, _ => (none, 1)
  | f + 1, st, u, idx =>
    match st.nodes[u]? with
    | some (.leaf c) => (if idx == 0 then some c else none, 1)
    | some (.cat l r _ _ _) =>
      let ll := entryLen st l
      if idx < ll then
        let (res, w) := powCharAtFuel f st l idx
        (res, w + 1)
      else
        let (res, w) := powCharAtFuel f st r (idx - ll)
        (res, w + 1)
    | some (.pow b e _ _ _) =>
      let lb := entryLen st b
      if idx < e * lb then
        let (res, w) := powCharAtFuel f st b (idx % lb)
        (res, w + 1)
      else (none, 1)
    | none => (none, 1)

def powCharAt (st : PowStore) (r : PowRope) (idx : Nat) : Option Nat × Nat :=
  match r with
  | none => (none, 1)
  | some u => powCharAtFuel (entryHeight st u + 1) st u idx

private theorem powCharAtFuel_succ (f : Nat) (st : PowStore) (u idx : Nat) :
    powCharAtFuel (f + 1) st u idx =
      match st.nodes[u]? with
      | some (.leaf c) => (if idx == 0 then some c else none, 1)
      | some (.cat l r _ _ _) =>
        let ll := entryLen st l
        if idx < ll then let (res, w) := powCharAtFuel f st l idx; (res, w + 1)
        else let (res, w) := powCharAtFuel f st r (idx - ll); (res, w + 1)
      | some (.pow b e _ _ _) =>
        let lb := entryLen st b
        if idx < e * lb then let (res, w) := powCharAtFuel f st b (idx % lb); (res, w + 1)
        else (none, 1)
      | none => (none, 1) := rfl

theorem powCharAtFuel_spec : ∀ (f : Nat) (st : PowStore) (u idx : Nat),
    PowStoreWF st → u < st.length → entryHeight st u < f →
    (powCharAtFuel f st u idx).1 = (evalEntry st u)[idx]? ∧
    (powCharAtFuel f st u idx).2 ≤ entryHeight st u + 1 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; omega
  | succ f' ih =>
    intro st u idx hwf hu hht
    have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
    have hnd := hwf u hu
    rw [powCharAtFuel_succ, hget]
    cases hnode : st.nodes[u] with
    | leaf c =>
      rw [hnode] at hget
      rw [evalEntry_leaf hget]; dsimp only
      constructor
      · cases idx with
        | zero => rfl
        | succ _ => rfl
      · exact Nat.le_add_left 1 _
    | cat l r len ht ao =>
      rw [hnode] at hnd hget
      rcases hnd with ⟨hl_lt, hr_lt, _, hht_u, _⟩
      have hl_st : l < st.length := Nat.lt_trans hl_lt hu
      have hr_st : r < st.length := Nat.lt_trans hr_lt hu
      have hhu : entryHeight st u = max (entryHeight st l) (entryHeight st r) + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hll : entryLen st l = (evalEntry st l).length := entryLen_eq_evalEntry_length hwf hl_st
      rw [evalEntry_cat hwf hu hget]; dsimp only
      by_cases hlt : idx < entryLen st l
      · rw [if_pos hlt]
        have hrec := ih st l idx hwf hl_st (by omega)
        rcases hq : powCharAtFuel f' st l idx with ⟨res, w⟩
        rw [hq] at hrec; dsimp only at hrec ⊢
        refine ⟨?_, by omega⟩
        rw [hrec.1, List.getElem?_append_left (by omega)]
      · rw [if_neg hlt]
        have hrec := ih st r (idx - entryLen st l) hwf hr_st (by omega)
        rcases hq : powCharAtFuel f' st r (idx - entryLen st l) with ⟨res, w⟩
        rw [hq] at hrec; dsimp only at hrec ⊢
        refine ⟨?_, by omega⟩
        rw [hrec.1, List.getElem?_append_right (by omega), hll]
    | pow b e len ht ao =>
      rw [hnode] at hnd hget
      rcases hnd with ⟨hb_lt, _, _, _, hht_u, _⟩
      have hb_st : b < st.length := Nat.lt_trans hb_lt hu
      have hhu : entryHeight st u = entryHeight st b + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hlb : entryLen st b = (evalEntry st b).length := entryLen_eq_evalEntry_length hwf hb_st
      have hlb_pos : 0 < (evalEntry st b).length := by rw [← hlb]; exact entryLen_pos hwf hb_st
      rw [evalEntry_pow hwf hu hget]; dsimp only
      by_cases hlt : idx < e * entryLen st b
      · rw [if_pos hlt]
        have hrec := ih st b (idx % entryLen st b) hwf hb_st (by omega)
        rcases hq : powCharAtFuel f' st b (idx % entryLen st b) with ⟨res, w⟩
        rw [hq] at hrec; dsimp only at hrec ⊢
        refine ⟨?_, by omega⟩
        rw [hrec.1, hlb, repeatList_getElem?_mod e (evalEntry st b) idx hlb_pos (by rw [← hlb]; exact hlt)]
      · rw [if_neg hlt]; dsimp only
        refine ⟨?_, by omega⟩
        have hlen_rep : (repeatList e (evalEntry st b)).length ≤ idx := by
          rw [repeatList_length, ← hlb]; omega
        exact (List.getElem?_eq_none hlen_rep).symm

theorem powCharAt_spec {st : PowStore} (hwf : PowStoreWF st) (r : PowRope) (hr : RopeValid st r) (idx : Nat) :
    (powCharAt st r idx).1 = (evalRope st r)[idx]? ∧
    (powCharAt st r idx).2 ≤ ropeHeight st r + 1 := by
  cases r with
  | none => exact ⟨rfl, Nat.le_refl 1⟩
  | some u => exact powCharAtFuel_spec (entryHeight st u + 1) st u idx hwf hr (Nat.lt_succ_self _)

/-! ### Part 3.3: `powSplit` (Division/Remainder Power Splitting in `O(H_pow · log |st|)`!) -/

/-- Work budget per level of `powSplit`. -/
def splitWorkBudget (S H : Nat) : Nat :=
  (H + 1) * (4 * internBudget (S + 4 * H + 2) + 18)

/-- Internal fuel-indexed split for `0 < idx < entryLen st u`, splitting `.pow b e` via
    `q = idx / len(b)` and `rem = idx % len(b)` into `pow b q ++ prefix(b, rem)` and
    `suffix(b, rem) ++ pow b (e - q - 1)`! -/
def powSplitNodeFuel : Nat → PowStore → Nat → Nat → PowStore × PowRope × PowRope × Nat
  | 0, st, u, _ => (st, none, some u, 1)
  | f + 1, st, u, idx =>
    match st.nodes[u]? with
    | some (.cat l r _ _ _) =>
      let ll := entryLen st l
      if idx == ll then (st, some l, some r, 3)
      else if idx < ll then
        let (st1, lp, ls, w1) := powSplitNodeFuel f st l idx
        let (st2, suff, w2) := powConcat st1 ls (some r)
        (st2, lp, suff, w1 + w2 + 4)
      else
        let (st1, rp, rs, w1) := powSplitNodeFuel f st r (idx - ll)
        let (st2, pref, w2) := powConcat st1 (some l) rp
        (st2, pref, rs, w1 + w2 + 4)
    | some (.pow b e _ _ _) =>
      let lb := entryLen st b
      let q := idx / lb
      let rem := idx % lb
      if rem == 0 then
        let (st1, pref, w1) := powRepeat st (some b) q
        let (st2, suff, w2) := powRepeat st1 (some b) (e - q)
        (st2, pref, suff, w1 + w2 + 4)
      else
        let (st1, lp, w1) := powRepeat st (some b) q
        let (st2, rp, w2) := powRepeat st1 (some b) (e - q - 1)
        let (st3, bp, bs, w3) := powSplitNodeFuel f st2 b rem
        let (st4, pref, w4) := powConcat st3 lp bp
        let (st5, suff, w5) := powConcat st4 bs rp
        (st5, pref, suff, w1 + w2 + w3 + w4 + w5 + 6)
    | _ => (st, none, some u, 1)

def powSplit (st : PowStore) (r : PowRope) (idx : Nat) : PowStore × PowRope × PowRope × Nat :=
  match r with
  | none => (st, none, none, 1)
  | some u =>
    if idx == 0 then (st, none, some u, 2)
    else if entryLen st u ≤ idx then (st, some u, none, 2)
    else powSplitNodeFuel (entryHeight st u + 1) st u idx

private theorem powSplitNodeFuel_succ (f : Nat) (st : PowStore) (u idx : Nat) :
    powSplitNodeFuel (f + 1) st u idx =
      match st.nodes[u]? with
      | some (.cat l r _ _ _) =>
        let ll := entryLen st l
        if idx == ll then (st, some l, some r, 3)
        else if idx < ll then
          let (st1, lp, ls, w1) := powSplitNodeFuel f st l idx
          let (st2, suff, w2) := powConcat st1 ls (some r)
          (st2, lp, suff, w1 + w2 + 4)
        else
          let (st1, rp, rs, w1) := powSplitNodeFuel f st r (idx - ll)
          let (st2, pref, w2) := powConcat st1 (some l) rp
          (st2, pref, rs, w1 + w2 + 4)
      | some (.pow b e _ _ _) =>
        let lb := entryLen st b
        let q := idx / lb
        let rem := idx % lb
        if rem == 0 then
          let (st1, pref, w1) := powRepeat st (some b) q
          let (st2, suff, w2) := powRepeat st1 (some b) (e - q)
          (st2, pref, suff, w1 + w2 + 4)
        else
          let (st1, lp, w1) := powRepeat st (some b) q
          let (st2, rp, w2) := powRepeat st1 (some b) (e - q - 1)
          let (st3, bp, bs, w3) := powSplitNodeFuel f st2 b rem
          let (st4, pref, w4) := powConcat st3 lp bp
          let (st5, suff, w5) := powConcat st4 bs rp
          (st5, pref, suff, w1 + w2 + w3 + w4 + w5 + 6)
      | _ => (st, none, some u, 1) := rfl

theorem powSplitNodeFuel_spec : ∀ (f : Nat) (st : PowStore) (u idx : Nat),
    PowStoreWF st → PowStoreInterned st → u < st.length →
    entryHeight st u < f → 0 < idx → idx < entryLen st u →
    let res := powSplitNodeFuel f st u idx
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧ RopeValid res.1 res.2.2.1 ∧
    evalRope res.1 res.2.1 = (evalEntry st u).take idx ∧
    evalRope res.1 res.2.2.1 = (evalEntry st u).drop idx ∧
    ropeHeight res.1 res.2.1 ≤ entryHeight st u + 1 ∧
    ropeHeight res.1 res.2.2.1 ≤ entryHeight st u + 1 ∧
    res.1.length ≤ st.length + 4 * entryHeight st u + 2 ∧
    res.2.2.2 ≤ splitWorkBudget st.length (entryHeight st u) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h _ _; exact False.elim (by omega)
  | succ f' ih =>
    intro st u idx hwf hint hu hht hidx_pos hidx_lt
    have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
    have hnd := hwf u hu
    rw [powSplitNodeFuel_succ, hget]
    cases hnode : st.nodes[u] with
    | leaf c =>
      rw [hnode] at hget
      have hlen1 : entryLen st u = 1 := by unfold entryLen; rw [hget]; rfl
      exact False.elim (by omega)
    | cat l r len ht ao =>
      rw [hnode] at hnd hget
      rcases hnd with ⟨hl_lt, hr_lt, hlen_u, hht_u, _⟩
      have hl_st : l < st.length := Nat.lt_trans hl_lt hu
      have hr_st : r < st.length := Nat.lt_trans hr_lt hu
      have hhu : entryHeight st u = max (entryHeight st l) (entryHeight st r) + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hlu : entryLen st u = entryLen st l + entryLen st r := by
        unfold entryLen; rw [hget]; exact hlen_u
      have hll : entryLen st l = (evalEntry st l).length := entryLen_eq_evalEntry_length hwf hl_st
      have hev_u : evalEntry st u = evalEntry st l ++ evalEntry st r := evalEntry_cat hwf hu hget
      dsimp only
      by_cases heq : idx = entryLen st l
      · rw [if_pos (nat_beq_true heq)]; dsimp only
        refine ⟨hwf, hint, powStoreExtends_refl st, hl_st, hr_st, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · rw [hev_u, heq, hll, List.take_left]; rfl
        · rw [hev_u, heq, hll, List.drop_left]; rfl
        · change entryHeight st l ≤ entryHeight st u + 1; omega
        · change entryHeight st r ≤ entryHeight st u + 1; omega
        · unfold splitWorkBudget
          have h1 : 1 * 18 ≤ (entryHeight st u + 1) * (4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
      · rw [if_neg (nat_beq_ne heq)]
        by_cases hlt : idx < entryLen st l
        · rw [if_pos hlt]
          have hrec := ih st l idx hwf hint hl_st (by omega) hidx_pos hlt
          rcases h1 : powSplitNodeFuel f' st l idx with ⟨st1, lp, ls, w1⟩
          rw [h1] at hrec; dsimp only at hrec
          rcases hrec with ⟨hwf1, hint1, hext1, hlp1, hls1, hev_lp, hev_ls, hht_lp, hht_ls, hlen1, hw1⟩
          have hr1 : RopeValid st1 (some r) := ropeValid_extends hext1 hr_st
          have hcat := powConcat_spec hwf1 hint1 ls (some r) hls1 hr1
          rcases h2 : powConcat st1 ls (some r) with ⟨st2, suff, w2⟩
          rw [h2] at hcat; dsimp only at hcat ⊢
          rcases hcat with ⟨hwf2, hint2, hext2, hsuff2, hev_suff, hht_suff, hlen2, hw2⟩
          have hext12 := powStoreExtends_trans hext1 hext2
          refine ⟨hwf2, hint2, hext12, ropeValid_extends hext2 hlp1, hsuff2, ?_, ?_, ?_, ?_, by omega, ?_⟩
          · rw [evalRope_extends hwf1 hext2 hlp1, hev_lp, hev_u, List.take_append_of_le_length (by omega)]
          · rw [hev_suff, hev_ls, hev_u, List.drop_append_of_le_length (by omega)]
            change (evalEntry st l).drop idx ++ evalEntry st1 r = (evalEntry st l).drop idx ++ evalEntry st r
            rw [evalEntry_extends hwf hext1 hr_st]
          · rw [ropeHeight_extends hext2 hlp1]; omega
          · change ropeHeight st2 suff ≤ max (ropeHeight st1 ls) (entryHeight st1 r) + 1 at hht_suff
            rw [entryHeight_extends hext1 hr_st] at hht_suff
            omega
          · unfold splitWorkBudget at hw1 ⊢
            have hm1 : internBudget (st.length + 4 * entryHeight st l + 2) ≤
                       internBudget (st.length + 4 * entryHeight st u + 2) :=
              internBudget_mono (by omega)
            have hm2 : internBudget st1.length ≤ internBudget (st.length + 4 * entryHeight st u + 2) :=
              internBudget_mono (by omega)
            let B := 4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18
            have hw1_le : w1 ≤ entryHeight st u * B := by
              have hle1 := Nat.mul_le_mul (by omega : entryHeight st l + 1 ≤ entryHeight st u)
                (by dsimp only [B]; omega : 4 * internBudget (st.length + 4 * entryHeight st l + 2) + 18 ≤ B)
              exact Nat.le_trans hw1 hle1
            have hw2_le : w2 + 4 ≤ B := by dsimp only [B]; omega
            have hadd : w1 + w2 + 4 ≤ (entryHeight st u + 1) * B := by
              rw [Nat.succ_mul]; omega
            exact hadd
        · rw [if_neg hlt]
          have hrec := ih st r (idx - entryLen st l) hwf hint hr_st (by omega) (by omega) (by omega)
          rcases h1 : powSplitNodeFuel f' st r (idx - entryLen st l) with ⟨st1, rp, rs, w1⟩
          rw [h1] at hrec; dsimp only at hrec
          rcases hrec with ⟨hwf1, hint1, hext1, hrp1, hrs1, hev_rp, hev_rs, hht_rp, hht_rs, hlen1, hw1⟩
          have hl1 : RopeValid st1 (some l) := ropeValid_extends hext1 (r := some l) hl_st
          have hcat := powConcat_spec hwf1 hint1 (some l) rp hl1 hrp1
          rcases h2 : powConcat st1 (some l) rp with ⟨st2, pref, w2⟩
          rw [h2] at hcat; dsimp only at hcat ⊢
          rcases hcat with ⟨hwf2, hint2, hext2, hpref2, hev_pref, hht_pref, hlen2, hw2⟩
          have hext12 := powStoreExtends_trans hext1 hext2
          refine ⟨hwf2, hint2, hext12, hpref2, ropeValid_extends hext2 hrs1, ?_, ?_, ?_, ?_, by omega, ?_⟩
          · have htk_l : (evalEntry st l).take idx = evalEntry st l := List.take_of_length_le (by omega)
            rw [hev_pref, hev_rp, hev_u, List.take_append, htk_l, hll]
            change evalEntry st1 l ++ (evalEntry st r).take (idx - (evalEntry st l).length) =
              evalEntry st l ++ (evalEntry st r).take (idx - (evalEntry st l).length)
            rw [evalEntry_extends hwf hext1 hl_st]
          · have hdr_l : (evalEntry st l).drop idx = [] := List.drop_of_length_le (by omega)
            rw [evalRope_extends hwf1 hext2 hrs1, hev_rs, hev_u, List.drop_append, hdr_l, List.nil_append, hll]
          · change ropeHeight st2 pref ≤ max (entryHeight st1 l) (ropeHeight st1 rp) + 1 at hht_pref
            rw [entryHeight_extends hext1 hl_st] at hht_pref
            omega
          · rw [ropeHeight_extends hext2 hrs1]; omega
          · unfold splitWorkBudget at hw1 ⊢
            have hm1 : internBudget (st.length + 4 * entryHeight st r + 2) ≤
                       internBudget (st.length + 4 * entryHeight st u + 2) :=
              internBudget_mono (by omega)
            have hm2 : internBudget st1.length ≤ internBudget (st.length + 4 * entryHeight st u + 2) :=
              internBudget_mono (by omega)
            let B := 4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18
            have hw1_le : w1 ≤ entryHeight st u * B := by
              have hle1 := Nat.mul_le_mul (by omega : entryHeight st r + 1 ≤ entryHeight st u)
                (by dsimp only [B]; omega : 4 * internBudget (st.length + 4 * entryHeight st r + 2) + 18 ≤ B)
              exact Nat.le_trans hw1 hle1
            have hw2_le : w2 + 4 ≤ B := by dsimp only [B]; omega
            have hadd : w1 + w2 + 4 ≤ (entryHeight st u + 1) * B := by
              rw [Nat.succ_mul]; omega
            exact hadd
    | pow b e len ht ao =>
      rw [hnode] at hnd hget
      rcases hnd with ⟨hb_lt, he2, _, hlen_u, hht_u, _⟩
      have hb_st : b < st.length := Nat.lt_trans hb_lt hu
      have hhu : entryHeight st u = entryHeight st b + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hlu : entryLen st u = e * entryLen st b := by
        unfold entryLen; rw [hget]; exact hlen_u
      have hlb : entryLen st b = (evalEntry st b).length := entryLen_eq_evalEntry_length hwf hb_st
      have hlb_pos : 0 < entryLen st b := entryLen_pos hwf hb_st
      have hev_u : evalEntry st u = repeatList e (evalEntry st b) := evalEntry_pow hwf hu hget
      let lb := entryLen st b
      let q := idx / lb
      let rem := idx % lb
      have hlu_lb : entryLen st u = e * lb := hlu
      have hdiv : q * lb + rem = idx := by dsimp only [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx lb
      have hq_lt_e : q < e := by
        by_cases hge : e ≤ q
        · have hm := Nat.mul_le_mul_right lb hge; omega
        · omega
      dsimp only
      by_cases hrem0 : rem = 0
      · rw [if_pos (nat_beq_true hrem0)]
        have hidx_eq : idx = q * (evalEntry st b).length := by rw [← hlb]; change idx = q * lb; omega
        have hr1 := powRepeat_spec hwf hint (some b) hb_st q
        rcases h1 : powRepeat st (some b) q with ⟨st1, pref, w1⟩
        rw [h1] at hr1; dsimp only at hr1
        rcases hr1 with ⟨hwf1, hint1, hext1, hpref1, hev_pref, hht_pref, _, hlen1, hw1⟩
        have hb1 : RopeValid st1 (some b) := ropeValid_extends hext1 (r := some b) hb_st
        have hr2 := powRepeat_spec hwf1 hint1 (some b) hb1 (e - q)
        rcases h2 : powRepeat st1 (some b) (e - q) with ⟨st2, suff, w2⟩
        rw [h2] at hr2; dsimp only at hr2 ⊢
        rcases hr2 with ⟨hwf2, hint2, hext2, hsuff2, hev_suff, hht_suff, _, hlen2, hw2⟩
        have hext12 := powStoreExtends_trans hext1 hext2
        refine ⟨hwf2, hint2, hext12, ropeValid_extends hext2 hpref1, hsuff2, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · rw [evalRope_extends hwf1 hext2 hpref1, hev_pref, hev_u, hidx_eq,
              repeatList_take_exact_mul e q _ (by omega)]; rfl
        · rw [hev_suff, hev_u, hidx_eq, repeatList_drop_exact_mul e q _ (by omega)]
          change repeatList (e - q) (evalEntry st1 b) = repeatList (e - q) (evalEntry st b)
          rw [evalEntry_extends hwf hext1 hb_st]
        · rw [ropeHeight_extends hext2 hpref1]
          change ropeHeight st1 pref ≤ entryHeight st b + 1 at hht_pref
          omega
        · change ropeHeight st2 suff ≤ entryHeight st1 b + 1 at hht_suff
          rw [entryHeight_extends hext1 hb_st] at hht_suff
          omega
        · unfold splitWorkBudget
          have hm1 : internBudget st.length ≤ internBudget (st.length + 4 * entryHeight st u + 2) :=
            internBudget_mono (by omega)
          have hm2 : internBudget st1.length ≤ internBudget (st.length + 4 * entryHeight st u + 2) :=
            internBudget_mono (by omega)
          let B := 4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18
          have hle1 : 1 * B ≤ (entryHeight st u + 1) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.one_mul] at hle1
          have hw_le : w1 + w2 + 4 ≤ B := by dsimp only [B]; omega
          exact Nat.le_trans hw_le hle1
      · rw [if_neg (nat_beq_ne hrem0)]
        have hrem_pos : 0 < rem := by omega
        have hrem_lt : rem < lb := Nat.mod_lt idx hlb_pos
        have hr1 := powRepeat_spec hwf hint (some b) hb_st q
        rcases h1 : powRepeat st (some b) q with ⟨st1, lp, w1⟩
        rw [h1] at hr1; dsimp only at hr1
        rcases hr1 with ⟨hwf1, hint1, hext1, hlp1, hev_lp, hht_lp, _, hlen1, hw1⟩
        have hb1 : b < st1.length := ropeValid_extends hext1 (r := some b) hb_st
        have hr2 := powRepeat_spec hwf1 hint1 (some b) hb1 (e - q - 1)
        rcases h2 : powRepeat st1 (some b) (e - q - 1) with ⟨st2, rp, w2⟩
        rw [h2] at hr2; dsimp only at hr2
        rcases hr2 with ⟨hwf2, hint2, hext2, hrp2, hev_rp, hht_rp, _, hlen2, hw2⟩
        have hext02 := powStoreExtends_trans hext1 hext2
        have hb2 : b < st2.length := ropeValid_extends hext02 (r := some b) hb_st
        have hhb2 : entryHeight st2 b = entryHeight st b := entryHeight_extends hext02 hb_st
        have hlb2 : entryLen st2 b = entryLen st b := entryLen_extends hext02 hb_st
        have hrec := ih st2 b rem hwf2 hint2 hb2 (by omega) hrem_pos (by omega)
        rcases h3 : powSplitNodeFuel f' st2 b rem with ⟨st3, bp, bs, w3⟩
        rw [h3] at hrec; dsimp only at hrec
        rcases hrec with ⟨hwf3, hint3, hext3, hbp3, hbs3, hev_bp, hev_bs, hht_bp, hht_bs, hlen3, hw3⟩
        have hlp3 : RopeValid st3 lp := ropeValid_extends (powStoreExtends_trans hext2 hext3) hlp1
        have hcat1 := powConcat_spec hwf3 hint3 lp bp hlp3 hbp3
        rcases h4 : powConcat st3 lp bp with ⟨st4, pref, w4⟩
        rw [h4] at hcat1; dsimp only at hcat1
        rcases hcat1 with ⟨hwf4, hint4, hext4, hpref4, hev_pref, hht_pref, hlen4, hw4⟩
        have hbs4 : RopeValid st4 bs := ropeValid_extends hext4 hbs3
        have hrp4 : RopeValid st4 rp := ropeValid_extends (powStoreExtends_trans hext3 hext4) hrp2
        have hcat2 := powConcat_spec hwf4 hint4 bs rp hbs4 hrp4
        rcases h5 : powConcat st4 bs rp with ⟨st5, suff, w5⟩
        rw [h5] at hcat2; dsimp only at hcat2 ⊢
        rcases hcat2 with ⟨hwf5, hint5, hext5, hsuff5, hev_suff, hht_suff, hlen5, hw5⟩
        have hext05 : PowStoreExtends st st5 :=
          powStoreExtends_trans hext02 (powStoreExtends_trans hext3 (powStoreExtends_trans hext4 hext5))
        refine ⟨hwf5, hint5, hext05, ropeValid_extends hext5 hpref4, hsuff5, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · rw [evalRope_extends hwf4 hext5 hpref4, hev_pref,
              evalRope_extends hwf1 (powStoreExtends_trans hext2 hext3) hlp1, hev_lp,
              hev_bp, evalEntry_extends hwf hext02 hb_st, hev_u]
          have htk := repeatList_take_div_mod e (evalEntry st b) idx (by rw [← hlb]; exact hlb_pos) (by rw [← hlb]; omega)
          rw [htk, ← hlb]; rfl
        · rw [hev_suff, evalRope_extends hwf3 hext4 hbs3, hev_bs,
              evalRope_extends hwf2 (powStoreExtends_trans hext3 hext4) hrp2, hev_rp,
              evalEntry_extends hwf hext02 hb_st, hev_u]
          change (evalEntry st b).drop rem ++ repeatList (e - q - 1) (evalEntry st1 b) = _
          rw [evalEntry_extends hwf hext1 hb_st]
          have hdr := repeatList_drop_div_mod e (evalEntry st b) idx (by rw [← hlb]; exact hlb_pos) (by rw [← hlb]; omega)
          rw [hdr, ← hlb]
        · rw [ropeHeight_extends hext5 hpref4]
          rw [ropeHeight_extends (powStoreExtends_trans hext2 hext3) hlp1] at hht_pref
          change ropeHeight st1 lp ≤ entryHeight st b + 1 at hht_lp
          omega
        · rw [ropeHeight_extends hext4 hbs3, ropeHeight_extends (powStoreExtends_trans hext3 hext4) hrp2] at hht_suff
          change ropeHeight st2 rp ≤ entryHeight st1 b + 1 at hht_rp
          rw [entryHeight_extends hext1 hb_st] at hht_rp
          omega
        · unfold splitWorkBudget at hw3 ⊢
          let Smax := st.length + 4 * entryHeight st u + 2
          have hm1 : internBudget st.length ≤ internBudget Smax := internBudget_mono (by dsimp only [Smax]; omega)
          have hm2 : internBudget st1.length ≤ internBudget Smax := internBudget_mono (by dsimp only [Smax]; omega)
          have hm3 : internBudget (st2.length + 4 * entryHeight st2 b + 2) ≤ internBudget Smax :=
            internBudget_mono (by dsimp only [Smax]; omega)
          have hm4 : internBudget st3.length ≤ internBudget Smax := internBudget_mono (by dsimp only [Smax]; omega)
          have hm5 : internBudget st4.length ≤ internBudget Smax := internBudget_mono (by dsimp only [Smax]; omega)
          let B := 4 * internBudget Smax + 18
          have hw3_le : w3 ≤ entryHeight st u * B := by
            have hle := Nat.mul_le_mul (by omega : entryHeight st2 b + 1 ≤ entryHeight st u)
              (by dsimp only [B]; omega : 4 * internBudget (st2.length + 4 * entryHeight st2 b + 2) + 18 ≤ B)
            exact Nat.le_trans hw3 hle
          have hw_rest : w1 + w2 + w4 + w5 + 6 ≤ B := by dsimp only [B]; omega
          have hadd : w1 + w2 + w3 + w4 + w5 + 6 ≤ (entryHeight st u + 1) * B := by
            rw [Nat.succ_mul]; omega
          exact hadd

theorem powSplit_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (r : PowRope) (hr : RopeValid st r) (idx : Nat) :
    let res := powSplit st r idx
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧ RopeValid res.1 res.2.2.1 ∧
    evalRope res.1 res.2.1 = (evalRope st r).take idx ∧
    evalRope res.1 res.2.2.1 = (evalRope st r).drop idx ∧
    ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
    ropeHeight res.1 res.2.2.1 ≤ ropeHeight st r + 1 ∧
    res.1.length ≤ st.length + 4 * ropeHeight st r + 2 ∧
    res.2.2.2 ≤ splitWorkBudget st.length (ropeHeight st r) := by
  cases r with
  | none =>
    have hsp0 : powSplit st none idx = (st, none, none, 1) := rfl
    rw [hsp0]; dsimp only
    refine ⟨hwf, hint, powStoreExtends_refl st, trivial, trivial,
            (List.take_nil).symm, (List.drop_nil).symm,
            Nat.zero_le _, Nat.zero_le _, by omega, ?_⟩
    change 1 ≤ splitWorkBudget st.length 0
    unfold splitWorkBudget; omega
  | some u =>
    have hsp_u : powSplit st (some u) idx =
        if idx == 0 then (st, none, some u, 2)
        else if entryLen st u ≤ idx then (st, some u, none, 2)
        else powSplitNodeFuel (entryHeight st u + 1) st u idx := rfl
    rw [hsp_u]
    by_cases h0 : idx = 0
    · subst h0; rw [if_pos (by decide)]; dsimp only
      refine ⟨hwf, hint, powStoreExtends_refl st, trivial, hr, rfl, rfl,
              Nat.zero_le _, Nat.le_succ _, by omega, ?_⟩
      change 2 ≤ splitWorkBudget st.length (entryHeight st u)
      unfold splitWorkBudget
      have h1 : 1 * 18 ≤ (entryHeight st u + 1) * (4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · rw [if_neg (nat_beq_ne h0)]
      by_cases hge : entryLen st u ≤ idx
      · rw [if_pos hge]; dsimp only
        have hlen := entryLen_eq_evalEntry_length hwf hr
        have hle_ev : (evalRope st (some u)).length ≤ idx := by
          change (evalEntry st u).length ≤ idx; omega
        refine ⟨hwf, hint, powStoreExtends_refl st, hr, trivial,
                (List.take_of_length_le hle_ev).symm,
                (List.drop_of_length_le hle_ev).symm,
                Nat.le_succ _, Nat.zero_le _, by omega, ?_⟩
        change 2 ≤ splitWorkBudget st.length (entryHeight st u)
        unfold splitWorkBudget
        have h1 : 1 * 18 ≤ (entryHeight st u + 1) * (4 * internBudget (st.length + 4 * entryHeight st u + 2) + 18) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · rw [if_neg hge]
        exact powSplitNodeFuel_spec (entryHeight st u + 1) st u idx hwf hint hr
          (Nat.lt_succ_self _) (by omega) (by omega)

/-! ### Part 3.4: Zero-Allocation Top-Down Synchronized `O(H_pow)` LCP (`powLCPTopDown`) -/

def evalStack (st : PowStore) : List (Nat × Nat) → List Nat
  | [] => []
  | (u, c) :: tl => repeatList c (evalEntry st u) ++ evalStack st tl

def StackValid (st : PowStore) : List (Nat × Nat) → Prop
  | [] => True
  | (u, c) :: tl => u < st.length ∧ 1 ≤ c ∧ StackValid st tl

/-- Expand/unwrap one copy of the top node of a stack in `O(1)` RAM. -/
def expandTopPow (st : PowStore) (u c : Nat) (tl : List (Nat × Nat)) : List (Nat × Nat) :=
  match st.nodes[u]? with
  | some (.pow b e _ _ _) => (b, e * c) :: tl
  | some (.cat l r _ _ _) =>
    (l, 1) :: (r, 1) :: (if 1 < c then (u, c - 1) :: tl else tl)
  | _ => (u, c) :: tl

theorem expandTopPow_spec {st : PowStore} (hwf : PowStoreWF st) {u c : Nat} {tl : List (Nat × Nat)}
    (hu : u < st.length) (hc : 1 ≤ c) (htl : StackValid st tl) :
    StackValid st (expandTopPow st u c tl) ∧
    evalStack st (expandTopPow st u c tl) = evalStack st ((u, c) :: tl) := by
  have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  have hnd := hwf u hu
  unfold expandTopPow; rw [hget]
  cases hnode : st.nodes[u] with
  | leaf a => exact ⟨⟨hu, hc, htl⟩, rfl⟩
  | pow b e len ht ao =>
    rw [hnode] at hnd hget
    rcases hnd with ⟨hb_lt, he2, _⟩
    have hmul_pos : 1 ≤ e * c := by
      have hm : 2 * 1 ≤ e * c := Nat.mul_le_mul he2 hc; omega
    refine ⟨⟨Nat.lt_trans hb_lt hu, hmul_pos, htl⟩, ?_⟩
    simp only [evalStack, evalEntry_pow hwf hu hget, repeatList_mul]
  | cat l r len ht ao =>
    rw [hnode] at hnd hget
    rcases hnd with ⟨hl_lt, hr_lt, _⟩
    have hl_st := Nat.lt_trans hl_lt hu
    have hr_st := Nat.lt_trans hr_lt hu
    by_cases hc1 : 1 < c
    · rw [if_pos hc1]
      refine ⟨⟨hl_st, Nat.le_refl 1, hr_st, Nat.le_refl 1, hu, by omega, htl⟩, ?_⟩
      simp only [evalStack, repeatList_one, evalEntry_cat hwf hu hget]
      have hce : c = 1 + (c - 1) := by omega
      have hrep : repeatList c (evalEntry st l ++ evalEntry st r) =
          (evalEntry st l ++ evalEntry st r) ++ repeatList (c - 1) (evalEntry st l ++ evalEntry st r) := by
        calc repeatList c (evalEntry st l ++ evalEntry st r)
            = repeatList (1 + (c - 1)) (evalEntry st l ++ evalEntry st r) := congrArg (fun k => repeatList k _) hce
          _ = (evalEntry st l ++ evalEntry st r) ++ repeatList (c - 1) (evalEntry st l ++ evalEntry st r) := by
              rw [repeatList_add, repeatList_one]
      rw [hrep]; simp only [List.append_assoc]
    · rw [if_neg hc1]
      have hce : c = 1 := by omega
      subst hce
      refine ⟨⟨hl_st, Nat.le_refl 1, hr_st, Nat.le_refl 1, htl⟩, ?_⟩
      simp only [evalStack, repeatList_one, evalEntry_cat hwf hu hget, List.append_assoc]

/-- Single non-recursive dispatch step for `powLCPTopDownFuel`:
    - Identical node IDs (`u == v`): skips `m := min c1 c2` full copies in **`O(1)`**!
    - Same-base powers (`u = pow b e1`, `v = pow b e2`): skips `min (e1 * c1) (e2 * c2)` copies
      of `b` in **`O(1)`**!
    - Expand-longer-first (`entryLen st u` vs `entryLen st v`): preserves perfect alignment
      on `powSplit` prefixes and aligned `PowDetLC` trees with **ZERO store mutations**! -/
def powLCPStep (st : PowStore) (u c1 : Nat) (t1 : List (Nat × Nat))
    (v c2 : Nat) (t2 : List (Nat × Nat)) (acc work : Nat) : PowLCPStepResult :=
  if u == v then
    let m := min c1 c2
    let s1' := if m < c1 then (u, c1 - m) :: t1 else t1
    let s2' := if m < c2 then (v, c2 - m) :: t2 else t2
    .cont s1' s2' (acc + m * entryLen st u) (work + 2)
  else
    let fallback :=
      let lu := entryLen st u
      let lv := entryLen st v
      if lv < lu then .cont (expandTopPow st u c1 t1) ((v, c2) :: t2) acc (work + 2)
      else if lu < lv then .cont ((u, c1) :: t1) (expandTopPow st v c2 t2) acc (work + 2)
      else .cont (expandTopPow st u c1 t1) (expandTopPow st v c2 t2) acc (work + 4)
    match st.nodes[u]? with
    | some (.leaf a) =>
      match st.nodes[v]? with
      | some (.leaf b) =>
        if a == b then
          let m := min c1 c2
          let s1' := if m < c1 then (u, c1 - m) :: t1 else t1
          let s2' := if m < c2 then (v, c2 - m) :: t2 else t2
          .cont s1' s2' (acc + m) (work + 2)
        else .done acc (work + 2)
      | _ => fallback
    | some (.pow b1 e1 _ _ _) =>
      match st.nodes[v]? with
      | some (.pow b2 e2 _ _ _) =>
        if b1 == b2 then
          let ec1 := e1 * c1
          let ec2 := e2 * c2
          let m := min ec1 ec2
          let s1' := if m < ec1 then (b1, ec1 - m) :: t1 else t1
          let s2' := if m < ec2 then (b2, ec2 - m) :: t2 else t2
          .cont s1' s2' (acc + m * entryLen st b1) (work + 3)
        else fallback
      | _ => fallback
    | _ => fallback

/-- **Zero-Allocation Top-Down Synchronized `PowDetLC` LCP Engine (`powLCPTopDownFuel`)**. -/
def powLCPTopDownFuel : Nat → PowStore → List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Option (Nat × Nat)
  | _, _, [], _, acc, work => some (acc, work + 1)
  | _, _, _, [], acc, work => some (acc, work + 1)
  | 0, _, _ :: _, _ :: _, _, _ => none
  | f + 1, st, (u, c1) :: t1, (v, c2) :: t2, acc, work =>
    match powLCPStep st u c1 t1 v c2 t2 acc work with
    | .done a w => some (a, w)
    | .cont s1' s2' a w => powLCPTopDownFuel f st s1' s2' a w

def powLCPTopDownWithBudget (budget : Nat) (st : PowStore) (r1 r2 : PowRope) : Option (Nat × Nat) :=
  match r1, r2 with
  | none, _ => some (0, 1)
  | _, none => some (0, 1)
  | some u1, some u2 => powLCPTopDownFuel budget st [(u1, 1)] [(u2, 1)] 0 0

def powLCPTopDown (st : PowStore) (r1 r2 : PowRope) : Option (Nat × Nat) :=
  let H := max (ropeHeight st r1) (ropeHeight st r2)
  powLCPTopDownWithBudget (16 * (H + 1) + 8) st r1 r2

private theorem powLCPTopDownFuel_nil_left (f : Nat) (st : PowStore) (s2 : List (Nat × Nat)) (acc work : Nat) :
    powLCPTopDownFuel f st [] s2 acc work = some (acc, work + 1) := by
  cases f <;> cases s2 <;> rfl

private theorem powLCPTopDownFuel_nil_right (f : Nat) (st : PowStore) (s1 : List (Nat × Nat)) (acc work : Nat) :
    powLCPTopDownFuel f st s1 [] acc work = some (acc, work + 1) := by
  cases f <;> cases s1 <;> rfl

private theorem powLCPTopDownFuel_succ (f : Nat) (st : PowStore) (u c1 v c2 : Nat)
    (t1 t2 : List (Nat × Nat)) (acc work : Nat) :
    powLCPTopDownFuel (f + 1) st ((u, c1) :: t1) ((v, c2) :: t2) acc work =
      match powLCPStep st u c1 t1 v c2 t2 acc work with
      | .done a w => some (a, w)
      | .cont s1' s2' a w => powLCPTopDownFuel f st s1' s2' a w := rfl

private theorem powLCP_step_eq (f : Nat) (st : PowStore) (u c1 c2 : Nat)
    (t1 t2 : List (Nat × Nat)) (acc work : Nat) :
    powLCPTopDownFuel (f + 1) st ((u, c1) :: t1) ((u, c2) :: t2) acc work =
      let m := min c1 c2
      powLCPTopDownFuel f st (if m < c1 then (u, c1 - m) :: t1 else t1)
        (if m < c2 then (u, c2 - m) :: t2 else t2) (acc + m * entryLen st u) (work + 2) := by
  rw [powLCPTopDownFuel_succ]; unfold powLCPStep; rw [if_pos (nat_beq_true rfl)]

private theorem powLCP_step_samePow (f : Nat) (st : PowStore) {u v b e1 e2 l1 h1 l2 h2 : Nat} {a1 a2 : Bool}
    (hne : u ≠ v) (hu : st.nodes[u]? = some (.pow b e1 l1 h1 a1)) (hv : st.nodes[v]? = some (.pow b e2 l2 h2 a2))
    (c1 c2 : Nat) (t1 t2 : List (Nat × Nat)) (acc work : Nat) :
    powLCPTopDownFuel (f + 1) st ((u, c1) :: t1) ((v, c2) :: t2) acc work =
      let ec1 := e1 * c1; let ec2 := e2 * c2; let m := min ec1 ec2
      powLCPTopDownFuel f st (if m < ec1 then (b, ec1 - m) :: t1 else t1)
        (if m < ec2 then (b, ec2 - m) :: t2 else t2) (acc + m * entryLen st b) (work + 3) := by
  rw [powLCPTopDownFuel_succ]; unfold powLCPStep
  rw [if_neg (nat_beq_ne hne), hu, hv]; dsimp only; rw [if_pos (nat_beq_true rfl)]

/-- Helper: skipping `m = min c1 c2` copies of identical node `u` preserves `acc + listLCPNat`. -/
private theorem lcp_skip_same_node {st : PowStore} (hwf : PowStoreWF st)
    {u c1 c2 : Nat} {t1 t2 : List (Nat × Nat)}
    (hu : u < st.length) (ht1 : StackValid st t1) (ht2 : StackValid st t2) :
    let m := min c1 c2
    let s1' := if m < c1 then (u, c1 - m) :: t1 else t1
    let s2' := if m < c2 then (u, c2 - m) :: t2 else t2
    StackValid st s1' ∧ StackValid st s2' ∧
    m * entryLen st u + listLCPNat (evalStack st s1') (evalStack st s2') =
      listLCPNat (evalStack st ((u, c1) :: t1)) (evalStack st ((u, c2) :: t2)) := by
  let m := min c1 c2
  let s1' := if m < c1 then (u, c1 - m) :: t1 else t1
  let s2' := if m < c2 then (u, c2 - m) :: t2 else t2
  have hv1 : StackValid st s1' := by
    dsimp only [s1']; by_cases h : m < c1
    · rw [if_pos h]; exact ⟨hu, by omega, ht1⟩
    · rw [if_neg h]; exact ht1
  have hv2 : StackValid st s2' := by
    dsimp only [s2']; by_cases h : m < c2
    · rw [if_pos h]; exact ⟨hu, by omega, ht2⟩
    · rw [if_neg h]; exact ht2
  have hev1 : evalStack st s1' = repeatList (c1 - m) (evalEntry st u) ++ evalStack st t1 := by
    dsimp only [s1']; by_cases h : m < c1
    · rw [if_pos h]; rfl
    · rw [if_neg h, show c1 - m = 0 by omega]; rfl
  have hev2 : evalStack st s2' = repeatList (c2 - m) (evalEntry st u) ++ evalStack st t2 := by
    dsimp only [s2']; by_cases h : m < c2
    · rw [if_pos h]; rfl
    · rw [if_neg h, show c2 - m = 0 by omega]; rfl
  refine ⟨hv1, hv2, ?_⟩
  rw [hev1, hev2, entryLen_eq_evalEntry_length hwf hu]
  exact (listLCPNat_repeatList_min (evalEntry st u) c1 c2 (evalStack st t1) (evalStack st t2)).symm

/-- **Unconditional Exact Soundness of `powLCPTopDownFuel`**:
    For EVERY well-formed `PowStore` and ANY valid stacks `s1, s2`, whenever `powLCPTopDownFuel`
    terminates with `some (lcp, w)`, `lcp` is **EXACTLY** `acc + listLCPNat (evalStack st s1) (evalStack st s2)`
    and `w ≤ work + 4 * fuel + 2` with **ZERO store mutations**! -/
theorem powLCPTopDownFuel_sound : ∀ (fuel : Nat) (st : PowStore)
    (s1 s2 : List (Nat × Nat)) (acc work lcp w : Nat),
    PowStoreWF st → StackValid st s1 → StackValid st s2 →
    powLCPTopDownFuel fuel st s1 s2 acc work = some (lcp, w) →
    lcp = acc + listLCPNat (evalStack st s1) (evalStack st s2) ∧
    w ≤ work + 4 * fuel + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st s1 s2 acc work lcp w _ _ _ h
    cases s1 with
    | nil =>
      rw [powLCPTopDownFuel_nil_left] at h; cases h
      exact ⟨by rw [evalStack, listLCPNat_nil_left, Nat.add_zero], by omega⟩
    | cons p1 t1 =>
      cases s2 with
      | nil =>
        rw [powLCPTopDownFuel_nil_right] at h; cases h
        exact ⟨by rw [evalStack, listLCPNat_nil_right, Nat.add_zero], by omega⟩
      | cons p2 t2 => cases h
  | succ f ih =>
    intro st s1 s2 acc work lcp w hwf hv1 hv2 h
    cases s1 with
    | nil =>
      rw [powLCPTopDownFuel_nil_left] at h; cases h
      exact ⟨by rw [evalStack, listLCPNat_nil_left, Nat.add_zero], by omega⟩
    | cons p1 t1 =>
      cases s2 with
      | nil =>
        rw [powLCPTopDownFuel_nil_right] at h; cases h
        exact ⟨by rw [evalStack, listLCPNat_nil_right, Nat.add_zero], by omega⟩
      | cons p2 t2 =>
        rcases p1 with ⟨u, c1⟩
        rcases p2 with ⟨v, c2⟩
        rcases hv1 with ⟨hu, hc1, ht1⟩
        rcases hv2 with ⟨hv, hc2, ht2⟩
        rw [powLCPTopDownFuel_succ] at h
        unfold powLCPStep at h
        by_cases huv : u = v
        · subst huv
          rw [if_pos (nat_beq_true rfl)] at h; dsimp only at h
          have hsk := lcp_skip_same_node hwf (c1 := c1) (c2 := c2) hu ht1 ht2
          rcases hsk with ⟨hv1', hv2', hlcp_eq⟩
          have hrec := ih st _ _ _ _ lcp w hwf hv1' hv2' h
          exact ⟨by rw [hrec.1, Nat.add_assoc, hlcp_eq], by omega⟩
        · rw [if_neg (nat_beq_ne huv)] at h
          have hgetu : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
          have hgetv : st.nodes[v]? = some st.nodes[v] := list_getElem?_eq_some hv
          rw [hgetu, hgetv] at h
          have hbranch : ∀ (hrun :
              (match (if entryLen st v < entryLen st u then PowLCPStepResult.cont (expandTopPow st u c1 t1) ((v, c2) :: t2) acc (work + 2)
                else if entryLen st u < entryLen st v then PowLCPStepResult.cont ((u, c1) :: t1) (expandTopPow st v c2 t2) acc (work + 2)
                else PowLCPStepResult.cont (expandTopPow st u c1 t1) (expandTopPow st v c2 t2) acc (work + 4)) with
                | .done a w0 => some (a, w0)
                | .cont s1' s2' a w0 => powLCPTopDownFuel f st s1' s2' a w0) = some (lcp, w)),
              lcp = acc + listLCPNat (evalStack st ((u, c1) :: t1)) (evalStack st ((v, c2) :: t2)) ∧
              w ≤ work + 4 * (f + 1) + 2 := by
            intro hrun
            have hex1 := expandTopPow_spec hwf hu hc1 ht1
            have hex2 := expandTopPow_spec hwf hv hc2 ht2
            by_cases hgt : entryLen st v < entryLen st u
            · rw [if_pos hgt] at hrun; dsimp only at hrun
              have hrec := ih st _ ((v, c2) :: t2) acc (work + 2) lcp w hwf hex1.1 ⟨hv, hc2, ht2⟩ hrun
              exact ⟨by rw [hrec.1, hex1.2], by omega⟩
            · rw [if_neg hgt] at hrun
              by_cases hlt : entryLen st u < entryLen st v
              · rw [if_pos hlt] at hrun; dsimp only at hrun
                have hrec := ih st ((u, c1) :: t1) _ acc (work + 2) lcp w hwf ⟨hu, hc1, ht1⟩ hex2.1 hrun
                exact ⟨by rw [hrec.1, hex2.2], by omega⟩
              · rw [if_neg hlt] at hrun; dsimp only at hrun
                have hrec := ih st _ _ acc (work + 4) lcp w hwf hex1.1 hex2.1 hrun
                exact ⟨by rw [hrec.1, hex1.2, hex2.2], by omega⟩
          cases hnu : st.nodes[u] with
          | leaf a =>
            cases hnv : st.nodes[v] with
            | leaf b =>
              rw [hnu] at hgetu h; rw [hnv] at hgetv h
              dsimp only at h
              by_cases hab : a = b
              · subst hab
                rw [if_pos (nat_beq_true rfl)] at h; dsimp only at h
                have hev_u := evalEntry_leaf hgetu
                have hev_v := evalEntry_leaf hgetv
                have hsk1 : StackValid st (if min c1 c2 < c1 then (u, c1 - min c1 c2) :: t1 else t1) := by
                  by_cases hm : min c1 c2 < c1
                  · rw [if_pos hm]; exact ⟨hu, by omega, ht1⟩
                  · rw [if_neg hm]; exact ht1
                have hsk2 : StackValid st (if min c1 c2 < c2 then (v, c2 - min c1 c2) :: t2 else t2) := by
                  by_cases hm : min c1 c2 < c2
                  · rw [if_pos hm]; exact ⟨hv, by omega, ht2⟩
                  · rw [if_neg hm]; exact ht2
                have hrec := ih st _ _ _ _ lcp w hwf hsk1 hsk2 h
                have he1 : evalStack st (if min c1 c2 < c1 then (u, c1 - min c1 c2) :: t1 else t1) =
                    repeatList (c1 - min c1 c2) [a] ++ evalStack st t1 := by
                  by_cases hm : min c1 c2 < c1
                  · rw [if_pos hm]; simp only [evalStack, hev_u]
                  · rw [if_neg hm, show c1 - min c1 c2 = 0 by omega]; rfl
                have he2 : evalStack st (if min c1 c2 < c2 then (v, c2 - min c1 c2) :: t2 else t2) =
                    repeatList (c2 - min c1 c2) [a] ++ evalStack st t2 := by
                  by_cases hm : min c1 c2 < c2
                  · rw [if_pos hm]; simp only [evalStack, hev_v]
                  · rw [if_neg hm, show c2 - min c1 c2 = 0 by omega]; rfl
                refine ⟨?_, by omega⟩
                rw [hrec.1, Nat.add_assoc, he1, he2]
                simp only [evalStack, hev_u, hev_v]
                have hm := listLCPNat_repeatList_min [a] c1 c2 (evalStack st t1) (evalStack st t2)
                simp only [List.length_singleton, Nat.mul_one] at hm
                rw [hm]
              · rw [if_neg (nat_beq_ne hab)] at h; dsimp only at h
                cases h
                refine ⟨?_, by omega⟩
                have hev_u := evalEntry_leaf hgetu
                have hev_v := evalEntry_leaf hgetv
                have h1 : ∃ xs, evalStack st ((u, c1) :: t1) = a :: xs := by
                  cases hc1_eq : c1 with
                  | zero => exact False.elim (by omega)
                  | succ k => exact ⟨repeatList k [a] ++ evalStack st t1, by simp [evalStack, hev_u, repeatList]⟩
                have h2 : ∃ ys, evalStack st ((v, c2) :: t2) = b :: ys := by
                  cases hc2_eq : c2 with
                  | zero => exact False.elim (by omega)
                  | succ k => exact ⟨repeatList k [b] ++ evalStack st t2, by simp [evalStack, hev_v, repeatList]⟩
                rcases h1 with ⟨xs, hxs⟩; rcases h2 with ⟨ys, hys⟩
                rw [hxs, hys, listLCPNat_eq_zero_of_head_ne hab, Nat.add_zero]
            | cat _ _ _ _ _ => rw [hnu, hnv] at h; dsimp only at h; exact hbranch h
            | pow _ _ _ _ _ => rw [hnu, hnv] at h; dsimp only at h; exact hbranch h
          | cat _ _ _ _ _ => rw [hnu] at h; dsimp only at h; exact hbranch h
          | pow b1 e1 len1 ht1_n ao1 =>
            cases hnv : st.nodes[v] with
            | pow b2 e2 len2 ht2_n ao2 =>
              rw [hnu] at hgetu h; rw [hnv] at hgetv h
              dsimp only at h
              by_cases hbeq : b1 = b2
              · subst hbeq
                rw [if_pos (nat_beq_true rfl)] at h; dsimp only at h
                have hnd1 := hwf u hu; rw [hnu] at hnd1
                have hnd2 := hwf v hv; rw [hnv] at hnd2
                have hb1_st : b1 < st.length := Nat.lt_trans hnd1.1 hu
                have hsk := lcp_skip_same_node hwf hb1_st (c1 := e1 * c1) (c2 := e2 * c2) ht1 ht2
                rcases hsk with ⟨hv1', hv2', hlcp_eq⟩
                have hrec := ih st _ _ _ _ lcp w hwf hv1' hv2' h
                refine ⟨?_, by omega⟩
                rw [hrec.1, Nat.add_assoc, hlcp_eq]
                simp only [evalStack, evalEntry_pow hwf hu hgetu, evalEntry_pow hwf hv hgetv, repeatList_mul]
              · rw [if_neg (nat_beq_ne hbeq)] at h
                exact hbranch h
            | leaf _ => rw [hnu, hnv] at h; dsimp only at h; exact hbranch h
            | cat _ _ _ _ _ => rw [hnu, hnv] at h; dsimp only at h; exact hbranch h

theorem powLCPTopDown_uncond_sound {st : PowStore} (hwf : PowStoreWF st)
    (budget : Nat) (r1 r2 : PowRope) (h1 : RopeValid st r1) (h2 : RopeValid st r2)
    {lcp w : Nat} (h : powLCPTopDownWithBudget budget st r1 r2 = some (lcp, w)) :
    lcp = listLCPNat (evalRope st r1) (evalRope st r2) ∧ w ≤ 4 * budget + 2 := by
  unfold powLCPTopDownWithBudget at h
  cases r1 with
  | none =>
    cases r2 <;> (cases h; exact ⟨(listLCPNat_nil_left _).symm, by omega⟩)
  | some u1 =>
    cases r2 with
    | none =>
      cases h; exact ⟨(listLCPNat_nil_right _).symm, by omega⟩
    | some u2 =>
      have hs := powLCPTopDownFuel_sound budget st [(u1, 1)] [(u2, 1)] 0 0 lcp w hwf
        ⟨h1, Nat.le_refl 1, trivial⟩ ⟨h2, Nat.le_refl 1, trivial⟩ h
      simp only [evalStack, repeatList_one, List.append_nil, Nat.zero_add] at hs
      exact hs

/-- **Exact `O(1)` Power-Block Skipping Theorem (`powLCPTopDown_sameBase_O_1`)**:
    Comparing ANY two powers `pow b e1` and `pow b e2` of the same base `b` (even for
    `e1 = 2^{2^k}` and `e2 = 2^{2^k} - 1`!) computes exact `LCP = min e1 e2 * entryLen st b`
    in at most **`4` RAM steps (`O(1)`)** and **`0` store allocations**! -/
theorem powLCPTopDown_sameBase_O_1 {st : PowStore} (hwf : PowStoreWF st)
    {u1 u2 b e1 e2 len1 ht1 len2 ht2 : Nat} {ao1 ao2 : Bool}
    (hu1 : u1 < st.length) (hu2 : u2 < st.length)
    (h1 : st.nodes[u1]? = some (.pow b e1 len1 ht1 ao1))
    (h2 : st.nodes[u2]? = some (.pow b e2 len2 ht2 ao2)) :
    ∃ w, powLCPTopDown st (some u1) (some u2) = some (min e1 e2 * entryLen st b, w) ∧
      min e1 e2 * entryLen st b = listLCPNat (evalEntry st u1) (evalEntry st u2) ∧
      w ≤ 4 := by
  have hnd1 := hwf u1 hu1
  have hnd2 := hwf u2 hu2
  have heq1 : st.nodes[u1] = .pow b e1 len1 ht1 ao1 := by
    have hq := list_getElem?_eq_some hu1; rw [h1] at hq; exact Option.some.inj hq.symm
  have heq2 : st.nodes[u2] = .pow b e2 len2 ht2 ao2 := by
    have hq := list_getElem?_eq_some hu2; rw [h2] at hq; exact Option.some.inj hq.symm
  rw [heq1] at hnd1; rw [heq2] at hnd2
  have hb_st : b < st.length := Nat.lt_trans hnd1.1 hu1
  have hlen1 : entryLen st u1 = e1 * entryLen st b := by unfold entryLen; rw [h1]; exact hnd1.2.2.2.1
  have hlen2 : entryLen st u2 = e2 * entryLen st b := by unfold entryLen; rw [h2]; exact hnd2.2.2.2.1
  unfold powLCPTopDown powLCPTopDownWithBudget
  dsimp only
  let bud := 16 * (max (ropeHeight st (some u1)) (ropeHeight st (some u2)) + 1) + 8
  have hbud : bud = (bud - 2) + 2 := by dsimp only [bud]; omega
  change ∃ w, powLCPTopDownFuel bud st [(u1, 1)] [(u2, 1)] 0 0 = some (min e1 e2 * entryLen st b, w) ∧ _
  rw [hbud]
  by_cases huv : u1 = u2
  · subst huv
    have he12 : e1 = e2 := by rw [h1] at h2; cases h2; rfl
    subst he12
    rw [powLCP_step_eq]; dsimp only
    rw [show min 1 1 = 1 from rfl, if_neg (by omega),
        powLCPTopDownFuel_nil_left, Nat.zero_add, Nat.one_mul, hlen1, Nat.min_self]
    refine ⟨3, rfl, ?_, by omega⟩
    rw [listLCPNat_self, ← entryLen_eq_evalEntry_length hwf hu1, hlen1]
  · rw [powLCP_step_samePow _ st huv h1 h2]; dsimp only
    rw [Nat.mul_one, Nat.mul_one, Nat.zero_add]
    have hlcp_eq : min e1 e2 * entryLen st b = listLCPNat (evalEntry st u1) (evalEntry st u2) := by
      rw [evalEntry_pow hwf hu1 h1, evalEntry_pow hwf hu2 h2, entryLen_eq_evalEntry_length hwf hb_st]
      have h1' : repeatList e1 (evalEntry st b) = repeatList e1 (evalEntry st b) ++ [] := (List.append_nil _).symm
      have h2' : repeatList e2 (evalEntry st b) = repeatList e2 (evalEntry st b) ++ [] := (List.append_nil _).symm
      rw [h1', h2', listLCPNat_repeatList_min]
      by_cases hle : e1 ≤ e2
      · rw [show e1 - min e1 e2 = 0 by omega, repeatList_zero, List.nil_append, listLCPNat_nil_left, Nat.add_zero]
      · rw [show e2 - min e1 e2 = 0 by omega, repeatList_zero, List.nil_append, listLCPNat_nil_right, Nat.add_zero]
    by_cases hlt1 : min e1 e2 < e1
    · rw [if_pos hlt1, if_neg (by omega), powLCPTopDownFuel_nil_right]
      exact ⟨4, rfl, hlcp_eq, by omega⟩
    · rw [if_neg hlt1, powLCPTopDownFuel_nil_left]
      exact ⟨4, rfl, hlcp_eq, by omega⟩

/-- **Exact `O(H_pow)` Split-Prefix LCP Theorem (`powLCPTopDown_splitPrefix_O_H`)**:
    For ANY canonical rope `r` of height `H = ropeHeight st r` and ANY `idx ≤ ropeLen st r`,
    if `(st', pref, _, _) = powSplit st r idx`, then `powLCPTopDown st' r pref` ALWAYS terminates
    with exact `some (idx, w)` in `w ≤ 20 * (H + 1) + 4` (`O(H_pow)`) RAM and `0` allocations! -/
private def StackForRope (st : PowStore) (p : Nat) (s : List (Nat × Nat)) : Prop :=
  s = [(p, 1)] ∨ (∃ b e len ht ao, st.nodes[p]? = some (.pow b e len ht ao) ∧ s = [(b, e)])

private theorem powSplitNodeFuel_pref_isSome : ∀ (f : Nat) (st : PowStore) (u idx : Nat),
    PowStoreWF st → PowStoreInterned st → u < st.length →
    entryHeight st u < f → 0 < idx → idx < entryLen st u →
    ∃ p, (powSplitNodeFuel f st u idx).2.1 = some p := by
  intro f st u idx hwf hint hu hht hpos hlt
  have hsp := powSplitNodeFuel_spec f st u idx hwf hint hu hht hpos hlt
  rcases h : powSplitNodeFuel f st u idx with ⟨st', pref, suff, w⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  cases pref with
  | none =>
    have hev := hsp.2.2.2.2.2.1
    have hl := congrArg List.length hev
    rw [evalRope, List.length_nil, List.length_take, ← entryLen_eq_evalEntry_length hwf hu] at hl
    exact False.elim (by omega)
  | some p => exact ⟨p, rfl⟩

private theorem powLCP_head_len_le {st : PowStore} (hwf : PowStoreWF st) {p v c2 : Nat}
    (hp : p < st.length) (hs : StackForRope st p [(v, c2)]) :
    v < st.length ∧ entryLen st v ≤ entryLen st p ∧ 1 ≤ c2 := by
  rcases hs with h1 | ⟨b, e, len, ht, ao, hgetp, h2⟩
  · cases h1; exact ⟨hp, Nat.le_refl _, Nat.le_refl 1⟩
  · cases h2
    have hnd := hwf p hp
    have heq : st.nodes[p] = .pow v c2 len ht ao := by
      have hq := list_getElem?_eq_some hp; rw [hgetp] at hq; exact Option.some.inj hq.symm
    rw [heq] at hnd
    rcases hnd with ⟨hv_lt, hc2_2, _, hlen, _, _⟩
    have hv_st : v < st.length := Nat.lt_trans hv_lt hp
    have hlp : entryLen st p = c2 * entryLen st v := by unfold entryLen; rw [hgetp]; exact hlen
    have hmul : 1 * entryLen st v ≤ c2 * entryLen st v := Nat.mul_le_mul_right _ (by omega)
    exact ⟨hv_st, by omega, by omega⟩

private theorem powLCP_not_same_pow_of_lt {st : PowStore} (hwf : PowStoreWF st)
    {b v e2 len2 ht2 : Nat} {ao2 : Bool} (hv : v < st.length)
    (hgetv : st.nodes[v]? = some (.pow b e2 len2 ht2 ao2)) :
    entryLen st b < entryLen st v := by
  have hnd := hwf v hv
  have heq : st.nodes[v] = .pow b e2 len2 ht2 ao2 := by
    have hq := list_getElem?_eq_some hv; rw [hgetv] at hq; exact Option.some.inj hq.symm
  rw [heq] at hnd
  rcases hnd with ⟨hb_lt, he2, _, hlen, _, _⟩
  have hlv : entryLen st v = e2 * entryLen st b := by unfold entryLen; rw [hgetv]; exact hlen
  have hb_pos : 0 < entryLen st b := entryLen_pos hwf (Nat.lt_trans hb_lt hv)
  have hmul : 2 * entryLen st b ≤ e2 * entryLen st b := Nat.mul_le_mul_right _ he2
  omega

private theorem powLCP_step_expand_left {st : PowStore} (hwf : PowStoreWF st)
    {f u c1 v c2 acc work : Nat} {t1 t2 : List (Nat × Nat)}
    (hu : u < st.length) (hv : v < st.length)
    (hgt : entryLen st v < entryLen st u)
    (hnot_same_pow : ∀ b e1 len1 ht1 ao1 e2 len2 ht2 ao2,
      st.nodes[u]? = some (.pow b e1 len1 ht1 ao1) →
      st.nodes[v]? = some (.pow b e2 len2 ht2 ao2) → False) :
    powLCPTopDownFuel (f + 1) st ((u, c1) :: t1) ((v, c2) :: t2) acc work =
      powLCPTopDownFuel f st (expandTopPow st u c1 t1) ((v, c2) :: t2) acc (work + 2) := by
  have hne : u ≠ v := fun h => by subst h; omega
  have hgetu : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  have hgetv : st.nodes[v]? = some st.nodes[v] := list_getElem?_eq_some hv
  have hlu2 : 2 ≤ entryLen st u := by have := entryLen_pos hwf hv; omega
  rw [powLCPTopDownFuel_succ]; unfold powLCPStep
  rw [if_neg (nat_beq_ne hne), hgetu, hgetv]
  cases hnu : st.nodes[u] with
  | leaf a =>
    rw [hnu] at hgetu
    have hl1 : entryLen st u = 1 := by unfold entryLen; rw [hgetu]; rfl
    exact False.elim (by omega)
  | cat l r len ht ao =>
    dsimp only; rw [if_pos hgt]
  | pow b1 e1 len1 ht1 ao1 =>
    cases hnv : st.nodes[v] with
    | leaf _ => dsimp only; rw [if_pos hgt]
    | cat _ _ _ _ _ => dsimp only; rw [if_pos hgt]
    | pow b2 e2 len2 ht2 ao2 =>
      rw [hnu] at hgetu; rw [hnv] at hgetv
      dsimp only
      have hne_b : b1 ≠ b2 := fun hb => by subst hb; exact hnot_same_pow b1 e1 len1 ht1 ao1 e2 len2 ht2 ao2 hgetu hgetv
      rw [if_neg (nat_beq_ne hne_b), if_pos hgt]

private theorem powLCP_step_expand_right {st : PowStore} (hwf : PowStoreWF st)
    {f u c1 v c2 acc work : Nat} {t1 t2 : List (Nat × Nat)}
    (hu : u < st.length) (hv : v < st.length)
    (hlt : entryLen st u < entryLen st v)
    (hnot_same_pow : ∀ b e1 len1 ht1 ao1 e2 len2 ht2 ao2,
      st.nodes[u]? = some (.pow b e1 len1 ht1 ao1) →
      st.nodes[v]? = some (.pow b e2 len2 ht2 ao2) → False) :
    powLCPTopDownFuel (f + 1) st ((u, c1) :: t1) ((v, c2) :: t2) acc work =
      powLCPTopDownFuel f st ((u, c1) :: t1) (expandTopPow st v c2 t2) acc (work + 2) := by
  have hne : u ≠ v := fun h => by subst h; omega
  have hgetu : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  have hgetv : st.nodes[v]? = some st.nodes[v] := list_getElem?_eq_some hv
  have hlv2 : 2 ≤ entryLen st v := by have := entryLen_pos hwf hu; omega
  rw [powLCPTopDownFuel_succ]; unfold powLCPStep
  rw [if_neg (nat_beq_ne hne), hgetu, hgetv]
  cases hnv : st.nodes[v] with
  | leaf a =>
    rw [hnv] at hgetv
    have hl1 : entryLen st v = 1 := by unfold entryLen; rw [hgetv]; rfl
    exact False.elim (by omega)
  | cat l r len ht ao =>
    cases hnu : st.nodes[u] <;> (dsimp only; rw [if_neg (by omega), if_pos hlt])
  | pow b2 e2 len2 ht2 ao2 =>
    cases hnu : st.nodes[u] with
    | leaf _ => dsimp only; rw [if_neg (by omega), if_pos hlt]
    | cat _ _ _ _ _ => dsimp only; rw [if_neg (by omega), if_pos hlt]
    | pow b1 e1 len1 ht1 ao1 =>
      rw [hnu] at hgetu; rw [hnv] at hgetv
      dsimp only
      have hne_b : b1 ≠ b2 := fun hb => by subst hb; exact hnot_same_pow b1 e1 len1 ht1 ao1 e2 len2 ht2 ao2 hgetu hgetv
      rw [if_neg (nat_beq_ne hne_b), if_neg (by omega), if_pos hlt]

private theorem powLCPTopDownFuel_split_O_H : ∀ (f : Nat) (st stF : PowStore) (u idx : Nat),
    PowStoreWF st → PowStoreInterned st → u < st.length →
    entryHeight st u < f → 0 < idx → idx < entryLen st u →
    PowStoreWF stF → PowStoreExtends (powSplitNodeFuel f st u idx).1 stF →
    ∀ (p : Nat), (powSplitNodeFuel f st u idx).2.1 = some p →
    ∀ (c1 : Nat) (t1 : List (Nat × Nat)) (v c2 : Nat) (acc work fuel : Nat),
      1 ≤ c1 → StackForRope stF p [(v, c2)] →
      6 * (entryHeight st u + 1) + 2 ≤ fuel →
      ∃ w, powLCPTopDownFuel fuel stF ((u, c1) :: t1) [(v, c2)] acc work =
        some (acc + idx, w) ∧ w ≤ work + 20 * (entryHeight st u + 1) + 4 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ h _ _; exact False.elim (by omega)
  | succ f' ih =>
    intro st stF u idx hwf hint hu hht hidx_pos hidx_lt hwfF hextF p hp c1 t1 v c2 acc work fuel hc1 hs2 hfuel
    have hsp := powSplitNodeFuel_spec (f' + 1) st u idx hwf hint hu hht hidx_pos hidx_lt
    have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
    have hnd := hwf u hu
    have hext0F : PowStoreExtends st stF := powStoreExtends_trans hsp.2.2.1 hextF
    have huF : u < stF.length := Nat.lt_of_lt_of_le hu hext0F.1
    have hpF : p < stF.length := by
      have hp1 : RopeValid (powSplitNodeFuel (f' + 1) st u idx).1 (some p) := by rw [← hp]; exact hsp.2.2.2.1
      exact ropeValid_extends hextF hp1
    have hlen_p : entryLen stF p = idx := by
      have hev_p := hsp.2.2.2.2.2.1
      rw [hp] at hev_p
      have hp1 : p < (powSplitNodeFuel (f' + 1) st u idx).1.length := by
        have := hsp.2.2.2.1; rw [hp] at this; exact this
      rw [entryLen_eq_evalEntry_length hwfF hpF, evalEntry_extends hsp.1 hextF hp1]
      change (evalRope (powSplitNodeFuel (f' + 1) st u idx).1 (some p)).length = idx
      rw [hev_p, List.length_take, ← entryLen_eq_evalEntry_length hwf hu]; omega
    clear hsp
    have hlen_uF : entryLen stF u = entryLen st u := entryLen_extends hext0F hu
    have hgetF : stF.nodes[u]? = some st.nodes[u] := by rw [hext0F.2 u hu, hget]
    rcases powLCP_head_len_le hwfF hpF hs2 with ⟨hvF, hlv_le_p, hc2_pos⟩
    have hstep_sp := powSplitNodeFuel_succ f' st u idx
    rw [hget] at hstep_sp
    cases hnode : st.nodes[u] with
    | leaf c =>
      rw [hnode] at hget
      have hl1 : entryLen st u = 1 := by unfold entryLen; rw [hget]; rfl
      exact False.elim (by omega)
    | cat l r len ht ao =>
      rw [hnode] at hnd hget hgetF hstep_sp; dsimp only at hstep_sp
      rcases hnd with ⟨hl_lt, hr_lt, hlen_u, hht_u, _⟩
      have hl_st : l < st.length := Nat.lt_trans hl_lt hu
      have hr_st : r < st.length := Nat.lt_trans hr_lt hu
      have hlF : l < stF.length := Nat.lt_of_lt_of_le hl_st hext0F.1
      have hrF : r < stF.length := Nat.lt_of_lt_of_le hr_st hext0F.1
      have hhu : entryHeight st u = max (entryHeight st l) (entryHeight st r) + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hlu : entryLen st u = entryLen st l + entryLen st r := by
        unfold entryLen; rw [hget]; exact hlen_u
      have hllF : entryLen stF l = entryLen st l := entryLen_extends hext0F hl_st
      -- Step 1: expand `u = .cat l r` (always strictly longer than `v`!)
      have hfuel1 : fuel = (fuel - 1) + 1 := by omega
      rw [hfuel1, powLCP_step_expand_left hwfF huF hvF (by omega)
        (fun _ _ _ _ _ _ _ _ _ h1 _ => by rw [hgetF] at h1; cases h1)]
      have hexp_u : expandTopPow stF u c1 t1 = (l, 1) :: (r, 1) :: (if 1 < c1 then (u, c1 - 1) :: t1 else t1) := by
        unfold expandTopPow; rw [hgetF]
      rw [hexp_u]
      let t1' := (r, 1) :: (if 1 < c1 then (u, c1 - 1) :: t1 else t1)
      change ∃ w, powLCPTopDownFuel (fuel - 1) stF ((l, 1) :: t1') [(v, c2)] acc (work + 2) =
        some (acc + idx, w) ∧ w ≤ work + 20 * (entryHeight st u + 1) + 4
      by_cases heq : idx = entryLen st l
      · rw [if_pos (nat_beq_true heq)] at hstep_sp
        have hp_l : p = l := by
          have := congrArg (fun x => x.2.1) hstep_sp; dsimp only at this; rw [hp] at this; exact Option.some.inj this
        subst p
        rcases hs2 with hs_eq | ⟨bl, el, lenl, htl, aol, hgetlF, hs_eq⟩
        · cases hs_eq
          have hf2 : fuel - 1 = (fuel - 2) + 1 := by omega
          rw [hf2, powLCP_step_eq]; dsimp only
          rw [show min 1 1 = 1 from rfl, if_neg (by omega), if_neg (by omega),
              powLCPTopDownFuel_nil_right, Nat.one_mul, hllF, ← heq]
          exact ⟨work + 5, rfl, by omega⟩
        · cases hs_eq
          have hnd_l := hwfF l hlF
          have heq_l : stF.nodes[l] = .pow v c2 lenl htl aol := by
            have hq := list_getElem?_eq_some hlF; rw [hgetlF] at hq; exact Option.some.inj hq.symm
          rw [heq_l] at hnd_l
          have hlv_lt_l : entryLen stF v < entryLen stF l := powLCP_not_same_pow_of_lt hwfF hlF hgetlF
          have hf2 : fuel - 1 = (fuel - 3) + 1 + 1 := by omega
          rw [hf2, powLCP_step_expand_left hwfF hlF hvF hlv_lt_l (fun b _ _ _ _ _ _ _ _ h1 h2 => by
            rw [hgetlF] at h1; cases h1
            have hnp := hnd_l.2.2.1; unfold entryIsPow at hnp; rw [h2] at hnp; cases hnp)]
          have hexp_l : expandTopPow stF l 1 t1' = (v, c2) :: t1' := by
            unfold expandTopPow; rw [hgetlF]; dsimp only; rw [Nat.mul_one]
          rw [hexp_l, powLCP_step_eq]; dsimp only
          rw [Nat.min_self, if_neg (by omega), if_neg (by omega), powLCPTopDownFuel_nil_right]
          have hmul_eq : c2 * entryLen stF v = idx := by
            have hl_eq : entryLen stF l = c2 * entryLen stF v := by unfold entryLen; rw [hgetlF]; exact hnd_l.2.2.2.1
            omega
          rw [hmul_eq]
          exact ⟨work + 7, rfl, by omega⟩
      · rw [if_neg (nat_beq_ne heq)] at hstep_sp
        by_cases hlt : idx < entryLen st l
        · rw [if_pos hlt] at hstep_sp
          rcases h1 : powSplitNodeFuel f' st l idx with ⟨st1, lp, ls, w1⟩
          rw [h1] at hstep_sp; dsimp only at hstep_sp
          rcases h2 : powConcat st1 ls (some r) with ⟨st2, suff, w2⟩
          rw [h2] at hstep_sp; dsimp only at hstep_sp
          have hlp_eq : lp = some p := by
            have := congrArg (fun x => x.2.1) hstep_sp; dsimp only at this; rw [hp] at this; exact this.symm
          have hst_eq : (powSplitNodeFuel (f' + 1) st u idx).1 = st2 := congrArg Prod.fst hstep_sp
          have hrec_sp := powSplitNodeFuel_spec f' st l idx hwf hint hl_st (by omega) hidx_pos hlt
          rw [h1] at hrec_sp; dsimp only at hrec_sp
          have hcat_sp := powConcat_spec hrec_sp.1 hrec_sp.2.1 ls (some r)
            hrec_sp.2.2.2.2.1 (ropeValid_extends hrec_sp.2.2.1 hr_st)
          rw [h2] at hcat_sp; dsimp only at hcat_sp
          have hext1F : PowStoreExtends st1 stF := powStoreExtends_trans hcat_sp.2.2.1 (by rw [← hst_eq]; exact hextF)
          have hih := ih st stF l idx hwf hint hl_st (by omega) hidx_pos hlt hwfF
            (by rw [h1]; exact hext1F) p (by rw [h1]; exact hlp_eq) 1 t1' v c2 acc (work + 2) (fuel - 1)
            (Nat.le_refl 1) hs2 (by omega)
          rcases hih with ⟨w, hw_eq, hw_le⟩
          exact ⟨w, hw_eq, by omega⟩
        · rw [if_neg hlt] at hstep_sp
          rcases h1 : powSplitNodeFuel f' st r (idx - entryLen st l) with ⟨st1, rp, rs, w1⟩
          rw [h1] at hstep_sp; dsimp only at hstep_sp
          have hrec_sp := powSplitNodeFuel_spec f' st r (idx - entryLen st l) hwf hint hr_st (by omega) (by omega) (by omega)
          rw [h1] at hrec_sp; dsimp only at hrec_sp
          rcases powSplitNodeFuel_pref_isSome f' st r (idx - entryLen st l) hwf hint hr_st (by omega) (by omega) (by omega) with ⟨pR, hpR⟩
          rw [h1] at hpR; dsimp only at hpR
          subst hpR
          rcases h2 : powConcat st1 (some l) (some pR) with ⟨st2, pref2, w2⟩
          rw [h2] at hstep_sp; dsimp only at hstep_sp
          have hpref_eq : pref2 = some p := by
            have := congrArg (fun x => x.2.1) hstep_sp; dsimp only at this; rw [hp] at this; exact this.symm
          have hst_eq : (powSplitNodeFuel (f' + 1) st u idx).1 = st2 := congrArg Prod.fst hstep_sp
          have hcat_sp := powConcat_spec hrec_sp.1 hrec_sp.2.1 (some l) (some pR)
            (ropeValid_extends hrec_sp.2.2.1 hl_st) hrec_sp.2.2.2.1
          rw [h2] at hcat_sp; dsimp only at hcat_sp
          have hext12 : PowStoreExtends st1 st2 := hcat_sp.2.2.1
          have hext2F : PowStoreExtends st2 stF := by rw [← hst_eq]; exact hextF
          have hext1F : PowStoreExtends st1 stF := powStoreExtends_trans hext12 hext2F
          have hl1 : l < st1.length := ropeValid_extends hrec_sp.2.2.1 (r := some l) hl_st
          have hpR1 : pR < st1.length := hrec_sp.2.2.2.1
          have hpRF : pR < stF.length := Nat.lt_of_lt_of_le hpR1 hext1F.1
          have hlen_pR : entryLen stF pR = idx - entryLen st l := by
            rw [entryLen_eq_evalEntry_length hwfF hpRF, evalEntry_extends hrec_sp.1 hext1F hpR1]
            have hev_pR := hrec_sp.2.2.2.2.2.1
            change (evalRope st1 (some pR)).length = idx - entryLen st l
            rw [hev_pR, List.length_take, ← entryLen_eq_evalEntry_length hwf hr_st]; omega
          -- Analyze whether `powConcat st1 (some l) (some pR)` coalesced into `.pow` or created `.cat l pR`!
          unfold powConcat at h2; dsimp only at h2
          rcases hu1 : powUnwrap st1 l with ⟨b1, e1⟩
          rcases hu2 : powUnwrap st1 pR with ⟨b2, e2⟩
          rw [hu1, hu2] at h2; dsimp only at h2
          have hu1_sp := powUnwrap_spec hrec_sp.1 (ropeValid_extends hrec_sp.2.2.1 (r := some l) hl_st); rw [hu1] at hu1_sp; dsimp only at hu1_sp
          have hu2_sp := powUnwrap_spec hrec_sp.1 hpR1; rw [hu2] at hu2_sp; dsimp only at hu2_sp
          by_cases hbeq : b1 = b2
          · subst hbeq
            rw [if_pos (nat_beq_true rfl)] at h2
            let ePow := PowEntry.pow b1 (e1 + e2) ((e1 + e2) * entryLen st1 b1) (entryHeight st1 b1 + 1) (entryAllOne st1 b1)
            have hePow_wf : PowEntryWF st1 st1.length ePow := ⟨hu1_sp.1, by omega, hu1_sp.2.2.1, rfl, rfl, rfl⟩
            have hiPow := powIntern_spec hrec_sp.1 hrec_sp.2.1 ePow hePow_wf
            rcases hi_eq : powIntern st1 ePow with ⟨st2', id', w'⟩
            rw [hi_eq] at h2 hiPow; dsimp only at h2 hiPow
            cases h2
            have hid_eq : id' = p := Option.some.inj hpref_eq
            subst id'
            have hgetpF : stF.nodes[p]? = some ePow := by rw [hext2F.2 p hiPow.2.2.2.1, hiPow.2.2.2.2.1]
            dsimp only [ePow] at hgetpF
            have hb1F : b1 < stF.length := Nat.lt_of_lt_of_le hu1_sp.1 hext1F.1
            have hlb1F : entryLen stF b1 = entryLen st1 b1 := entryLen_extends hext1F hu1_sp.1
            have hlb1_pos : 0 < entryLen stF b1 := entryLen_pos hwfF hb1F
            have he1_len : entryLen stF l = e1 * entryLen stF b1 := by
              rw [entryLen_eq_evalEntry_length hwfF hlF, evalEntry_extends hrec_sp.1 hext1F hl1,
                  hu1_sp.2.2.2.1, repeatList_length, ← entryLen_eq_evalEntry_length hrec_sp.1 hu1_sp.1, hlb1F]
            have he2_len : entryLen stF pR = e2 * entryLen stF b1 := by
              rw [entryLen_eq_evalEntry_length hwfF hpRF, evalEntry_extends hrec_sp.1 hext1F hpR1,
                  hu2_sp.2.2.2.1, repeatList_length, ← entryLen_eq_evalEntry_length hrec_sp.1 hu1_sp.1, hlb1F]
            have hb1_npF : entryIsPow stF b1 = false := by rw [entryIsPow_extends hext1F hu1_sp.1]; exact hu1_sp.2.2.1
            -- Show `StackForRope stF pR [(b1, e2)]`!
            have hs_pR : StackForRope stF pR [(b1, e2)] := by
              unfold powUnwrap at hu2
              have hgpR : st1.nodes[pR]? = some st1.nodes[pR] := list_getElem?_eq_some hpR1
              rw [hgpR] at hu2
              cases hnR : st1.nodes[pR] with
              | pow bp ep lp hp_n aop =>
                rw [hnR] at hu2 hgpR; cases hu2
                exact Or.inr ⟨b1, e2, lp, hp_n, aop, by rw [hext1F.2 pR hpR1, hgpR], rfl⟩
              | leaf _ => rw [hnR] at hu2; cases hu2; exact Or.inl rfl
              | cat _ _ _ _ _ => rw [hnR] at hu2; cases hu2; exact Or.inl rfl
            -- Check whether `l` is `b1` (`e1 = 1`) or `.pow b1 e1` (`e1 ≥ 2`)!
            have hl_form : (l = b1 ∧ e1 = 1) ∨ (∃ ll hl_n aol, stF.nodes[l]? = some (.pow b1 e1 ll hl_n aol) ∧ 2 ≤ e1) := by
              unfold powUnwrap at hu1
              have hgl1 : st1.nodes[l]? = some st1.nodes[l] := list_getElem?_eq_some hl1
              rw [hgl1] at hu1
              cases hnL : st1.nodes[l] with
              | pow bl el ll hl_n aol =>
                rw [hnL] at hu1 hgl1; cases hu1
                have hndl := hrec_sp.1 l hl1; rw [hnL] at hndl
                exact Or.inr ⟨ll, hl_n, aol, by rw [hext1F.2 l hl1, hgl1], hndl.2.1⟩
              | leaf _ => rw [hnL] at hu1; cases hu1; exact Or.inl ⟨rfl, rfl⟩
              | cat _ _ _ _ _ => rw [hnL] at hu1; cases hu1; exact Or.inl ⟨rfl, rfl⟩
            -- Reduce `powLCPTopDownFuel` from `((l, 1) :: t1')` & `[(v, c2)]` to `t1'` & `[(b1, e2)]` in ≤ 3 steps!
            have hred : ∃ f_rem w_step, fuel - 1 - 3 ≤ f_rem ∧ w_step ≤ work + 8 ∧
                powLCPTopDownFuel (fuel - 1) stF ((l, 1) :: t1') [(v, c2)] acc (work + 2) =
                powLCPTopDownFuel f_rem stF t1' [(b1, e2)] (acc + entryLen st l) w_step := by
              rcases hs2 with hs_eq | ⟨bp, ep, _, _, _, hgetp2, hs_eq⟩
              · cases hs_eq
                rcases hl_form with ⟨rfl, rfl⟩ | ⟨ll, hl_n, aol, hgetlF, he1_2⟩
                · have hlt_lp : entryLen stF l < entryLen stF p := by
                    have hlp : entryLen stF p = (1 + e2) * entryLen stF l := by
                      rw [hlb1F]; unfold entryLen; rw [hgetpF]; rfl
                    have hm : 2 * entryLen stF l ≤ (1 + e2) * entryLen stF l := Nat.mul_le_mul_right _ (by omega)
                    omega
                  have hf2 : fuel - 1 = (fuel - 3) + 1 + 1 := by omega
                  rw [hf2, powLCP_step_expand_right hwfF hlF hpF hlt_lp (fun _ _ _ _ _ _ _ _ _ h1 _ => by
                    unfold entryIsPow at hb1_npF; rw [h1] at hb1_npF; cases hb1_npF)]
                  have hexp_p : expandTopPow stF p 1 [] = [(l, 1 + e2)] := by
                    unfold expandTopPow; rw [hgetpF]; dsimp only; rw [Nat.mul_one]
                  rw [hexp_p, powLCP_step_eq]; dsimp only
                  have hm1 : min 1 (1 + e2) = 1 := by omega
                  rw [hm1, if_neg (by omega), if_pos (by omega), show 1 + e2 - 1 = e2 by omega, Nat.one_mul, hllF]
                  exact ⟨fuel - 3, work + 6, by omega, by omega, rfl⟩
                · have hne_lp : l ≠ p := fun h => by subst h; omega
                  have hf2 : fuel - 1 = (fuel - 2) + 1 := by omega
                  rw [hf2, powLCP_step_samePow _ stF hne_lp hgetlF hgetpF]; dsimp only
                  rw [Nat.mul_one, Nat.mul_one, show min e1 (e1 + e2) = e1 by omega,
                      if_neg (by omega), if_pos (by omega), show e1 + e2 - e1 = e2 by omega, ← he1_len, hllF]
                  exact ⟨fuel - 2, work + 5, by omega, by omega, rfl⟩
              · cases hs_eq
                rw [hgetpF] at hgetp2
                injection hgetp2 with hpow
                injection hpow with hv_eq hc2_eq
                subst v; subst c2
                rcases hl_form with ⟨rfl, rfl⟩ | ⟨ll, hl_n, aol, hgetlF, he1_2⟩
                · have hf2 : fuel - 1 = (fuel - 2) + 1 := by omega
                  rw [hf2, powLCP_step_eq]; dsimp only
                  rw [show min 1 (1 + e2) = 1 by omega, if_neg (by omega), if_pos (by omega),
                      show 1 + e2 - 1 = e2 by omega, Nat.one_mul, hllF]
                  exact ⟨fuel - 2, work + 4, by omega, by omega, rfl⟩
                · have hgt_lb : entryLen stF b1 < entryLen stF l := powLCP_not_same_pow_of_lt hwfF hlF hgetlF
                  have hf2 : fuel - 1 = (fuel - 3) + 1 + 1 := by omega
                  rw [hf2, powLCP_step_expand_left hwfF hlF hb1F hgt_lb (fun _ _ _ _ _ _ _ _ _ _ h2 => by
                    unfold entryIsPow at hb1_npF; rw [h2] at hb1_npF; cases hb1_npF)]
                  have hexp_l : expandTopPow stF l 1 t1' = (b1, e1) :: t1' := by
                    unfold expandTopPow; rw [hgetlF]; dsimp only; rw [Nat.mul_one]
                  rw [hexp_l, powLCP_step_eq]; dsimp only
                  rw [show min e1 (e1 + e2) = e1 by omega, if_neg (by omega), if_pos (by omega),
                      show e1 + e2 - e1 = e2 by omega, ← he1_len, hllF]
                  exact ⟨fuel - 3, work + 6, by omega, by omega, rfl⟩
            rcases hred with ⟨f_rem, w_step, hf_rem, hw_step, hred_eq⟩
            rw [hred_eq]
            have hih := ih st stF r (idx - entryLen st l) hwf hint hr_st (by omega) (by omega) (by omega)
              hwfF (by rw [h1]; exact hext1F) pR (by rw [h1]) 1 (if 1 < c1 then (u, c1 - 1) :: t1 else t1)
              b1 e2 (acc + entryLen st l) w_step f_rem (Nat.le_refl 1) hs_pR (by omega)
            rcases hih with ⟨w, hw_eq, hw_le⟩
            rw [show acc + entryLen st l + (idx - entryLen st l) = acc + idx by omega] at hw_eq
            exact ⟨w, hw_eq, by omega⟩
          · rw [if_neg (nat_beq_ne hbeq)] at h2
            let eCat := PowEntry.cat l pR (entryLen st1 l + entryLen st1 pR)
              (max (entryHeight st1 l) (entryHeight st1 pR) + 1)
              (entryAllOne st1 l && entryAllOne st1 pR)
            have heCat_wf : PowEntryWF st1 st1.length eCat := ⟨hl1, hpR1, rfl, rfl, rfl⟩
            have hiCat := powIntern_spec hrec_sp.1 hrec_sp.2.1 eCat heCat_wf
            rcases hi_eq : powIntern st1 eCat with ⟨st2', id', w'⟩
            rw [hi_eq] at hiCat; dsimp only [eCat] at hi_eq; rw [hi_eq] at h2; dsimp only at h2 hiCat
            cases h2
            have hid_eq : id' = p := Option.some.inj hpref_eq
            subst id'
            have hgetpF : stF.nodes[p]? = some eCat := by rw [hext2F.2 p hiCat.2.2.2.1, hiCat.2.2.2.2.1]
            dsimp only [eCat] at hgetpF
            have hs_eq : v = p ∧ c2 = 1 := by
              rcases hs2 with h' | ⟨_, _, _, _, _, hgp, _⟩
              · cases h'; exact ⟨rfl, rfl⟩
              · rw [hgetpF] at hgp; cases hgp
            rcases hs_eq with ⟨hv_eq, hc2_eq⟩
            subst v; subst hc2_eq
            have hlt_lp : entryLen stF l < entryLen stF p := by
              have := entryLen_pos hwfF hpRF; omega
            have hf2 : fuel - 1 = (fuel - 3) + 1 + 1 := by omega
            rw [hf2, powLCP_step_expand_right hwfF hlF hpF hlt_lp (fun _ _ _ _ _ _ _ _ _ _ h2 => by
              rw [hgetpF] at h2; cases h2)]
            have hexp_p : expandTopPow stF p 1 [] = [(l, 1), (pR, 1)] := by
              unfold expandTopPow; rw [hgetpF]; rfl
            rw [hexp_p, powLCP_step_eq]; dsimp only
            rw [show min 1 1 = 1 from rfl, if_neg (by omega), Nat.one_mul, hllF]
            have hih := ih st stF r (idx - entryLen st l) hwf hint hr_st (by omega) (by omega) (by omega)
              hwfF (by rw [h1]; exact hext1F) pR (by rw [h1]) 1 (if 1 < c1 then (u, c1 - 1) :: t1 else t1)
              pR 1 (acc + entryLen st l) (work + 6) (fuel - 3) (Nat.le_refl 1) (Or.inl rfl) (by omega)
            rcases hih with ⟨w, hw_eq, hw_le⟩
            rw [show acc + entryLen st l + (idx - entryLen st l) = acc + idx by omega] at hw_eq
            exact ⟨w, hw_eq, by omega⟩
    | pow b e len ht ao =>
      rw [hnode] at hnd hget hgetF hstep_sp; dsimp only at hstep_sp
      rcases hnd with ⟨hb_lt, he2, hb_np, hlen_u, hht_u, _⟩
      have hb_st : b < st.length := Nat.lt_trans hb_lt hu
      have hbF : b < stF.length := Nat.lt_of_lt_of_le hb_st hext0F.1
      have hhu : entryHeight st u = entryHeight st b + 1 := by
        unfold entryHeight; rw [hget]; exact hht_u
      have hlu : entryLen st u = e * entryLen st b := by
        unfold entryLen; rw [hget]; exact hlen_u
      have hlbF : entryLen stF b = entryLen st b := entryLen_extends hext0F hb_st
      have hlb_pos : 0 < entryLen st b := entryLen_pos hwf hb_st
      have hb_npF : entryIsPow stF b = false := by rw [entryIsPow_extends hext0F hb_st]; exact hb_np
      let lb := entryLen st b
      let q := idx / lb
      let rem := idx % lb
      have hlu_lb : entryLen st u = e * lb := hlu
      have hlbF_lb : entryLen stF b = lb := hlbF
      have hdiv : q * lb + rem = idx := by dsimp only [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx lb
      have hq_lt_e : q < e := by
        by_cases hge : e ≤ q
        · have hm := Nat.mul_le_mul_right lb hge; omega
        · omega
      have hq_lt_ec1 : q < e * c1 := by
        have hm : e * 1 ≤ e * c1 := Nat.mul_le_mul_left e hc1; omega
      by_cases hrem0 : rem = 0
      · rw [if_pos (nat_beq_true hrem0)] at hstep_sp
        have hq_pos : 1 ≤ q := by
          cases hq0 : q with
          | zero => rw [hq0, Nat.zero_mul, hrem0, Nat.zero_add] at hdiv; omega
          | succ _ => omega
        have hidx_eq : idx = q * entryLen stF b := by rw [hlbF_lb]; omega
        rcases h1 : powRepeat st (some b) q with ⟨st1, pref1, w1⟩
        rw [h1] at hstep_sp; dsimp only at hstep_sp
        rcases h2 : powRepeat st1 (some b) (e - q) with ⟨st2, suff2, w2⟩
        rw [h2] at hstep_sp; dsimp only at hstep_sp
        have hpref_eq : pref1 = some p := by
          have := congrArg (fun x => x.2.1) hstep_sp; dsimp only at this; rw [hp] at this; exact this.symm
        have hst_eq : (powSplitNodeFuel (f' + 1) st u idx).1 = st2 := congrArg Prod.fst hstep_sp
        have hr1 := powRepeat_spec hwf hint (some b) hb_st q; rw [h1] at hr1; dsimp only at hr1
        have hr2 := powRepeat_spec hr1.1 hr1.2.1 (some b) (ropeValid_extends hr1.2.2.1 (r := some b) hb_st) (e - q)
        rw [h2] at hr2; dsimp only at hr2
        have hext1F : PowStoreExtends st1 stF := powStoreExtends_trans hr2.2.2.1 (by rw [← hst_eq]; exact hextF)
        by_cases hq1 : q = 1
        · rw [hq1] at h1
          have hpr1 : powRepeat st (some b) 1 = (st, some b, 1) := rfl
          rw [hpr1] at h1; cases h1
          have hp_b : b = p := Option.some.inj hpref_eq
          subst b
          have hs_eq : v = p ∧ c2 = 1 := by
            rcases hs2 with h' | ⟨_, _, _, _, _, hgp, _⟩
            · cases h'; exact ⟨rfl, rfl⟩
            · unfold entryIsPow at hb_npF; rw [hgp] at hb_npF; cases hb_npF
          rcases hs_eq with ⟨rfl, rfl⟩
          have hf2 : fuel = (fuel - 2) + 1 + 1 := by omega
          rw [hf2, powLCP_step_expand_left hwfF huF hbF (by omega) (fun _ _ _ _ _ _ _ _ _ _ h2 => by
            unfold entryIsPow at hb_npF; rw [h2] at hb_npF; cases hb_npF)]
          have hexp_u : expandTopPow stF u c1 t1 = (v, e * c1) :: t1 := by unfold expandTopPow; rw [hgetF]
          rw [hexp_u, powLCP_step_eq]; dsimp only
          have hm1 : min (e * c1) 1 = 1 := by omega
          rw [hm1, if_pos (by omega), if_neg (by omega), powLCPTopDownFuel_nil_right, Nat.one_mul]
          rw [show idx = entryLen stF v by rw [hidx_eq, hq1, Nat.one_mul]]
          exact ⟨work + 5, rfl, by omega⟩
        · have hq2 : 2 ≤ q := by omega
          have hgetb : st.nodes[b]? = some st.nodes[b] := list_getElem?_eq_some hb_st
          have hnotp_b : ∀ b0 e0 l0 h0 a0, st.nodes[b]? = some (.pow b0 e0 l0 h0 a0) → False := by
            intro _ _ _ _ _ h0; unfold entryIsPow at hb_np; rw [h0] at hb_np; cases hb_np
          let ePow := PowEntry.pow b q (q * entryLen st b) (entryHeight st b + 1) (entryAllOne st b)
          have hePow_wf : PowEntryWF st st.length ePow := ⟨hb_st, hq2, hb_np, rfl, rfl, rfl⟩
          have hiPow := powIntern_spec hwf hint ePow hePow_wf
          have h1_pow : powRepeat st (some b) q =
              let (st', id, w) := powIntern st ePow; (st', some id, w + 2) := by
            unfold powRepeat; dsimp only
            rw [if_neg (nat_beq_ne (by omega)), if_neg (nat_beq_ne hq1), hgetb]
            cases hnb : st.nodes[b] with
            | pow b0 e0 l0 h0 a0 => rw [hnb] at hgetb; exact False.elim (hnotp_b b0 e0 l0 h0 a0 hgetb)
            | leaf _ => rfl
            | cat _ _ _ _ _ => rfl
          rw [h1_pow] at h1
          rcases hi_eq : powIntern st ePow with ⟨st1', id', w'⟩
          rw [hi_eq] at h1 hiPow; dsimp only at h1 hiPow; cases h1
          have hid_eq : id' = p := Option.some.inj hpref_eq
          subst id'
          have hgetpF : stF.nodes[p]? = some ePow := by rw [hext1F.2 p hiPow.2.2.2.1, hiPow.2.2.2.2.1]
          dsimp only [ePow] at hgetpF
          rcases hs2 with hs_eq | ⟨bp, ep, _, _, _, hgp2, hs_eq⟩
          · cases hs_eq
            have hne_up : u ≠ p := fun h => by subst h; omega
            have hf2 : fuel = (fuel - 1) + 1 := by omega
            rw [hf2, powLCP_step_samePow _ stF hne_up hgetF hgetpF]; dsimp only
            rw [Nat.mul_one, show min (e * c1) q = q by omega,
                if_pos (by omega), if_neg (by omega), powLCPTopDownFuel_nil_right, ← hidx_eq]
            exact ⟨work + 4, rfl, by omega⟩
          · cases hs_eq
            rw [hgetpF] at hgp2
            injection hgp2 with hpow
            injection hpow with hv_eq hc2_eq
            subst v; rw [← hc2_eq]
            have hf2 : fuel = (fuel - 2) + 1 + 1 := by omega
            rw [hf2, powLCP_step_expand_left hwfF huF hbF (by omega) (fun _ _ _ _ _ _ _ _ _ _ h2 => by
              unfold entryIsPow at hb_npF; rw [h2] at hb_npF; cases hb_npF)]
            have hexp_u : expandTopPow stF u c1 t1 = (b, e * c1) :: t1 := by unfold expandTopPow; rw [hgetF]
            rw [hexp_u, powLCP_step_eq]; dsimp only
            rw [show min (e * c1) q = q by omega, if_pos (by omega), if_neg (by omega),
                powLCPTopDownFuel_nil_right, ← hidx_eq]
            exact ⟨work + 5, rfl, by omega⟩
      · rw [if_neg (nat_beq_ne hrem0)] at hstep_sp
        have hrem_pos : 0 < rem := by omega
        have hrem_lt : rem < lb := Nat.mod_lt idx hlb_pos
        rcases h1 : powRepeat st (some b) q with ⟨st1, lp, w1⟩
        rw [h1] at hstep_sp; dsimp only at hstep_sp
        rcases h2 : powRepeat st1 (some b) (e - q - 1) with ⟨st2, rp, w2⟩
        rw [h2] at hstep_sp; dsimp only at hstep_sp
        have hr1 := powRepeat_spec hwf hint (some b) hb_st q; rw [h1] at hr1; dsimp only at hr1
        have hr2 := powRepeat_spec hr1.1 hr1.2.1 (some b) (ropeValid_extends hr1.2.2.1 (r := some b) hb_st) (e - q - 1)
        rw [h2] at hr2; dsimp only at hr2
        have hext02 := powStoreExtends_trans hr1.2.2.1 hr2.2.2.1
        have hb2 : b < st2.length := ropeValid_extends hext02 (r := some b) hb_st
        have hhb2 : entryHeight st2 b = entryHeight st b := entryHeight_extends hext02 hb_st
        have hlb2 : entryLen st2 b = entryLen st b := entryLen_extends hext02 hb_st
        rcases h3 : powSplitNodeFuel f' st2 b rem with ⟨st3, bp, bs, w3⟩
        rw [h3] at hstep_sp; dsimp only at hstep_sp
        have hrec_sp := powSplitNodeFuel_spec f' st2 b rem hr2.1 hr2.2.1 hb2 (by omega) hrem_pos (by omega)
        rw [h3] at hrec_sp; dsimp only at hrec_sp
        rcases powSplitNodeFuel_pref_isSome f' st2 b rem hr2.1 hr2.2.1 hb2 (by omega) hrem_pos (by omega) with ⟨pB, hpB⟩
        rw [h3] at hpB; dsimp only at hpB; subst hpB
        rcases h4 : powConcat st3 lp (some pB) with ⟨st4, pref4, w4⟩
        rw [h4] at hstep_sp; dsimp only at hstep_sp
        rcases h5 : powConcat st4 bs rp with ⟨st5, suff5, w5⟩
        rw [h5] at hstep_sp; dsimp only at hstep_sp
        have hpref_eq : pref4 = some p := by
          have := congrArg (fun x => x.2.1) hstep_sp; dsimp only at this; rw [hp] at this; exact this.symm
        have hst_eq : (powSplitNodeFuel (f' + 1) st u idx).1 = st5 := congrArg Prod.fst hstep_sp
        have hcat1 := powConcat_spec hrec_sp.1 hrec_sp.2.1 lp (some pB)
          (ropeValid_extends (powStoreExtends_trans hr2.2.2.1 hrec_sp.2.2.1) hr1.2.2.2.1) hrec_sp.2.2.2.1
        rw [h4] at hcat1; dsimp only at hcat1
        have hcat2 := powConcat_spec hcat1.1 hcat1.2.1 bs rp
          (ropeValid_extends hcat1.2.2.1 hrec_sp.2.2.2.2.1)
          (ropeValid_extends (powStoreExtends_trans hrec_sp.2.2.1 hcat1.2.2.1) hr2.2.2.2.1)
        rw [h5] at hcat2; dsimp only at hcat2
        have hext4F : PowStoreExtends st4 stF := powStoreExtends_trans hcat2.2.2.1 (by rw [← hst_eq]; exact hextF)
        have hext3F : PowStoreExtends st3 stF := powStoreExtends_trans hcat1.2.2.1 hext4F
        have hext13 : PowStoreExtends st1 st3 := powStoreExtends_trans hr2.2.2.1 hrec_sp.2.2.1
        have hext1F : PowStoreExtends st1 stF := powStoreExtends_trans hext13 hext3F
        have hb3 : b < st3.length := Nat.lt_of_lt_of_le hb_st (powStoreExtends_trans hr1.2.2.1 hext13).1
        have hpB3 : pB < st3.length := hrec_sp.2.2.2.1
        have hpBF : pB < stF.length := Nat.lt_of_lt_of_le hpB3 hext3F.1
        have hlen_pB3 : entryLen st3 pB = rem := by
          rw [entryLen_eq_evalEntry_length hrec_sp.1 hpB3]
          change (evalRope st3 (some pB)).length = rem
          rw [hrec_sp.2.2.2.2.2.1, List.length_take, ← entryLen_eq_evalEntry_length hr2.1 hb2, hlb2]; omega
        have hlen_pBF : entryLen stF pB = rem := by rw [entryLen_extends hext3F hpB3, hlen_pB3]
        have hwf2 := hr2.1; have hint2 := hr2.2.1
        have hwf3 := hrec_sp.1; have hint3 := hrec_sp.2.1; have hext23 := hrec_sp.2.2.1
        have hext01 := hr1.2.2.1; have hlp1_v := hr1.2.2.2.1
        clear hr1 hr2 hrec_sp hcat1 hcat2 hstep_sp h5 hst_eq
        -- Helper: when `q ≥ 1`, `lp = some lpId` with `powUnwrap st3 lpId = (b, q)` and `p = .cat lpId pB`!
        have hlp_of_pos : 1 ≤ q → ∃ lpId, lp = some lpId ∧ powUnwrap st3 lpId = (b, q) ∧
            ((lpId = b ∧ q = 1) ∨ (∃ lq hq_n aoq, stF.nodes[lpId]? = some (.pow b q lq hq_n aoq) ∧ 2 ≤ q)) := by
          intro hqp
          by_cases hq1 : q = 1
          · rw [hq1] at h1
            have hpr1 : powRepeat st (some b) 1 = (st, some b, 1) := rfl
            rw [hpr1] at h1; cases h1
            refine ⟨b, rfl, ?_, Or.inl ⟨rfl, hq1⟩⟩
            unfold powUnwrap
            have hgb3 : st3.nodes[b]? = some st3.nodes[b] := list_getElem?_eq_some hb3
            rw [hgb3]
            cases hnb : st3.nodes[b] with
            | pow _ _ _ _ _ =>
              have hnp3 : entryIsPow st3 b = false := by
                rw [entryIsPow_extends (powStoreExtends_trans hext01 hext13) hb_st]; exact hb_np
              unfold entryIsPow at hnp3; rw [hgb3, hnb] at hnp3; cases hnp3
            | leaf _ => rw [hq1]
            | cat _ _ _ _ _ => rw [hq1]
          · have hq2 : 2 ≤ q := by omega
            have hgetb : st.nodes[b]? = some st.nodes[b] := list_getElem?_eq_some hb_st
            let ePow := PowEntry.pow b q (q * entryLen st b) (entryHeight st b + 1) (entryAllOne st b)
            have hiPow := powIntern_spec hwf hint ePow ⟨hb_st, hq2, hb_np, rfl, rfl, rfl⟩
            have h1_pow : powRepeat st (some b) q =
                let (st', id, w) := powIntern st ePow; (st', some id, w + 2) := by
              unfold powRepeat; dsimp only
              rw [if_neg (nat_beq_ne (by omega)), if_neg (nat_beq_ne hq1), hgetb]
              cases hnb : st.nodes[b] with
              | pow _ _ _ _ _ => unfold entryIsPow at hb_np; rw [hgetb, hnb] at hb_np; cases hb_np
              | leaf _ => rfl
              | cat _ _ _ _ _ => rfl
            rw [h1_pow] at h1
            rcases hi_eq : powIntern st ePow with ⟨st1', id', w'⟩
            rw [hi_eq] at h1 hiPow; dsimp only at h1 hiPow; cases h1
            refine ⟨id', rfl, ?_, Or.inr ⟨q * entryLen st b, entryHeight st b + 1, entryAllOne st b, ?_, hq2⟩⟩
            · unfold powUnwrap; rw [hext13.2 id' hiPow.2.2.2.1, hiPow.2.2.2.2.1]
            · rw [hext1F.2 id' hiPow.2.2.2.1, hiPow.2.2.2.2.1]
        have hcat_of_lp : ∀ lpId, lp = some lpId → powUnwrap st3 lpId = (b, q) →
            ∃ l_cat h_cat ao_cat, stF.nodes[p]? = some (.cat lpId pB l_cat h_cat ao_cat) := by
          intro lpId hlp_eq hu_lp
          have hu_pB := powUnwrap_spec hwf3 hpB3
          rcases hupB : powUnwrap st3 pB with ⟨bB, eB⟩
          rw [hupB] at hu_pB; dsimp only at hu_pB
          have hne_b : b ≠ bB := by
            intro hbb; subst hbb
            have hlen_ge : entryLen st3 b ≤ entryLen st3 pB := by
              rw [entryLen_eq_evalEntry_length hwf3 hpB3, hu_pB.2.2.2.1, repeatList_length,
                  ← entryLen_eq_evalEntry_length hwf3 hu_pB.1]
              have hm := Nat.mul_le_mul_right (entryLen st3 b) hu_pB.2.1; omega
            have hlb3 : entryLen st3 b = lb := entryLen_extends (powStoreExtends_trans hext02 hext23) hb_st
            omega
          rw [hlp_eq] at h4
          have h4_eq : powConcat st3 (some lpId) (some pB) =
              let (b1, e1) := powUnwrap st3 lpId
              let (b2, e2) := powUnwrap st3 pB
              if b1 == b2 then
                let e' := e1 + e2
                let (st', id, w) := powIntern st3 (.pow b1 e' (e' * entryLen st3 b1) (entryHeight st3 b1 + 1) (entryAllOne st3 b1))
                (st', some id, w + 3)
              else
                let (st', id, w) := powIntern st3
                  (.cat lpId pB (entryLen st3 lpId + entryLen st3 pB)
                    (max (entryHeight st3 lpId) (entryHeight st3 pB) + 1)
                    (entryAllOne st3 lpId && entryAllOne st3 pB))
                (st', some id, w + 3) := rfl
          rw [h4_eq, hu_lp, hupB] at h4; dsimp only at h4
          rw [if_neg (nat_beq_ne hne_b)] at h4
          let eCat := PowEntry.cat lpId pB (entryLen st3 lpId + entryLen st3 pB)
            (max (entryHeight st3 lpId) (entryHeight st3 pB) + 1)
            (entryAllOne st3 lpId && entryAllOne st3 pB)
          have hlpId3 : lpId < st3.length := by
            have := ropeValid_extends hext13 hlp1_v; rw [hlp_eq] at this; exact this
          have hiCat := powIntern_spec hwf3 hint3 eCat ⟨hlpId3, hpB3, rfl, rfl, rfl⟩
          rcases hi_eq : powIntern st3 eCat with ⟨st4', id4, w4'⟩
          rw [hi_eq] at hiCat; dsimp only [eCat] at hi_eq; rw [hi_eq] at h4; dsimp only at h4 hiCat
          cases h4
          have hid4 : id4 = p := Option.some.inj hpref_eq; subst id4
          exact ⟨entryLen st3 lpId + entryLen st3 pB,
                 max (entryHeight st3 lpId) (entryHeight st3 pB) + 1,
                 entryAllOne st3 lpId && entryAllOne st3 pB,
                 by rw [hext4F.2 p hiCat.2.2.2.1, hiCat.2.2.2.2.1]⟩
        -- First step: unwrap `u = .pow b e`!
        have hnot_same_bv : ∀ e2 len2 ht2 ao2, stF.nodes[v]? = some (.pow b e2 len2 ht2 ao2) → False := by
          intro e2 len2 ht2 ao2 hvpow
          have hgt_b := powLCP_not_same_pow_of_lt hwfF hvF hvpow
          by_cases hq0 : q = 0
          · have hidx_rem : idx = rem := by rw [← hdiv, hq0, Nat.zero_mul, Nat.zero_add]
            have hle_rem : entryLen stF v ≤ rem := by rw [← hidx_rem, ← hlen_p]; exact hlv_le_p
            rw [hlbF_lb] at hgt_b; omega
          · have hq_pos' : 1 ≤ q := by
              cases hq_eq : q with
              | zero => exact False.elim (hq0 hq_eq)
              | succ _ => omega
            rcases hlp_of_pos hq_pos' with ⟨lpId, hlp_eq, hu_lp, _⟩
            rcases hcat_of_lp lpId hlp_eq hu_lp with ⟨lc, hc, aoc, hgetpF⟩
            rcases hs2 with hs_eq | ⟨_, _, _, _, _, hgp, _⟩
            · cases hs_eq; rw [hgetpF] at hvpow; cases hvpow
            · rw [hgetpF] at hgp; cases hgp
        have hf1 : fuel = (fuel - 1) + 1 := by omega
        rw [hf1, powLCP_step_expand_left hwfF huF hvF (by omega)
          (fun b0 _ _ _ _ e2 l2 h2 a2 h1 h2v => by rw [hgetF] at h1; cases h1; exact hnot_same_bv e2 l2 h2 a2 h2v)]
        have hexp_u : expandTopPow stF u c1 t1 = (b, e * c1) :: t1 := by unfold expandTopPow; rw [hgetF]
        rw [hexp_u]
        by_cases hq0 : q = 0
        · rw [hq0] at h1
          have hpr0 : powRepeat st (some b) 0 = (st, none, 1) := rfl
          rw [hpr0] at h1; cases h1
          have hpc0 : powConcat st3 none (some pB) = (st3, some pB, 1) := rfl
          rw [hpc0] at h4; cases h4
          have hp_eq : pB = p := Option.some.inj hpref_eq; subst pB
          have hidx_rem : idx = rem := by rw [← hdiv, hq0, Nat.zero_mul, Nat.zero_add]
          have hih := ih st2 stF b rem hwf2 hint2 hb2 (by omega) hrem_pos (by omega)
            hwfF (by rw [h3]; exact hext3F) p (by rw [h3]) (e * c1) t1 v c2 acc (work + 2) (fuel - 1)
            (by omega) hs2 (by omega)
          rcases hih with ⟨w, hw_eq, hw_le⟩
          rw [← hidx_rem] at hw_eq
          exact ⟨w, hw_eq, by omega⟩
        · have hq_pos : 1 ≤ q := by
            cases hq_eq : q with
            | zero => exact False.elim (hq0 hq_eq)
            | succ _ => omega
          rcases hlp_of_pos hq_pos with ⟨lpId, hlp_eq, hu_lp, hlp_cases⟩
          rcases hcat_of_lp lpId hlp_eq hu_lp with ⟨lc, hc, aoc, hgetpF⟩
          have hlpId3 : lpId < st3.length := by
            have := ropeValid_extends hext13 hlp1_v; rw [hlp_eq] at this; exact this
          have hlpIdF : lpId < stF.length := Nat.lt_of_lt_of_le hlpId3 hext3F.1
          have hs_eq : v = p ∧ c2 = 1 := by
            rcases hs2 with h' | ⟨_, _, _, _, _, hgp, _⟩
            · cases h'; exact ⟨rfl, rfl⟩
            · rw [hgetpF] at hgp; cases hgp
          rcases hs_eq with ⟨hv_eq, hc2_eq⟩
          subst v; subst hc2_eq
          have hlt_bp : entryLen stF b < entryLen stF p := by
            have hq1 : 1 * lb ≤ q * lb := Nat.mul_le_mul_right lb hq_pos
            rw [hlbF_lb, hlen_p, ← hdiv]; omega
          -- Step 2: expand `p = .cat lpId pB`
          have hf2 : fuel - 1 = (fuel - 2) + 1 := by omega
          rw [hf2, powLCP_step_expand_right hwfF hbF hpF hlt_bp (fun _ _ _ _ _ _ _ _ _ _ h2 => by
            rw [hgetpF] at h2; cases h2)]
          have hexp_p : expandTopPow stF p 1 [] = [(lpId, 1), (pB, 1)] := by
            unfold expandTopPow; rw [hgetpF]; rfl
          rw [hexp_p]
          -- Step 3-4: unwrap `lpId` (if `q ≥ 2`) and skip `q` copies of `b` in 1 step!
          rcases hlp_cases with ⟨hlp_b, hq1⟩ | ⟨lq, hq_n, aoq, hgetlpF, hq2⟩
          · subst lpId
            have hf3 : fuel - 2 = (fuel - 3) + 1 := by omega
            rw [hf3, powLCP_step_eq]; dsimp only
            rw [show min (e * c1) 1 = 1 by omega, if_pos (by omega), if_neg (by omega), Nat.one_mul, hlbF]
            have hih := ih st2 stF b rem hwf2 hint2 hb2 (by omega) hrem_pos (by omega)
              hwfF (by rw [h3]; exact hext3F) pB (by rw [h3]) (e * c1 - 1) t1 pB 1 (acc + lb) (work + 6) (fuel - 3)
              (by omega) (Or.inl rfl) (by omega)
            rcases hih with ⟨w, hw_eq, hw_le⟩
            rw [show acc + lb + rem = acc + idx by rw [← hdiv, hq1, Nat.one_mul]; omega] at hw_eq
            exact ⟨w, hw_eq, by omega⟩
          · have hlt_blp : entryLen stF b < entryLen stF lpId := powLCP_not_same_pow_of_lt hwfF hlpIdF hgetlpF
            have hf3 : fuel - 2 = (fuel - 4) + 1 + 1 := by omega
            rw [hf3, powLCP_step_expand_right hwfF hbF hlpIdF hlt_blp (fun _ _ _ _ _ _ _ _ _ h1 _ => by
              unfold entryIsPow at hb_npF; rw [h1] at hb_npF; cases hb_npF)]
            have hexp_lp : expandTopPow stF lpId 1 [(pB, 1)] = [(b, q), (pB, 1)] := by
              unfold expandTopPow; rw [hgetlpF]; dsimp only; rw [Nat.mul_one]
            rw [hexp_lp, powLCP_step_eq]; dsimp only
            rw [show min (e * c1) q = q by omega, if_pos (by omega), if_neg (by omega), hlbF]
            have hih := ih st2 stF b rem hwf2 hint2 hb2 (by omega) hrem_pos (by omega)
              hwfF (by rw [h3]; exact hext3F) pB (by rw [h3]) (e * c1 - q) t1 pB 1 (acc + q * lb) (work + 8) (fuel - 4)
              (by omega) (Or.inl rfl) (by omega)
            rcases hih with ⟨w, hw_eq, hw_le⟩
            rw [show acc + q * lb + rem = acc + idx by rw [← hdiv]; omega] at hw_eq
            exact ⟨w, hw_eq, by omega⟩

/-- **Headline LCP Theorem (`powLCPTopDown_splitPrefix_O_H`)**:
    For ANY canonical rope `r` of height `H = ropeHeight st r` and ANY `idx ≤ ropeLen st r`,
    if `(st', pref, _, _) = powSplit st r idx`, then `powLCPTopDown st' r pref` ALWAYS terminates
    with exact `some (idx, w)`, `idx = listLCPNat (evalRope st' r) (evalRope st' pref)`,
    `0` store mutations, and `w ≤ 20 * (H + 1) + 4` (`O(H_pow)` RAM)! -/
theorem powLCPTopDown_splitPrefix_O_H {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (r : PowRope) (hr : RopeValid st r) (idx : Nat) (hidx : idx ≤ ropeLen st r) :
    let sp := powSplit st r idx
    ∃ w, powLCPTopDown sp.1 r sp.2.1 = some (idx, w) ∧
      idx = listLCPNat (evalRope sp.1 r) (evalRope sp.1 sp.2.1) ∧
      w ≤ 20 * (ropeHeight st r + 1) + 4 := by
  have hsp := powSplit_spec hwf hint r hr idx
  cases r with
  | none =>
    have h0 : idx = 0 := by simp only [ropeLen] at hidx; omega
    subst h0; exact ⟨1, rfl, rfl, by omega⟩
  | some u =>
    by_cases h0 : idx = 0
    · subst h0
      have hsp0 : powSplit st (some u) 0 = (st, none, some u, 2) := by unfold powSplit; rfl
      rw [hsp0]; exact ⟨1, rfl, (listLCPNat_nil_right _).symm, by omega⟩
    · by_cases hge : entryLen st u ≤ idx
      · have heq : idx = entryLen st u := by simp only [ropeLen] at hidx; omega
        have hsp1 : powSplit st (some u) idx = (st, some u, none, 2) := by
          unfold powSplit; dsimp only; rw [if_neg (nat_beq_ne h0), if_pos hge]
        rw [hsp1]; dsimp only
        unfold powLCPTopDown powLCPTopDownWithBudget
        let bud := 16 * (max (ropeHeight st (some u)) (ropeHeight st (some u)) + 1) + 8
        have hbud : bud = (bud - 1) + 1 := by dsimp only [bud]; omega
        change ∃ w, powLCPTopDownFuel bud st [(u, 1)] [(u, 1)] 0 0 = some (idx, w) ∧ _
        rw [hbud, powLCP_step_eq]; dsimp only
        rw [show min 1 1 = 1 from rfl, if_neg (by omega),
            powLCPTopDownFuel_nil_left, Nat.zero_add, Nat.one_mul, ← heq]
        refine ⟨3, rfl, ?_, by omega⟩
        rw [listLCPNat_self]
        change idx = (evalEntry st u).length
        rw [← entryLen_eq_evalEntry_length hwf hr, heq]
      · have hsp2 : powSplit st (some u) idx = powSplitNodeFuel (entryHeight st u + 1) st u idx := by
          unfold powSplit; dsimp only; rw [if_neg (nat_beq_ne h0), if_neg hge]
        rcases powSplitNodeFuel_pref_isSome (entryHeight st u + 1) st u idx hwf hint hr
          (Nat.lt_succ_self _) (by omega) (by omega) with ⟨p, hp⟩
        rw [hsp2] at hsp ⊢
        have hres := powLCPTopDownFuel_split_O_H (entryHeight st u + 1) st
          (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 u idx
          hwf hint hr (Nat.lt_succ_self _) (by omega) (by omega)
          hsp.1 (powStoreExtends_refl _) p hp 1 [] p 1 0 0
          (16 * (max (ropeHeight (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 (some u))
                     (ropeHeight (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 (some p)) + 1) + 8)
          (Nat.le_refl 1) (Or.inl rfl)
          (by
            have hhu' : ropeHeight (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 (some u) = entryHeight st u :=
              entryHeight_extends hsp.2.2.1 hr
            omega)
        rcases hres with ⟨w, hw_eq, hw_le⟩
        refine ⟨w, ?_, ?_, by change w ≤ 20 * (entryHeight st u + 1) + 4; omega⟩
        · unfold powLCPTopDown powLCPTopDownWithBudget
          rw [hp]; dsimp only
          rw [Nat.zero_add] at hw_eq; exact hw_eq
        · have hl := powLCPTopDown_uncond_sound hsp.1
            (16 * (max (ropeHeight (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 (some u))
                       (ropeHeight (powSplitNodeFuel (entryHeight st u + 1) st u idx).1 (some p)) + 1) + 8)
            (some u) (some p) (ropeValid_extends hsp.2.2.1 hr)
            (by rw [← hp]; exact hsp.2.2.2.1)
            (by unfold powLCPTopDownWithBudget; rw [Nat.zero_add] at hw_eq; exact hw_eq)
          rw [hp]; exact hl.1

/-! ### Part 3.5: Exact Thompson-`F` Dyadic Primitives (`powTrailingOnes`, `powStripTrailingOnes`, `powCompareToOne`) -/

/-- Exact `O(H_pow)` trailing-`1`s counter (ZERO branching, ZERO store allocations!). -/
def powTrailingOnesFuel : Nat → PowStore → Nat → Nat × Nat
  | 0, _, _ => (0, 1)
  | f + 1, st, u =>
    if entryAllOne st u then (entryLen st u, 1)
    else
      match st.nodes[u]? with
      | some (.leaf _) => (0, 1)
      | some (.cat l r _ _ _) =>
        if entryAllOne st r then
          let (cntL, wL) := powTrailingOnesFuel f st l
          (cntL + entryLen st r, wL + 2)
        else
          let (cntR, wR) := powTrailingOnesFuel f st r
          (cntR, wR + 2)
      | some (.pow b _ _ _ _) =>
        let (cntB, wB) := powTrailingOnesFuel f st b
        (cntB, wB + 2)
      | none => (0, 1)

def powTrailingOnes (st : PowStore) (r : PowRope) : Nat × Nat :=
  match r with
  | none => (0, 1)
  | some u => powTrailingOnesFuel (entryHeight st u + 1) st u

theorem powTrailingOnesFuel_spec : ∀ (f : Nat) (st : PowStore) (u : Nat),
    PowStoreWF st → u < st.length → entryHeight st u < f →
    (powTrailingOnesFuel f st u).1 = trailingOnesCount (evalEntry st u) ∧
    (powTrailingOnesFuel f st u).2 ≤ 2 * entryHeight st u + 1 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; omega
  | succ f' ih =>
    intro st u hwf hu hht
    have hcoh := powStore_node_coherence hwf u hu
    have hao_eq : entryAllOne st u = allOneList (evalEntry st u) := hcoh.2.2.2
    have hstep : powTrailingOnesFuel (f' + 1) st u =
        if entryAllOne st u then (entryLen st u, 1)
        else
          match st.nodes[u]? with
          | some (.leaf _) => (0, 1)
          | some (.cat l r _ _ _) =>
            if entryAllOne st r then
              let (cntL, wL) := powTrailingOnesFuel f' st l
              (cntL + entryLen st r, wL + 2)
            else
              let (cntR, wR) := powTrailingOnesFuel f' st r
              (cntR, wR + 2)
          | some (.pow b _ _ _ _) =>
            let (cntB, wB) := powTrailingOnesFuel f' st b
            (cntB, wB + 2)
          | none => (0, 1) := rfl
    rw [hstep]
    by_cases hao : entryAllOne st u = true
    · rw [if_pos hao]; dsimp only
      rw [hao] at hao_eq
      refine ⟨?_, by omega⟩
      rw [entryLen_eq_evalEntry_length hwf hu, trailingOnesCount_allOne hao_eq.symm]
    · rw [if_neg hao]
      have hao_f : entryAllOne st u = false := by cases h : entryAllOne st u with | false => rfl | true => exact False.elim (hao h)
      have hget : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
      have hnd := hwf u hu
      rw [hget]
      cases hnode : st.nodes[u] with
      | leaf c =>
        rw [hnode] at hget
        have hne1 : (c == 1) = false := by unfold entryAllOne at hao_f; rw [hget] at hao_f; exact hao_f
        rw [evalEntry_leaf hget]; dsimp only
        refine ⟨?_, by omega⟩
        unfold trailingOnesCount allOneList; rw [if_pos rfl, if_neg (by rw [hne1]; decide)]; rfl
      | cat l r len ht ao =>
        rw [hnode] at hnd hget
        rcases hnd with ⟨hl_lt, hr_lt, _, hht_u, _⟩
        have hl_st := Nat.lt_trans hl_lt hu
        have hr_st := Nat.lt_trans hr_lt hu
        have hhu : entryHeight st u = max (entryHeight st l) (entryHeight st r) + 1 := by
          unfold entryHeight; rw [hget]; exact hht_u
        have haor_eq : entryAllOne st r = allOneList (evalEntry st r) := (powStore_node_coherence hwf r hr_st).2.2.2
        rw [evalEntry_cat hwf hu hget]; dsimp only
        by_cases haor : entryAllOne st r = true
        · rw [if_pos haor]
          have hrec := ih st l hwf hl_st (by omega)
          rcases hq : powTrailingOnesFuel f' st l with ⟨cntL, wL⟩
          rw [hq] at hrec; dsimp only at hrec ⊢
          rw [haor] at haor_eq
          refine ⟨?_, by omega⟩
          rw [hrec.1, entryLen_eq_evalEntry_length hwf hr_st,
              trailingOnesCount_append_of_allOne _ _ haor_eq.symm]
        · rw [if_neg haor]
          have haor_f : entryAllOne st r = false := by cases h : entryAllOne st r with | false => rfl | true => exact False.elim (haor h)
          have hrec := ih st r hwf hr_st (by omega)
          rcases hq : powTrailingOnesFuel f' st r with ⟨cntR, wR⟩
          rw [hq] at hrec; dsimp only at hrec ⊢
          rw [haor_f] at haor_eq
          refine ⟨?_, by omega⟩
          rw [hrec.1, trailingOnesCount_append_of_not_allOne _ _ haor_eq.symm]
      | pow b e len ht ao =>
        rw [hnode] at hnd hget
        rcases hnd with ⟨hb_lt, he2, _, _, hht_u, hao_u⟩
        have hb_st := Nat.lt_trans hb_lt hu
        have hhu : entryHeight st u = entryHeight st b + 1 := by
          unfold entryHeight; rw [hget]; exact hht_u
        have haob_f : allOneList (evalEntry st b) = false := by
          rw [← (powStore_node_coherence hwf b hb_st).2.2.2]
          unfold entryAllOne at hao_f; rw [hget] at hao_f; dsimp only [PowEntry.allOne] at hao_f
          rw [← hao_u]; exact hao_f
        have hrec := ih st b hwf hb_st (by omega)
        dsimp only
        rcases hq : powTrailingOnesFuel f' st b with ⟨cntB, wB⟩
        rw [hq] at hrec; dsimp only at hrec ⊢
        rw [evalEntry_pow hwf hu hget]
        refine ⟨?_, by omega⟩
        rw [hrec.1, trailingOnesCount_repeatList_of_not_allOne e _ (by omega) haob_f]

theorem powTrailingOnes_spec {st : PowStore} (hwf : PowStoreWF st) (r : PowRope) (hr : RopeValid st r) :
    (powTrailingOnes st r).1 = trailingOnesCount (evalRope st r) ∧
    (powTrailingOnes st r).2 ≤ 2 * ropeHeight st r + 1 := by
  cases r with
  | none => exact ⟨rfl, Nat.le_refl 1⟩
  | some u => exact powTrailingOnesFuel_spec (entryHeight st u + 1) st u hwf hr (Nat.lt_succ_self _)

/-- **Exact `O(H_pow · log |st|)` Trailing-`1` Stripper (`powStripTrailingOnes`)**:
    Strips ALL trailing `1`s (even `2^{2^k}` trailing `1`s inside a `pow`!) in a single
    `powTrailingOnes` + `powSplit`, preserving exact Thompson-`F` dyadic value! -/
def powStripTrailingOnes (st : PowStore) (r : PowRope) : PowStore × PowRope × Nat :=
  let (cnt, w1) := powTrailingOnes st r
  if cnt == 0 then (st, r, w1 + 1)
  else
    let (st', pref, _, w2) := powSplit st r (ropeLen st r - cnt)
    (st', pref, w1 + w2 + 2)

theorem powStripTrailingOnes_spec {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    (r : PowRope) (hr : RopeValid st r) :
    let res := powStripTrailingOnes st r
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
    RopeValid res.1 res.2.1 ∧
    NoTrailingOnes (evalRope res.1 res.2.1) ∧
    (∃ k, evalRope st r = evalRope res.1 res.2.1 ++ List.replicate k 1) ∧
    (AllBits (evalRope st r) →
      AllBits (evalRope res.1 res.2.1) ∧
      (fracPosVal (decBits (evalRope res.1 res.2.1))).eqVal (fracPosVal (decBits (evalRope st r)))) ∧
    ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
    res.1.length ≤ st.length + 4 * ropeHeight st r + 2 ∧
    res.2.2 ≤ splitWorkBudget st.length (ropeHeight st r) + 2 * ropeHeight st r + 3 := by
  have htr := powTrailingOnes_spec hwf r hr
  have hspec := trailingOnesCount_spec (evalRope st r)
  have hlen := ropeLen_eq_evalRope_length hwf hr
  unfold powStripTrailingOnes
  rcases ht : powTrailingOnes st r with ⟨cnt, w1⟩
  rw [ht] at htr; dsimp only at htr ⊢
  rcases htr with ⟨hcnt_eq, hw1_le⟩
  by_cases hc0 : cnt = 0
  · rw [if_pos (nat_beq_true hc0)]; dsimp only
    have htake : (evalRope st r).take ((evalRope st r).length - trailingOnesCount (evalRope st r)) = evalRope st r := by
      rw [← hcnt_eq, hc0, Nat.sub_zero, List.take_length]
    rw [htake] at hspec
    refine ⟨hwf, hint, powStoreExtends_refl st, hr, hspec.2,
            ⟨0, by rw [List.replicate_zero, List.append_nil]⟩,
            fun hb => ⟨hb, DyadPos.eqVal_refl _⟩,
            Nat.le_succ _, by omega, ?_⟩
    unfold splitWorkBudget
    have h1 : 1 * 18 ≤ (ropeHeight st r + 1) * (4 * internBudget (st.length + 4 * ropeHeight st r + 2) + 18) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · rw [if_neg (nat_beq_ne hc0)]
    have hsp := powSplit_spec hwf hint r hr (ropeLen st r - cnt)
    rcases hs : powSplit st r (ropeLen st r - cnt) with ⟨st', pref, suff, w2⟩
    rw [hs] at hsp; dsimp only at hsp ⊢
    rcases hsp with ⟨hwf', hint', hext', hpref', _, hev_pref, _, hht_pref, _, hlen', hw2⟩
    rw [hlen, hcnt_eq] at hev_pref
    refine ⟨hwf', hint', hext', hpref', ?_, ⟨cnt, ?_⟩, ?_, hht_pref, hlen', by omega⟩
    · rw [hev_pref]; exact hspec.2
    · rw [hev_pref, hcnt_eq]; exact hspec.1
    · intro hb
      refine ⟨by rw [hev_pref]; exact allBits_take hb _, ?_⟩
      have heq_xs := hspec.1
      rw [← hev_pref] at heq_xs
      have hdv : (fracPosVal (decBits (evalRope st r))).eqVal (fracPosVal (decBits (evalRope st' pref))) := by
        rw [heq_xs, decBits_append, decBits_replicate_one]
        exact fracPosVal_append_replicate_true _ _
      exact DyadPos.eqVal_symm hdv

def evalPowBitDyadic (st : PowStore) (x : PowBitDyadic) : DyadPos :=
  (fracPosVal (decBits (evalRope st x.frac))).addNat x.slot

/-- **Exact `O(1)` (`≤ O(H_pow)`) Thompson-`F` Comparison to `1` (`powCompareToOne`)**:
    Works on EVERY `AllBits` `PowBitDyadic` (even unstripped `1^{2^{2^k}}`!) in `≤ 2` RAM steps! -/
def powCompareToOne (st : PowStore) (x : PowBitDyadic) : Int × Nat :=
  if 0 < x.slot then (1, 1)
  else if ropeAllOne st x.frac then (0, 2)
  else (-1, 2)

theorem powCompareToOne_spec {st : PowStore} (hwf : PowStoreWF st)
    (x : PowBitDyadic) (hv : RopeValid st x.frac) (hb : AllBits (evalRope st x.frac)) :
    let res := powCompareToOne st x
    (res.1 = 1 ↔ DyadPos.one.ltVal (evalPowBitDyadic st x)) ∧
    (res.1 = 0 ↔ (evalPowBitDyadic st x).eqVal DyadPos.one) ∧
    (res.1 = -1 ↔ (evalPowBitDyadic st x).ltVal DyadPos.one) ∧
    res.2 ≤ 2 := by
  unfold powCompareToOne evalPowBitDyadic
  let fp := fracPosVal (decBits (evalRope st x.frac))
  have hfp_pos : 0 < fp.num := fracPosVal_pos _
  have hfp_le : fp.num ≤ 2 ^ fp.exp := by
    have h := fracPosVal_le_one (decBits (evalRope st x.frac))
    unfold DyadPos.leVal DyadPos.one at h
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at h; exact h
  by_cases hsl : 0 < x.slot
  · rw [if_pos hsl]; dsimp only
    have hgt : DyadPos.one.ltVal (fp.addNat x.slot) := by
      unfold DyadPos.ltVal DyadPos.one DyadPos.addNat; dsimp only
      simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      have hm : 1 * 2 ^ fp.exp ≤ x.slot * 2 ^ fp.exp := Nat.mul_le_mul_right _ hsl
      omega
    refine ⟨⟨fun _ => hgt, fun _ => rfl⟩,
            ⟨fun h => False.elim (by omega), fun h => False.elim (by
              unfold DyadPos.ltVal at hgt; unfold DyadPos.eqVal at h; dsimp only [fp] at hgt; omega)⟩,
            ⟨fun h => False.elim (by omega), fun h => False.elim (by
              unfold DyadPos.ltVal at hgt h; dsimp only [fp] at hgt; omega)⟩,
            by omega⟩
  · have hs0 : x.slot = 0 := by omega
    rw [if_neg hsl]
    have hadd0 : fp.addNat x.slot = fp := by
      unfold DyadPos.addNat; rw [hs0, Nat.zero_mul, Nat.zero_add]
    have hao_iff : ropeAllOne st x.frac = true ↔ fp.eqVal DyadPos.one := by
      rw [ropeAllOne_eq_allOneList hwf hv, ← decBits_all_true_iff_allOne hb, ← fracPosVal_eq_one_iff_all_true]
    by_cases hao : ropeAllOne st x.frac = true
    · rw [if_pos hao]; dsimp only
      have heq1 : (fp.addNat x.slot).eqVal DyadPos.one := by rw [hadd0]; exact hao_iff.mp hao
      refine ⟨⟨fun h => False.elim (by omega), fun h => False.elim (by
                unfold DyadPos.ltVal at h; unfold DyadPos.eqVal at heq1; dsimp only [fp] at heq1; omega)⟩,
              ⟨fun _ => heq1, fun _ => rfl⟩,
              ⟨fun h => False.elim (by omega), fun h => False.elim (by
                unfold DyadPos.ltVal at h; unfold DyadPos.eqVal at heq1; dsimp only [fp] at heq1; omega)⟩,
              Nat.le_refl 2⟩
    · rw [if_neg hao]; dsimp only
      have hne1 : ¬ fp.eqVal DyadPos.one := fun h => hao (hao_iff.mpr h)
      have hlt1 : (fp.addNat x.slot).ltVal DyadPos.one := by
        rw [hadd0]; unfold DyadPos.ltVal DyadPos.one; unfold DyadPos.eqVal DyadPos.one at hne1
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at hne1 ⊢
        omega
      refine ⟨⟨fun h => False.elim (by omega), fun h => False.elim (by
                unfold DyadPos.ltVal at h hlt1; dsimp only [fp] at hlt1; omega)⟩,
              ⟨fun h => False.elim (by omega), fun h => False.elim (by
                unfold DyadPos.ltVal at hlt1; unfold DyadPos.eqVal at h; dsimp only [fp] at hlt1; omega)⟩,
              ⟨fun _ => hlt1, fun _ => rfl⟩,
              Nat.le_refl 2⟩

/-! ### Headline Theorem 1 (`theorem_powDetLC_primitives_sound_and_height_cost`) -/

/-- **HEADLINE THEOREM 1 (`theorem_powDetLC_primitives_sound_and_height_cost`)**:
    Complete constructive soundness AND `O(H_pow · polylog)` RAM cost certificate for ALL
    `PowDetLC` primitives (`powRepeat`, `powConcat`, `powSplit`, `powCharAt`, `powLCPTopDown`,
    `powTrailingOnes`, `powStripTrailingOnes`, and `powCompareToOne`)! -/
theorem theorem_powDetLC_primitives_sound_and_height_cost :
    -- (1) `powRepeat`: nested power merging (`ΔH = 0` on existing `pow`, `ΔH ≤ 1` overall) in `O(log |st|)` RAM!
    (∀ st r e, PowStoreWF st → PowStoreInterned st → RopeValid st r →
      let res := powRepeat st r e
      PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧ RopeValid res.1 res.2.1 ∧
      evalRope res.1 res.2.1 = repeatList e (evalRope st r) ∧
      ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
      res.2.2 ≤ internBudget st.length + 2) ∧
    -- (2) `powConcat`: coalesces adjacent identical bases `pow b e1 ++ pow b e2 = pow b (e1 + e2)` in `O(log |st|)` RAM!
    (∀ st r1 r2, PowStoreWF st → PowStoreInterned st → RopeValid st r1 → RopeValid st r2 →
      let res := powConcat st r1 r2
      PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧ RopeValid res.1 res.2.1 ∧
      evalRope res.1 res.2.1 = evalRope st r1 ++ evalRope st r2 ∧
      ropeHeight res.1 res.2.1 ≤ max (ropeHeight st r1) (ropeHeight st r2) + 1 ∧
      res.2.2 ≤ internBudget st.length + 3) ∧
    -- (3) `powSplit`: div/mod power splitting with `ΔH ≤ 1` in `O((H_pow + 1) · log(|st| + H_pow + 2))` RAM!
    (∀ st r idx, PowStoreWF st → PowStoreInterned st → RopeValid st r →
      let res := powSplit st r idx
      PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧
      RopeValid res.1 res.2.1 ∧ RopeValid res.1 res.2.2.1 ∧
      evalRope res.1 res.2.1 = (evalRope st r).take idx ∧
      evalRope res.1 res.2.2.1 = (evalRope st r).drop idx ∧
      ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
      ropeHeight res.1 res.2.2.1 ≤ ropeHeight st r + 1 ∧
      res.2.2.2 ≤ splitWorkBudget st.length (ropeHeight st r)) ∧
    -- (4) `powLCPTopDown`: unconditional soundness + `O(1)` same-base power skipping + `O(H_pow)` split-prefix LCP (0 allocs)!
    ((∀ st budget r1 r2 lcp w, PowStoreWF st → RopeValid st r1 → RopeValid st r2 →
        powLCPTopDownWithBudget budget st r1 r2 = some (lcp, w) →
        lcp = listLCPNat (evalRope st r1) (evalRope st r2) ∧ w ≤ 4 * budget + 2) ∧
     (∀ st u1 u2 b e1 e2 len1 ht1 len2 ht2 ao1 ao2, PowStoreWF st → u1 < st.length → u2 < st.length →
        st.nodes[u1]? = some (.pow b e1 len1 ht1 ao1) → st.nodes[u2]? = some (.pow b e2 len2 ht2 ao2) →
        ∃ w, powLCPTopDown st (some u1) (some u2) = some (min e1 e2 * entryLen st b, w) ∧
          min e1 e2 * entryLen st b = listLCPNat (evalEntry st u1) (evalEntry st u2) ∧ w ≤ 4) ∧
     (∀ st r idx, PowStoreWF st → PowStoreInterned st → RopeValid st r → idx ≤ ropeLen st r →
        let sp := powSplit st r idx
        ∃ w, powLCPTopDown sp.1 r sp.2.1 = some (idx, w) ∧
          idx = listLCPNat (evalRope sp.1 r) (evalRope sp.1 sp.2.1) ∧
          w ≤ 20 * (ropeHeight st r + 1) + 4)) ∧
    -- (5) Thompson-`F` Dyadic Primitives (`powCompareToOne` in `O(1)` & `powStripTrailingOnes` in `O(H_pow · log |st|)`)!
    ((∀ st x, PowStoreWF st → RopeValid st x.frac → AllBits (evalRope st x.frac) →
        let res := powCompareToOne st x
        (res.1 = 1 ↔ DyadPos.one.ltVal (evalPowBitDyadic st x)) ∧
        (res.1 = 0 ↔ (evalPowBitDyadic st x).eqVal DyadPos.one) ∧
        (res.1 = -1 ↔ (evalPowBitDyadic st x).ltVal DyadPos.one) ∧ res.2 ≤ 2) ∧
     (∀ st r, PowStoreWF st → PowStoreInterned st → RopeValid st r →
        let res := powStripTrailingOnes st r
        PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧ PowStoreExtends st res.1 ∧ RopeValid res.1 res.2.1 ∧
        NoTrailingOnes (evalRope res.1 res.2.1) ∧
        (∃ k, evalRope st r = evalRope res.1 res.2.1 ++ List.replicate k 1) ∧
        ropeHeight res.1 res.2.1 ≤ ropeHeight st r + 1 ∧
        res.2.2 ≤ splitWorkBudget st.length (ropeHeight st r) + 2 * ropeHeight st r + 3)) := by
  refine ⟨fun st r e hwf hint hr => ?_, fun st r1 r2 hwf hint h1 h2 => ?_,
          fun st r idx hwf hint hr => ?_,
          ⟨fun st bud r1 r2 lcp w hwf h1 h2 h => powLCPTopDown_uncond_sound hwf bud r1 r2 h1 h2 h,
           fun st u1 u2 b e1 e2 l1 h1 l2 h2 a1 a2 hwf hu1 hu2 g1 g2 =>
             powLCPTopDown_sameBase_O_1 hwf hu1 hu2 g1 g2,
           fun st r idx hwf hint hr hidx => powLCPTopDown_splitPrefix_O_H hwf hint r hr idx hidx⟩,
          ⟨fun st x hwf hv hb => powCompareToOne_spec hwf x hv hb,
           fun st r hwf hint hr => ?_⟩⟩
  · have h := powRepeat_spec hwf hint r hr e
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · have h := powConcat_spec hwf hint r1 r2 h1 h2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · have h := powSplit_spec hwf hint r hr idx
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · have h := powStripTrailingOnes_spec hwf hint r hr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-! ============================================================================
    SECTION 4: Exponential Height Separation Over Plain `DetLC` &
               `66C` Tri-Linear Conjecture A Bridge Collapse
    ============================================================================ -/

/-! ### Part 4.1: Plain Bounded-Fanout `DetLC` Height Lower Bounds -/

mutual
  def plainEval {α : Type} : PlainDetLCNode α → List α
    | .leaf c => [c]
    | .blk ch => plainEvalList ch
  def plainEvalList {α : Type} : List (PlainDetLCNode α) → List α
    | [] => []
    | t :: ts => plainEval t ++ plainEvalList ts
end

mutual
  def plainHeight {α : Type} : PlainDetLCNode α → Nat
    | .leaf _ => 0
    | .blk ch => plainMaxHeight ch + 1
  def plainMaxHeight {α : Type} : List (PlainDetLCNode α) → Nat
    | [] => 0
    | t :: ts => max (plainHeight t) (plainMaxHeight ts)
end

mutual
  def PlainWF {α : Type} (F : Nat) : PlainDetLCNode α → Prop
    | .leaf _ => True
    | .blk ch => 1 ≤ ch.length ∧ ch.length ≤ F ∧ PlainWFList F ch
  def PlainWFList {α : Type} (F : Nat) : List (PlainDetLCNode α) → Prop
    | [] => True
    | t :: ts => PlainWF F t ∧ PlainWFList F ts
end

/-- Core counting lower bound: ANY plain `DetLC` tree of fanout `≤ F` and height `H`
    evaluates to a string of length at most `F ^ H`! -/
theorem plainDetLC_len_le_pow_height {α : Type} {F : Nat} (hF : 1 ≤ F) :
    ∀ t : PlainDetLCNode α, PlainWF F t → (plainEval t).length ≤ F ^ plainHeight t := by
  intro t
  induction t using PlainDetLCNode.rec
    (motive_2 := fun ts => PlainWFList F ts → (plainEvalList ts).length ≤ ts.length * F ^ plainMaxHeight ts) with
  | leaf c =>
    intro _; simp only [plainEval, List.length_singleton, plainHeight, Nat.pow_zero]; exact Nat.le_refl 1
  | blk ch ih =>
    intro ⟨_, hleF, hwf⟩
    have hch := ih hwf
    simp only [plainEval, plainHeight, Nat.pow_succ]
    have hm : ch.length * F ^ plainMaxHeight ch ≤ F * F ^ plainMaxHeight ch := Nat.mul_le_mul_right _ hleF
    rw [Nat.mul_comm F _] at hm
    exact Nat.le_trans hch hm
  | nil =>
    simp only [plainEvalList, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons hd tl ih1 ih2 =>
    rename_i hcons
    rcases hcons with ⟨hw1, hw2⟩
    have h1 := ih1 hw1; have h2 := ih2 hw2
    simp only [plainEvalList, List.length_append, List.length_cons, plainMaxHeight]
    have hp1 : F ^ plainHeight hd ≤ F ^ max (plainHeight hd) (plainMaxHeight tl) :=
      Nat.pow_le_pow_right hF (Nat.le_max_left _ _)
    have hp2 : F ^ plainMaxHeight tl ≤ F ^ max (plainHeight hd) (plainMaxHeight tl) :=
      Nat.pow_le_pow_right hF (Nat.le_max_right _ _)
    have hm2 := Nat.mul_le_mul_left tl.length hp2
    rw [Nat.succ_mul]; omega

/-- Universal fanout height lower bound: if `1 ≤ F ≤ 2 ^ B`, EVERY plain `DetLC` tree
    evaluating to `xs` satisfies `natLog2 xs.length ≤ B * plainHeight t`! -/
theorem plainDetLC_fanout_height_lower {α : Type} {F B : Nat} (hF : 1 ≤ F) (hFB : F ≤ 2 ^ B)
    (t : PlainDetLCNode α) (hwf : PlainWF F t) :
    natLog2 (plainEval t).length ≤ B * plainHeight t := by
  have hlen := plainDetLC_len_le_pow_height hF t hwf
  have hpow : F ^ plainHeight t ≤ 2 ^ (B * plainHeight t) := by
    have h1 := nat_pow_mono_base (k := plainHeight t) hFB
    rw [← Nat.pow_mul] at h1; exact h1
  have hle : (plainEval t).length ≤ 2 ^ (B * plainHeight t) := Nat.le_trans hlen hpow
  cases hL : (plainEval t).length with
  | zero => simp [natLog2, natLog2Aux]
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    rw [hL] at hle
    exact le_of_pow2_le_pow2 (Nat.le_trans hlow hle)

theorem plainDetLC_binary_height_lower {α : Type} (t : PlainDetLCNode α) (hwf : PlainWF 2 t) :
    natLog2 (plainEval t).length ≤ plainHeight t := by
  have h := plainDetLC_fanout_height_lower (F := 2) (B := 1) (by decide) (by decide) t hwf
  rw [Nat.one_mul] at h; exact h

theorem plainDetLC_cv_height_lower {α : Type} (t : PlainDetLCNode α) (hwf : PlainWF 11 t) :
    natLog2 (plainEval t).length ≤ 4 * plainHeight t :=
  plainDetLC_fanout_height_lower (F := 11) (B := 4) (by decide) (by decide) t hwf

/-- `66C` plain log-length height parameter `H_ll(xs) = natLog2 |xs| + 1`. -/
def plainLogLenHeight {α : Type} (xs : List α) : Nat := natLog2 xs.length + 1

/-! ### Part 4.2: Concrete Power-Tower & Nested-Periodic Families in `PowDetLC` -/

theorem powStoreWF_empty : PowStoreWF PowStore.empty :=
  fun _ hu => False.elim (Nat.not_lt_zero _ hu)

theorem powStoreInterned_empty : PowStoreInterned PowStore.empty :=
  ⟨⟨trivial, trivial, 0, rfl⟩, rfl, fun _ hu => False.elim (Nat.not_lt_zero _ hu), fun _ _ h => by cases h⟩

/-- Base `2`-symbol pattern `[0, 1]` constructed inside `PowStore.empty` (height `1`, length `2`). -/
def powBuild01 : PowStore × PowRope :=
  let (st1, r0, _) := powLeaf PowStore.empty 0
  let (st2, r1, _) := powLeaf st1 1
  let (st3, r01, _) := powConcat st2 r0 r1
  (st3, r01)

theorem powBuild01_spec :
    let (st, r) := powBuild01
    PowStoreWF st ∧ PowStoreInterned st ∧
    ∃ u, r = some u ∧ u < st.length ∧ evalEntry st u = [0, 1] ∧
      entryHeight st u = 1 ∧ entryIsPow st u = false := by
  have h0 := powLeaf_spec powStoreWF_empty powStoreInterned_empty 0
  rcases hl0 : powLeaf PowStore.empty 0 with ⟨st1, r0, w0⟩
  rw [hl0] at h0; dsimp only at h0
  have h1 := powLeaf_spec h0.1 h0.2.1 1
  rcases hl1 : powLeaf st1 1 with ⟨st2, r1, w1⟩
  rw [hl1] at h1; dsimp only at h1
  have hc := powConcat_spec h1.1 h1.2.1 r0 r1 (ropeValid_extends h1.2.2.1 h0.2.2.2.1) h1.2.2.2.1
  rcases hcc : powConcat st2 r0 r1 with ⟨st3, r01, wc⟩
  rw [hcc] at hc; dsimp only at hc
  have hbuild : powBuild01 = (st3, r01) := by unfold powBuild01; rw [hl0]; dsimp only; rw [hl1]; dsimp only; rw [hcc]
  rw [hbuild]; dsimp only
  have hr01 : r01 = some 2 := by
    have h2 : powBuild01.2 = some 2 := rfl
    rw [hbuild] at h2; exact h2
  subst hr01
  have hev : evalEntry st3 2 = [0, 1] := by
    change evalRope st3 (some 2) = [0, 1]
    rw [hc.2.2.2.2.1, evalRope_extends h0.1 h1.2.2.1 h0.2.2.2.1, h0.2.2.2.2.1, h1.2.2.2.2.1]; rfl
  have hht : entryHeight st3 2 = 1 := by
    have h' : ropeHeight powBuild01.1 powBuild01.2 = 1 := rfl
    rw [hbuild] at h'; exact h'
  have hnp : entryIsPow st3 2 = false := by
    have h' : entryIsPow powBuild01.1 2 = false := rfl
    rw [hbuild] at h'; exact h'
  exact ⟨hc.1, hc.2.1, 2, rfl, hc.2.2.2.1, hev, hht, hnp⟩

/-- Reusable height-`≤ 2` power-merging invariant for `powRepeat` with `e ≥ 2`:
    maps `(height ≤ 1 ∧ ¬isPow) ∨ (height ≤ 2 ∧ isPow)` straight into `(height ≤ 2 ∧ isPow)`! -/
private theorem powRepeat_height_le_two {st : PowStore} (hwf : PowStoreWF st) (hint : PowStoreInterned st)
    {u e : Nat} (hu : u < st.length) (he : 2 ≤ e)
    (hinv : (entryHeight st u ≤ 1 ∧ entryIsPow st u = false) ∨
            (entryHeight st u ≤ 2 ∧ entryIsPow st u = true)) :
    let res := powRepeat st (some u) e
    PowStoreWF res.1 ∧ PowStoreInterned res.1 ∧
    ∃ u', res.2.1 = some u' ∧ u' < res.1.length ∧
      evalEntry res.1 u' = repeatList e (evalEntry st u) ∧
      entryHeight res.1 u' ≤ 2 ∧ entryIsPow res.1 u' = true := by
  have hrep := powRepeat_spec hwf hint (some u) hu e
  rcases hpr : powRepeat st (some u) e with ⟨st', r', w⟩
  rw [hpr] at hrep; dsimp only at hrep ⊢
  have hht' : ropeHeight st' r' ≤ 2 := by
    rcases hinv with ⟨h1, _⟩ | ⟨h2, hisp⟩
    · have := hrep.2.2.2.2.2.1; change ropeHeight st' r' ≤ entryHeight st u + 1 at this; omega
    · have := hrep.2.2.2.2.2.2.1 hisp; change ropeHeight st' r' ≤ entryHeight st u at this; omega
  have hgetu : st.nodes[u]? = some st.nodes[u] := list_getElem?_eq_some hu
  have hisp_ex : ∃ u', r' = some u' ∧ entryIsPow st' u' = true := by
    unfold powRepeat at hpr; dsimp only at hpr
    rw [if_neg (nat_beq_ne (by omega)), if_neg (nat_beq_ne (by omega)), hgetu] at hpr
    cases hnu : st.nodes[u] with
    | pow b e1 len1 ht1 ao1 =>
      rw [hnu] at hpr; dsimp only at hpr
      have hnd := hwf u hu; rw [hnu] at hnd
      let ent := PowEntry.pow b (e1 * e) ((e1 * e) * entryLen st b) (entryHeight st b + 1) (entryAllOne st b)
      have he2' : 2 ≤ e1 * e := by have := Nat.mul_le_mul hnd.2.1 he; omega
      have hi := powIntern_spec hwf hint ent ⟨Nat.lt_trans hnd.1 hu, he2', hnd.2.2.1, rfl, rfl, rfl⟩
      rcases hiq : powIntern st ent with ⟨sti, idi, wi⟩
      rw [hiq] at hi; dsimp only [ent] at hiq; rw [hiq] at hpr; cases hpr
      exact ⟨idi, rfl, by unfold entryIsPow; rw [hi.2.2.2.2.1]; rfl⟩
    | leaf _ =>
      rw [hnu] at hpr hgetu; dsimp only at hpr
      have hnp : entryIsPow st u = false := by unfold entryIsPow; rw [hgetu]; rfl
      let ent := PowEntry.pow u e (e * entryLen st u) (entryHeight st u + 1) (entryAllOne st u)
      have hi := powIntern_spec hwf hint ent ⟨hu, he, hnp, rfl, rfl, rfl⟩
      rcases hiq : powIntern st ent with ⟨sti, idi, wi⟩
      rw [hiq] at hi; dsimp only [ent] at hiq; rw [hiq] at hpr; cases hpr
      exact ⟨idi, rfl, by unfold entryIsPow; rw [hi.2.2.2.2.1]; rfl⟩
    | cat _ _ _ _ _ =>
      rw [hnu] at hpr hgetu; dsimp only at hpr
      have hnp : entryIsPow st u = false := by unfold entryIsPow; rw [hgetu]; rfl
      let ent := PowEntry.pow u e (e * entryLen st u) (entryHeight st u + 1) (entryAllOne st u)
      have hi := powIntern_spec hwf hint ent ⟨hu, he, hnp, rfl, rfl, rfl⟩
      rcases hiq : powIntern st ent with ⟨sti, idi, wi⟩
      rw [hiq] at hi; dsimp only [ent] at hiq; rw [hiq] at hpr; cases hpr
      exact ⟨idi, rfl, by unfold entryIsPow; rw [hi.2.2.2.2.1]; rfl⟩
  rcases hisp_ex with ⟨u', rfl, hisp'⟩
  exact ⟨hrep.1, hrep.2.1, u', rfl, hrep.2.2.2.1, hrep.2.2.2.2.1, hht', hisp'⟩

/-- **Family 1 — Double-Exponential Power Tower (`powExpTower k`)**:
    Starts from `[0, 1]` and performs `k` successive `powRepeat _ (2 ^ (2 ^ i))` steps.
    Expanded length is **`2 ^ (2 ^ k)`**, while **`PowDetLC` height is strictly `≤ 2` (`O(1)`)**! -/
def powExpTower : Nat → PowStore × PowRope
  | 0 => powBuild01
  | k + 1 =>
    let (st, r) := powExpTower k
    let (st', r', _) := powRepeat st r (2 ^ (2 ^ k))
    (st', r')

theorem powExpTower_spec (k : Nat) :
    let (st, r) := powExpTower k
    PowStoreWF st ∧ PowStoreInterned st ∧
    ∃ u, r = some u ∧ u < st.length ∧
      (evalEntry st u).length = 2 ^ (2 ^ k) ∧
      ((entryHeight st u ≤ 1 ∧ entryIsPow st u = false) ∨
       (entryHeight st u ≤ 2 ∧ entryIsPow st u = true)) := by
  induction k with
  | zero =>
    have hb := powBuild01_spec
    rcases h0 : powBuild01 with ⟨st, r⟩
    rw [h0] at hb; dsimp only at hb
    rcases hb with ⟨hwf, hint, u, rfl, hu, hev, hht, hnp⟩
    have hstep : powExpTower 0 = (st, some u) := h0
    rw [hstep]; dsimp only
    exact ⟨hwf, hint, u, rfl, hu, by rw [hev]; rfl, Or.inl ⟨by omega, hnp⟩⟩
  | succ k ih =>
    rcases hk : powExpTower k with ⟨st, r⟩
    rw [hk] at ih; dsimp only at ih
    rcases ih with ⟨hwf, hint, u, rfl, hu, hlen, hinv⟩
    have hge2 : 2 ≤ 2 ^ (2 ^ k) := by
      have h2 := nat_pow_mono_exp (a := 2) (by decide) (pow2_pos k)
      rw [Nat.pow_one] at h2; exact h2
    have hr := powRepeat_height_le_two hwf hint hu hge2 hinv
    rcases hpr : powRepeat st (some u) (2 ^ (2 ^ k)) with ⟨st', r', w⟩
    rw [hpr] at hr; dsimp only at hr
    rcases hr with ⟨hwf', hint', u', rfl, hu', hev', hht', hisp'⟩
    have hstep : powExpTower (k + 1) = (st', some u') := by
      unfold powExpTower; rw [hk]; dsimp only; rw [hpr]
    rw [hstep]; dsimp only
    have hlen' : (evalEntry st' u').length = 2 ^ (2 ^ (k + 1)) := by
      rw [hev', repeatList_length, hlen, ← Nat.pow_add,
          show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]
    exact ⟨hwf', hint', u', rfl, hu', hlen', Or.inr ⟨hht', hisp'⟩⟩

/-- **Family 2 — Quadratic-Exponent Power Tower (`powQuadTower k`)**:
    Applies `k` successive `powRepeat _ (2 ^ k)` steps to `[0, 1]`.
    Expanded length is **`2 ^ (k * k + 1)`**, **`PowDetLC` height is `≤ 2` (`O(1)`)**! -/
def powQuadTowerAux (k : Nat) : Nat → PowStore × PowRope
  | 0 => powBuild01
  | m + 1 =>
    let (st, r) := powQuadTowerAux k m
    let (st', r', _) := powRepeat st r (2 ^ k)
    (st', r')

def powQuadTower (k : Nat) : PowStore × PowRope := powQuadTowerAux k k

theorem powQuadTowerAux_spec (k m : Nat) :
    let (st, r) := powQuadTowerAux k m
    PowStoreWF st ∧ PowStoreInterned st ∧
    ∃ u, r = some u ∧ u < st.length ∧
      (evalEntry st u).length = 2 * (2 ^ k) ^ m ∧
      ((entryHeight st u ≤ 1 ∧ entryIsPow st u = false) ∨
       (entryHeight st u ≤ 2 ∧ entryIsPow st u = true)) := by
  induction m with
  | zero =>
    have hb := powBuild01_spec
    rcases h0 : powBuild01 with ⟨st, r⟩
    rw [h0] at hb; dsimp only at hb
    rcases hb with ⟨hwf, hint, u, rfl, hu, hev, hht, hnp⟩
    have hstep : powQuadTowerAux k 0 = (st, some u) := h0
    rw [hstep]; dsimp only
    exact ⟨hwf, hint, u, rfl, hu, by rw [hev, Nat.pow_zero, Nat.mul_one]; rfl, Or.inl ⟨by omega, hnp⟩⟩
  | succ m ih =>
    rcases hm : powQuadTowerAux k m with ⟨st, r⟩
    rw [hm] at ih; dsimp only at ih
    rcases ih with ⟨hwf, hint, u, rfl, hu, hlen, hinv⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hpr1 : powRepeat st (some u) (2 ^ 0) = (st, some u, 1) := rfl
      have hstep : powQuadTowerAux 0 (m + 1) = (st, some u) := by
        unfold powQuadTowerAux; rw [hm]; dsimp only; rw [hpr1]
      rw [hstep]; dsimp only
      refine ⟨hwf, hint, u, rfl, hu, ?_, hinv⟩
      rw [hlen, Nat.pow_succ, Nat.pow_zero, Nat.mul_one]
    · have hge2 : 2 ≤ 2 ^ k := by
        have h2 := nat_pow_mono_exp (a := 2) (by decide) (by omega : 1 ≤ k)
        rw [Nat.pow_one] at h2; exact h2
      have hr := powRepeat_height_le_two hwf hint hu hge2 hinv
      rcases hpr : powRepeat st (some u) (2 ^ k) with ⟨st', r', w⟩
      rw [hpr] at hr; dsimp only at hr
      rcases hr with ⟨hwf', hint', u', rfl, hu', hev', hht', hisp'⟩
      have hstep : powQuadTowerAux k (m + 1) = (st', some u') := by
        unfold powQuadTowerAux; rw [hm]; dsimp only; rw [hpr]
      rw [hstep]; dsimp only
      have hlen' : (evalEntry st' u').length = 2 * (2 ^ k) ^ (m + 1) := by
        rw [hev', repeatList_length, hlen, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (2 ^ k)]
      exact ⟨hwf', hint', u', rfl, hu', hlen', Or.inr ⟨hht', hisp'⟩⟩

theorem powQuadTower_spec (k : Nat) :
    let (st, r) := powQuadTower k
    PowStoreWF st ∧ PowStoreInterned st ∧ RopeValid st r ∧
    (evalRope st r).length = 2 ^ (k * k + 1) ∧ ropeHeight st r ≤ 2 := by
  have h := powQuadTowerAux_spec k k
  unfold powQuadTower
  rcases hq : powQuadTowerAux k k with ⟨st, r⟩
  rw [hq] at h; dsimp only at h ⊢
  rcases h with ⟨hwf, hint, u, rfl, hu, hlen, hinv⟩
  have hht : entryHeight st u ≤ 2 := by rcases hinv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  refine ⟨hwf, hint, hu, ?_, hht⟩
  change (evalEntry st u).length = 2 ^ (k * k + 1)
  rw [hlen, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]

/-- **Family 3 — Non-Collapsing Nested Distinct-Period Family (`nestedPeriodicFamily k`)**:
    `P_0 = [0]`, `P_{i+1} = (P_i ++ [i + 1]) ^ (2 ^ (2 ^ i))`.
    Fresh delimiter `i + 1` prevents flat period collapse — yet **`PowDetLC` height is `≤ 2 * k` (`O(k)`)**
    while expanded length is **`≥ 2 ^ (2 ^ k - 1)`** (plain `DetLC` height `Ω(2 ^ k)`)! -/
def nestedPeriodicFamily : Nat → PowStore × PowRope
  | 0 =>
    let (st, r, _) := powLeaf PowStore.empty 0
    (st, r)
  | i + 1 =>
    let (st1, r1) := nestedPeriodicFamily i
    let (st2, rSep, _) := powLeaf st1 (i + 1)
    let (st3, rBlk, _) := powConcat st2 r1 rSep
    let (st4, rPow, _) := powRepeat st3 rBlk (2 ^ (2 ^ i))
    (st4, rPow)

theorem nestedPeriodicFamily_spec (k : Nat) :
    let (st, r) := nestedPeriodicFamily k
    PowStoreWF st ∧ PowStoreInterned st ∧ RopeValid st r ∧
    2 ^ (2 ^ k - 1) ≤ (evalRope st r).length ∧
    ropeHeight st r ≤ 2 * k := by
  induction k with
  | zero =>
    have h0 := powLeaf_spec powStoreWF_empty powStoreInterned_empty 0
    rcases hl0 : powLeaf PowStore.empty 0 with ⟨st, r, w⟩
    rw [hl0] at h0; dsimp only at h0
    have hstep : nestedPeriodicFamily 0 = (st, r) := by unfold nestedPeriodicFamily; rw [hl0]
    rw [hstep]; dsimp only
    exact ⟨h0.1, h0.2.1, h0.2.2.2.1, by rw [h0.2.2.2.2.1]; decide, by omega⟩
  | succ i ih =>
    rcases hi : nestedPeriodicFamily i with ⟨st1, r1⟩
    rw [hi] at ih; dsimp only at ih
    rcases ih with ⟨hwf1, hint1, hr1, hlen1, hht1⟩
    have hl := powLeaf_spec hwf1 hint1 (i + 1)
    rcases hl_eq : powLeaf st1 (i + 1) with ⟨st2, rSep, wl⟩
    rw [hl_eq] at hl; dsimp only at hl
    have hc := powConcat_spec hl.1 hl.2.1 r1 rSep (ropeValid_extends hl.2.2.1 hr1) hl.2.2.2.1
    rcases hc_eq : powConcat st2 r1 rSep with ⟨st3, rBlk, wc⟩
    rw [hc_eq] at hc; dsimp only at hc
    have hr := powRepeat_spec hc.1 hc.2.1 rBlk hc.2.2.2.1 (2 ^ (2 ^ i))
    rcases hr_eq : powRepeat st3 rBlk (2 ^ (2 ^ i)) with ⟨st4, rPow, wr⟩
    rw [hr_eq] at hr; dsimp only at hr
    have hstep : nestedPeriodicFamily (i + 1) = (st4, rPow) := by
      unfold nestedPeriodicFamily; rw [hi]; dsimp only; rw [hl_eq]; dsimp only; rw [hc_eq]; dsimp only; rw [hr_eq]
    rw [hstep]; dsimp only
    have hev_blk : (evalRope st3 rBlk).length = (evalRope st1 r1).length + 1 := by
      rw [hc.2.2.2.2.1, List.length_append, evalRope_extends hwf1 hl.2.2.1 hr1, hl.2.2.2.2.1]; rfl
    have hev_pow : 2 ^ (2 ^ (i + 1) - 1) ≤ (evalRope st4 rPow).length := by
      rw [hr.2.2.2.2.1, repeatList_length, hev_blk]
      have hge := Nat.mul_le_mul_left (2 ^ (2 ^ i)) (by omega : 2 ^ (2 ^ i - 1) ≤ (evalRope st1 r1).length + 1)
      rw [← Nat.pow_add] at hge
      have hexp : 2 ^ i + (2 ^ i - 1) = 2 ^ (i + 1) - 1 := by have := pow2_pos i; rw [Nat.pow_succ]; omega
      rw [hexp] at hge; exact hge
    have hht_blk : ropeHeight st3 rBlk ≤ 2 * i + 1 := by
      have h1 := hc.2.2.2.2.2.1; rw [ropeHeight_extends hl.2.2.1 hr1, hl.2.2.2.2.2.1] at h1; omega
    exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hev_pow, by omega⟩

/-! ### Part 4.3: Exact `66C` Tri-Linear Conjecture A Bridge Collapse -/

/-- Exact `66C` tri-linear bridge constants (`CubicAndTopDownLCPOnlineOpNet.lean`). -/
def cubicConjALogLogCoeff (B0 : Nat) : Nat :=
  let cB := 6 * natLog2 (2 * B0 + 86) + 39
  26000000000 * (B0 + 19) * cB ^ 2 * (natLog2 cB + 6)

def cubicConjACoeff (B0 : Nat) : Nat := 2 * cubicConjALogLogCoeff B0

def cubicTriLinearBound (B0 n u W H : Nat) : Nat :=
  let NA := n + u + W + H + 1
  cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) * (natLog2 NA + 1) ^ 3

def cubicTriLinearLogLogBound (B0 n u W H : Nat) : Nat :=
  let NA := n + u + W + H + 1
  cubicConjALogLogCoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) *
    (natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1)

/-- **Constant-Height (`H_pow ≤ C`) Bridge Collapse**:
    Plugging ANY constant-height `PowDetLC` family (`H ≤ C`, e.g. `powExpTower k` or
    `powQuadTower k` with `C = 2`) into `66C`'s tri-linear bridge collapses `T_RAM`
    straight down to **`O((n + u) · W · log W · log^3 N)`**! -/
theorem powDetLC_bridge_collapse_const_height (B0 n u W H C : Nat) (hH : H ≤ C) :
    let N := n + u + W + 1
    cubicTriLinearBound B0 n u W H ≤
      (cubicConjACoeff B0 * (C + 1) * (natLog2 (C + 1) + 2) ^ 3) *
        (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3 ∧
    cubicTriLinearLogLogBound B0 n u W H ≤
      (cubicConjALogLogCoeff B0 * (C + 1) * (natLog2 (C + 1) + 2) ^ 3) *
        (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3 := by
  let N := n + u + W + 1
  let NA := n + u + W + H + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNA_eq : NA = N + H := by dsimp only [NA, N]; omega
  have hNA_le : NA ≤ (C + 1) * N := by
    rw [hNA_eq, Nat.add_mul, Nat.one_mul]
    have hmul : C * 1 ≤ C * N := Nat.mul_le_mul_left C hN1
    rw [Nat.mul_one] at hmul; omega
  have hlog_le : natLog2 NA + 1 ≤ (natLog2 (C + 1) + 2) * (natLog2 N + 1) := by
    have h1 := natLog2_mono hNA_le
    have h2 := natLog2_mul_le (C + 1) N
    have hm1 : (natLog2 (C + 1) + 2) * (natLog2 N + 1) =
        (natLog2 (C + 1) + 2) * natLog2 N + (natLog2 (C + 1) + 2) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hm2 : 2 * natLog2 N ≤ (natLog2 (C + 1) + 2) * natLog2 N := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlog3 : (natLog2 NA + 1) ^ 3 ≤ (natLog2 (C + 1) + 2) ^ 3 * (natLog2 N + 1) ^ 3 := by
    rw [← Nat.mul_pow]; exact nat_pow_mono_base hlog_le
  have hlogll : (natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1) ≤
      (natLog2 (C + 1) + 2) ^ 3 * (natLog2 N + 1) ^ 3 := by
    have hle_self : natLog2 (natLog2 NA + 1) + 1 ≤ natLog2 NA + 1 := by
      cases hL : natLog2 NA with
      | zero => decide
      | succ m =>
        have hlow := natLog2_pow_lower (n := m + 1 + 1) (by omega)
        have hlin : ∀ t : Nat, t < 2 ^ t := by
          intro t; induction t with | zero => decide | succ r ihr => rw [Nat.pow_succ]; omega
        have := hlin (natLog2 (m + 1 + 1)); omega
    have hcub : (natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1) ≤ (natLog2 NA + 1) ^ 3 := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hle_self
    exact Nat.le_trans hcub hlog3
  refine ⟨?_, ?_⟩
  · unfold cubicTriLinearBound; dsimp only
    have h1 : (H + 1) * (natLog2 NA + 1) ^ 3 ≤ ((C + 1) * (natLog2 (C + 1) + 2) ^ 3) * (natLog2 N + 1) ^ 3 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hlog3
    have h2 := Nat.mul_le_mul_left (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) h1
    calc cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) * (natLog2 NA + 1) ^ 3
        = (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) * ((H + 1) * (natLog2 NA + 1) ^ 3) := by
          simp only [Nat.mul_assoc]
      _ ≤ (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) *
            (((C + 1) * (natLog2 (C + 1) + 2) ^ 3) * (natLog2 N + 1) ^ 3) := h2
      _ = (cubicConjACoeff B0 * (C + 1) * (natLog2 (C + 1) + 2) ^ 3) *
            (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3 := by ac_rfl
  · unfold cubicTriLinearLogLogBound; dsimp only
    have h1 : (H + 1) * ((natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1)) ≤
        ((C + 1) * (natLog2 (C + 1) + 2) ^ 3) * (natLog2 N + 1) ^ 3 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hlogll
    have h2 := Nat.mul_le_mul_left (cubicConjALogLogCoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) h1
    calc cubicConjALogLogCoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) *
            (natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1)
        = (cubicConjALogLogCoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) *
            ((H + 1) * ((natLog2 NA + 1) ^ 2 * (natLog2 (natLog2 NA + 1) + 1))) := by ac_rfl
      _ ≤ (cubicConjALogLogCoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) *
            (((C + 1) * (natLog2 (C + 1) + 2) ^ 3) * (natLog2 N + 1) ^ 3) := h2
      _ = (cubicConjALogLogCoeff B0 * (C + 1) * (natLog2 (C + 1) + 2) ^ 3) *
            (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3 := by ac_rfl

/-- **General Polylog-Height (`H_pow ≤ cH * (log N + 1)^d`) Bridge Collapse**:
    Covers nested non-collapsing periodic families (`nestedPeriodicFamily k` with `k ≤ natLog2 N + 1`,
    `cH = 2, d = 1`), collapsing `66C` straight down to **`O((n + u) · W · log W · (log N)^(d + 3))`**! -/
theorem powDetLC_bridge_collapse_polylog_height (B0 n u W H cH d : Nat)
    (hH : H ≤ cH * (natLog2 (n + u + W + 1) + 1) ^ d) :
    let N := n + u + W + 1
    let K := natLog2 (1 + cH * 2 ^ d) + d + 3
    cubicTriLinearBound B0 n u W H ≤
      (cubicConjACoeff B0 * (cH + 1) * K ^ 3) *
        (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ (d + 3) := by
  let N := n + u + W + 1
  let NA := n + u + W + H + 1
  let K := natLog2 (1 + cH * 2 ^ d) + d + 3
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNA_eq : NA = N + H := by dsimp only [NA, N]; omega
  have hH' : H ≤ cH * (natLog2 N + 1) ^ d := hH
  have hlog_le_2N : natLog2 N + 1 ≤ 2 * N := by have := natLog2_le_self N; omega
  have hH_poly : H ≤ (cH * 2 ^ d) * N ^ d := by
    have hp := nat_pow_mono_base (k := d) hlog_le_2N
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left cH hp
    rw [← Nat.mul_assoc] at hm; exact Nat.le_trans hH' hm
  have hN_pow_ge1 : 1 ≤ N ^ d := Nat.one_le_pow d N hN1
  have hN_le_Nd1 : N ≤ N ^ (d + 1) := by
    rw [Nat.pow_succ]; have hm := Nat.mul_le_mul_right N hN_pow_ge1; rw [Nat.one_mul] at hm; exact hm
  have hNd_le_Nd1 : N ^ d ≤ N ^ (d + 1) := by
    rw [Nat.pow_succ]; have hm := Nat.mul_le_mul_left (N ^ d) hN1; rw [Nat.mul_one] at hm; exact hm
  have hNA_le : NA ≤ (1 + cH * 2 ^ d) * N ^ (d + 1) := by
    rw [hNA_eq, Nat.add_mul, Nat.one_mul]
    have h2 : (cH * 2 ^ d) * N ^ d ≤ (cH * 2 ^ d) * N ^ (d + 1) := Nat.mul_le_mul_left _ hNd_le_Nd1
    omega
  have hlog_NA : natLog2 NA + 1 ≤ K * (natLog2 N + 1) := by
    have h1 := natLog2_mono hNA_le
    have h2 := natLog2_mul_le (1 + cH * 2 ^ d) (N ^ (d + 1))
    have h3 := natLog2_pow_le N (d + 1)
    have hK_eq : K = (natLog2 (1 + cH * 2 ^ d) + 2) + (d + 1) := by dsimp only [K]; omega
    have hm1 : (natLog2 (1 + cH * 2 ^ d) + 2) * 1 ≤ (natLog2 (1 + cH * 2 ^ d) + 2) * (natLog2 N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at hm1
    have hK_mul : K * (natLog2 N + 1) =
        (natLog2 (1 + cH * 2 ^ d) + 2) * (natLog2 N + 1) + (d + 1) * (natLog2 N + 1) := by
      rw [hK_eq, Nat.add_mul]
    omega
  have hH1 : H + 1 ≤ (cH + 1) * (natLog2 N + 1) ^ d := by
    have hp1 : 1 ≤ (natLog2 N + 1) ^ d := Nat.one_le_pow d _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hlog3 : (natLog2 NA + 1) ^ 3 ≤ K ^ 3 * (natLog2 N + 1) ^ 3 := by
    rw [← Nat.mul_pow]; exact nat_pow_mono_base hlog_NA
  have hprod : (H + 1) * (natLog2 NA + 1) ^ 3 ≤ ((cH + 1) * K ^ 3) * (natLog2 N + 1) ^ (d + 3) := by
    have hm := Nat.mul_le_mul hH1 hlog3; rw [Nat.pow_add]
    calc (H + 1) * (natLog2 NA + 1) ^ 3
        ≤ ((cH + 1) * (natLog2 N + 1) ^ d) * (K ^ 3 * (natLog2 N + 1) ^ 3) := hm
      _ = ((cH + 1) * K ^ 3) * ((natLog2 N + 1) ^ d * (natLog2 N + 1) ^ 3) := by ac_rfl
  unfold cubicTriLinearBound; dsimp only
  have hm := Nat.mul_le_mul_left (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) hprod
  calc cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) * (natLog2 NA + 1) ^ 3
      = (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) *
          ((H + 1) * (natLog2 NA + 1) ^ 3) := by ac_rfl
    _ ≤ (cubicConjACoeff B0 * (n + u + 1) * (W + 1) * natLog2 (W + 2)) *
          (((cH + 1) * K ^ 3) * (natLog2 N + 1) ^ (d + 3)) := hm
    _ = (cubicConjACoeff B0 * (cH + 1) * K ^ 3) *
          (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ (d + 3) := by ac_rfl

/-! ### Headline Theorem 2 (`theorem_powDetLC_exp_height_separation_over_plain_detLC`) -/

/-- **HEADLINE THEOREM 2 (`theorem_powDetLC_exp_height_separation_over_plain_detLC`)**:
    Exponential height separation of `PowDetLC` over plain `DetLC` (binary `F = 2`,
    Cole-Vishkin `F = 11`, and `66C` log-length `H_ll`), PLUS exact collapse of `66C`'s
    tri-linear bridge straight down to **`O((n + u) · W · log W · polylog N)`**! -/
theorem theorem_powDetLC_exp_height_separation_over_plain_detLC :
    (∀ k : Nat,
      let (st, r) := powExpTower k
      PowStoreWF st ∧ PowStoreInterned st ∧ RopeValid st r ∧
      (evalRope st r).length = 2 ^ (2 ^ k) ∧ ropeHeight st r ≤ 2 ∧
      plainLogLenHeight (evalRope st r) = 2 ^ k + 1 ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 2 t → plainEval t = evalRope st r → 2 ^ k ≤ plainHeight t) ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 11 t → plainEval t = evalRope st r → 2 ^ k ≤ 4 * plainHeight t)) ∧
    (∀ k : Nat,
      let (st, r) := powQuadTower k
      PowStoreWF st ∧ PowStoreInterned st ∧ RopeValid st r ∧
      (evalRope st r).length = 2 ^ (k * k + 1) ∧ ropeHeight st r ≤ 2 ∧
      plainLogLenHeight (evalRope st r) = k * k + 2 ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 2 t → plainEval t = evalRope st r → k * k + 1 ≤ plainHeight t) ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 11 t → plainEval t = evalRope st r → k * k + 1 ≤ 4 * plainHeight t)) ∧
    (∀ k : Nat,
      let (st, r) := nestedPeriodicFamily k
      PowStoreWF st ∧ PowStoreInterned st ∧ RopeValid st r ∧
      2 ^ (2 ^ k - 1) ≤ (evalRope st r).length ∧ ropeHeight st r ≤ 2 * k ∧
      2 ^ k ≤ plainLogLenHeight (evalRope st r) ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 2 t → plainEval t = evalRope st r → 2 ^ k - 1 ≤ plainHeight t) ∧
      (∀ t : PlainDetLCNode Nat, PlainWF 11 t → plainEval t = evalRope st r → 2 ^ k - 1 ≤ 4 * plainHeight t)) ∧
    ((∀ B0 n u W H : Nat, H ≤ 2 →
        let N := n + u + W + 1
        cubicTriLinearBound B0 n u W H ≤
          (81 * cubicConjACoeff B0) * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3) ∧
     (∀ B0 n u W H cH d : Nat, H ≤ cH * (natLog2 (n + u + W + 1) + 1) ^ d →
        let N := n + u + W + 1
        let K := natLog2 (1 + cH * 2 ^ d) + d + 3
        cubicTriLinearBound B0 n u W H ≤
          (cubicConjACoeff B0 * (cH + 1) * K ^ 3) *
            (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ (d + 3))) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, ⟨fun B0 n u W H hH => ?_, fun B0 n u W H cH d hH => ?_⟩⟩
  · have h := powExpTower_spec k
    rcases hp : powExpTower k with ⟨st, r⟩
    rw [hp] at h; dsimp only at h ⊢
    rcases h with ⟨hwf, hint, u, rfl, hu, hlen, hinv⟩
    have hht : entryHeight st u ≤ 2 := by rcases hinv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    refine ⟨hwf, hint, hu, hlen, hht, ?_, fun t hwfe hev => ?_, fun t hwfe hev => ?_⟩
    · unfold plainLogLenHeight; change natLog2 (evalEntry st u).length + 1 = 2 ^ k + 1; rw [hlen, natLog2_pow2]
    · have hl := plainDetLC_binary_height_lower t hwfe; rw [hev] at hl; change natLog2 (evalEntry st u).length ≤ _ at hl; rw [hlen, natLog2_pow2] at hl; exact hl
    · have hl := plainDetLC_cv_height_lower t hwfe; rw [hev] at hl; change natLog2 (evalEntry st u).length ≤ _ at hl; rw [hlen, natLog2_pow2] at hl; exact hl
  · have h := powQuadTower_spec k
    rcases hp : powQuadTower k with ⟨st, r⟩
    rw [hp] at h; dsimp only at h ⊢
    rcases h with ⟨hwf, hint, hr, hlen, hht⟩
    refine ⟨hwf, hint, hr, hlen, hht, ?_, fun t hwfe hev => ?_, fun t hwfe hev => ?_⟩
    · unfold plainLogLenHeight; rw [hlen, natLog2_pow2]
    · have hl := plainDetLC_binary_height_lower t hwfe; rw [hev, hlen, natLog2_pow2] at hl; exact hl
    · have hl := plainDetLC_cv_height_lower t hwfe; rw [hev, hlen, natLog2_pow2] at hl; exact hl
  · have h := nestedPeriodicFamily_spec k
    rcases hp : nestedPeriodicFamily k with ⟨st, r⟩
    rw [hp] at h; dsimp only at h ⊢
    rcases h with ⟨hwf, hint, hr, hlen, hht⟩
    have hlog : 2 ^ k - 1 ≤ natLog2 (evalRope st r).length := natLog2_ge_of_pow2_le hlen
    refine ⟨hwf, hint, hr, hlen, hht, ?_, fun t hwfe hev => ?_, fun t hwfe hev => ?_⟩
    · unfold plainLogLenHeight; have := pow2_pos k; omega
    · have hl := plainDetLC_binary_height_lower t hwfe; rw [hev] at hl; omega
    · have hl := plainDetLC_cv_height_lower t hwfe; rw [hev] at hl; omega
  · have h := (powDetLC_bridge_collapse_const_height B0 n u W H 2 hH).1
    have h81 : (2 + 1) * (natLog2 (2 + 1) + 2) ^ 3 = 81 := rfl
    have hcoef : cubicConjACoeff B0 * (2 + 1) * (natLog2 (2 + 1) + 2) ^ 3 = 81 * cubicConjACoeff B0 := by
      rw [Nat.mul_assoc, h81, Nat.mul_comm]
    rw [hcoef] at h; exact h
  · exact powDetLC_bridge_collapse_polylog_height B0 n u W H cH d hH

/-! ============================================================================
    SECTION 5: Zero-Foundation (`∅`, Kernel `rfl`) Executable Witnesses &
               Grand Capstone (`track67c1_pow_compressed_detlc_height_master`)
    ============================================================================ -/

def wit20Build : PowStore × PowRope × Nat :=
  let (st0, r0) := powBuild01
  powRepeat st0 r0 524288

def wit20Split : PowStore × PowRope × PowRope × Nat :=
  let (st, r, _) := wit20Build
  powSplit st r 700001

def wit20LCPMut : Option (Nat × Nat) :=
  let (st0, r0, _) := wit20Build
  let (st1, pref, suff, _) := powSplit st0 r0 700001
  let (st2, _, suffRest, _) := powSplit st1 suff 1
  let (st3, rZero, _) := powLeaf st2 0
  let (st4, pref0, _) := powConcat st3 pref rZero
  let (st5, rMut, _) := powConcat st4 pref0 suffRest
  powLCPTopDown st5 r0 rMut

def wit20Dyadic : PowStore × PowRope × PowRope :=
  let (st1, r0, _) := powLeaf PowStore.empty 0
  let (st2, r1, _) := powLeaf st1 1
  let (st3, z512k, _) := powRepeat st2 r0 524288
  let (st4, o512k, _) := powRepeat st3 r1 524288
  let (st5, mixed, _) := powConcat st4 z512k o512k
  let (st6, allOnes, _) := powRepeat st5 r1 1048576
  (st6, mixed, allOnes)

def wit32SplitLCP : Nat × Nat × Nat × Nat × Option (Nat × Nat) :=
  let (st0, r0) := powExpTower 5
  let (st1, pref, suff, _) := powSplit st0 r0 3000000001
  (ropeLen st0 r0, ropeHeight st0 r0, ropeLen st1 pref, ropeLen st1 suff, powLCPTopDown st1 r0 pref)

/-- **Witness 1 (`∅` by `rfl`)**: `(01)^{524288}` has length `2^20 = 1,048,576`, `height = 2`, `4` nodes. -/
theorem witness_powRepeat_2_20 :
    ropeLen wit20Build.1 wit20Build.2.1 = 1048576 ∧
    ropeHeight wit20Build.1 wit20Build.2.1 = 2 ∧
    wit20Build.1.length = 4 := ⟨rfl, rfl, rfl⟩

/-- **Witness 2 (`∅` by `rfl`)**: `powSplit` at odd `700001` yields lengths `700001`/`348575`, heights `3`, boundary bits `0`/`1`. -/
theorem witness_powSplit_2_20 :
    ropeLen wit20Split.1 wit20Split.2.1 = 700001 ∧
    ropeLen wit20Split.1 wit20Split.2.2.1 = 348575 ∧
    ropeHeight wit20Split.1 wit20Split.2.1 = 3 ∧
    ropeHeight wit20Split.1 wit20Split.2.2.1 = 3 ∧
    (powCharAt wit20Split.1 wit20Split.2.1 700000).1 = some 0 ∧
    (powCharAt wit20Split.1 wit20Split.2.2.1 0).1 = some 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Witness 3 (`∅` by `rfl`)**: `powLCPTopDown` on `(r, pref)` and single-bit mutated `(r, rMut)` finds exact `700001` in `≤ 25` RAM steps! -/
theorem witness_powLCPTopDown_2_20 :
    (powLCPTopDown wit20Split.1 wit20Build.2.1 wit20Split.2.1).map Prod.fst = some 700001 ∧
    ((powLCPTopDown wit20Split.1 wit20Build.2.1 wit20Split.2.1).map Prod.snd).getD 999 ≤ 20 ∧
    wit20LCPMut.map Prod.fst = some 700001 ∧
    (wit20LCPMut.map Prod.snd).getD 999 ≤ 25 := ⟨rfl, by decide, rfl, by decide⟩

/-- **Witness 4 (`∅` by `rfl`)**: Thompson-`F` dyadics on `2^20`-length bitstrings (`powTrailingOnes`, `powStripTrailingOnes`, `powCompareToOne`). -/
theorem witness_powDyadic_2_20 :
    (powTrailingOnes wit20Dyadic.1 wit20Dyadic.2.1).1 = 524288 ∧
    (powTrailingOnes wit20Dyadic.1 wit20Dyadic.2.1).2 ≤ 5 ∧
    (let stStrip := powStripTrailingOnes wit20Dyadic.1 wit20Dyadic.2.1
     ropeLen stStrip.1 stStrip.2.1 = 524288 ∧ ropeHeight stStrip.1 stStrip.2.1 = 1) ∧
    (powCompareToOne wit20Dyadic.1 { slot := 0, frac := wit20Dyadic.2.2 }) = (0, 2) ∧
    (powCompareToOne wit20Dyadic.1 { slot := 0, frac := wit20Dyadic.2.1 }) = (-1, 2) :=
  ⟨rfl, by decide, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Witness 5 (`∅` by `rfl`)**: `powExpTower 5` (length `2^32 = 4,294,967,296`, `height = 2`) split+LCP at `3,000,000,001` in `≤ 20` steps + `nestedPeriodicFamily 5` (`5,653,987,328`, `height = 10`, `16` nodes). -/
theorem witness_powExpTower_k5_and_nested_k5 :
    wit32SplitLCP.1 = 4294967296 ∧
    wit32SplitLCP.2.1 = 2 ∧
    wit32SplitLCP.2.2.1 = 3000000001 ∧
    wit32SplitLCP.2.2.2.1 = 1294967295 ∧
    wit32SplitLCP.2.2.2.2.map Prod.fst = some 3000000001 ∧
    (wit32SplitLCP.2.2.2.2.map Prod.snd).getD 999 ≤ 20 ∧
    (let (stN, rN) := nestedPeriodicFamily 5
     ropeLen stN rN = 5653987328 ∧ ropeHeight stN rN = 10 ∧ stN.length = 16) :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, ⟨rfl, rfl, rfl⟩⟩

/-! ### GRAND CAPSTONE (`track67c1_pow_compressed_detlc_height_master`) -/

/-- **GRAND CAPSTONE (`track67c1_pow_compressed_detlc_height_master`)**:
    Unites ALL 4 Pillars of Track 67C1 in a single 100% constructive (`Init`-only) certificate! -/
theorem track67c1_pow_compressed_detlc_height_master :
    (∀ (α : Type) (b : PowNode α) (e : Nat),
      powHeight (.pow b e) = powHeight b + 1 ∧ (evalPow (.pow b e)).length = e * (evalPow b).length) ∧
    (∀ st r idx, PowStoreWF st → PowStoreInterned st → RopeValid st r → idx ≤ ropeLen st r →
      let sp := powSplit st r idx
      PowStoreWF sp.1 ∧ PowStoreInterned sp.1 ∧ PowStoreExtends st sp.1 ∧
      evalRope sp.1 sp.2.1 = (evalRope st r).take idx ∧
      evalRope sp.1 sp.2.2.1 = (evalRope st r).drop idx ∧
      ropeHeight sp.1 sp.2.1 ≤ ropeHeight st r + 1 ∧
      sp.2.2.2 ≤ splitWorkBudget st.length (ropeHeight st r) ∧
      ∃ w, powLCPTopDown sp.1 r sp.2.1 = some (idx, w) ∧
        idx = listLCPNat (evalRope sp.1 r) (evalRope sp.1 sp.2.1) ∧
        w ≤ 20 * (ropeHeight st r + 1) + 4) ∧
    ((∀ k : Nat,
        let (st, r) := powExpTower k
        (evalRope st r).length = 2 ^ (2 ^ k) ∧ ropeHeight st r ≤ 2 ∧
        (∀ t : PlainDetLCNode Nat, PlainWF 2 t → plainEval t = evalRope st r → 2 ^ k ≤ plainHeight t) ∧
        (∀ t : PlainDetLCNode Nat, PlainWF 11 t → plainEval t = evalRope st r → 2 ^ k ≤ 4 * plainHeight t)) ∧
     (∀ k : Nat,
        let (st, r) := nestedPeriodicFamily k
        2 ^ (2 ^ k - 1) ≤ (evalRope st r).length ∧ ropeHeight st r ≤ 2 * k ∧
        (∀ t : PlainDetLCNode Nat, PlainWF 2 t → plainEval t = evalRope st r → 2 ^ k - 1 ≤ plainHeight t)) ∧
     (∀ B0 n u W H : Nat, H ≤ 2 →
        let N := n + u + W + 1
        cubicTriLinearBound B0 n u W H ≤
          (81 * cubicConjACoeff B0) * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (natLog2 N + 1) ^ 3)) ∧
    (ropeLen wit20Build.1 wit20Build.2.1 = 1048576 ∧
     ropeHeight wit20Build.1 wit20Build.2.1 = 2 ∧
     wit20LCPMut.map Prod.fst = some 700001 ∧
     wit32SplitLCP.1 = 4294967296 ∧
     wit32SplitLCP.2.1 = 2 ∧
     wit32SplitLCP.2.2.2.2.map Prod.fst = some 3000000001) := by
  have h1 := theorem_powDetLC_primitives_sound_and_height_cost
  have h2 := theorem_powDetLC_exp_height_separation_over_plain_detLC
  refine ⟨fun α b e => ⟨rfl, by simp [evalPow, repeatList_length]⟩,
          fun st r idx hwf hint hr hidx => ?_,
          ⟨fun k => ?_, fun k => ?_, h2.2.2.2.1⟩,
          ⟨witness_powRepeat_2_20.1, witness_powRepeat_2_20.2.1, witness_powLCPTopDown_2_20.2.2.1,
           witness_powExpTower_k5_and_nested_k5.1, witness_powExpTower_k5_and_nested_k5.2.1,
           witness_powExpTower_k5_and_nested_k5.2.2.2.2.1⟩⟩
  · have hsp := h1.2.2.1 st r idx hwf hint hr
    have hlcp := h1.2.2.2.1.2.2 st r idx hwf hint hr hidx
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2, hlcp⟩
  · have hk := h2.1 k
    rcases hp : powExpTower k with ⟨st, r⟩
    rw [hp] at hk; dsimp only at hk
    exact ⟨hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2⟩
  · have hk := h2.2.2.1 k
    rcases hp : nestedPeriodicFamily k with ⟨st, r⟩
    rw [hp] at hk; dsimp only at hk
    exact ⟨hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.2.1⟩

end S8S10.PowCompressedDetLCHeight
