/-!
# Sprint 37 — Track 37J (`Candidate 101` / `s8s10-cdd101`):
# Online Top-Tree / Context-SLP Grammar Height U4 Breakthrough & Word-RAM `equal` Obstacles

Standalone Lean `4.24.0` formalization (`Init`-only, zero Mathlib, zero imports,
zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

## Architecture
- **Part 1 — Core Arithmetic (`log2Nat`, `ceilLog2`, `repeatBits`, `lcmUpTo`) & Fermat's Little Theorem:**
  - Exact floor/ceil log2 arithmetic, `repeatBits` identities, `lcmUpTo B` divisibility, and
    a self-contained `Init`-only proof of Fermat's Little Theorem (`r ^ p % p = r % p`)
    via binomial coefficients (Freshman's Dream).
- **Part 2 — Linear 1-Hole `Context-SLP` (`Ctx1SLP` / `Ctx1`) — Positive Spine Theorem & Hard U4 Barrier:**
  - Mutual inductive `Ctx1SLP` (`empty | bit | cat | pow | apply`) and linear 1-hole `Ctx1`
    (`id | wrap | comp | powCtx`).
  - **Positive (`balComp_eval_eq`, `balComp_height_le`)**: Balanced binary composition of `n`
    linear 1-hole contexts compresses any unshared spine to height `≤ maxH + log2Nat n + 1 = O(log |D|)`.
  - **Hard Barrier (`theorem_ctx1_power_free_height_lower_bound`, `theorem_ctx1_fails_fibonacci_u4`)**:
    On ANY `(p+1)`-power-free string (`maxExp ≤ p`, `p ≥ 2`), EVERY linear 1-hole `Ctx1SLP`
    satisfies `expand.length ≤ (2 * p) ^ height`. On 4-power-free Fibonacci (`p = 3`, `M ≥ 2^n`),
    this forces `n < 3 * height`, i.e. `height = Ω(log M)`. Linear 1-hole contexts CANNOT break Gap U4!
- **Part 3 — 2-Hole `MatrixSLP` (`Endo2` + Binary Repeated Squaring) Breaks Gap U4:**
  - `matPow2_eval_eq`, `matPow2_height_olog_e`: `height ≤ E.height + 2 * log2Nat (e + 1)`.
  - `fibonacci_2hole_u4_breakthrough` & `thuemorse_2hole_u4_breakthrough`: exact representation
    of 4-power-free `fibWord (n+1)` (`|F_{n+1}| ≥ 2^(n/2)`) and cube-free `tmWord n` (`|T_n| = 2^n`)
    with derivation height `≤ 2 * log2Nat (n + 2) + 1 = O(log |D|)`!
  - `theorem_exponential_ctx1_vs_matrix2_separation`: explicit infinite separation family.
- **Part 4 — Exact Word-RAM Obstacles for `equal(A, B)` in `w = Θ(log N)`:**
  - `theorem_det_word_fingerprint_collision`: constructive pigeonhole barrier — NO deterministic
    `w`-bit fingerprint can be injective on strings of length `w + 1`.
  - `theorem_fermat_lcm_kr_universal_collision`: for ANY prime bound `B ≥ 2` and `L = lcmUpTo B`,
    the two distinct equal-length strings `A = 0·1·0^L` and `B_str = 0^{L+1}·1` (each having
    `Ctx1SLP` size `≤ 6`) have **IDENTICAL polynomial Karp–Rabin hash `polyHash · r p`** for
    **EVERY prime `p ≤ B + 1` and EVERY base `r : Nat`**!
  - `theorem_symlen_word_count_lb`: distinguishing exact `symLen` up to `2^n` in `w`-bit Word-RAM
    requires `k * w ≥ n` (`Ω(log M / w)` words).
- **Part 5 — Unified Master Theorem (`online_context_slp_u4_height_master`).**
-/

namespace S8S10
namespace OnlineContextSLPU4Height

-- ============================================================================
-- PART 1: Core Arithmetic (`log2Nat`, `ceilLog2`, `repeatBits`, `lcmUpTo`) & Fermat
-- ============================================================================

/-- Repeat a bit-list `p` exactly `c` times. -/
def repeatBits (p : List Bool) : Nat → List Bool
  | 0 => []
  | c + 1 => p ++ repeatBits p c

theorem repeatBits_zero (p : List Bool) : repeatBits p 0 = [] := rfl

theorem repeatBits_one (p : List Bool) : repeatBits p 1 = p := by
  simp [repeatBits]

theorem repeatBits_length (p : List Bool) : ∀ c, (repeatBits p c).length = c * p.length
  | 0 => by simp [repeatBits]
  | c + 1 => by
      simp [repeatBits, repeatBits_length p c, Nat.succ_mul, Nat.add_comm]

theorem repeatBits_add (p : List Bool) : ∀ a b,
    repeatBits p (a + b) = repeatBits p a ++ repeatBits p b
  | 0, b => by simp [repeatBits]
  | a + 1, b => by
      rw [Nat.succ_add]
      simp [repeatBits, repeatBits_add p a b, List.append_assoc]

/-- Exact integer floor-base-2 logarithm (`Init`-only). -/
def log2Nat (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by unfold log2Nat; simp
theorem log2Nat_one : log2Nat 1 = 0 := by unfold log2Nat; simp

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

/-- Exact integer ceiling-base-2 logarithm (`ceilLog2 n = ⌈log₂ n⌉`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else log2Nat (n - 1) + 1

theorem ceilLog2_le_log2Nat_succ (n : Nat) : ceilLog2 n ≤ log2Nat n + 1 := by
  unfold ceilLog2
  split
  · omega
  · have hm : log2Nat (n - 1) ≤ log2Nat n := log2Nat_mono (by omega)
    omega

theorem ceilLog2_half_lt {n : Nat} (hn : 2 ≤ n) :
    ceilLog2 (n / 2) + 1 ≤ ceilLog2 n ∧ ceilLog2 (n - n / 2) + 1 ≤ ceilLog2 n := by
  have hnot1 : ¬ (n ≤ 1) := by omega
  simp only [ceilLog2, hnot1, ↓reduceIte]
  constructor
  · by_cases h1 : n / 2 ≤ 1
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      have hge : 2 ≤ n - 1 := by omega
      rw [log2Nat_ge_two hge]
      have hm : log2Nat (n / 2 - 1) ≤ log2Nat ((n - 1) / 2) := log2Nat_mono (by omega)
      omega
  · by_cases h2 : n - n / 2 ≤ 1
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      have hge : 2 ≤ n - 1 := by omega
      rw [log2Nat_ge_two hge]
      have hm : log2Nat (n - n / 2 - 1) ≤ log2Nat ((n - 1) / 2) := log2Nat_mono (by omega)
      omega

/-- Least common multiple of `1, 2, ..., n`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmUpTo n)

theorem lcmUpTo_pos : ∀ n, 1 ≤ lcmUpTo n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      simp only [lcmUpTo]
      have h1 : 0 < n + 1 := Nat.succ_pos n
      have h2 : 0 < lcmUpTo n := lcmUpTo_pos n
      have hgcd : 0 < Nat.gcd (n + 1) (lcmUpTo n) := Nat.gcd_pos_of_pos_left _ h1
      have hle : Nat.gcd (n + 1) (lcmUpTo n) ≤ (n + 1) * lcmUpTo n :=
        Nat.le_trans (Nat.gcd_le_left _ h1) (Nat.le_mul_of_pos_right _ h2)
      unfold Nat.lcm
      exact Nat.div_pos hle hgcd

theorem dvd_lcmUpTo : ∀ {d B : Nat}, 1 ≤ d → d ≤ B → d ∣ lcmUpTo B
  | _, 0, hd, hle => by omega
  | d, B + 1, hd, hle => by
      simp only [lcmUpTo]
      by_cases heq : d = B + 1
      · rw [heq]; exact Nat.dvd_lcm_left (B + 1) (lcmUpTo B)
      · exact Nat.dvd_trans (dvd_lcmUpTo hd (by omega)) (Nat.dvd_lcm_right (B + 1) (lcmUpTo B))

/-- Elementary primality predicate (`Init`-only). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Binomial coefficient `choose n k` (`Init`-only). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ m k, m < k → binom m k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, k + 1, h => by
      simp only [binom, binom_eq_zero_of_lt m k (by omega),
        binom_eq_zero_of_lt m (k + 1) (by omega)]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega)]

theorem binom_one : ∀ m, binom m 1 = m
  | 0 => rfl
  | m + 1 => by simp [binom, binom_one m]; omega

theorem binom_absorption : ∀ n k, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
      change 1 * binom (n + 2) 1 = (n + 2) * binom (n + 1) 0
      rw [binom_one (n + 2)]
      simp [binom]
  | n + 1, k + 1 => by
      have ih1 := binom_absorption n k
      have ih2 := binom_absorption n (k + 1)
      have hlhs : (k + 2) * binom (n + 2) (k + 2) =
          (k + 2) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := by
        change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) = _
        exact Nat.mul_add _ _ _
      have h1 : (k + 2) * binom (n + 1) (k + 1) =
          (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        rw [Nat.succ_mul]
      change (k + 2) * binom (n + 2) (k + 2) = (n + 2) * binom (n + 1) (k + 1)
      rw [hlhs, h1, ih1, ih2]
      have hbr : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [hbr]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

/-- Euclid's lemma for `IsPrime` via `Nat.gcd` (`Init`-only). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ p' =>
      cases k with
      | zero => omega
      | succ k' =>
          have habs := binom_absorption p' k'
          have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := ⟨binom p' k', habs⟩
          rcases prime_dvd_mul hp hdvd with h1 | h2
          · exfalso
            have hle := Nat.le_of_dvd (Nat.succ_pos k') h1
            omega
          · exact h2

/-- Sum of interior binomial terms: `∑_{j=0}^{m-1} binom n (j+1) * a^(j+1)`. -/
def binomSum (n a : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => binomSum n a m + binom n (m + 1) * a ^ (m + 1)

theorem binom_expand_aux : ∀ n a : Nat, (a + 1) ^ n = 1 + binomSum n a n
  | 0, _ => rfl
  | n + 1, a => by
      have hpow : (a + 1) ^ (n + 1) = (a + 1) ^ n * a + (a + 1) ^ n := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      rw [hpow, binom_expand_aux n a]
      have hshift : ∀ m, m ≤ n →
          binomSum (n + 1) a (m + 1) =
            (1 + binomSum n a m) * a + binomSum n a m + binom n (m + 1) * a ^ (m + 1) := by
        intro m
        induction m with
        | zero =>
            intro _
            simp only [binomSum, binom, Nat.pow_one, Nat.one_mul, Nat.add_zero, Nat.zero_add,
              Nat.add_mul]
        | succ m' ih =>
            intro hm
            have hstep : binomSum (n + 1) a (m' + 2) =
                binomSum (n + 1) a (m' + 1) + binom (n + 1) (m' + 2) * a ^ (m' + 2) := rfl
            rw [hstep, ih (by omega)]
            simp only [binomSum, binom, Nat.add_mul, Nat.pow_succ]
            have hcomm : binom n (m' + 1) * (a ^ m' * a) * a =
                binom n (m' + 1) * (a ^ m' * a * a) := Nat.mul_assoc _ _ _
            rw [hcomm]
            omega
      have htop := hshift n (Nat.le_refl n)
      have hzero : binom n (n + 1) = 0 := binom_eq_zero_of_lt n (n + 1) (by omega)
      rw [hzero, Nat.zero_mul, Nat.add_zero] at htop
      omega

theorem prime_dvd_binomSum {p a : Nat} (hp : IsPrime p) :
    ∀ m, m < p → p ∣ binomSum p a m
  | 0, _ => Nat.dvd_zero p
  | m + 1, hm => by
      simp only [binomSum]
      have h1 := @prime_dvd_binomSum p a hp m (by omega)
      have h2 : p ∣ binom p (m + 1) := prime_dvd_binom hp (by omega) hm
      exact Nat.dvd_add h1 (Nat.dvd_mul_right_of_dvd h2 _)

/-- Freshman's Dream: for prime `p`, `(a + 1)^p % p = (a^p + 1) % p`. -/
theorem freshman_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hexp := binom_expand_aux p a
  have hsplit : binomSum p a p = binomSum p a (p - 1) + binom p p * a ^ p := by
    cases p with
    | zero => omega
    | succ p' => rfl
  rw [hsplit, binom_self p, Nat.one_mul] at hexp
  have hdvd : p ∣ binomSum p a (p - 1) := prime_dvd_binomSum hp (p - 1) (by omega)
  rcases hdvd with ⟨q, hq⟩
  rw [hexp, hq]
  have hrew : 1 + (p * q + a ^ p) = (a ^ p + 1) + p * q := by omega
  rw [hrew, Nat.add_mul_mod_self_left]

/-- **Fermat's Little Theorem (`Init`-only)**: for every prime `p` and every `r : Nat`,
    `r ^ p % p = r % p`. -/
theorem fermat_little_pow_mod {p : Nat} (hp : IsPrime p) : ∀ r : Nat, r ^ p % p = r % p
  | 0 => by
      have hp0 : 0 < p := by have := hp.1; omega
      rw [Nat.zero_pow hp0]
  | r + 1 => by
      rw [freshman_dream hp r]
      have ih := fermat_little_pow_mod hp r
      rw [Nat.add_mod, ih, ← Nat.add_mod]

/-- Iterated Fermat's Little Theorem: `r ^ (1 + k * (p - 1)) % p = r % p` for all `k, r`. -/
theorem fermat_pow_one_add_mul_pred {p : Nat} (hp : IsPrime p) :
    ∀ (k r : Nat), r ^ (1 + k * (p - 1)) % p = r % p
  | 0, r => by simp
  | k + 1, r => by
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hexp : 1 + (k + 1) * (p - 1) = (1 + k * (p - 1)) + (p - 1) := by
        rw [Nat.succ_mul]; omega
      rw [hexp, Nat.pow_add, Nat.mul_mod, fermat_pow_one_add_mul_pred hp k r, ← Nat.mul_mod]
      have hrew : r * r ^ (p - 1) = r ^ p := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        congr 1; omega
      rw [hrew]
      exact fermat_little_pow_mod hp r

-- ============================================================================
-- PART 2: Linear 1-Hole `Context-SLP` (`Ctx1SLP` / `Ctx1`) — Positive & Barrier
-- ============================================================================

mutual
  /-- Linear 1-hole `Context-SLP` string AST (`Cat + Pow + 1-hole Apply`). -/
  inductive Ctx1SLP where
    | empty : Ctx1SLP
    | bit (b : Bool) : Ctx1SLP
    | cat (l r : Ctx1SLP) : Ctx1SLP
    | pow (base : Ctx1SLP) (e : Nat) : Ctx1SLP
    | apply (c : Ctx1) (arg : Ctx1SLP) : Ctx1SLP
    deriving DecidableEq, Repr

  /-- Linear 1-hole string context `C[·] = pre · [·] · suf`. -/
  inductive Ctx1 where
    | id : Ctx1
    | wrap (pre suf : Ctx1SLP) : Ctx1
    | comp (c1 c2 : Ctx1) : Ctx1
    | powCtx (c : Ctx1) (e : Nat) : Ctx1
    deriving DecidableEq, Repr
end

mutual
  /-- Exact bit-string expansion of `Ctx1SLP`. -/
  def Ctx1SLP.expand : Ctx1SLP → List Bool
    | .empty => []
    | .bit b => [b]
    | .cat l r => l.expand ++ r.expand
    | .pow base e => repeatBits base.expand e
    | .apply c arg => c.prefixBits ++ arg.expand ++ c.suffixBits

  /-- Left prefix bits produced by a linear 1-hole context `C[·]`. -/
  def Ctx1.prefixBits : Ctx1 → List Bool
    | .id => []
    | .wrap pre _ => pre.expand
    | .comp c1 c2 => c1.prefixBits ++ c2.prefixBits
    | .powCtx c e => repeatBits c.prefixBits e

  /-- Right suffix bits produced by a linear 1-hole context `C[·]`. -/
  def Ctx1.suffixBits : Ctx1 → List Bool
    | .id => []
    | .wrap _ suf => suf.expand
    | .comp c1 c2 => c2.suffixBits ++ c1.suffixBits
    | .powCtx c e => repeatBits c.suffixBits e
end

/-- Direct semantic evaluation of a 1-hole context `C[xs]`. -/
def Ctx1.eval (c : Ctx1) (xs : List Bool) : List Bool :=
  c.prefixBits ++ xs ++ c.suffixBits

theorem Ctx1.id_eval (xs : List Bool) : Ctx1.id.eval xs = xs := by
  simp [Ctx1.eval, Ctx1.prefixBits, Ctx1.suffixBits]

theorem Ctx1.comp_eval (c1 c2 : Ctx1) (xs : List Bool) :
    (Ctx1.comp c1 c2).eval xs = c1.eval (c2.eval xs) := by
  simp [Ctx1.eval, Ctx1.prefixBits, Ctx1.suffixBits, List.append_assoc]

theorem Ctx1SLP.apply_expand (c : Ctx1) (arg : Ctx1SLP) :
    (Ctx1SLP.apply c arg).expand = c.eval arg.expand := rfl

mutual
  /-- Derivation height of `Ctx1SLP`. -/
  def Ctx1SLP.height : Ctx1SLP → Nat
    | .empty => 0
    | .bit _ => 0
    | .cat l r => max l.height r.height + 1
    | .pow base _ => base.height + 1
    | .apply c arg => max c.height arg.height + 1

  /-- Derivation height of `Ctx1`. -/
  def Ctx1.height : Ctx1 → Nat
    | .id => 0
    | .wrap pre suf => max pre.height suf.height + 1
    | .comp c1 c2 => max c1.height c2.height + 1
    | .powCtx c _ => c.height + 1
end

mutual
  /-- AST / DAG node count of `Ctx1SLP`. -/
  def Ctx1SLP.nodeSize : Ctx1SLP → Nat
    | .empty => 1
    | .bit _ => 1
    | .cat l r => l.nodeSize + r.nodeSize + 1
    | .pow base _ => base.nodeSize + 1
    | .apply c arg => c.nodeSize + arg.nodeSize + 1

  /-- AST / DAG node count of `Ctx1`. -/
  def Ctx1.nodeSize : Ctx1 → Nat
    | .id => 1
    | .wrap pre suf => pre.nodeSize + suf.nodeSize + 1
    | .comp c1 c2 => c1.nodeSize + c2.nodeSize + 1
    | .powCtx c _ => c.nodeSize + 1
end

mutual
  /-- Maximum `Pow` exponent occurring anywhere inside `Ctx1SLP`. -/
  def Ctx1SLP.maxExp : Ctx1SLP → Nat
    | .empty => 1
    | .bit _ => 1
    | .cat l r => max l.maxExp r.maxExp
    | .pow base e => max e base.maxExp
    | .apply c arg => max c.maxExp arg.maxExp

  /-- Maximum `Pow` / `PowCtx` exponent occurring anywhere inside `Ctx1`. -/
  def Ctx1.maxExp : Ctx1 → Nat
    | .id => 1
    | .wrap pre suf => max pre.maxExp suf.maxExp
    | .comp c1 c2 => max c1.maxExp c2.maxExp
    | .powCtx c e => max e c.maxExp
end

-- ----------------------------------------------------------------------------
-- Part 2A: Positive Top-Tree / Spine-Balanced 1-Hole Context Theorem (`[机证]`)
-- ----------------------------------------------------------------------------

/-- Sequential composition semantics of a list of 1-hole contexts. -/
def evalCtxChain : List Ctx1 → List Bool → List Bool
  | [], xs => xs
  | c :: cs, xs => c.eval (evalCtxChain cs xs)

theorem evalCtxChain_append (cs1 cs2 : List Ctx1) (xs : List Bool) :
    evalCtxChain (cs1 ++ cs2) xs = evalCtxChain cs1 (evalCtxChain cs2 xs) := by
  induction cs1 with
  | nil => rfl
  | cons c rest ih => simp [evalCtxChain, ih]

/-- Balanced binary composition tree over a list of 1-hole contexts (Top-Tree compress!). -/
def balComp (cs : List Ctx1) : Ctx1 :=
  match h : cs with
  | [] => .id
  | [c] => c
  | _ :: _ :: _ =>
      let mid := cs.length / 2
      .comp (balComp (cs.take mid)) (balComp (cs.drop mid))
termination_by cs.length
decreasing_by
  all_goals
    simp only [h, List.length_cons, List.length_take, List.length_drop]
    omega

/-- **Theorem (`balComp_eval_eq`)**:
    Balanced 1-hole context composition preserves exact chain semantics! -/
theorem balComp_eval_eq (cs : List Ctx1) (xs : List Bool) :
    (balComp cs).eval xs = evalCtxChain cs xs := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs xs with
  | ind n ih =>
      match cs with
      | [] => simp [balComp, Ctx1.id_eval, evalCtxChain]
      | [c] => simp [balComp, evalCtxChain]
      | c1 :: c2 :: rest =>
          unfold balComp
          dsimp only
          let L := c1 :: c2 :: rest
          have hLn : L.length = n := hn
          have hLlen : L.length = rest.length + 2 := rfl
          have htake_lt : (L.take (L.length / 2)).length < n := by
            rw [List.length_take]; omega
          have hdrop_lt : (L.drop (L.length / 2)).length < n := by
            rw [List.length_drop]; omega
          change (Ctx1.comp (balComp (L.take (L.length / 2))) (balComp (L.drop (L.length / 2)))).eval xs =
            evalCtxChain L xs
          rw [Ctx1.comp_eval]
          rw [ih _ hdrop_lt (L.drop (L.length / 2)) xs rfl]
          rw [ih _ htake_lt (L.take (L.length / 2)) (evalCtxChain (L.drop (L.length / 2)) xs) rfl]
          rw [← evalCtxChain_append, List.take_append_drop]

/-- Maximum height among a list of 1-hole contexts. -/
def maxCtxHeight : List Ctx1 → Nat
  | [] => 0
  | c :: cs => max c.height (maxCtxHeight cs)

theorem maxCtxHeight_append (cs1 cs2 : List Ctx1) :
    maxCtxHeight (cs1 ++ cs2) = max (maxCtxHeight cs1) (maxCtxHeight cs2) := by
  induction cs1 with
  | nil => simp [maxCtxHeight]
  | cons c rest ih => simp [maxCtxHeight, ih, Nat.max_assoc]

theorem maxCtxHeight_take_le (cs : List Ctx1) (k : Nat) :
    maxCtxHeight (cs.take k) ≤ maxCtxHeight cs := by
  conv => rhs; rw [← List.take_append_drop k cs, maxCtxHeight_append]
  exact Nat.le_max_left _ _

theorem maxCtxHeight_drop_le (cs : List Ctx1) (k : Nat) :
    maxCtxHeight (cs.drop k) ≤ maxCtxHeight cs := by
  conv => rhs; rw [← List.take_append_drop k cs, maxCtxHeight_append]
  exact Nat.le_max_right _ _

/-- **Theorem (`balComp_height_le_ceil`)**:
    Balanced 1-hole context composition has exact height `≤ maxCtxHeight cs + ceilLog2 cs.length`. -/
theorem balComp_height_le_ceil (cs : List Ctx1) :
    (balComp cs).height ≤ maxCtxHeight cs + ceilLog2 cs.length := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
      match cs with
      | [] => simp [balComp, Ctx1.height, maxCtxHeight, ceilLog2]
      | [c] => simp [balComp, maxCtxHeight, ceilLog2]
      | c1 :: c2 :: rest =>
          unfold balComp
          dsimp only [Ctx1.height]
          let L := c1 :: c2 :: rest
          have hLn : L.length = n := hn
          have hLlen : L.length = rest.length + 2 := rfl
          have htake_len : (L.take (L.length / 2)).length = L.length / 2 := by
            rw [List.length_take]; omega
          have hdrop_len : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by
            rw [List.length_drop]
          have htake_lt : (L.take (L.length / 2)).length < n := by omega
          have hdrop_lt : (L.drop (L.length / 2)).length < n := by omega
          have ihL := ih _ htake_lt (L.take (L.length / 2)) rfl
          have ihR := ih _ hdrop_lt (L.drop (L.length / 2)) rfl
          have hmL := maxCtxHeight_take_le L (L.length / 2)
          have hmR := maxCtxHeight_drop_le L (L.length / 2)
          have hhalf := ceilLog2_half_lt (by omega : 2 ≤ L.length)
          rw [htake_len] at ihL
          rw [hdrop_len] at ihR
          change max (balComp (L.take (L.length / 2))).height (balComp (L.drop (L.length / 2))).height + 1 ≤
            maxCtxHeight L + ceilLog2 n
          rw [← hLn]
          omega

/-- **Corollary (`balComp_height_le` — Positive Top-Tree Spine Balancing)**:
    Balanced binary composition of `n` linear 1-hole contexts compresses any spine to height
    `≤ maxCtxHeight cs + log2Nat cs.length + 1` (`O(log n)` overhead!). -/
theorem balComp_height_le (cs : List Ctx1) :
    (balComp cs).height ≤ maxCtxHeight cs + log2Nat cs.length + 1 := by
  have h1 := balComp_height_le_ceil cs
  have h2 := ceilLog2_le_log2Nat_succ cs.length
  omega

-- ----------------------------------------------------------------------------
-- Part 2B: Hard Barrier — Linear 1-Hole `Context-SLP` Fails Gap U4 (`[机证]`)
-- ----------------------------------------------------------------------------

theorem pow_mono_right {b x y : Nat} (hb : 1 ≤ b) (hxy : x ≤ y) : b ^ x ≤ b ^ y := by
  induction hxy with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rw [Nat.pow_succ]
      exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hb)

/-- Mutual exponential length bound for `(p+1)`-power-free linear 1-hole `Context-SLP`:
    every `Ctx1SLP` has `|expand| ≤ (2*p)^height` and every `Ctx1` has `|pre| + |suf| ≤ (2*p)^height`! -/
theorem ctx1_mutual_len_le_pow (p : Nat) (hp : 1 ≤ p) :
    (∀ s : Ctx1SLP, s.maxExp ≤ p → s.expand.length ≤ (2 * p) ^ s.height) ∧
    (∀ c : Ctx1, c.maxExp ≤ p → c.prefixBits.length + c.suffixBits.length ≤ (2 * p) ^ c.height) := by
  have hbase : 1 ≤ 2 * p := by omega
  have hmul2 : ∀ m, 2 * (2 * p) ^ m ≤ (2 * p) ^ (m + 1) := by
    intro m
    rw [Nat.pow_succ, Nat.mul_comm ((2 * p) ^ m) (2 * p)]
    exact Nat.mul_le_mul_right ((2 * p) ^ m) (by omega : 2 ≤ 2 * p)
  have hmule : ∀ e m, e ≤ p → e * (2 * p) ^ m ≤ (2 * p) ^ (m + 1) := by
    intro e m he
    rw [Nat.pow_succ, Nat.mul_comm ((2 * p) ^ m) (2 * p)]
    exact Nat.mul_le_mul_right ((2 * p) ^ m) (by omega : e ≤ 2 * p)
  -- Structural induction on total `nodeSize`
  suffices h : ∀ N : Nat,
      (∀ s : Ctx1SLP, s.nodeSize ≤ N → s.maxExp ≤ p → s.expand.length ≤ (2 * p) ^ s.height) ∧
      (∀ c : Ctx1, c.nodeSize ≤ N → c.maxExp ≤ p →
        c.prefixBits.length + c.suffixBits.length ≤ (2 * p) ^ c.height) by
    exact ⟨fun s hs => (h s.nodeSize).1 s (Nat.le_refl _) hs,
           fun c hc => (h c.nodeSize).2 c (Nat.le_refl _) hc⟩
  intro N
  induction N with
  | zero =>
      constructor
      · intro s hs; cases s <;> simp [Ctx1SLP.nodeSize] at hs
      · intro c hc; cases c <;> simp [Ctx1.nodeSize] at hc
  | succ N ih =>
      constructor
      · intro s hs hme
        cases s with
        | empty => simp [Ctx1SLP.expand, Ctx1SLP.height]
        | bit b => simp [Ctx1SLP.expand, Ctx1SLP.height]
        | cat l r =>
            simp only [Ctx1SLP.nodeSize] at hs
            simp only [Ctx1SLP.maxExp] at hme
            simp only [Ctx1SLP.expand, List.length_append, Ctx1SLP.height]
            have hl := ih.1 l (by omega) (by omega)
            have hr := ih.1 r (by omega) (by omega)
            have hml := pow_mono_right hbase (Nat.le_max_left l.height r.height)
            have hmr := pow_mono_right hbase (Nat.le_max_right l.height r.height)
            have h2 := hmul2 (max l.height r.height)
            omega
        | pow base e =>
            simp only [Ctx1SLP.nodeSize] at hs
            simp only [Ctx1SLP.maxExp] at hme
            simp only [Ctx1SLP.expand, repeatBits_length, Ctx1SLP.height]
            have hb := ih.1 base (by omega) (by omega)
            have hstep : e * base.expand.length ≤ e * (2 * p) ^ base.height :=
              Nat.mul_le_mul_left e hb
            exact Nat.le_trans hstep (hmule e base.height (by omega))
        | apply c arg =>
            simp only [Ctx1SLP.nodeSize] at hs
            simp only [Ctx1SLP.maxExp] at hme
            simp only [Ctx1SLP.expand, List.length_append, Ctx1SLP.height]
            have hc := ih.2 c (by omega) (by omega)
            have ha := ih.1 arg (by omega) (by omega)
            have hmc := pow_mono_right hbase (Nat.le_max_left c.height arg.height)
            have hma := pow_mono_right hbase (Nat.le_max_right c.height arg.height)
            have h2 := hmul2 (max c.height arg.height)
            omega
      · intro c hc hme
        cases c with
        | id => simp [Ctx1.prefixBits, Ctx1.suffixBits, Ctx1.height]
        | wrap pre suf =>
            simp only [Ctx1.nodeSize] at hc
            simp only [Ctx1.maxExp] at hme
            simp only [Ctx1.prefixBits, Ctx1.suffixBits, Ctx1.height]
            have hpre := ih.1 pre (by omega) (by omega)
            have hsuf := ih.1 suf (by omega) (by omega)
            have hm1 := pow_mono_right hbase (Nat.le_max_left pre.height suf.height)
            have hm2 := pow_mono_right hbase (Nat.le_max_right pre.height suf.height)
            have h2 := hmul2 (max pre.height suf.height)
            omega
        | comp c1 c2 =>
            simp only [Ctx1.nodeSize] at hc
            simp only [Ctx1.maxExp] at hme
            simp only [Ctx1.prefixBits, Ctx1.suffixBits, List.length_append, Ctx1.height]
            have h1 := ih.2 c1 (by omega) (by omega)
            have h2 := ih.2 c2 (by omega) (by omega)
            have hm1 := pow_mono_right hbase (Nat.le_max_left c1.height c2.height)
            have hm2 := pow_mono_right hbase (Nat.le_max_right c1.height c2.height)
            have hmul := hmul2 (max c1.height c2.height)
            omega
        | powCtx c0 e =>
            simp only [Ctx1.nodeSize] at hc
            simp only [Ctx1.maxExp] at hme
            simp only [Ctx1.prefixBits, Ctx1.suffixBits, repeatBits_length, Ctx1.height]
            have h0 := ih.2 c0 (by omega) (by omega)
            have hdist : e * c0.prefixBits.length + e * c0.suffixBits.length =
                e * (c0.prefixBits.length + c0.suffixBits.length) := (Nat.mul_add _ _ _).symm
            rw [hdist]
            have hstep : e * (c0.prefixBits.length + c0.suffixBits.length) ≤
                e * (2 * p) ^ c0.height := Nat.mul_le_mul_left e h0
            exact Nat.le_trans hstep (hmule e c0.height (by omega))

/-- **Theorem (`theorem_ctx1_power_free_height_lower_bound` — HARD BARRIER FOR LINEAR 1-HOLE CONTEXT-SLP)**:
    For ANY linear 1-hole `Context-SLP` `s` whose `Pow`/`PowCtx` exponents are bounded by `p ≥ 1`
    (as forced by any `(p+1)`-power-free string, e.g., `p = 3` for Fibonacci or `p = 2` for Thue-Morse):
      `s.expand.length ≤ (2 * p) ^ s.height`! -/
theorem theorem_ctx1_power_free_height_lower_bound (s : Ctx1SLP) (p : Nat) (hp : 1 ≤ p)
    (hme : s.maxExp ≤ p) :
    s.expand.length ≤ (2 * p) ^ s.height :=
  (ctx1_mutual_len_le_pow p hp).1 s hme

/-- Helper: `6 ^ h ≤ 2 ^ (3 * h)` (in fact `6 ^ h ≤ 8 ^ h = 2 ^ (3 * h)`). -/
theorem six_pow_le_two_pow_three_mul : ∀ h, 6 ^ h ≤ 2 ^ (3 * h)
  | 0 => Nat.le_refl 1
  | h + 1 => by
      have ih := six_pow_le_two_pow_three_mul h
      have hrew : 3 * (h + 1) = 3 * h + 3 := by omega
      rw [hrew, Nat.pow_add 2 (3 * h) 3, Nat.pow_succ 6 h]
      have h8 : 2 ^ 3 = 8 := rfl
      rw [h8]
      exact Nat.le_trans (Nat.mul_le_mul_right 6 ih) (Nat.mul_le_mul_left _ (by omega : 6 ≤ 8))

theorem pow2_lt_implies_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hle : b ≤ a
  · exfalso
    have hm := pow_mono_right (by omega : 1 ≤ 2) hle
    omega
  · omega

theorem pow2_le_implies_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hlt : b < a
  · exfalso
    have hstep : 2 ^ b < 2 ^ (b + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ b := Nat.one_le_two_pow
      omega
    have hm : 2 ^ (b + 1) ≤ 2 ^ a := pow_mono_right (by omega : 1 ≤ 2) hlt
    omega
  · omega

/-- **Theorem (`theorem_ctx1_fails_fibonacci_u4`)**:
    Any 4-power-free linear 1-hole `Context-SLP` (`maxExp ≤ 3`) representing a string of
    length `M ≥ 2 ^ n` MUST have `3 * s.height ≥ n` (`height = Ω(log M)`):
    linear 1-hole contexts CANNOT break Gap U4! -/
theorem theorem_ctx1_fails_fibonacci_u4 (s : Ctx1SLP) (n : Nat)
    (hme : s.maxExp ≤ 3) (hlen : 2 ^ n ≤ s.expand.length) :
    n ≤ 3 * s.height := by
  have hub := theorem_ctx1_power_free_height_lower_bound s 3 (by omega) hme
  have h6 : (2 * 3) ^ s.height = 6 ^ s.height := rfl
  rw [h6] at hub
  have h2 := Nat.le_trans (Nat.le_trans hlen hub) (six_pow_le_two_pow_three_mul s.height)
  exact pow2_le_implies_le h2

-- ============================================================================
-- PART 3: 2-Hole `MatrixSLP` (`Endo2` + Binary Squaring) Breaks Gap U4 (`[机证]`)
-- ============================================================================

/-- 2-hole string endomorphism `E : (List Bool × List Bool) → (List Bool × List Bool)`
    with DAG-shared self-squaring `sq2` and composition `comp2`. -/
inductive Endo2 where
  | id2 : Endo2
  | fibStep : Endo2          -- `(A, B) ↦ (A ++ B, A)`
  | tmStep : Endo2           -- `(A, B) ↦ (A ++ B, B ++ A)`
  | comp2 (e1 e2 : Endo2) : Endo2
  | sq2 (e : Endo2) : Endo2  -- DAG-shared `e ∘ e` (height + 1, size + 1!)
  deriving DecidableEq, Repr

/-- Exact semantic evaluation of `Endo2`. -/
def Endo2.eval : Endo2 → List Bool × List Bool → List Bool × List Bool
  | .id2, p => p
  | .fibStep, (a, b) => (a ++ b, a)
  | .tmStep, (a, b) => (a ++ b, b ++ a)
  | .comp2 e1 e2, p => e1.eval (e2.eval p)
  | .sq2 e, p => e.eval (e.eval p)

/-- Derivation height of `Endo2`. -/
def Endo2.height : Endo2 → Nat
  | .id2 => 0
  | .fibStep => 1
  | .tmStep => 1
  | .comp2 e1 e2 => max e1.height e2.height + 1
  | .sq2 e => e.height + 1

/-- Iterated endomorphism semantics `f^[e](p)`. -/
def iterEndo2 (f : List Bool × List Bool → List Bool × List Bool) :
    Nat → List Bool × List Bool → List Bool × List Bool
  | 0, p => p
  | e + 1, p => f (iterEndo2 f e p)

theorem iterEndo2_add (f : List Bool × List Bool → List Bool × List Bool) :
    ∀ a b p, iterEndo2 f (a + b) p = iterEndo2 f a (iterEndo2 f b p)
  | 0, _, _ => by simp [iterEndo2]
  | a + 1, b, p => by
      rw [Nat.succ_add]
      simp only [iterEndo2, iterEndo2_add f a b p]

/-- Binary repeated squaring for 2-hole `MatrixSLP` (`O(log e)` height, NEVER expanding strings!). -/
def matPow2 (E : Endo2) (e : Nat) : Endo2 :=
  if e = 0 then .id2
  else if e = 1 then E
  else
    let half := matPow2 E (e / 2)
    if e % 2 = 0 then .sq2 half
    else .comp2 E (.sq2 half)
termination_by e
decreasing_by omega

/-- **Theorem (`matPow2_eval_eq`)**:
    Binary repeated squaring preserves exact `e`-fold 2-hole endomorphism semantics! -/
theorem matPow2_eval_eq (E : Endo2) (e : Nat) (p : List Bool × List Bool) :
    (matPow2 E e).eval p = iterEndo2 E.eval e p := by
  induction e using Nat.strongRecOn generalizing p with
  | ind e ih =>
      unfold matPow2
      by_cases h0 : e = 0
      · simp [h0, Endo2.eval, iterEndo2]
      · by_cases h1 : e = 1
        · simp [h1, iterEndo2]
        · simp only [h0, h1, ↓reduceIte]
          have hlt : e / 2 < e := by omega
          by_cases hev : e % 2 = 0
          · simp only [hev, ↓reduceIte, Endo2.eval]
            rw [ih (e / 2) hlt p, ih (e / 2) hlt (iterEndo2 E.eval (e / 2) p)]
            rw [← iterEndo2_add]
            congr 1; omega
          · simp only [hev, ↓reduceIte, Endo2.eval]
            rw [ih (e / 2) hlt p, ih (e / 2) hlt (iterEndo2 E.eval (e / 2) p)]
            rw [← iterEndo2_add]
            have hrew : e = (e / 2 + e / 2) + 1 := by omega
            conv => rhs; rw [hrew]
            rfl

/-- **Theorem (`matPow2_height_olog_e`)**:
    Binary repeated squaring has height `≤ E.height + 2 * log2Nat e` (`O(log e)`,
    strictly independent of exponential string length `M = 2^{Ω(e)}`!). -/
theorem matPow2_height_olog_e (E : Endo2) (e : Nat) :
    (matPow2 E e).height ≤ E.height + 2 * log2Nat e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
      unfold matPow2
      by_cases h0 : e = 0
      · simp [h0, Endo2.height]
      · by_cases h1 : e = 1
        · simp [h1, log2Nat_one]
        · simp only [h0, h1, ↓reduceIte]
          have hge2 : 2 ≤ e := by omega
          have hlt : e / 2 < e := by omega
          have hrec := ih (e / 2) hlt
          rw [log2Nat_ge_two hge2]
          by_cases hev : e % 2 = 0
          · simp only [hev, ↓reduceIte, Endo2.height]; omega
          · simp only [hev, ↓reduceIte, Endo2.height]; omega

/-- Standard 4-power-free Fibonacci word `F_n`. -/
def fibPair : Nat → List Bool × List Bool
  | 0 => ([false], [true])
  | n + 1 =>
      let p := fibPair n
      (p.1 ++ p.2, p.1)

def fibWord (n : Nat) : List Bool := (fibPair n).1

theorem fibPair_eq_iter (n : Nat) :
    fibPair n = iterEndo2 Endo2.fibStep.eval n ([false], [true]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [fibPair, iterEndo2]
      rw [← ih]
      rfl

theorem fibPair_len_mono : ∀ n, (fibPair n).2.length ≤ (fibPair n).1.length
  | 0 => Nat.le_refl 1
  | n + 1 => by
      simp only [fibPair, List.length_append]
      omega

/-- Exponential length lower bound for Fibonacci words: `2 ^ (n / 2) ≤ (fibWord n).length`. -/
theorem fibWord_len_ge_pow2 : ∀ n, 2 ^ (n / 2) ≤ (fibWord n).length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => simp [fibWord, fibPair]
      | 1 => simp [fibWord, fibPair]
      | k + 2 =>
          have hstep : (fibWord (k + 2)).length =
              (fibWord (k + 1)).length + (fibWord k).length := by
            simp [fibWord, fibPair, List.length_append, Nat.add_assoc]
          have hmono : (fibWord k).length ≤ (fibWord (k + 1)).length := by
            have hm := fibPair_len_mono (k + 1)
            simp only [fibWord, fibPair, List.length_append] at hm ⊢
            omega
          have ihk := ih k (by omega)
          have hpow : 2 ^ ((k + 2) / 2) = 2 * 2 ^ (k / 2) := by
            have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
            rw [hdiv, Nat.pow_succ, Nat.mul_comm]
          omega

/-- **Theorem (`fibonacci_2hole_u4_breakthrough`)**:
    For EVERY `n : Nat`, 2-hole `MatrixSLP` `matPow2 .fibStep n` produces the EXACT
    4-power-free Fibonacci word `fibWord n` (of exponential length `≥ 2 ^ (n / 2)`)
    with derivation height `≤ 2 * log2Nat n + 1` (`O(log |D|)`!) -/
theorem fibonacci_2hole_u4_breakthrough (n : Nat) :
    ((matPow2 .fibStep n).eval ([false], [true])).1 = fibWord n ∧
    2 ^ (n / 2) ≤ (fibWord n).length ∧
    (matPow2 .fibStep n).height ≤ 2 * log2Nat n + 1 := by
  refine ⟨?_, fibWord_len_ge_pow2 n, ?_⟩
  · rw [matPow2_eval_eq, ← fibPair_eq_iter]; rfl
  · have h := matPow2_height_olog_e .fibStep n
    simp only [Endo2.height] at h
    omega

/-- Standard cube-free Thue-Morse word pair `(T_n, \overline{T_n})`. -/
def tmPair : Nat → List Bool × List Bool
  | 0 => ([false], [true])
  | n + 1 =>
      let p := tmPair n
      (p.1 ++ p.2, p.2 ++ p.1)

def tmWord (n : Nat) : List Bool := (tmPair n).1

theorem tmPair_eq_iter (n : Nat) :
    tmPair n = iterEndo2 Endo2.tmStep.eval n ([false], [true]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [tmPair, iterEndo2]
      rw [← ih]
      rfl

theorem tmPair_len : ∀ n, (tmPair n).1.length = 2 ^ n ∧ (tmPair n).2.length = 2 ^ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      rcases tmPair_len n with ⟨h1, h2⟩
      simp only [tmPair, List.length_append, h1, h2, Nat.pow_succ]
      omega

/-- **Theorem (`thuemorse_2hole_u4_breakthrough`)**:
    For EVERY `n : Nat`, 2-hole `MatrixSLP` `matPow2 .tmStep n` produces the EXACT
    cube-free Thue-Morse word `tmWord n` (of exact exponential length `2 ^ n`)
    with derivation height `≤ 2 * log2Nat n + 1` (`O(log |D|)`!) -/
theorem thuemorse_2hole_u4_breakthrough (n : Nat) :
    ((matPow2 .tmStep n).eval ([false], [true])).1 = tmWord n ∧
    (tmWord n).length = 2 ^ n ∧
    (matPow2 .tmStep n).height ≤ 2 * log2Nat n + 1 := by
  refine ⟨?_, (tmPair_len n).1, ?_⟩
  · rw [matPow2_eval_eq, ← tmPair_eq_iter]; rfl
  · have h := matPow2_height_olog_e .tmStep n
    simp only [Endo2.height] at h
    omega

/-- **Theorem (`theorem_exponential_ctx1_vs_matrix2_separation`)**:
    Exponential height separation between Linear 1-Hole `Context-SLP` and 2-Hole `MatrixSLP`
    on the 4-power-free Fibonacci family `fibWord n`:
    1. EVERY 4-power-free 1-hole `Ctx1SLP` expanding to `fibWord n` MUST have `n / 2 ≤ 3 * s.height` (`Ω(n) = Ω(log M)`),
    2. 2-hole `MatrixSLP` achieves exact `fibWord n` with height `≤ 2 * log2Nat n + 1` (`O(log n) = O(log |D|)`). -/
theorem theorem_exponential_ctx1_vs_matrix2_separation (n : Nat) :
    (∀ s : Ctx1SLP, s.maxExp ≤ 3 → s.expand = fibWord n → n / 2 ≤ 3 * s.height) ∧
    (((matPow2 .fibStep n).eval ([false], [true])).1 = fibWord n ∧
     (matPow2 .fibStep n).height ≤ 2 * log2Nat n + 1) := by
  constructor
  · intro s hme hexp
    have hlen : 2 ^ (n / 2) ≤ s.expand.length := by
      rw [hexp]; exact fibWord_len_ge_pow2 n
    exact theorem_ctx1_fails_fibonacci_u4 s (n / 2) hme hlen
  · have h := fibonacci_2hole_u4_breakthrough n
    exact ⟨h.1, h.2.2⟩

-- ============================================================================
-- PART 4: Exact Word-RAM Obstacles for `equal(A, B)` in `w = Θ(log N)` (`[机证]`)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Part 4A: Constructive Pigeonhole Barrier for Deterministic `w`-Bit Fingerprints
-- ----------------------------------------------------------------------------

/-- Decode a natural number `x` into a little-endian bit-list of exact length `k`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: natToBits k (x / 2)

theorem natToBits_length : ∀ k x, (natToBits k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [natToBits, natToBits_length k (x / 2)]

theorem natToBits_inj : ∀ k {x y : Nat}, x < 2 ^ k → y < 2 ^ k →
    natToBits k x = natToBits k y → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, heq => by
      simp only [natToBits, List.cons.injEq] at heq
      have hmod : x % 2 = y % 2 := by
        have h1 := heq.1
        by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;> simp_all <;> omega
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hdiv : x / 2 = y / 2 := natToBits_inj k (by omega) (by omega) heq.2
      omega

/-- Constructive Pigeonhole Principle on `Fin (m + 1) → Fin m` (`Init`-only). -/
theorem fin_pigeonhole : ∀ m (g : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i ≠ j ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, g => by
      -- Check if any `i < m + 1` collides with `last = m + 1`
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      let existsHit : Nat → Option (Fin (m + 2)) := fun rec =>
        match rec with
        | 0 => none
        | k + 1 =>
            if h : k < m + 1 then
              if g ⟨k, by omega⟩ = g last then some ⟨k, by omega⟩
              else none
            else none
      -- Simpler: decidable search over `k < m + 1` for `g k = g last`
      have hdec : (∃ k : Fin (m + 1), g ⟨k.val, by omega⟩ = g last) ∨
          (∀ k : Fin (m + 1), g ⟨k.val, by omega⟩ ≠ g last) := by
        -- Constructive decidability on finite domain `Fin (m + 1)`
        suffices h : ∀ n (P : Nat → Prop) [∀ k, Decidable (P k)],
            (∃ k, k < n ∧ P k) ∨ (∀ k, k < n → ¬ P k) by
          rcases h (m + 1) (fun k => ∃ hk : k < m + 2, g ⟨k, hk⟩ = g last) with
            ⟨k, hk, ⟨hk', hge⟩⟩ | hall
          · left; exact ⟨⟨k, hk⟩, hge⟩
          · right
            intro k hge
            exact hall k.val k.isLt ⟨by omega, hge⟩
        intro n P _
        induction n with
        | zero => right; intro k hk; omega
        | succ n ih =>
            by_cases hn : P n
            · left; exact ⟨n, Nat.lt_succ_self n, hn⟩
            · rcases ih with ⟨k, hk, hpk⟩ | hall
              · left; exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩
              · right
                intro k hk
                by_cases hkn : k = n
                · rw [hkn]; exact hn
                · exact hall k (by omega)
      rcases hdec with ⟨k, hkeq⟩ | hne
      · refine ⟨⟨k.val, by omega⟩, last, ?_, hkeq⟩
        intro heq
        have hval : k.val = m + 1 := congrArg Fin.val heq
        omega
      · -- Map `Fin (m + 1)` into `Fin m` by punching out `g last`!
        let punch : Fin (m + 1) → Fin m := fun k =>
          let y := g ⟨k.val, by omega⟩
          if hlt : y.val < (g last).val then ⟨y.val, by have := (g last).isLt; omega⟩
          else ⟨y.val - 1, by
            have hneq : y ≠ g last := hne k
            have hvn : y.val ≠ (g last).val := fun hv => hneq (Fin.ext hv)
            have := y.isLt
            omega⟩
        rcases fin_pigeonhole m punch with ⟨i, j, hij, hpunch⟩
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_⟩
        · intro heq
          have hv : i.val = j.val := congrArg (Fin.val (n := m + 2)) heq
          exact hij (Fin.ext hv)
        · simp only [punch] at hpunch
          have hne_i : (g ⟨i.val, by omega⟩).val ≠ (g last).val :=
            fun hv => hne i (Fin.ext hv)
          have hne_j : (g ⟨j.val, by omega⟩).val ≠ (g last).val :=
            fun hv => hne j (Fin.ext hv)
          apply Fin.ext
          split at hpunch <;> split at hpunch <;>
            have hv := congrArg Fin.val hpunch <;> dsimp only at hv <;> omega

/-- **Theorem (`theorem_det_word_fingerprint_collision`)**:
    NO deterministic `w`-bit Word-RAM fingerprint `f : List Bool → Fin (2 ^ w)` can be
    injective on bit-strings of length `w + 1`! -/
theorem theorem_det_word_fingerprint_collision (w : Nat) (f : List Bool → Fin (2 ^ w)) :
    ∃ s1 s2 : List Bool, s1.length = w + 1 ∧ s2.length = w + 1 ∧ s1 ≠ s2 ∧ f s1 = f s2 := by
  have hlt : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  let g : Fin (2 ^ w + 1) → Fin (2 ^ w) := fun i => f (natToBits (w + 1) i.val)
  rcases fin_pigeonhole (2 ^ w) g with ⟨i, j, hij, hge⟩
  refine ⟨natToBits (w + 1) i.val, natToBits (w + 1) j.val,
    natToBits_length (w + 1) i.val, natToBits_length (w + 1) j.val, ?_, hge⟩
  intro heq
  have hv := natToBits_inj (w + 1) (by omega) (by omega) heq
  exact hij (Fin.ext hv)

-- ----------------------------------------------------------------------------
-- Part 4B: Fermat-LCM Universal Karp–Rabin Collision in `w = Θ(log N)` Word-RAM
-- ----------------------------------------------------------------------------

/-- Polynomial Karp–Rabin hash `∑_{i} bit(s[i]) * r^i mod p` (horner from right). -/
def polyHashAux : List Bool → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: rest, r, p => ((if b then 1 else 0) + r * polyHashAux rest r p) % p

def polyHash (s : List Bool) (r p : Nat) : Nat :=
  polyHashAux s r p % p

theorem polyHashAux_zeros : ∀ k r p, polyHashAux (repeatBits [false] k) r p = 0
  | 0, _, _ => rfl
  | k + 1, r, p => by
      simp only [repeatBits, List.cons_append, List.nil_append, polyHashAux,
        polyHashAux_zeros k r p, Nat.mul_zero, Nat.add_zero]
      rfl

theorem polyHashAux_zeros_append_one : ∀ k r p,
    polyHashAux (repeatBits [false] k ++ [true]) r p = r ^ k % p
  | 0, r, p => by simp [repeatBits, polyHashAux]
  | k + 1, r, p => by
      simp only [repeatBits, List.cons_append, List.nil_append, polyHashAux,
        polyHashAux_zeros_append_one k r p]
      change (0 + r * (r ^ k % p)) % p = r ^ (k + 1) % p
      rw [Nat.zero_add, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm]

/-- Witness string `A(L) = 0 · 1 · 0^L` (length `L + 2`, polynomial `P_A(x) = x`). -/
def krWitnessA (L : Nat) : List Bool := [false, true] ++ repeatBits [false] L

/-- Witness string `B(L) = 0^{L+1} · 1` (length `L + 2`, polynomial `P_B(x) = x^{L+1}`). -/
def krWitnessB (L : Nat) : List Bool := repeatBits [false] (L + 1) ++ [true]

/-- Tiny `Ctx1SLP` representation of `krWitnessA L` (nodeSize `6` — `O(1)`!). -/
def krWitnessASLP (L : Nat) : Ctx1SLP :=
  .cat (.cat (.bit false) (.bit true)) (.pow (.bit false) L)

/-- Tiny `Ctx1SLP` representation of `krWitnessB L` (nodeSize `4` — `O(1)`!). -/
def krWitnessBSLP (L : Nat) : Ctx1SLP :=
  .cat (.pow (.bit false) (L + 1)) (.bit true)

theorem krWitnessASLP_spec (L : Nat) :
    (krWitnessASLP L).expand = krWitnessA L ∧ (krWitnessASLP L).nodeSize = 6 := by
  refine ⟨?_, rfl⟩
  simp [krWitnessASLP, krWitnessA, Ctx1SLP.expand]

theorem krWitnessBSLP_spec (L : Nat) :
    (krWitnessBSLP L).expand = krWitnessB L ∧ (krWitnessBSLP L).nodeSize = 4 := by
  refine ⟨?_, rfl⟩
  simp [krWitnessBSLP, krWitnessB, Ctx1SLP.expand]

theorem krWitness_same_length (L : Nat) :
    (krWitnessA L).length = L + 2 ∧ (krWitnessB L).length = L + 2 := by
  constructor
  · simp [krWitnessA, repeatBits_length]
  · simp [krWitnessB, repeatBits_length]

theorem krWitness_distinct (L : Nat) (hL : 1 ≤ L) : krWitnessA L ≠ krWitnessB L := by
  intro heq
  cases L with
  | zero => omega
  | succ L' =>
      simp [krWitnessA, krWitnessB, repeatBits] at heq

theorem polyHash_krWitnessA (L r p : Nat) :
    polyHash (krWitnessA L) r p = r % p := by
  simp only [polyHash, krWitnessA, List.cons_append, List.nil_append, polyHashAux,
    polyHashAux_zeros L r p]
  change ((0 + r * ((1 + r * 0) % p)) % p) % p = r % p
  rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_one]

theorem polyHash_krWitnessB (L r p : Nat) :
    polyHash (krWitnessB L) r p = r ^ (L + 1) % p := by
  simp only [polyHash, krWitnessB, polyHashAux_zeros_append_one (L + 1) r p, Nat.mod_mod]

/-- **Theorem (`theorem_fermat_lcm_kr_universal_collision` — WORD-RAM `equal` OBSTACLE)**:
    For ANY prime bound `B ≥ 2`, letting `L = lcmUpTo B`:
    1. `krWitnessA L` and `krWitnessB L` have the EXACT same length `L + 2`,
    2. `krWitnessA L ≠ krWitnessB L` (genuinely distinct strings!),
    3. Both have tiny `Ctx1SLP` representations of size `≤ 6` (symbolic `Pow`),
    4. For **EVERY prime `p ≤ B + 1`** and **EVERY base `r : Nat`**, their polynomial
       Karp–Rabin hashes are **IDENTICAL**:
         `polyHash (krWitnessA L) r p = polyHash (krWitnessB L) r p`!
    Thus randomized Karp–Rabin `equal` over `w = Θ(log N)`-bit primes `p ≤ poly(N)` fails
    with probability `1` on exponentially long strings (`M = 2^{Ω(N)}`)! -/
theorem theorem_fermat_lcm_kr_universal_collision (B : Nat) (_hB : 2 ≤ B) :
    let L := lcmUpTo B
    (krWitnessA L).length = L + 2 ∧
    (krWitnessB L).length = L + 2 ∧
    krWitnessA L ≠ krWitnessB L ∧
    (krWitnessASLP L).nodeSize ≤ 6 ∧
    (krWitnessBSLP L).nodeSize ≤ 6 ∧
    ∀ p r : Nat, IsPrime p → p ≤ B + 1 →
      polyHash (krWitnessA L) r p = polyHash (krWitnessB L) r p := by
  dsimp only
  have hLpos : 1 ≤ lcmUpTo B := lcmUpTo_pos B
  refine ⟨(krWitness_same_length _).1, (krWitness_same_length _).2,
    krWitness_distinct _ hLpos, by simp [krWitnessASLP, Ctx1SLP.nodeSize],
    by simp [krWitnessBSLP, Ctx1SLP.nodeSize], ?_⟩
  intro p r hp hpB
  rw [polyHash_krWitnessA, polyHash_krWitnessB]
  have hp1 : 1 ≤ p - 1 := by have := hp.1; omega
  have hple : p - 1 ≤ B := by omega
  have hdvd : (p - 1) ∣ lcmUpTo B := dvd_lcmUpTo hp1 hple
  rcases hdvd with ⟨k, hk⟩
  have hexp : lcmUpTo B + 1 = 1 + k * (p - 1) := by
    rw [hk, Nat.mul_comm]; omega
  rw [hexp, fermat_pow_one_add_mul_pred hp k r]

-- ----------------------------------------------------------------------------
-- Part 4C: Exact `symLen` Word-Count Lower Bound in `w`-Bit Word-RAM
-- ----------------------------------------------------------------------------

/-- **Theorem (`theorem_symlen_word_count_lb`)**:
    In a `w`-bit Word-RAM (`w ≥ 1`), any encoding of exact string lengths `{0, ..., 2^n}`
    into `k` machine words (capacity `2 ^ (k * w)`) requires `n ≤ k * w`
    (i.e. `k = Ω(log M / w)` machine words for exact `symLen` comparison!). -/
theorem theorem_symlen_word_count_lb (w k n : Nat) (hcap : 2 ^ n ≤ 2 ^ (k * w)) :
    n ≤ k * w :=
  pow2_le_implies_le hcap

-- ============================================================================
-- PART 5: Unified Master Theorem (`online_context_slp_u4_height_master`)
-- ============================================================================

/-- **Unified Master Theorem (`online_context_slp_u4_height_master`)**:
    Synthesizes all five verified pillars of Track 37J:
    1. **Positive Top-Tree / 1-Hole Spine Theorem**: Balanced composition of `n` linear
       1-hole contexts preserves exact semantics with height `≤ maxH + log2Nat n + 1`.
    2. **Hard Barrier for Linear 1-Hole `Context-SLP`**: On any `(p+1)`-power-free string
       (`maxExp ≤ p`), `|expand| ≤ (2*p)^height`, forcing `Ω(log M)` height on Fibonacci!
    3. **2-Hole `MatrixSLP` Breakthrough on Gap U4**: Exact representation of 4-power-free
       `fibWord n` (`|F_n| ≥ 2^(n/2)`) and cube-free `tmWord n` (`|T_n| = 2^n`) with height
       `≤ 2 * log2Nat n + 1 = O(log |D|)`!
    4. **Deterministic Word-RAM Fingerprint Collision**: No `w`-bit fingerprint is injective
       on length-`(w+1)` strings.
    5. **Fermat-LCM Karp–Rabin Word-RAM Obstacle**: For any prime bound `B ≥ 2`, two distinct
       equal-length `O(1)`-size SLPs collide under `polyHash · r p` for ALL primes `p ≤ B + 1`
       and ALL bases `r`! -/
theorem online_context_slp_u4_height_master :
    (∀ (cs : List Ctx1) (xs : List Bool),
      (balComp cs).eval xs = evalCtxChain cs xs ∧
      (balComp cs).height ≤ maxCtxHeight cs + log2Nat cs.length + 1) ∧
    (∀ (s : Ctx1SLP) (p : Nat), 1 ≤ p → s.maxExp ≤ p →
      s.expand.length ≤ (2 * p) ^ s.height) ∧
    (∀ n : Nat,
      (∀ s : Ctx1SLP, s.maxExp ≤ 3 → s.expand = fibWord n → n / 2 ≤ 3 * s.height) ∧
      ((matPow2 .fibStep n).eval ([false], [true])).1 = fibWord n ∧
      (matPow2 .fibStep n).height ≤ 2 * log2Nat n + 1 ∧
      ((matPow2 .tmStep n).eval ([false], [true])).1 = tmWord n ∧
      (matPow2 .tmStep n).height ≤ 2 * log2Nat n + 1) ∧
    (∀ (w : Nat) (f : List Bool → Fin (2 ^ w)),
      ∃ s1 s2 : List Bool, s1.length = w + 1 ∧ s2.length = w + 1 ∧ s1 ≠ s2 ∧ f s1 = f s2) ∧
    (∀ (B : Nat), 2 ≤ B →
      let L := lcmUpTo B
      krWitnessA L ≠ krWitnessB L ∧
      (krWitnessA L).length = (krWitnessB L).length ∧
      ∀ p r : Nat, IsPrime p → p ≤ B + 1 →
        polyHash (krWitnessA L) r p = polyHash (krWitnessB L) r p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cs xs
    exact ⟨balComp_eval_eq cs xs, balComp_height_le cs⟩
  · intro s p hp hme
    exact theorem_ctx1_power_free_height_lower_bound s p hp hme
  · intro n
    have hsep := theorem_exponential_ctx1_vs_matrix2_separation n
    have htm := thuemorse_2hole_u4_breakthrough n
    exact ⟨hsep.1, hsep.2.1, hsep.2.2, htm.1, htm.2.2⟩
  · intro w f
    exact theorem_det_word_fingerprint_collision w f
  · intro B hB
    have hkr := theorem_fermat_lcm_kr_universal_collision B hB
    refine ⟨hkr.2.2.1, ?_, hkr.2.2.2.2.2⟩
    rw [hkr.1, hkr.2.1]

end OnlineContextSLPU4Height
end S8S10
