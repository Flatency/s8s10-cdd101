/-!
# Binary `SLP-EQ` ↔ Univariate `SLP-PIT`, Thue–Morse Cube-Freeness,
# Recompression $\Omega(\log N)$ Round Barrier & Linear `Transport` Separation
# (`SLPEqPITAndRecompressionBounds.lean` — Sprint 24 Track 24C, Candidate 101 / `s8s10-cdd101`)

Standalone, `Init`-only, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4.24.0
formalization mechanizing FOUR interconnected theoretical results:

## Part 1: Exact Isomorphism Between Binary `SLP-EQ` and Univariate $\{0,1\}$-`SLP-PIT`
- Compressed binary SLPs `BitSLP` (`eps | lit | cat | pow`) with exact `slpLen` metadata,
  direct bottom-up polynomial evaluation `polyVal`, and decompressed semantics `evalBits`.
- `polyVal_cat`: exact concatenation law `polyVal (.cat a b) x = polyVal a x + x ^ slpLen a * polyVal b x`.
- `bitsEqual_iff_radix2_and_len`: carry-free radix-2 bijection
  `evalBits a = evalBits b ↔ (slpLen a = slpLen b ∧ polyVal a 2 = polyVal b 2)`.
- `bitsEqual_iff_polyEqual`: exact univariate polynomial identity testing isomorphism
  `evalBits a = evalBits b ↔ (slpLen a = slpLen b ∧ ∀ x, polyVal a x = polyVal b x)`.
- `adv_fools_modular_eval` & `adv_fools_cyclotomic_folding`: explicit adversarial SLP family
  `1 · 0^d` vs `0^d · 1` proving that small-prime modular testing and $x^k - 1$ cyclotomic
  folding are simultaneously fooled for every divisor $k \mid d$ (and every prime $p$ with
  $2^d \equiv 1 \pmod p$).

## Part 2: Thue–Morse Overlap-Freeness & Cube-Freeness (Thue 1912)
- Formalizes the Thue–Morse morphism `tmMorph` (`0 ↦ 01`, `1 ↦ 10`), `tmWord k`, and the
  equivalent doubling SLP `tmSLP k` (`evalBits (tmSLP k) = tmWord k`, length `2 ^ k`).
- `tmMorph_preserves_overlapFree`: clean even-$p$ descent + uniform odd-$p$ strict-alternation
  contradiction proving `OverlapFree w → OverlapFree (tmMorph w)`.
- `thueMorse_overlapFree` & `thueMorse_cubeFree`: every Thue–Morse word `tmWord k` is
  overlap-free and cube-free (zero substrings of the form `u ++ u ++ u` with `u ≠ []`).

## Part 3: Unconditional $\Omega(\log N)$ Round Lower Bound for Local + `Pow` Recompression
- `powerFree_preserved_by_nonErasing`: $(e_{\max}+1)$-power-freeness is strictly invariant
  across every round of ANY non-erasing grammar/block recompression.
- `recompression_rounds_omega_logN`: for ANY $(e_{\max}+1)$-power-free string $w_0$ ($e_{\max} \ge 1$),
  ANY $R$-round bounded-window ($B$) + `Pow(u, e)` ($|u| \le B$) recompression trace
  $w_0 \to^* w_R$ satisfies `w0.length ≤ (B * e_max) ^ R * wR.length`.
- `thueMorse_recompression_rounds_lower_bound`: on `tmWord k` (length `2^k`, cube-free `e_max = 2`),
  reducing to a single symbol forces `2 ^ k ≤ (2 * B) ^ R` (and for standard Jeż recompression
  `B = 2`, `2 * R ≥ k`, i.e. $\Omega(k) = \Omega(g)$ rounds).

## Part 4: Exact Separation — $O(k)$ DAG-Memoized `Transport` vs $\Omega(k)$ Recompression Rounds
- Constructs the globally 1-bit misaligned Thue–Morse SLP `tmShiftSLP k` whose every internal
  `cat` boundary is shifted by 1 bit from `tmSLP k`.
- Formalizes the DAG-memoized relational `Transport(L, X, Y, R)` derivation certificate
  `TransportCert` and proves `transportCert_sound`.
- `thueMorse_transport_linear_vs_recomp_rounds`: proves simultaneously that:
  1. `evalBits (tmSLP k) = evalBits (tmShiftSLP k)` has length `2 ^ k` and is `CubeFree`;
  2. There exists a sound DAG-memoized `TransportCert` of length `≤ 6 * k + 8` ($O(k) = O(g)$
     total derivation steps!) proving `tmSLP k = tmShiftSLP k`;
  3. EVERY $R$-round local bounded-window ($B$) + `Pow` recompression of `tmWord k` to a
     single symbol satisfies `2 ^ k ≤ (2 * B) ^ R` (hence `2 * R ≥ k` for `B = 2`).
-/

namespace S8S10.SLPEqPITAndRecompressionBounds

/-! ============================================================================
    UTILITY LEMMAS (List repetition, power arithmetic, `Init`-only)
    ============================================================================ -/

/-- Repeat a list `u` exactly `e` times (`u^e`). -/
def repeatList {α : Type} (u : List α) : Nat → List α
  | 0 => []
  | e + 1 => u ++ repeatList u e

@[simp] theorem repeatList_zero {α : Type} (u : List α) : repeatList u 0 = [] := rfl

@[simp] theorem repeatList_succ {α : Type} (u : List α) (e : Nat) :
    repeatList u (e + 1) = u ++ repeatList u e := rfl

theorem repeatList_length {α : Type} (u : List α) (e : Nat) :
    (repeatList u e).length = e * u.length := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp [repeatList, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatList_add {α : Type} (u : List α) (e1 e2 : Nat) :
    repeatList u (e1 + e2) = repeatList u e1 ++ repeatList u e2 := by
  induction e1 with
  | zero => simp
  | succ e1 ih =>
    simp [Nat.succ_add, repeatList, ih, List.append_assoc]

theorem flatMap_repeatList {α β : Type} (f : α → List β) (u : List α) (e : Nat) :
    (repeatList u e).flatMap f = repeatList (u.flatMap f) e := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp [repeatList, List.flatMap_append, ih]

theorem flatMap_eq_nil_iff {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = [] ↔ ∀ x ∈ xs, f x = [] := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp [List.flatMap_cons, List.append_eq_nil_iff, ih]

theorem flatMap_ne_nil_of_nonErasing {α β : Type} (f : α → List β)
    (hf : ∀ a, f a ≠ []) {xs : List α} (hxs : xs ≠ []) :
    xs.flatMap f ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons x rest =>
    intro h
    have hfx : f x = [] := (List.append_eq_nil_iff.mp h).1
    exact hf x hfx

theorem nat_pow_le_pow_right {a b n : Nat} (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simpa [Nat.pow_succ] using Nat.mul_le_mul ih h

theorem list_length_pos_of_ne_nil {α : Type} {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.zero_lt_succ _

theorem nat_two_pow_le_two_pow_iff {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hba : b + 1 ≤ a := by omega
    have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hba
    have h2 : 2 ^ (b + 1) ≤ 2 ^ b := Nat.le_trans h1 h
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2)
    have h3 : 2 ^ b * 2 ≤ 2 ^ b := by simpa [Nat.pow_succ] using h2
    omega

/-! ============================================================================
    PART 1 — Binary `SLP-EQ` ↔ Univariate `{0,1}`-`SLP-PIT` & Adversarial CRT
    ============================================================================ -/

/-- Binary Straight-Line Program (AST with `eps`, `lit`, `cat`, `pow`). -/
inductive BitSLP where
  | eps : BitSLP
  | lit : Bool → BitSLP
  | cat : BitSLP → BitSLP → BitSLP
  | pow : BitSLP → Nat → BitSLP
  deriving Repr, DecidableEq

/-- Exact bitstring evaluation `evalBits : BitSLP → List Bool`. -/
def evalBits : BitSLP → List Bool
  | .eps => []
  | .lit b => [b]
  | .cat a b => evalBits a ++ evalBits b
  | .pow a e => repeatList (evalBits a) e

/-- Exact `O(1)`-per-gate length metadata `slpLen : BitSLP → Nat`. -/
def slpLen : BitSLP → Nat
  | .eps => 0
  | .lit _ => 1
  | .cat a b => slpLen a + slpLen b
  | .pow a e => e * slpLen a

theorem slpLen_eq_length (s : BitSLP) : (evalBits s).length = slpLen s := by
  induction s with
  | eps => rfl
  | lit b => rfl
  | cat a b iha ihb => simp [evalBits, slpLen, List.length_append, iha, ihb]
  | pow a e iha => simp [evalBits, slpLen, repeatList_length, iha]

/-- Bit value `false ↦ 0`, `true ↦ 1`. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

/-- Geometric series `1 + r + r^2 + ... + r^{e-1}` used by compressed `pow` gates. -/
def geomSum (r : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => 1 + r * geomSum r e

/-- Little-endian univariate `{0,1}`-polynomial evaluation `P_w(x) = ∑_{i<|w|} w_i x^i`. -/
def polyEval : List Bool → Nat → Nat
  | [], _ => 0
  | b :: rest, x => bitNat b + x * polyEval rest x

/-- Little-endian radix-2 integer valuation `val_2(w) = P_w(2)`. -/
def radix2 (w : List Bool) : Nat := polyEval w 2

/-- Direct compressed arithmetic SLP compilation `polyVal s x` (no decompression). -/
def polyVal : BitSLP → Nat → Nat
  | .eps, _ => 0
  | .lit b, _ => bitNat b
  | .cat a b, x => polyVal a x + x ^ slpLen a * polyVal b x
  | .pow a e, x => polyVal a x * geomSum (x ^ slpLen a) e

@[simp] theorem polyVal_cat (a b : BitSLP) (x : Nat) :
    polyVal (.cat a b) x = polyVal a x + x ^ slpLen a * polyVal b x := rfl

@[simp] theorem radix2_cat (a b : BitSLP) :
    polyVal (.cat a b) 2 = polyVal a 2 + 2 ^ slpLen a * polyVal b 2 := rfl

theorem polyEval_append (u v : List Bool) (x : Nat) :
    polyEval (u ++ v) x = polyEval u x + x ^ u.length * polyEval v x := by
  induction u with
  | nil => simp [polyEval]
  | cons b rest ih =>
    simp only [List.cons_append, polyEval, List.length_cons, ih]
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.pow_succ']

theorem radix2_append (u v : List Bool) :
    radix2 (u ++ v) = radix2 u + 2 ^ u.length * radix2 v :=
  polyEval_append u v 2

theorem polyEval_repeatList (u : List Bool) (e x : Nat) :
    polyEval (repeatList u e) x = polyEval u x * geomSum (x ^ u.length) e := by
  induction e with
  | zero => simp [repeatList, polyEval, geomSum]
  | succ e ih =>
    rw [repeatList_succ, polyEval_append, ih, geomSum, Nat.mul_add, Nat.mul_one]
    have hcomm : x ^ u.length * (polyEval u x * geomSum (x ^ u.length) e) =
        polyEval u x * (x ^ u.length * geomSum (x ^ u.length) e) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (x ^ u.length) (polyEval u x), Nat.mul_assoc]
    rw [hcomm]

/-- Exact equivalence between compressed arithmetic SLP compilation and decompressed polynomial. -/
theorem polyVal_eq_polyEval (s : BitSLP) (x : Nat) :
    polyVal s x = polyEval (evalBits s) x := by
  induction s with
  | eps => rfl
  | lit b => simp [polyVal, evalBits, polyEval]
  | cat a b iha ihb =>
    simp only [polyVal, evalBits, polyEval_append, iha, ihb, slpLen_eq_length]
  | pow a e iha =>
    simp only [polyVal, evalBits, polyEval_repeatList, iha, slpLen_eq_length]

/-- Carry-free uniqueness of radix-2 representation on equal-length bitstrings. -/
theorem list_eq_of_radix2_eq_of_length_eq :
    ∀ {u v : List Bool}, u.length = v.length → radix2 u = radix2 v → u = v
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | b1 :: r1, b2 :: r2, hlen, hval => by
    have hlen' : r1.length = r2.length := Nat.succ.inj hlen
    simp only [radix2, polyEval] at hval
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · simp [bitNat] at hval; omega
      · simp [bitNat] at hval; omega
      · rfl
    subst hb
    have htail : radix2 r1 = radix2 r2 := by
      simp only [radix2]
      omega
    have hr : r1 = r2 := list_eq_of_radix2_eq_of_length_eq hlen' htail
    rw [hr]

/-- **Theorem 1.1 (`bitsEqual_iff_radix2_and_len`)**:
    Exact bijection between binary `SLP-EQ` and radix-2 integer equality + length equality. -/
theorem bitsEqual_iff_radix2_and_len (a b : BitSLP) :
    evalBits a = evalBits b ↔ (slpLen a = slpLen b ∧ polyVal a 2 = polyVal b 2) := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [← slpLen_eq_length a, ← slpLen_eq_length b, heq]
    · rw [polyVal_eq_polyEval, polyVal_eq_polyEval, heq]
  · rintro ⟨hlen, hval⟩
    rw [← slpLen_eq_length a, ← slpLen_eq_length b] at hlen
    rw [polyVal_eq_polyEval, polyVal_eq_polyEval] at hval
    exact list_eq_of_radix2_eq_of_length_eq hlen hval

/-- **Theorem 1.2 (`bitsEqual_iff_polyEqual`)**:
    Exact isomorphism between binary `SLP-EQ` and univariate `{0,1}`-`SLP-PIT`. -/
theorem bitsEqual_iff_polyEqual (a b : BitSLP) :
    evalBits a = evalBits b ↔ (slpLen a = slpLen b ∧ ∀ x : Nat, polyVal a x = polyVal b x) := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [← slpLen_eq_length a, ← slpLen_eq_length b, heq]
    · intro x
      rw [polyVal_eq_polyEval, polyVal_eq_polyEval, heq]
  · rintro ⟨hlen, hpoly⟩
    exact (bitsEqual_iff_radix2_and_len a b).mpr ⟨hlen, hpoly 2⟩

/-! ### 1.3 Adversarial Small-Prime CRT & Cyclotomic `(x^k - 1)` Folding Blind-Spot -/

/-- Adversarial witness pair `1 · 0^d` vs `0^d · 1` (compact `pow` SLP). -/
def advA (d : Nat) : BitSLP := .cat (.lit true) (.pow (.lit false) d)
def advB (d : Nat) : BitSLP := .cat (.pow (.lit false) d) (.lit true)

theorem slpLen_advA (d : Nat) : slpLen (advA d) = d + 1 := by
  simp [advA, slpLen, Nat.add_comm]

theorem slpLen_advB (d : Nat) : slpLen (advB d) = d + 1 := by
  simp [advB, slpLen]

theorem polyVal_advA (d x : Nat) : polyVal (advA d) x = 1 := by
  simp [advA, polyVal, bitNat]

theorem polyVal_advB (d x : Nat) : polyVal (advB d) x = x ^ d := by
  simp [advB, polyVal, slpLen, bitNat]

theorem adv_evalBits_ne {d : Nat} (hd : 0 < d) : evalBits (advA d) ≠ evalBits (advB d) := by
  intro heq
  cases d with
  | zero => exact Nat.lt_irrefl 0 hd
  | succ d' =>
    simp [advA, advB, evalBits, repeatList] at heq

theorem nat_pow_mod_eq_one_of_dvd {x m k d : Nat} (hk : x ^ k % m = 1 % m) (hdvd : k ∣ d) :
    x ^ d % m = 1 % m := by
  rcases hdvd with ⟨q, rfl⟩
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hk, ← Nat.mul_mod, Nat.one_mul]

/-- **Theorem 1.3 (`adv_fools_modular_eval`)**:
    For ANY modulus `m` and base `x` whose multiplicative order divides `d`
    (e.g., `x = 2` and every odd prime `p` with `(p - 1) ∣ d`), `advA d` and `advB d`
    are distinct equal-length SLPs yet collide modulo `m`. -/
theorem adv_fools_modular_eval {d m k x : Nat} (hd : 0 < d)
    (hk : x ^ k % m = 1 % m) (hdvd : k ∣ d) :
    evalBits (advA d) ≠ evalBits (advB d) ∧
    slpLen (advA d) = slpLen (advB d) ∧
    polyVal (advA d) x % m = polyVal (advB d) x % m := by
  refine ⟨adv_evalBits_ne hd, by rw [slpLen_advA, slpLen_advB], ?_⟩
  rw [polyVal_advA, polyVal_advB, nat_pow_mod_eq_one_of_dvd hk hdvd]

/-- Coefficient of `x^r` in `P_w(x) mod (x^k - 1)` over `Nat` (exact cyclotomic folding). -/
def cyclicFoldAux (k r : Nat) : Nat → List Bool → Nat
  | _, [] => 0
  | pos, b :: rest =>
    (if pos % k == r then bitNat b else 0) + cyclicFoldAux k r (pos + 1) rest

def cyclicFold (w : List Bool) (k r : Nat) : Nat := cyclicFoldAux k r 0 w

theorem cyclicFoldAux_append (k r pos : Nat) (u v : List Bool) :
    cyclicFoldAux k r pos (u ++ v) =
      cyclicFoldAux k r pos u + cyclicFoldAux k r (pos + u.length) v := by
  induction u generalizing pos with
  | nil => simp [cyclicFoldAux]
  | cons b rest ih =>
    simp only [List.cons_append, cyclicFoldAux, List.length_cons, ih]
    rw [show pos + 1 + rest.length = pos + (rest.length + 1) by omega, Nat.add_assoc]

theorem cyclicFoldAux_zeros (k r pos d : Nat) :
    cyclicFoldAux k r pos (repeatList [false] d) = 0 := by
  induction d generalizing pos with
  | zero => rfl
  | succ d ih =>
    simp [repeatList, cyclicFoldAux, bitNat, ih]

/-- **Theorem 1.4 (`adv_fools_cyclotomic_folding`)**:
    Whenever `k ∣ d` (`d > 0`), `advA d` and `advB d` are distinct equal-length SLPs
    yet have IDENTICAL cyclotomic `(x^k - 1)`-folded coefficient vectors for EVERY residue `r`. -/
theorem adv_fools_cyclotomic_folding {d k : Nat} (hd : 0 < d) (hdvd : k ∣ d) :
    evalBits (advA d) ≠ evalBits (advB d) ∧
    ∀ r : Nat, cyclicFold (evalBits (advA d)) k r = cyclicFold (evalBits (advB d)) k r := by
  refine ⟨adv_evalBits_ne hd, fun r => ?_⟩
  simp only [cyclicFold, advA, advB, evalBits]
  rw [cyclicFoldAux_append, cyclicFoldAux_append]
  rw [cyclicFoldAux_zeros, cyclicFoldAux_zeros]
  have hlen : (repeatList [false] d).length = d := by simp [repeatList_length]
  rw [hlen, Nat.zero_add]
  have hmod : d % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hzero : 0 % k = 0 := Nat.zero_mod k
  simp [cyclicFoldAux, hmod, hzero]

/-! ============================================================================
    PART 2 — Thue–Morse Morphism, Overlap-Freeness & Cube-Freeness (Thue 1912)
    ============================================================================ -/

/-- Thue–Morse uniform 2-morphism `0 ↦ 01`, `1 ↦ 10`. -/
def tmStep : Bool → List Bool
  | false => [false, true]
  | true => [true, false]

def tmMorph (w : List Bool) : List Bool := w.flatMap tmStep

/-- Iterated Thue–Morse word `tmWord k = μ^k(0)` of length `2^k`. -/
def tmWord : Nat → List Bool
  | 0 => [false]
  | k + 1 => tmMorph (tmWord k)

-- Doubling SLP for Thue–Morse (`T_k`, `U_k`) of DAG size `2k + 2` and length `2^k`.
mutual
  def tmSLP : Nat → BitSLP
    | 0 => .lit false
    | k + 1 => .cat (tmSLP k) (tmBarSLP k)

  def tmBarSLP : Nat → BitSLP
    | 0 => .lit true
    | k + 1 => .cat (tmBarSLP k) (tmSLP k)
end

theorem tmMorph_length (w : List Bool) : (tmMorph w).length = 2 * w.length := by
  induction w with
  | nil => simp [tmMorph]
  | cons b rest ih =>
    change (tmStep b ++ tmMorph rest).length = 2 * (rest.length + 1)
    rw [List.length_append, ih]
    cases b <;> simp [tmStep] <;> omega

theorem tmWord_length (k : Nat) : (tmWord k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tmWord, tmMorph_length, ih, Nat.pow_succ']

theorem tmMorph_append (u v : List Bool) :
    tmMorph (u ++ v) = tmMorph u ++ tmMorph v :=
  List.flatMap_append

theorem tmMorph_map_not (w : List Bool) :
    tmMorph (w.map (! ·)) = (tmMorph w).map (! ·) := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change tmStep (!b) ++ tmMorph (rest.map (! ·)) = (tmStep b ++ tmMorph rest).map (! ·)
    rw [List.map_append, ih]
    cases b <;> rfl

theorem tmWord_succ_eq_append (k : Nat) :
    tmWord (k + 1) = tmWord k ++ (tmWord k).map (! ·) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      tmWord (k + 2) = tmMorph (tmWord (k + 1)) := rfl
      _ = tmMorph (tmWord k ++ (tmWord k).map (! ·)) := by rw [ih]
      _ = tmMorph (tmWord k) ++ tmMorph ((tmWord k).map (! ·)) := tmMorph_append _ _
      _ = tmWord (k + 1) ++ (tmWord (k + 1)).map (! ·) := by rw [tmMorph_map_not]; rfl

theorem evalBits_tmSLP_and_bar (k : Nat) :
    evalBits (tmSLP k) = tmWord k ∧ evalBits (tmBarSLP k) = (tmWord k).map (! ·) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihT, ihU⟩
    constructor
    · simp only [tmSLP, evalBits, ihT, ihU]
      exact (tmWord_succ_eq_append k).symm
    · simp only [tmBarSLP, evalBits, ihT, ihU]
      rw [tmWord_succ_eq_append k, List.map_append]
      have hinv : ((tmWord k).map (! ·)).map (! ·) = tmWord k := by
        induction tmWord k with
        | nil => rfl
        | cons b rest ihr => cases b <;> simp [ihr]
      rw [hinv]

theorem evalBits_tmSLP_eq_tmWord (k : Nat) : evalBits (tmSLP k) = tmWord k :=
  (evalBits_tmSLP_and_bar k).1

theorem slpLen_tmSLP (k : Nat) : slpLen (tmSLP k) = 2 ^ k := by
  rw [← slpLen_eq_length, evalBits_tmSLP_eq_tmWord, tmWord_length]

theorem slpLen_tmBarSLP (k : Nat) : slpLen (tmBarSLP k) = 2 ^ k := by
  rw [← slpLen_eq_length, (evalBits_tmSLP_and_bar k).2, List.length_map, tmWord_length]

/-- Exact indexing lemmas for `tmMorph w`:
    even index `2*k` reads `w[k]?`; odd index `2*k + 1` reads `(! ·) <$> w[k]?`. -/
theorem tmMorph_getElem?_even (w : List Bool) (k : Nat) :
    (tmMorph w)[2 * k]? = w[k]? := by
  induction w generalizing k with
  | nil => simp [tmMorph]
  | cons b rest ih =>
    cases k with
    | zero =>
      cases b <;> rfl
    | succ k' =>
      have hstep : 2 * (k' + 1) = (2 * k') + 2 := by omega
      rw [hstep]
      change (tmStep b ++ tmMorph rest)[2 * k' + 2]? = (b :: rest)[k' + 1]?
      cases b <;> simp [tmStep, ih]

theorem tmMorph_getElem?_odd (w : List Bool) (k : Nat) :
    (tmMorph w)[2 * k + 1]? = (w[k]?).map (! ·) := by
  induction w generalizing k with
  | nil => simp [tmMorph]
  | cons b rest ih =>
    cases k with
    | zero =>
      cases b <;> rfl
    | succ k' =>
      have hstep : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      rw [hstep]
      change (tmStep b ++ tmMorph rest)[2 * k' + 1 + 2]? = ((b :: rest)[k' + 1]?).map (! ·)
      cases b <;> simp [tmStep, ih]

theorem tmMorph_pair_neg {w : List Bool} {k : Nat} :
    (tmMorph w)[2 * k + 1]? = ((tmMorph w)[2 * k]?).map (! ·) := by
  rw [tmMorph_getElem?_odd, tmMorph_getElem?_even]

/-- Polymorphic overlap predicate: `w` contains `u · u · [u_0]` with `p = |u| > 0`. -/
def HasOverlap {α : Type} (w : List α) : Prop :=
  ∃ (i p : Nat), p > 0 ∧ i + 2 * p < w.length ∧
    ∀ j : Nat, j ≤ p → w[i + j]? = w[i + j + p]?

def OverlapFree {α : Type} (w : List α) : Prop := ¬ HasOverlap w

/-- Polymorphic `e`-th power predicate: `w` contains a nonempty `u^e`. -/
def HasPower {α : Type} (w : List α) (e : Nat) : Prop :=
  ∃ (pre u suf : List α), u ≠ [] ∧ w = pre ++ repeatList u e ++ suf

def PowerFree {α : Type} (w : List α) (e : Nat) : Prop := ¬ HasPower w e

def CubeFree {α : Type} (w : List α) : Prop := PowerFree w 3

private theorem option_map_not_inj {a b : Option Bool}
    (h : a.map (! ·) = b.map (! ·)) : a = b := by
  cases a <;> cases b
  · rfl
  · simp at h
  · simp at h
  · simp at h
    rename_i x y
    cases x <;> cases y <;> simp at h <;> rfl

/-- Helper: if `u_m` strictly alternates (`u_{m+1} = ! u_m`) for `m < p`, then
    `u_m` equals `u_0` for even `m` and `! u_0` for odd `m`. -/
private theorem alternating_parity {w : List Bool} {i p : Nat}
    (halt : ∀ j : Nat, j < p → w[i + j + 1]? = (w[i + j]?).map (! ·)) :
    ∀ m : Nat, m ≤ p →
      w[i + m]? = if m % 2 == 0 then w[i]? else (w[i]?).map (! ·) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < p := Nat.lt_of_succ_le hm
    have hstep := halt m hm_lt
    have ihm := ih (Nat.le_of_lt hm_lt)
    rw [show i + (m + 1) = i + m + 1 by omega, hstep, ihm]
    by_cases hev : m % 2 = 0
    · have h1 : (m + 1) % 2 = 1 := by omega
      simp [hev, h1]
    · have hodd : m % 2 = 1 := by omega
      have h0 : (m + 1) % 2 = 0 := by omega
      simp only [hodd, h0, show ((1 : Nat) == 0) = false by decide,
        show ((0 : Nat) == 0) = true by decide, Bool.false_eq_true, ↓reduceIte]
      cases hwi : w[i]? with
      | none => rfl
      | some b => cases b <;> rfl

/-- **Theorem 2.1 (`tmMorph_preserves_overlapFree`)**:
    The Thue–Morse morphism preserves overlap-freeness (Thue 1912). -/
theorem tmMorph_preserves_overlapFree {w : List Bool} (hw : OverlapFree w) :
    OverlapFree (tmMorph w) := by
  intro ⟨i, p, hp_pos, hbound, hov⟩
  rw [tmMorph_length] at hbound
  by_cases hp_even : p % 2 = 0
  · -- Case 1: Even period `p = 2 * q`, `q > 0`
    let q := p / 2
    have hq_pos : q > 0 := by omega
    have hp_eq : p = 2 * q := by omega
    by_cases hi_even : i % 2 = 0
    · -- Subcase 1a: `i = 2 * r` (even start)
      let r := i / 2
      have hi_eq : i = 2 * r := by omega
      apply hw
      refine ⟨r, q, hq_pos, by omega, fun t ht => ?_⟩
      have h1 := hov (2 * t) (by omega)
      have he1 : i + 2 * t = 2 * (r + t) := by omega
      have he2 : i + 2 * t + p = 2 * (r + t + q) := by omega
      rw [he2, he1, tmMorph_getElem?_even, tmMorph_getElem?_even] at h1
      exact h1
    · -- Subcase 1b: `i = 2 * r + 1` (odd start)
      let r := i / 2
      have hi_eq : i = 2 * r + 1 := by omega
      apply hw
      refine ⟨r, q, hq_pos, by omega, fun t ht => ?_⟩
      have h1 := hov (2 * t) (by omega)
      have he1 : i + 2 * t = 2 * (r + t) + 1 := by omega
      have he2 : i + 2 * t + p = 2 * (r + t + q) + 1 := by omega
      rw [he2, he1, tmMorph_getElem?_odd, tmMorph_getElem?_odd] at h1
      exact option_map_not_inj h1
  · -- Case 2: Odd period `p = 2 * q + 1` — unconditional alternation contradiction!
    have halt : ∀ j : Nat, j < p →
        (tmMorph w)[i + j + 1]? = ((tmMorph w)[i + j]?).map (! ·) := by
      intro j hj
      by_cases hij : (i + j) % 2 = 0
      · let k := (i + j) / 2
        have hk_eq : i + j = 2 * k := by omega
        rw [hk_eq]
        exact tmMorph_pair_neg
      · -- `i + j` is odd and `p` is odd, so `i + j + p` is even!
        let k := (i + j + p) / 2
        have hk_eq : i + j + p = 2 * k := by omega
        have hj1 : (tmMorph w)[i + j]? = (tmMorph w)[i + j + p]? := hov j (Nat.le_of_lt hj)
        have hj2 : (tmMorph w)[i + (j + 1)]? = (tmMorph w)[i + (j + 1) + p]? := hov (j + 1) hj
        rw [show i + j + 1 = i + (j + 1) by omega, hj2,
            show i + (j + 1) + p = 2 * k + 1 by omega, hj1, hk_eq]
        exact tmMorph_pair_neg
    have halt_p := alternating_parity (w := tmMorph w) (i := i) (p := p)
      halt p (Nat.le_refl p)
    have hmod_p : (p % 2 == 0) = false := by
      have : p % 2 = 1 := by omega
      simp [this]
    simp only [hmod_p, Bool.false_eq_true, ↓reduceIte] at halt_p
    have h0 : (tmMorph w)[i]? = (tmMorph w)[i + p]? := by
      simpa using hov 0 (Nat.zero_le p)
    have hcontra : (tmMorph w)[i]? = ((tmMorph w)[i]?).map (! ·) := h0.trans halt_p
    have hi_lt : i < (tmMorph w).length := by rw [tmMorph_length]; omega
    rw [List.getElem?_eq_getElem hi_lt] at hcontra
    cases hval : (tmMorph w)[i] <;> simp [hval] at hcontra

/-- **Theorem 2.2 (`thueMorse_overlapFree`)**: Every Thue–Morse word `tmWord k` is overlap-free. -/
theorem thueMorse_overlapFree (k : Nat) : OverlapFree (tmWord k) := by
  induction k with
  | zero =>
    intro ⟨i, p, hp, hbound, _⟩
    simp [tmWord] at hbound
    omega
  | succ k ih =>
    exact tmMorph_preserves_overlapFree ih

/-- Helper: indexing inside `pre ++ u ++ v ++ suf`. -/
private theorem getElem?_append_middle {α : Type} (pre mid suf : List α) {k : Nat}
    (hk : k < mid.length) :
    (pre ++ mid ++ suf)[pre.length + k]? = mid[k]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right pre.length k)]
  rw [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hk]

/-- **Theorem 2.3 (`overlapFree_implies_cubeFree`)**: Any overlap-free word is cube-free. -/
theorem overlapFree_implies_cubeFree {α : Type} {w : List α} (h : OverlapFree w) :
    CubeFree w := by
  intro ⟨pre, u, suf, hu_ne, hw⟩
  have hp_pos : u.length > 0 := list_length_pos_of_ne_nil hu_ne
  apply h
  refine ⟨pre.length, u.length, hp_pos, ?_, ?_⟩
  · rw [hw, List.length_append, List.length_append, repeatList_length]
    omega
  · intro j hj
    rw [hw]
    have hrep : repeatList u 3 = u ++ u ++ u := by
      simp [repeatList, List.append_assoc]
    rw [hrep]
    have hlt1 : j < (u ++ u ++ u).length := by
      simp [List.length_append]; omega
    have hlt2 : j + u.length < (u ++ u ++ u).length := by
      simp [List.length_append]; omega
    rw [getElem?_append_middle pre (u ++ u ++ u) suf hlt1]
    rw [Nat.add_assoc, getElem?_append_middle pre (u ++ u ++ u) suf hlt2]
    by_cases hju : j < u.length
    · rw [List.append_assoc, List.getElem?_append_left hju]
      rw [List.getElem?_append_right (Nat.le_add_left u.length j)]
      rw [Nat.add_sub_cancel]
      rw [List.getElem?_append_left hju]
    · have hj_eq : j = u.length := by omega
      subst hj_eq
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl u.length)]
      rw [Nat.sub_self, List.getElem?_append_left hp_pos]
      rw [List.getElem?_append_right (by omega : u.length ≤ u.length + u.length)]
      rw [Nat.add_sub_cancel]
      rw [List.getElem?_append_right (Nat.le_refl u.length), Nat.sub_self]

/-- **Theorem 2.4 (`thueMorse_cubeFree`)**: Every Thue–Morse word `tmWord k` is cube-free. -/
theorem thueMorse_cubeFree (k : Nat) : CubeFree (tmWord k) :=
  overlapFree_implies_cubeFree (thueMorse_overlapFree k)

theorem tmSLP_cubeFree (k : Nat) : CubeFree (evalBits (tmSLP k)) := by
  rw [evalBits_tmSLP_eq_tmWord]
  exact thueMorse_cubeFree k

/-! ============================================================================
    PART 3 — Unconditional `Ω(log N)` Round Lower Bound for Local + `Pow` Recompression
    ============================================================================ -/

/-- **Theorem 3.1 (`powerFree_preserved_by_nonErasing`)**:
    `(e)`-power-freeness is strictly preserved by ANY non-erasing compression map `φ`.
    (No round of bottom-up recompression can EVER create a new `e`-th power!) -/
theorem powerFree_preserved_by_nonErasing {α β : Type} {e : Nat}
    {w_prev : List α} {w_next : List β} (φ : β → List α)
    (hnon : ∀ b, φ b ≠ [])
    (hexp : w_prev = w_next.flatMap φ)
    (hpf : PowerFree w_prev e) :
    PowerFree w_next e := by
  intro ⟨pre, u, suf, hu_ne, hw⟩
  apply hpf
  refine ⟨pre.flatMap φ, u.flatMap φ, suf.flatMap φ,
    flatMap_ne_nil_of_nonErasing φ hnon hu_ne, ?_⟩
  rw [hexp, hw, List.flatMap_append, List.flatMap_append, flatMap_repeatList]

/-- A single block `blk` produced by one round of local bounded-window (`≤ B`)
    plus bounded-base `Pow(u, e)` (`|u| ≤ B`, arbitrary `e`) recompression. -/
def IsBoundedPowOrWindow {α : Type} (B : Nat) (blk : List α) : Prop :=
  blk.length ≤ B ∨ ∃ (u : List α) (e : Nat), u ≠ [] ∧ u.length ≤ B ∧ blk = repeatList u e

/-- One round of non-erasing local bounded-window (`B`) + `Pow` recompression. -/
def RecompStep {α β : Type} (B : Nat) (w_prev : List α) (w_next : List β) : Prop :=
  ∃ φ : β → List α,
    (∀ b, φ b ≠ []) ∧
    w_prev = w_next.flatMap φ ∧
    ∀ b ∈ w_next, IsBoundedPowOrWindow B (φ b)

/-- Multi-round recompression trace over `Nat`-encoded alphabets (`R` rounds). -/
inductive RecompTrace (B : Nat) : Nat → List Nat → List Nat → Prop where
  | zero (w : List Nat) : RecompTrace B 0 w w
  | succ {R : Nat} {w0 w1 wFinal : List Nat} :
      RecompStep B w0 w1 →
      RecompTrace B R w1 wFinal →
      RecompTrace B (R + 1) w0 wFinal

private theorem mem_flatMap_split {α β : Type} (φ : β → List α) {xs : List β} {b : β}
    (hb : b ∈ xs) :
    ∃ (pre suf : List α), xs.flatMap φ = pre ++ φ b ++ suf := by
  induction xs with
  | nil => cases hb
  | cons x rest ih =>
    cases hb with
    | head =>
      exact ⟨[], rest.flatMap φ, by simp [List.flatMap_cons]⟩
    | tail _ hmem =>
      rcases ih hmem with ⟨pre, suf, hsplit⟩
      refine ⟨φ x ++ pre, suf, ?_⟩
      simp [List.flatMap_cons, hsplit, List.append_assoc]

private theorem flatMap_length_le_mul {α β : Type} (φ : β → List α) (K : Nat)
    (xs : List β) (hK : ∀ b ∈ xs, (φ b).length ≤ K) :
    (xs.flatMap φ).length ≤ K * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : (φ x).length ≤ K := hK x (List.Mem.head rest)
    have hrest : (rest.flatMap φ).length ≤ K * rest.length :=
      ih (fun b hb => hK b (List.Mem.tail x hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- **Lemma 3.2 (`recompStep_length_bound`)**:
    On any `(e_max + 1)`-power-free string (`e_max ≥ 1`), ONE round of bounded-window (`B`)
    + `Pow` recompression shrinks length by at most factor `B * e_max`. -/
theorem recompStep_length_bound {α β : Type} {B e_max : Nat}
    {w_prev : List α} {w_next : List β}
    (he : 1 ≤ e_max)
    (hpf : PowerFree w_prev (e_max + 1))
    (hstep : RecompStep B w_prev w_next) :
    w_prev.length ≤ (B * e_max) * w_next.length := by
  rcases hstep with ⟨φ, _hnon, hexp, hblk⟩
  rw [hexp]
  apply flatMap_length_le_mul φ (B * e_max) w_next
  intro b hb
  rcases hblk b hb with hwin | ⟨u, e, hu_ne, hu_len, hpow⟩
  · exact Nat.le_trans hwin (Nat.le_mul_of_pos_right B (Nat.lt_of_lt_of_le (by decide) he))
  · -- Since `u^e = φ b` occurs as a substring of `w_prev`, `e ≤ e_max`!
    have he_le : e ≤ e_max := by
      by_cases hle : e ≤ e_max
      · exact hle
      · have hdiff : e = (e_max + 1) + (e - (e_max + 1)) := by omega
        rcases mem_flatMap_split φ hb with ⟨pre, suf, hsplit⟩
        rw [hpow, hdiff, repeatList_add] at hsplit
        exfalso
        apply hpf
        refine ⟨pre, u, repeatList u (e - (e_max + 1)) ++ suf, hu_ne, ?_⟩
        rw [hexp, hsplit]
        simp [List.append_assoc]
    rw [hpow, repeatList_length]
    calc
      e * u.length ≤ e_max * B := Nat.mul_le_mul he_le hu_len
      _ = B * e_max := Nat.mul_comm e_max B

/-- **Theorem 3.3 (`recompression_rounds_omega_logN`)**:
    For ANY `(e_max + 1)`-power-free string `w0` (`e_max ≥ 1`), ANY `R`-round local
    bounded-window (`B`) + `Pow` recompression trace `w0 →^R wR` satisfies
    `w0.length ≤ (B * e_max) ^ R * wR.length`. -/
theorem recompression_rounds_omega_logN {B e_max R : Nat} {w0 wR : List Nat}
    (he : 1 ≤ e_max)
    (hpf : PowerFree w0 (e_max + 1))
    (htr : RecompTrace B R w0 wR) :
    w0.length ≤ (B * e_max) ^ R * wR.length := by
  induction htr with
  | zero w =>
    simp
  | @succ R' w_a w_b w_f hstep hrest ih =>
    have hlen1 : w_a.length ≤ (B * e_max) * w_b.length :=
      recompStep_length_bound he hpf hstep
    rcases hstep with ⟨φ, hnon, hexp, _⟩
    have hpf_b : PowerFree w_b (e_max + 1) :=
      powerFree_preserved_by_nonErasing φ hnon hexp hpf
    have ih_b : w_b.length ≤ (B * e_max) ^ R' * w_f.length := ih hpf_b
    calc
      w_a.length ≤ (B * e_max) * w_b.length := hlen1
      _ ≤ (B * e_max) * ((B * e_max) ^ R' * w_f.length) := Nat.mul_le_mul_left _ ih_b
      _ = ((B * e_max) * (B * e_max) ^ R') * w_f.length := (Nat.mul_assoc _ _ _).symm
      _ = (B * e_max) ^ (R' + 1) * w_f.length := by rw [Nat.pow_succ']

/-- Corollary for reducing to a single start symbol (`wR.length = 1`). -/
theorem recompression_to_singleton_lower_bound {B e_max R : Nat} {w0 wR : List Nat}
    (he : 1 ≤ e_max)
    (hpf : PowerFree w0 (e_max + 1))
    (htr : RecompTrace B R w0 wR)
    (hsing : wR.length = 1) :
    w0.length ≤ (B * e_max) ^ R := by
  have h := recompression_rounds_omega_logN he hpf htr
  simpa [hsing] using h

/-- Encode a binary word into `List Nat` (`false ↦ 0`, `true ↦ 1`). -/
def bitsToNatList (w : List Bool) : List Nat := w.map bitNat

theorem bitsToNatList_length (w : List Bool) : (bitsToNatList w).length = w.length :=
  List.length_map _

theorem bitNat_inj {a b : Bool} (h : bitNat a = bitNat b) : a = b := by
  cases a <;> cases b <;> simp [bitNat] at h <;> rfl

theorem bitsToNatList_powerFree {w : List Bool} {e : Nat} (hpf : PowerFree w e) :
    PowerFree (bitsToNatList w) e := by
  -- Use `powerFree_preserved_by_nonErasing`? Actually reverse direction: map `bitNat` is injective!
  intro ⟨pre, u, suf, hu_ne, hw⟩
  -- Pull back `pre, u, suf` from `w` via `List.take` / `List.drop`!
  have hmap_len : w.length = pre.length + (repeatList u e).length + suf.length := by
    have := congrArg List.length hw
    simp [bitsToNatList_length, List.length_append] at this
    omega
  have hbits_eq : ∀ (xs : List Bool) (ys : List Bool),
      bitsToNatList xs = bitsToNatList ys → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => simp [bitsToNatList] at h
    | cons x rx ih =>
      intro ys h
      cases ys with
      | nil => simp [bitsToNatList] at h
      | cons y ry =>
        simp [bitsToNatList] at h
        rw [bitNat_inj h.1, ih ry h.2]
  have hinv_map : ∀ (zs : List Nat) (xs : List Bool),
      bitsToNatList xs = zs → ∃ bs : List Bool, bitsToNatList bs = zs := by
    intro zs xs h; exact ⟨xs, h⟩
  -- Decompose `w` at lengths `pre.length`, `pre.length + u.length`, ...
  let preB := w.take pre.length
  let rest1 := w.drop pre.length
  let midB := rest1.take (repeatList u e).length
  let sufB := rest1.drop (repeatList u e).length
  have hw_split : w = preB ++ midB ++ sufB := by
    have h1 : w = preB ++ rest1 := (List.take_append_drop pre.length w).symm
    have h2 : rest1 = midB ++ sufB := (List.take_append_drop (repeatList u e).length rest1).symm
    rw [h1, h2, List.append_assoc]
  have hmid_map : bitsToNatList midB = repeatList u e := by
    have hfull : bitsToNatList preB ++ bitsToNatList midB ++ bitsToNatList sufB =
        pre ++ repeatList u e ++ suf := by
      have h1 : bitsToNatList (preB ++ midB ++ sufB) = bitsToNatList w := by rw [← hw_split]
      rw [hw] at h1
      simpa [bitsToNatList, List.map_append] using h1
    have hpre_len : (bitsToNatList preB).length = pre.length := by
      simp [bitsToNatList_length, preB, List.length_take]
      omega
    have hmid_len : (bitsToNatList midB).length = (repeatList u e).length := by
      simp [bitsToNatList_length, midB, rest1, List.length_take, List.length_drop]
      omega
    have h1 := List.append_inj_right (by rw [List.append_assoc, List.append_assoc] at hfull; exact hfull) hpre_len
    exact List.append_inj_left h1 hmid_len
  -- Now prove `midB = repeatList uB e` where `uB = midB.take u.length`!
  let uB := midB.take u.length
  have huB_ne : uB ≠ [] := by
    intro hnil
    have hlen0 : uB.length = 0 := by rw [hnil]; rfl
    have hmid_len : midB.length = e * u.length := by
      have := congrArg List.length hmid_map
      simpa [bitsToNatList_length, repeatList_length] using this
    cases e with
    | zero =>
      exact hpf ⟨[], [false], w, by simp, by simp [repeatList]⟩
    | succ e' =>
      have hu_pos : u.length > 0 := list_length_pos_of_ne_nil hu_ne
      have : uB.length = u.length := by
        simp [uB, List.length_take, hmid_len, Nat.succ_mul]
      omega
  have hrep_map_fn : ∀ (xs : List Bool) (m : Nat),
      bitsToNatList (repeatList xs m) = repeatList (bitsToNatList xs) m := by
    intro xs m
    induction m with
    | zero => rfl
    | succ m ihm =>
      change List.map bitNat (xs ++ repeatList xs m) = bitsToNatList xs ++ repeatList (bitsToNatList xs) m
      rw [List.map_append]
      exact congrArg (bitsToNatList xs ++ ·) ihm
  have hmid_eq : midB = repeatList uB e := by
    apply hbits_eq
    rw [hmid_map]
    cases e with
    | zero =>
      simp [repeatList, bitsToNatList]
    | succ e' =>
      have hu_map : bitsToNatList uB = u := by
        have htake := congrArg (List.take u.length) hmid_map
        have h1 : (bitsToNatList midB).take u.length = bitsToNatList uB := by
          simp [bitsToNatList, uB, List.map_take]
        rw [h1] at htake
        have h2 : (repeatList u (e' + 1)).take u.length = u := by
          rw [repeatList_succ, List.take_left' rfl]
        rw [h2] at htake
        exact htake
      rw [hrep_map_fn, hu_map]
  exact hpf ⟨preB, uB, sufB, huB_ne, by rw [← hmid_eq]; exact hw_split⟩

/-- **Theorem 3.4 (`thueMorse_recompression_rounds_lower_bound`)**:
    On Thue–Morse `tmWord k` (length `2^k`, SLP size `O(k)`), ANY `R`-round local
    bounded-window (`B`) + `Pow(u, e)` recompression trace reducing `tmWord k` to a single
    symbol satisfies `2 ^ k ≤ (2 * B) ^ R` — and for standard Jeż recompression (`B = 2`),
    strictly requires `2 * R ≥ k` rounds (`Ω(log N) = Ω(g)` rounds!). -/
theorem thueMorse_recompression_rounds_lower_bound {k B R : Nat} {wR : List Nat}
    (htr : RecompTrace B R (bitsToNatList (tmWord k)) wR)
    (hsing : wR.length = 1) :
    2 ^ k ≤ (2 * B) ^ R := by
  have hcf : PowerFree (bitsToNatList (tmWord k)) (2 + 1) :=
    bitsToNatList_powerFree (thueMorse_cubeFree k)
  have h := recompression_to_singleton_lower_bound (e_max := 2) (by decide) hcf htr hsing
  rw [bitsToNatList_length, tmWord_length, Nat.mul_comm B 2] at h
  exact h

/-- Explicit linear-in-`k` round lower bound for standard Jeż recompression (`B = 2`). -/
theorem thueMorse_jez_recompression_rounds_ge_half_k {k R : Nat} {wR : List Nat}
    (htr : RecompTrace 2 R (bitsToNatList (tmWord k)) wR)
    (hsing : wR.length = 1) :
    k ≤ 2 * R := by
  have h := thueMorse_recompression_rounds_lower_bound htr hsing
  have hpow : (2 * 2) ^ R = 2 ^ (2 * R) := by
    rw [show 2 * 2 = 2 ^ 2 by decide, ← Nat.pow_mul]
  rw [hpow] at h
  exact nat_two_pow_le_two_pow_iff h

/-! ============================================================================
    PART 4 — Exact Contrast Theorem: `O(k)` DAG-Memoized `Transport` vs
             `Ω(k)` Recompression Rounds on Globally Misaligned `TM(k)`
    ============================================================================ -/

-- Globally 1-bit misaligned Thue–Morse SLP family (`R00, R01, R10, R11, P0, P1`):
-- Every internal `cat` cut is shifted by 1 bit from `tmSLP k`, yet
-- `0 · P0(k) = tmSLP k` and `1 · P1(k) = tmBarSLP k`!
mutual
  def tmR00 : Nat → BitSLP
    | 0 => .lit false
    | k + 1 => .cat (tmR01 k) (tmR10 k)

  def tmR01 : Nat → BitSLP
    | 0 => .lit true
    | k + 1 => .cat (tmR01 k) (tmR11 k)

  def tmR10 : Nat → BitSLP
    | 0 => .lit false
    | k + 1 => .cat (tmR10 k) (tmR00 k)

  def tmR11 : Nat → BitSLP
    | 0 => .lit true
    | k + 1 => .cat (tmR10 k) (tmR01 k)
end

mutual
  def tmP0 : Nat → BitSLP
    | 0 => .eps
    | k + 1 => .cat (tmR01 k) (tmP1 k)

  def tmP1 : Nat → BitSLP
    | 0 => .eps
    | k + 1 => .cat (tmR10 k) (tmP0 k)
end

/-- The globally 1-bit misaligned SLP generating `tmWord k` (`0 · P0(k)`). -/
def tmShiftSLP (k : Nat) : BitSLP := .cat (.lit false) (tmP0 k)

/-- A 4-tuple relational `Transport(L, X, Y, R)` judgment: `L ++ X = Y ++ R`. -/
structure TransportTuple where
  L : BitSLP
  X : BitSLP
  Y : BitSLP
  R : BitSLP
  deriving Repr, DecidableEq

/-- Exact bitstring semantics of `Transport(L, X, Y, R)`. -/
def TransportSem (t : TransportTuple) : Prop :=
  evalBits t.L ++ evalBits t.X = evalBits t.Y ++ evalBits t.R

/-- One atomic DAG-memoized derivation step extending a table `ctx` of already-proven
    `Transport` tuples with one new `goal` tuple. -/
inductive TransportStep (ctx : List TransportTuple) : TransportTuple → Prop where
  | litShift (a b : Bool) :
      TransportStep ctx ⟨.lit a, .lit b, .lit a, .lit b⟩
  | litEmpty (a : Bool) :
      TransportStep ctx ⟨.lit a, .eps, .lit a, .eps⟩
  | catCompose {l x1 x2 y1 y2 m r : BitSLP} :
      ⟨l, x1, y1, m⟩ ∈ ctx →
      ⟨m, x2, y2, r⟩ ∈ ctx →
      TransportStep ctx ⟨l, .cat x1 x2, .cat y1 y2, r⟩
  | absorbLeft {l x y : BitSLP} :
      ⟨l, x, y, .eps⟩ ∈ ctx →
      TransportStep ctx ⟨.eps, .cat l x, y, .eps⟩
  | symEq {x y : BitSLP} :
      ⟨.eps, x, y, .eps⟩ ∈ ctx →
      TransportStep ctx ⟨.eps, y, x, .eps⟩

/-- Soundness of a single atomic `TransportStep`. -/
theorem transportStep_sound {ctx : List TransportTuple} {goal : TransportTuple}
    (hctx : ∀ t ∈ ctx, TransportSem t)
    (hstep : TransportStep ctx goal) :
    TransportSem goal := by
  cases hstep with
  | litShift a b => rfl
  | litEmpty a => rfl
  | @catCompose l x1 x2 y1 y2 m r h1 h2 =>
    have s1 : evalBits l ++ evalBits x1 = evalBits y1 ++ evalBits m := hctx _ h1
    have s2 : evalBits m ++ evalBits x2 = evalBits y2 ++ evalBits r := hctx _ h2
    simp only [TransportSem, evalBits]
    calc
      evalBits l ++ (evalBits x1 ++ evalBits x2)
          = (evalBits l ++ evalBits x1) ++ evalBits x2 := (List.append_assoc _ _ _).symm
      _ = (evalBits y1 ++ evalBits m) ++ evalBits x2 := by rw [s1]
      _ = evalBits y1 ++ (evalBits m ++ evalBits x2) := List.append_assoc _ _ _
      _ = evalBits y1 ++ (evalBits y2 ++ evalBits r) := by rw [s2]
      _ = (evalBits y1 ++ evalBits y2) ++ evalBits r := (List.append_assoc _ _ _).symm
  | @absorbLeft l x y h1 =>
    have s1 : evalBits l ++ evalBits x = evalBits y ++ evalBits .eps := hctx _ h1
    simpa [TransportSem, evalBits] using s1
  | @symEq x y h1 =>
    have s1 : evalBits .eps ++ evalBits x = evalBits y ++ evalBits .eps := hctx _ h1
    simpa [TransportSem, evalBits] using s1.symm

/-- A valid DAG-memoized `Transport` proof certificate: every entry `goal` is derived
    in 1 step from the earlier entries `rest`. Its total step cost is `cert.length`. -/
inductive TransportCert : List TransportTuple → Prop where
  | nil : TransportCert []
  | cons {goal : TransportTuple} {rest : List TransportTuple} :
      TransportCert rest →
      TransportStep rest goal →
      TransportCert (goal :: rest)

/-- **Theorem 4.1 (`transportCert_sound`)**: Every tuple in a `TransportCert` is semantically valid. -/
theorem transportCert_sound {cert : List TransportTuple} (hc : TransportCert cert) :
    ∀ t ∈ cert, TransportSem t := by
  induction hc with
  | nil => intro t ht; cases ht
  | cons _ hstep ih =>
    intro t ht
    cases ht with
    | head => exact transportStep_sound ih hstep
    | tail _ hmem => exact ih t hmem

/-- Exact level-`k` 6-tuple transport state for `TM(k)` vs `tmShiftSLP k`. -/
def tmLevelCert : Nat → List TransportTuple
  | 0 =>
    [ ⟨.lit true,  tmP1 0,  tmBarSLP 0, .eps⟩,
      ⟨.lit false, tmP0 0,  tmSLP 0,    .eps⟩,
      ⟨.lit true,  tmR11 0, tmBarSLP 0, .lit true⟩,
      ⟨.lit true,  tmR10 0, tmBarSLP 0, .lit false⟩,
      ⟨.lit false, tmR01 0, tmSLP 0,    .lit true⟩,
      ⟨.lit false, tmR00 0, tmSLP 0,    .lit false⟩ ]
  | k + 1 =>
    ⟨.lit true,  tmP1 (k + 1),  tmBarSLP (k + 1), .eps⟩ ::
    ⟨.lit false, tmP0 (k + 1),  tmSLP (k + 1),    .eps⟩ ::
    ⟨.lit true,  tmR11 (k + 1), tmBarSLP (k + 1), .lit true⟩ ::
    ⟨.lit true,  tmR10 (k + 1), tmBarSLP (k + 1), .lit false⟩ ::
    ⟨.lit false, tmR01 (k + 1), tmSLP (k + 1),    .lit true⟩ ::
    ⟨.lit false, tmR00 (k + 1), tmSLP (k + 1),    .lit false⟩ ::
    tmLevelCert k

theorem tmLevelCert_length (k : Nat) : (tmLevelCert k).length = 6 * k + 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tmLevelCert, List.length_cons, ih]
    omega

theorem tmLevelCert_valid_and_members (k : Nat) :
    TransportCert (tmLevelCert k) ∧
    ⟨.lit false, tmR00 k, tmSLP k,    .lit false⟩ ∈ tmLevelCert k ∧
    ⟨.lit false, tmR01 k, tmSLP k,    .lit true⟩  ∈ tmLevelCert k ∧
    ⟨.lit true,  tmR10 k, tmBarSLP k, .lit false⟩ ∈ tmLevelCert k ∧
    ⟨.lit true,  tmR11 k, tmBarSLP k, .lit true⟩  ∈ tmLevelCert k ∧
    ⟨.lit false, tmP0 k,  tmSLP k,    .eps⟩       ∈ tmLevelCert k ∧
    ⟨.lit true,  tmP1 k,  tmBarSLP k, .eps⟩       ∈ tmLevelCert k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply TransportCert.cons
      · apply TransportCert.cons
        · apply TransportCert.cons
          · apply TransportCert.cons
            · apply TransportCert.cons
              · apply TransportCert.cons
                · exact TransportCert.nil
                · exact TransportStep.litShift false false
              · exact TransportStep.litShift false true
            · exact TransportStep.litShift true false
          · exact TransportStep.litShift true true
        · exact TransportStep.litEmpty false
      · exact TransportStep.litEmpty true
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
  | succ k ih =>
    rcases ih with ⟨hcert, h00, h01, h10, h11, hp0, hp1⟩
    let t_r00 : TransportTuple := ⟨.lit false, tmR00 (k + 1), tmSLP (k + 1), .lit false⟩
    let t_r01 : TransportTuple := ⟨.lit false, tmR01 (k + 1), tmSLP (k + 1), .lit true⟩
    let t_r10 : TransportTuple := ⟨.lit true,  tmR10 (k + 1), tmBarSLP (k + 1), .lit false⟩
    let t_r11 : TransportTuple := ⟨.lit true,  tmR11 (k + 1), tmBarSLP (k + 1), .lit true⟩
    let t_p0  : TransportTuple := ⟨.lit false, tmP0 (k + 1),  tmSLP (k + 1), .eps⟩
    let t_p1  : TransportTuple := ⟨.lit true,  tmP1 (k + 1),  tmBarSLP (k + 1), .eps⟩
    have c1 : TransportCert (t_r00 :: tmLevelCert k) :=
      TransportCert.cons hcert (TransportStep.catCompose h01 h10)
    have c2 : TransportCert (t_r01 :: t_r00 :: tmLevelCert k) :=
      TransportCert.cons c1 (TransportStep.catCompose (List.Mem.tail t_r00 h01) (List.Mem.tail t_r00 h11))
    have c3 : TransportCert (t_r10 :: t_r01 :: t_r00 :: tmLevelCert k) :=
      TransportCert.cons c2 (TransportStep.catCompose
        (List.Mem.tail t_r01 (List.Mem.tail t_r00 h10))
        (List.Mem.tail t_r01 (List.Mem.tail t_r00 h00)))
    have c4 : TransportCert (t_r11 :: t_r10 :: t_r01 :: t_r00 :: tmLevelCert k) :=
      TransportCert.cons c3 (TransportStep.catCompose
        (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 h10)))
        (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 h01))))
    have c5 : TransportCert (t_p0 :: t_r11 :: t_r10 :: t_r01 :: t_r00 :: tmLevelCert k) :=
      TransportCert.cons c4 (TransportStep.catCompose
        (List.Mem.tail t_r11 (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 h01))))
        (List.Mem.tail t_r11 (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 hp1)))))
    have c6 : TransportCert (t_p1 :: t_p0 :: t_r11 :: t_r10 :: t_r01 :: t_r00 :: tmLevelCert k) :=
      TransportCert.cons c5 (TransportStep.catCompose
        (List.Mem.tail t_p0 (List.Mem.tail t_r11 (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 h10)))))
        (List.Mem.tail t_p0 (List.Mem.tail t_r11 (List.Mem.tail t_r10 (List.Mem.tail t_r01 (List.Mem.tail t_r00 hp0))))))
    refine ⟨c6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]
    · simp [tmLevelCert]

/-- Complete `6k + 8`-step DAG-memoized `Transport` certificate proving
    `tmSLP k = tmShiftSLP k`. -/
def tmEqCert (k : Nat) : List TransportTuple :=
  ⟨.eps, tmSLP k, tmShiftSLP k, .eps⟩ ::
  ⟨.eps, tmShiftSLP k, tmSLP k, .eps⟩ ::
  tmLevelCert k

theorem tmEqCert_valid (k : Nat) : TransportCert (tmEqCert k) := by
  rcases tmLevelCert_valid_and_members k with ⟨hcert, _, _, _, _, hp0, _⟩
  have h1 : TransportCert (⟨.eps, tmShiftSLP k, tmSLP k, .eps⟩ :: tmLevelCert k) :=
    TransportCert.cons hcert (TransportStep.absorbLeft hp0)
  exact TransportCert.cons h1 (TransportStep.symEq (List.Mem.head _))

theorem tmEqCert_length (k : Nat) : (tmEqCert k).length = 6 * k + 8 := by
  simp [tmEqCert, tmLevelCert_length]

/-- Exact equality of the misaligned Thue–Morse SLPs derived directly via `transportCert_sound`. -/
theorem evalBits_tmShiftSLP_eq (k : Nat) : evalBits (tmSLP k) = evalBits (tmShiftSLP k) := by
  have hsem := transportCert_sound (tmEqCert_valid k)
    ⟨.eps, tmSLP k, tmShiftSLP k, .eps⟩ (List.Mem.head _)
  simpa [TransportSem, evalBits] using hsem

/-- **Theorem 4.2 (`thueMorse_transport_linear_vs_recomp_rounds`)**:
    Headline Exact Contrast Theorem separating relational DAG-memoized `Transport`
    from bottom-up local + `Pow` recompression on the cube-free exponential Thue–Morse family:
    1. `tmSLP k` and the globally 1-bit misaligned `tmShiftSLP k` generate the exact same
       cube-free binary string `tmWord k` of length `2 ^ k`;
    2. There exists a sound DAG-memoized `TransportCert` proving `tmSLP k = tmShiftSLP k`
       in EXACTLY `6 * k + 8` total steps (`O(k) = O(g)` total work!);
    3. EVERY `R`-round local bounded-window (`B`) + `Pow(u, e)` recompression reducing
       `tmWord k` to a single symbol satisfies `2 ^ k ≤ (2 * B) ^ R`
       (and for standard Jeż recompression `B = 2`, `k ≤ 2 * R`, forcing `Ω(k) = Ω(g)` rounds!). -/
theorem thueMorse_transport_linear_vs_recomp_rounds (k : Nat) :
    evalBits (tmSLP k) = evalBits (tmShiftSLP k) ∧
    (evalBits (tmSLP k)).length = 2 ^ k ∧
    CubeFree (evalBits (tmSLP k)) ∧
    (∃ cert : List TransportTuple,
      TransportCert cert ∧
      cert.length = 6 * k + 8 ∧
      ⟨.eps, tmSLP k, tmShiftSLP k, .eps⟩ ∈ cert) ∧
    (∀ (B R : Nat) (wR : List Nat),
      RecompTrace B R (bitsToNatList (evalBits (tmSLP k))) wR →
      wR.length = 1 →
      2 ^ k ≤ (2 * B) ^ R) ∧
    (∀ (R : Nat) (wR : List Nat),
      RecompTrace 2 R (bitsToNatList (evalBits (tmSLP k))) wR →
      wR.length = 1 →
      k ≤ 2 * R) := by
  refine ⟨evalBits_tmShiftSLP_eq k, ?_, tmSLP_cubeFree k, ?_, ?_, ?_⟩
  · rw [evalBits_tmSLP_eq_tmWord, tmWord_length]
  · exact ⟨tmEqCert k, tmEqCert_valid k, tmEqCert_length k, List.Mem.head _⟩
  · intro B R wR htr hsing
    rw [evalBits_tmSLP_eq_tmWord] at htr
    exact thueMorse_recompression_rounds_lower_bound htr hsing
  · intro R wR htr hsing
    rw [evalBits_tmSLP_eq_tmWord] at htr
    exact thueMorse_jez_recompression_rounds_ge_half_k htr hsing

end S8S10.SLPEqPITAndRecompressionBounds
