/-!
# Track 59C — `RLE-Stack TopSign` on `DetLC`, `d_fwd` vs `d_sep_stack` vs `d_trace_stack`,
#             Concrete `OpNet` Highway #3 `DetPolyRAM`, & `S4b` Hard-Kernel Witnesses

Standalone, `Init`-only (`0` external modules) Lean `4.24.0` formalization for Candidate 101
(`s8s10-cdd101`), **100% ZERO `Classical.choice`** (`⊆ {propext, Quot.sound}`).

## Architecture
1. **Sections 1–3 (`57C` Core)**: Arbitrary-bitwidth Cole–Vishkin 6-coloring, constructive
   single-stack `DetLC` dynamic rope engine, Lohrey `CompWP(F_2) ∈ P`, and faithful embedding
   `W = *_o C_2 ↪ F_2 ⋊ C_2`.
2. **Sections 4–5 (`58C` Operational Core)**: Concrete S8S10 `OpNet` machine (`BF` & `NB`),
   universal all-schedule `a_inf = 0` conservation law on every reachable `oa = ob` `PN` collision,
   and exact `H3OpNet` step & trace bisimulation (`54A` `O(1)` `oa ≠ ob` + `57C` Lohrey `CompWP(F_2)`).
3. **Section 6 (`RLEDyadic` & `O(1)` Power-Run Skipping)**: Canonical run-length-encoded dyadic
   representation `RLEDyadic := (slot : Nat) × List (Bool × Nat)`, exact `O(1)` `TopSign` comparison
   (`theorem_rle_compareToOne_exact`), and exact `O(1)` power-run skipping for `x_0^M, X_0^M,
   x_1^M, X_1^M, F_c^M, F_c^{-M}` (`theorem_rle_ops_exact`).
4. **Section 7 (`RLEPiece` `F`-SLP Engine & Constructive Separations)**: Exact `RLEPiece` evaluator
   with squaring compression (`theorem_evalRLEPieceFSLP_exact`), constructive exponential `d_fwd = 2^k`
   vs `O(k)` `RLE-Stack TopSign` separation (`theorem_rle_topsign_poly_despite_exp_dfwd`), constructive
   abstract `F`-SLP exponential `d_trace_stack = 2^{k+1} + 1` vs `O(1)` `d_sep_stack = 1` separation
   (`theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack`), and pure-kernel `S4b` & `RC2_Dsh1(24)` witnesses.
5. **Section 8 (Concrete `OpNet` Highway #3 `DetPolyRAM` From Bounded `d_trace_stack`)**:
   Wires `rleFSLPDirection` directly into concrete S8S10 `H3OpNet` (`theorem_opNet_detPolyRAM_of_poly_dTraceStack`)
   and unifies all pillars in `track59c_rle_stack_topsign_and_s4b_master`.
-/

namespace S8S10.RLEStackTopSignAndS4bHunt


/-! ============================================================================
    SECTION 1: Arbitrary-Bitwidth Cole–Vishkin 6-Coloring, Exact Right-Suffix
               Invariance, & Exact Prefix/Suffix/Window Cut Stitching
    ============================================================================ -/

/-- Self-contained strong induction on `Nat` (ZERO `Classical.choice`, `Init`-only). -/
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
  | succ k ih => rw [Nat.pow_succ]; omega

theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

theorem list_replicate_succ_right {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  simpa using list_replicate_add n 1 x

private theorem nat_beq_eq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true :=
  decide_eq_true h

private theorem nat_beq_ne {a b : Nat} (h : a ≠ b) : ¬((a == b) = true) :=
  fun ht => h (of_decide_eq_true ht)

private theorem optNat_beq_eq_true_iff (a b : Option Nat) : (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun h => Bool.noConfusion h, fun h => Option.noConfusion h⟩
  | some x => cases b with
    | none => exact ⟨fun h => Bool.noConfusion h, fun h => Option.noConfusion h⟩
    | some y =>
      change (x == y) = true ↔ some x = some y
      exact ⟨fun h => congrArg some (of_decide_eq_true h), fun h => decide_eq_true (Option.some.inj h)⟩

private theorem optNat_beq_true {a b : Option Nat} (h : a = b) : (a == b) = true :=
  (optNat_beq_eq_true_iff a b).mpr h

private theorem optNat_beq_ne {a b : Option Nat} (h : a ≠ b) : ¬((a == b) = true) :=
  fun ht => h ((optNat_beq_eq_true_iff a b).mp ht)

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

theorem natLog2_le_of_lt_pow2 {n k : Nat} (hlt : n < 2 ^ k) : natLog2 n ≤ k := by
  cases n with
  | zero => simp [natLog2, natLog2Aux]
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    by_cases hle : natLog2 (m + 1) ≤ k
    · exact hle
    · have hklt : k < natLog2 (m + 1) := by omega
      have hp : 2 ^ k ≤ 2 ^ natLog2 (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem natLog2_lt_of_lt_pow2 {n k : Nat} (hk : 1 ≤ k) (hlt : n < 2 ^ k) : natLog2 n < k := by
  cases n with
  | zero => simp [natLog2, natLog2Aux]; omega
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    by_cases hlt' : natLog2 (m + 1) < k
    · exact hlt'
    · have hp : 2 ^ k ≤ 2 ^ natLog2 (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-! ### Bit-Difference, `cvStep`, `cvRound`, and Arbitrary-Bitwidth `cvColorTo6` -/

def bitAt (u p : Nat) : Nat :=
  (u / 2 ^ p) % 2

theorem bitAt_lt_two (u p : Nat) : bitAt u p < 2 :=
  Nat.mod_lt _ (by decide)

theorem bitAt_zero (u : Nat) : bitAt u 0 = u % 2 := by
  simp [bitAt]

theorem bitAt_succ (u p : Nat) : bitAt u (p + 1) = bitAt (u / 2) p := by
  unfold bitAt
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, ← Nat.div_div_eq_div_mul]

def lsbDiffAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, u, v =>
    if u = v then 0
    else if u % 2 = v % 2 then 1 + lsbDiffAux fuel (u / 2) (v / 2)
    else 0

def lsbDiff (u v : Nat) : Nat :=
  lsbDiffAux (u + v) u v

private theorem lsbDiffAux_spec : ∀ (fuel u v : Nat), u + v ≤ fuel → u ≠ v →
    bitAt u (lsbDiffAux fuel u v) ≠ bitAt v (lsbDiffAux fuel u v) := by
  intro fuel
  induction fuel with
  | zero => intro u v hle hne; omega
  | succ f ih =>
    intro u v hle hne
    unfold lsbDiffAux
    rw [if_neg hne]
    by_cases hmod : u % 2 = v % 2
    · rw [if_pos hmod, Nat.add_comm 1, bitAt_succ, bitAt_succ]
      exact ih (u / 2) (v / 2) (by omega) (by omega)
    · rw [if_neg hmod, bitAt_zero, bitAt_zero]
      exact hmod

theorem lsbDiff_spec (u v : Nat) (hne : u ≠ v) :
    bitAt u (lsbDiff u v) ≠ bitAt v (lsbDiff u v) :=
  lsbDiffAux_spec (u + v) u v (Nat.le_refl _) hne

private theorem lsbDiffAux_lt_bound : ∀ {B fuel u v : Nat}, u + v ≤ fuel →
    u < 2 ^ B → v < 2 ^ B → u ≠ v → lsbDiffAux fuel u v < B := by
  intro B
  induction B with
  | zero => intro fuel u v _ hu hv hne; simp only [Nat.pow_zero] at hu hv; omega
  | succ B ih =>
    intro fuel u v hle hu hv hne
    cases fuel with
    | zero => omega
    | succ f =>
      unfold lsbDiffAux
      rw [if_neg hne]
      by_cases hmod : u % 2 = v % 2
      · rw [if_pos hmod]
        have hpow : 2 ^ (B + 1) = 2 ^ B * 2 := Nat.pow_succ 2 B
        have hu2 : u / 2 < 2 ^ B := by rw [hpow] at hu; omega
        have hv2 : v / 2 < 2 ^ B := by rw [hpow] at hv; omega
        have hsub := ih (fuel := f) (by omega) hu2 hv2 (by omega)
        omega
      · rw [if_neg hmod]; omega

theorem lsbDiff_lt_bound {B u v : Nat} (hu : u < 2 ^ B) (hv : v < 2 ^ B) (hne : u ≠ v) :
    lsbDiff u v < B :=
  lsbDiffAux_lt_bound (Nat.le_refl _) hu hv hne

def cvStep (u v : Nat) : Nat :=
  2 * lsbDiff u v + bitAt u (lsbDiff u v)

theorem cvStep_preserves_proper_and_bound :
    (∀ a b c : Nat, a ≠ b → b ≠ c → cvStep a b ≠ cvStep b c) ∧
    (∀ B u v : Nat, u < 2 ^ B → v < 2 ^ B → u ≠ v → cvStep u v < 2 * B) := by
  constructor
  · intro a b c hab hbc heq
    unfold cvStep at heq
    have hb1 := bitAt_lt_two a (lsbDiff a b)
    have hb2 := bitAt_lt_two b (lsbDiff b c)
    have hp : lsbDiff a b = lsbDiff b c := by omega
    have hbit : bitAt a (lsbDiff a b) = bitAt b (lsbDiff b c) := by omega
    rw [← hp] at hbit
    exact lsbDiff_spec a b hab hbit
  · intro B u v hu hv hne
    unfold cvStep
    have hlt := lsbDiff_lt_bound hu hv hne
    have hb := bitAt_lt_two u (lsbDiff u v)
    omega

def mkListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | start, k + 1 => f start :: mkListAux f (start + 1) k

def mkList {α : Type} (n : Nat) (f : Nat → α) : List α :=
  mkListAux f 0 n

private theorem mkListAux_length {α : Type} (f : Nat → α) (start n : Nat) :
    (mkListAux f start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [mkListAux, ih]

theorem mkList_length {α : Type} (n : Nat) (f : Nat → α) :
    (mkList n f).length = n :=
  mkListAux_length f 0 n

private theorem mkListAux_getD {α : Type} (f : Nat → α) (d : α) (start n i : Nat) (hi : i < n) :
    (mkListAux f start n).getD i d = f (start + i) := by
  induction n generalizing start i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases i with
    | zero => change f start = f (start + 0); rw [Nat.add_zero]
    | succ i' =>
      change (mkListAux f (start + 1) k).getD i' d = f (start + (i' + 1))
      rw [ih (start + 1) i' (Nat.lt_of_succ_lt_succ hi)]
      congr 1; omega

theorem mkList_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (hi : i < n) :
    (mkList n f).getD i d = f i := by
  unfold mkList; rw [mkListAux_getD f d 0 n i hi, Nat.zero_add]

def ProperColoring (xs : List Nat) : Prop :=
  ∀ i : Nat, i + 1 < xs.length → xs.getD i 0 ≠ xs.getD (i + 1) 0

def BoundedColors (C : Nat) (xs : List Nat) : Prop :=
  ∀ i : Nat, i < xs.length → xs.getD i 0 < C

theorem boundedColors_mono {C1 C2 : Nat} {xs : List Nat} (hC : C1 ≤ C2) (h : BoundedColors C1 xs) :
    BoundedColors C2 xs :=
  fun i hi => Nat.lt_of_lt_of_le (h i hi) hC

def cvRound (xs : List Nat) : List Nat :=
  if xs.length < 2 then xs
  else
    let n := xs.length
    mkList n fun i =>
      if i + 1 < n then cvStep (xs.getD i 0) (xs.getD (i + 1) 0)
      else
        let prev := cvStep (xs.getD (n - 2) 0) (xs.getD (n - 1) 0)
        if prev = 0 then 1 else 0

theorem cvRound_length (xs : List Nat) : (cvRound xs).length = xs.length := by
  unfold cvRound
  by_cases h : xs.length < 2
  · rw [if_pos h]
  · rw [if_neg h, mkList_length]

theorem cvRound_getD_lt (xs : List Nat) (i : Nat) (hi : i + 1 < xs.length) :
    (cvRound xs).getD i 0 = cvStep (xs.getD i 0) (xs.getD (i + 1) 0) := by
  unfold cvRound
  have hge : ¬ xs.length < 2 := by omega
  rw [if_neg hge, mkList_getD xs.length _ 0 i (by omega), if_pos hi]

theorem cvRound_getD_last (xs : List Nat) (hge : 2 ≤ xs.length) :
    (cvRound xs).getD (xs.length - 1) 0 =
      if cvStep (xs.getD (xs.length - 2) 0) (xs.getD (xs.length - 1) 0) = 0 then 1 else 0 := by
  unfold cvRound
  have hnlt : ¬ xs.length < 2 := by omega
  rw [if_neg hnlt, mkList_getD xs.length _ 0 (xs.length - 1) (by omega)]
  rw [if_neg (by omega)]

theorem cvRound_preserves_proper (xs : List Nat) (hge : 2 ≤ xs.length) (hp : ProperColoring xs) :
    ProperColoring (cvRound xs) := by
  intro i hi
  rw [cvRound_length] at hi
  by_cases hi2 : i + 2 < xs.length
  · rw [cvRound_getD_lt xs i hi, cvRound_getD_lt xs (i + 1) hi2]
    exact cvStep_preserves_proper_and_bound.1 _ _ _ (hp i hi) (hp (i + 1) hi2)
  · have hi_eq : i = xs.length - 2 := by omega
    have hi1_eq : i + 1 = xs.length - 1 := by omega
    rw [cvRound_getD_lt xs i hi, hi1_eq, cvRound_getD_last xs hge, hi_eq]
    by_cases hz : cvStep (xs.getD (xs.length - 2) 0) (xs.getD (xs.length - 1) 0) = 0
    · rw [if_pos hz, hz]; omega
    · rw [if_neg hz]; omega

theorem cvRound_shrinks_bound (B : Nat) (hB : 1 ≤ B) (xs : List Nat) (hge : 2 ≤ xs.length)
    (hp : ProperColoring xs) (hb : BoundedColors (2 ^ B) xs) :
    BoundedColors (2 * B) (cvRound xs) := by
  intro i hi
  rw [cvRound_length] at hi
  by_cases hi1 : i + 1 < xs.length
  · rw [cvRound_getD_lt xs i hi1]
    exact cvStep_preserves_proper_and_bound.2 B _ _ (hb i hi) (hb (i + 1) hi1) (hp i hi1)
  · have hi_eq : i = xs.length - 1 := by omega
    rw [hi_eq, cvRound_getD_last xs hge]
    by_cases hz : cvStep (xs.getD (xs.length - 2) 0) (xs.getD (xs.length - 1) 0) = 0
    · rw [if_pos hz]; omega
    · rw [if_neg hz]; omega

/-- Iterate `cvRound` exactly `r` times. -/
def cvIter : Nat → List Nat → List Nat
  | 0, xs => xs
  | r + 1, xs => cvRound (cvIter r xs)

theorem cvIter_length (r : Nat) (xs : List Nat) : (cvIter r xs).length = xs.length := by
  induction r with
  | zero => rfl
  | succ k ih => simp only [cvIter, cvRound_length, ih]

theorem cvIter_preserves_proper (r : Nat) (xs : List Nat) (hge : 2 ≤ xs.length) (hp : ProperColoring xs) :
    ProperColoring (cvIter r xs) := by
  induction r with
  | zero => exact hp
  | succ k ih =>
    apply cvRound_preserves_proper _ _ ih
    rw [cvIter_length]; exact hge

/-- Next bitwidth after one Cole–Vishkin round: `ceil(log2(2 * B)) = natLog2 (2 * B - 1) + 1`. -/
def cvNextB (B : Nat) : Nat :=
  natLog2 (2 * B - 1) + 1

private theorem two_mul_le_pow2_pred (B : Nat) (hB : 4 ≤ B) : 2 * B ≤ 2 ^ (B - 1) := by
  induction B with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 3
    · subst hm; decide
    · have hm4 : 4 ≤ m := by omega
      have hsub := ih hm4
      have hpred : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hpred, Nat.pow_succ]
      omega

theorem cvNextB_lt {B : Nat} (hB : 4 ≤ B) : cvNextB B < B := by
  unfold cvNextB
  have h1 := two_mul_le_pow2_pred B hB
  have hlt : 2 * B - 1 < 2 ^ (B - 1) := by omega
  have hlog := natLog2_lt_of_lt_pow2 (by omega) hlt
  omega

theorem cvNextB_pow_bound {B : Nat} (hB : 1 ≤ B) : 2 * B ≤ 2 ^ (cvNextB B) := by
  unfold cvNextB
  have h := natLog2_pow_bound (2 * B - 1)
  omega

/-- Exact number of Cole–Vishkin rounds to reduce `< 2^B` down to `< 6` colors (for ANY `B : Nat`!). -/
def cvRoundsAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, B => if B ≤ 3 then 1 else 1 + cvRoundsAux fuel (cvNextB B)

def cvRounds (B : Nat) : Nat :=
  cvRoundsAux B B

theorem cvRoundsAux_le_add_one (fuel B : Nat) : cvRoundsAux fuel B ≤ fuel + 1 := by
  induction fuel generalizing B with
  | zero => exact Nat.le_refl 1
  | succ f ih =>
    unfold cvRoundsAux
    by_cases h3 : B ≤ 3
    · rw [if_pos h3]; omega
    · rw [if_neg h3]; have := ih (cvNextB B); omega

theorem cvRounds_pos (B : Nat) : 1 ≤ cvRounds B := by
  unfold cvRounds
  cases B with
  | zero => decide
  | succ f =>
    unfold cvRoundsAux
    by_cases h3 : f + 1 ≤ 3
    · rw [if_pos h3]; decide
    · rw [if_neg h3]; omega

theorem cvRounds_le_succ (B : Nat) : cvRounds B ≤ B + 1 :=
  cvRoundsAux_le_add_one B B

/-- Arbitrary-bitwidth Cole–Vishkin 6-coloring (`NO 2^64 cap!`). -/
def cvColorTo6 (B : Nat) (xs : List Nat) : List Nat :=
  cvIter (cvRounds B) xs

theorem cvColorTo6_length (B : Nat) (xs : List Nat) : (cvColorTo6 B xs).length = xs.length :=
  cvIter_length (cvRounds B) xs

private theorem cvIter_add (a b : Nat) (xs : List Nat) :
    cvIter (a + b) xs = cvIter a (cvIter b xs) := by
  induction a with
  | zero => simp [cvIter]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [cvIter, ih]

private theorem cvIter_cvRoundsAux_valid :
    ∀ (fuel B : Nat) (xs : List Nat), B ≤ fuel → 1 ≤ B → 2 ≤ xs.length →
      ProperColoring xs → BoundedColors (2 ^ B) xs →
      ProperColoring (cvIter (cvRoundsAux fuel B) xs) ∧
      BoundedColors 6 (cvIter (cvRoundsAux fuel B) xs) := by
  intro fuel
  induction fuel with
  | zero => intro B _ hle hB; exact False.elim (by omega)
  | succ f ih =>
    intro B xs hle hB hlen hp hb
    unfold cvRoundsAux
    by_cases h3 : B ≤ 3
    · rw [if_pos h3]
      change ProperColoring (cvRound xs) ∧ BoundedColors 6 (cvRound xs)
      refine ⟨cvRound_preserves_proper xs hlen hp, ?_⟩
      exact boundedColors_mono (by omega) (cvRound_shrinks_bound B hB xs hlen hp hb)
    · rw [if_neg h3]
      have h4 : 4 ≤ B := by omega
      have hnext_lt : cvNextB B < B := cvNextB_lt h4
      have hnext_pos : 1 ≤ cvNextB B := by unfold cvNextB; omega
      have hpow : 2 * B ≤ 2 ^ (cvNextB B) := cvNextB_pow_bound hB
      have h1_len : (cvRound xs).length = xs.length := cvRound_length xs
      have h1_p : ProperColoring (cvRound xs) := cvRound_preserves_proper xs hlen hp
      have h1_b : BoundedColors (2 ^ cvNextB B) (cvRound xs) :=
        boundedColors_mono hpow (cvRound_shrinks_bound B hB xs hlen hp hb)
      rw [Nat.add_comm 1, cvIter_add]
      exact ih (cvNextB B) (cvRound xs) (by omega) hnext_pos (by omega) h1_p h1_b

/-- **Theorem (`theorem_cvColorTo6_valid_and_bounded` — Arbitrary Bitwidth, ZERO `Classical.choice`!)**:
    For EVERY bitwidth `B ≥ 1` and EVERY proper coloring `xs` of length `≥ 2` with colors `< 2^B`,
    `cvColorTo6 B xs` produces a valid proper `6`-coloring in `cvRounds B ≤ B + 1` rounds! -/
theorem theorem_cvColorTo6_valid_and_bounded (B : Nat) (hB : 1 ≤ B) (xs : List Nat)
    (hge : 2 ≤ xs.length) (hp : ProperColoring xs) (hb : BoundedColors (2 ^ B) xs) :
    (cvColorTo6 B xs).length = xs.length ∧
    ProperColoring (cvColorTo6 B xs) ∧
    BoundedColors 6 (cvColorTo6 B xs) := by
  have h := cvIter_cvRoundsAux_valid B B xs (Nat.le_refl B) hB hge hp hb
  exact ⟨cvColorTo6_length B xs, h.1, h.2⟩

/-! ### Locality & Exact Right-Suffix Invariance of `cvIter` -/

theorem cvRound_local (xs ys : List Nat) (i j : Nat)
    (hi : i + 1 < xs.length) (hj : j + 1 < ys.length)
    (h0 : xs.getD i 0 = ys.getD j 0) (h1 : xs.getD (i + 1) 0 = ys.getD (j + 1) 0) :
    (cvRound xs).getD i 0 = (cvRound ys).getD j 0 := by
  rw [cvRound_getD_lt xs i hi, cvRound_getD_lt ys j hj, h0, h1]

theorem cvIter_local (r : Nat) (xs ys : List Nat) (i j : Nat)
    (hi : i + r < xs.length) (hj : j + r < ys.length)
    (heq : ∀ d : Nat, d ≤ r → xs.getD (i + d) 0 = ys.getD (j + d) 0) :
    (cvIter r xs).getD i 0 = (cvIter r ys).getD j 0 := by
  induction r generalizing i j with
  | zero =>
    have h0 := heq 0 (Nat.le_refl 0)
    simpa [cvIter] using h0
  | succ k ih =>
    simp only [cvIter]
    have hlenx : (cvIter k xs).length = xs.length := cvIter_length k xs
    have hleny : (cvIter k ys).length = ys.length := cvIter_length k ys
    apply cvRound_local (cvIter k xs) (cvIter k ys) i j (by omega) (by omega)
    · exact ih i j (by omega) (by omega) (fun d hd => heq d (by omega))
    · apply ih (i + 1) (j + 1) (by omega) (by omega)
      intro d hd
      have e := heq (d + 1) (by omega)
      rw [show i + 1 + d = i + (d + 1) by omega, show j + 1 + d = j + (d + 1) by omega]
      exact e

private theorem list_getD_append_right (A B : List Nat) (j : Nat) :
    (A ++ B).getD (A.length + j) 0 = B.getD j 0 := by
  simp only [List.getD, List.getElem?_append_right (Nat.le_add_right A.length j)]
  have hsub : A.length + j - A.length = j := by omega
  rw [hsub]

private theorem list_getD_append_left (A B : List Nat) (i : Nat) (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem list_eq_of_getD (xs ys : List Nat) (hlen : xs.length = ys.length)
    (heq : ∀ i, i < xs.length → xs.getD i 0 = ys.getD i 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact False.elim (by simp only [List.length_nil, List.length_cons] at hlen; omega)
  | cons a atail ih =>
    cases ys with
    | nil => exact False.elim (by simp only [List.length_nil, List.length_cons] at hlen; omega)
    | cons b btail =>
      have h0 : a = b := heq 0 (by simp only [List.length_cons]; omega)
      rw [h0]
      congr 1
      apply ih btail (by simp only [List.length_cons] at hlen; omega)
      intro i hi
      exact heq (i + 1) (by simp only [List.length_cons]; omega)

private theorem list_getD_drop (xs : List Nat) (k i : Nat) :
    (xs.drop k).getD i 0 = xs.getD (k + i) 0 := by
  simp only [List.getD, List.getElem?_drop]

/-- **Exact Right-Suffix Invariance (`cvRound_suffix_exact`)**:
    For ANY `A` and ANY `Y` with `2 ≤ Y.length`, `(cvRound (A ++ Y)).drop A.length = cvRound Y`
    at EVERY index (including the very last element `Y.length - 1`)! -/
theorem cvRound_suffix_exact (A Y : List Nat) (hY : 2 ≤ Y.length) :
    (cvRound (A ++ Y)).drop A.length = cvRound Y := by
  apply list_eq_of_getD
  · rw [List.length_drop, cvRound_length, List.length_append, cvRound_length]; omega
  · intro j hj
    rw [List.length_drop, cvRound_length, List.length_append] at hj
    have hjY : j < Y.length := by omega
    rw [list_getD_drop]
    by_cases hj1 : j + 1 < Y.length
    · rw [cvRound_getD_lt (A ++ Y) (A.length + j) (by simp; omega),
          cvRound_getD_lt Y j hj1,
          list_getD_append_right A Y j,
          show A.length + j + 1 = A.length + (j + 1) by omega,
          list_getD_append_right A Y (j + 1)]
    · have hjlast : j = Y.length - 1 := by omega
      have halast : A.length + j = (A ++ Y).length - 1 := by simp; omega
      have ha2 : (A ++ Y).length - 2 = A.length + (Y.length - 2) := by simp; omega
      have ha1 : (A ++ Y).length - 1 = A.length + (Y.length - 1) := by simp; omega
      rw [halast, hjlast, cvRound_getD_last (A ++ Y) (by simp; omega), cvRound_getD_last Y hY,
          ha2, ha1, list_getD_append_right A Y (Y.length - 2), list_getD_append_right A Y (Y.length - 1)]

/-- **Exact Multi-Round Right-Suffix Invariance (`cvIter_suffix_exact`)**:
    For ANY `r : Nat`, ANY `A`, and ANY `Y` with `2 ≤ Y.length`,
    `(cvIter r (A ++ Y)).drop A.length = cvIter r Y`! -/
theorem cvIter_suffix_exact (r : Nat) (A Y : List Nat) (hY : 2 ≤ Y.length) :
    (cvIter r (A ++ Y)).drop A.length = cvIter r Y := by
  induction r with
  | zero => simp [cvIter]
  | succ k ih =>
    simp only [cvIter]
    have hsplit : cvIter k (A ++ Y) = (cvIter k (A ++ Y)).take A.length ++ (cvIter k (A ++ Y)).drop A.length :=
      (List.take_append_drop A.length _).symm
    have htake_len : ((cvIter k (A ++ Y)).take A.length).length = A.length := by
      rw [List.length_take, cvIter_length, List.length_append]; omega
    rw [hsplit, ih]
    conv => lhs; arg 1; rw [← htake_len]
    apply cvRound_suffix_exact
    rw [cvIter_length]; exact hY

theorem cvIter_suffix_getD (r : Nat) (A Y : List Nat) (hY : 2 ≤ Y.length) (j : Nat) :
    (cvIter r (A ++ Y)).getD (A.length + j) 0 = (cvIter r Y).getD j 0 := by
  rw [← list_getD_drop, cvIter_suffix_exact r A Y hY]

/-! ### Local Minima, `[2, 11]` Blocks, & Exact Prefix/Suffix/Window Cut Stitching -/

def isLocalMin (c : List Nat) (i : Nat) : Bool :=
  decide (1 ≤ i ∧ i + 1 < c.length ∧ c.getD i 0 < c.getD (i - 1) 0 ∧ c.getD i 0 < c.getD (i + 1) 0)

theorem isLocalMin_iff (c : List Nat) (i : Nat) :
    isLocalMin c i = true ↔
      1 ≤ i ∧ i + 1 < c.length ∧ c.getD i 0 < c.getD (i - 1) 0 ∧ c.getD i 0 < c.getD (i + 1) 0 := by
  unfold isLocalMin; exact decide_eq_true_iff

theorem localMin_not_adjacent (c : List Nat) (i : Nat) (h : isLocalMin c i = true) :
    isLocalMin c (i + 1) = false := by
  have h1 := (isLocalMin_iff c i).mp h
  unfold isLocalMin
  apply decide_eq_false
  intro h2
  have heq : i + 1 - 1 = i := by omega
  rw [heq] at h2; omega

theorem descent_hits_localMin_or_end (c : List Nat) (hp : ProperColoring c) :
    ∀ (val m : Nat), c.getD (m + 1) 0 = val → m + 1 < c.length → c.getD (m + 1) 0 < c.getD m 0 →
      (∃ k : Nat, m + 1 ≤ k ∧ k ≤ m + 1 + val ∧ isLocalMin c k = true) ∨
      c.length - 1 ≤ m + 1 + val := by
  intro val
  apply nat_strong_ind (P := fun val => ∀ m, c.getD (m + 1) 0 = val → m + 1 < c.length →
    c.getD (m + 1) 0 < c.getD m 0 →
    (∃ k : Nat, m + 1 ≤ k ∧ k ≤ m + 1 + val ∧ isLocalMin c k = true) ∨ c.length - 1 ≤ m + 1 + val)
  intro v ih m hval hm1 hdesc
  by_cases hm2 : m + 2 < c.length
  · have hne : c.getD (m + 1) 0 ≠ c.getD (m + 2) 0 := hp (m + 1) hm2
    by_cases hup : c.getD (m + 1) 0 < c.getD (m + 2) 0
    · left
      refine ⟨m + 1, Nat.le_refl _, by omega, ?_⟩
      rw [isLocalMin_iff, show m + 1 - 1 = m by omega]
      exact ⟨by omega, hm2, hdesc, hup⟩
    · have hdesc2 : c.getD (m + 2) 0 < c.getD (m + 1) 0 := by omega
      rcases ih (c.getD (m + 2) 0) (by omega) (m + 1) rfl hm2 hdesc2 with ⟨k, hkl, hku, hkm⟩ | hend
      · left; exact ⟨k, by omega, by omega, hkm⟩
      · right; omega
  · right; omega

theorem ascent_hits_localMin_or_end (K : Nat) (c : List Nat)
    (hp : ProperColoring c) (hb : BoundedColors K c) :
    ∀ (gap a : Nat), K - 1 - c.getD a 0 = gap → a + 1 < c.length → c.getD a 0 < c.getD (a + 1) 0 →
      (∃ k : Nat, a + 2 ≤ k ∧ k ≤ a + gap + (K - 1) ∧ isLocalMin c k = true) ∨
      c.length - 1 ≤ a + gap + (K - 1) := by
  intro gap
  apply nat_strong_ind (P := fun gap => ∀ a, K - 1 - c.getD a 0 = gap → a + 1 < c.length →
    c.getD a 0 < c.getD (a + 1) 0 →
    (∃ k : Nat, a + 2 ≤ k ∧ k ≤ a + gap + (K - 1) ∧ isLocalMin c k = true) ∨
    c.length - 1 ≤ a + gap + (K - 1))
  intro g ih a hgap ha1 hasc
  have hca1_lt : c.getD (a + 1) 0 < K := hb (a + 1) ha1
  by_cases ha2 : a + 2 < c.length
  · have hne : c.getD (a + 1) 0 ≠ c.getD (a + 2) 0 := hp (a + 1) ha2
    by_cases hdown : c.getD (a + 2) 0 < c.getD (a + 1) 0
    · rcases descent_hits_localMin_or_end c hp (c.getD (a + 2) 0) (a + 1) rfl ha2 hdown with
        ⟨k, hkl, hku, hkm⟩ | hend
      · left; exact ⟨k, hkl, by omega, hkm⟩
      · right; omega
    · have hasc2 : c.getD (a + 1) 0 < c.getD (a + 2) 0 := by omega
      rcases ih (K - 1 - c.getD (a + 1) 0) (by omega) (a + 1) rfl ha2 hasc2 with
        ⟨k, hkl, hku, hkm⟩ | hend
      · left; exact ⟨k, by omega, by omega, hkm⟩
      · right; omega
  · right; omega

theorem valid6_next_localMin_or_end (c : List Nat)
    (hp : ProperColoring c) (hb : BoundedColors 6 c) (a : Nat) (ha : a + 1 < c.length) :
    (∃ k : Nat, a + 1 ≤ k ∧ k ≤ a + 10 ∧ isLocalMin c k = true) ∨
    c.length - 1 ≤ a + 10 := by
  have hne : c.getD a 0 ≠ c.getD (a + 1) 0 := hp a ha
  have hb1 : c.getD (a + 1) 0 < 6 := hb (a + 1) ha
  by_cases hasc : c.getD a 0 < c.getD (a + 1) 0
  · rcases ascent_hits_localMin_or_end 6 c hp hb (5 - c.getD a 0) a rfl ha hasc with
      ⟨k, hkl, hku, hkm⟩ | hend
    · left; exact ⟨k, by omega, by omega, hkm⟩
    · right; omega
  · have hdesc : c.getD (a + 1) 0 < c.getD a 0 := by omega
    rcases descent_hits_localMin_or_end c hp (c.getD (a + 1) 0) a rfl ha hdesc with
      ⟨k, hkl, hku, hkm⟩ | hend
    · left; exact ⟨k, hkl, by omega, hkm⟩
    · right; omega

def filterRangeAux (p : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | start, cnt + 1 =>
    if p start then start :: filterRangeAux p (start + 1) cnt
    else filterRangeAux p (start + 1) cnt

theorem filterRangeAux_mem_iff (p : Nat → Bool) (start cnt x : Nat) :
    x ∈ filterRangeAux p start cnt ↔ start ≤ x ∧ x < start + cnt ∧ p x = true := by
  induction cnt generalizing start with
  | zero => simp [filterRangeAux]; omega
  | succ k ih =>
    unfold filterRangeAux
    by_cases hp : p start = true
    · rw [if_pos hp, List.mem_cons, ih (start + 1)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by omega, hp⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x = start
        · left; exact hx
        · right; exact ⟨by omega, by omega, h3⟩
    · have hpf : p start = false := by
        cases h : p start with
        | false => rfl
        | true => exact False.elim (hp h)
      rw [if_neg (by rw [hpf]; decide), ih (start + 1)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hne : x ≠ start := by intro heq; rw [heq, hpf] at h3; cases h3
        exact ⟨by omega, by omega, h3⟩

theorem filterRangeAux_add (p : Nat → Bool) (start a b : Nat) :
    filterRangeAux p start (a + b) = filterRangeAux p start a ++ filterRangeAux p (start + a) b := by
  induction a generalizing start with
  | zero => simp [filterRangeAux]
  | succ a' ih =>
    have hst : start + (a' + 1) = start + 1 + a' := by omega
    rw [Nat.succ_add]
    change (if p start = true then start :: filterRangeAux p (start + 1) (a' + b)
            else filterRangeAux p (start + 1) (a' + b)) =
           (if p start = true then start :: filterRangeAux p (start + 1) a'
            else filterRangeAux p (start + 1) a') ++ filterRangeAux p (start + (a' + 1)) b
    by_cases hp : p start = true
    · rw [if_pos hp, if_pos hp, List.cons_append, ih (start + 1), hst]
    · rw [if_neg hp, if_neg hp, ih (start + 1), hst]

theorem filterRangeAux_congr (p q : Nat → Bool) (start cnt : Nat)
    (heq : ∀ j, j < cnt → p (start + j) = q (start + j)) :
    filterRangeAux p start cnt = filterRangeAux q start cnt := by
  induction cnt generalizing start with
  | zero => rfl
  | succ k ih =>
    unfold filterRangeAux
    have h0 : p start = q start := by simpa using heq 0 (Nat.zero_lt_succ k)
    have hsub : ∀ j, j < k → p (start + 1 + j) = q (start + 1 + j) := by
      intro j hj
      have := heq (j + 1) (by omega)
      rw [show start + (j + 1) = start + 1 + j by omega] at this
      exact this
    rw [h0, ih (start + 1) hsub]

theorem filterRangeAux_congr_shift (p q : Nat → Bool) (s1 s2 cnt : Nat)
    (heq : ∀ j, j < cnt → p (s1 + j) = q (s2 + j)) :
    filterRangeAux p s1 cnt = (filterRangeAux q s2 cnt).map (fun t => t + s1 - s2) := by
  induction cnt generalizing s1 s2 with
  | zero => rfl
  | succ k ih =>
    unfold filterRangeAux
    have h0 : p s1 = q s2 := by simpa using heq 0 (Nat.zero_lt_succ k)
    have hsub : ∀ j, j < k → p (s1 + 1 + j) = q (s2 + 1 + j) := by
      intro j hj
      have := heq (j + 1) (by omega)
      rw [show s1 + (j + 1) = s1 + 1 + j by omega, show s2 + (j + 1) = s2 + 1 + j by omega] at this
      exact this
    have htail := ih (s1 + 1) (s2 + 1) hsub
    have hmap_eq : ∀ l : List Nat, (∀ t ∈ l, s2 + 1 ≤ t) →
        l.map (fun t => t + (s1 + 1) - (s2 + 1)) = l.map (fun t => t + s1 - s2) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a tl ihl =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨by have := hl a List.mem_cons_self; omega, ihl (fun t ht => hl t (List.mem_cons_of_mem _ ht))⟩
    have htail2 : filterRangeAux p (s1 + 1) k = (filterRangeAux q (s2 + 1) k).map (fun t => t + s1 - s2) := by
      rw [htail]
      exact hmap_eq _ (fun t ht => ((filterRangeAux_mem_iff q (s2 + 1) k t).mp ht).1)
    by_cases hp : p s1 = true
    · have hq : q s2 = true := by rw [← h0]; exact hp
      rw [if_pos hp, if_pos hq, List.map_cons, htail2]; congr 1; omega
    · have hq : ¬ q s2 = true := by rw [← h0]; exact hp
      rw [if_neg hp, if_neg hq, htail2]

def cutsToBlocks : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: cutsToBlocks (b :: rest)

def blocksTotalLen : List (Nat × Nat) → Nat
  | [] => 0
  | (s, e) :: rest => (e - s) + blocksTotalLen rest

def sliceBlocks (seq : List Nat) (blks : List (Nat × Nat)) : List (List Nat) :=
  blks.map (fun p => (seq.drop p.1).take (p.2 - p.1))

def interiorLocalMinCuts (c : List Nat) : List Nat :=
  if c.length < 4 then []
  else filterRangeAux (isLocalMin c) 2 (c.length - 3)

def rawLocalMinCuts (c : List Nat) : List Nat :=
  0 :: interiorLocalMinCuts c ++ [c.length]

def localMinCuts (c : List Nat) : List Nat :=
  if interiorLocalMinCuts c = [] ∧ c.length = 12 then [0, 6, 12]
  else rawLocalMinCuts c

def localMinBlocks (c : List Nat) : List (Nat × Nat) :=
  cutsToBlocks (localMinCuts c)

private theorem cutsToBlocks_first_le_last (mid : Nat) (tl : List Nat) (last : Nat)
    (htl : ∀ x y, (x, y) ∈ cutsToBlocks (mid :: (tl ++ [last])) → x ≤ y) :
    mid ≤ last := by
  induction tl generalizing mid with
  | nil => exact htl mid last List.mem_cons_self
  | cons m2 tl2 ih2 =>
    have h1 : mid ≤ m2 := htl mid m2 List.mem_cons_self
    have h2 : m2 ≤ last := ih2 m2 (fun x y hxy => htl x y (List.mem_cons_of_mem _ hxy))
    omega

private theorem cutsToBlocks_totalLen (first : Nat) (rest : List Nat) (last : Nat)
    (hmono : ∀ x y, (x, y) ∈ cutsToBlocks (first :: (rest ++ [last])) → x ≤ y) :
    blocksTotalLen (cutsToBlocks (first :: (rest ++ [last]))) = last - first := by
  induction rest generalizing first with
  | nil => simp [cutsToBlocks, blocksTotalLen]
  | cons mid tl ih =>
    simp only [List.cons_append, cutsToBlocks, blocksTotalLen] at hmono ⊢
    have hfm : first ≤ mid := hmono first mid List.mem_cons_self
    have htl : ∀ x y, (x, y) ∈ cutsToBlocks (mid :: (tl ++ [last])) → x ≤ y :=
      fun x y hxy => hmono x y (List.mem_cons_of_mem _ hxy)
    have hsub := ih mid htl
    have hml : mid ≤ last := cutsToBlocks_first_le_last mid tl last htl
    rw [hsub]; omega

private theorem filterRangeAux_adj_spec (p : Nat → Bool) (start cnt : Nat) :
    ∀ a b, (a, b) ∈ cutsToBlocks (filterRangeAux p start cnt) →
      start ≤ a ∧ a < b ∧ b < start + cnt ∧ p a = true ∧ p b = true ∧
      (∀ m, a < m → m < b → p m = false) := by
  induction cnt generalizing start with
  | zero => intro a b h; simp [filterRangeAux, cutsToBlocks] at h
  | succ k ih =>
    intro a b h
    unfold filterRangeAux at h
    by_cases hp : p start = true
    · rw [if_pos hp] at h
      cases hfr : filterRangeAux p (start + 1) k with
      | nil => rw [hfr] at h; simp [cutsToBlocks] at h
      | cons c cs =>
        rw [hfr] at h
        simp only [cutsToBlocks, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨hsa, hcb⟩ | hmem
        · subst hsa; subst hcb
          have hc_mem : b ∈ filterRangeAux p (a + 1) k := by rw [hfr]; exact List.mem_cons_self
          have hc_spec := (filterRangeAux_mem_iff p (a + 1) k b).mp hc_mem
          refine ⟨Nat.le_refl _, by omega, by omega, hp, hc_spec.2.2, ?_⟩
          intro m hma hmb
          by_cases hpm : p m = true
          · have hm_mem : m ∈ filterRangeAux p (a + 1) k :=
              (filterRangeAux_mem_iff p (a + 1) k m).mpr ⟨by omega, by omega, hpm⟩
            rw [hfr] at hm_mem
            have hhead_le : ∀ (st len : Nat) (h0 : Nat) (t0 : List Nat),
                filterRangeAux p st len = h0 :: t0 → ∀ y ∈ h0 :: t0, h0 ≤ y := by
              intro st len
              induction len generalizing st with
              | zero => intro _ _ he; simp [filterRangeAux] at he
              | succ l2 ih2 =>
                intro h0 t0 he y hy
                unfold filterRangeAux at he
                by_cases hp2 : p st = true
                · rw [if_pos hp2] at he; cases he
                  rcases List.mem_cons.mp hy with rfl | hyt
                  · exact Nat.le_refl _
                  · exact Nat.le_of_lt (by have := (filterRangeAux_mem_iff p (st + 1) l2 y).mp hyt; omega)
                · rw [if_neg hp2] at he; exact ih2 (st + 1) h0 t0 he y hy
            have hle := hhead_le (a + 1) k b cs hfr m hm_mem; omega
          · cases hpm2 : p m with | false => rfl | true => exact False.elim (hpm hpm2)
        · rw [← hfr] at hmem
          have hsub := ih (start + 1) a b hmem
          exact ⟨by omega, hsub.2.1, by omega, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩
    · rw [if_neg hp] at h
      have hsub := ih (start + 1) a b h
      exact ⟨by omega, hsub.2.1, by omega, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩

private theorem filterRangeAux_first_minimal (p : Nat → Bool) (start cnt h0 : Nat) (t0 : List Nat)
    (heq : filterRangeAux p start cnt = h0 :: t0) :
    start ≤ h0 ∧ h0 < start + cnt ∧ p h0 = true ∧ (∀ m, start ≤ m → m < h0 → p m = false) := by
  have hmem : h0 ∈ filterRangeAux p start cnt := by rw [heq]; exact List.mem_cons_self
  have hspec := (filterRangeAux_mem_iff p start cnt h0).mp hmem
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  intro m hm1 hm2
  by_cases hpm : p m = true
  · have hm_mem : m ∈ filterRangeAux p start cnt :=
      (filterRangeAux_mem_iff p start cnt m).mpr ⟨hm1, by omega, hpm⟩
    have hhead_le : ∀ (st len : Nat) (h1 : Nat) (t1 : List Nat),
        filterRangeAux p st len = h1 :: t1 → ∀ y ∈ h1 :: t1, h1 ≤ y := by
      intro st len
      induction len generalizing st with
      | zero => intro _ _ he; simp [filterRangeAux] at he
      | succ l2 ih2 =>
        intro h1 t1 he y hy
        unfold filterRangeAux at he
        by_cases hp2 : p st = true
        · rw [if_pos hp2] at he; cases he
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (by have := (filterRangeAux_mem_iff p (st + 1) l2 y).mp hyt; omega)
        · rw [if_neg hp2] at he; exact ih2 (st + 1) h1 t1 he y hy
    rw [heq] at hm_mem
    have hle := hhead_le start cnt h0 t0 heq m hm_mem; omega
  · cases hpm2 : p m with | false => rfl | true => exact False.elim (hpm hpm2)

private theorem filterRangeAux_last_maximal (p : Nat → Bool) (start cnt last : Nat) (init : List Nat)
    (heq : filterRangeAux p start cnt = init ++ [last]) :
    start ≤ last ∧ last < start + cnt ∧ p last = true ∧
    (∀ m, last < m → m < start + cnt → p m = false) := by
  have hmem : last ∈ filterRangeAux p start cnt := by
    rw [heq]; exact List.mem_append_right init List.mem_cons_self
  have hspec := (filterRangeAux_mem_iff p start cnt last).mp hmem
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  intro m hm1 hm2
  by_cases hpm : p m = true
  · have hm_mem : m ∈ filterRangeAux p start cnt :=
      (filterRangeAux_mem_iff p start cnt m).mpr ⟨by omega, hm2, hpm⟩
    have hlast_ge : ∀ (st len : Nat) (in1 : List Nat) (la1 : Nat),
        filterRangeAux p st len = in1 ++ [la1] → ∀ y ∈ in1 ++ [la1], y ≤ la1 := by
      intro st len
      induction len generalizing st with
      | zero => intro in1 la1 he; simp [filterRangeAux] at he
      | succ l2 ih2 =>
        intro in1 la1 he y hy
        unfold filterRangeAux at he
        by_cases hp2 : p st = true
        · rw [if_pos hp2] at he
          cases in1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at he
            rcases he with ⟨rfl, _⟩; simp only [List.nil_append, List.mem_singleton] at hy; omega
          | cons hd tl =>
            simp only [List.cons_append, List.cons.injEq] at he
            rcases he with ⟨hst, htail⟩
            rcases List.mem_cons.mp hy with hy_eq | hyt
            · have hla_mem : la1 ∈ filterRangeAux p (st + 1) l2 := by
                rw [htail]; exact List.mem_append_right tl List.mem_cons_self
              have := (filterRangeAux_mem_iff p (st + 1) l2 la1).mp hla_mem; omega
            · exact ih2 (st + 1) tl la1 htail y hyt
        · rw [if_neg hp2] at he; exact ih2 (st + 1) in1 la1 he y hy
    rw [heq] at hm_mem
    have hge := hlast_ge start cnt init last heq m hm_mem; omega
  · cases hpm2 : p m with | false => rfl | true => exact False.elim (hpm hpm2)

private theorem mem_cutsToBlocks_cons_append (a : Nat) (mid : List Nat) (z : Nat) (x y : Nat)
    (h : (x, y) ∈ cutsToBlocks (a :: (mid ++ [z]))) :
    (mid = [] ∧ x = a ∧ y = z) ∨
    (∃ h0 t0, mid = h0 :: t0 ∧ x = a ∧ y = h0) ∨
    (x, y) ∈ cutsToBlocks mid ∨
    (∃ init last, mid = init ++ [last] ∧ x = last ∧ y = z) := by
  cases mid with
  | nil =>
    simp only [List.nil_append, cutsToBlocks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact Or.inl ⟨rfl, h.1, h.2⟩
  | cons h0 t0 =>
    simp only [List.cons_append, cutsToBlocks, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hrest
    · exact Or.inr (Or.inl ⟨y, t0, rfl, rfl, rfl⟩)
    · have hgen : ∀ (u : Nat) (v : List Nat), (x, y) ∈ cutsToBlocks (u :: (v ++ [z])) →
          (x, y) ∈ cutsToBlocks (u :: v) ∨ (∃ init last, u :: v = init ++ [last] ∧ x = last ∧ y = z) := by
        intro u v
        induction v generalizing u with
        | nil =>
          intro h1
          simp only [List.nil_append, cutsToBlocks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          exact Or.inr ⟨[], u, rfl, h1.1, h1.2⟩
        | cons w ws ih =>
          intro h1
          simp only [List.cons_append, cutsToBlocks, List.mem_cons] at h1 ⊢
          rcases h1 with heq | htail
          · exact Or.inl (Or.inl heq)
          · rcases ih w htail with hin | ⟨init, last, hlist, rfl, rfl⟩
            · exact Or.inl (Or.inr hin)
            · exact Or.inr ⟨u :: init, x, by simp [hlist], rfl, rfl⟩
      rcases hgen h0 t0 hrest with hin | hlast
      · exact Or.inr (Or.inr (Or.inl hin))
      · exact Or.inr (Or.inr (Or.inr hlast))

private theorem interiorLocalMinCuts_nonempty_of_ge13 (c : List Nat)
    (hp : ProperColoring c) (hb : BoundedColors 6 c) (h13 : 13 ≤ c.length) :
    interiorLocalMinCuts c ≠ [] := by
  intro hempty
  unfold interiorLocalMinCuts at hempty
  rw [if_neg (by omega)] at hempty
  rcases valid6_next_localMin_or_end c hp hb 1 (by omega) with ⟨k, hk1, hk2, hkm⟩ | hend
  · have hmem : k ∈ filterRangeAux (isLocalMin c) 2 (c.length - 3) :=
      (filterRangeAux_mem_iff (isLocalMin c) 2 (c.length - 3) k).mpr ⟨by omega, by omega, hkm⟩
    rw [hempty] at hmem; cases hmem
  · omega

private theorem blocksTotalLen_ge_two_mul_len (bs : List (Nat × Nat))
    (hge2 : ∀ p ∈ bs, 2 ≤ p.2 - p.1) :
    2 * bs.length ≤ blocksTotalLen bs := by
  induction bs with
  | nil => simp [blocksTotalLen]
  | cons p tl ih =>
    rcases p with ⟨s, e⟩
    simp only [List.length_cons, blocksTotalLen]
    have h1 := hge2 (s, e) List.mem_cons_self
    have h2 := ih (fun q hq => hge2 q (List.mem_cons_of_mem _ hq))
    omega

theorem localMinBlocks_unconditional_halving (c : List Nat) (hge : 2 ≤ c.length) :
    (∀ p ∈ localMinBlocks c, 2 ≤ p.2 - p.1) ∧
    blocksTotalLen (localMinBlocks c) = c.length ∧
    2 * (localMinBlocks c).length ≤ c.length ∧
    1 ≤ (localMinBlocks c).length := by
  have hge2 : ∀ p ∈ localMinBlocks c, 2 ≤ p.2 - p.1 := by
    intro ⟨x, y⟩ hmem
    unfold localMinBlocks localMinCuts at hmem
    by_cases h12 : interiorLocalMinCuts c = [] ∧ c.length = 12
    · rw [if_pos h12] at hmem
      simp only [cutsToBlocks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [if_neg h12] at hmem
      unfold rawLocalMinCuts at hmem
      rcases mem_cutsToBlocks_cons_append 0 (interiorLocalMinCuts c) c.length x y hmem with
        ⟨_, rfl, rfl⟩ | ⟨h0, t0, hlist, rfl, rfl⟩ | hmid | ⟨init, last, hlist, rfl, rfl⟩
      · omega
      · unfold interiorLocalMinCuts at hlist
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hlist; cases hlist
        · rw [if_neg hlt4] at hlist
          have hf := filterRangeAux_first_minimal (isLocalMin c) 2 (c.length - 3) y t0 hlist; omega
      · unfold interiorLocalMinCuts at hmid
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hmid; cases hmid
        · rw [if_neg hlt4] at hmid
          have ha := filterRangeAux_adj_spec (isLocalMin c) 2 (c.length - 3) x y hmid
          by_cases h1 : y = x + 1
          · have hnot := localMin_not_adjacent c x ha.2.2.2.1
            rw [h1] at ha; rw [hnot] at ha; cases ha.2.2.2.2.1
          · omega
      · unfold interiorLocalMinCuts at hlist
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hlist
          cases init with | nil => cases hlist | cons _ _ => cases hlist
        · rw [if_neg hlt4] at hlist
          have hl := filterRangeAux_last_maximal (isLocalMin c) 2 (c.length - 3) x init hlist; omega
  have htot : blocksTotalLen (localMinBlocks c) = c.length := by
    unfold localMinBlocks localMinCuts
    by_cases h12 : interiorLocalMinCuts c = [] ∧ c.length = 12
    · rw [if_pos h12, h12.2]; rfl
    · rw [if_neg h12]; unfold rawLocalMinCuts
      have hmono : ∀ x y, (x, y) ∈ cutsToBlocks (0 :: interiorLocalMinCuts c ++ [c.length]) → x ≤ y := by
        intro x y hxy
        have hbxy := hge2 (x, y) (by unfold localMinBlocks localMinCuts; rw [if_neg h12]; exact hxy)
        omega
      have hsum := cutsToBlocks_totalLen 0 (interiorLocalMinCuts c) c.length hmono
      rw [Nat.sub_zero] at hsum; exact hsum
  have hhalf : 2 * (localMinBlocks c).length ≤ c.length := by
    rw [← htot]; exact blocksTotalLen_ge_two_mul_len (localMinBlocks c) hge2
  have hne : 1 ≤ (localMinBlocks c).length := by
    cases hbl : localMinBlocks c with
    | nil => rw [hbl] at htot; simp [blocksTotalLen] at htot; omega
    | cons _ _ => simp only [List.length_cons]; omega
  exact ⟨hge2, htot, hhalf, hne⟩

theorem theorem_localMin_block_length_2_to_11 (c : List Nat) (hge : 2 ≤ c.length)
    (hp : ProperColoring c) (hb : BoundedColors 6 c) :
    (∀ p ∈ localMinBlocks c, 2 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 11) ∧
    blocksTotalLen (localMinBlocks c) = c.length ∧
    2 * (localMinBlocks c).length ≤ c.length ∧
    (13 ≤ c.length → localMinCuts c = rawLocalMinCuts c) := by
  have huncond := localMinBlocks_unconditional_halving c hge
  have hge13 : 13 ≤ c.length → localMinCuts c = rawLocalMinCuts c := by
    intro h13; unfold localMinCuts; rw [if_neg (by omega)]
  have hbounds : ∀ p ∈ localMinBlocks c, 2 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 11 := by
    intro ⟨x, y⟩ hmem
    have hlow := huncond.1 (x, y) hmem
    refine ⟨hlow, ?_⟩
    unfold localMinBlocks localMinCuts at hmem
    by_cases h12 : interiorLocalMinCuts c = [] ∧ c.length = 12
    · rw [if_pos h12] at hmem
      simp only [cutsToBlocks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [if_neg h12] at hmem; unfold rawLocalMinCuts at hmem
      rcases mem_cutsToBlocks_cons_append 0 (interiorLocalMinCuts c) c.length x y hmem with
        ⟨hempty, rfl, rfl⟩ | ⟨h0, t0, hlist, rfl, rfl⟩ | hmid | ⟨init, last, hlist, rfl, rfl⟩
      · have hlt13 : c.length < 13 := by
          by_cases h13 : 13 ≤ c.length
          · exact False.elim (interiorLocalMinCuts_nonempty_of_ge13 c hp hb h13 hempty)
          · omega
        have hne12 : c.length ≠ 12 := fun heq => h12 ⟨hempty, heq⟩
        omega
      · unfold interiorLocalMinCuts at hlist
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hlist; cases hlist
        · rw [if_neg hlt4] at hlist
          have hf := filterRangeAux_first_minimal (isLocalMin c) 2 (c.length - 3) y t0 hlist
          rcases valid6_next_localMin_or_end c hp hb 1 (by omega) with ⟨k, hk1, hk2, hkm⟩ | hend
          · by_cases hkh : k < y
            · have hfalse := hf.2.2.2 k (by omega) hkh; rw [hfalse] at hkm; cases hkm
            · omega
          · omega
      · unfold interiorLocalMinCuts at hmid
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hmid; cases hmid
        · rw [if_neg hlt4] at hmid
          have ha := filterRangeAux_adj_spec (isLocalMin c) 2 (c.length - 3) x y hmid
          have hx_info := (isLocalMin_iff c x).mp ha.2.2.2.1
          rcases ascent_hits_localMin_or_end 6 c hp hb (5 - c.getD x 0) x rfl hx_info.2.1 hx_info.2.2.2 with
            ⟨k', hkl, hku, hkm⟩ | hend
          · by_cases hlt : k' < y
            · have hf := ha.2.2.2.2.2 k' (by omega) hlt; rw [hf] at hkm; cases hkm
            · omega
          · omega
      · unfold interiorLocalMinCuts at hlist
        by_cases hlt4 : c.length < 4
        · rw [if_pos hlt4] at hlist
          cases init with | nil => cases hlist | cons _ _ => cases hlist
        · rw [if_neg hlt4] at hlist
          have hl := filterRangeAux_last_maximal (isLocalMin c) 2 (c.length - 3) x init hlist
          have hlast_info := (isLocalMin_iff c x).mp hl.2.2.1
          rcases ascent_hits_localMin_or_end 6 c hp hb (5 - c.getD x 0) x rfl hlast_info.2.1 hlast_info.2.2.2 with
            ⟨k, hkl, hku, hkm⟩ | hend
          · by_cases hkin : k < 2 + (c.length - 3)
            · have hfalse := hl.2.2.2 k (by omega) hkin; rw [hfalse] at hkm; cases hkm
            · omega
          · omega
  exact ⟨hbounds, huncond.2.1, huncond.2.2.1, hge13⟩

theorem cutsToBlocks_append_right (xs : List Nat) (y : Nat) (B : List Nat) :
    cutsToBlocks (xs ++ [y] ++ B) = cutsToBlocks (xs ++ [y]) ++ cutsToBlocks (y :: B) := by
  induction xs with
  | nil => simp [cutsToBlocks]
  | cons a tl ih =>
    cases tl with
    | nil => simp [cutsToBlocks]
    | cons a2 tl2 => simp only [List.cons_append, cutsToBlocks] at ih ⊢; rw [ih]

theorem cutsToBlocks_map_add (off : Nat) (l : List Nat) :
    cutsToBlocks (l.map (fun t => off + t)) =
      (cutsToBlocks l).map (fun p => (off + p.1, off + p.2)) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [List.map_cons, cutsToBlocks]; congr 1
    exact cutsToBlocks_map_add off (b :: rest)

private theorem list_drop_append_add {α : Type} (P R : List α) (a : Nat) :
    (P ++ R).drop (P.length + a) = R.drop a := by
  induction P with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.drop_succ_cons]
    exact ih

theorem sliceBlocks_append (seq : List Nat) (b1 b2 : List (Nat × Nat)) :
    sliceBlocks seq (b1 ++ b2) = sliceBlocks seq b1 ++ sliceBlocks seq b2 :=
  List.map_append

theorem concat_sliceBlocks_cuts (seq : List Nat) (first : Nat) (mid : List Nat) (last : Nat)
    (hmono : ∀ x y, (x, y) ∈ cutsToBlocks (first :: (mid ++ [last])) → x ≤ y) :
    (sliceBlocks seq (cutsToBlocks (first :: (mid ++ [last])))).flatten =
      (seq.drop first).take (last - first) := by
  induction mid generalizing first with
  | nil => simp [cutsToBlocks, sliceBlocks]
  | cons m tl ih =>
    simp only [List.cons_append, cutsToBlocks] at hmono
    have hfm : first ≤ m := hmono first m List.mem_cons_self
    have htl : ∀ x y, (x, y) ∈ cutsToBlocks (m :: (tl ++ [last])) → x ≤ y :=
      fun x y hxy => hmono x y (List.mem_cons_of_mem _ hxy)
    have hsub := ih m htl
    have hml : m ≤ last := cutsToBlocks_first_le_last m tl last htl
    change ((seq.drop first).take (m - first)) ++
           (sliceBlocks seq (cutsToBlocks (m :: (tl ++ [last])))).flatten =
           (seq.drop first).take (last - first)
    rw [hsub]
    have hsplit : ∀ (l : List Nat) (a b : Nat), l.take a ++ (l.drop a).take b = l.take (a + b) := by
      intro l a b
      induction l generalizing a with
      | nil => simp
      | cons hd tl_l ihl =>
        cases a with
        | zero => simp
        | succ a' =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          rw [Nat.succ_add, List.take_succ_cons, ihl a']
    have hdrop : seq.drop m = (seq.drop first).drop (m - first) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop, hsplit (seq.drop first) (m - first) (last - m)]
    congr 1; omega

theorem sliceBlocks_localMin_flatten_unconditional (B : Nat) (ids : List Nat) (hge : 2 ≤ ids.length) :
    (sliceBlocks ids (localMinBlocks (cvColorTo6 B ids))).flatten = ids := by
  have hclen : (cvColorTo6 B ids).length = ids.length := cvColorTo6_length B ids
  have huncond := localMinBlocks_unconditional_halving (cvColorTo6 B ids) (by omega)
  unfold localMinBlocks localMinCuts
  by_cases h12 : interiorLocalMinCuts (cvColorTo6 B ids) = [] ∧ (cvColorTo6 B ids).length = 12
  · rw [if_pos h12]
    have hlen12 : ids.length = 12 := by rw [← hclen, h12.2]
    have hmono : ∀ x y, (x, y) ∈ cutsToBlocks (0 :: ([6] ++ [12])) → x ≤ y := by
      intro x y hxy
      simp only [List.cons_append, List.nil_append, cutsToBlocks, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hcat := concat_sliceBlocks_cuts ids 0 [6] 12 hmono
    have htake : ids.take 12 = ids := by rw [← hlen12]; exact List.take_length
    rw [Nat.sub_zero, List.drop_zero, htake] at hcat; exact hcat
  · rw [if_neg h12]; unfold rawLocalMinCuts
    have hmono : ∀ x y, (x, y) ∈ cutsToBlocks (0 :: (interiorLocalMinCuts (cvColorTo6 B ids) ++ [(cvColorTo6 B ids).length])) → x ≤ y := by
      intro x y hxy
      have hmem : (x, y) ∈ localMinBlocks (cvColorTo6 B ids) := by
        unfold localMinBlocks localMinCuts; rw [if_neg h12]; exact hxy
      have hlow := huncond.1 (x, y) hmem; omega
    have hcat := concat_sliceBlocks_cuts ids 0 (interiorLocalMinCuts (cvColorTo6 B ids)) (cvColorTo6 B ids).length hmono
    have htake : ids.take (cvColorTo6 B ids).length = ids := by rw [hclen]; exact List.take_length
    rw [Nat.sub_zero, List.drop_zero, htake] at hcat; exact hcat

/-! ### Exact Window Reparsing Function & Stitching Theorem (`localMinBlocksWindow_stitch`) -/

/-- Local-minima window block partition on `active` using read-only left context `ctxL` (`≤ 1` elem)
    and right context `ctxR` (`≤ cvRounds B + 1` elems). -/
def localMinBlocksWindow (B : Nat) (ctxL active ctxR : List Nat) (hasL hasR : Bool) : List (List Nat) :=
  let full := ctxL ++ active ++ ctxR
  let st := ctxL.length
  let en := st + active.length
  let c := cvColorTo6 B full
  let interior := if active.length < 4 then [] else filterRangeAux (isLocalMin c) (st + 2) (active.length - 3)
  let cuts := if !hasL && !hasR && interior == [] && active.length == 12 then [st, st + 6, en]
              else st :: interior ++ [en]
  sliceBlocks full (cutsToBlocks cuts)

theorem localMinBlocksWindow_nil_ctx (B : Nat) (active : List Nat) :
    localMinBlocksWindow B [] active [] false false =
      sliceBlocks active (localMinBlocks (cvColorTo6 B active)) := by
  unfold localMinBlocksWindow localMinBlocks localMinCuts rawLocalMinCuts interiorLocalMinCuts
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
    Bool.not_false, Bool.true_and, cvColorTo6_length]
  by_cases h12 : (if active.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B active)) 2 (active.length - 3)) = [] ∧
                 active.length = 12
  · have hb1 : ((if active.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B active)) 2 (active.length - 3)) == []) = true := by
      rw [h12.1]; rfl
    have hb2 : (active.length == 12) = true := by rw [h12.2]; rfl
    rw [if_pos h12, hb1, hb2, Bool.and_self, if_pos rfl, h12.2]
  · have hbf : (((if active.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B active)) 2 (active.length - 3)) == []) &&
                (active.length == 12)) = false := by
      cases hbe : ((if active.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B active)) 2 (active.length - 3)) == []) with
      | false => rfl
      | true =>
        cases hbl : (active.length == 12) with
        | false => rfl
        | true =>
          exact False.elim (h12 ⟨beq_iff_eq.mp hbe, beq_iff_eq.mp hbl⟩)
    rw [if_neg h12, hbf]; rfl

/-- Helper: exact `isLocalMin` equality inside a shared window of `S = L ++ M ++ R` vs `ctxL ++ M ++ ctxR`. -/
theorem isLocalMin_window_eq (B : Nat) (L M R ctxL ctxR : List Nat)
    (_hctxL : (L = [] ∧ ctxL = []) ∨ (1 ≤ L.length ∧ ctxL = [L.getD (L.length - 1) 0]))
    (hctxR : (R.length ≤ cvRounds B + 1 ∧ ctxR = R) ∨ (cvRounds B + 1 < R.length ∧ ctxR = R.take (cvRounds B + 1)))
    (_hM : 2 ≤ M.length) :
    ∀ k : Nat, 1 ≤ k → k + 1 < M.length →
      isLocalMin (cvColorTo6 B (L ++ M ++ R)) (L.length + k) =
      isLocalMin (cvColorTo6 B (ctxL ++ M ++ ctxR)) (ctxL.length + k) := by
  intro k hk1 hk2
  let S := L ++ M ++ R
  let F := ctxL ++ M ++ ctxR
  have hSlen : S.length = L.length + M.length + R.length := by simp [S]; omega
  have hFlen : F.length = ctxL.length + M.length + ctxR.length := by simp [F]; omega
  have hwin : ∀ j : Nat, j ≤ M.length →
      (L = [] → 1 ≤ j → j < M.length → True) →
      (j < M.length ∨ (j = M.length ∧ 0 < R.length)) →
      (cvColorTo6 B S).getD (L.length + j) 0 = (cvColorTo6 B F).getD (ctxL.length + j) 0 := by
    intro j hj _ hj_ok
    rcases hctxR with ⟨hRle, hRctx⟩ | ⟨hRgt, hRctx⟩
    · -- Case 1: ctxR = R (both S and F reach the EXACT right end!)
      have hS_eq : S = L ++ (M ++ R) := by simp [S, List.append_assoc]
      have hF_eq : F = ctxL ++ (M ++ R) := by simp [F, hRctx, List.append_assoc]
      have hMR : 2 ≤ (M ++ R).length := by simp; omega
      unfold cvColorTo6
      rw [hS_eq, hF_eq, cvIter_suffix_getD (cvRounds B) L (M ++ R) hMR j,
          cvIter_suffix_getD (cvRounds B) ctxL (M ++ R) hMR j]
    · -- Case 2: R.length > cvRounds B + 1 and ctxR = R.take (cvRounds B + 1)
      have hctxRlen : ctxR.length = cvRounds B + 1 := by rw [hRctx, List.length_take]; omega
      unfold cvColorTo6
      apply cvIter_local (cvRounds B) S F (L.length + j) (ctxL.length + j) (by omega) (by omega)
      intro d hd
      by_cases hdm : j + d < M.length
      · have h1 : S.getD (L.length + j + d) 0 = M.getD (j + d) 0 := by
          rw [Nat.add_assoc]; simp only [S, List.getD]
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (Nat.le_add_right L.length (j + d)),
              show L.length + (j + d) - L.length = j + d by omega]
        have h2 : F.getD (ctxL.length + j + d) 0 = M.getD (j + d) 0 := by
          rw [Nat.add_assoc]; simp only [F, List.getD]
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (Nat.le_add_right ctxL.length (j + d)),
              show ctxL.length + (j + d) - ctxL.length = j + d by omega]
        rw [h1, h2]
      · have h1 : S.getD (L.length + j + d) 0 = R.getD (j + d - M.length) 0 := by
          simp only [S, List.getD]
          rw [List.getElem?_append_right (by simp; omega)]
          have hsub : L.length + j + d - (L ++ M).length = j + d - M.length := by simp; omega
          rw [hsub]
        have h2 : F.getD (ctxL.length + j + d) 0 = ctxR.getD (j + d - M.length) 0 := by
          simp only [F, List.getD]
          rw [List.getElem?_append_right (by simp; omega)]
          have hsub : ctxL.length + j + d - (ctxL ++ M).length = j + d - M.length := by simp; omega
          rw [hsub]
        have h3 : ctxR.getD (j + d - M.length) 0 = R.getD (j + d - M.length) 0 := by
          rw [hRctx]; simp only [List.getD]
          rw [List.getElem?_take_of_lt (by omega)]
        rw [h1, h2, h3]
  have hprev : (cvColorTo6 B S).getD (L.length + k - 1) 0 = (cvColorTo6 B F).getD (ctxL.length + k - 1) 0 := by
    rw [show L.length + k - 1 = L.length + (k - 1) by omega,
        show ctxL.length + k - 1 = ctxL.length + (k - 1) by omega]
    exact hwin (k - 1) (by omega) (fun _ _ _ => trivial) (Or.inl (by omega))
  have hcur : (cvColorTo6 B S).getD (L.length + k) 0 = (cvColorTo6 B F).getD (ctxL.length + k) 0 :=
    hwin k (by omega) (fun _ _ _ => trivial) (Or.inl (by omega))
  have hnext : (cvColorTo6 B S).getD (L.length + k + 1) 0 = (cvColorTo6 B F).getD (ctxL.length + k + 1) 0 := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hwin (k + 1) (by omega) (fun _ _ _ => trivial) (Or.inl (by omega))
  change isLocalMin (cvColorTo6 B S) (L.length + k) = isLocalMin (cvColorTo6 B F) (ctxL.length + k)
  unfold isLocalMin
  have h1a : 1 ≤ L.length + k := by omega
  have h1b : L.length + k + 1 < (cvColorTo6 B S).length := by rw [cvColorTo6_length]; omega
  have h2a : 1 ≤ ctxL.length + k := by omega
  have h2b : ctxL.length + k + 1 < (cvColorTo6 B F).length := by rw [cvColorTo6_length]; omega
  simp only [h1a, h1b, h2a, h2b, true_and, hprev, hcur, hnext]

/-- **Exact Window-Stitching Theorem (`theorem_localMinBlocksWindow_stitch` — ZERO `Classical.choice`!)**:
    Suppose `S = L ++ M ++ R` (`2 ≤ M.length`) satisfies:
    1. If `L ≠ []`: `2 ≤ L.length` and `isLocalMin (cvColorTo6 B S) L.length = true`
       (so `L.length` is a true interior cut of `S`!), and `ctxL = [L.last]`; else `ctxL = []`.
    2. If `R ≠ []`: `2 ≤ R.length` and `isLocalMin (cvColorTo6 B S) (L.length + M.length) = true`
       (so `L.length + M.length` is a true interior cut of `S`!), and `ctxR = R.take (cvRounds B + 1)`; else `ctxR = []`.
    3. If `L ≠ [] ∨ R ≠ []`, then `13 ≤ S.length` (so `S` uses `rawLocalMinCuts`, never the length-12 tie-break!).
    Then `sliceBlocks S (localMinBlocks (cvColorTo6 B S))` equals the EXACT concatenation of:
    - prefix blocks of `S` on `[0 .. L.length]` (empty if `L = []`),
    - `localMinBlocksWindow B ctxL M ctxR (L != []) (R != [])`,
    - suffix blocks of `S` on `[L.length + M.length .. S.length]` (empty if `R = []`)! -/
theorem theorem_localMinBlocksWindow_stitch (B : Nat) (L M R ctxL ctxR : List Nat)
    (hM : 2 ≤ M.length)
    (hL_ok : (L = [] ∧ ctxL = []) ∨
             (2 ≤ L.length ∧ isLocalMin (cvColorTo6 B (L ++ M ++ R)) L.length = true ∧
              ctxL = [L.getD (L.length - 1) 0]))
    (hR_ok : (R = [] ∧ ctxR = []) ∨
             (2 ≤ R.length ∧ isLocalMin (cvColorTo6 B (L ++ M ++ R)) (L.length + M.length) = true ∧
              ((R.length ≤ cvRounds B + 1 ∧ ctxR = R) ∨
               (cvRounds B + 1 < R.length ∧ ctxR = R.take (cvRounds B + 1)))))
    (h13 : (L ≠ [] ∨ R ≠ []) → 13 ≤ (L ++ M ++ R).length) :
    let S := L ++ M ++ R
    let cS := cvColorTo6 B S
    let prefBlks := if L = [] then [] else
      sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length]))
    let midBlks := localMinBlocksWindow B ctxL M ctxR (!L.isEmpty) (!R.isEmpty)
    let suffBlks := if R = [] then [] else
      sliceBlocks S (cutsToBlocks ((L.length + M.length) ::
        filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length]))
    sliceBlocks S (localMinBlocks cS) = prefBlks ++ midBlks ++ suffBlks := by
  let S := L ++ M ++ R
  let cS := cvColorTo6 B S
  have hcSlen : cS.length = S.length := cvColorTo6_length B S
  have hSlen : S.length = L.length + M.length + R.length := by simp [S]; omega
  -- Case 1: Both L and R are empty -> direct reduction to `localMinBlocksWindow_nil_ctx`!
  rcases hL_ok with ⟨rfl, rfl⟩ | ⟨hL2, hLcut, hctxL_eq⟩
  · rcases hR_ok with ⟨rfl, rfl⟩ | ⟨hR2, hRcut, hctxR_ok⟩
    · simp only [List.nil_append, List.append_nil, List.isEmpty_nil, Bool.not_true,
        ite_true, localMinBlocksWindow_nil_ctx]
    · -- L = [], R ≠ []
      simp only [List.length_nil, Nat.zero_add] at hSlen
      have hRne : R ≠ [] := by intro h; rw [h] at hR2; simp at hR2
      have hRisEmp : (!R.isEmpty) = true := by cases R with | nil => exact False.elim (hRne rfl) | cons _ _ => rfl
      have hS13 : 13 ≤ S.length := h13 (Or.inr hRne)
      have hraw : localMinCuts cS = rawLocalMinCuts cS := by
        unfold localMinCuts; rw [if_neg (by omega)]
      have hMnot : isLocalMin cS (M.length - 1) = false := by
        have h := localMin_not_adjacent cS (M.length - 1)
        by_cases h1 : isLocalMin cS (M.length - 1) = true
        · have hf := h h1
          rw [show M.length - 1 + 1 = M.length by omega] at hf
          simp only [List.length_nil, Nat.zero_add] at hRcut
          rw [hf] at hRcut; cases hRcut
        · cases hm : isLocalMin cS (M.length - 1) with
          | false => rfl
          | true => exact False.elim (h1 hm)
      have hwin_eq := isLocalMin_window_eq B [] M R [] ctxR (Or.inl ⟨rfl, rfl⟩) hctxR_ok hM
      -- Split interiorLocalMinCuts cS at M.length!
      have hInt : interiorLocalMinCuts cS =
          (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) 2 (M.length - 3)) ++
          [M.length] ++ filterRangeAux (isLocalMin cS) (M.length + 1) (R.length - 2) := by
        unfold interiorLocalMinCuts
        rw [if_neg (by omega), hcSlen]
        have hMcut : isLocalMin cS M.length = true := by simpa using hRcut
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, List.nil_append]
          -- M.length ∈ {2, 3}
          by_cases hM2 : M.length = 2
          · rw [hM2]
            have hsum : S.length - 3 = 1 + (R.length - 2) := by omega
            rw [hsum, filterRangeAux_add]
            have h1 : filterRangeAux (isLocalMin cS) 2 1 = [2] := by
              unfold filterRangeAux; rw [if_pos (by rw [← hM2]; exact hMcut)]; rfl
            rw [h1]
          · have hM3 : M.length = 3 := by omega
            rw [hM3]
            have hsum : S.length - 3 = 1 + (1 + (R.length - 2)) := by omega
            rw [hsum, filterRangeAux_add, filterRangeAux_add]
            have h0 : filterRangeAux (isLocalMin cS) 2 1 = [] := by
              unfold filterRangeAux
              have hf : isLocalMin cS 2 = false := by rw [show 2 = M.length - 1 by omega]; exact hMnot
              rw [if_neg (by rw [hf]; decide)]; rfl
            have h1 : filterRangeAux (isLocalMin cS) 3 1 = [3] := by
              unfold filterRangeAux; rw [if_pos (by rw [← hM3]; exact hMcut)]; rfl
            rw [h0, h1, List.nil_append]
        · rw [if_neg hM4]
          have hsum : S.length - 3 = (M.length - 3) + 1 + 1 + (R.length - 2) := by omega
          rw [hsum, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add]
          have e1 : 2 + (M.length - 3) = M.length - 1 := by omega
          have e2 : 2 + (M.length - 3 + 1) = M.length := by omega
          have e3 : 2 + (M.length - 3 + 1 + 1) = M.length + 1 := by omega
          rw [e1, e2, e3]
          have h0 : filterRangeAux (isLocalMin cS) (M.length - 1) 1 = [] := by
            unfold filterRangeAux; rw [if_neg (by rw [hMnot]; decide)]; rfl
          have h1 : filterRangeAux (isLocalMin cS) M.length 1 = [M.length] := by
            unfold filterRangeAux; rw [if_pos hMcut]; rfl
          rw [h0, h1, List.append_nil]
      have hMidFilt : (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) 2 (M.length - 3)) =
          (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B ([] ++ M ++ ctxR))) 2 (M.length - 3)) := by
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, if_pos hM4]
        · rw [if_neg hM4, if_neg hM4]
          apply filterRangeAux_congr
          intro j hj
          have := hwin_eq (2 + j) (by omega) (by omega)
          simpa using this
      -- Now match sliceBlocks!
      have hBlks : localMinBlocks cS =
          cutsToBlocks (0 :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (M ++ ctxR))) 2 (M.length - 3)) ++ [M.length]) ++
          cutsToBlocks (M.length :: filterRangeAux (isLocalMin cS) (M.length + 1) (R.length - 2) ++ [S.length]) := by
        unfold localMinBlocks; rw [hraw]; unfold rawLocalMinCuts; rw [hcSlen, hInt, hMidFilt]
        simp only [List.nil_append, List.cons_append, List.append_assoc]
        have h := cutsToBlocks_append_right
          (0 :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (M ++ ctxR))) 2 (M.length - 3)))
          M.length (filterRangeAux (isLocalMin cS) (M.length + 1) (R.length - 2) ++ [S.length])
        simpa [List.cons_append, List.append_assoc] using h
      have hSlicePref : sliceBlocks S (cutsToBlocks (0 :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (M ++ ctxR))) 2 (M.length - 3)) ++ [M.length])) =
          localMinBlocksWindow B [] M ctxR false true := by
        unfold localMinBlocksWindow
        simp only [List.nil_append, List.length_nil, Nat.zero_add, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        -- Slices of S = M ++ R and M ++ ctxR agree on every block inside [0 .. M.length]!
        have hbnd : ∀ p ∈ cutsToBlocks (0 :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (M ++ ctxR))) 2 (M.length - 3)) ++ [M.length]),
            p.1 ≤ p.2 ∧ p.2 ≤ M.length := by
          intro ⟨a, b⟩ hm
          rcases mem_cutsToBlocks_cons_append 0 _ M.length a b hm with
            ⟨_, rfl, rfl⟩ | ⟨h0, t0, hl, rfl, rfl⟩ | hmid | ⟨init, last, hl, rfl, rfl⟩
          · exact ⟨by omega, Nat.le_refl _⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases hl
            · rw [if_neg hM4] at hl
              have hf := filterRangeAux_first_minimal _ 2 (M.length - 3) b t0 hl
              have hf1 := hf.1; have hf2 := hf.2.1; clear hf; exact ⟨by omega, by omega⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hmid; simp [cutsToBlocks] at hmid
            · rw [if_neg hM4] at hmid
              have ha := filterRangeAux_adj_spec _ 2 (M.length - 3) a b hmid
              have ha1 := ha.1; have ha2 := ha.2.1; have ha3 := ha.2.2.1; clear ha; exact ⟨by omega, by omega⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases init <;> cases hl
            · rw [if_neg hM4] at hl
              have hl' := filterRangeAux_last_maximal _ 2 (M.length - 3) a init hl
              have hl1 := hl'.1; have hl2 := hl'.2.1; clear hl'; exact ⟨by omega, by omega⟩
        have hslice_eq : ∀ bs : List (Nat × Nat), (∀ p ∈ bs, p.1 ≤ p.2 ∧ p.2 ≤ M.length) →
            sliceBlocks (M ++ R) bs = sliceBlocks (M ++ ctxR) bs := by
          intro bs hbs
          induction bs with
          | nil => rfl
          | cons p tl ih =>
            rcases p with ⟨a, b⟩
            have hp := hbs (a, b) List.mem_cons_self
            simp only [sliceBlocks, List.map_cons, List.cons.injEq]
            refine ⟨?_, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))⟩
            rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
                List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
        simpa [S] using hslice_eq _ hbnd
      change sliceBlocks S (localMinBlocks cS) =
        (if ([] : List Nat) = [] then [] else _) ++ localMinBlocksWindow B [] M ctxR (!([] : List Nat).isEmpty) (!R.isEmpty) ++
        (if R = [] then [] else sliceBlocks S (cutsToBlocks (([].length + M.length) :: filterRangeAux (isLocalMin cS) ([].length + M.length + 1) (R.length - 2) ++ [S.length])))
      simp only [List.isEmpty_nil, Bool.not_true, hRisEmp, ite_true, if_neg hRne, List.nil_append,
        List.length_nil, Nat.zero_add]
      rw [hBlks, sliceBlocks_append, hSlicePref]
  · -- L ≠ []
    have hLne : L ≠ [] := by intro h; rw [h] at hL2; simp at hL2
    have hLisEmp : (!L.isEmpty) = true := by cases L with | nil => exact False.elim (hLne rfl) | cons _ _ => rfl
    have hS13 : 13 ≤ S.length := h13 (Or.inl hLne)
    have hraw : localMinCuts cS = rawLocalMinCuts cS := by
      unfold localMinCuts; rw [if_neg (by omega)]
    have hLnot_next : isLocalMin cS (L.length + 1) = false := localMin_not_adjacent cS L.length hLcut
    rcases hR_ok with ⟨rfl, rfl⟩ | ⟨hR2, hRcut, hctxR_ok⟩
    · -- L ≠ [], R = []
      simp only [List.length_nil, Nat.add_zero] at hSlen
      have hwin_eq := isLocalMin_window_eq B L M [] ctxL []
        (Or.inr ⟨by omega, hctxL_eq⟩) (Or.inl ⟨Nat.zero_le _, rfl⟩) hM
      have hInt : interiorLocalMinCuts cS =
          filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length] ++
          (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) (L.length + 2) (M.length - 3)) := by
        unfold interiorLocalMinCuts
        rw [if_neg (by omega), hcSlen]
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, List.append_nil]
          by_cases hM2 : M.length = 2
          · have hsum : S.length - 3 = (L.length - 2) + 1 := by omega
            rw [hsum, filterRangeAux_add, show 2 + (L.length - 2) = L.length by omega]
            have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
              unfold filterRangeAux; rw [if_pos hLcut]; rfl
            rw [h1]
          · have hM3 : M.length = 3 := by omega
            have hsum : S.length - 3 = (L.length - 2) + 1 + 1 := by omega
            rw [hsum, filterRangeAux_add, filterRangeAux_add,
                show 2 + (L.length - 2) = L.length by omega,
                show 2 + (L.length - 2 + 1) = L.length + 1 by omega]
            have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
              unfold filterRangeAux; rw [if_pos hLcut]; rfl
            have h0 : filterRangeAux (isLocalMin cS) (L.length + 1) 1 = [] := by
              unfold filterRangeAux; rw [if_neg (by rw [hLnot_next]; decide)]; rfl
            rw [h1, h0, List.append_nil]
        · rw [if_neg hM4]
          have hsum : S.length - 3 = (L.length - 2) + 1 + 1 + (M.length - 3) := by omega
          rw [hsum, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add,
              show 2 + (L.length - 2) = L.length by omega,
              show 2 + (L.length - 2 + 1) = L.length + 1 by omega,
              show 2 + (L.length - 2 + 1 + 1) = L.length + 2 by omega]
          have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
            unfold filterRangeAux; rw [if_pos hLcut]; rfl
          have h0 : filterRangeAux (isLocalMin cS) (L.length + 1) 1 = [] := by
            unfold filterRangeAux; rw [if_neg (by rw [hLnot_next]; decide)]; rfl
          rw [h1, h0, List.append_nil]
      have hctxLlen : ctxL.length = 1 := by rw [hctxL_eq]; rfl
      have hMidShift : (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) (L.length + 2) (M.length - 3)) =
          (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)).map
            (fun t => t + (L.length - ctxL.length)) := by
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, if_pos hM4]; rfl
        · rw [if_neg hM4, if_neg hM4]
          have hsh := filterRangeAux_congr_shift (isLocalMin cS) (isLocalMin (cvColorTo6 B (ctxL ++ M ++ [])))
            (L.length + 2) (ctxL.length + 2) (M.length - 3) (fun j hj => by
              have hw := hwin_eq (2 + j) (by omega) (by omega)
              rw [show L.length + 2 + j = L.length + (2 + j) by omega,
                  show ctxL.length + 2 + j = ctxL.length + (2 + j) by omega]
              exact hw)
          rw [hsh]
          have hmap : ∀ l : List Nat, (∀ t ∈ l, ctxL.length + 2 ≤ t) →
              l.map (fun t => t + (L.length + 2) - (ctxL.length + 2)) = l.map (fun t => t + (L.length - ctxL.length)) := by
            intro l hl; induction l with
            | nil => rfl
            | cons a tl ihl =>
              simp only [List.map_cons, List.cons.injEq]
              have := hl a List.mem_cons_self
              exact ⟨by omega, ihl (fun t ht => hl t (List.mem_cons_of_mem _ ht))⟩
          exact hmap _ (fun t ht => ((filterRangeAux_mem_iff _ _ _ t).mp ht).1)
      have hBlks : localMinBlocks cS =
          cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length]) ++
          (cutsToBlocks (ctxL.length :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)) ++ [ctxL.length + M.length])).map
            (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2)) := by
        unfold localMinBlocks; rw [hraw]; unfold rawLocalMinCuts; rw [hcSlen, hInt, hMidShift]
        have h := cutsToBlocks_append_right (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2)) L.length
          ((if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)).map
            (fun t => t + (L.length - ctxL.length)) ++ [S.length])
        have heq1 : 0 :: (filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length] ++
            (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)).map
              (fun t => t + (L.length - ctxL.length))) ++ [S.length] =
            (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2)) ++ [L.length] ++
            ((if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)).map
              (fun t => t + (L.length - ctxL.length)) ++ [S.length]) := by
          simp [List.append_assoc]
        rw [heq1, h]
        congr 1
        have hmap_add : L.length :: ((if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)).map
              (fun t => t + (L.length - ctxL.length)) ++ [S.length]) =
            (ctxL.length :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)) ++ [ctxL.length + M.length]).map
              (fun t => (L.length - ctxL.length) + t) := by
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil]
          congr 1
          · omega
          · congr 1
            · apply List.map_congr_left; intro t _; omega
            · simp only [List.cons.injEq, and_true]; omega
        rw [hmap_add, cutsToBlocks_map_add]
      have hSliceMid : sliceBlocks S
          ((cutsToBlocks (ctxL.length :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)) ++ [ctxL.length + M.length])).map
            (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2))) =
          localMinBlocksWindow B ctxL M [] true false := by
        unfold localMinBlocksWindow
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        have hbnd : ∀ p ∈ cutsToBlocks (ctxL.length :: (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ []))) (ctxL.length + 2) (M.length - 3)) ++ [ctxL.length + M.length]),
            ctxL.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ctxL.length + M.length := by
          intro ⟨a, b⟩ hm
          rcases mem_cutsToBlocks_cons_append ctxL.length _ (ctxL.length + M.length) a b hm with
            ⟨_, rfl, rfl⟩ | ⟨h0, t0, hl, rfl, rfl⟩ | hmid | ⟨init, last, hl, rfl, rfl⟩
          · exact ⟨Nat.le_refl _, by omega, Nat.le_refl _⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases hl
            · rw [if_neg hM4] at hl
              have hf := filterRangeAux_first_minimal _ (ctxL.length + 2) (M.length - 3) b t0 hl
              have hf1 := hf.1; have hf2 := hf.2.1; clear hf; exact ⟨by omega, by omega, by omega⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hmid; simp [cutsToBlocks] at hmid
            · rw [if_neg hM4] at hmid
              have ha := filterRangeAux_adj_spec _ (ctxL.length + 2) (M.length - 3) a b hmid
              have ha1 := ha.1; have ha2 := ha.2.1; have ha3 := ha.2.2.1; clear ha; exact ⟨by omega, by omega, by omega⟩
          · by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases init <;> cases hl
            · rw [if_neg hM4] at hl
              have hl' := filterRangeAux_last_maximal _ (ctxL.length + 2) (M.length - 3) a init hl
              have hl1 := hl'.1; have hl2 := hl'.2.1; clear hl'; exact ⟨by omega, by omega, by omega⟩
        have hslice_eq : ∀ bs : List (Nat × Nat), (∀ p ∈ bs, ctxL.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ctxL.length + M.length) →
            sliceBlocks (L ++ M ++ []) (bs.map (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2))) =
            sliceBlocks (ctxL ++ M ++ []) bs := by
          intro bs hbs
          induction bs with
          | nil => rfl
          | cons p tl ih =>
            rcases p with ⟨a, b⟩
            have hp := hbs (a, b) List.mem_cons_self
            simp only [sliceBlocks, List.map_cons, List.cons.injEq]
            refine ⟨?_, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))⟩
            have h1 : (L.length - ctxL.length) + a = L.length + (a - ctxL.length) := by omega
            have h2 : (L.length - ctxL.length) + b - ((L.length - ctxL.length) + a) = b - a := by omega
            have h3 : a = ctxL.length + (a - ctxL.length) := by omega
            simp only [List.append_nil]
            rw [h2, h1, list_drop_append_add L M (a - ctxL.length)]
            conv => rhs; arg 2; rw [h3, list_drop_append_add ctxL M (a - ctxL.length)]
        exact hslice_eq _ hbnd
      change sliceBlocks S (localMinBlocks cS) =
        (if L = [] then [] else sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length]))) ++
        localMinBlocksWindow B ctxL M [] (!L.isEmpty) (!([] : List Nat).isEmpty) ++
        (if ([] : List Nat) = [] then [] else _)
      simp only [hLisEmp, List.isEmpty_nil, Bool.not_true, if_neg hLne, ite_true, List.append_nil]
      rw [hBlks, sliceBlocks_append, hSliceMid]
    · -- L ≠ [], R ≠ []
      have hRne : R ≠ [] := by intro h; rw [h] at hR2; simp at hR2
      have hRisEmp : (!R.isEmpty) = true := by cases R with | nil => exact False.elim (hRne rfl) | cons _ _ => rfl
      have hRnot_prev : isLocalMin cS (L.length + M.length - 1) = false := by
        by_cases h1 : isLocalMin cS (L.length + M.length - 1) = true
        · have hf := localMin_not_adjacent cS (L.length + M.length - 1) h1
          rw [show L.length + M.length - 1 + 1 = L.length + M.length by omega] at hf
          rw [hf] at hRcut; cases hRcut
        · cases hm : isLocalMin cS (L.length + M.length - 1) with
          | false => rfl
          | true => exact False.elim (h1 hm)
      have hwin_eq := isLocalMin_window_eq B L M R ctxL ctxR
        (Or.inr ⟨by omega, hctxL_eq⟩) hctxR_ok hM
      have hInt : interiorLocalMinCuts cS =
          filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length] ++
          (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) (L.length + 2) (M.length - 3)) ++
          [L.length + M.length] ++
          filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) := by
        unfold interiorLocalMinCuts
        rw [if_neg (by omega), hcSlen]
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, List.append_nil]
          by_cases hM2 : M.length = 2
          · have hsum : S.length - 3 = (L.length - 2) + 1 + 1 + 1 + (R.length - 2) := by omega
            rw [hsum, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add,
                show 2 + (L.length - 2) = L.length by omega,
                show 2 + (L.length - 2 + 1) = L.length + 1 by omega,
                show 2 + (L.length - 2 + 1 + 1) = L.length + M.length by omega,
                show 2 + (L.length - 2 + 1 + 1 + 1) = L.length + M.length + 1 by omega]
            have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
              unfold filterRangeAux; rw [if_pos hLcut]; rfl
            have h0 : filterRangeAux (isLocalMin cS) (L.length + 1) 1 = [] := by
              unfold filterRangeAux; rw [if_neg (by rw [hLnot_next]; decide)]; rfl
            have h2 : filterRangeAux (isLocalMin cS) (L.length + M.length) 1 = [L.length + M.length] := by
              unfold filterRangeAux; rw [if_pos hRcut]; rfl
            rw [h1, h0, h2, List.append_nil]
          · have hM3 : M.length = 3 := by omega
            have hsum : S.length - 3 = (L.length - 2) + 1 + 1 + 1 + 1 + (R.length - 2) := by omega
            rw [hsum, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add,
                show 2 + (L.length - 2) = L.length by omega,
                show 2 + (L.length - 2 + 1) = L.length + 1 by omega,
                show 2 + (L.length - 2 + 1 + 1) = L.length + M.length - 1 by omega,
                show 2 + (L.length - 2 + 1 + 1 + 1) = L.length + M.length by omega,
                show 2 + (L.length - 2 + 1 + 1 + 1 + 1) = L.length + M.length + 1 by omega]
            have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
              unfold filterRangeAux; rw [if_pos hLcut]; rfl
            have h0a : filterRangeAux (isLocalMin cS) (L.length + 1) 1 = [] := by
              unfold filterRangeAux; rw [if_neg (by rw [hLnot_next]; decide)]; rfl
            have h0b : filterRangeAux (isLocalMin cS) (L.length + M.length - 1) 1 = [] := by
              unfold filterRangeAux; rw [if_neg (by rw [hRnot_prev]; decide)]; rfl
            have h2 : filterRangeAux (isLocalMin cS) (L.length + M.length) 1 = [L.length + M.length] := by
              unfold filterRangeAux; rw [if_pos hRcut]; rfl
            rw [h1, h0a, h0b, h2, List.append_nil, List.append_nil]
        · rw [if_neg hM4]
          have hsum : S.length - 3 = (L.length - 2) + 1 + 1 + (M.length - 3) + 1 + 1 + (R.length - 2) := by omega
          rw [hsum, filterRangeAux_add, filterRangeAux_add, filterRangeAux_add,
              filterRangeAux_add, filterRangeAux_add, filterRangeAux_add,
              show 2 + (L.length - 2) = L.length by omega,
              show 2 + (L.length - 2 + 1) = L.length + 1 by omega,
              show 2 + (L.length - 2 + 1 + 1) = L.length + 2 by omega,
              show 2 + (L.length - 2 + 1 + 1 + (M.length - 3)) = L.length + M.length - 1 by omega,
              show 2 + (L.length - 2 + 1 + 1 + (M.length - 3) + 1) = L.length + M.length by omega,
              show 2 + (L.length - 2 + 1 + 1 + (M.length - 3) + 1 + 1) = L.length + M.length + 1 by omega]
          have h1 : filterRangeAux (isLocalMin cS) L.length 1 = [L.length] := by
            unfold filterRangeAux; rw [if_pos hLcut]; rfl
          have h0a : filterRangeAux (isLocalMin cS) (L.length + 1) 1 = [] := by
            unfold filterRangeAux; rw [if_neg (by rw [hLnot_next]; decide)]; rfl
          have h0b : filterRangeAux (isLocalMin cS) (L.length + M.length - 1) 1 = [] := by
            unfold filterRangeAux; rw [if_neg (by rw [hRnot_prev]; decide)]; rfl
          have h2 : filterRangeAux (isLocalMin cS) (L.length + M.length) 1 = [L.length + M.length] := by
            unfold filterRangeAux; rw [if_pos hRcut]; rfl
          rw [h1, h0a, h0b, h2, List.append_nil, List.append_nil]
      have hctxLlen : ctxL.length = 1 := by rw [hctxL_eq]; rfl
      have hMidShift : (if M.length < 4 then [] else filterRangeAux (isLocalMin cS) (L.length + 2) (M.length - 3)) =
          (if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ ctxR))) (ctxL.length + 2) (M.length - 3)).map
            (fun t => t + (L.length - ctxL.length)) := by
        by_cases hM4 : M.length < 4
        · rw [if_pos hM4, if_pos hM4]; rfl
        · rw [if_neg hM4, if_neg hM4]
          have hsh := filterRangeAux_congr_shift (isLocalMin cS) (isLocalMin (cvColorTo6 B (ctxL ++ M ++ ctxR)))
            (L.length + 2) (ctxL.length + 2) (M.length - 3) (fun j hj => by
              have hw := hwin_eq (2 + j) (by omega) (by omega)
              rw [show L.length + 2 + j = L.length + (2 + j) by omega,
                  show ctxL.length + 2 + j = ctxL.length + (2 + j) by omega]
              exact hw)
          rw [hsh]
          have hmap : ∀ l : List Nat, (∀ t ∈ l, ctxL.length + 2 ≤ t) →
              l.map (fun t => t + (L.length + 2) - (ctxL.length + 2)) = l.map (fun t => t + (L.length - ctxL.length)) := by
            intro l hl; induction l with
            | nil => rfl
            | cons a tl ihl =>
              simp only [List.map_cons, List.cons.injEq]
              have := hl a List.mem_cons_self
              exact ⟨by omega, ihl (fun t ht => hl t (List.mem_cons_of_mem _ ht))⟩
          exact hmap _ (fun t ht => ((filterRangeAux_mem_iff _ _ _ t).mp ht).1)
      let M_filt := if M.length < 4 then [] else filterRangeAux (isLocalMin (cvColorTo6 B (ctxL ++ M ++ ctxR))) (ctxL.length + 2) (M.length - 3)
      have hBlks : localMinBlocks cS =
          cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length]) ++
          (cutsToBlocks (ctxL.length :: M_filt ++ [ctxL.length + M.length])).map
            (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2)) ++
          cutsToBlocks ((L.length + M.length) :: filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length]) := by
        unfold localMinBlocks; rw [hraw]; unfold rawLocalMinCuts; rw [hcSlen, hInt, hMidShift]
        have h1 := cutsToBlocks_append_right (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2)) L.length
          (M_filt.map (fun t => t + (L.length - ctxL.length)) ++ [L.length + M.length] ++
            filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length])
        have heq1 : 0 :: (filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length] ++
            M_filt.map (fun t => t + (L.length - ctxL.length)) ++ [L.length + M.length] ++
            filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2)) ++ [S.length] =
            (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2)) ++ [L.length] ++
            (M_filt.map (fun t => t + (L.length - ctxL.length)) ++ [L.length + M.length] ++
             filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length]) := by
          simp [List.append_assoc]
        rw [heq1, h1]
        have h2 := cutsToBlocks_append_right (L.length :: M_filt.map (fun t => t + (L.length - ctxL.length)))
          (L.length + M.length) (filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length])
        have heq2 : L.length :: (M_filt.map (fun t => t + (L.length - ctxL.length)) ++ [L.length + M.length] ++
            filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length]) =
            (L.length :: M_filt.map (fun t => t + (L.length - ctxL.length))) ++ [L.length + M.length] ++
            (filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length]) := by
          simp [List.append_assoc]
        rw [heq2, h2, ← List.append_assoc]
        congr 1; congr 1
        have hmap_add : (L.length :: M_filt.map (fun t => t + (L.length - ctxL.length))) ++ [L.length + M.length] =
            (ctxL.length :: M_filt ++ [ctxL.length + M.length]).map (fun t => (L.length - ctxL.length) + t) := by
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil]
          congr 1
          · omega
          · congr 1
            · apply List.map_congr_left; intro t _; omega
            · simp only [List.cons.injEq, and_true]; omega
        rw [hmap_add, cutsToBlocks_map_add]
      have hSliceMid : sliceBlocks S
          ((cutsToBlocks (ctxL.length :: M_filt ++ [ctxL.length + M.length])).map
            (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2))) =
          localMinBlocksWindow B ctxL M ctxR true true := by
        unfold localMinBlocksWindow
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        have hbnd : ∀ p ∈ cutsToBlocks (ctxL.length :: M_filt ++ [ctxL.length + M.length]),
            ctxL.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ctxL.length + M.length := by
          intro ⟨a, b⟩ hm
          rcases mem_cutsToBlocks_cons_append ctxL.length M_filt (ctxL.length + M.length) a b hm with
            ⟨_, rfl, rfl⟩ | ⟨h0, t0, hl, rfl, rfl⟩ | hmid | ⟨init, last, hl, rfl, rfl⟩
          · exact ⟨Nat.le_refl _, by omega, Nat.le_refl _⟩
          · unfold M_filt at hl
            by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases hl
            · rw [if_neg hM4] at hl
              have hf := filterRangeAux_first_minimal _ (ctxL.length + 2) (M.length - 3) b t0 hl
              have hf1 := hf.1; have hf2 := hf.2.1; clear hf; exact ⟨by omega, by omega, by omega⟩
          · unfold M_filt at hmid
            by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hmid; simp [cutsToBlocks] at hmid
            · rw [if_neg hM4] at hmid
              have ha := filterRangeAux_adj_spec _ (ctxL.length + 2) (M.length - 3) a b hmid
              have ha1 := ha.1; have ha2 := ha.2.1; have ha3 := ha.2.2.1; clear ha; exact ⟨by omega, by omega, by omega⟩
          · unfold M_filt at hl
            by_cases hM4 : M.length < 4
            · rw [if_pos hM4] at hl; cases init <;> cases hl
            · rw [if_neg hM4] at hl
              have hl' := filterRangeAux_last_maximal _ (ctxL.length + 2) (M.length - 3) a init hl
              have hl1 := hl'.1; have hl2 := hl'.2.1; clear hl'; exact ⟨by omega, by omega, by omega⟩
        have hslice_eq : ∀ bs : List (Nat × Nat), (∀ p ∈ bs, ctxL.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ctxL.length + M.length) →
            sliceBlocks (L ++ M ++ R) (bs.map (fun p => ((L.length - ctxL.length) + p.1, (L.length - ctxL.length) + p.2))) =
            sliceBlocks (ctxL ++ M ++ ctxR) bs := by
          intro bs hbs
          induction bs with
          | nil => rfl
          | cons p tl ih =>
            rcases p with ⟨a, b⟩
            have hp := hbs (a, b) List.mem_cons_self
            simp only [sliceBlocks, List.map_cons, List.cons.injEq]
            refine ⟨?_, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))⟩
            have h1 : (L.length - ctxL.length) + a = L.length + (a - ctxL.length) := by omega
            have h2 : (L.length - ctxL.length) + b - ((L.length - ctxL.length) + a) = b - a := by omega
            have h3 : a = ctxL.length + (a - ctxL.length) := by omega
            rw [h2, h1]
            have hd1 : ((L ++ M ++ R).drop (L.length + (a - ctxL.length))).take (b - a) =
                       (M.drop (a - ctxL.length)).take (b - a) := by
              rw [List.append_assoc, list_drop_append_add L (M ++ R) (a - ctxL.length),
                  List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
            have hd2 : ((ctxL ++ M ++ ctxR).drop a).take (b - a) =
                       (M.drop (a - ctxL.length)).take (b - a) := by
              conv => lhs; arg 2; rw [h3, List.append_assoc, list_drop_append_add ctxL (M ++ ctxR) (a - ctxL.length)]
              rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
            rw [hd1, hd2]
        exact hslice_eq _ hbnd
      change sliceBlocks S (localMinBlocks cS) =
        (if L = [] then [] else sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length]))) ++
        localMinBlocksWindow B ctxL M ctxR (!L.isEmpty) (!R.isEmpty) ++
        (if R = [] then [] else sliceBlocks S (cutsToBlocks ((L.length + M.length) :: filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length])))
      simp only [hLisEmp, hRisEmp, if_neg hLne, if_neg hRne]
      rw [hBlks, sliceBlocks_append, sliceBlocks_append, hSliceMid]

/-! ============================================================================
    SECTION 2A: Interned `DetLCStore`, Canonical Root Uniqueness & Height Bound,
                Exact RLE Helpers, Single-Stack Pop / Peek / Split
    ============================================================================ -/

def repeatList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, xs => xs ++ repeatList k xs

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

theorem repeatList_singleton {α : Type} (k : Nat) (x : α) :
    repeatList k [x] = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repeatList, List.replicate_succ, ih]

theorem repeatList_flatMap {α β : Type} (f : α → List β) (k : Nat) (xs : List α) :
    (repeatList k xs).flatMap f = repeatList k (xs.flatMap f) := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repeatList, List.flatMap_append, ih]

/-- Interned `DetLC` grammar DAG node (`sym` at level 0, `run` at odd levels, `blk` at even levels > 0). -/
inductive DetLCNode where
  | sym (a : Nat)
  | run (lvl : Nat) (child : Nat) (cnt : Nat) (len : Nat)
  | blk (lvl : Nat) (ch : List Nat) (len : Nat)
deriving DecidableEq

def DetLCNode.lvl : DetLCNode → Nat
  | .sym _ => 0
  | .run lvl _ _ _ => lvl
  | .blk lvl _ _ => lvl

def DetLCNode.len : DetLCNode → Nat
  | .sym _ => 1
  | .run _ _ _ len => len
  | .blk _ _ len => len

abbrev DetLCStore := List DetLCNode

def nodeLvl (st : DetLCStore) (id : Nat) : Nat :=
  match st[id]? with
  | none => 0
  | some nd => nd.lvl

def nodeLen (st : DetLCStore) (id : Nat) : Nat :=
  match st[id]? with
  | none => 0
  | some nd => nd.len

def runChild (st : DetLCStore) (id : Nat) : Nat :=
  match st[id]? with
  | some (.run _ c _ _) => c
  | _ => 0

def runCnt (st : DetLCStore) (id : Nat) : Nat :=
  match st[id]? with
  | some (.run _ _ cnt _) => cnt
  | _ => 0

def blkChildren (st : DetLCStore) (id : Nat) : List Nat :=
  match st[id]? with
  | some (.blk _ ch _) => ch
  | _ => []

def listSumLen (st : DetLCStore) : List Nat → Nat
  | [] => 0
  | c :: tl => nodeLen st c + listSumLen st tl

theorem listSumLen_append (st : DetLCStore) (a b : List Nat) :
    listSumLen st (a ++ b) = listSumLen st a + listSumLen st b := by
  induction a with
  | nil => simp [listSumLen]
  | cons x tl ih => simp only [List.cons_append, listSumLen, ih]; omega

/-- Structural well-formedness of an interned `DetLCStore`. -/
def StoreWF (st : DetLCStore) : Prop :=
  ∀ i (hi : i < st.length),
    match st[i]'hi with
    | .sym _ => True
    | .run lvl c cnt len =>
        c < i ∧ 1 ≤ cnt ∧ lvl % 2 = 1 ∧ lvl = nodeLvl st c + 1 ∧ len = cnt * nodeLen st c
    | .blk lvl ch len =>
        2 ≤ lvl ∧ lvl % 2 = 0 ∧ ch ≠ [] ∧
        (∀ c ∈ ch, c < i ∧ nodeLvl st c + 1 = lvl) ∧
        len = listSumLen st ch

/-- Global hash-free deduplication invariant: distinct store indices hold distinct nodes. -/
def StoreInterned (st : DetLCStore) : Prop :=
  ∀ i j (hi : i < st.length) (hj : j < st.length), st[i]'hi = st[j]'hj → i = j

/-- Append-only store extension predicate. -/
def StoreExtends (st1 st2 : DetLCStore) : Prop :=
  ∃ ext, st2 = st1 ++ ext

theorem storeExtends_refl (st : DetLCStore) : StoreExtends st st := ⟨[], by simp⟩

theorem storeExtends_trans {s1 s2 s3 : DetLCStore}
    (h1 : StoreExtends s1 s2) (h2 : StoreExtends s2 s3) : StoreExtends s1 s3 := by
  rcases h1 with ⟨e1, rfl⟩; rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by rw [List.append_assoc]⟩

theorem storeExtends_length_le {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) :
    s1.length ≤ s2.length := by
  rcases h with ⟨ext, rfl⟩; simp

theorem storeExtends_getElem? {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    s2[i]? = s1[i]? := by
  rcases h with ⟨ext, rfl⟩; exact List.getElem?_append_left hi

theorem storeExtends_nodeLvl {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    nodeLvl s2 i = nodeLvl s1 i := by
  unfold nodeLvl; rw [storeExtends_getElem? h hi]

theorem storeExtends_nodeLen {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    nodeLen s2 i = nodeLen s1 i := by
  unfold nodeLen; rw [storeExtends_getElem? h hi]

theorem storeExtends_runChild {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    runChild s2 i = runChild s1 i := by
  unfold runChild; rw [storeExtends_getElem? h hi]

theorem storeExtends_runCnt {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    runCnt s2 i = runCnt s1 i := by
  unfold runCnt; rw [storeExtends_getElem? h hi]

theorem storeExtends_blkChildren {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) {i : Nat} (hi : i < s1.length) :
    blkChildren s2 i = blkChildren s1 i := by
  unfold blkChildren; rw [storeExtends_getElem? h hi]

theorem storeExtends_listSumLen {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) (ch : List Nat)
    (hch : ∀ c ∈ ch, c < s1.length) : listSumLen s2 ch = listSumLen s1 ch := by
  induction ch with
  | nil => rfl
  | cons c tl ih =>
    simp only [listSumLen, storeExtends_nodeLen h (hch c List.mem_cons_self),
      ih (fun x hx => hch x (List.mem_cons_of_mem _ hx))]

/-- Valid node descriptor relative to current store `st`. -/
def ValidNewNode (st : DetLCStore) : DetLCNode → Prop
  | .sym _ => True
  | .run lvl c cnt len =>
      c < st.length ∧ 1 ≤ cnt ∧ lvl % 2 = 1 ∧ lvl = nodeLvl st c + 1 ∧ len = cnt * nodeLen st c
  | .blk lvl ch len =>
      2 ≤ lvl ∧ lvl % 2 = 0 ∧ ch ≠ [] ∧
      (∀ c ∈ ch, c < st.length ∧ nodeLvl st c + 1 = lvl) ∧
      len = listSumLen st ch

/-- Deterministic linear-scan interning (ZERO hashing, ZERO randomness!):
    returns `(newStore, id, work)` with `work = st.length + 1`. -/
def findNodeAux : List DetLCNode → DetLCNode → Nat → Option Nat
  | [], _, _ => none
  | hd :: tl, nd, idx => if hd = nd then some idx else findNodeAux tl nd (idx + 1)

private theorem findNodeAux_some : ∀ (xs : List DetLCNode) (nd : DetLCNode) (base i : Nat),
    findNodeAux xs nd base = some i →
      base ≤ i ∧ ∃ h : i - base < xs.length, xs[i - base]'h = nd := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
    intro nd base i h
    unfold findNodeAux at h
    by_cases heq : hd = nd
    · rw [if_pos heq] at h; cases h
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp [heq]
    · rw [if_neg heq] at h
      rcases ih nd (base + 1) i h with ⟨hle, hlt, hget⟩
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : i - base = (i - (base + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
      exact hget

private theorem findNodeAux_none : ∀ (xs : List DetLCNode) (nd : DetLCNode) (base : Nat),
    findNodeAux xs nd base = none → ∀ j (hj : j < xs.length), xs[j]'hj ≠ nd := by
  intro xs
  induction xs with
  | nil => intro _ _ _ j hj; exact False.elim (Nat.not_lt_zero _ hj)
  | cons hd tl ih =>
    intro nd base h j hj
    unfold findNodeAux at h
    by_cases heq : hd = nd
    · rw [if_pos heq] at h; cases h
    · rw [if_neg heq] at h
      cases j with
      | zero => exact heq
      | succ j' => exact ih nd (base + 1) h j' (Nat.lt_of_succ_lt_succ hj)

def intern (st : DetLCStore) (nd : DetLCNode) : DetLCStore × Nat × Nat :=
  match findNodeAux st nd 0 with
  | some idx => (st, idx, st.length + 1)
  | none => (st ++ [nd], st.length, st.length + 1)

theorem intern_spec (st : DetLCStore) (nd : DetLCNode)
    (hwf : StoreWF st) (hint : StoreInterned st) (hval : ValidNewNode st nd) :
    let res := intern st nd
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + 1 ∧
    res.2.1 < res.1.length ∧
    res.1[res.2.1]? = some nd ∧
    res.2.2 = st.length + 1 := by
  unfold intern
  cases hf : findNodeAux st nd 0 with
  | some idx =>
    dsimp only
    rcases findNodeAux_some st nd 0 idx hf with ⟨_, hlt, hget⟩
    simp only [Nat.sub_zero] at hlt hget
    refine ⟨hwf, hint, storeExtends_refl st, by omega, hlt, ?_, rfl⟩
    rw [List.getElem?_eq_getElem hlt, hget]
  | none =>
    have hnot := findNodeAux_none st nd 0 hf
    have hext : StoreExtends st (st ++ [nd]) := ⟨[nd], rfl⟩
    have hwf' : StoreWF (st ++ [nd]) := by
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases hlt : i < st.length
      · rw [List.getElem_append_left hlt]
        have ho := hwf i hlt
        cases hnd : st[i]'hlt with
        | sym _ => trivial
        | run lvl c cnt len =>
          rw [hnd] at ho
          refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_, ?_⟩
          · rw [storeExtends_nodeLvl hext (Nat.lt_trans ho.1 hlt)]; exact ho.2.2.2.1
          · rw [storeExtends_nodeLen hext (Nat.lt_trans ho.1 hlt)]; exact ho.2.2.2.2
        | blk lvl ch len =>
          rw [hnd] at ho
          refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_, ?_⟩
          · intro c hc
            have hco := ho.2.2.2.1 c hc
            exact ⟨hco.1, by rw [storeExtends_nodeLvl hext (Nat.lt_trans hco.1 hlt)]; exact hco.2⟩
          · rw [storeExtends_listSumLen hext ch (fun c hc => Nat.lt_trans (ho.2.2.2.1 c hc).1 hlt)]
            exact ho.2.2.2.2
      · have heq : i = st.length := by omega
        subst heq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        cases nd with
        | sym _ => trivial
        | run lvl c cnt len =>
          refine ⟨hval.1, hval.2.1, hval.2.2.1, ?_, ?_⟩
          · rw [storeExtends_nodeLvl hext hval.1]; exact hval.2.2.2.1
          · rw [storeExtends_nodeLen hext hval.1]; exact hval.2.2.2.2
        | blk lvl ch len =>
          refine ⟨hval.1, hval.2.1, hval.2.2.1, ?_, ?_⟩
          · intro c hc
            have hco := hval.2.2.2.1 c hc
            exact ⟨hco.1, by rw [storeExtends_nodeLvl hext hco.1]; exact hco.2⟩
          · rw [storeExtends_listSumLen hext ch (fun c hc => (hval.2.2.2.1 c hc).1)]
            exact hval.2.2.2.2
    have hint' : StoreInterned (st ++ [nd]) := by
      intro i j hi hj hij
      simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
      by_cases hi1 : i < st.length <;> by_cases hj1 : j < st.length
      · rw [List.getElem_append_left hi1, List.getElem_append_left hj1] at hij
        exact hint i j hi1 hj1 hij
      · have hj_eq : j = st.length := by omega
        subst hj_eq
        rw [List.getElem_append_left hi1] at hij
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hij
        exact False.elim (hnot i hi1 hij)
      · have hi_eq : i = st.length := by omega
        subst hi_eq
        rw [List.getElem_append_left hj1] at hij
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hij
        exact False.elim (hnot j hj1 hij.symm)
      · omega
    refine ⟨hwf', hint', hext, by simp, by simp, ?_, rfl⟩
    simp

def mkSym (st : DetLCStore) (a : Nat) : DetLCStore × Nat × Nat :=
  intern st (.sym a)

def mkRun (st : DetLCStore) (lvl child cnt : Nat) : DetLCStore × Nat × Nat :=
  intern st (.run lvl child cnt (cnt * nodeLen st child))

def mkBlk (st : DetLCStore) (lvl : Nat) (ch : List Nat) : DetLCStore × Nat × Nat :=
  intern st (.blk lvl ch (listSumLen st ch))

/-! ### Specification Functions: `nodeFlatten` & `nodeExpToLvl` (NEVER called at runtime!) -/

def nodeFlattenAux (st : DetLCStore) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, id =>
    match st[id]? with
    | some (.sym a) => [a]
    | some (.run _ c cnt _) => repeatList cnt (nodeFlattenAux st fuel c)
    | some (.blk _ ch _) => ch.flatMap (nodeFlattenAux st fuel)
    | none => []

def nodeFlatten (st : DetLCStore) (id : Nat) : List Nat :=
  nodeFlattenAux st (id + 1) id

def nodeExpToLvlAux (st : DetLCStore) (targetLvl : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, id =>
    match st[id]? with
    | none => []
    | some nd =>
      if nd.lvl ≤ targetLvl then [id]
      else match nd with
        | .sym _ => [id]
        | .run _ c cnt _ => repeatList cnt (nodeExpToLvlAux st targetLvl fuel c)
        | .blk _ ch _ => ch.flatMap (nodeExpToLvlAux st targetLvl fuel)

def nodeExpToLvl (st : DetLCStore) (targetLvl id : Nat) : List Nat :=
  nodeExpToLvlAux st targetLvl (id + 1) id

def expandOne (st : DetLCStore) (id : Nat) : List Nat :=
  match st[id]? with
  | some (.run _ c cnt _) => List.replicate cnt c
  | some (.blk _ ch _) => ch
  | _ => [id]

private theorem flatMap_congr {α β : Type} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem nodeFlattenAux_mono (st : DetLCStore) (hwf : StoreWF st) :
    ∀ f1 f2 id, id < st.length → id < f1 → id < f2 →
      nodeFlattenAux st f1 id = nodeFlattenAux st f2 id := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; omega
  | succ k1 ih =>
    intro f2 id hid h1 h2
    cases f2 with
    | zero => omega
    | succ k2 =>
      simp only [nodeFlattenAux, List.getElem?_eq_getElem hid]
      have hnd := hwf id hid
      cases hget : st[id]'hid with
      | sym a => rfl
      | run lvl c cnt len =>
        dsimp only; rw [hget] at hnd
        rw [ih k2 c (Nat.lt_trans hnd.1 hid) (by omega) (by omega)]
      | blk lvl ch len =>
        dsimp only; rw [hget] at hnd
        exact flatMap_congr fun c hc => by
          have hco := hnd.2.2.2.1 c hc
          exact ih k2 c (Nat.lt_trans hco.1 hid) (by omega) (by omega)

theorem nodeFlattenAux_extends (s1 s2 : DetLCStore) (hwf : StoreWF s1) (hext : StoreExtends s1 s2) :
    ∀ fuel id, id < s1.length → id < fuel →
      nodeFlattenAux s2 fuel id = nodeFlattenAux s1 fuel id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro id hid hf
    simp only [nodeFlattenAux, storeExtends_getElem? hext hid, List.getElem?_eq_getElem hid]
    have hnd := hwf id hid
    cases hget : s1[id]'hid with
    | sym a => rfl
    | run lvl c cnt len =>
      dsimp only; rw [hget] at hnd
      rw [ih c (Nat.lt_trans hnd.1 hid) (by omega)]
    | blk lvl ch len =>
      dsimp only; rw [hget] at hnd
      exact flatMap_congr fun c hc => by
        have hco := hnd.2.2.2.1 c hc
        exact ih c (Nat.lt_trans hco.1 hid) (by omega)

theorem nodeFlatten_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {id : Nat} (hid : id < s1.length) : nodeFlatten s2 id = nodeFlatten s1 id :=
  nodeFlattenAux_extends s1 s2 hwf hext (id + 1) id hid (Nat.lt_succ_self id)

theorem nodeFlatten_sym {st : DetLCStore} {id a : Nat} (h : st[id]? = some (.sym a)) :
    nodeFlatten st id = [a] := by
  simp [nodeFlatten, nodeFlattenAux, h]

theorem nodeFlatten_run {st : DetLCStore} (hwf : StoreWF st) {id lvl c cnt len : Nat}
    (hid : id < st.length) (h : st[id]? = some (.run lvl c cnt len)) :
    nodeFlatten st id = repeatList cnt (nodeFlatten st c) := by
  have hnd := hwf id hid
  rw [List.getElem?_eq_getElem hid] at h
  have hget : st[id]'hid = .run lvl c cnt len := Option.some.inj h
  rw [hget] at hnd
  unfold nodeFlatten
  conv => lhs; unfold nodeFlattenAux
  rw [List.getElem?_eq_getElem hid, hget]
  dsimp only
  congr 1
  exact nodeFlattenAux_mono st hwf id (c + 1) c (Nat.lt_trans hnd.1 hid) hnd.1 (Nat.lt_succ_self c)

theorem nodeFlatten_blk {st : DetLCStore} (hwf : StoreWF st) {id lvl len : Nat} {ch : List Nat}
    (hid : id < st.length) (h : st[id]? = some (.blk lvl ch len)) :
    nodeFlatten st id = ch.flatMap (nodeFlatten st) := by
  have hnd := hwf id hid
  rw [List.getElem?_eq_getElem hid] at h
  have hget : st[id]'hid = .blk lvl ch len := Option.some.inj h
  rw [hget] at hnd
  unfold nodeFlatten
  conv => lhs; unfold nodeFlattenAux
  rw [List.getElem?_eq_getElem hid, hget]
  dsimp only
  exact flatMap_congr fun c hc => by
    have hco := hnd.2.2.2.1 c hc
    exact nodeFlattenAux_mono st hwf id (c + 1) c (Nat.lt_trans hco.1 hid) hco.1 (Nat.lt_succ_self c)

theorem nodeLen_eq_flatten_length (st : DetLCStore) (hwf : StoreWF st) :
    ∀ id, id < st.length → nodeLen st id = (nodeFlatten st id).length := by
  apply nat_strong_ind (P := fun id => id < st.length → nodeLen st id = (nodeFlatten st id).length)
  intro id ih hid
  have hnd := hwf id hid
  unfold nodeLen
  rw [List.getElem?_eq_getElem hid]
  cases hget : st[id]'hid with
  | sym a =>
    have hq : st[id]? = some (.sym a) := by rw [List.getElem?_eq_getElem hid, hget]
    rw [nodeFlatten_sym hq]; rfl
  | run lvl c cnt len =>
    rw [hget] at hnd
    have hq : st[id]? = some (.run lvl c cnt len) := by rw [List.getElem?_eq_getElem hid, hget]
    rw [nodeFlatten_run hwf hid hq, repeatList_length, ← ih c hnd.1 (Nat.lt_trans hnd.1 hid)]
    exact hnd.2.2.2.2
  | blk lvl ch len =>
    rw [hget] at hnd
    have hq : st[id]? = some (.blk lvl ch len) := by rw [List.getElem?_eq_getElem hid, hget]
    rw [nodeFlatten_blk hwf hid hq]
    change len = (ch.flatMap (nodeFlatten st)).length
    rw [hnd.2.2.2.2]
    have hsum : ∀ xs : List Nat, (∀ c ∈ xs, c < id) →
        listSumLen st xs = (xs.flatMap (nodeFlatten st)).length := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c tl iht =>
        simp only [listSumLen, List.flatMap_cons, List.length_append]
        have hc := hxs c List.mem_cons_self
        rw [ih c hc (Nat.lt_trans hc hid), iht (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
    exact hsum ch (fun c hc => (hnd.2.2.2.1 c hc).1)

theorem nodeLen_pos (st : DetLCStore) (hwf : StoreWF st) :
    ∀ id, id < st.length → 1 ≤ nodeLen st id := by
  apply nat_strong_ind (P := fun id => id < st.length → 1 ≤ nodeLen st id)
  intro id ih hid
  have hnd := hwf id hid
  unfold nodeLen
  rw [List.getElem?_eq_getElem hid]
  cases hget : st[id]'hid with
  | sym _ => exact Nat.le_refl 1
  | run lvl c cnt len =>
    rw [hget] at hnd
    have hc := ih c hnd.1 (Nat.lt_trans hnd.1 hid)
    change 1 ≤ len; rw [hnd.2.2.2.2]
    have hm := Nat.mul_le_mul hnd.2.1 hc
    simpa using hm
  | blk lvl ch len =>
    rw [hget] at hnd
    change 1 ≤ len; rw [hnd.2.2.2.2]
    cases hch : ch with
    | nil => exact False.elim (hnd.2.2.1 hch)
    | cons c tl =>
      have hc := ih c (hnd.2.2.2.1 c (by rw [hch]; exact List.mem_cons_self)).1
        (Nat.lt_trans (hnd.2.2.2.1 c (by rw [hch]; exact List.mem_cons_self)).1 hid)
      simp only [listSumLen]; omega

theorem nodeExpToLvlAux_mono (st : DetLCStore) (hwf : StoreWF st) (t : Nat) :
    ∀ f1 f2 id, id < st.length → id < f1 → id < f2 →
      nodeExpToLvlAux st t f1 id = nodeExpToLvlAux st t f2 id := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; omega
  | succ k1 ih =>
    intro f2 id hid h1 h2
    cases f2 with
    | zero => omega
    | succ k2 =>
      simp only [nodeExpToLvlAux, List.getElem?_eq_getElem hid]
      have hnd := hwf id hid
      cases hget : st[id]'hid with
      | sym a => simp [DetLCNode.lvl]
      | run lvl c cnt len =>
        dsimp only; rw [hget] at hnd
        by_cases hle : lvl ≤ t
        · simp [DetLCNode.lvl, hle]
        · simp only [DetLCNode.lvl, if_neg hle]
          rw [ih k2 c (Nat.lt_trans hnd.1 hid) (by omega) (by omega)]
      | blk lvl ch len =>
        dsimp only; rw [hget] at hnd
        by_cases hle : lvl ≤ t
        · simp [DetLCNode.lvl, hle]
        · simp only [DetLCNode.lvl, if_neg hle]
          exact flatMap_congr fun c hc => by
            have hco := hnd.2.2.2.1 c hc
            exact ih k2 c (Nat.lt_trans hco.1 hid) (by omega) (by omega)

theorem nodeExpToLvlAux_extends (s1 s2 : DetLCStore) (hwf : StoreWF s1) (hext : StoreExtends s1 s2) (t : Nat) :
    ∀ fuel id, id < s1.length → id < fuel →
      nodeExpToLvlAux s2 t fuel id = nodeExpToLvlAux s1 t fuel id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro id hid hf
    simp only [nodeExpToLvlAux, storeExtends_getElem? hext hid, List.getElem?_eq_getElem hid]
    have hnd := hwf id hid
    cases hget : s1[id]'hid with
    | sym _ => simp [DetLCNode.lvl]
    | run lvl c cnt len =>
      dsimp only; rw [hget] at hnd
      by_cases hle : lvl ≤ t
      · simp [DetLCNode.lvl, hle]
      · simp only [DetLCNode.lvl, if_neg hle]
        rw [ih c (Nat.lt_trans hnd.1 hid) (by omega)]
    | blk lvl ch len =>
      dsimp only; rw [hget] at hnd
      by_cases hle : lvl ≤ t
      · simp [DetLCNode.lvl, hle]
      · simp only [DetLCNode.lvl, if_neg hle]
        exact flatMap_congr fun c hc => by
          have hco := hnd.2.2.2.1 c hc
          exact ih c (Nat.lt_trans hco.1 hid) (by omega)

theorem nodeExpToLvl_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    (t : Nat) {id : Nat} (hid : id < s1.length) : nodeExpToLvl s2 t id = nodeExpToLvl s1 t id :=
  nodeExpToLvlAux_extends s1 s2 hwf hext t (id + 1) id hid (Nat.lt_succ_self id)

theorem nodeExpToLvl_self {st : DetLCStore} {t id : Nat} (hid : id < st.length) (hle : nodeLvl st id ≤ t) :
    nodeExpToLvl st t id = [id] := by
  unfold nodeExpToLvl nodeExpToLvlAux
  rw [List.getElem?_eq_getElem hid]
  unfold nodeLvl at hle; rw [List.getElem?_eq_getElem hid] at hle
  simp [hle]

theorem nodeExpToLvl_run_lt {st : DetLCStore} (hwf : StoreWF st) {t id lvl c cnt len : Nat}
    (hid : id < st.length) (h : st[id]? = some (.run lvl c cnt len)) (hlt : t < lvl) :
    nodeExpToLvl st t id = repeatList cnt (nodeExpToLvl st t c) := by
  have hnd := hwf id hid
  rw [List.getElem?_eq_getElem hid] at h
  have hget : st[id]'hid = .run lvl c cnt len := Option.some.inj h
  rw [hget] at hnd
  unfold nodeExpToLvl
  conv => lhs; unfold nodeExpToLvlAux
  rw [List.getElem?_eq_getElem hid, hget]
  simp only [DetLCNode.lvl, if_neg (by omega : ¬ lvl ≤ t)]
  congr 1
  exact nodeExpToLvlAux_mono st hwf t id (c + 1) c (Nat.lt_trans hnd.1 hid) hnd.1 (Nat.lt_succ_self c)

theorem nodeExpToLvl_blk_lt {st : DetLCStore} (hwf : StoreWF st) {t id lvl len : Nat} {ch : List Nat}
    (hid : id < st.length) (h : st[id]? = some (.blk lvl ch len)) (hlt : t < lvl) :
    nodeExpToLvl st t id = ch.flatMap (nodeExpToLvl st t) := by
  have hnd := hwf id hid
  rw [List.getElem?_eq_getElem hid] at h
  have hget : st[id]'hid = .blk lvl ch len := Option.some.inj h
  rw [hget] at hnd
  unfold nodeExpToLvl
  conv => lhs; unfold nodeExpToLvlAux
  rw [List.getElem?_eq_getElem hid, hget]
  simp only [DetLCNode.lvl, if_neg (by omega : ¬ lvl ≤ t)]
  exact flatMap_congr fun c hc => by
    have hco := hnd.2.2.2.1 c hc
    exact nodeExpToLvlAux_mono st hwf t id (c + 1) c (Nat.lt_trans hco.1 hid) hco.1 (Nat.lt_succ_self c)

theorem nodeExpToLvl_mem_spec (st : DetLCStore) (hwf : StoreWF st) (t : Nat) :
    ∀ id, id < st.length → t ≤ nodeLvl st id →
      ∀ u ∈ nodeExpToLvl st t id, u < st.length ∧ nodeLvl st u = t := by
  apply nat_strong_ind (P := fun id => id < st.length → t ≤ nodeLvl st id →
    ∀ u ∈ nodeExpToLvl st t id, u < st.length ∧ nodeLvl st u = t)
  intro id ih hid hle u hu
  by_cases heq : nodeLvl st id = t
  · rw [nodeExpToLvl_self hid (by omega)] at hu
    simp only [List.mem_singleton] at hu; subst hu; exact ⟨hid, heq⟩
  · have hlt : t < nodeLvl st id := by omega
    have hnd := hwf id hid
    cases hget : st[id]'hid with
    | sym a =>
      have hl0 : nodeLvl st id = 0 := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      omega
    | run lvl c cnt len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.run lvl c cnt len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_run_lt hwf hid hq (by omega)] at hu
      have hmem_rep : ∀ (k : Nat) (xs : List Nat), u ∈ repeatList k xs → u ∈ xs := by
        intro k xs; induction k with
        | zero => intro h; cases h
        | succ m ihm =>
          intro h; rcases List.mem_append.mp h with h1 | h2
          · exact h1
          · exact ihm h2
      exact ih c hnd.1 (Nat.lt_trans hnd.1 hid) (by omega) u (hmem_rep cnt _ hu)
    | blk lvl ch len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.blk lvl ch len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_blk_lt hwf hid hq (by omega)] at hu
      rcases List.mem_flatMap.mp hu with ⟨c, hc_mem, hu_c⟩
      have hco := hnd.2.2.2.1 c hc_mem
      exact ih c hco.1 (Nat.lt_trans hco.1 hid) (by omega) u hu_c

theorem nodeExpToLvl_trans (st : DetLCStore) (hwf : StoreWF st) (t1 t2 : Nat) (ht : t1 ≤ t2) :
    ∀ id, id < st.length → t2 ≤ nodeLvl st id →
      (nodeExpToLvl st t2 id).flatMap (nodeExpToLvl st t1) = nodeExpToLvl st t1 id := by
  apply nat_strong_ind (P := fun id => id < st.length → t2 ≤ nodeLvl st id →
    (nodeExpToLvl st t2 id).flatMap (nodeExpToLvl st t1) = nodeExpToLvl st t1 id)
  intro id ih hid hle
  by_cases heq : nodeLvl st id = t2
  · rw [nodeExpToLvl_self hid (by omega)]; simp
  · have hlt : t2 < nodeLvl st id := by omega
    have hnd := hwf id hid
    cases hget : st[id]'hid with
    | sym _ =>
      have hl0 : nodeLvl st id = 0 := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      omega
    | run lvl c cnt len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.run lvl c cnt len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_run_lt hwf hid hq (by omega), nodeExpToLvl_run_lt hwf hid hq (by omega),
          repeatList_flatMap, ih c hnd.1 (Nat.lt_trans hnd.1 hid) (by omega)]
    | blk lvl ch len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.blk lvl ch len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_blk_lt hwf hid hq (by omega), nodeExpToLvl_blk_lt hwf hid hq (by omega),
          List.flatMap_assoc]
      exact flatMap_congr fun c hc => by
        have hco := hnd.2.2.2.1 c hc
        exact ih c hco.1 (Nat.lt_trans hco.1 hid) (by omega)

theorem nodeExpToLvl_flatten (st : DetLCStore) (hwf : StoreWF st) (t : Nat) :
    ∀ id, id < st.length → t ≤ nodeLvl st id →
      (nodeExpToLvl st t id).flatMap (nodeFlatten st) = nodeFlatten st id := by
  apply nat_strong_ind (P := fun id => id < st.length → t ≤ nodeLvl st id →
    (nodeExpToLvl st t id).flatMap (nodeFlatten st) = nodeFlatten st id)
  intro id ih hid hle
  by_cases heq : nodeLvl st id = t
  · rw [nodeExpToLvl_self hid (by omega)]; simp
  · have hlt : t < nodeLvl st id := by omega
    have hnd := hwf id hid
    cases hget : st[id]'hid with
    | sym _ =>
      have hl0 : nodeLvl st id = 0 := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      omega
    | run lvl c cnt len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.run lvl c cnt len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_run_lt hwf hid hq (by omega), nodeFlatten_run hwf hid hq,
          repeatList_flatMap, ih c hnd.1 (Nat.lt_trans hnd.1 hid) (by omega)]
    | blk lvl ch len =>
      rw [hget] at hnd
      have hl : nodeLvl st id = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hid, hget]; rfl
      have hq : st[id]? = some (.blk lvl ch len) := by rw [List.getElem?_eq_getElem hid, hget]
      rw [nodeExpToLvl_blk_lt hwf hid hq (by omega), nodeFlatten_blk hwf hid hq, List.flatMap_assoc]
      exact flatMap_congr fun c hc => by
        have hco := hnd.2.2.2.1 c hc
        exact ih c hco.1 (Nat.lt_trans hco.1 hid) (by omega)

theorem nodeExpToLvl_one_step (st : DetLCStore) (hwf : StoreWF st) {k id : Nat}
    (hid : id < st.length) (hlt : k < nodeLvl st id) :
    (nodeExpToLvl st (k + 1) id).flatMap (expandOne st) = nodeExpToLvl st k id := by
  rw [← nodeExpToLvl_trans st hwf k (k + 1) (Nat.le_succ k) id hid (by omega)]
  apply flatMap_congr
  intro u hu
  have ⟨hu_lt, hu_lvl⟩ := nodeExpToLvl_mem_spec st hwf (k + 1) id hid (by omega) u hu
  have hnd := hwf u hu_lt
  cases hget : st[u]'hu_lt with
  | sym _ =>
    have hl0 : nodeLvl st u = 0 := by unfold nodeLvl; rw [List.getElem?_eq_getElem hu_lt, hget]; rfl
    omega
  | run lvl c cnt len =>
    rw [hget] at hnd
    have hl : nodeLvl st u = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hu_lt, hget]; rfl
    have hq : st[u]? = some (.run lvl c cnt len) := by rw [List.getElem?_eq_getElem hu_lt, hget]
    rw [nodeExpToLvl_run_lt hwf hu_lt hq (by omega)]
    unfold expandOne; rw [hq]
    rw [nodeExpToLvl_self (Nat.lt_trans hnd.1 hu_lt) (by omega), repeatList_singleton]
  | blk lvl ch len =>
    rw [hget] at hnd
    have hl : nodeLvl st u = lvl := by unfold nodeLvl; rw [List.getElem?_eq_getElem hu_lt, hget]; rfl
    have hq : st[u]? = some (.blk lvl ch len) := by rw [List.getElem?_eq_getElem hu_lt, hget]
    rw [nodeExpToLvl_blk_lt hwf hu_lt hq (by omega)]
    unfold expandOne; rw [hq]
    have hflat_id : ∀ xs : List Nat, (∀ c ∈ xs, c < st.length ∧ nodeLvl st c ≤ k) →
        xs.flatMap (nodeExpToLvl st k) = xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c tl iht =>
        have hc := hxs c List.mem_cons_self
        simp only [List.flatMap_cons, nodeExpToLvl_self hc.1 hc.2, List.singleton_append,
          iht (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
    exact (hflat_id ch (fun c hc => ⟨Nat.lt_trans (hnd.2.2.2.1 c hc).1 hu_lt, by have := (hnd.2.2.2.1 c hc).2; omega⟩)).symm

/-! ### Exact RLE Spec & Canonical Root Uniqueness (`theorem_canonRoot_unique`) -/

def rleCondense : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match rleCondense xs with
    | [] => [(x, 1)]
    | (y, c) :: rest =>
      if x = y then (y, c + 1) :: rest
      else (x, 1) :: (y, c) :: rest

def rleExpand : List (Nat × Nat) → List Nat
  | [] => []
  | (x, c) :: rest => List.replicate c x ++ rleExpand rest

theorem rleExpand_rleCondense (xs : List Nat) : rleExpand (rleCondense xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rleCondense]
    cases h : rleCondense xs with
    | nil => rw [h] at ih; simp only [rleExpand] at ih ⊢; rw [← ih]; rfl
    | cons hd tl =>
      rcases hd with ⟨y, c⟩
      rw [h] at ih; simp only [rleExpand] at ih; dsimp only
      by_cases hxy : x = y
      · rw [if_pos hxy]; subst hxy
        simp only [rleExpand, List.replicate_succ, List.cons_append, ih]
      · rw [if_neg hxy]
        simp only [rleExpand, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, ih]

theorem rleCondense_length_le (xs : List Nat) : (rleCondense xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [rleCondense, List.length_cons]
    cases h : rleCondense xs with
    | nil => simp only [List.length_cons, List.length_nil]; omega
    | cons hd tl =>
      rcases hd with ⟨y, c⟩; rw [h] at ih; dsimp only
      by_cases hxy : x = y
      · rw [if_pos hxy]; simp only [List.length_cons] at ih ⊢; omega
      · rw [if_neg hxy]; simp only [List.length_cons] at ih ⊢; omega

def ValidRLEPairs : List (Nat × Nat) → Prop
  | [] => True
  | [(_, c)] => 1 ≤ c
  | (x, c) :: (y, d) :: tl => 1 ≤ c ∧ x ≠ y ∧ ValidRLEPairs ((y, d) :: tl)

private theorem rleExpand_eq_cons_same (x : Nat) (c : Nat) (tl : List (Nat × Nat))
    (hc : 1 ≤ c) : rleExpand ((x, c) :: tl) = x :: rleExpand (if c = 1 then tl else (x, c - 1) :: tl) := by
  cases c with
  | zero => exact False.elim (by omega)
  | succ m =>
    cases m with
    | zero => simp only [Nat.zero_add, ite_true, rleExpand, List.replicate_one, List.singleton_append]
    | succ r =>
      rw [if_neg (by omega : r + 1 + 1 ≠ 1)]
      simp only [Nat.add_sub_cancel, rleExpand, List.replicate_succ, List.cons_append]

theorem rleCondense_unique {ps : List (Nat × Nat)} (hp : ValidRLEPairs ps) :
    rleCondense (rleExpand ps) = ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, c⟩
    cases tl with
    | nil =>
      have hc : 1 ≤ c := hp
      clear hp
      induction c with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero => rfl
        | succ r =>
          have hsub := ihm (by omega)
          change (match rleCondense (rleExpand [(x, r + 1)]) with
            | [] => [(x, 1)]
            | (y, c) :: rest => if x = y then (y, c + 1) :: rest else (x, 1) :: (y, c) :: rest) = [(x, r + 2)]
          rw [hsub]; simp
    | cons hd2 tl2 =>
      rcases hd2 with ⟨y, d⟩
      rcases hp with ⟨hc, hne, htl⟩
      have ihtl := ih htl
      induction c with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero =>
          change (match rleCondense (rleExpand ((y, d) :: tl2)) with
            | [] => [(x, 1)]
            | (y', c') :: rest => if x = y' then (y', c' + 1) :: rest else (x, 1) :: (y', c') :: rest) =
            (x, 1) :: (y, d) :: tl2
          rw [ihtl]; simp [hne]
        | succ r =>
          have hsub := ihm (by omega)
          change (match rleCondense (rleExpand ((x, r + 1) :: (y, d) :: tl2)) with
            | [] => [(x, 1)]
            | (y', c') :: rest => if x = y' then (y', c' + 1) :: rest else (x, 1) :: (y', c') :: rest) =
            (x, r + 2) :: (y, d) :: tl2
          rw [hsub]; simp

/-- Predicate that `runs` is the exact interned RLE condensation of level-`lvl` sequence `seq`. -/
def IsRLEStep (st : DetLCStore) (lvl : Nat) (seq runs : List Nat) : Prop :=
  (∀ u ∈ runs, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run (lvl + 1) c cnt len) ∧ 1 ≤ cnt) ∧
  (∀ i, i + 1 < runs.length → runChild st (runs.getD i 0) ≠ runChild st (runs.getD (i + 1) 0)) ∧
  runs.flatMap (expandOne st) = seq

/-- Predicate that `blks` is the exact interned Cole–Vishkin block contraction of odd-level `seq`. -/
def IsBlkStep (st : DetLCStore) (B lvl : Nat) (seq blks : List Nat) : Prop :=
  2 ≤ seq.length ∧
  (∀ u ∈ blks, ∃ ch len, u < st.length ∧ st[u]? = some (.blk (lvl + 1) ch len)) ∧
  blks.map (blkChildren st) = sliceBlocks seq (localMinBlocks (cvColorTo6 B seq))

private theorem run_pairs_valid {st : DetLCStore} {lvl : Nat} {runs : List Nat}
    (hm : ∀ u ∈ runs, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run (lvl + 1) c cnt len) ∧ 1 ≤ cnt)
    (hproper : ∀ i, i + 1 < runs.length → runChild st (runs.getD i 0) ≠ runChild st (runs.getD (i + 1) 0)) :
    ValidRLEPairs (runs.map (fun u => (runChild st u, runCnt st u))) := by
  induction runs with
  | nil => trivial
  | cons u tl ih =>
    rcases hm u List.mem_cons_self with ⟨c, cnt, len, _, hget, hcnt⟩
    have hrc : runCnt st u = cnt := by unfold runCnt; rw [hget]
    cases tl with
    | nil => simp only [List.map_cons, List.map_nil, ValidRLEPairs]; rw [hrc]; exact hcnt
    | cons v rest =>
      simp only [List.map_cons, ValidRLEPairs]
      refine ⟨by rw [hrc]; exact hcnt, ?_, ?_⟩
      · exact hproper 0 (by simp)
      · exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
          (fun i hi => hproper (i + 1) (by simp at hi ⊢; omega))

private theorem run_pairs_expand {st : DetLCStore} {lvl : Nat} {runs : List Nat}
    (hm : ∀ u ∈ runs, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run (lvl + 1) c cnt len) ∧ 1 ≤ cnt) :
    rleExpand (runs.map (fun u => (runChild st u, runCnt st u))) = runs.flatMap (expandOne st) := by
  induction runs with
  | nil => rfl
  | cons u tl ih =>
    rcases hm u List.mem_cons_self with ⟨c, cnt, len, _, hget, _⟩
    have hrc : runChild st u = c := by unfold runChild; rw [hget]
    have hrn : runCnt st u = cnt := by unfold runCnt; rw [hget]
    have hex : expandOne st u = List.replicate cnt c := by unfold expandOne; rw [hget]
    simp only [List.map_cons, rleExpand, List.flatMap_cons, hrc, hrn, hex]
    rw [ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))]

theorem isRLEStep_unique {st : DetLCStore} (hwf : StoreWF st) (hint : StoreInterned st)
    {lvl : Nat} {seq r1 r2 : List Nat}
    (h1 : IsRLEStep st lvl seq r1) (h2 : IsRLEStep st lvl seq r2) : r1 = r2 := by
  have hp1 : r1.map (fun u => (runChild st u, runCnt st u)) = rleCondense seq := by
    rw [← h1.2.2, ← run_pairs_expand h1.1, rleCondense_unique (run_pairs_valid h1.1 h1.2.1)]
  have hp2 : r2.map (fun u => (runChild st u, runCnt st u)) = rleCondense seq := by
    rw [← h2.2.2, ← run_pairs_expand h2.1, rleCondense_unique (run_pairs_valid h2.1 h2.2.1)]
  have hmap : r1.map (fun u => (runChild st u, runCnt st u)) = r2.map (fun u => (runChild st u, runCnt st u)) :=
    hp1.trans hp2.symm
  have hgen : ∀ a b : List Nat,
      (∀ u ∈ a, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run (lvl + 1) c cnt len) ∧ 1 ≤ cnt) →
      (∀ u ∈ b, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run (lvl + 1) c cnt len) ∧ 1 ≤ cnt) →
      a.map (fun u => (runChild st u, runCnt st u)) = b.map (fun u => (runChild st u, runCnt st u)) →
      a = b := by
    intro a
    induction a with
    | nil => intro b _ _ hm; cases b with | nil => rfl | cons _ _ => simp at hm
    | cons x xt ih =>
      intro b ha hb hm
      cases b with
      | nil => simp at hm
      | cons y yt =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
        rcases ha x List.mem_cons_self with ⟨cx, cntx, lenx, hxlt, hxget, _⟩
        rcases hb y List.mem_cons_self with ⟨cy, cnty, leny, hylt, hyget, _⟩
        have hcx : runChild st x = cx := by unfold runChild; rw [hxget]
        have hcy : runChild st y = cy := by unfold runChild; rw [hyget]
        have hnx : runCnt st x = cntx := by unfold runCnt; rw [hxget]
        have hny : runCnt st y = cnty := by unfold runCnt; rw [hyget]
        have hceq : cx = cy := by rw [← hcx, ← hcy]; exact hm.1.1
        have hneq : cntx = cnty := by rw [← hnx, ← hny]; exact hm.1.2
        have hwfx := hwf x hxlt; rw [List.getElem?_eq_getElem hxlt] at hxget
        have hxget' : st[x]'hxlt = .run (lvl + 1) cx cntx lenx := Option.some.inj hxget
        have hwfy := hwf y hylt; rw [List.getElem?_eq_getElem hylt] at hyget
        have hyget' : st[y]'hylt = .run (lvl + 1) cy cnty leny := Option.some.inj hyget
        rw [hxget'] at hwfx; rw [hyget'] at hwfy
        have hleq : lenx = leny := by rw [hwfx.2.2.2.2, hwfy.2.2.2.2, hceq, hneq]
        have hxy : x = y := hint x y hxlt hylt (by rw [hxget', hyget', hceq, hneq, hleq])
        rw [hxy, ih yt (fun u hu => ha u (List.mem_cons_of_mem _ hu))
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) hm.2]
  exact hgen r1 r2 h1.1 h2.1 hmap

theorem isBlkStep_unique {st : DetLCStore} (hwf : StoreWF st) (hint : StoreInterned st)
    {B lvl : Nat} {seq b1 b2 : List Nat}
    (h1 : IsBlkStep st B lvl seq b1) (h2 : IsBlkStep st B lvl seq b2) : b1 = b2 := by
  have hmap : b1.map (blkChildren st) = b2.map (blkChildren st) := h1.2.2.trans h2.2.2.symm
  have hgen : ∀ a b : List Nat,
      (∀ u ∈ a, ∃ ch len, u < st.length ∧ st[u]? = some (.blk (lvl + 1) ch len)) →
      (∀ u ∈ b, ∃ ch len, u < st.length ∧ st[u]? = some (.blk (lvl + 1) ch len)) →
      a.map (blkChildren st) = b.map (blkChildren st) → a = b := by
    intro a
    induction a with
    | nil => intro b _ _ hm; cases b with | nil => rfl | cons _ _ => simp at hm
    | cons x xt ih =>
      intro b ha hb hm
      cases b with
      | nil => simp at hm
      | cons y yt =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases ha x List.mem_cons_self with ⟨chx, lenx, hxlt, hxget⟩
        rcases hb y List.mem_cons_self with ⟨chy, leny, hylt, hyget⟩
        have hcx : blkChildren st x = chx := by unfold blkChildren; rw [hxget]
        have hcy : blkChildren st y = chy := by unfold blkChildren; rw [hyget]
        have hcheq : chx = chy := by rw [← hcx, ← hcy]; exact hm.1
        have hwfx := hwf x hxlt; rw [List.getElem?_eq_getElem hxlt] at hxget
        have hxget' : st[x]'hxlt = .blk (lvl + 1) chx lenx := Option.some.inj hxget
        have hwfy := hwf y hylt; rw [List.getElem?_eq_getElem hylt] at hyget
        have hyget' : st[y]'hylt = .blk (lvl + 1) chy leny := Option.some.inj hyget
        rw [hxget'] at hwfx; rw [hyget'] at hwfy
        have hleq : lenx = leny := by rw [hwfx.2.2.2.2, hwfy.2.2.2.2, hcheq]
        have hxy : x = y := hint x y hxlt hylt (by rw [hxget', hyget', hcheq, hleq])
        rw [hxy, ih yt (fun u hu => ha u (List.mem_cons_of_mem _ hu))
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) hm.2]
  exact hgen b1 b2 h1.2.1 h2.2.1 hmap

/-- Exact canonical multi-level `DetLC` root predicate in `(st, B)` for a nonempty string! -/
def IsCanonRoot (st : DetLCStore) (B id : Nat) : Prop :=
  id < st.length ∧
  1 ≤ nodeLvl st id ∧
  (∀ k : Nat, k < nodeLvl st id →
    (k % 2 = 0 → IsRLEStep st k (nodeExpToLvl st k id) (nodeExpToLvl st (k + 1) id)) ∧
    (k % 2 = 1 → IsBlkStep st B k (nodeExpToLvl st k id) (nodeExpToLvl st (k + 1) id)) ∧
    (1 ≤ k → 2 ≤ (nodeExpToLvl st k id).length))

theorem isCanonRoot_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B id : Nat} (hc : IsCanonRoot s1 B id) : IsCanonRoot s2 B id := by
  rcases hc with ⟨hid, hlv1, hsteps⟩
  have hid2 : id < s2.length := Nat.lt_of_lt_of_le hid (storeExtends_length_le hext)
  refine ⟨hid2, by rw [storeExtends_nodeLvl hext hid]; exact hlv1, ?_⟩
  intro k hk
  rw [storeExtends_nodeLvl hext hid] at hk
  have hk_s := hsteps k hk
  rw [nodeExpToLvl_extends hwf hext k hid, nodeExpToLvl_extends hwf hext (k + 1) hid]
  refine ⟨?_, ?_, hk_s.2.2⟩
  · intro heven
    rcases hk_s.1 heven with ⟨hm, hprop, hexp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rcases hm u hu with ⟨c, cnt, len, hult, huget, hcnt⟩
      exact ⟨c, cnt, len, Nat.lt_of_lt_of_le hult (storeExtends_length_le hext),
             by rw [storeExtends_getElem? hext hult]; exact huget, hcnt⟩
    · intro i hi
      have hm1 : (nodeExpToLvl s1 (k + 1) id).getD i 0 ∈ nodeExpToLvl s1 (k + 1) id := by
        have hlt : i < (nodeExpToLvl s1 (k + 1) id).length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
      have hm2 : (nodeExpToLvl s1 (k + 1) id).getD (i + 1) 0 ∈ nodeExpToLvl s1 (k + 1) id := by
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
      rcases hm _ hm1 with ⟨_, _, _, h1lt, _, _⟩
      rcases hm _ hm2 with ⟨_, _, _, h2lt, _, _⟩
      rw [storeExtends_runChild hext h1lt, storeExtends_runChild hext h2lt]
      exact hprop i hi
    · rw [← hexp]
      apply flatMap_congr; intro u hu
      rcases hm u hu with ⟨_, _, _, hult, _, _⟩
      unfold expandOne; rw [storeExtends_getElem? hext hult]
  · intro hodd
    rcases hk_s.2.1 hodd with ⟨hlen2, hm, hch⟩
    refine ⟨hlen2, ?_, ?_⟩
    · intro u hu
      rcases hm u hu with ⟨ch, len, hult, huget⟩
      exact ⟨ch, len, Nat.lt_of_lt_of_le hult (storeExtends_length_le hext),
             by rw [storeExtends_getElem? hext hult]; exact huget⟩
    · rw [← hch]
      apply List.map_congr_left; intro u hu
      rcases hm u hu with ⟨_, _, hult, _⟩
      exact storeExtends_blkChildren hext hult

private theorem exp0_unique_of_flatten {st : DetLCStore} (hwf : StoreWF st) (hint : StoreInterned st)
    {u v : Nat} (hu : u < st.length) (hv : v < st.length)
    (hf : nodeFlatten st u = nodeFlatten st v) :
    nodeExpToLvl st 0 u = nodeExpToLvl st 0 v := by
  have h1 : (nodeExpToLvl st 0 u).flatMap (nodeFlatten st) = nodeFlatten st u :=
    nodeExpToLvl_flatten st hwf 0 u hu (Nat.zero_le _)
  have h2 : (nodeExpToLvl st 0 v).flatMap (nodeFlatten st) = nodeFlatten st v :=
    nodeExpToLvl_flatten st hwf 0 v hv (Nat.zero_le _)
  have hm1 := nodeExpToLvl_mem_spec st hwf 0 u hu (Nat.zero_le _)
  have hm2 := nodeExpToLvl_mem_spec st hwf 0 v hv (Nat.zero_le _)
  have hgen : ∀ a b : List Nat,
      (∀ x ∈ a, x < st.length ∧ nodeLvl st x = 0) →
      (∀ y ∈ b, y < st.length ∧ nodeLvl st y = 0) →
      a.flatMap (nodeFlatten st) = b.flatMap (nodeFlatten st) → a = b := by
    have hsym_of_lvl0 : ∀ x, x < st.length → nodeLvl st x = 0 →
        ∃ a, st[x]? = some (.sym a) ∧ nodeFlatten st x = [a] := by
      intro x hx hl0
      have hnd := hwf x hx
      unfold nodeLvl at hl0; rw [List.getElem?_eq_getElem hx] at hl0
      cases hget : st[x]'hx with
      | sym a =>
        have hq : st[x]? = some (.sym a) := by rw [List.getElem?_eq_getElem hx, hget]
        exact ⟨a, hq, nodeFlatten_sym hq⟩
      | run lvl _ _ _ => rw [hget] at hnd hl0; simp only [DetLCNode.lvl] at hl0; exact False.elim (by omega)
      | blk lvl _ _ => rw [hget] at hnd hl0; simp only [DetLCNode.lvl] at hl0; exact False.elim (by omega)
    intro a
    induction a with
    | nil =>
      intro b _ hb heq
      cases b with
      | nil => rfl
      | cons y yt =>
        rcases hsym_of_lvl0 y (hb y List.mem_cons_self).1 (hb y List.mem_cons_self).2 with ⟨ay, _, hfy⟩
        simp only [List.flatMap_nil, List.flatMap_cons, hfy, List.singleton_append] at heq
        cases heq
    | cons x xt ih =>
      intro b ha hb heq
      cases b with
      | nil =>
        rcases hsym_of_lvl0 x (ha x List.mem_cons_self).1 (ha x List.mem_cons_self).2 with ⟨ax, _, hfx⟩
        simp only [List.flatMap_nil, List.flatMap_cons, hfx, List.singleton_append] at heq
        cases heq
      | cons y yt =>
        rcases hsym_of_lvl0 x (ha x List.mem_cons_self).1 (ha x List.mem_cons_self).2 with ⟨ax, hxq, hfx⟩
        rcases hsym_of_lvl0 y (hb y List.mem_cons_self).1 (hb y List.mem_cons_self).2 with ⟨ay, hyq, hfy⟩
        simp only [List.flatMap_cons, hfx, hfy, List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨haxy, htl⟩
        have hxlt := (ha x List.mem_cons_self).1
        have hylt := (hb y List.mem_cons_self).1
        rw [List.getElem?_eq_getElem hxlt] at hxq
        have hxq' : st[x]'hxlt = .sym ax := Option.some.inj hxq
        rw [List.getElem?_eq_getElem hylt] at hyq
        have hyq' : st[y]'hylt = .sym ay := Option.some.inj hyq
        have hxy : x = y := hint x y hxlt hylt (by rw [hxq', hyq', haxy])
        rw [hxy, ih yt (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) htl]
  exact hgen _ _ hm1 hm2 (by rw [h1, h2, hf])

/-- **Theorem (`theorem_canonRoot_unique` — ZERO `Classical.choice`!)**:
    In ANY well-formed, hash-free interned `DetLCStore`, two canonical `DetLC` roots represent the
    same flattened string IF AND ONLY IF they have the EXACT SAME integer node ID `u = v`! -/
theorem theorem_canonRoot_unique {st : DetLCStore} (hwf : StoreWF st) (hint : StoreInterned st)
    {B u v : Nat} (hu : IsCanonRoot st B u) (hv : IsCanonRoot st B v) :
    nodeFlatten st u = nodeFlatten st v ↔ u = v := by
  constructor
  · intro hf
    have hexp_eq : ∀ k, k ≤ nodeLvl st u → k ≤ nodeLvl st v →
        nodeExpToLvl st k u = nodeExpToLvl st k v := by
      intro k
      induction k with
      | zero => intro _ _; exact exp0_unique_of_flatten hwf hint hu.1 hv.1 hf
      | succ k' ih =>
        intro hku hkv
        have hprev := ih (by omega) (by omega)
        have hsu := hu.2.2 k' (by omega)
        have hsv := hv.2.2 k' (by omega)
        by_cases hev : k' % 2 = 0
        · have hr1 := hsu.1 hev
          have hr2 := hsv.1 hev
          rw [← hprev] at hr2
          exact isRLEStep_unique hwf hint hr1 hr2
        · have hodd : k' % 2 = 1 := by omega
          have hb1 := hsu.2.1 hodd
          have hb2 := hsv.2.1 hodd
          rw [← hprev] at hb2
          exact isBlkStep_unique hwf hint hb1 hb2
    by_cases hlt1 : nodeLvl st u < nodeLvl st v
    · have he := hexp_eq (nodeLvl st u) (Nat.le_refl _) (by omega)
      rw [nodeExpToLvl_self hu.1 (Nat.le_refl _)] at he
      have hlen2 := (hv.2.2 (nodeLvl st u) hlt1).2.2 hu.2.1
      rw [← he] at hlen2; simp at hlen2
    · by_cases hlt2 : nodeLvl st v < nodeLvl st u
      · have he := hexp_eq (nodeLvl st v) (by omega) (Nat.le_refl _)
        rw [nodeExpToLvl_self hv.1 (Nat.le_refl _)] at he
        have hlen2 := (hu.2.2 (nodeLvl st v) hlt2).2.2 hv.2.1
        rw [he] at hlen2; simp at hlen2
      · have hlv_eq : nodeLvl st u = nodeLvl st v := by omega
        have he := hexp_eq (nodeLvl st u) (Nat.le_refl _) (by omega)
        rw [nodeExpToLvl_self hu.1 (Nat.le_refl _), hlv_eq, nodeExpToLvl_self hv.1 (Nat.le_refl _)] at he
        simp only [List.cons.injEq, and_true] at he
        exact he
  · intro heq; rw [heq]

/-- **Theorem (`theorem_canonRoot_height_bound` — ZERO `Classical.choice`!)**:
    Every canonical `DetLC` root `u` has level strictly `≤ 2 * natLog2 (nodeLen st u) + 1`! -/
theorem theorem_canonRoot_height_bound {st : DetLCStore} (hwf : StoreWF st)
    {B u : Nat} (hu : IsCanonRoot st B u) :
    nodeLvl st u ≤ 2 * natLog2 (nodeLen st u) + 1 := by
  have hlen_exp0 : (nodeExpToLvl st 0 u).length = nodeLen st u := by
    rw [nodeLen_eq_flatten_length st hwf u hu.1, ← nodeExpToLvl_flatten st hwf 0 u hu.1 (Nat.zero_le _)]
    have hm0 := nodeExpToLvl_mem_spec st hwf 0 u hu.1 (Nat.zero_le _)
    have h1 : ∀ xs : List Nat, (∀ x ∈ xs, x < st.length ∧ nodeLvl st x = 0) →
        (xs.flatMap (nodeFlatten st)).length = xs.length := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x tl ih =>
        have ⟨hx, hl0⟩ := hxs x List.mem_cons_self
        have hnd := hwf x hx
        unfold nodeLvl at hl0; rw [List.getElem?_eq_getElem hx] at hl0
        cases hget : st[x]'hx with
        | sym a =>
          have hq : st[x]? = some (.sym a) := by rw [List.getElem?_eq_getElem hx, hget]
          simp only [List.flatMap_cons, nodeFlatten_sym hq, List.length_append, List.length_cons, List.length_nil]
          rw [ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]; omega
        | run _ _ _ _ => rw [hget] at hnd hl0; simp [DetLCNode.lvl] at hl0; omega
        | blk _ _ _ => rw [hget] at hnd hl0; simp [DetLCNode.lvl] at hl0; omega
    exact (h1 _ hm0).symm
  have hstep_rle : ∀ k, k < nodeLvl st u → k % 2 = 0 →
      (nodeExpToLvl st (k + 1) u).length ≤ (nodeExpToLvl st k u).length := by
    intro k hk hev
    have hr := (hu.2.2 k hk).1 hev
    have hmap : (nodeExpToLvl st (k + 1) u).map (fun x => (runChild st x, runCnt st x)) =
                rleCondense (nodeExpToLvl st k u) := by
      rw [← hr.2.2, ← run_pairs_expand hr.1, rleCondense_unique (run_pairs_valid hr.1 hr.2.1)]
    have hl := congrArg List.length hmap
    rw [List.length_map] at hl
    rw [hl]; exact rleCondense_length_le _
  have hstep_blk : ∀ k, k < nodeLvl st u → k % 2 = 1 →
      2 * (nodeExpToLvl st (k + 1) u).length ≤ (nodeExpToLvl st k u).length := by
    intro k hk hodd
    have hb := (hu.2.2 k hk).2.1 hodd
    have h2 := hb.1
    have hl := congrArg List.length hb.2.2
    rw [List.length_map] at hl
    unfold sliceBlocks at hl; rw [List.length_map] at hl
    have hclen := cvColorTo6_length B (nodeExpToLvl st k u)
    have hhalf := (localMinBlocks_unconditional_halving (cvColorTo6 B (nodeExpToLvl st k u)) (by omega)).2.2.1
    omega
  have hgeo : ∀ j, 2 * j + 1 ≤ nodeLvl st u →
      2 ^ j * (nodeExpToLvl st (2 * j + 1) u).length ≤ nodeLen st u := by
    intro j
    induction j with
    | zero =>
      intro h1
      simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
      rw [← hlen_exp0]
      exact hstep_rle 0 (by omega) rfl
    | succ m ih =>
      intro hle
      have hprev := ih (by omega)
      have hb := hstep_blk (2 * m + 1) (by omega) (by omega)
      have hr := hstep_rle (2 * m + 2) (by omega) (by omega)
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      rw [hpow, Nat.mul_assoc]
      have hm1 : 2 * (nodeExpToLvl st (2 * (m + 1) + 1) u).length ≤ (nodeExpToLvl st (2 * m + 1) u).length := by
        have e1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
        have e2 : (2 * m + 1) + 1 = 2 * m + 2 := by omega
        rw [e1]; rw [e2] at hb; omega
      exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ m) hm1) hprev
  let j := (nodeLvl st u - 1) / 2
  by_cases hj : 2 * j + 1 < nodeLvl st u
  · have hg := hgeo j (by omega)
    have hl2 := (hu.2.2 (2 * j + 1) hj).2.2 (by omega)
    have hp : 2 ^ (j + 1) ≤ nodeLen st u := by
      rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ j) hl2) hg
    have hlt := natLog2_pow_bound (nodeLen st u)
    have hjle : j + 1 ≤ natLog2 (nodeLen st u) := by
      by_cases h : j + 1 ≤ natLog2 (nodeLen st u)
      · exact h
      · have hgt : natLog2 (nodeLen st u) + 1 ≤ j + 1 := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
        omega
    omega
  · by_cases hj0 : j = 0
    · omega
    · have hg := hgeo (j - 1) (by omega)
      have hl2 := (hu.2.2 (2 * (j - 1) + 1) (by omega)).2.2 (by omega)
      have hp : 2 ^ j ≤ nodeLen st u := by
        have ej : j = (j - 1) + 1 := by omega
        rw [ej, Nat.pow_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ (j - 1)) hl2) hg
      have hlt := natLog2_pow_bound (nodeLen st u)
      have hjle : j ≤ natLog2 (nodeLen st u) := by
        by_cases h : j ≤ natLog2 (nodeLen st u)
        · exact h
        · have hgt : natLog2 (nodeLen st u) + 1 ≤ j := by omega
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
          omega
      omega

/-! ============================================================================
    SECTION 2B-1: Executable RLE Merge/Condense & Single-Stack Pop / Peek / Split
    ============================================================================ -/

/-- Exact predicate that `xs` is a list of valid level-`lvl` `run` nodes in `st` with
    adjacent distinct child IDs (`ProperRunList`). -/
def ValidRunList (st : DetLCStore) (lvl : Nat) (xs : List Nat) : Prop :=
  ∀ u ∈ xs, ∃ c cnt len, u < st.length ∧ st[u]? = some (.run lvl c cnt len) ∧ 1 ≤ cnt

def ProperRunList (st : DetLCStore) (lvl : Nat) (xs : List Nat) : Prop :=
  ValidRunList st lvl xs ∧
  ∀ i, i + 1 < xs.length → runChild st (xs.getD i 0) ≠ runChild st (xs.getD (i + 1) 0)

theorem properRunList_implies_properColoring {st : DetLCStore} {lvl : Nat} {xs : List Nat}
    (hp : ProperRunList st lvl xs) : ProperColoring xs := by
  intro i hi heq
  exact hp.2 i hi (congrArg (runChild st) heq)

theorem validRunList_extends {s1 s2 : DetLCStore} (hext : StoreExtends s1 s2) {lvl : Nat} {xs : List Nat}
    (h : ValidRunList s1 lvl xs) : ValidRunList s2 lvl xs := by
  intro u hu
  rcases h u hu with ⟨c, cnt, len, hlt, hget, hcnt⟩
  exact ⟨c, cnt, len, Nat.lt_of_lt_of_le hlt (storeExtends_length_le hext),
         by rw [storeExtends_getElem? hext hlt]; exact hget, hcnt⟩

theorem properRunList_extends {s1 s2 : DetLCStore} (hext : StoreExtends s1 s2) {lvl : Nat} {xs : List Nat}
    (h : ProperRunList s1 lvl xs) : ProperRunList s2 lvl xs := by
  refine ⟨validRunList_extends hext h.1, ?_⟩
  intro i hi
  have hm1 : xs.getD i 0 ∈ xs := by
    have hlt : i < xs.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have hm2 : xs.getD (i + 1) 0 ∈ xs := by
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  rcases h.1 _ hm1 with ⟨_, _, _, h1, _, _⟩
  rcases h.1 _ hm2 with ⟨_, _, _, h2, _, _⟩
  rw [storeExtends_runChild hext h1, storeExtends_runChild hext h2]
  exact h.2 i hi

/-- Merge adjacent equal-child level-`lvl` runs from right to left (`mergeRuns`). -/
def mergeRuns (st : DetLCStore) (lvl : Nat) : List Nat → DetLCStore × List Nat × Nat
  | [] => (st, [], 1)
  | x :: xs =>
    let (st1, rest, w1) := mergeRuns st lvl xs
    match rest with
    | [] => (st1, [x], w1 + 1)
    | y :: yt =>
      let cx := runChild st1 x
      let cy := runChild st1 y
      if cx = cy then
        let (st2, mId, w2) := mkRun st1 lvl cx (runCnt st1 x + runCnt st1 y)
        (st2, mId :: yt, w1 + w2 + 1)
      else
        (st1, x :: y :: yt, w1 + 1)

theorem mergeRuns_spec (st : DetLCStore) (lvl : Nat) (hodd : lvl % 2 = 1) (xs : List Nat)
    (hwf : StoreWF st) (hint : StoreInterned st) (hval : ValidRunList st lvl xs) :
    let res := mergeRuns st lvl xs
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + xs.length ∧
    res.2.1.length ≤ xs.length ∧
    ProperRunList res.1 lvl res.2.1 ∧
    res.2.1.flatMap (expandOne res.1) = xs.flatMap (expandOne st) ∧
    (xs ≠ [] → res.2.1 ≠ [] ∧
      runChild res.1 (res.2.1.headD 0) = runChild st (xs.headD 0) ∧
      runChild res.1 (res.2.1.getLastD 0) = runChild st (xs.getLastD 0)) ∧
    res.2.2 ≤ (xs.length + 1) * (res.1.length + 2) := by
  induction xs with
  | nil =>
    simp only [mergeRuns, List.length_nil, List.flatMap_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, Nat.le_refl _,
      ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩,
      trivial, fun h => False.elim (h rfl), by omega⟩
  | cons x xt ih =>
    have hx_info := hval x List.mem_cons_self
    rcases hx_info with ⟨cx, cntx, lenx, hxlt, hxget, hcntx⟩
    have hxt_val : ValidRunList st lvl xt := fun u hu => hval u (List.mem_cons_of_mem _ hu)
    have hsub := ih hxt_val
    rcases hcall : mergeRuns st lvl xt with ⟨st1, rest, w1⟩
    rw [hcall] at hsub; dsimp only at hsub
    rcases hsub with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hprop1, hexp1, hne1, hw1⟩
    have hxlt1 : x < st1.length := Nat.lt_of_lt_of_le hxlt (storeExtends_length_le hext1)
    have hxget1 : st1[x]? = some (.run lvl cx cntx lenx) := by rw [storeExtends_getElem? hext1 hxlt]; exact hxget
    have hrcx1 : runChild st1 x = cx := by unfold runChild; rw [hxget1]
    have hrnx1 : runCnt st1 x = cntx := by unfold runCnt; rw [hxget1]
    have hrcx0 : runChild st x = cx := by unfold runChild; rw [hxget]
    have hexpx1 : expandOne st1 x = List.replicate cntx cx := by unfold expandOne; rw [hxget1]
    have hexpx0 : expandOne st x = List.replicate cntx cx := by unfold expandOne; rw [hxget]
    unfold mergeRuns; rw [hcall]; dsimp only
    cases hrest : rest with
    | nil =>
      dsimp only
      have hxt_nil : xt = [] := by
        cases xt with
        | nil => rfl
        | cons _ _ => exact False.elim ((hne1 (by intro h; cases h)).1 hrest)
      rw [hrest] at hexp1; subst hxt_nil
      simp only [List.length_nil] at hlen1
      refine ⟨hwf1, hint1, hext1, by simp; omega, by simp,
        ⟨fun u hu => by
            simp only [List.mem_singleton] at hu; subst hu
            exact ⟨cx, cntx, lenx, hxlt1, hxget1, hcntx⟩,
         fun i hi => False.elim (by simp only [List.length_singleton] at hi; omega)⟩,
        by simp [hexpx1, hexpx0],
        fun _ => ⟨(by intro h; cases h), by simp [hrcx1, hrcx0], by simp [hrcx1, hrcx0]⟩,
        by simp only [List.length_cons, List.length_nil] at hw1 ⊢; omega⟩
    | cons y yt =>
      dsimp only
      rw [hrest] at hrlen1 hprop1 hexp1 hne1
      rcases hprop1.1 y List.mem_cons_self with ⟨cy, cnty, leny, hylt1, hyget1, hcnty⟩
      have hrcy1 : runChild st1 y = cy := by unfold runChild; rw [hyget1]
      have hrny1 : runCnt st1 y = cnty := by unfold runCnt; rw [hyget1]
      have hexpy1 : expandOne st1 y = List.replicate cnty cy := by unfold expandOne; rw [hyget1]
      have hxt_ne : xt ≠ [] := by
        intro hnil; subst hnil; simp only [List.length_nil, List.length_cons] at hrlen1; omega
      have hlast_xt : (x :: xt).getLastD 0 = xt.getLastD 0 := by
        cases xt with
        | nil => exact False.elim (hxt_ne rfl)
        | cons _ _ => rfl
      by_cases hceq : runChild st1 x = runChild st1 y
      · rw [if_pos hceq]
        have hcx_eq_cy : cx = cy := by rw [← hrcx1, ← hrcy1]; exact hceq
        have hwfx1 := hwf1 x hxlt1
        have hxget1' : st1[x]'hxlt1 = .run lvl cx cntx lenx := Option.some.inj (by rw [← List.getElem?_eq_getElem hxlt1]; exact hxget1)
        rw [hxget1'] at hwfx1
        have hval_new : ValidNewNode st1 (.run lvl (runChild st1 x) (runCnt st1 x + runCnt st1 y)
            ((runCnt st1 x + runCnt st1 y) * nodeLen st1 (runChild st1 x))) := by
          rw [hrcx1, hrnx1, hrny1]
          exact ⟨Nat.lt_trans hwfx1.1 hxlt1, by omega, hodd, hwfx1.2.2.2.1, rfl⟩
        have hmk := intern_spec st1 _ hwf1 hint1 hval_new
        rcases hmk_eq : mkRun st1 lvl (runChild st1 x) (runCnt st1 x + runCnt st1 y) with ⟨st2, mId, w2⟩
        have hmk_un : intern st1 (.run lvl (runChild st1 x) (runCnt st1 x + runCnt st1 y)
            ((runCnt st1 x + runCnt st1 y) * nodeLen st1 (runChild st1 x))) = (st2, mId, w2) := hmk_eq
        rw [hmk_un] at hmk; dsimp only at hmk
        rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hmlt2, hmget2, hw2⟩
        have hrcm2 : runChild st2 mId = cx := by unfold runChild; rw [hmget2, hrcx1]
        have hexpm2 : expandOne st2 mId = List.replicate (cntx + cnty) cx := by
          unfold expandOne; rw [hmget2, hrcx1, hrnx1, hrny1]
        have hyt_val2 : ValidRunList st2 lvl yt :=
          validRunList_extends hext2 (fun u hu => hprop1.1 u (List.mem_cons_of_mem _ hu))
        have hprop2 : ProperRunList st2 lvl (mId :: yt) := by
          refine ⟨fun u hu => ?_, ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hyt
            · exact ⟨runChild st1 x, runCnt st1 x + runCnt st1 y, _, hmlt2, hmget2, by rw [hrnx1]; omega⟩
            · exact hyt_val2 u hyt
          · intro i hi
            cases i with
            | zero =>
              cases yt with
              | nil => simp only [List.length_singleton] at hi; omega
              | cons z zt =>
                have hzlt1 : z < st1.length := by
                  rcases hprop1.1 z (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨_, _, _, hz, _, _⟩; exact hz
                have hne_yz := hprop1.2 0 (by simp)
                change runChild st2 mId ≠ runChild st2 z
                rw [hrcm2, storeExtends_runChild hext2 hzlt1, hcx_eq_cy, ← hrcy1]
                exact hne_yz
            | succ i' =>
              have hp2 := (properRunList_extends hext2 hprop1).2 (i' + 1) hi
              exact hp2
        have hexp_yt : yt.flatMap (expandOne st2) = yt.flatMap (expandOne st1) :=
          flatMap_congr fun u hu => by
            rcases hprop1.1 u (List.mem_cons_of_mem _ hu) with ⟨_, _, _, hult1, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext2 hult1]
        have hexp2 : (mId :: yt).flatMap (expandOne st2) = (x :: xt).flatMap (expandOne st) := by
          simp only [List.flatMap_cons, hexpm2, hexp_yt, hexpx0, list_replicate_add, List.append_assoc]
          congr 1
          rw [← hexp1, List.flatMap_cons, hexpy1, hcx_eq_cy]
        have hlast2 : runChild st2 ((mId :: yt).getLastD 0) = runChild st ((x :: xt).getLastD 0) := by
          rw [hlast_xt, ← (hne1 hxt_ne).2.2]
          cases yt with
          | nil =>
            change runChild st2 mId = runChild st1 y
            rw [hrcm2, hcx_eq_cy, hrcy1]
          | cons z zt =>
            have hmem_last : (z :: zt).getLastD 0 ∈ y :: z :: zt := by
              have hgen : ∀ a (as : List Nat), (a :: as).getLastD 0 ∈ a :: as := by
                intro a as
                induction as generalizing a with
                | nil => exact List.mem_cons_self
                | cons b bs ihb => exact List.mem_cons_of_mem a (ihb b)
              exact List.mem_cons_of_mem _ (hgen z zt)
            rcases hprop1.1 _ hmem_last with ⟨_, _, _, hllt1, _, _⟩
            change runChild st2 ((z :: zt).getLastD 0) = runChild st1 ((z :: zt).getLastD 0)
            exact storeExtends_runChild hext2 hllt1
        refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by simp; omega, by simp at hrlen1 ⊢; omega,
          hprop2, hexp2, fun _ => ⟨(by intro h; cases h), by simp [hrcm2, hrcx0], hlast2⟩, ?_⟩
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hmul1 : (xt.length + 1) * (st1.length + 2) ≤ (xt.length + 1) * (st2.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (xt.length + 1 + 1) * (st2.length + 2) =
                     (xt.length + 1) * (st2.length + 2) + (st2.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons]
        omega
      · rw [if_neg hceq]
        have hprop2 : ProperRunList st1 lvl (x :: y :: yt) := by
          refine ⟨fun u hu => ?_, ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hrest'
            · exact ⟨cx, cntx, lenx, hxlt1, hxget1, hcntx⟩
            · exact hprop1.1 u hrest'
          · intro i hi
            cases i with
            | zero => exact hceq
            | succ i' => exact hprop1.2 i' (by simp at hi ⊢; omega)
        have hexp2 : (x :: y :: yt).flatMap (expandOne st1) = (x :: xt).flatMap (expandOne st) := by
          simp only [List.flatMap_cons, hexpx1, hexpx0, hexp1]
        have hlast2 : runChild st1 ((x :: y :: yt).getLastD 0) = runChild st ((x :: xt).getLastD 0) := by
          rw [hlast_xt, ← (hne1 hxt_ne).2.2]; rfl
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp at hrlen1 ⊢; omega,
          hprop2, hexp2, fun _ => ⟨(by intro h; cases h), by simp [hrcx1, hrcx0], hlast2⟩, ?_⟩
        have hmul : (xt.length + 1 + 1) * (st1.length + 2) =
                    (xt.length + 1) * (st1.length + 2) + (st1.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons]; omega

/-- Exact prefix preservation of `mergeRuns`: merging `P ++ Q` when `P` is already a `ProperRunList`
    keeps ALL of `P.dropLast` untouched at the front! -/
theorem mergeRuns_preserves_proper_prefix (st : DetLCStore) (lvl : Nat) (P Q : List Nat)
    (hP : ProperRunList st lvl P) (hQ : ValidRunList st lvl Q)
    (hwf : StoreWF st) (hint : StoreInterned st) (hodd : lvl % 2 = 1) :
    ∃ tail, (mergeRuns st lvl (P ++ Q)).2.1 = P.dropLast ++ tail := by
  induction P generalizing st with
  | nil => exact ⟨(mergeRuns st lvl Q).2.1, rfl⟩
  | cons a atail ih =>
    cases atail with
    | nil => exact ⟨(mergeRuns st lvl (a :: Q)).2.1, rfl⟩
    | cons b brest =>
      have hPQ_val : ValidRunList st lvl ((b :: brest) ++ Q) := fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hP.1 u (List.mem_cons_of_mem _ h1)
        · exact hQ u h2
      have hspec := mergeRuns_spec st lvl hodd ((b :: brest) ++ Q) hwf hint hPQ_val
      have hih := ih st ⟨fun u hu => hP.1 u (List.mem_cons_of_mem _ hu),
        fun i hi => hP.2 (i + 1) (by simp at hi ⊢; omega)⟩ hQ hwf hint
      rcases hcall : mergeRuns st lvl ((b :: brest) ++ Q) with ⟨st1, rest, w1⟩
      rw [hcall] at hspec hih; dsimp only at hspec hih
      rcases hspec with ⟨_, _, hext1, _, _, _, _, hne1, _⟩
      have hne_rhs : (b :: brest) ++ Q ≠ [] := by intro h; cases h
      rcases hne1 hne_rhs with ⟨hrest_ne, hhead_eq, _⟩
      cases hrest : rest with
      | nil => exact False.elim (hrest_ne hrest)
      | cons y yt =>
        rw [hrest] at hhead_eq hih
        rcases hP.1 a List.mem_cons_self with ⟨_, _, _, halt, _, _⟩
        have hne_ab : runChild st1 a ≠ runChild st1 y := by
          rw [storeExtends_runChild hext1 halt]
          have hhd : runChild st1 y = runChild st b := by simpa using hhead_eq
          rw [hhd]
          exact hP.2 0 (by simp)
        change ∃ tail, (mergeRuns st lvl (a :: ((b :: brest) ++ Q))).2.1 = (a :: (b :: brest).dropLast) ++ tail
        unfold mergeRuns; rw [hcall, hrest]; dsimp only
        rw [if_neg hne_ab]
        rcases hih with ⟨tail, htail⟩
        exact ⟨tail, by simp [htail]⟩

/-- Exact suffix preservation of `mergeRuns`: merging `P ++ Q` when `Q` is already a `ProperRunList`
    keeps ALL of `Q.tail` untouched at the back (with a nonempty prefix whenever `Q ≠ []`)! -/
theorem mergeRuns_preserves_proper_suffix (st : DetLCStore) (lvl : Nat) (P Q : List Nat)
    (hP : ValidRunList st lvl P) (hQ : ProperRunList st lvl Q)
    (hwf : StoreWF st) (hint : StoreInterned st) (hodd : lvl % 2 = 1) :
    ∃ head, (Q ≠ [] → head ≠ []) ∧ (mergeRuns st lvl (P ++ Q)).2.1 = head ++ Q.tail := by
  have hQ_fix : ∀ (s : DetLCStore) (qs : List Nat), ProperRunList s lvl qs →
      StoreWF s → StoreInterned s → (mergeRuns s lvl qs).2.1 = qs := by
    intro s qs
    induction qs with
    | nil => intro _ _ _; rfl
    | cons a tl ihq =>
      intro hqp hwfq hintq
      cases tl with
      | nil => rfl
      | cons b br =>
        have htl_prop : ProperRunList s lvl (b :: br) :=
          ⟨fun u hu => hqp.1 u (List.mem_cons_of_mem _ hu),
           fun i hi => hqp.2 (i + 1) (by simp at hi ⊢; omega)⟩
        have hsub_eq := ihq htl_prop hwfq hintq
        have hsub_sp := mergeRuns_spec s lvl hodd (b :: br) hwfq hintq htl_prop.1
        rcases hcall : mergeRuns s lvl (b :: br) with ⟨s1, r1, w1⟩
        rw [hcall] at hsub_eq hsub_sp; dsimp only at hsub_eq hsub_sp
        subst hsub_eq
        rcases hqp.1 a List.mem_cons_self with ⟨_, _, _, halt, _, _⟩
        rcases hqp.1 b (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨_, _, _, hblt, _, _⟩
        have hne : runChild s1 a ≠ runChild s1 b := by
          rw [storeExtends_runChild hsub_sp.2.2.1 halt, storeExtends_runChild hsub_sp.2.2.1 hblt]
          exact hqp.2 0 (by simp)
        unfold mergeRuns; rw [hcall]; dsimp only
        rw [if_neg hne]
  induction P with
  | nil =>
    cases Q with
    | nil => exact ⟨[], fun h => False.elim (h rfl), rfl⟩
    | cons q0 qtl => exact ⟨[q0], (fun _ h => by cases h), by simp [hQ_fix st (q0 :: qtl) hQ hwf hint]⟩
  | cons a atail ih =>
    have hsub := ih (fun u hu => hP u (List.mem_cons_of_mem _ hu))
    rcases hcall : mergeRuns st lvl (atail ++ Q) with ⟨st1, rest, w1⟩
    rw [hcall] at hsub; dsimp only at hsub
    rcases hsub with ⟨head, hhead_ne, hhead⟩
    change ∃ hd, (Q ≠ [] → hd ≠ []) ∧ (mergeRuns st lvl (a :: (atail ++ Q))).2.1 = hd ++ Q.tail
    unfold mergeRuns; rw [hcall]; dsimp only
    cases hrest : rest with
    | nil =>
      rw [hrest] at hhead
      cases Q with
      | nil => exact ⟨[a], fun h => False.elim (h rfl), by simp⟩
      | cons q0 qtl =>
        have hne0 := hhead_ne (by intro h; cases h)
        cases head with
        | nil => exact False.elim (hne0 rfl)
        | cons _ _ => simp at hhead
    | cons y yt =>
      rw [hrest] at hhead; dsimp only
      by_cases hceq : runChild st1 a = runChild st1 y
      · rw [if_pos hceq]
        cases head with
        | nil =>
          cases Q with
          | nil => simp at hhead
          | cons _ _ => exact False.elim (hhead_ne (by intro h; cases h) rfl)
        | cons h0 htl =>
          simp only [List.cons_append, List.cons.injEq] at hhead
          exact ⟨(mkRun st1 lvl (runChild st1 a) (runCnt st1 a + runCnt st1 y)).2.1 :: htl,
            (fun _ h => by cases h), by rw [hhead.2]; rfl⟩
      · rw [if_neg hceq]
        exact ⟨a :: head, (fun _ h => by cases h), by rw [hhead]; rfl⟩

/-- Executable RLE condensation of a list of level-`(lvl - 1)` nodes into level-`lvl` `run` nodes. -/
def rleCondenseNodes (st : DetLCStore) (lvl : Nat) : List Nat → DetLCStore × List Nat × Nat
  | [] => (st, [], 1)
  | x :: xs =>
    let (st1, rest, w1) := rleCondenseNodes st lvl xs
    match rest with
    | [] =>
      let (st2, rId, w2) := mkRun st1 lvl x 1
      (st2, [rId], w1 + w2 + 1)
    | y :: yt =>
      if x = runChild st1 y then
        let (st2, rId, w2) := mkRun st1 lvl x (runCnt st1 y + 1)
        (st2, rId :: yt, w1 + w2 + 1)
      else
        let (st2, rId, w2) := mkRun st1 lvl x 1
        (st2, rId :: y :: yt, w1 + w2 + 1)

theorem rleCondenseNodes_spec (st : DetLCStore) (lvl : Nat) (hodd : lvl % 2 = 1) (xs : List Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hxs : ∀ x ∈ xs, x < st.length ∧ nodeLvl st x + 1 = lvl) :
    let res := rleCondenseNodes st lvl xs
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + xs.length ∧
    res.2.1.length ≤ xs.length ∧
    ProperRunList res.1 lvl res.2.1 ∧
    res.2.1.flatMap (expandOne res.1) = xs ∧
    res.2.2 ≤ (xs.length + 1) * (res.1.length + 2) := by
  induction xs with
  | nil =>
    simp only [rleCondenseNodes, List.length_nil, List.flatMap_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, Nat.le_refl _,
      ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩,
      trivial, by omega⟩
  | cons x xt ih =>
    have ⟨hxlt, hxlv⟩ := hxs x List.mem_cons_self
    have hsub := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
    rcases hcall : rleCondenseNodes st lvl xt with ⟨st1, rest, w1⟩
    rw [hcall] at hsub; dsimp only at hsub
    rcases hsub with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hprop1, hexp1, hw1⟩
    have hxlt1 : x < st1.length := Nat.lt_of_lt_of_le hxlt (storeExtends_length_le hext1)
    have hxlv1 : nodeLvl st1 x + 1 = lvl := by rw [storeExtends_nodeLvl hext1 hxlt]; exact hxlv
    unfold rleCondenseNodes; rw [hcall]; dsimp only
    cases hrest : rest with
    | nil =>
      dsimp only
      have hxt_nil : xt = [] := by rw [hrest] at hexp1; exact hexp1.symm
      have hvn : ValidNewNode st1 (.run lvl x 1 (1 * nodeLen st1 x)) :=
        ⟨hxlt1, Nat.le_refl 1, hodd, hxlv1.symm, rfl⟩
      have hmk := intern_spec st1 _ hwf1 hint1 hvn
      rcases hmk_eq : mkRun st1 lvl x 1 with ⟨st2, rId, w2⟩
      have hmk_un : intern st1 (.run lvl x 1 (1 * nodeLen st1 x)) = (st2, rId, w2) := hmk_eq
      rw [hmk_un] at hmk; dsimp only at hmk
      rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hrlt2, hrget2, hw2⟩
      have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
      have hmul1 : (xt.length + 1) * (st1.length + 2) ≤ (xt.length + 1) * (st2.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (xt.length + 1 + 1) * (st2.length + 2) =
                   (xt.length + 1) * (st2.length + 2) + (st2.length + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by simp; omega, by simp,
        ⟨fun u hu => by
            simp only [List.mem_singleton] at hu; subst hu
            exact ⟨x, 1, _, hrlt2, hrget2, Nat.le_refl 1⟩,
         fun i hi => False.elim (by simp only [List.length_singleton] at hi; omega)⟩,
        by subst hxt_nil; simp [expandOne, hrget2],
        by simp only [List.length_cons]; omega⟩
    | cons y yt =>
      dsimp only
      rw [hrest] at hrlen1 hprop1 hexp1
      rcases hprop1.1 y List.mem_cons_self with ⟨cy, cnty, leny, hylt1, hyget1, hcnty⟩
      have hrcy1 : runChild st1 y = cy := by unfold runChild; rw [hyget1]
      have hrny1 : runCnt st1 y = cnty := by unfold runCnt; rw [hyget1]
      have hexpy1 : expandOne st1 y = List.replicate cnty cy := by unfold expandOne; rw [hyget1]
      by_cases hceq : x = runChild st1 y
      · rw [if_pos hceq]
        have hvn : ValidNewNode st1 (.run lvl x (runCnt st1 y + 1) ((runCnt st1 y + 1) * nodeLen st1 x)) :=
          ⟨hxlt1, by omega, hodd, hxlv1.symm, rfl⟩
        have hmk := intern_spec st1 _ hwf1 hint1 hvn
        rcases hmk_eq : mkRun st1 lvl x (runCnt st1 y + 1) with ⟨st2, rId, w2⟩
        have hmk_un : intern st1 (.run lvl x (runCnt st1 y + 1) ((runCnt st1 y + 1) * nodeLen st1 x)) = (st2, rId, w2) := hmk_eq
        rw [hmk_un] at hmk; dsimp only at hmk
        rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hrlt2, hrget2, hw2⟩
        have hrcr2 : runChild st2 rId = x := by unfold runChild; rw [hrget2]
        have hexpr2 : expandOne st2 rId = List.replicate (cnty + 1) x := by
          unfold expandOne; rw [hrget2, hrny1]
        have hyt_val2 : ValidRunList st2 lvl yt :=
          validRunList_extends hext2 (fun u hu => hprop1.1 u (List.mem_cons_of_mem _ hu))
        have hprop2 : ProperRunList st2 lvl (rId :: yt) := by
          refine ⟨fun u hu => ?_, ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hyt
            · exact ⟨x, runCnt st1 y + 1, _, hrlt2, hrget2, by omega⟩
            · exact hyt_val2 u hyt
          · intro i hi
            cases i with
            | zero =>
              cases yt with
              | nil => simp only [List.length_singleton] at hi; omega
              | cons z zt =>
                rcases hprop1.1 z (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨_, _, _, hzlt1, _, _⟩
                change runChild st2 rId ≠ runChild st2 z
                rw [hrcr2, storeExtends_runChild hext2 hzlt1, hceq]
                exact hprop1.2 0 (by simp)
            | succ i' => exact (properRunList_extends hext2 hprop1).2 (i' + 1) hi
        have hexp_yt : yt.flatMap (expandOne st2) = yt.flatMap (expandOne st1) :=
          flatMap_congr fun u hu => by
            rcases hprop1.1 u (List.mem_cons_of_mem _ hu) with ⟨_, _, _, hult1, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext2 hult1]
        have hxc : x = cy := by rw [hceq, hrcy1]
        have hexp2 : (rId :: yt).flatMap (expandOne st2) = x :: xt := by
          rw [← hexp1, List.flatMap_cons, List.flatMap_cons, hexpr2, hexp_yt, hexpy1, ← hxc]
          rw [show cnty + 1 = 1 + cnty by omega, list_replicate_add]
          simp [List.replicate]
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hmul1 : (xt.length + 1) * (st1.length + 2) ≤ (xt.length + 1) * (st2.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (xt.length + 1 + 1) * (st2.length + 2) =
                     (xt.length + 1) * (st2.length + 2) + (st2.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by simp; omega, by simp at hrlen1 ⊢; omega,
          hprop2, hexp2, by simp only [List.length_cons]; omega⟩
      · rw [if_neg hceq]
        have hvn : ValidNewNode st1 (.run lvl x 1 (1 * nodeLen st1 x)) :=
          ⟨hxlt1, Nat.le_refl 1, hodd, hxlv1.symm, rfl⟩
        have hmk := intern_spec st1 _ hwf1 hint1 hvn
        rcases hmk_eq : mkRun st1 lvl x 1 with ⟨st2, rId, w2⟩
        have hmk_un : intern st1 (.run lvl x 1 (1 * nodeLen st1 x)) = (st2, rId, w2) := hmk_eq
        rw [hmk_un] at hmk; dsimp only at hmk
        rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hrlt2, hrget2, hw2⟩
        have hrcr2 : runChild st2 rId = x := by unfold runChild; rw [hrget2]
        have hexpr2 : expandOne st2 rId = [x] := by unfold expandOne; rw [hrget2]; rfl
        have hprop_ext := properRunList_extends hext2 hprop1
        have hprop2 : ProperRunList st2 lvl (rId :: y :: yt) := by
          refine ⟨fun u hu => ?_, ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hrest'
            · exact ⟨x, 1, _, hrlt2, hrget2, Nat.le_refl 1⟩
            · exact hprop_ext.1 u hrest'
          · intro i hi
            cases i with
            | zero =>
              change runChild st2 rId ≠ runChild st2 y
              rw [hrcr2, storeExtends_runChild hext2 hylt1]
              exact hceq
            | succ i' => exact hprop_ext.2 i' (by simp at hi ⊢; omega)
        have hexp_rest : (y :: yt).flatMap (expandOne st2) = (y :: yt).flatMap (expandOne st1) :=
          flatMap_congr fun u hu => by
            rcases hprop1.1 u hu with ⟨_, _, _, hult1, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext2 hult1]
        have hexp2 : (rId :: y :: yt).flatMap (expandOne st2) = x :: xt := by
          rw [List.flatMap_cons, hexpr2, hexp_rest, hexp1]; rfl
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hmul1 : (xt.length + 1) * (st1.length + 2) ≤ (xt.length + 1) * (st2.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (xt.length + 1 + 1) * (st2.length + 2) =
                     (xt.length + 1) * (st2.length + 2) + (st2.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by simp; omega, by simp at hrlen1 ⊢; omega,
          hprop2, hexp2, by simp only [List.length_cons]; omega⟩

/-- Intern a list of non-empty level-`(lvl - 1)` child chunks as level-`lvl` `blk` nodes. -/
def internBlks (st : DetLCStore) (lvl : Nat) : List (List Nat) → DetLCStore × List Nat × Nat
  | [] => (st, [], 1)
  | ch :: rest =>
    let (st1, bId, w1) := mkBlk st lvl ch
    let (st2, bRest, w2) := internBlks st1 lvl rest
    (st2, bId :: bRest, w1 + w2 + 1)

theorem internBlks_spec (st : DetLCStore) (lvl : Nat) (hge2 : 2 ≤ lvl) (heven : lvl % 2 = 0)
    (chunks : List (List Nat)) (hwf : StoreWF st) (hint : StoreInterned st)
    (hchunks : ∀ ch ∈ chunks, ch ≠ [] ∧ ∀ c ∈ ch, c < st.length ∧ nodeLvl st c + 1 = lvl) :
    let res := internBlks st lvl chunks
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + chunks.length ∧
    res.2.1.length = chunks.length ∧
    (∀ b ∈ res.2.1, ∃ ch len, b < res.1.length ∧ res.1[b]? = some (.blk lvl ch len)) ∧
    res.2.1.map (blkChildren res.1) = chunks ∧
    res.2.2 ≤ (chunks.length + 1) * (res.1.length + 2) := by
  induction chunks generalizing st with
  | nil =>
    simp only [internBlks, List.length_nil, List.map_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, trivial,
      fun _ h => False.elim (by cases h), trivial, by omega⟩
  | cons ch rest ih =>
    have ⟨hch_ne, hch_ok⟩ := hchunks ch List.mem_cons_self
    have hvn : ValidNewNode st (.blk lvl ch (listSumLen st ch)) :=
      ⟨hge2, heven, hch_ne, hch_ok, rfl⟩
    have hmk := intern_spec st _ hwf hint hvn
    rcases hmk_eq : mkBlk st lvl ch with ⟨st1, bId, w1⟩
    have hmk_un : intern st (.blk lvl ch (listSumLen st ch)) = (st1, bId, w1) := hmk_eq
    rw [hmk_un] at hmk; dsimp only at hmk
    rcases hmk with ⟨hwf1, hint1, hext1, hlen1, hblt1, hbget1, hw1⟩
    have hrest_ok : ∀ ch' ∈ rest, ch' ≠ [] ∧ ∀ c ∈ ch', c < st1.length ∧ nodeLvl st1 c + 1 = lvl := by
      intro ch' hmem
      have ⟨hne', hc'⟩ := hchunks ch' (List.mem_cons_of_mem _ hmem)
      refine ⟨hne', fun c hcm => ?_⟩
      have ⟨hclt, hclv⟩ := hc' c hcm
      exact ⟨Nat.lt_of_lt_of_le hclt (storeExtends_length_le hext1),
             by rw [storeExtends_nodeLvl hext1 hclt]; exact hclv⟩
    have hsub := ih st1 hwf1 hint1 hrest_ok
    rcases hcall : internBlks st1 lvl rest with ⟨st2, bRest, w2⟩
    rw [hcall] at hsub; dsimp only at hsub
    rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hblen2, hbmem2, hbmap2, hw2⟩
    unfold internBlks; rw [hmk_eq]; dsimp only; rw [hcall]; dsimp only
    have hblt2 : bId < st2.length := Nat.lt_of_lt_of_le hblt1 (storeExtends_length_le hext2)
    have hbget2 : st2[bId]? = some (.blk lvl ch (listSumLen st ch)) := by
      rw [storeExtends_getElem? hext2 hblt1]; exact hbget1
    have hbch2 : blkChildren st2 bId = ch := by unfold blkChildren; rw [hbget2]
    have hle01 : st.length ≤ st1.length := storeExtends_length_le hext1
    have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
    have hmul : (rest.length + 1 + 1) * (st2.length + 2) =
                (rest.length + 1) * (st2.length + 2) + (st2.length + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by simp; omega, by simp [hblen2],
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hbr
        · exact ⟨ch, listSumLen st ch, hblt2, hbget2⟩
        · exact hbmem2 b hbr,
      by simp [hbch2, hbmap2],
      by simp only [List.length_cons]; omega⟩

/-- Canonical root whose every `blk` node has fanout in `[2, 11]`.
    Automatically implied by `IsCanonRoot st B u ∧ st.length ≤ 2 ^ B`, AND invariant under
    arbitrary append-only `StoreExtends`! -/
def CanonRootBounded (st : DetLCStore) (B u : Nat) : Prop :=
  IsCanonRoot st B u ∧
  ∀ k, k < nodeLvl st u → k % 2 = 1 →
    ∀ blk ∈ nodeExpToLvl st (k + 1) u,
      2 ≤ (blkChildren st blk).length ∧ (blkChildren st blk).length ≤ 11

theorem canonRootBounded_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B u : Nat} (hb : CanonRootBounded s1 B u) : CanonRootBounded s2 B u := by
  refine ⟨isCanonRoot_extends hwf hext hb.1, ?_⟩
  intro k hk hodd blk hmem
  rw [storeExtends_nodeLvl hext hb.1.1] at hk
  rw [nodeExpToLvl_extends hwf hext (k + 1) hb.1.1] at hmem
  have hblt := (nodeExpToLvl_mem_spec s1 hwf (k + 1) u hb.1.1 (by omega) blk hmem).1
  rw [storeExtends_blkChildren hext hblt]
  exact hb.2 k hk hodd blk hmem

theorem localMinBlocks_hi_le_len (c : List Nat) :
    ∀ p ∈ localMinBlocks c, p.2 ≤ c.length := by
  intro ⟨a, b⟩ hab
  unfold localMinBlocks localMinCuts at hab
  by_cases h12 : interiorLocalMinCuts c = [] ∧ c.length = 12
  · rw [if_pos h12] at hab
    simp only [cutsToBlocks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [if_neg h12] at hab; unfold rawLocalMinCuts at hab
    rcases mem_cutsToBlocks_cons_append 0 (interiorLocalMinCuts c) c.length a b hab with
      ⟨_, rfl, rfl⟩ | ⟨h0, t0, hlist, rfl, rfl⟩ | hmid | ⟨init, last, hlist, rfl, rfl⟩
    · exact Nat.le_refl _
    · unfold interiorLocalMinCuts at hlist
      by_cases h4 : c.length < 4
      · rw [if_pos h4] at hlist; cases hlist
      · rw [if_neg h4] at hlist
        have hf := filterRangeAux_first_minimal (isLocalMin c) 2 (c.length - 3) b t0 hlist; omega
    · unfold interiorLocalMinCuts at hmid
      by_cases h4 : c.length < 4
      · rw [if_pos h4] at hmid; simp [cutsToBlocks] at hmid
      · rw [if_neg h4] at hmid
        have ha := filterRangeAux_adj_spec (isLocalMin c) 2 (c.length - 3) a b hmid; omega
    · exact Nat.le_refl _

theorem isCanonRoot_to_bounded {st : DetLCStore} (hwf : StoreWF st) {B u : Nat} (hB : 1 ≤ B)
    (hc : IsCanonRoot st B u) (hst : st.length ≤ 2 ^ B) : CanonRootBounded st B u := by
  refine ⟨hc, ?_⟩
  intro k hk hodd blk hmem
  have hblk := (hc.2.2 k hk).2.1 hodd
  have hprev_rle : IsRLEStep st (k - 1) (nodeExpToLvl st (k - 1) u) (nodeExpToLvl st k u) := by
    have hk1 : k - 1 < nodeLvl st u := by omega
    have hev : (k - 1) % 2 = 0 := by omega
    have hr := (hc.2.2 (k - 1) hk1).1 hev
    rw [show k - 1 + 1 = k by omega] at hr
    exact hr
  have hprop_col : ProperColoring (nodeExpToLvl st k u) := by
    intro i hi heq
    exact hprev_rle.2.1 i hi (congrArg (runChild st) heq)
  have hbd_col : BoundedColors (2 ^ B) (nodeExpToLvl st k u) := by
    intro i hi
    have hmem_i : (nodeExpToLvl st k u).getD i 0 ∈ nodeExpToLvl st k u := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact Nat.lt_of_lt_of_le (nodeExpToLvl_mem_spec st hwf k u hc.1 (by omega) _ hmem_i).1 hst
  have hcv := theorem_cvColorTo6_valid_and_bounded B hB (nodeExpToLvl st k u) hblk.1 hprop_col hbd_col
  have hmem_ch : blkChildren st blk ∈ sliceBlocks (nodeExpToLvl st k u) (localMinBlocks (cvColorTo6 B (nodeExpToLvl st k u))) := by
    rw [← hblk.2.2]; exact List.mem_map_of_mem hmem
  unfold sliceBlocks at hmem_ch
  rcases List.mem_map.mp hmem_ch with ⟨⟨a, b⟩, hab, hslice⟩
  have h2_11 := (theorem_localMin_block_length_2_to_11 (cvColorTo6 B (nodeExpToLvl st k u))
    (by rw [hcv.1]; exact hblk.1) hcv.2.1 hcv.2.2).1 (a, b) hab
  have hble : b ≤ (nodeExpToLvl st k u).length := by
    have := localMinBlocks_hi_le_len (cvColorTo6 B (nodeExpToLvl st k u)) (a, b) hab
    rw [hcv.1] at this; exact this
  have hlen_eq : (((nodeExpToLvl st k u).drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop]; omega
  rw [← hslice, hlen_eq]
  exact h2_11

/-- Split off the last element of a list. -/
def splitLast {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitLast (y :: rest) with
    | none => none
    | some (init, last) => some (x :: init, last)

theorem splitLast_none_iff {α : Type} (xs : List α) : splitLast xs = none ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a tl =>
    constructor
    · intro h
      induction tl generalizing a with
      | nil => simp [splitLast] at h
      | cons b br ih =>
        unfold splitLast at h
        cases hs : splitLast (b :: br) with
        | none => exact False.elim (by cases (ih b hs))
        | some p => rw [hs] at h; cases h
    · intro h; cases h

theorem splitLast_some_spec {α : Type} {xs init : List α} {last : α}
    (h : splitLast xs = some (init, last)) : xs = init ++ [last] := by
  induction xs generalizing init last with
  | nil => simp [splitLast] at h
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [splitLast, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]; rfl
    | cons b br =>
      unfold splitLast at h
      cases hs : splitLast (b :: br) with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2, ih hs]; rfl

/-- Boolean test checking whether all buckets in a level-indexed stack are empty. -/
def isAllEmpty : List (List Nat) → Bool
  | [] => true
  | b :: rest => b.isEmpty && isAllEmpty rest

/-- Expand a left bucket stack (starting at odd level `lvl`) down to odd level `lvl` (`run` nodes). -/
def expandLeftOdd (st : DetLCStore) : List (List Nat) → List Nat
  | [] => []
  | b :: rest => ((expandLeftOdd st rest).flatMap (expandOne st)).flatMap (blkChildren st) ++ b

/-- Expand a left bucket stack (starting at odd level `lvl`) down to even level `lvl - 1` (`blk`/`sym` nodes). -/
def expandLeftEven (st : DetLCStore) (L : List (List Nat)) : List Nat :=
  (expandLeftOdd st L).flatMap (expandOne st)

/-- Expand a right bucket stack (starting at odd level `lvl`) down to odd level `lvl` (`run` nodes). -/
def expandRightOdd (st : DetLCStore) : List (List Nat) → List Nat
  | [] => []
  | b :: rest => b ++ ((expandRightOdd st rest).flatMap (expandOne st)).flatMap (blkChildren st)

/-- Expand a right bucket stack (starting at odd level `lvl`) down to even level `lvl - 1` (`blk`/`sym` nodes). -/
def expandRightEven (st : DetLCStore) (R : List (List Nat)) : List Nat :=
  (expandRightOdd st R).flatMap (expandOne st)

theorem expandLeftOdd_allEmpty (st : DetLCStore) (L : List (List Nat)) (he : isAllEmpty L = true) :
    expandLeftOdd st L = [] := by
  induction L with
  | nil => rfl
  | cons b rest ih =>
    simp only [isAllEmpty, Bool.and_eq_true, List.isEmpty_iff] at he
    simp [expandLeftOdd, he.1, ih he.2]

theorem expandRightOdd_allEmpty (st : DetLCStore) (R : List (List Nat)) (he : isAllEmpty R = true) :
    expandRightOdd st R = [] := by
  induction R with
  | nil => rfl
  | cons b rest ih =>
    simp only [isAllEmpty, Bool.and_eq_true, List.isEmpty_iff] at he
    simp [expandRightOdd, he.1, ih he.2]

/-- Exact bucket-stack invariant for left boundary buckets starting at odd level `lvl` (`1 ≤ lvl`, `lvl % 2 = 1`). -/
def LeftBucketsInv (st : DetLCStore) (B : Nat) (u_opt : Option Nat) (lvl : Nat) : List (List Nat) → Prop
  | [] => True
  | b :: rest =>
    ValidRunList st lvl b ∧
    b.length ≤ 11 ∧
    ProperRunList st lvl (expandLeftOdd st (b :: rest)) ∧
    LeftBucketsInv st B u_opt (lvl + 2) rest ∧
    (isAllEmpty (b :: rest) = false →
      ∃ u, u_opt = some u ∧ CanonRootBounded st B u ∧ lvl - 1 ≤ nodeLvl st u ∧
        ∃ suff, nodeExpToLvl st (lvl - 1) u = expandLeftEven st (b :: rest) ++ suff)

/-- Exact bucket-stack invariant for right boundary buckets starting at odd level `lvl` (`1 ≤ lvl`, `lvl % 2 = 1`). -/
def RightBucketsInv (st : DetLCStore) (B : Nat) (v_opt : Option Nat) (lvl : Nat) : List (List Nat) → Prop
  | [] => True
  | b :: rest =>
    ValidRunList st lvl b ∧
    b.length ≤ 11 ∧
    ProperRunList st lvl (expandRightOdd st (b :: rest)) ∧
    RightBucketsInv st B v_opt (lvl + 2) rest ∧
    (isAllEmpty (b :: rest) = false →
      ∃ v, v_opt = some v ∧ CanonRootBounded st B v ∧ lvl - 1 ≤ nodeLvl st v ∧
        ∃ pref, nodeExpToLvl st (lvl - 1) v = pref ++ expandRightEven st (b :: rest))

theorem expandLeftOdd_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {u_opt : Option Nat} {lvl : Nat} {L : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : LeftBucketsInv s1 B u_opt lvl L) :
    expandLeftOdd s2 L = expandLeftOdd s1 L := by
  induction L generalizing lvl with
  | nil => rfl
  | cons b rest ih =>
    rcases hinv with ⟨hbv, _, _, hrest, _⟩
    have hsub := ih (lvl := lvl + 2) (by omega) hrest
    unfold expandLeftOdd; rw [hsub]
    cases rest with
    | nil => simp [expandLeftOdd]
    | cons b2 r2 =>
      rcases hrest with ⟨_, _, hprop2, _, _⟩
      have hexp : (expandLeftOdd s1 (b2 :: r2)).flatMap (expandOne s2) =
                  (expandLeftOdd s1 (b2 :: r2)).flatMap (expandOne s1) :=
        flatMap_congr fun u hu => by
          rcases hprop2.1 u hu with ⟨_, _, _, hult, _, _⟩
          unfold expandOne; rw [storeExtends_getElem? hext hult]
      rw [hexp]
      have hblk : ((expandLeftOdd s1 (b2 :: r2)).flatMap (expandOne s1)).flatMap (blkChildren s2) =
                  ((expandLeftOdd s1 (b2 :: r2)).flatMap (expandOne s1)).flatMap (blkChildren s1) :=
        flatMap_congr fun c hc => by
          rcases List.mem_flatMap.mp hc with ⟨r, hr, hcr⟩
          rcases hprop2.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
          have hrget' : s1[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
          have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
          unfold expandOne at hcr; rw [hrget] at hcr
          have hcrc : c = rc := List.eq_of_mem_replicate hcr
          rw [hcrc]; exact storeExtends_blkChildren hext (Nat.lt_trans hwf_r.1 hrlt)
      rw [hblk]

theorem expandLeftEven_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {u_opt : Option Nat} {lvl : Nat} {L : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : LeftBucketsInv s1 B u_opt lvl L) :
    expandLeftEven s2 L = expandLeftEven s1 L := by
  unfold expandLeftEven
  rw [expandLeftOdd_extends hwf hext hodd hinv]
  cases L with
  | nil => rfl
  | cons b rest =>
    exact flatMap_congr fun u hu => by
      rcases hinv.2.2.1.1 u hu with ⟨_, _, _, hult, _, _⟩
      unfold expandOne; rw [storeExtends_getElem? hext hult]

theorem leftBucketsInv_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {u_opt : Option Nat} {lvl : Nat} {L : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : LeftBucketsInv s1 B u_opt lvl L) :
    LeftBucketsInv s2 B u_opt lvl L := by
  induction L generalizing lvl with
  | nil => trivial
  | cons b rest ih =>
    have hodd_eq := expandLeftOdd_extends hwf hext hodd hinv
    have heven_eq := expandLeftEven_extends hwf hext hodd hinv
    rcases hinv with ⟨hbv, hblen, hprop, hrest, hpref⟩
    refine ⟨validRunList_extends hext hbv, hblen, ?_, ih (by omega) hrest, ?_⟩
    · rw [hodd_eq]; exact properRunList_extends hext hprop
    · intro hne
      rcases hpref hne with ⟨u, huopt, hcb, hlv, suff, hsuff⟩
      refine ⟨u, huopt, canonRootBounded_extends hwf hext hcb,
        by rw [storeExtends_nodeLvl hext hcb.1.1]; exact hlv, suff, ?_⟩
      rw [nodeExpToLvl_extends hwf hext (lvl - 1) hcb.1.1, heven_eq]
      exact hsuff

theorem expandRightOdd_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {v_opt : Option Nat} {lvl : Nat} {R : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : RightBucketsInv s1 B v_opt lvl R) :
    expandRightOdd s2 R = expandRightOdd s1 R := by
  induction R generalizing lvl with
  | nil => rfl
  | cons b rest ih =>
    rcases hinv with ⟨hbv, _, _, hrest, _⟩
    have hsub := ih (lvl := lvl + 2) (by omega) hrest
    unfold expandRightOdd; rw [hsub]
    cases rest with
    | nil => simp [expandRightOdd]
    | cons b2 r2 =>
      rcases hrest with ⟨_, _, hprop2, _, _⟩
      have hexp : (expandRightOdd s1 (b2 :: r2)).flatMap (expandOne s2) =
                  (expandRightOdd s1 (b2 :: r2)).flatMap (expandOne s1) :=
        flatMap_congr fun u hu => by
          rcases hprop2.1 u hu with ⟨_, _, _, hult, _, _⟩
          unfold expandOne; rw [storeExtends_getElem? hext hult]
      rw [hexp]
      have hblk : ((expandRightOdd s1 (b2 :: r2)).flatMap (expandOne s1)).flatMap (blkChildren s2) =
                  ((expandRightOdd s1 (b2 :: r2)).flatMap (expandOne s1)).flatMap (blkChildren s1) :=
        flatMap_congr fun c hc => by
          rcases List.mem_flatMap.mp hc with ⟨r, hr, hcr⟩
          rcases hprop2.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
          have hrget' : s1[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
          have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
          unfold expandOne at hcr; rw [hrget] at hcr
          have hcrc : c = rc := List.eq_of_mem_replicate hcr
          rw [hcrc]; exact storeExtends_blkChildren hext (Nat.lt_trans hwf_r.1 hrlt)
      rw [hblk]

theorem expandRightEven_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {v_opt : Option Nat} {lvl : Nat} {R : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : RightBucketsInv s1 B v_opt lvl R) :
    expandRightEven s2 R = expandRightEven s1 R := by
  unfold expandRightEven
  rw [expandRightOdd_extends hwf hext hodd hinv]
  cases R with
  | nil => rfl
  | cons b rest =>
    exact flatMap_congr fun u hu => by
      rcases hinv.2.2.1.1 u hu with ⟨_, _, _, hult, _, _⟩
      unfold expandOne; rw [storeExtends_getElem? hext hult]

theorem rightBucketsInv_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {v_opt : Option Nat} {lvl : Nat} {R : List (List Nat)} (hodd : lvl % 2 = 1)
    (hinv : RightBucketsInv s1 B v_opt lvl R) :
    RightBucketsInv s2 B v_opt lvl R := by
  induction R generalizing lvl with
  | nil => trivial
  | cons b rest ih =>
    have hodd_eq := expandRightOdd_extends hwf hext hodd hinv
    have heven_eq := expandRightEven_extends hwf hext hodd hinv
    rcases hinv with ⟨hbv, hblen, hprop, hrest, hsuff⟩
    refine ⟨validRunList_extends hext hbv, hblen, ?_, ih (by omega) hrest, ?_⟩
    · rw [hodd_eq]; exact properRunList_extends hext hprop
    · intro hne
      rcases hsuff hne with ⟨v, hvopt, hcb, hlv, pref, hpref⟩
      refine ⟨v, hvopt, canonRootBounded_extends hwf hext hcb,
        by rw [storeExtends_nodeLvl hext hcb.1.1]; exact hlv, pref, ?_⟩
      rw [nodeExpToLvl_extends hwf hext (lvl - 1) hcb.1.1, heven_eq]
      exact hpref

/-- Nonempty bucket stack implies nonempty even expansion (since every run has `cnt ≥ 1` and every `blk` has `ch ≠ []`). -/
theorem expandLeftEven_ne_nil_of_not_allEmpty {st : DetLCStore} {B : Nat} {u_opt : Option Nat} {lvl : Nat}
    {L : List (List Nat)} (hodd : lvl % 2 = 1) (hinv : LeftBucketsInv st B u_opt lvl L)
    (hne : isAllEmpty L = false) : expandLeftEven st L ≠ [] := by
  induction L generalizing lvl with
  | nil => simp [isAllEmpty] at hne
  | cons b rest ih =>
    rcases hinv with ⟨hbv, _, hprop, hrest, _⟩
    have hne_odd : expandLeftOdd st (b :: rest) ≠ [] := by
      cases b with
      | nil =>
        simp only [isAllEmpty, List.isEmpty_nil, Bool.true_and] at hne
        have hrest_ev := ih (by omega) hrest hne
        unfold expandLeftOdd
        rw [List.append_nil]
        cases hev : expandLeftEven st rest with
        | nil => exact False.elim (hrest_ev hev)
        | cons blk blkt =>
          intro hflat_nil
          cases rest with
          | nil => simp [isAllEmpty] at hne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hpref_r⟩
            rcases hpref_r hne with ⟨u, _, hcb, hlv, suff, hsuff⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) u := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hsuff
              rw [hsuff, hev]; exact List.mem_append_left _ List.mem_cons_self
            have h2 := (hcb.2 lvl (by omega) hodd blk hmem_blk).1
            simp only [expandLeftEven] at hev
            rw [hev, List.flatMap_cons, List.append_eq_nil_iff] at hflat_nil
            rw [hflat_nil.1] at h2; simp at h2
      | cons x xt =>
        unfold expandLeftOdd
        intro h; rw [List.append_eq_nil_iff] at h; cases h.2
    unfold expandLeftEven
    cases ho : expandLeftOdd st (b :: rest) with
    | nil => exact False.elim (hne_odd ho)
    | cons r rt =>
      rw [ho] at hprop
      rcases hprop.1 r List.mem_cons_self with ⟨c, cnt, len, _, hrget, hcnt⟩
      simp only [List.flatMap_cons, expandOne, hrget]
      intro h; have := congrArg List.length h; simp only [List.length_append, List.length_replicate, List.length_nil] at this; omega

theorem expandRightEven_ne_nil_of_not_allEmpty {st : DetLCStore} {B : Nat} {v_opt : Option Nat} {lvl : Nat}
    {R : List (List Nat)} (hodd : lvl % 2 = 1) (hinv : RightBucketsInv st B v_opt lvl R)
    (hne : isAllEmpty R = false) : expandRightEven st R ≠ [] := by
  induction R generalizing lvl with
  | nil => simp [isAllEmpty] at hne
  | cons b rest ih =>
    rcases hinv with ⟨hbv, _, hprop, hrest, _⟩
    have hne_odd : expandRightOdd st (b :: rest) ≠ [] := by
      cases b with
      | nil =>
        simp only [isAllEmpty, List.isEmpty_nil, Bool.true_and] at hne
        have hrest_ev := ih (by omega) hrest hne
        unfold expandRightOdd
        rw [List.nil_append]
        cases hev : expandRightEven st rest with
        | nil => exact False.elim (hrest_ev hev)
        | cons blk blkt =>
          intro hflat_nil
          cases rest with
          | nil => simp [isAllEmpty] at hne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hsuff_r⟩
            rcases hsuff_r hne with ⟨v, _, hcb, hlv, pref, hpref⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) v := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hpref
              rw [hpref, hev]; exact List.mem_append_right _ List.mem_cons_self
            have h2 := (hcb.2 lvl (by omega) hodd blk hmem_blk).1
            simp only [expandRightEven] at hev
            rw [hev, List.flatMap_cons, List.append_eq_nil_iff] at hflat_nil
            rw [hflat_nil.1] at h2; simp at h2
      | cons x xt =>
        unfold expandRightOdd
        intro h; rw [List.append_eq_nil_iff] at h; cases h.1
    unfold expandRightEven
    cases ho : expandRightOdd st (b :: rest) with
    | nil => exact False.elim (hne_odd ho)
    | cons r rt =>
      rw [ho] at hprop
      rcases hprop.1 r List.mem_cons_self with ⟨c, cnt, len, _, hrget, hcnt⟩
      simp only [List.flatMap_cons, expandOne, hrget]
      intro h; have := congrArg List.length h; simp only [List.length_append, List.length_replicate, List.length_nil] at this; omega

theorem properRunList_prefix {st : DetLCStore} {lvl : Nat} {P Q : List Nat}
    (hp : ProperRunList st lvl (P ++ Q)) : ProperRunList st lvl P := by
  refine ⟨fun u hu => hp.1 u (List.mem_append_left Q hu), fun i hi => ?_⟩
  have h1 := hp.2 i (by simp; omega)
  have e1 : (P ++ Q).getD i 0 = P.getD i 0 := by
    simp only [List.getD, List.getElem?_append_left (by omega : i < P.length)]
  have e2 : (P ++ Q).getD (i + 1) 0 = P.getD (i + 1) 0 := by
    simp only [List.getD, List.getElem?_append_left hi]
  rw [e1, e2] at h1; exact h1

theorem properRunList_suffix {st : DetLCStore} {lvl : Nat} {P Q : List Nat}
    (hp : ProperRunList st lvl (P ++ Q)) : ProperRunList st lvl Q := by
  refine ⟨fun u hu => hp.1 u (List.mem_append_right P hu), fun i hi => ?_⟩
  have h1 := hp.2 (P.length + i) (by simp; omega)
  have e1 : (P ++ Q).getD (P.length + i) 0 = Q.getD i 0 := by
    simp only [List.getD, List.getElem?_append_right (Nat.le_add_right P.length i), Nat.add_sub_cancel_left]
  have e2 : (P ++ Q).getD (P.length + i + 1) 0 = Q.getD (i + 1) 0 := by
    rw [Nat.add_assoc]
    simp only [List.getD, List.getElem?_append_right (Nat.le_add_right P.length (i + 1)), Nat.add_sub_cancel_left]
  rw [e1, e2] at h1; exact h1

theorem properRunList_replace_last {st : DetLCStore} {lvl : Nat} {P : List Nat} {r1 r2 : Nat}
    (hp : ProperRunList st lvl (P ++ [r1]))
    (hr2 : ∃ c cnt len, r2 < st.length ∧ st[r2]? = some (.run lvl c cnt len) ∧ 1 ≤ cnt)
    (hrc : runChild st r2 = runChild st r1) :
    ProperRunList st lvl (P ++ [r2]) := by
  refine ⟨fun u hu => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.mp hu with hP | hr
    · exact hp.1 u (List.mem_append_left [r1] hP)
    · simp only [List.mem_singleton] at hr; subst hr; exact hr2
  · clear hr2
    have hlen : i + 1 < (P ++ [r1]).length := by simp only [List.length_append, List.length_singleton] at hi ⊢; omega
    have hne := hp.2 i hlen
    have e1 : (P ++ [r2]).getD i 0 = (P ++ [r1]).getD i 0 := by
      simp only [List.getD, List.getElem?_append_left (by simp at hi; omega : i < P.length)]
    rw [e1]
    by_cases hlt : i + 1 < P.length
    · have e2 : (P ++ [r2]).getD (i + 1) 0 = (P ++ [r1]).getD (i + 1) 0 := by
        simp only [List.getD, List.getElem?_append_left hlt]
      rw [e2]; exact hne
    · have heq : i + 1 = P.length := by simp at hi; omega
      have e2a : (P ++ [r2]).getD (i + 1) 0 = r2 := by
        rw [heq]; simp [List.getD]
      have e2b : (P ++ [r1]).getD (i + 1) 0 = r1 := by
        rw [heq]; simp [List.getD]
      rw [e2b] at hne
      rw [e2a, hrc]; exact hne

theorem properRunList_replace_head {st : DetLCStore} {lvl : Nat} {Q : List Nat} {r1 r2 : Nat}
    (hp : ProperRunList st lvl (r1 :: Q))
    (hr2 : ∃ c cnt len, r2 < st.length ∧ st[r2]? = some (.run lvl c cnt len) ∧ 1 ≤ cnt)
    (hrc : runChild st r2 = runChild st r1) :
    ProperRunList st lvl (r2 :: Q) := by
  refine ⟨fun u hu => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hQ
    · exact hr2
    · exact hp.1 u (List.mem_cons_of_mem _ hQ)
  · cases i with
    | zero =>
      have hne := hp.2 0 hi
      change runChild st r2 ≠ runChild st (Q.getD 0 0)
      rw [hrc]; exact hne
    | succ i' => exact hp.2 (i' + 1) hi

/-- Pop the rightmost level-`(lvl - 1)` element from a left bucket stack starting at odd level `lvl`. -/
def popRightOneBlk (st : DetLCStore) (lvl : Nat) :
    List (List Nat) → DetLCStore × List (List Nat) × Option Nat × Nat
  | [] => (st, [], none, 1)
  | b :: rest =>
    match splitLast b with
    | some (bInit, rLast) =>
      let c := runChild st rLast
      let cnt := runCnt st rLast
      if cnt ≤ 1 then
        (st, bInit :: rest, some c, 1)
      else
        let (st1, rNew, w1) := mkRun st lvl c (cnt - 1)
        (st1, (bInit ++ [rNew]) :: rest, some c, w1 + 1)
    | none =>
      let (st1, rest1, optBlk, w1) := popRightOneBlk st (lvl + 2) rest
      match optBlk with
      | none => (st1, [] :: rest1, none, w1 + 1)
      | some blk =>
        let ch := blkChildren st1 blk
        match splitLast ch with
        | some (chInit, rLast) =>
          let c := runChild st1 rLast
          let cnt := runCnt st1 rLast
          if cnt ≤ 1 then
            (st1, chInit :: rest1, some c, w1 + 1)
          else
            let (st2, rNew, w2) := mkRun st1 lvl c (cnt - 1)
            (st2, (chInit ++ [rNew]) :: rest1, some c, w1 + w2 + 1)
        | none => (st1, [] :: rest1, none, w1 + 1)

theorem popRightOneBlk_spec (st : DetLCStore) (B : Nat) (u_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (L : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : LeftBucketsInv st B u_opt lvl L) :
    let res := popRightOneBlk st lvl L
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + L.length ∧
    res.2.1.length = L.length ∧
    LeftBucketsInv res.1 B u_opt lvl res.2.1 ∧
    (match res.2.2.1 with
     | none => expandLeftEven st L = [] ∧ isAllEmpty res.2.1 = true
     | some c => expandLeftEven st L = expandLeftEven res.1 res.2.1 ++ [c]) ∧
    res.2.2.2 ≤ (L.length + 1) * (res.1.length + 2) := by
  induction L generalizing st lvl with
  | nil =>
    simp only [popRightOneBlk, List.length_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, trivial, trivial, ⟨rfl, rfl⟩, by omega⟩
  | cons b rest ih =>
    rcases hinv with ⟨hbv, hblen, hprop, hrest, hpref⟩
    unfold popRightOneBlk
    cases hsp : splitLast b with
    | some p =>
      rcases p with ⟨bInit, rLast⟩
      dsimp only
      have hb_eq : b = bInit ++ [rLast] := splitLast_some_spec hsp
      have hrl_mem : rLast ∈ b := by rw [hb_eq]; exact List.mem_append_right _ List.mem_cons_self
      rcases hbv rLast hrl_mem with ⟨c, cnt, len, hrlt, hrget, hcnt⟩
      have hrc : runChild st rLast = c := by unfold runChild; rw [hrget]
      have hrn : runCnt st rLast = cnt := by unfold runCnt; rw [hrget]
      have hexp_r : expandOne st rLast = List.replicate cnt c := by unfold expandOne; rw [hrget]
      have hb_not_emp : isAllEmpty (b :: rest) = false := by
        have hne : b ≠ [] := by rw [hb_eq]; intro h; have := congrArg List.length h; simp only [List.length_append, List.length_singleton, List.length_nil] at this; omega
        simp only [isAllEmpty, List.isEmpty_eq_false_iff.mpr hne, Bool.false_and]
      by_cases hcnt1 : runCnt st rLast ≤ 1
      · rw [if_pos hcnt1]
        have hcnt_eq1 : cnt = 1 := by omega
        have hev_eq : expandLeftEven st (b :: rest) = expandLeftEven st (bInit :: rest) ++ [c] := by
          unfold expandLeftEven expandLeftOdd
          rw [hb_eq, ← List.append_assoc, List.flatMap_append, List.flatMap_singleton, hexp_r, hcnt_eq1]
          rfl
        have hprop_new : ProperRunList st lvl (expandLeftOdd st (bInit :: rest)) := by
          unfold expandLeftOdd at hprop ⊢
          rw [hb_eq, ← List.append_assoc] at hprop
          exact properRunList_prefix hprop
        have hbv_new : ValidRunList st lvl bInit := fun u hu =>
          hbv u (by rw [hb_eq]; exact List.mem_append_left [rLast] hu)
        have hblen_new : bInit.length ≤ 11 := by rw [hb_eq] at hblen; simp only [List.length_append, List.length_singleton] at hblen; omega
        have hinv_new : LeftBucketsInv st B u_opt lvl (bInit :: rest) := by
          refine ⟨hbv_new, hblen_new, hprop_new, hrest, ?_⟩
          intro _
          rcases hpref hb_not_emp with ⟨u, huopt, hcb, hlv, suff, hsuff⟩
          exact ⟨u, huopt, hcb, hlv, [c] ++ suff, by rw [hsuff, hev_eq, List.append_assoc]⟩
        refine ⟨hwf, hint, storeExtends_refl st, by simp, rfl, hinv_new, by rw [hrc]; exact hev_eq, ?_⟩
        simp only [List.length_cons]
        exact Nat.le_trans (by decide : 1 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
      · rw [if_neg hcnt1]
        have hcnt_gt1 : 1 < cnt := by omega
        have hwf_r := hwf rLast hrlt
        have hrget' : st[rLast]'hrlt = .run lvl c cnt len :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
        rw [hrget'] at hwf_r
        have hvn : ValidNewNode st (.run lvl (runChild st rLast) (runCnt st rLast - 1)
            ((runCnt st rLast - 1) * nodeLen st (runChild st rLast))) := by
          rw [hrc, hrn]
          exact ⟨Nat.lt_trans hwf_r.1 hrlt, by omega, hodd, hwf_r.2.2.2.1, rfl⟩
        have hmk := intern_spec st _ hwf hint hvn
        rcases hmk_eq : mkRun st lvl (runChild st rLast) (runCnt st rLast - 1) with ⟨st1, rNew, w1⟩
        have hmk_un : intern st (.run lvl (runChild st rLast) (runCnt st rLast - 1)
            ((runCnt st rLast - 1) * nodeLen st (runChild st rLast))) = (st1, rNew, w1) := hmk_eq
        rw [hmk_un] at hmk; dsimp only at hmk
        rcases hmk with ⟨hwf1, hint1, hext1, hlen1, hrnlt1, hrnget1, hw1⟩
        have hrc_new : runChild st1 rNew = runChild st1 rLast := by
          rw [storeExtends_runChild hext1 hrlt]; simp only [runChild, hrnget1]
        have hexp_rnew : expandOne st1 rNew = List.replicate (cnt - 1) c := by
          unfold expandOne; rw [hrnget1, hrc, hrn]
        have hrest1 := leftBucketsInv_extends hwf hext1 (B := B) (u_opt := u_opt) (lvl := lvl + 2) (by omega) hrest
        have hprop_ext := properRunList_extends hext1 hprop
        have hodd_rest_eq : expandLeftOdd st1 rest = expandLeftOdd st rest :=
          expandLeftOdd_extends hwf hext1 (by omega) hrest
        have hev_rest_eq : expandLeftEven st1 rest = expandLeftEven st rest :=
          expandLeftEven_extends hwf hext1 (by omega) hrest
        have hblk_rest_eq : (expandLeftEven st1 rest).flatMap (blkChildren st1) =
                            (expandLeftEven st rest).flatMap (blkChildren st) := by
          rw [hev_rest_eq]
          cases rest with
          | nil => rfl
          | cons b2 r2 =>
            apply flatMap_congr; intro blk hblk
            rcases List.mem_flatMap.mp hblk with ⟨r, hr, hbr⟩
            rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hr2lt, hr2get, _⟩
            have hr2get' : st[r]'hr2lt = .run (lvl + 2) rc rcnt rlen :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hr2lt]; exact hr2get)
            have hwf2 := hwf r hr2lt; rw [hr2get'] at hwf2
            unfold expandOne at hbr; rw [hr2get] at hbr
            rw [List.eq_of_mem_replicate hbr]
            exact storeExtends_blkChildren hext1 (Nat.lt_trans hwf2.1 hr2lt)
        have hprop_new : ProperRunList st1 lvl (expandLeftOdd st1 ((bInit ++ [rNew]) :: rest)) := by
          unfold expandLeftOdd at hprop_ext ⊢
          rw [← List.append_assoc]
          change ProperRunList st1 lvl (((expandLeftEven st1 rest).flatMap (blkChildren st1) ++ bInit) ++ [rNew])
          rw [hblk_rest_eq]
          rw [hb_eq, ← List.append_assoc] at hprop_ext
          exact properRunList_replace_last hprop_ext
            ⟨runChild st rLast, runCnt st rLast - 1, _, hrnlt1, hrnget1, by omega⟩ hrc_new
        have hev_eq : expandLeftEven st (b :: rest) = expandLeftEven st1 ((bInit ++ [rNew]) :: rest) ++ [c] := by
          have hexp_prefix : ((expandLeftEven st rest).flatMap (blkChildren st) ++ bInit).flatMap (expandOne st1) =
                             ((expandLeftEven st rest).flatMap (blkChildren st) ++ bInit).flatMap (expandOne st) := by
            apply flatMap_congr; intro u hu
            have hmem : u ∈ expandLeftOdd st (b :: rest) := by
              unfold expandLeftOdd; rw [hb_eq, ← List.append_assoc]; exact List.mem_append_left [rLast] hu
            rcases hprop.1 u hmem with ⟨_, _, _, hult, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext1 hult]
          unfold expandLeftEven expandLeftOdd
          change (((expandLeftEven st rest).flatMap (blkChildren st) ++ b).flatMap (expandOne st)) =
                 (((expandLeftEven st1 rest).flatMap (blkChildren st1) ++ (bInit ++ [rNew])).flatMap (expandOne st1)) ++ [c]
          rw [hblk_rest_eq, hb_eq]
          have hL : ((expandLeftEven st rest).flatMap (blkChildren st) ++ (bInit ++ [rLast])).flatMap (expandOne st) =
                    ((expandLeftEven st rest).flatMap (blkChildren st) ++ bInit).flatMap (expandOne st) ++ List.replicate cnt c := by
            rw [← List.append_assoc, List.flatMap_append, List.flatMap_singleton, hexp_r]
          have hR : ((expandLeftEven st rest).flatMap (blkChildren st) ++ (bInit ++ [rNew])).flatMap (expandOne st1) =
                    ((expandLeftEven st rest).flatMap (blkChildren st) ++ bInit).flatMap (expandOne st) ++ List.replicate (cnt - 1) c := by
            rw [← List.append_assoc, List.flatMap_append, List.flatMap_singleton, hexp_prefix, hexp_rnew]
          rw [hL, hR, List.append_assoc]
          congr 1
          rw [show cnt = (cnt - 1) + 1 by omega, list_replicate_add]; rfl
        have hbv_new : ValidRunList st1 lvl (bInit ++ [rNew]) := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact validRunList_extends hext1 hbv u (by rw [hb_eq]; exact List.mem_append_left [rLast] h1)
          · simp only [List.mem_singleton] at h2; subst h2
            exact ⟨runChild st rLast, runCnt st rLast - 1, _, hrnlt1, hrnget1, by omega⟩
        have hinv_new : LeftBucketsInv st1 B u_opt lvl ((bInit ++ [rNew]) :: rest) := by
          refine ⟨hbv_new, by rw [hb_eq] at hblen; simp only [List.length_append, List.length_singleton] at hblen ⊢; omega, hprop_new, hrest1, ?_⟩
          intro _
          rcases hpref hb_not_emp with ⟨u, huopt, hcb, hlv, suff, hsuff⟩
          exact ⟨u, huopt, canonRootBounded_extends hwf hext1 hcb,
            by rw [storeExtends_nodeLvl hext1 hcb.1.1]; exact hlv, [c] ++ suff,
            by rw [nodeExpToLvl_extends hwf hext1 (lvl - 1) hcb.1.1, hsuff, hev_eq, List.append_assoc]⟩
        refine ⟨hwf1, hint1, hext1, by simp; omega, rfl, hinv_new, by rw [hrc]; exact hev_eq, ?_⟩
        have hle01 : st.length ≤ st1.length := storeExtends_length_le hext1
        have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                    (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons]
        have h1 : 1 * (st1.length + 2) ≤ (rest.length + 1) * (st1.length + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    | none =>
      dsimp only
      have hb_nil : b = [] := (splitLast_none_iff b).mp hsp
      subst hb_nil
      have hsub := ih st (lvl + 2) (by omega) hwf hint hrest
      rcases hcall : popRightOneBlk st (lvl + 2) rest with ⟨st1, rest1, optBlk, w1⟩
      rw [hcall] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hrest1, hopt1, hw1⟩
      cases hopt : optBlk with
      | none =>
        rw [hopt] at hopt1
        have hev_nil : expandLeftEven st ([] :: rest) = [] := by
          unfold expandLeftEven expandLeftOdd
          change ((expandLeftEven st rest).flatMap (blkChildren st) ++ []).flatMap (expandOne st) = []
          rw [hopt1.1]; rfl
        have hinv_new : LeftBucketsInv st1 B u_opt lvl ([] :: rest1) := by
          refine ⟨fun _ h => False.elim (by cases h), by simp, ?_, hrest1, ?_⟩
          · have hodd_nil : expandLeftOdd st1 ([] :: rest1) = [] :=
              expandLeftOdd_allEmpty st1 ([] :: rest1) (by simp [isAllEmpty, hopt1.2])
            rw [hodd_nil]
            exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩
          · intro hne; simp [isAllEmpty, hopt1.2] at hne
        have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                    (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hinv_new,
          ⟨hev_nil, by simp [isAllEmpty, hopt1.2]⟩, by simp only [List.length_cons]; omega⟩
      | some blk =>
        dsimp only
        rw [hopt] at hopt1
        have hrest_ne : isAllEmpty rest = false := by
          cases he : isAllEmpty rest with
          | false => rfl
          | true =>
            have h0 : expandLeftEven st rest = [] := by
              unfold expandLeftEven; rw [expandLeftOdd_allEmpty st rest he]; rfl
            rw [h0] at hopt1; have := congrArg List.length hopt1; simp only [List.length_nil, List.length_append, List.length_singleton] at this; omega
        have hrest_ne_all : isAllEmpty ([] :: rest) = false := by simp [isAllEmpty, hrest_ne]
        rcases hpref hrest_ne_all with ⟨u, huopt, hcb, hlv, suff, hsuff⟩
        have hblk_ch_2_11 : 2 ≤ (blkChildren st1 blk).length ∧ (blkChildren st1 blk).length ≤ 11 := by
          cases rest with
          | nil => simp [isAllEmpty] at hrest_ne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hpref_r⟩
            rcases hpref_r hrest_ne with ⟨u', huopt', hcb', hlv', suff', hsuff'⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) u' := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hsuff'
              rw [hsuff', hopt1]
              exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
            have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) u' hcb'.1.1 (by omega) blk hmem_blk).1
            rw [storeExtends_blkChildren hext1 hblt]
            exact hcb'.2 lvl (by omega) hodd blk hmem_blk
        -- Rewrite expandLeftOdd st ([] :: rest) using hopt1!
        have hblk_rest_ext : (expandLeftEven st rest).flatMap (blkChildren st) =
                             (expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk := by
          have heq1 : (expandLeftEven st rest).flatMap (blkChildren st) =
                      (expandLeftEven st rest).flatMap (blkChildren st1) := by
            cases rest with
            | nil => simp [isAllEmpty] at hrest_ne
            | cons b2 r2 =>
              apply flatMap_congr; intro x hx
              rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
              rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
              have hrget' : st[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
              have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
              unfold expandOne at hxr; rw [hrget] at hxr
              rw [List.eq_of_mem_replicate hxr]
              exact (storeExtends_blkChildren hext1 (Nat.lt_trans hwf_r.1 hrlt)).symm
          rw [heq1, hopt1, List.flatMap_append, List.flatMap_singleton]
        have hodd_decomp : expandLeftOdd st ([] :: rest) =
                           (expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk := by
          unfold expandLeftOdd
          change (expandLeftEven st rest).flatMap (blkChildren st) ++ [] = _
          rw [List.append_nil, hblk_rest_ext]
        have hprop1_all : ProperRunList st1 lvl ((expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk) := by
          rw [← hodd_decomp]; exact properRunList_extends hext1 hprop
        have hch_ne : blkChildren st1 blk ≠ [] := by
          intro h; rw [h] at hblk_ch_2_11; simp at hblk_ch_2_11
        cases hsp2 : splitLast (blkChildren st1 blk) with
        | none => exact False.elim (hch_ne ((splitLast_none_iff _).mp hsp2))
        | some p2 =>
          rcases p2 with ⟨chInit, rLast⟩
          dsimp only
          have hch_eq : blkChildren st1 blk = chInit ++ [rLast] := splitLast_some_spec hsp2
          have hrl_mem1 : rLast ∈ (expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk := by
            rw [hch_eq]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
          rcases hprop1_all.1 rLast hrl_mem1 with ⟨c, cnt, len, hrlt1, hrget1, hcnt⟩
          have hrc1 : runChild st1 rLast = c := by unfold runChild; rw [hrget1]
          have hrn1 : runCnt st1 rLast = cnt := by unfold runCnt; rw [hrget1]
          have hexp_r1 : expandOne st1 rLast = List.replicate cnt c := by unfold expandOne; rw [hrget1]
          have hexp_old_eq : expandLeftEven st ([] :: rest) =
                             ((expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk).flatMap (expandOne st1) := by
            unfold expandLeftEven
            rw [hodd_decomp]
            apply flatMap_congr; intro x hx
            rw [← hodd_decomp] at hx
            rcases hprop.1 x hx with ⟨_, _, _, hxlt, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
          by_cases hcnt1 : runCnt st1 rLast ≤ 1
          · rw [if_pos hcnt1]
            have hcnt_eq1 : cnt = 1 := by omega
            have hev_eq : expandLeftEven st ([] :: rest) = expandLeftEven st1 (chInit :: rest1) ++ [c] := by
              rw [hexp_old_eq, hch_eq, ← List.append_assoc, List.flatMap_append, List.flatMap_singleton, hexp_r1, hcnt_eq1]
              rfl
            have hprop_new : ProperRunList st1 lvl (expandLeftOdd st1 (chInit :: rest1)) := by
              rw [hch_eq, ← List.append_assoc] at hprop1_all
              exact properRunList_prefix hprop1_all
            have hbv_new : ValidRunList st1 lvl chInit := fun x hx =>
              hprop1_all.1 x (List.mem_append_right _ (by rw [hch_eq]; exact List.mem_append_left [rLast] hx))
            have hinv_new : LeftBucketsInv st1 B u_opt lvl (chInit :: rest1) := by
              refine ⟨hbv_new, by rw [hch_eq] at hblk_ch_2_11; simp at hblk_ch_2_11; omega, hprop_new, hrest1, ?_⟩
              intro _
              exact ⟨u, huopt, canonRootBounded_extends hwf hext1 hcb,
                by rw [storeExtends_nodeLvl hext1 hcb.1.1]; exact hlv, [c] ++ suff,
                by rw [nodeExpToLvl_extends hwf hext1 (lvl - 1) hcb.1.1, hsuff, hev_eq, List.append_assoc]⟩
            have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                        (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
              rw [Nat.add_mul, Nat.one_mul]
            refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hinv_new,
              by rw [hrc1]; exact hev_eq, by simp only [List.length_cons]; omega⟩
          · rw [if_neg hcnt1]
            have hcnt_gt1 : 1 < cnt := by omega
            have hwf_r1 := hwf1 rLast hrlt1
            have hrget1' : st1[rLast]'hrlt1 = .run lvl c cnt len :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt1]; exact hrget1)
            rw [hrget1'] at hwf_r1
            have hvn : ValidNewNode st1 (.run lvl (runChild st1 rLast) (runCnt st1 rLast - 1)
                ((runCnt st1 rLast - 1) * nodeLen st1 (runChild st1 rLast))) := by
              rw [hrc1, hrn1]
              exact ⟨Nat.lt_trans hwf_r1.1 hrlt1, by omega, hodd, hwf_r1.2.2.2.1, rfl⟩
            have hmk := intern_spec st1 _ hwf1 hint1 hvn
            rcases hmk_eq : mkRun st1 lvl (runChild st1 rLast) (runCnt st1 rLast - 1) with ⟨st2, rNew, w2⟩
            have hmk_un : intern st1 (.run lvl (runChild st1 rLast) (runCnt st1 rLast - 1)
                ((runCnt st1 rLast - 1) * nodeLen st1 (runChild st1 rLast))) = (st2, rNew, w2) := hmk_eq
            rw [hmk_un] at hmk; dsimp only at hmk
            rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hrnlt2, hrnget2, hw2⟩
            have hrc_new : runChild st2 rNew = runChild st2 rLast := by
              rw [storeExtends_runChild hext2 hrlt1]; simp only [runChild, hrnget2]
            have hexp_rnew : expandOne st2 rNew = List.replicate (cnt - 1) c := by
              unfold expandOne; rw [hrnget2, hrc1, hrn1]
            have hrest2 := leftBucketsInv_extends hwf1 hext2 (by omega) hrest1
            have hblk_rest1_eq : (expandLeftEven st2 rest1).flatMap (blkChildren st2) =
                                 (expandLeftEven st1 rest1).flatMap (blkChildren st1) := by
              rw [expandLeftEven_extends hwf1 hext2 (by omega) hrest1]
              cases rest1 with
              | nil => rfl
              | cons b3 r3 =>
                apply flatMap_congr; intro x hx
                rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
                rcases hrest1.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hr3lt, hr3get, _⟩
                have hr3get' : st1[r]'hr3lt = .run (lvl + 2) rc rcnt rlen :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hr3lt]; exact hr3get)
                have hwf3 := hwf1 r hr3lt; rw [hr3get'] at hwf3
                unfold expandOne at hxr; rw [hr3get] at hxr
                rw [List.eq_of_mem_replicate hxr]
                exact storeExtends_blkChildren hext2 (Nat.lt_trans hwf3.1 hr3lt)
            have hprop2_ext := properRunList_extends hext2 hprop1_all
            have hprop_new : ProperRunList st2 lvl (expandLeftOdd st2 ((chInit ++ [rNew]) :: rest1)) := by
              unfold expandLeftOdd
              rw [← List.append_assoc]
              change ProperRunList st2 lvl (((expandLeftEven st2 rest1).flatMap (blkChildren st2) ++ chInit) ++ [rNew])
              rw [hblk_rest1_eq]
              rw [hch_eq, ← List.append_assoc] at hprop2_ext
              exact properRunList_replace_last hprop2_ext
                ⟨runChild st1 rLast, runCnt st1 rLast - 1, _, hrnlt2, hrnget2, by omega⟩ hrc_new
            have hev_eq : expandLeftEven st ([] :: rest) = expandLeftEven st2 ((chInit ++ [rNew]) :: rest1) ++ [c] := by
              have hexp_pref2 : ((expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ chInit).flatMap (expandOne st2) =
                                ((expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ chInit).flatMap (expandOne st1) := by
                apply flatMap_congr; intro x hx
                have hmem : x ∈ (expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk := by
                  rw [hch_eq, ← List.append_assoc]; exact List.mem_append_left [rLast] hx
                rcases hprop1_all.1 x hmem with ⟨_, _, _, hxlt, _, _⟩
                unfold expandOne; rw [storeExtends_getElem? hext2 hxlt]
              change expandLeftEven st ([] :: rest) =
                (((expandLeftEven st2 rest1).flatMap (blkChildren st2) ++ (chInit ++ [rNew])).flatMap (expandOne st2)) ++ [c]
              rw [hblk_rest1_eq, ← List.append_assoc, List.flatMap_append, List.flatMap_singleton, hexp_pref2,
                  hexp_old_eq, hch_eq, ← List.append_assoc, List.flatMap_append, List.flatMap_singleton,
                  hexp_r1, hexp_rnew, List.append_assoc]
              congr 1
              rw [show cnt = (cnt - 1) + 1 by omega, list_replicate_add]; rfl
            have hbv_new : ValidRunList st2 lvl (chInit ++ [rNew]) := fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact validRunList_extends hext2 (fun y hy => hprop1_all.1 y (List.mem_append_right _ hy)) x
                  (by rw [hch_eq]; exact List.mem_append_left [rLast] h1)
              · simp only [List.mem_singleton] at h2; subst h2
                exact ⟨runChild st1 rLast, runCnt st1 rLast - 1, _, hrnlt2, hrnget2, by omega⟩
            have hext12 := storeExtends_trans hext1 hext2
            have hinv_new : LeftBucketsInv st2 B u_opt lvl ((chInit ++ [rNew]) :: rest1) := by
              refine ⟨hbv_new, by rw [hch_eq] at hblk_ch_2_11; simp at hblk_ch_2_11 ⊢; omega, hprop_new, hrest2, ?_⟩
              intro _
              exact ⟨u, huopt, canonRootBounded_extends hwf hext12 hcb,
                by rw [storeExtends_nodeLvl hext12 hcb.1.1]; exact hlv, [c] ++ suff,
                by rw [nodeExpToLvl_extends hwf hext12 (lvl - 1) hcb.1.1, hsuff, hev_eq, List.append_assoc]⟩
            have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
            have hmul1 : (rest.length + 1) * (st1.length + 2) ≤ (rest.length + 1) * (st2.length + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            have hmul2 : (rest.length + 1 + 1) * (st2.length + 2) =
                         (rest.length + 1) * (st2.length + 2) + (st2.length + 2) := by
              rw [Nat.add_mul, Nat.one_mul]
            refine ⟨hwf2, hint2, hext12, by simp; omega, by simp [hrlen1], hinv_new,
              by rw [hrc1]; exact hev_eq, by simp only [List.length_cons]; omega⟩

/-- Pop up to `k` level-`(lvl - 1)` elements from the right of left bucket stack `L` (in left-to-right order). -/
def popRightKBlks (st : DetLCStore) (lvl : Nat) :
    Nat → List (List Nat) → DetLCStore × List (List Nat) × List Nat × Nat
  | 0, L => (st, L, [], 1)
  | k + 1, L =>
    let (st1, L1, optC, w1) := popRightOneBlk st lvl L
    match optC with
    | none => (st1, L1, [], w1 + 1)
    | some c =>
      let (st2, L2, rest, w2) := popRightKBlks st1 lvl k L1
      (st2, L2, rest ++ [c], w1 + w2 + 1)

theorem popRightKBlks_spec (st : DetLCStore) (B : Nat) (u_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (k : Nat) (L : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : LeftBucketsInv st B u_opt lvl L) :
    let res := popRightKBlks st lvl k L
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + k * L.length ∧
    res.2.1.length = L.length ∧
    LeftBucketsInv res.1 B u_opt lvl res.2.1 ∧
    expandLeftEven st L = expandLeftEven res.1 res.2.1 ++ res.2.2.1 ∧
    res.2.2.1.length ≤ k ∧
    (isAllEmpty res.2.1 = false → res.2.2.1.length = k) ∧
    res.2.2.2 ≤ (k + 1) * (L.length + 1) * (res.1.length + 3) := by
  induction k generalizing st L with
  | zero =>
    simp only [popRightKBlks, Nat.zero_mul, Nat.add_zero, List.append_nil, List.length_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, trivial, hinv, trivial, Nat.le_refl _, fun _ => trivial, ?_⟩
    have c := Nat.mul_le_mul (by omega : 1 ≤ L.length + 1) (by omega : 3 ≤ st.length + 3)
    simpa using Nat.le_trans (by decide : 1 ≤ 1 * 3) c
  | succ k' ih =>
    have h1 := popRightOneBlk_spec st B u_opt lvl hodd L hwf hint hinv
    rcases hcall1 : popRightOneBlk st lvl L with ⟨st1, L1, optC, w1⟩
    rw [hcall1] at h1; dsimp only at h1
    rcases h1 with ⟨hwf1, hint1, hext1, hlen1, hLlen1, hinv1, hopt1, hw1⟩
    unfold popRightKBlks; rw [hcall1]; dsimp only
    cases hopt : optC with
    | none =>
      dsimp only
      rw [hopt] at hopt1
      have hev1 : expandLeftEven st1 L1 = [] := by
        unfold expandLeftEven; rw [expandLeftOdd_allEmpty st1 L1 hopt1.2]; rfl
      refine ⟨hwf1, hint1, hext1, by rw [Nat.succ_mul]; omega, hLlen1, hinv1,
        by rw [hopt1.1, hev1]; rfl, by simp, fun hne => False.elim (by rw [hopt1.2] at hne; cases hne), ?_⟩
      have hmul : (k' + 1 + 1) * (L.length + 1) * (st1.length + 3) ≥ (L.length + 1) * (st1.length + 2) + 1 := by
        have h2 : 2 ≤ k' + 1 + 1 := by omega
        have ha : 2 * (L.length + 1) ≤ (k' + 1 + 1) * (L.length + 1) := Nat.mul_le_mul_right _ h2
        have hb : 2 * (L.length + 1) * (st1.length + 3) ≤ (k' + 1 + 1) * (L.length + 1) * (st1.length + 3) :=
          Nat.mul_le_mul_right _ ha
        have hc : 2 * (L.length + 1) * (st1.length + 3) =
                  (L.length + 1) * (st1.length + 3) + (L.length + 1) * (st1.length + 3) := by
          rw [Nat.two_mul, Nat.add_mul]
        have hd : (L.length + 1) * (st1.length + 2) ≤ (L.length + 1) * (st1.length + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        have he : 1 ≤ (L.length + 1) * (st1.length + 3) :=
          Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
        omega
      omega
    | some c =>
      rw [hopt] at hopt1
      have hsub := ih st1 L1 hwf1 hint1 hinv1
      rcases hcall2 : popRightKBlks st1 lvl k' L1 with ⟨st2, L2, rest, w2⟩
      rw [hcall2] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hLlen2, hinv2, hev2, hrlen2, hne2, hw2⟩
      have hev_all : expandLeftEven st L = expandLeftEven st2 L2 ++ (rest ++ [c]) := by
        rw [hopt1, hev2, List.append_assoc]
      have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
      have hmul_step : (k' + 1 + 1) * (L.length + 1) * (st2.length + 3) =
                       (k' + 1) * (L.length + 1) * (st2.length + 3) + (L.length + 1) * (st2.length + 3) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hmul_slack : (L.length + 1) * (st1.length + 2) + 1 ≤ (L.length + 1) * (st2.length + 3) := by
        have hstep : (L.length + 1) * (st2.length + 3) = (L.length + 1) * (st2.length + 2) + (L.length + 1) := by
          rw [show st2.length + 3 = (st2.length + 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
        have hm : (L.length + 1) * (st1.length + 2) ≤ (L.length + 1) * (st2.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2,
        by rw [hLlen1] at hlen2; rw [Nat.succ_mul]; omega,
        by rw [hLlen2, hLlen1], hinv2, hev_all, by simp; omega,
        fun hne => by simp [hne2 hne],
        by rw [hLlen1] at hw2; omega⟩

/-- Extract the bottom bucket of level-`lvl` runs from left bucket stack `L` (unfolding 1 block if bucket 0 is empty),
    returning `(st', L_hi_next, lRuns, work)` where `L_hi_next` starts at level `lvl + 2`! -/
def extractBottomLeft (st : DetLCStore) (lvl : Nat) :
    List (List Nat) → DetLCStore × List (List Nat) × List Nat × Nat
  | [] => (st, [], [], 1)
  | b :: rest =>
    if !b.isEmpty then
      (st, rest, b, 1)
    else
      let (st1, rest1, optBlk, w1) := popRightOneBlk st (lvl + 2) rest
      match optBlk with
      | none => (st1, [], [], w1 + 1)
      | some blk => (st1, rest1, blkChildren st1 blk, w1 + 1)

theorem extractBottomLeft_spec (st : DetLCStore) (B : Nat) (u_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (L : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : LeftBucketsInv st B u_opt lvl L) :
    let res := extractBottomLeft st lvl L
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + L.length ∧
    res.2.1.length ≤ L.length ∧
    LeftBucketsInv res.1 B u_opt (lvl + 2) res.2.1 ∧
    ValidRunList res.1 lvl res.2.2.1 ∧
    res.2.2.1.length ≤ 11 ∧
    expandLeftOdd st L = (expandLeftEven res.1 res.2.1).flatMap (blkChildren res.1) ++ res.2.2.1 ∧
    (expandLeftOdd st L ≠ [] → res.2.2.1 ≠ []) ∧
    res.2.2.2 ≤ (L.length + 1) * (res.1.length + 2) := by
  cases L with
  | nil =>
    simp only [extractBottomLeft, expandLeftOdd, expandLeftEven, List.length_nil, List.flatMap_nil, List.append_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, Nat.le_refl _, trivial,
      fun _ h => False.elim (by cases h), by omega, trivial, fun h => False.elim (h rfl), by omega⟩
  | cons b rest =>
    rcases hinv with ⟨hbv, hblen, hprop, hrest, _⟩
    unfold extractBottomLeft
    cases b with
    | cons x xt =>
      simp only [List.isEmpty_cons, Bool.not_false, ite_true]
      refine ⟨hwf, hint, storeExtends_refl st, by simp, by simp, hrest,
        hbv, hblen, rfl, (fun _ h => by cases h), ?_⟩
      simp only [List.length_cons]
      exact Nat.le_trans (by decide : 1 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      have h1 := popRightOneBlk_spec st B u_opt (lvl + 2) (by omega) rest hwf hint hrest
      rcases hcall : popRightOneBlk st (lvl + 2) rest with ⟨st1, rest1, optBlk, w1⟩
      rw [hcall] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hrest1, hopt1, hw1⟩
      have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                  (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hopt : optBlk with
      | none =>
        dsimp only
        rw [hopt] at hopt1
        have hodd_nil : expandLeftOdd st ([] :: rest) = [] := by
          unfold expandLeftOdd
          change (expandLeftEven st rest).flatMap (blkChildren st) ++ [] = []
          rw [hopt1.1]; rfl
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp, trivial,
          fun _ h => False.elim (by cases h), by omega, by rw [hodd_nil]; rfl,
          fun hne => False.elim (hne hodd_nil), by simp only [List.length_cons]; omega⟩
      | some blk =>
        dsimp only
        rw [hopt] at hopt1
        have hrest_ne : isAllEmpty rest = false := by
          cases he : isAllEmpty rest with
          | false => rfl
          | true =>
            have h0 : expandLeftEven st rest = [] := by
              unfold expandLeftEven; rw [expandLeftOdd_allEmpty st rest he]; rfl
            rw [h0] at hopt1; have := congrArg List.length hopt1; simp only [List.length_nil, List.length_append, List.length_singleton] at this; omega
        have hblk_2_11 : 2 ≤ (blkChildren st1 blk).length ∧ (blkChildren st1 blk).length ≤ 11 := by
          cases rest with
          | nil => simp [isAllEmpty] at hrest_ne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hpref_r⟩
            rcases hpref_r hrest_ne with ⟨u', _, hcb', hlv', _, hsuff'⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) u' := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hsuff'
              rw [hsuff', hopt1]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
            have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) u' hcb'.1.1 (by omega) blk hmem_blk).1
            rw [storeExtends_blkChildren hext1 hblt]
            exact hcb'.2 lvl (by omega) hodd blk hmem_blk
        have hodd_eq : expandLeftOdd st ([] :: rest) =
                       (expandLeftEven st1 rest1).flatMap (blkChildren st1) ++ blkChildren st1 blk := by
          unfold expandLeftOdd
          change (expandLeftEven st rest).flatMap (blkChildren st) ++ [] = _
          rw [List.append_nil]
          have heq1 : (expandLeftEven st rest).flatMap (blkChildren st) =
                      (expandLeftEven st rest).flatMap (blkChildren st1) := by
            cases rest with
            | nil => simp [isAllEmpty] at hrest_ne
            | cons b2 r2 =>
              apply flatMap_congr; intro x hx
              rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
              rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
              have hrget' : st[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
              have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
              unfold expandOne at hxr; rw [hrget] at hxr
              rw [List.eq_of_mem_replicate hxr]
              exact (storeExtends_blkChildren hext1 (Nat.lt_trans hwf_r.1 hrlt)).symm
          rw [heq1, hopt1, List.flatMap_append, List.flatMap_singleton]
        have hval_ch : ValidRunList st1 lvl (blkChildren st1 blk) := fun u hu =>
          (properRunList_extends hext1 hprop).1 u (by rw [hodd_eq]; exact List.mem_append_right _ hu)
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hrest1, hval_ch,
          hblk_2_11.2, hodd_eq,
          fun _ hnil => by rw [hnil] at hblk_2_11; simp only [List.length_nil] at hblk_2_11; omega,
          by simp only [List.length_cons]; omega⟩

/-- Pop the leftmost level-`(lvl - 1)` element from a right bucket stack starting at odd level `lvl`. -/
def popLeftOneBlk (st : DetLCStore) (lvl : Nat) :
    List (List Nat) → DetLCStore × Option Nat × List (List Nat) × Nat
  | [] => (st, none, [], 1)
  | b :: rest =>
    match b with
    | rFirst :: bTail =>
      let c := runChild st rFirst
      let cnt := runCnt st rFirst
      if cnt ≤ 1 then
        (st, some c, bTail :: rest, 1)
      else
        let (st1, rNew, w1) := mkRun st lvl c (cnt - 1)
        (st1, some c, (rNew :: bTail) :: rest, w1 + 1)
    | [] =>
      let (st1, optBlk, rest1, w1) := popLeftOneBlk st (lvl + 2) rest
      match optBlk with
      | none => (st1, none, [] :: rest1, w1 + 1)
      | some blk =>
        match blkChildren st1 blk with
        | rFirst :: chTail =>
          let c := runChild st1 rFirst
          let cnt := runCnt st1 rFirst
          if cnt ≤ 1 then
            (st1, some c, chTail :: rest1, w1 + 1)
          else
            let (st2, rNew, w2) := mkRun st1 lvl c (cnt - 1)
            (st2, some c, (rNew :: chTail) :: rest1, w1 + w2 + 1)
        | [] => (st1, none, [] :: rest1, w1 + 1)

theorem popLeftOneBlk_spec (st : DetLCStore) (B : Nat) (v_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (R : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : RightBucketsInv st B v_opt lvl R) :
    let res := popLeftOneBlk st lvl R
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + R.length ∧
    res.2.2.1.length = R.length ∧
    RightBucketsInv res.1 B v_opt lvl res.2.2.1 ∧
    (match res.2.1 with
     | none => expandRightEven st R = [] ∧ isAllEmpty res.2.2.1 = true
     | some c => expandRightEven st R = c :: expandRightEven res.1 res.2.2.1) ∧
    res.2.2.2 ≤ (R.length + 1) * (res.1.length + 2) := by
  induction R generalizing st lvl with
  | nil =>
    simp only [popLeftOneBlk, List.length_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, trivial, trivial, ⟨rfl, rfl⟩, by omega⟩
  | cons b rest ih =>
    rcases hinv with ⟨hbv, hblen, hprop, hrest, hsuff⟩
    unfold popLeftOneBlk
    cases b with
    | cons rFirst bTail =>
      dsimp only
      rcases hbv rFirst List.mem_cons_self with ⟨c, cnt, len, hrlt, hrget, hcnt⟩
      have hrc : runChild st rFirst = c := by unfold runChild; rw [hrget]
      have hrn : runCnt st rFirst = cnt := by unfold runCnt; rw [hrget]
      have hexp_r : expandOne st rFirst = List.replicate cnt c := by unfold expandOne; rw [hrget]
      by_cases hcnt1 : runCnt st rFirst ≤ 1
      · rw [if_pos hcnt1]
        have hcnt_eq1 : cnt = 1 := by omega
        have hev_eq : expandRightEven st ((rFirst :: bTail) :: rest) = c :: expandRightEven st (bTail :: rest) := by
          unfold expandRightEven expandRightOdd
          simp only [List.cons_append, List.flatMap_cons, hexp_r, hcnt_eq1, List.replicate, List.nil_append]
        have hprop_new : ProperRunList st lvl (expandRightOdd st (bTail :: rest)) := by
          unfold expandRightOdd at hprop ⊢
          have : rFirst :: (bTail ++ (expandRightEven st rest).flatMap (blkChildren st)) =
                 [rFirst] ++ (bTail ++ (expandRightEven st rest).flatMap (blkChildren st)) := rfl
          change ProperRunList st lvl ([rFirst] ++ (bTail ++ (expandRightEven st rest).flatMap (blkChildren st))) at hprop
          exact properRunList_suffix hprop
        have hbv_new : ValidRunList st lvl bTail := fun u hu => hbv u (List.mem_cons_of_mem _ hu)
        have hinv_new : RightBucketsInv st B v_opt lvl (bTail :: rest) := by
          refine ⟨hbv_new, by simp only [List.length_cons] at hblen; omega, hprop_new, hrest, ?_⟩
          intro _
          rcases hsuff (by simp [isAllEmpty]) with ⟨v, hvopt, hcb, hlv, pref, hpref⟩
          exact ⟨v, hvopt, hcb, hlv, pref ++ [c], by rw [hpref, hev_eq, List.append_assoc]; rfl⟩
        refine ⟨hwf, hint, storeExtends_refl st, by simp, rfl, hinv_new, by rw [hrc]; exact hev_eq, ?_⟩
        simp only [List.length_cons]
        exact Nat.le_trans (by decide : 1 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
      · rw [if_neg hcnt1]
        have hcnt_gt1 : 1 < cnt := by omega
        have hwf_r := hwf rFirst hrlt
        have hrget' : st[rFirst]'hrlt = .run lvl c cnt len :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
        rw [hrget'] at hwf_r
        have hvn : ValidNewNode st (.run lvl (runChild st rFirst) (runCnt st rFirst - 1)
            ((runCnt st rFirst - 1) * nodeLen st (runChild st rFirst))) := by
          rw [hrc, hrn]
          exact ⟨Nat.lt_trans hwf_r.1 hrlt, by omega, hodd, hwf_r.2.2.2.1, rfl⟩
        have hmk := intern_spec st _ hwf hint hvn
        rcases hmk_eq : mkRun st lvl (runChild st rFirst) (runCnt st rFirst - 1) with ⟨st1, rNew, w1⟩
        have hmk_un : intern st (.run lvl (runChild st rFirst) (runCnt st rFirst - 1)
            ((runCnt st rFirst - 1) * nodeLen st (runChild st rFirst))) = (st1, rNew, w1) := hmk_eq
        rw [hmk_un] at hmk; dsimp only at hmk
        rcases hmk with ⟨hwf1, hint1, hext1, hlen1, hrnlt1, hrnget1, hw1⟩
        have hrc_new : runChild st1 rNew = runChild st1 rFirst := by
          rw [storeExtends_runChild hext1 hrlt]; simp only [runChild, hrnget1]
        have hexp_rnew : expandOne st1 rNew = List.replicate (cnt - 1) c := by
          unfold expandOne; rw [hrnget1, hrc, hrn]
        have hrest1 := rightBucketsInv_extends hwf hext1 (B := B) (v_opt := v_opt) (lvl := lvl + 2) (by omega) hrest
        have hblk_rest_eq : (expandRightEven st1 rest).flatMap (blkChildren st1) =
                            (expandRightEven st rest).flatMap (blkChildren st) := by
          rw [expandRightEven_extends hwf hext1 (by omega) hrest]
          cases rest with
          | nil => rfl
          | cons b2 r2 =>
            apply flatMap_congr; intro blk hblk
            rcases List.mem_flatMap.mp hblk with ⟨r, hr, hbr⟩
            rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hr2lt, hr2get, _⟩
            have hr2get' : st[r]'hr2lt = .run (lvl + 2) rc rcnt rlen :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hr2lt]; exact hr2get)
            have hwf2 := hwf r hr2lt; rw [hr2get'] at hwf2
            unfold expandOne at hbr; rw [hr2get] at hbr
            rw [List.eq_of_mem_replicate hbr]
            exact storeExtends_blkChildren hext1 (Nat.lt_trans hwf2.1 hr2lt)
        have hprop_ext := properRunList_extends hext1 hprop
        have hprop_new : ProperRunList st1 lvl (expandRightOdd st1 ((rNew :: bTail) :: rest)) := by
          change ProperRunList st1 lvl (rNew :: (bTail ++ (expandRightEven st1 rest).flatMap (blkChildren st1)))
          rw [hblk_rest_eq]
          exact properRunList_replace_head hprop_ext
            ⟨runChild st rFirst, runCnt st rFirst - 1, _, hrnlt1, hrnget1, by omega⟩ hrc_new
        have hev_eq : expandRightEven st ((rFirst :: bTail) :: rest) = c :: expandRightEven st1 ((rNew :: bTail) :: rest) := by
          have hexp_tail : (bTail ++ (expandRightEven st rest).flatMap (blkChildren st)).flatMap (expandOne st1) =
                           (bTail ++ (expandRightEven st rest).flatMap (blkChildren st)).flatMap (expandOne st) := by
            apply flatMap_congr; intro u hu
            have hmem : u ∈ expandRightOdd st ((rFirst :: bTail) :: rest) := List.mem_cons_of_mem _ hu
            rcases hprop.1 u hmem with ⟨_, _, _, hult, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext1 hult]
          change (rFirst :: (bTail ++ (expandRightEven st rest).flatMap (blkChildren st))).flatMap (expandOne st) =
                 c :: (rNew :: (bTail ++ (expandRightEven st1 rest).flatMap (blkChildren st1))).flatMap (expandOne st1)
          rw [hblk_rest_eq, List.flatMap_cons, List.flatMap_cons, hexp_tail, hexp_r, hexp_rnew]
          rw [show cnt = 1 + (cnt - 1) by omega, list_replicate_add]
          simp [List.replicate]
        have hbv_new : ValidRunList st1 lvl (rNew :: bTail) := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | h2
          · exact ⟨runChild st rFirst, runCnt st rFirst - 1, _, hrnlt1, hrnget1, by omega⟩
          · exact validRunList_extends hext1 hbv u (List.mem_cons_of_mem _ h2)
        have hinv_new : RightBucketsInv st1 B v_opt lvl ((rNew :: bTail) :: rest) := by
          refine ⟨hbv_new, hblen, hprop_new, hrest1, ?_⟩
          intro _
          rcases hsuff (by simp [isAllEmpty]) with ⟨v, hvopt, hcb, hlv, pref, hpref⟩
          exact ⟨v, hvopt, canonRootBounded_extends hwf hext1 hcb,
            by rw [storeExtends_nodeLvl hext1 hcb.1.1]; exact hlv, pref ++ [c],
            by rw [nodeExpToLvl_extends hwf hext1 (lvl - 1) hcb.1.1, hpref, hev_eq, List.append_assoc]; rfl⟩
        have hle01 : st.length ≤ st1.length := storeExtends_length_le hext1
        have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                    (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h1 : 1 * (st1.length + 2) ≤ (rest.length + 1) * (st1.length + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨hwf1, hint1, hext1, by simp; omega, rfl, hinv_new, by rw [hrc]; exact hev_eq,
          by simp only [List.length_cons]; omega⟩
    | nil =>
      dsimp only
      have hsub := ih st (lvl + 2) (by omega) hwf hint hrest
      rcases hcall : popLeftOneBlk st (lvl + 2) rest with ⟨st1, optBlk, rest1, w1⟩
      rw [hcall] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hrest1, hopt1, hw1⟩
      cases hopt : optBlk with
      | none =>
        rw [hopt] at hopt1
        have hev_nil : expandRightEven st ([] :: rest) = [] := by
          unfold expandRightEven expandRightOdd
          change ([] ++ (expandRightEven st rest).flatMap (blkChildren st)).flatMap (expandOne st) = []
          rw [hopt1.1]; rfl
        have hinv_new : RightBucketsInv st1 B v_opt lvl ([] :: rest1) := by
          refine ⟨fun _ h => False.elim (by cases h), by simp, ?_, hrest1, ?_⟩
          · have hodd_nil : expandRightOdd st1 ([] :: rest1) = [] :=
              expandRightOdd_allEmpty st1 ([] :: rest1) (by simp [isAllEmpty, hopt1.2])
            rw [hodd_nil]
            exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩
          · intro hne; simp [isAllEmpty, hopt1.2] at hne
        have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                    (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hinv_new,
          ⟨hev_nil, by simp [isAllEmpty, hopt1.2]⟩, by simp only [List.length_cons]; omega⟩
      | some blk =>
        dsimp only
        rw [hopt] at hopt1
        have hrest_ne : isAllEmpty rest = false := by
          cases he : isAllEmpty rest with
          | false => rfl
          | true =>
            have h0 : expandRightEven st rest = [] := by
              unfold expandRightEven; rw [expandRightOdd_allEmpty st rest he]; rfl
            rw [h0] at hopt1; cases hopt1
        have hrest_ne_all : isAllEmpty ([] :: rest) = false := by simp [isAllEmpty, hrest_ne]
        rcases hsuff hrest_ne_all with ⟨v, hvopt, hcb, hlv, pref, hpref⟩
        have hblk_ch_2_11 : 2 ≤ (blkChildren st1 blk).length ∧ (blkChildren st1 blk).length ≤ 11 := by
          cases rest with
          | nil => simp [isAllEmpty] at hrest_ne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hsuff_r⟩
            rcases hsuff_r hrest_ne with ⟨v', _, hcb', hlv', _, hpref'⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) v' := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hpref'
              rw [hpref', hopt1]; exact List.mem_append_right _ List.mem_cons_self
            have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) v' hcb'.1.1 (by omega) blk hmem_blk).1
            rw [storeExtends_blkChildren hext1 hblt]
            exact hcb'.2 lvl (by omega) hodd blk hmem_blk
        have hodd_decomp : expandRightOdd st ([] :: rest) =
                           blkChildren st1 blk ++ (expandRightEven st1 rest1).flatMap (blkChildren st1) := by
          unfold expandRightOdd
          change [] ++ (expandRightEven st rest).flatMap (blkChildren st) = _
          rw [List.nil_append]
          have heq1 : (expandRightEven st rest).flatMap (blkChildren st) =
                      (expandRightEven st rest).flatMap (blkChildren st1) := by
            cases rest with
            | nil => simp [isAllEmpty] at hrest_ne
            | cons b2 r2 =>
              apply flatMap_congr; intro x hx
              rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
              rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
              have hrget' : st[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
              have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
              unfold expandOne at hxr; rw [hrget] at hxr
              rw [List.eq_of_mem_replicate hxr]
              exact (storeExtends_blkChildren hext1 (Nat.lt_trans hwf_r.1 hrlt)).symm
          rw [heq1, hopt1, List.flatMap_cons]
        have hprop1_all : ProperRunList st1 lvl (blkChildren st1 blk ++ (expandRightEven st1 rest1).flatMap (blkChildren st1)) := by
          rw [← hodd_decomp]; exact properRunList_extends hext1 hprop
        have hexp_old_eq : expandRightEven st ([] :: rest) =
                           (blkChildren st1 blk ++ (expandRightEven st1 rest1).flatMap (blkChildren st1)).flatMap (expandOne st1) := by
          unfold expandRightEven; rw [hodd_decomp]
          apply flatMap_congr; intro x hx
          rw [← hodd_decomp] at hx
          rcases hprop.1 x hx with ⟨_, _, _, hxlt, _, _⟩
          unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
        cases hch : blkChildren st1 blk with
        | nil => rw [hch] at hblk_ch_2_11; exact False.elim (by simp at hblk_ch_2_11)
        | cons rFirst chTail =>
          dsimp only
          rw [hch] at hblk_ch_2_11 hprop1_all hexp_old_eq
          rcases hprop1_all.1 rFirst List.mem_cons_self with ⟨c, cnt, len, hrlt1, hrget1, hcnt⟩
          have hrc1 : runChild st1 rFirst = c := by unfold runChild; rw [hrget1]
          have hrn1 : runCnt st1 rFirst = cnt := by unfold runCnt; rw [hrget1]
          have hexp_r1 : expandOne st1 rFirst = List.replicate cnt c := by unfold expandOne; rw [hrget1]
          by_cases hcnt1 : runCnt st1 rFirst ≤ 1
          · rw [if_pos hcnt1]
            have hcnt_eq1 : cnt = 1 := by omega
            have hev_eq : expandRightEven st ([] :: rest) = c :: expandRightEven st1 (chTail :: rest1) := by
              rw [hexp_old_eq]
              simp only [List.cons_append, List.flatMap_cons, hexp_r1, hcnt_eq1, List.replicate, List.nil_append]
              rfl
            have hprop_new : ProperRunList st1 lvl (expandRightOdd st1 (chTail :: rest1)) := by
              change ProperRunList st1 lvl ([rFirst] ++ (chTail ++ (expandRightEven st1 rest1).flatMap (blkChildren st1))) at hprop1_all
              exact properRunList_suffix hprop1_all
            have hbv_new : ValidRunList st1 lvl chTail := fun x hx =>
              hprop1_all.1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
            have hinv_new : RightBucketsInv st1 B v_opt lvl (chTail :: rest1) := by
              refine ⟨hbv_new, by simp at hblk_ch_2_11; omega, hprop_new, hrest1, ?_⟩
              intro _
              exact ⟨v, hvopt, canonRootBounded_extends hwf hext1 hcb,
                by rw [storeExtends_nodeLvl hext1 hcb.1.1]; exact hlv, pref ++ [c],
                by rw [nodeExpToLvl_extends hwf hext1 (lvl - 1) hcb.1.1, hpref, hev_eq, List.append_assoc]; rfl⟩
            have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                        (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
              rw [Nat.add_mul, Nat.one_mul]
            refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hinv_new,
              by rw [hrc1]; exact hev_eq, by simp only [List.length_cons]; omega⟩
          · rw [if_neg hcnt1]
            have hcnt_gt1 : 1 < cnt := by omega
            have hwf_r1 := hwf1 rFirst hrlt1
            have hrget1' : st1[rFirst]'hrlt1 = .run lvl c cnt len :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt1]; exact hrget1)
            rw [hrget1'] at hwf_r1
            have hvn : ValidNewNode st1 (.run lvl (runChild st1 rFirst) (runCnt st1 rFirst - 1)
                ((runCnt st1 rFirst - 1) * nodeLen st1 (runChild st1 rFirst))) := by
              rw [hrc1, hrn1]
              exact ⟨Nat.lt_trans hwf_r1.1 hrlt1, by omega, hodd, hwf_r1.2.2.2.1, rfl⟩
            have hmk := intern_spec st1 _ hwf1 hint1 hvn
            rcases hmk_eq : mkRun st1 lvl (runChild st1 rFirst) (runCnt st1 rFirst - 1) with ⟨st2, rNew, w2⟩
            have hmk_un : intern st1 (.run lvl (runChild st1 rFirst) (runCnt st1 rFirst - 1)
                ((runCnt st1 rFirst - 1) * nodeLen st1 (runChild st1 rFirst))) = (st2, rNew, w2) := hmk_eq
            rw [hmk_un] at hmk; dsimp only at hmk
            rcases hmk with ⟨hwf2, hint2, hext2, hlen2, hrnlt2, hrnget2, hw2⟩
            have hrc_new : runChild st2 rNew = runChild st2 rFirst := by
              rw [storeExtends_runChild hext2 hrlt1]; simp only [runChild, hrnget2]
            have hexp_rnew : expandOne st2 rNew = List.replicate (cnt - 1) c := by
              unfold expandOne; rw [hrnget2, hrc1, hrn1]
            have hrest2 := rightBucketsInv_extends hwf1 hext2 (by omega) hrest1
            have hblk_rest1_eq : (expandRightEven st2 rest1).flatMap (blkChildren st2) =
                                 (expandRightEven st1 rest1).flatMap (blkChildren st1) := by
              rw [expandRightEven_extends hwf1 hext2 (by omega) hrest1]
              cases rest1 with
              | nil => rfl
              | cons b3 r3 =>
                apply flatMap_congr; intro x hx
                rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
                rcases hrest1.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hr3lt, hr3get, _⟩
                have hr3get' : st1[r]'hr3lt = .run (lvl + 2) rc rcnt rlen :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hr3lt]; exact hr3get)
                have hwf3 := hwf1 r hr3lt; rw [hr3get'] at hwf3
                unfold expandOne at hxr; rw [hr3get] at hxr
                rw [List.eq_of_mem_replicate hxr]
                exact storeExtends_blkChildren hext2 (Nat.lt_trans hwf3.1 hr3lt)
            have hprop2_ext := properRunList_extends hext2 hprop1_all
            have hprop_new : ProperRunList st2 lvl (expandRightOdd st2 ((rNew :: chTail) :: rest1)) := by
              change ProperRunList st2 lvl (rNew :: (chTail ++ (expandRightEven st2 rest1).flatMap (blkChildren st2)))
              rw [hblk_rest1_eq]
              exact properRunList_replace_head hprop2_ext
                ⟨runChild st1 rFirst, runCnt st1 rFirst - 1, _, hrnlt2, hrnget2, by omega⟩ hrc_new
            have hev_eq : expandRightEven st ([] :: rest) = c :: expandRightEven st2 ((rNew :: chTail) :: rest1) := by
              have hexp_tail2 : (chTail ++ (expandRightEven st1 rest1).flatMap (blkChildren st1)).flatMap (expandOne st2) =
                                (chTail ++ (expandRightEven st1 rest1).flatMap (blkChildren st1)).flatMap (expandOne st1) := by
                apply flatMap_congr; intro x hx
                have hmem : x ∈ (rFirst :: chTail) ++ (expandRightEven st1 rest1).flatMap (blkChildren st1) :=
                  List.mem_cons_of_mem _ hx
                rcases hprop1_all.1 x hmem with ⟨_, _, _, hxlt, _, _⟩
                unfold expandOne; rw [storeExtends_getElem? hext2 hxlt]
              rw [hexp_old_eq]
              change (rFirst :: (chTail ++ (expandRightEven st1 rest1).flatMap (blkChildren st1))).flatMap (expandOne st1) =
                     c :: (rNew :: (chTail ++ (expandRightEven st2 rest1).flatMap (blkChildren st2))).flatMap (expandOne st2)
              rw [hblk_rest1_eq, List.flatMap_cons, List.flatMap_cons, hexp_tail2, hexp_r1, hexp_rnew]
              rw [show cnt = 1 + (cnt - 1) by omega, list_replicate_add]
              simp [List.replicate]
            have hbv_new : ValidRunList st2 lvl (rNew :: chTail) := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h2
              · exact ⟨runChild st1 rFirst, runCnt st1 rFirst - 1, _, hrnlt2, hrnget2, by omega⟩
              · exact validRunList_extends hext2 (fun y hy => hprop1_all.1 y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))) x h2
            have hext12 := storeExtends_trans hext1 hext2
            have hinv_new : RightBucketsInv st2 B v_opt lvl ((rNew :: chTail) :: rest1) := by
              refine ⟨hbv_new, hblk_ch_2_11.2, hprop_new, hrest2, ?_⟩
              intro _
              exact ⟨v, hvopt, canonRootBounded_extends hwf hext12 hcb,
                by rw [storeExtends_nodeLvl hext12 hcb.1.1]; exact hlv, pref ++ [c],
                by rw [nodeExpToLvl_extends hwf hext12 (lvl - 1) hcb.1.1, hpref, hev_eq, List.append_assoc]; rfl⟩
            have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
            have hmul1 : (rest.length + 1) * (st1.length + 2) ≤ (rest.length + 1) * (st2.length + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            have hmul2 : (rest.length + 1 + 1) * (st2.length + 2) =
                         (rest.length + 1) * (st2.length + 2) + (st2.length + 2) := by
              rw [Nat.add_mul, Nat.one_mul]
            refine ⟨hwf2, hint2, hext12, by simp; omega, by simp [hrlen1], hinv_new,
              by rw [hrc1]; exact hev_eq, by simp only [List.length_cons]; omega⟩

/-- Pop up to `k` level-`(lvl - 1)` elements from the left of right bucket stack `R` (in left-to-right order). -/
def popLeftKBlks (st : DetLCStore) (lvl : Nat) :
    Nat → List (List Nat) → DetLCStore × List Nat × List (List Nat) × Nat
  | 0, R => (st, [], R, 1)
  | k + 1, R =>
    let (st1, optC, R1, w1) := popLeftOneBlk st lvl R
    match optC with
    | none => (st1, [], R1, w1 + 1)
    | some c =>
      let (st2, rest, R2, w2) := popLeftKBlks st1 lvl k R1
      (st2, c :: rest, R2, w1 + w2 + 1)

theorem popLeftKBlks_spec (st : DetLCStore) (B : Nat) (v_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (k : Nat) (R : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : RightBucketsInv st B v_opt lvl R) :
    let res := popLeftKBlks st lvl k R
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + k * R.length ∧
    res.2.2.1.length = R.length ∧
    RightBucketsInv res.1 B v_opt lvl res.2.2.1 ∧
    expandRightEven st R = res.2.1 ++ expandRightEven res.1 res.2.2.1 ∧
    res.2.1.length ≤ k ∧
    (isAllEmpty res.2.2.1 = false → res.2.1.length = k) ∧
    res.2.2.2 ≤ (k + 1) * (R.length + 1) * (res.1.length + 3) := by
  induction k generalizing st R with
  | zero =>
    simp only [popLeftKBlks, Nat.zero_mul, Nat.add_zero, List.nil_append, List.length_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, trivial, hinv, trivial, Nat.le_refl _, fun _ => trivial, ?_⟩
    have c := Nat.mul_le_mul (by omega : 1 ≤ R.length + 1) (by omega : 3 ≤ st.length + 3)
    simpa using Nat.le_trans (by decide : 1 ≤ 1 * 3) c
  | succ k' ih =>
    have h1 := popLeftOneBlk_spec st B v_opt lvl hodd R hwf hint hinv
    rcases hcall1 : popLeftOneBlk st lvl R with ⟨st1, optC, R1, w1⟩
    rw [hcall1] at h1; dsimp only at h1
    rcases h1 with ⟨hwf1, hint1, hext1, hlen1, hRlen1, hinv1, hopt1, hw1⟩
    unfold popLeftKBlks; rw [hcall1]; dsimp only
    cases hopt : optC with
    | none =>
      dsimp only
      rw [hopt] at hopt1
      have hev1 : expandRightEven st1 R1 = [] := by
        unfold expandRightEven; rw [expandRightOdd_allEmpty st1 R1 hopt1.2]; rfl
      refine ⟨hwf1, hint1, hext1, by rw [Nat.succ_mul]; omega, hRlen1, hinv1,
        by rw [hopt1.1, hev1]; rfl, by simp, fun hne => False.elim (by rw [hopt1.2] at hne; cases hne), ?_⟩
      have hmul : (k' + 1 + 1) * (R.length + 1) * (st1.length + 3) ≥ (R.length + 1) * (st1.length + 2) + 1 := by
        have ha : 2 * (R.length + 1) ≤ (k' + 1 + 1) * (R.length + 1) := Nat.mul_le_mul_right _ (by omega)
        have hb : 2 * (R.length + 1) * (st1.length + 3) ≤ (k' + 1 + 1) * (R.length + 1) * (st1.length + 3) :=
          Nat.mul_le_mul_right _ ha
        have hc : 2 * (R.length + 1) * (st1.length + 3) =
                  (R.length + 1) * (st1.length + 3) + (R.length + 1) * (st1.length + 3) := by
          rw [Nat.two_mul, Nat.add_mul]
        have hd : (R.length + 1) * (st1.length + 2) ≤ (R.length + 1) * (st1.length + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        have he : 1 ≤ (R.length + 1) * (st1.length + 3) :=
          Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
        omega
      omega
    | some c =>
      rw [hopt] at hopt1
      have hsub := ih st1 R1 hwf1 hint1 hinv1
      rcases hcall2 : popLeftKBlks st1 lvl k' R1 with ⟨st2, rest, R2, w2⟩
      rw [hcall2] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hRlen2, hinv2, hev2, hrlen2, hne2, hw2⟩
      have hev_all : expandRightEven st R = (c :: rest) ++ expandRightEven st2 R2 := by
        rw [hopt1, hev2]; rfl
      have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
      have hmul_step : (k' + 1 + 1) * (R.length + 1) * (st2.length + 3) =
                       (k' + 1) * (R.length + 1) * (st2.length + 3) + (R.length + 1) * (st2.length + 3) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hmul_slack : (R.length + 1) * (st1.length + 2) + 1 ≤ (R.length + 1) * (st2.length + 3) := by
        have hstep : (R.length + 1) * (st2.length + 3) = (R.length + 1) * (st2.length + 2) + (R.length + 1) := by
          rw [show st2.length + 3 = (st2.length + 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
        have hm : (R.length + 1) * (st1.length + 2) ≤ (R.length + 1) * (st2.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨hwf2, hint2, storeExtends_trans hext1 hext2,
        by rw [hRlen1] at hlen2; rw [Nat.succ_mul]; omega,
        by rw [hRlen2, hRlen1], hinv2, hev_all, by simp; omega,
        fun hne => by simp [hne2 hne],
        by rw [hRlen1] at hw2; omega⟩

/-- Extract the bottom bucket of level-`lvl` runs from right bucket stack `R` (unfolding 1 block if bucket 0 is empty),
    returning `(st', rRuns, R_hi_next, work)` where `R_hi_next` starts at level `lvl + 2`! -/
def extractBottomRight (st : DetLCStore) (lvl : Nat) :
    List (List Nat) → DetLCStore × List Nat × List (List Nat) × Nat
  | [] => (st, [], [], 1)
  | b :: rest =>
    if !b.isEmpty then
      (st, b, rest, 1)
    else
      let (st1, optBlk, rest1, w1) := popLeftOneBlk st (lvl + 2) rest
      match optBlk with
      | none => (st1, [], [], w1 + 1)
      | some blk => (st1, blkChildren st1 blk, rest1, w1 + 1)

theorem extractBottomRight_spec (st : DetLCStore) (B : Nat) (v_opt : Option Nat) (lvl : Nat)
    (hodd : lvl % 2 = 1) (R : List (List Nat))
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hinv : RightBucketsInv st B v_opt lvl R) :
    let res := extractBottomRight st lvl R
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + R.length ∧
    res.2.2.1.length ≤ R.length ∧
    RightBucketsInv res.1 B v_opt (lvl + 2) res.2.2.1 ∧
    ValidRunList res.1 lvl res.2.1 ∧
    res.2.1.length ≤ 11 ∧
    expandRightOdd st R = res.2.1 ++ (expandRightEven res.1 res.2.2.1).flatMap (blkChildren res.1) ∧
    (expandRightOdd st R ≠ [] → res.2.1 ≠ []) ∧
    res.2.2.2 ≤ (R.length + 1) * (res.1.length + 2) := by
  cases R with
  | nil =>
    simp only [extractBottomRight, expandRightOdd, expandRightEven, List.length_nil, List.flatMap_nil, List.append_nil]
    refine ⟨hwf, hint, storeExtends_refl st, Nat.le_refl _, Nat.le_refl _, trivial,
      fun _ h => False.elim (by cases h), by omega, trivial, fun h => False.elim (h rfl), by omega⟩
  | cons b rest =>
    rcases hinv with ⟨hbv, hblen, hprop, hrest, _⟩
    unfold extractBottomRight
    cases b with
    | cons x xt =>
      simp only [List.isEmpty_cons, Bool.not_false, ite_true]
      refine ⟨hwf, hint, storeExtends_refl st, by simp, by simp, hrest,
        hbv, hblen, rfl, (fun _ h => by cases h), ?_⟩
      simp only [List.length_cons]
      exact Nat.le_trans (by decide : 1 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
      have h1 := popLeftOneBlk_spec st B v_opt (lvl + 2) (by omega) rest hwf hint hrest
      rcases hcall : popLeftOneBlk st (lvl + 2) rest with ⟨st1, optBlk, rest1, w1⟩
      rw [hcall] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hwf1, hint1, hext1, hlen1, hrlen1, hrest1, hopt1, hw1⟩
      have hmul : (rest.length + 1 + 1) * (st1.length + 2) =
                  (rest.length + 1) * (st1.length + 2) + (st1.length + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hopt : optBlk with
      | none =>
        dsimp only
        rw [hopt] at hopt1
        have hodd_nil : expandRightOdd st ([] :: rest) = [] := by
          unfold expandRightOdd
          change [] ++ (expandRightEven st rest).flatMap (blkChildren st) = []
          rw [hopt1.1]; rfl
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp, trivial,
          fun _ h => False.elim (by cases h), by omega, by rw [hodd_nil]; rfl,
          fun hne => False.elim (hne hodd_nil), by simp only [List.length_cons]; omega⟩
      | some blk =>
        dsimp only
        rw [hopt] at hopt1
        have hrest_ne : isAllEmpty rest = false := by
          cases he : isAllEmpty rest with
          | false => rfl
          | true =>
            have h0 : expandRightEven st rest = [] := by
              unfold expandRightEven; rw [expandRightOdd_allEmpty st rest he]; rfl
            rw [h0] at hopt1; cases hopt1
        have hblk_2_11 : 2 ≤ (blkChildren st1 blk).length ∧ (blkChildren st1 blk).length ≤ 11 := by
          cases rest with
          | nil => simp [isAllEmpty] at hrest_ne
          | cons b2 r2 =>
            rcases hrest with ⟨_, _, _, _, hsuff_r⟩
            rcases hsuff_r hrest_ne with ⟨v', _, hcb', hlv', _, hpref'⟩
            have hmem_blk : blk ∈ nodeExpToLvl st (lvl + 1) v' := by
              have heq_lv : lvl + 2 - 1 = lvl + 1 := by omega
              rw [heq_lv] at hpref'
              rw [hpref', hopt1]; exact List.mem_append_right _ List.mem_cons_self
            have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) v' hcb'.1.1 (by omega) blk hmem_blk).1
            rw [storeExtends_blkChildren hext1 hblt]
            exact hcb'.2 lvl (by omega) hodd blk hmem_blk
        have hodd_eq : expandRightOdd st ([] :: rest) =
                       blkChildren st1 blk ++ (expandRightEven st1 rest1).flatMap (blkChildren st1) := by
          unfold expandRightOdd
          change [] ++ (expandRightEven st rest).flatMap (blkChildren st) = _
          rw [List.nil_append]
          have heq1 : (expandRightEven st rest).flatMap (blkChildren st) =
                      (expandRightEven st rest).flatMap (blkChildren st1) := by
            cases rest with
            | nil => simp [isAllEmpty] at hrest_ne
            | cons b2 r2 =>
              apply flatMap_congr; intro x hx
              rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
              rcases hrest.2.2.1.1 r hr with ⟨rc, rcnt, rlen, hrlt, hrget, _⟩
              have hrget' : st[r]'hrlt = .run (lvl + 2) rc rcnt rlen :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hrlt]; exact hrget)
              have hwf_r := hwf r hrlt; rw [hrget'] at hwf_r
              unfold expandOne at hxr; rw [hrget] at hxr
              rw [List.eq_of_mem_replicate hxr]
              exact (storeExtends_blkChildren hext1 (Nat.lt_trans hwf_r.1 hrlt)).symm
          rw [heq1, hopt1, List.flatMap_cons]
        have hval_ch : ValidRunList st1 lvl (blkChildren st1 blk) := fun u hu =>
          (properRunList_extends hext1 hprop).1 u (by rw [hodd_eq]; exact List.mem_append_left _ hu)
        refine ⟨hwf1, hint1, hext1, by simp; omega, by simp [hrlen1], hrest1, hval_ch,
          hblk_2_11.2, hodd_eq,
          fun _ hnil => by rw [hnil] at hblk_2_11; simp only [List.length_nil] at hblk_2_11; omega,
          by simp only [List.length_cons]; omega⟩

/-! ============================================================================
    SECTION 2B-2A: Canonical Level Sequences, Window-Stitch Bridge, & `reparseLoop`
    ============================================================================ -/

/-- Exact canonical level-`k` sequence for nonempty string `w : List Nat` in `(st, B)`. -/
def IsCanonLevelSeq (st : DetLCStore) (B : Nat) (w : List Nat) : Nat → List Nat → Prop
  | 0, seq =>
      (∀ x ∈ seq, ∃ a, x < st.length ∧ st[x]? = some (.sym a)) ∧
      seq.flatMap (nodeFlatten st) = w
  | k + 1, seq =>
      ∃ prev, IsCanonLevelSeq st B w k prev ∧
        (if k % 2 = 0 then IsRLEStep st k prev seq else IsBlkStep st B k prev seq) ∧
        (1 ≤ k → 2 ≤ prev.length)

theorem isRLEStep_extends {s1 s2 : DetLCStore} (hext : StoreExtends s1 s2) {k : Nat} {prev seq : List Nat}
    (h : IsRLEStep s1 k prev seq) : IsRLEStep s2 k prev seq := by
  rcases h with ⟨hm, hprop, hexp⟩
  refine ⟨validRunList_extends hext hm, (properRunList_extends hext ⟨hm, hprop⟩).2, ?_⟩
  rw [← hexp]
  apply flatMap_congr; intro u hu
  rcases hm u hu with ⟨_, _, _, hult, _, _⟩
  unfold expandOne; rw [storeExtends_getElem? hext hult]

theorem isBlkStep_extends {s1 s2 : DetLCStore} (hext : StoreExtends s1 s2) {B k : Nat} {prev seq : List Nat}
    (h : IsBlkStep s1 B k prev seq) : IsBlkStep s2 B k prev seq := by
  rcases h with ⟨h2, hm, hmap⟩
  refine ⟨h2, ?_, ?_⟩
  · intro u hu
    rcases hm u hu with ⟨ch, len, hult, huget⟩
    exact ⟨ch, len, Nat.lt_of_lt_of_le hult (storeExtends_length_le hext),
           by rw [storeExtends_getElem? hext hult]; exact huget⟩
  · rw [← hmap]; apply List.map_congr_left; intro u hu
    rcases hm u hu with ⟨_, _, hult, _⟩
    exact storeExtends_blkChildren hext hult

theorem isCanonLevelSeq_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {w : List Nat} {k : Nat} {seq : List Nat}
    (hc : IsCanonLevelSeq s1 B w k seq) : IsCanonLevelSeq s2 B w k seq := by
  induction k generalizing seq with
  | zero =>
    rcases hc with ⟨hm, hf⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases hm x hx with ⟨a, hlt, hget⟩
      exact ⟨a, Nat.lt_of_lt_of_le hlt (storeExtends_length_le hext),
             by rw [storeExtends_getElem? hext hlt]; exact hget⟩
    · rw [← hf]; apply flatMap_congr; intro x hx
      rcases hm x hx with ⟨_, hlt, _⟩
      exact nodeFlatten_extends hwf hext hlt
  | succ k' ih =>
    rcases hc with ⟨prev, hprev, hstep, hge⟩
    refine ⟨prev, ih hprev, ?_, hge⟩
    by_cases hev : k' % 2 = 0
    · rw [if_pos hev] at hstep ⊢; exact isRLEStep_extends hext hstep
    · rw [if_neg hev] at hstep ⊢; exact isBlkStep_extends hext hstep

theorem isCanonLevelSeq_mem_lvl {st : DetLCStore} {B : Nat} {w : List Nat} {k : Nat} {seq : List Nat}
    (hc : IsCanonLevelSeq st B w k seq) : ∀ x ∈ seq, x < st.length ∧ nodeLvl st x = k := by
  cases k with
  | zero =>
    intro x hx; rcases hc.1 x hx with ⟨a, hlt, hget⟩
    exact ⟨hlt, by unfold nodeLvl; rw [hget]; rfl⟩
  | succ k' =>
    rcases hc with ⟨prev, _, hstep, _⟩
    by_cases hev : k' % 2 = 0
    · rw [if_pos hev] at hstep
      intro x hx; rcases hstep.1 x hx with ⟨c, cnt, len, hlt, hget, _⟩
      exact ⟨hlt, by unfold nodeLvl; rw [hget]; rfl⟩
    · rw [if_neg hev] at hstep
      intro x hx; rcases hstep.2.1 x hx with ⟨ch, len, hlt, hget⟩
      exact ⟨hlt, by unfold nodeLvl; rw [hget]; rfl⟩

theorem isBlkStep_expandOne {st : DetLCStore} {B k : Nat} {prev seq : List Nat}
    (hb : IsBlkStep st B k prev seq) : seq.flatMap (expandOne st) = prev := by
  have heq : seq.flatMap (expandOne st) = (seq.map (blkChildren st)).flatten := by
    have h1 : ∀ l : List Nat, (∀ u ∈ l, ∃ ch len, u < st.length ∧ st[u]? = some (.blk (k + 1) ch len)) →
        l.flatMap (expandOne st) = (l.map (blkChildren st)).flatten := by
      intro l hl
      induction l with
      | nil => rfl
      | cons u ut ih =>
        rcases hl u List.mem_cons_self with ⟨ch, len, _, hget⟩
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, expandOne, blkChildren, hget]
        rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact h1 seq hb.2.1
  rw [heq, hb.2.2]
  exact sliceBlocks_localMin_flatten_unconditional B prev hb.1

/-- Any singleton canonical level sequence `[r]` at `lvl ≥ 1` is an exact `IsCanonRoot` with `nodeFlatten st r = w`! -/
theorem isCanonLevelSeq_singleton_isCanonRoot {st : DetLCStore} (hwf : StoreWF st)
    {B lvl r : Nat} {w : List Nat} (hlv1 : 1 ≤ lvl)
    (hc : IsCanonLevelSeq st B w lvl [r]) :
    IsCanonRoot st B r ∧ nodeFlatten st r = w := by
  have hr_spec := isCanonLevelSeq_mem_lvl hc r List.mem_cons_self
  have hchain : ∀ d, d ≤ lvl →
      IsCanonLevelSeq st B w (lvl - d) (nodeExpToLvl st (lvl - d) r) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [nodeExpToLvl_self hr_spec.1 (by rw [hr_spec.2]; exact Nat.le_refl _)]
      exact hc
    | succ d' ih =>
      intro hd
      have hcur := ih (by omega)
      have heq_s : lvl - d' = (lvl - (d' + 1)) + 1 := by omega
      rw [heq_s] at hcur
      rcases hcur with ⟨prev, hprev, hstep, hunused⟩
      clear hunused
      have hexp_prev : (nodeExpToLvl st ((lvl - (d' + 1)) + 1) r).flatMap (expandOne st) = prev := by
        by_cases hev : (lvl - (d' + 1)) % 2 = 0
        · rw [if_pos hev] at hstep; exact hstep.2.2
        · rw [if_neg hev] at hstep; exact isBlkStep_expandOne hstep
      have hstep1 := nodeExpToLvl_one_step st hwf (k := lvl - (d' + 1)) (id := r) hr_spec.1 (by rw [hr_spec.2]; omega)
      rw [← hstep1, hexp_prev]
      exact hprev
  have hroot : IsCanonRoot st B r := by
    refine ⟨hr_spec.1, by rw [hr_spec.2]; exact hlv1, ?_⟩
    intro k hk
    rw [hr_spec.2] at hk
    have hck := hchain (lvl - (k + 1)) (by omega)
    rw [show lvl - (lvl - (k + 1)) = k + 1 by omega] at hck
    rcases hck with ⟨prev, _, hstep, hge⟩
    have hprev_eq : prev = nodeExpToLvl st k r := by
      have hexp_prev : (nodeExpToLvl st (k + 1) r).flatMap (expandOne st) = prev := by
        by_cases hev : k % 2 = 0
        · rw [if_pos hev] at hstep; exact hstep.2.2
        · rw [if_neg hev] at hstep; exact isBlkStep_expandOne hstep
      rw [← hexp_prev, nodeExpToLvl_one_step st hwf (k := k) (id := r) hr_spec.1 (by rw [hr_spec.2]; exact hk)]
    rw [hprev_eq] at hstep hge
    refine ⟨fun hev => by rw [if_pos hev] at hstep; exact hstep,
            fun hodd => by rw [if_neg (by omega)] at hstep; exact hstep,
            hge⟩
  have hflat : nodeFlatten st r = w := by
    have h0 := hchain lvl (Nat.le_refl lvl)
    rw [Nat.sub_self] at h0
    rw [← nodeExpToLvl_flatten st hwf 0 r hr_spec.1 (Nat.zero_le _)]
    exact h0.2
  exact ⟨hroot, hflat⟩

theorem isCanonLevelSeq_len_halves {st : DetLCStore}
    {B : Nat} {w : List Nat} :
    ∀ j seq, IsCanonLevelSeq st B w (2 * j + 1) seq → 2 ^ j * seq.length ≤ w.length := by
  intro j
  induction j with
  | zero =>
    intro seq hc
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul] at hc ⊢
    rcases hc with ⟨seq0, h0, hstep, _⟩
    simp only [Nat.zero_mod, ite_true] at hstep
    have hmap : seq.map (fun x => (runChild st x, runCnt st x)) = rleCondense seq0 := by
      rw [← hstep.2.2, ← run_pairs_expand hstep.1, rleCondense_unique (run_pairs_valid hstep.1 hstep.2.1)]
    have hl := congrArg List.length hmap; rw [List.length_map] at hl
    have hle0 : seq.length ≤ seq0.length := by rw [hl]; exact rleCondense_length_le seq0
    have h0len : seq0.length = w.length := by
      rw [← h0.2]
      have hgen : ∀ l : List Nat, (∀ x ∈ l, ∃ a, x < st.length ∧ st[x]? = some (.sym a)) →
          l.length = (l.flatMap (nodeFlatten st)).length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xt ihx =>
          rcases hl x List.mem_cons_self with ⟨a, _, hget⟩
          simp only [List.flatMap_cons, nodeFlatten_sym hget, List.length_append, List.length_cons, List.length_nil]
          rw [← ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))]; exact Nat.add_comm _ 1
      exact hgen seq0 h0.1
    exact Nat.le_trans hle0 (Nat.le_of_eq h0len)
  | succ m ih =>
    intro seq hc
    have e1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by clear hc ih; omega
    rw [e1] at hc
    rcases hc with ⟨seqE, hE, hRLE, hunused1⟩
    clear hunused1
    rw [if_pos (by clear hE hRLE ih; omega : (2 * m + 2) % 2 = 0)] at hRLE
    rcases hE with ⟨seqO, hO, hBlk, hO_ge2⟩
    rw [if_neg (by clear hO hRLE hBlk hO_ge2 ih; omega : (2 * m + 1) % 2 ≠ 0)] at hBlk
    have hprev := ih seqO hO
    have hrle_le : seq.length ≤ seqE.length := by
      have hmap : seq.map (fun x => (runChild st x, runCnt st x)) = rleCondense seqE := by
        rw [← hRLE.2.2, ← run_pairs_expand hRLE.1, rleCondense_unique (run_pairs_valid hRLE.1 hRLE.2.1)]
      have hl := congrArg List.length hmap; rw [List.length_map] at hl
      rw [hl]; exact rleCondense_length_le seqE
    have hblk_le : 2 * seqE.length ≤ seqO.length := by
      have hl := congrArg List.length hBlk.2.2
      rw [List.length_map] at hl; unfold sliceBlocks at hl; rw [List.length_map] at hl
      have hclen := cvColorTo6_length B seqO
      have hhalf := (localMinBlocks_unconditional_halving (cvColorTo6 B seqO) (by rw [hclen]; exact hO_ge2 (Nat.le_add_left 1 (2 * m)))).2.2.1
      rw [hl, ← hclen]; exact hhalf
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ m) (Nat.le_trans (Nat.mul_le_mul_left 2 hrle_le) hblk_le)) hprev

theorem isCanonLevelSeq_nonempty_of_w {st : DetLCStore} {B : Nat} {w : List Nat} (hw : w ≠ []) :
    ∀ k seq, IsCanonLevelSeq st B w k seq → seq ≠ [] := by
  intro k
  induction k with
  | zero =>
    intro seq hc hnil; rw [hnil] at hc; exact hw hc.2.symm
  | succ k' ih =>
    intro seq hc hnil
    rcases hc with ⟨prev, hprev, hstep, _⟩
    have hpne := ih prev hprev
    rw [hnil] at hstep
    by_cases hev : k' % 2 = 0
    · rw [if_pos hev] at hstep; exact hpne hstep.2.2.symm
    · rw [if_neg hev] at hstep
      have hfl := isBlkStep_expandOne hstep
      exact hpne hfl.symm

/-! ### Strictly-Increasing Cuts Split Lemma & Left/Right Canonical Block Stitching -/

def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => a < b ∧ StrictlyInc (b :: tl)

theorem strictlyInc_filterRangeAux (p : Nat → Bool) (start len : Nat) :
    StrictlyInc (filterRangeAux p start len) := by
  induction len generalizing start with
  | zero => trivial
  | succ n ih =>
    unfold filterRangeAux
    by_cases hp : p start = true
    · rw [if_pos hp]
      have htail := ih (start + 1)
      cases hft : filterRangeAux p (start + 1) n with
      | nil => trivial
      | cons y yt =>
        rw [hft] at htail
        have hmem : y ∈ filterRangeAux p (start + 1) n := by rw [hft]; exact List.mem_cons_self
        have hlt := ((filterRangeAux_mem_iff p (start + 1) n y).mp hmem).1
        exact ⟨by omega, htail⟩
    · rw [if_neg hp]; exact ih (start + 1)

theorem strictlyInc_append_last (xs : List Nat) (N : Nat) (hinc : StrictlyInc xs)
    (hlt : ∀ x ∈ xs, x < N) : StrictlyInc (xs ++ [N]) := by
  induction xs with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨hlt a List.mem_cons_self, trivial⟩
    | cons b br =>
      exact ⟨hinc.1, ih hinc.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩

/-- Exact splitting of `cutsToBlocks` at ANY block boundary! -/
theorem cutsToBlocks_split_at_block_boundary (S : List Nat) (c0 : Nat) (rest : List Nat)
    (hinc : StrictlyInc (c0 :: rest)) (hle : ∀ x ∈ c0 :: rest, x ≤ S.length)
    (bs1 bs2 : List (List Nat)) (hbs1 : bs1 ≠ []) (hbs2 : bs2 ≠ [])
    (heq : sliceBlocks S (cutsToBlocks (c0 :: rest)) = bs1 ++ bs2) :
    ∃ pref suff,
      rest = pref ++ [c0 + bs1.flatten.length] ++ suff ∧
      suff ≠ [] ∧
      sliceBlocks S (cutsToBlocks (c0 :: pref ++ [c0 + bs1.flatten.length])) = bs1 ∧
      sliceBlocks S (cutsToBlocks ((c0 + bs1.flatten.length) :: suff)) = bs2 := by
  induction rest generalizing c0 bs1 with
  | nil =>
    simp [cutsToBlocks, sliceBlocks] at heq
    exact False.elim (hbs1 heq.1)
  | cons c1 r2 ih =>
    cases bs1 with
    | nil => exact False.elim (hbs1 rfl)
    | cons x bs1' =>
      simp only [cutsToBlocks, sliceBlocks, List.map_cons, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨hx_eq, htail_eq⟩
      have hc01 : c0 < c1 := hinc.1
      have hc1_le : c1 ≤ S.length := hle c1 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hx_len : x.length = c1 - c0 := by
        rw [← hx_eq, List.length_take, List.length_drop]; omega
      cases bs1' with
      | nil =>
        have hpos_r2 : r2 ≠ [] := by
          intro hnil; rw [hnil] at htail_eq
          simp [cutsToBlocks] at htail_eq
          exact hbs2 htail_eq
        have hp_eq : c0 + [x].flatten.length = c1 := by simp [hx_len]; omega
        refine ⟨[], r2, by rw [hp_eq]; rfl, hpos_r2, ?_, ?_⟩
        · rw [hp_eq]; simp [cutsToBlocks, sliceBlocks, hx_eq]
        · rw [hp_eq]; exact htail_eq
      | cons y bs1'' =>
        have hsub := ih c1 hinc.2 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) (y :: bs1'')
          (by intro h; cases h) htail_eq
        rcases hsub with ⟨pref', suff', hrest', hsuff_ne, hsp1, hsp2⟩
        have hp_eq : c0 + (x :: y :: bs1'').flatten.length = c1 + (y :: bs1'').flatten.length := by
          simp only [List.flatten_cons, List.length_append, hx_len]; omega
        refine ⟨c1 :: pref', suff', by rw [hp_eq, hrest']; rfl, hsuff_ne, ?_, ?_⟩
        · rw [hp_eq]
          simp only [List.cons_append, cutsToBlocks, sliceBlocks, List.map_cons, List.cons.injEq]
          exact ⟨hx_eq, hsp1⟩
        · rw [hp_eq]; exact hsp2

/-- Splitting `filterRangeAux p a n` at any member `k` recovers exact prefix & suffix `filterRangeAux`! -/
theorem filterRangeAux_split_at (p : Nat → Bool) (a n : Nat) (pref suff : List Nat) (k : Nat)
    (heq : filterRangeAux p a n = pref ++ [k] ++ suff) :
    p k = true ∧ a ≤ k ∧ k < a + n ∧
    pref = filterRangeAux p a (k - a) ∧
    suff = filterRangeAux p (k + 1) (a + n - (k + 1)) := by
  have hk_mem : k ∈ filterRangeAux p a n := by rw [heq]; simp
  have hk_info := (filterRangeAux_mem_iff p a n k).mp hk_mem
  have hsum : n = (k - a) + 1 + (a + n - (k + 1)) := by omega
  have hsplit : filterRangeAux p a n =
      filterRangeAux p a (k - a) ++ [k] ++ filterRangeAux p (k + 1) (a + n - (k + 1)) := by
    conv => lhs; rw [hsum]
    rw [filterRangeAux_add, filterRangeAux_add, show a + (k - a) = k by omega,
        show a + (k - a + 1) = k + 1 by omega]
    have h1 : filterRangeAux p k 1 = [k] := by unfold filterRangeAux; rw [if_pos hk_info.2.2]; rfl
    rw [h1]
  -- Uniqueness of splitting a strictly increasing list at `k`:
  have huniq : ∀ l1 r1 l2 r2 : List Nat,
      (∀ x ∈ l1, x < k) → (∀ x ∈ r1, k < x) →
      (∀ x ∈ l2, x < k) → (∀ x ∈ r2, k < x) →
      l1 ++ [k] ++ r1 = l2 ++ [k] ++ r2 → l1 = l2 ∧ r1 = r2 := by
    intro l1
    induction l1 with
    | nil =>
      intro r1 l2 r2 _ _ hl2 _ he
      cases l2 with
      | nil => simp at he; exact ⟨rfl, he⟩
      | cons a2 t2 =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        have hlt := hl2 a2 List.mem_cons_self; omega
    | cons a1 t1 ih =>
      intro r1 l2 r2 hl1 hr1 hl2 hr2 he
      cases l2 with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        have hlt := hl1 a1 List.mem_cons_self; omega
      | cons a2 t2 =>
        simp only [List.cons_append, List.cons.injEq] at he
        have hrec := ih r1 t2 r2 (fun x hx => hl1 x (List.mem_cons_of_mem _ hx)) hr1
          (fun x hx => hl2 x (List.mem_cons_of_mem _ hx)) hr2 he.2
        exact ⟨by rw [he.1, hrec.1], hrec.2⟩
  have hinc := strictlyInc_filterRangeAux p a n
  rw [heq] at hinc
  have hlt_pref : ∀ x ∈ pref, x < k := by
    have hgen : ∀ l r : List Nat, StrictlyInc (l ++ [k] ++ r) → ∀ x ∈ l, x < k := by
      intro l
      induction l with
      | nil => intro _ _ _ h; cases h
      | cons x1 tl1 ih1 =>
        intro r hsi z hz
        cases tl1 with
        | nil =>
          simp only [List.mem_singleton] at hz; subst hz
          exact hsi.1
        | cons x2 tl2 =>
          rcases List.mem_cons.mp hz with rfl | htl
          · exact Nat.lt_trans hsi.1 (ih1 r hsi.2 x2 List.mem_cons_self)
          · exact ih1 r hsi.2 z htl
    exact hgen pref suff hinc
  have hgt_suff : ∀ x ∈ suff, k < x := by
    have hgen : ∀ l r : List Nat, StrictlyInc (l ++ [k] ++ r) → ∀ x ∈ r, k < x := by
      intro l
      induction l with
      | nil =>
        intro r hsi z hz
        have hgen2 : ∀ (y : Nat) (ys : List Nat), StrictlyInc (y :: ys) → ∀ w ∈ ys, y < w := by
          intro y ys; induction ys generalizing y with
          | nil => intro _ _ h; cases h
          | cons u us ihu =>
            intro hs w hw
            rcases List.mem_cons.mp hw with rfl | hus
            · exact hs.1
            · exact Nat.lt_trans hs.1 (ihu u hs.2 w hus)
        exact hgen2 k r hsi z hz
      | cons x1 tl1 ih1 =>
        intro r hsi z hz
        cases tl1 with
        | nil => exact ih1 r hsi.2 z hz
        | cons x2 tl2 => exact ih1 r hsi.2 z hz
    exact hgen pref suff hinc
  have hlt_f1 : ∀ x ∈ filterRangeAux p a (k - a), x < k := fun x hx => by
    have hi := (filterRangeAux_mem_iff p a (k - a) x).mp hx; omega
  have hgt_f2 : ∀ x ∈ filterRangeAux p (k + 1) (a + n - (k + 1)), k < x := fun x hx => by
    have hi := (filterRangeAux_mem_iff p (k + 1) (a + n - (k + 1)) x).mp hx; omega
  have hlr := huniq pref suff _ _ hlt_pref hgt_suff hlt_f1 hgt_f2 (heq.symm.trans hsplit)
  exact ⟨hk_info.2.2, hk_info.1, hk_info.2.1, hlr.1, hlr.2⟩

theorem map_flatten_eq_flatMap {α β : Type} (f : α → List β) (l : List α) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatten_cons, List.flatMap_cons, ih]

/-- **Left Canonical Block Stitching Lemma**:
    If `B_keep ++ B_pop` is a prefix of `nodeExpToLvl st (lvl + 1) u` for a `CanonRootBounded` `u`
    with `B_keep ≠ []` and `cvRounds B + 8 ≤ B_pop.length`, then in ANY `S = L ++ (P ++ midRest) ++ R`
    (where `L = B_keep.flatMap blkChildren`, `P = B_pop.flatMap blkChildren`), `L.length` is a true
    `isLocalMin` cut of `S` and all blocks on `[0 .. L.length]` equal `B_keep.map blkChildren`! -/
theorem canon_left_prefix_blocks_stitch (st : DetLCStore) (_hwf : StoreWF st) (B u lvl : Nat)
    (hodd : lvl % 2 = 1) (hcb : CanonRootBounded st B u) (hlv : lvl + 1 ≤ nodeLvl st u)
    (B_keep B_pop B_suff : List Nat) (hkeep_ne : B_keep ≠ []) (hpop_len : cvRounds B + 8 ≤ B_pop.length)
    (hBu : nodeExpToLvl st (lvl + 1) u = B_keep ++ B_pop ++ B_suff)
    (midRest R : List Nat) :
    let L := B_keep.flatMap (blkChildren st)
    let P := B_pop.flatMap (blkChildren st)
    let M := P ++ midRest
    let S := L ++ M ++ R
    let cS := cvColorTo6 B S
    2 ≤ L.length ∧ 13 ≤ S.length ∧
    isLocalMin cS L.length = true ∧
    sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin cS) 2 (L.length - 2) ++ [L.length])) =
      B_keep.map (blkChildren st) := by
  let S_u := nodeExpToLvl st lvl u
  let B_u := nodeExpToLvl st (lvl + 1) u
  let cU := cvColorTo6 B S_u
  let L := B_keep.flatMap (blkChildren st)
  let P := B_pop.flatMap (blkChildren st)
  let M := P ++ midRest
  let S := L ++ M ++ R
  let cS := cvColorTo6 B S
  have hBu' : B_u = B_keep ++ B_pop ++ B_suff := hBu
  have hBlk : IsBlkStep st B lvl S_u B_u := (hcb.1.2.2 lvl (by omega)).2.1 hodd
  have hSu_eq : S_u = L ++ P ++ B_suff.flatMap (blkChildren st) := by
    rw [← isBlkStep_expandOne hBlk]
    have h1 : ∀ l : List Nat, (∀ b ∈ l, ∃ ch len, b < st.length ∧ st[b]? = some (.blk (lvl + 1) ch len)) →
        l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
      flatMap_congr fun b hb => by rcases hl b hb with ⟨ch, len, _, hget⟩; simp [expandOne, blkChildren, hget]
    rw [h1 B_u hBlk.2.1, hBu', List.flatMap_append, List.flatMap_append]
  have hblk_ge2 : ∀ l : List Nat, (∀ b ∈ l, b ∈ B_u) → 2 * l.length ≤ (l.flatMap (blkChildren st)).length := by
    intro l hl; induction l with
    | nil => simp
    | cons b bt ih =>
      have h2 := (hcb.2 lvl (by omega) hodd b (hl b List.mem_cons_self)).1
      have hsub := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have hL_ge2 : 2 ≤ L.length := by
    have h1 := hblk_ge2 B_keep (fun b hb => by rw [hBu']; exact List.mem_append_left _ (List.mem_append_left _ hb))
    change 2 * B_keep.length ≤ L.length at h1
    cases B_keep with | nil => exact False.elim (hkeep_ne rfl) | cons _ _ => simp at h1; omega
  have hP_ge : 2 * (cvRounds B + 8) ≤ P.length := by
    have h1 := hblk_ge2 B_pop (fun b hb => by rw [hBu']; exact List.mem_append_left _ (List.mem_append_right _ hb))
    change 2 * B_pop.length ≤ P.length at h1
    omega
  have hSu_13 : 13 ≤ S_u.length := by rw [hSu_eq]; simp; omega
  have hS_13 : 13 ≤ S.length := by simp [S, M]; omega
  have hcS_eq_cU : ∀ i, i ≤ L.length + 1 → cS.getD i 0 = cU.getD i 0 := by
    intro i hi
    apply cvIter_local (cvRounds B) S S_u i i (by simp [S, M]; omega) (by rw [hSu_eq]; simp; omega)
    intro d hd
    have h1 : S = (L ++ P) ++ (midRest ++ R) := by simp [S, M, List.append_assoc]
    have h2 : S_u = (L ++ P) ++ B_suff.flatMap (blkChildren st) := hSu_eq
    rw [h1, h2,
        list_getD_append_left (L ++ P) (midRest ++ R) (i + d) (by simp; omega),
        list_getD_append_left (L ++ P) (B_suff.flatMap (blkChildren st)) (i + d) (by simp; omega)]
  have hlm_eq : ∀ k, 1 ≤ k → k ≤ L.length → isLocalMin cS k = isLocalMin cU k := by
    intro k hk1 hkl
    unfold isLocalMin
    have h1a : k + 1 < cS.length := by rw [cvColorTo6_length]; simp [S, M]; omega
    have h1b : k + 1 < cU.length := by rw [cvColorTo6_length]; rw [hSu_eq]; simp; omega
    simp only [hk1, h1a, h1b, true_and, hcS_eq_cU (k - 1) (by omega), hcS_eq_cU k (by omega), hcS_eq_cU (k + 1) (by omega)]
  have hrawU : localMinCuts cU = 0 :: filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length] := by
    unfold localMinCuts; rw [if_neg (by rw [cvColorTo6_length]; omega)]
    unfold rawLocalMinCuts interiorLocalMinCuts; rw [cvColorTo6_length, if_neg (by omega)]
  have hincU : StrictlyInc (0 :: filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length]) := by
    have h1 := strictlyInc_filterRangeAux (isLocalMin cU) 2 (S_u.length - 3)
    have h2 : StrictlyInc (0 :: filterRangeAux (isLocalMin cU) 2 (S_u.length - 3)) := by
      cases hf : filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) with
      | nil => trivial
      | cons y yt =>
        rw [hf] at h1
        have hm := ((filterRangeAux_mem_iff _ _ _ y).mp (by rw [hf]; exact List.mem_cons_self)).1
        exact ⟨by omega, h1⟩
    exact strictlyInc_append_last _ S_u.length h2 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxm
      · omega
      · have hi := (filterRangeAux_mem_iff _ _ _ x).mp hxm; omega)
  have hleU : ∀ x ∈ 0 :: filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length], x ≤ S_u.length := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · omega
    · rcases List.mem_append.mp hx1 with hxm | hxs
      · have hi := (filterRangeAux_mem_iff _ _ _ x).mp hxm; omega
      · simp only [List.mem_singleton] at hxs; omega
  have hsliceU : sliceBlocks S_u (cutsToBlocks (0 :: filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length])) =
      B_keep.map (blkChildren st) ++ (B_pop ++ B_suff).map (blkChildren st) := by
    rw [← hrawU]; change sliceBlocks S_u (localMinBlocks cU) = _
    rw [← hBlk.2.2, hBu', List.append_assoc, List.map_append]
  have hpop_ne : (B_pop ++ B_suff).map (blkChildren st) ≠ [] := by
    cases B_pop with | nil => exact False.elim (by simp only [List.length_nil] at hpop_len; omega) | cons _ _ => intro h; cases h
  have hkeep_map_ne : B_keep.map (blkChildren st) ≠ [] := by
    cases B_keep with | nil => exact False.elim (hkeep_ne rfl) | cons _ _ => intro h; cases h
  have hsplit := cutsToBlocks_split_at_block_boundary S_u 0
    (filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length]) hincU hleU
    (B_keep.map (blkChildren st)) ((B_pop ++ B_suff).map (blkChildren st)) hkeep_map_ne hpop_ne hsliceU
  rcases hsplit with ⟨pref, suff, hrest_eq, hsuff_ne, hsp_left, _⟩
  have hflat_len : (B_keep.map (blkChildren st)).flatten.length = L.length := by
    rw [map_flatten_eq_flatMap]
  rw [Nat.zero_add, hflat_len] at hrest_eq hsp_left
  -- Since `suff ≠ []` and `rest` ends with `S_u.length`, `suff = suffInt ++ [S_u.length]`!
  cases hsp_s : splitLast suff with
  | none => exact False.elim (hsuff_ne ((splitLast_none_iff suff).mp hsp_s))
  | some ps =>
    rcases ps with ⟨suffInt, lastS⟩
    have hsuff_eq := splitLast_some_spec hsp_s
    rw [hsuff_eq] at hrest_eq
    have hrest_eq' : filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) ++ [S_u.length] =
        (pref ++ [L.length] ++ suffInt) ++ [lastS] := by simpa [List.append_assoc] using hrest_eq
    have hfilt_eq : filterRangeAux (isLocalMin cU) 2 (S_u.length - 3) = pref ++ [L.length] ++ suffInt := by
      have h1 := List.append_inj_left' hrest_eq' rfl
      exact h1
    have hfs := filterRangeAux_split_at (isLocalMin cU) 2 (S_u.length - 3) pref suffInt L.length hfilt_eq
    have hLcut_S : isLocalMin cS L.length = true := by rw [hlm_eq L.length (by omega) (Nat.le_refl _)]; exact hfs.1
    have hpref_S : filterRangeAux (isLocalMin cS) 2 (L.length - 2) = pref := by
      rw [hfs.2.2.2.1]
      exact filterRangeAux_congr (isLocalMin cS) (isLocalMin cU) 2 (L.length - 2)
        (fun j hj => hlm_eq (2 + j) (by omega) (by omega))
    refine ⟨hL_ge2, hS_13, hLcut_S, ?_⟩
    rw [hpref_S, ← hsp_left]
    -- Every cut block in `0 :: pref ++ [L.length]` lies inside `[0 .. L.length]`, where `S` and `S_u` agree!
    have hbnd : ∀ p ∈ cutsToBlocks (0 :: pref ++ [L.length]), p.1 ≤ p.2 ∧ p.2 ≤ L.length := by
      intro ⟨a, b⟩ hab
      rcases mem_cutsToBlocks_cons_append 0 pref L.length a b hab with
        ⟨_, rfl, rfl⟩ | ⟨h0, t0, hl, rfl, rfl⟩ | hmid | ⟨init, last, hl, rfl, rfl⟩
      · exact ⟨Nat.zero_le _, Nat.le_refl _⟩
      · rw [hfs.2.2.2.1] at hl
        have hf := filterRangeAux_first_minimal (isLocalMin cU) 2 (L.length - 2) b t0 hl
        have hf1 := hf.1; have hf2 := hf.2.1; clear hf; exact ⟨by omega, by omega⟩
      · rw [hfs.2.2.2.1] at hmid
        have ha := filterRangeAux_adj_spec (isLocalMin cU) 2 (L.length - 2) a b hmid
        have ha1 := ha.1; have ha2 := ha.2.1; have ha3 := ha.2.2.1; clear ha; exact ⟨by omega, by omega⟩
      · rw [hfs.2.2.2.1] at hl
        have hl' := filterRangeAux_last_maximal (isLocalMin cU) 2 (L.length - 2) a init hl
        have hl1 := hl'.1; have hl2 := hl'.2.1; clear hl'; exact ⟨by omega, by omega⟩
    have hcongr : ∀ bs : List (Nat × Nat), (∀ p ∈ bs, p.1 ≤ p.2 ∧ p.2 ≤ L.length) →
        sliceBlocks S bs = sliceBlocks S_u bs := by
      intro bs hbs; induction bs with
      | nil => rfl
      | cons p tl ih =>
        rcases p with ⟨a, b⟩
        have hp := hbs (a, b) List.mem_cons_self
        simp only [sliceBlocks, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))⟩
        have hS_a : S = L ++ (M ++ R) := by simp [S, List.append_assoc]
        have hSu_a : S_u = L ++ (P ++ B_suff.flatMap (blkChildren st)) := by rw [hSu_eq, List.append_assoc]
        rw [hS_a, hSu_a, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
            List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact hcongr _ hbnd

/-- **Right Canonical Block Stitching Lemma**:
    If `B_pop ++ B_keep` is a suffix of `nodeExpToLvl st (lvl + 1) v` for a `CanonRootBounded` `v`
    with `B_keep ≠ []` and `8 ≤ B_pop.length`, then in ANY `S = L ++ (midRest ++ Q) ++ R`
    (where `Q = B_pop.flatMap blkChildren`, `R = B_keep.flatMap blkChildren`), `L.length + M.length`
    is a true `isLocalMin` cut of `S` and all blocks on `[L.length + M.length .. S.length]` equal
    `B_keep.map blkChildren`! -/
theorem canon_right_suffix_blocks_stitch (st : DetLCStore) (_hwf : StoreWF st) (B v lvl : Nat)
    (hodd : lvl % 2 = 1) (hcb : CanonRootBounded st B v) (hlv : lvl + 1 ≤ nodeLvl st v)
    (B_pref B_pop B_keep : List Nat) (hkeep_ne : B_keep ≠ []) (hpop_len : 8 ≤ B_pop.length)
    (hBv : nodeExpToLvl st (lvl + 1) v = B_pref ++ B_pop ++ B_keep)
    (L midRest : List Nat) :
    let Q := B_pop.flatMap (blkChildren st)
    let R := B_keep.flatMap (blkChildren st)
    let M := midRest ++ Q
    let S := L ++ M ++ R
    let cS := cvColorTo6 B S
    2 ≤ R.length ∧ 13 ≤ S.length ∧
    isLocalMin cS (L.length + M.length) = true ∧
    sliceBlocks S (cutsToBlocks ((L.length + M.length) ::
      filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) ++ [S.length])) =
      B_keep.map (blkChildren st) := by
  let S_v := nodeExpToLvl st lvl v
  let B_v := nodeExpToLvl st (lvl + 1) v
  let cV := cvColorTo6 B S_v
  let prefFlat := B_pref.flatMap (blkChildren st)
  let Q := B_pop.flatMap (blkChildren st)
  let R := B_keep.flatMap (blkChildren st)
  let M := midRest ++ Q
  let S := L ++ M ++ R
  let cS := cvColorTo6 B S
  have hBv' : B_v = B_pref ++ B_pop ++ B_keep := hBv
  have hBlk : IsBlkStep st B lvl S_v B_v := (hcb.1.2.2 lvl (by omega)).2.1 hodd
  have hSv_eq : S_v = prefFlat ++ Q ++ R := by
    rw [← isBlkStep_expandOne hBlk]
    have h1 : ∀ l : List Nat, (∀ b ∈ l, ∃ ch len, b < st.length ∧ st[b]? = some (.blk (lvl + 1) ch len)) →
        l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
      flatMap_congr fun b hb => by rcases hl b hb with ⟨ch, len, _, hget⟩; simp [expandOne, blkChildren, hget]
    rw [h1 B_v hBlk.2.1, hBv', List.flatMap_append, List.flatMap_append]
  have hblk_ge2 : ∀ l : List Nat, (∀ b ∈ l, b ∈ B_v) → 2 * l.length ≤ (l.flatMap (blkChildren st)).length := by
    intro l hl; induction l with
    | nil => simp
    | cons b bt ih =>
      have h2 := (hcb.2 lvl (by omega) hodd b (hl b List.mem_cons_self)).1
      have hsub := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have hR_ge2 : 2 ≤ R.length := by
    have h1 := hblk_ge2 B_keep (fun b hb => by rw [hBv']; exact List.mem_append_right _ hb)
    change 2 * B_keep.length ≤ R.length at h1
    cases B_keep with | nil => exact False.elim (hkeep_ne rfl) | cons _ _ => simp at h1; omega
  have hQ_ge16 : 16 ≤ Q.length := by
    have h1 := hblk_ge2 B_pop (fun b hb => by rw [hBv']; exact List.mem_append_left _ (List.mem_append_right _ hb))
    change 2 * B_pop.length ≤ Q.length at h1
    omega
  have hSv_13 : 13 ≤ S_v.length := by rw [hSv_eq]; simp; omega
  have hS_13 : 13 ≤ S.length := by simp [S, M]; omega
  -- Split off last element `qLast` of `Q` and apply exact right-suffix invariance `cvIter_suffix_exact`!
  cases hspQ : splitLast Q with
  | none => exact False.elim (by have h := (splitLast_none_iff Q).mp hspQ; rw [h] at hQ_ge16; simp at hQ_ge16)
  | some pq =>
    rcases pq with ⟨Qinit, qLast⟩
    have hQ_eq : Q = Qinit ++ [qLast] := splitLast_some_spec hspQ
    have hS_suf : S = (L ++ midRest ++ Qinit) ++ (qLast :: R) := by
      simp [S, M, hQ_eq, List.append_assoc]
    have hSv_suf : S_v = (prefFlat ++ Qinit) ++ (qLast :: R) := by
      rw [hSv_eq, hQ_eq]; simp [List.append_assoc]
    have hdropS := cvIter_suffix_exact (cvRounds B) (L ++ midRest ++ Qinit) (qLast :: R) (by simp; omega)
    have hdropV := cvIter_suffix_exact (cvRounds B) (prefFlat ++ Qinit) (qLast :: R) (by simp; omega)
    have hc_eq_tail : ∀ j, cS.getD (L.length + M.length - 1 + j) 0 = cV.getD (prefFlat.length + Q.length - 1 + j) 0 := by
      intro j
      have hlen1 : (L ++ midRest ++ Qinit).length = L.length + M.length - 1 := by
        simp [M, hQ_eq]; omega
      have hlen2 : (prefFlat ++ Qinit).length = prefFlat.length + Q.length - 1 := by
        simp [hQ_eq]
      have g1 : cS.getD ((L ++ midRest ++ Qinit).length + j) 0 = (cS.drop (L ++ midRest ++ Qinit).length).getD j 0 := by
        simp only [List.getD, List.getElem?_drop]
      have g2 : cV.getD ((prefFlat ++ Qinit).length + j) 0 = (cV.drop (prefFlat ++ Qinit).length).getD j 0 := by
        simp only [List.getD, List.getElem?_drop]
      rw [← hlen1, ← hlen2, g1, g2]
      change ((cvIter (cvRounds B) S).drop _).getD j 0 = ((cvIter (cvRounds B) S_v).drop _).getD j 0
      rw [hS_suf, hSv_suf, hdropS, hdropV]
    have hlm_eq : ∀ k, k + 1 < R.length →
        isLocalMin cS (L.length + M.length + k) = isLocalMin cV (prefFlat.length + Q.length + k) := by
      intro k hk
      unfold isLocalMin
      have ha1 : 1 ≤ L.length + M.length + k := by simp [M]; omega
      have hb1 : L.length + M.length + k + 1 < cS.length := by rw [cvColorTo6_length]; simp [S, M]; omega
      have ha2 : 1 ≤ prefFlat.length + Q.length + k := by omega
      have hb2 : prefFlat.length + Q.length + k + 1 < cV.length := by rw [cvColorTo6_length, hSv_eq]; simp; omega
      have e1 : L.length + M.length + k - 1 = L.length + M.length - 1 + k := by simp [M]; omega
      have e2 : L.length + M.length + k = L.length + M.length - 1 + (k + 1) := by simp [M]; omega
      have e3 : L.length + M.length + k + 1 = L.length + M.length - 1 + (k + 2) := by simp [M]; omega
      have f1 : prefFlat.length + Q.length + k - 1 = prefFlat.length + Q.length - 1 + k := by omega
      have f2 : prefFlat.length + Q.length + k = prefFlat.length + Q.length - 1 + (k + 1) := by omega
      have f3 : prefFlat.length + Q.length + k + 1 = prefFlat.length + Q.length - 1 + (k + 2) := by omega
      simp only [ha1, hb1, ha2, hb2, true_and, e1, f1, hc_eq_tail k]
      rw [e3, f3, hc_eq_tail (k + 2), e2, f2, hc_eq_tail (k + 1)]
    have hrawV : localMinCuts cV = 0 :: filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length] := by
      unfold localMinCuts; rw [if_neg (by rw [cvColorTo6_length]; omega)]
      unfold rawLocalMinCuts interiorLocalMinCuts; rw [cvColorTo6_length, if_neg (by omega)]
    have hincV : StrictlyInc (0 :: filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length]) := by
      have h1 := strictlyInc_filterRangeAux (isLocalMin cV) 2 (S_v.length - 3)
      have h2 : StrictlyInc (0 :: filterRangeAux (isLocalMin cV) 2 (S_v.length - 3)) := by
        cases hf : filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) with
        | nil => trivial
        | cons y yt =>
          rw [hf] at h1
          have hm := ((filterRangeAux_mem_iff _ _ _ y).mp (by rw [hf]; exact List.mem_cons_self)).1
          exact ⟨by omega, h1⟩
      exact strictlyInc_append_last _ S_v.length h2 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxm
        · omega
        · have hi := (filterRangeAux_mem_iff _ _ _ x).mp hxm; omega)
    have hleV : ∀ x ∈ 0 :: filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length], x ≤ S_v.length := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · omega
      · rcases List.mem_append.mp hx1 with hxm | hxs
        · have hi := (filterRangeAux_mem_iff _ _ _ x).mp hxm; omega
        · simp only [List.mem_singleton] at hxs; omega
    have hsliceV : sliceBlocks S_v (cutsToBlocks (0 :: filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length])) =
        (B_pref ++ B_pop).map (blkChildren st) ++ B_keep.map (blkChildren st) := by
      rw [← hrawV]; change sliceBlocks S_v (localMinBlocks cV) = _
      rw [← hBlk.2.2, hBv', List.map_append]
    have hpref_ne : (B_pref ++ B_pop).map (blkChildren st) ≠ [] := by
      cases B_pop with
      | nil => simp only [List.length_nil] at hpop_len; omega
      | cons _ _ => intro h; have := congrArg List.length h; simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at this; omega
    have hkeep_map_ne : B_keep.map (blkChildren st) ≠ [] := by
      cases B_keep with | nil => exact False.elim (hkeep_ne rfl) | cons _ _ => intro h; cases h
    have hsplit := cutsToBlocks_split_at_block_boundary S_v 0
      (filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length]) hincV hleV
      ((B_pref ++ B_pop).map (blkChildren st)) (B_keep.map (blkChildren st)) hpref_ne hkeep_map_ne hsliceV
    rcases hsplit with ⟨pref, suff, hrest_eq, hsuff_ne, _, hsp_right⟩
    have hflat_len : ((B_pref ++ B_pop).map (blkChildren st)).flatten.length = prefFlat.length + Q.length := by
      rw [map_flatten_eq_flatMap, List.flatMap_append, List.length_append]
    rw [Nat.zero_add, hflat_len] at hrest_eq hsp_right
    cases hsp_s : splitLast suff with
    | none => exact False.elim (hsuff_ne ((splitLast_none_iff suff).mp hsp_s))
    | some ps =>
      rcases ps with ⟨suffInt, lastS⟩
      have hsuff_eq := splitLast_some_spec hsp_s
      rw [hsuff_eq] at hrest_eq hsp_right
      have hrest_eq' : filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) ++ [S_v.length] =
          (pref ++ [prefFlat.length + Q.length] ++ suffInt) ++ [lastS] := by simpa [List.append_assoc] using hrest_eq
      have hlast_eq : lastS = S_v.length := by
        have h1 := List.append_inj_right' hrest_eq' rfl
        simp only [List.cons.injEq, and_true] at h1; exact h1.symm
      rw [hlast_eq] at hsp_right
      have hfilt_eq : filterRangeAux (isLocalMin cV) 2 (S_v.length - 3) =
          pref ++ [prefFlat.length + Q.length] ++ suffInt := List.append_inj_left' hrest_eq' rfl
      have hfs := filterRangeAux_split_at (isLocalMin cV) 2 (S_v.length - 3) pref suffInt (prefFlat.length + Q.length) hfilt_eq
      have hRcut_S : isLocalMin cS (L.length + M.length) = true := by
        have h0 := hlm_eq 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]; exact hfs.1
      have hlen_rem : 2 + (S_v.length - 3) - (prefFlat.length + Q.length + 1) = R.length - 2 := by
        rw [hSv_eq]; simp; omega
      have hsuffInt_eq : suffInt = filterRangeAux (isLocalMin cV) (prefFlat.length + Q.length + 1) (R.length - 2) := by
        rw [← hlen_rem]; exact hfs.2.2.2.2
      have hshift_eq : filterRangeAux (isLocalMin cS) (L.length + M.length + 1) (R.length - 2) =
          suffInt.map (fun t => t + (L.length + M.length + 1) - (prefFlat.length + Q.length + 1)) := by
        rw [hsuffInt_eq]
        exact filterRangeAux_congr_shift (isLocalMin cS) (isLocalMin cV)
          (L.length + M.length + 1) (prefFlat.length + Q.length + 1) (R.length - 2) (fun j hj => by
            have h1 := hlm_eq (1 + j) (by omega)
            rw [show L.length + M.length + 1 + j = L.length + M.length + (1 + j) by omega,
                show prefFlat.length + Q.length + 1 + j = prefFlat.length + Q.length + (1 + j) by omega]
            exact h1)
      refine ⟨hR_ge2, hS_13, hRcut_S, ?_⟩
      rw [← hsp_right, hshift_eq]
      -- Match shifted blocks on `S` against `S_v` (both equal `R` at their tail!)
      have hcuts_map :
          (L.length + M.length) ::
            (suffInt.map (fun t => t + (L.length + M.length + 1) - (prefFlat.length + Q.length + 1)) ++ [S.length]) =
          ((prefFlat.length + Q.length) :: (suffInt ++ [S_v.length])).map
            (fun t => (L.length + M.length) + (t - (prefFlat.length + Q.length))) := by
        simp only [List.map_cons, List.map_append, List.map_nil, List.cons.injEq]
        refine ⟨by omega, ?_⟩
        congr 1
        · apply List.map_congr_left; intro t ht
          rw [hsuffInt_eq] at ht
          have hi := (filterRangeAux_mem_iff _ _ _ t).mp ht; omega
        · simp only [List.cons.injEq, and_true]; rw [hSv_eq]; simp [S]; omega
      have hcuts_sub : ∀ l : List Nat,
          cutsToBlocks (l.map (fun t => (L.length + M.length) + (t - (prefFlat.length + Q.length)))) =
          (cutsToBlocks l).map (fun p =>
            ((L.length + M.length) + (p.1 - (prefFlat.length + Q.length)),
             (L.length + M.length) + (p.2 - (prefFlat.length + Q.length)))) := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ihl =>
          cases tl with
          | nil => rfl
          | cons b br =>
            simp only [List.map_cons] at ihl
            simp only [List.map_cons, cutsToBlocks, ihl]
      have hct_eq := hcuts_sub ((prefFlat.length + Q.length) :: (suffInt ++ [S_v.length]))
      simp only [List.cons_append] at hcuts_map ⊢
      rw [hcuts_map, hct_eq]
      have hbnd : ∀ p ∈ cutsToBlocks ((prefFlat.length + Q.length) :: (suffInt ++ [S_v.length])),
          prefFlat.length + Q.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S_v.length := by
        intro ⟨a, b⟩ hab
        rcases mem_cutsToBlocks_cons_append (prefFlat.length + Q.length) suffInt S_v.length a b hab with
          ⟨_, rfl, rfl⟩ | ⟨h0, t0, hl, rfl, rfl⟩ | hmid | ⟨init, last, hl, rfl, rfl⟩
        · exact ⟨Nat.le_refl _, by rw [hSv_eq]; simp, Nat.le_refl _⟩
        · rw [hsuffInt_eq] at hl
          have hf := filterRangeAux_first_minimal (isLocalMin cV) (prefFlat.length + Q.length + 1) (R.length - 2) b t0 hl
          have hf1 := hf.1; have hf2 := hf.2.1; clear hf
          have hSvL : S_v.length = prefFlat.length + Q.length + R.length := by rw [hSv_eq, List.length_append, List.length_append]
          exact ⟨by omega, by omega, by omega⟩
        · rw [hsuffInt_eq] at hmid
          have ha := filterRangeAux_adj_spec (isLocalMin cV) (prefFlat.length + Q.length + 1) (R.length - 2) a b hmid
          have ha1 := ha.1; have ha2 := ha.2.1; have ha3 := ha.2.2.1; clear ha
          have hSvL : S_v.length = prefFlat.length + Q.length + R.length := by rw [hSv_eq, List.length_append, List.length_append]
          exact ⟨by omega, by omega, by omega⟩
        · rw [hsuffInt_eq] at hl
          have hl' := filterRangeAux_last_maximal (isLocalMin cV) (prefFlat.length + Q.length + 1) (R.length - 2) a init hl
          have hl1 := hl'.1; have hl2 := hl'.2.1; clear hl'
          have hSvL : S_v.length = prefFlat.length + Q.length + R.length := by rw [hSv_eq, List.length_append, List.length_append]
          exact ⟨by omega, by omega, by omega⟩
      have hslice_eq : ∀ bs : List (Nat × Nat),
          (∀ p ∈ bs, prefFlat.length + Q.length ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S_v.length) →
          sliceBlocks S (bs.map (fun p =>
            ((L.length + M.length) + (p.1 - (prefFlat.length + Q.length)),
             (L.length + M.length) + (p.2 - (prefFlat.length + Q.length))))) =
          sliceBlocks S_v bs := by
        intro bs hbs; induction bs with
        | nil => rfl
        | cons p tl ih =>
          rcases p with ⟨a, b⟩
          have hp := hbs (a, b) List.mem_cons_self
          simp only [sliceBlocks, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))⟩
          have hsub_len : (L.length + M.length) + (b - (prefFlat.length + Q.length)) -
                          ((L.length + M.length) + (a - (prefFlat.length + Q.length))) = b - a := by omega
          rw [hsub_len]
          have hd1 : S.drop ((L.length + M.length) + (a - (prefFlat.length + Q.length))) =
                     R.drop (a - (prefFlat.length + Q.length)) := by
            have hLM : (L ++ M).length = L.length + M.length := List.length_append
            rw [show S = (L ++ M) ++ R from rfl, ← hLM, list_drop_append_add (L ++ M) R]
          have hd2 : S_v.drop a = R.drop (a - (prefFlat.length + Q.length)) := by
            have hPQ : (prefFlat ++ Q).length = prefFlat.length + Q.length := List.length_append
            have ha_eq : a = (prefFlat ++ Q).length + (a - (prefFlat.length + Q.length)) := by omega
            conv => lhs; arg 1; rw [ha_eq]
            rw [hSv_eq, list_drop_append_add (prefFlat ++ Q) R]
          rw [hd1, hd2]
      exact hslice_eq _ hbnd

/-! ============================================================================
    SECTION 2B-2B: Single-Level `reparseStep`, `reparseLoop`, & `reparseBuckets`
    ============================================================================ -/

theorem getLastD_eq_getD_sub_one (xs : List Nat) (hne : xs ≠ []) :
    xs.getLastD 0 = xs.getD (xs.length - 1) 0 := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b br =>
      have hsub := ih (by intro h; cases h)
      change (b :: br).getLastD 0 = (a :: b :: br).getD ((b :: br).length) 0
      rw [hsub]
      simp only [List.length_cons, List.getD, List.getElem?_cons_succ]
      congr 1

theorem getLastD_append_right (A B : List Nat) (hB : B ≠ []) :
    (A ++ B).getLastD 0 = B.getLastD 0 := by
  rw [getLastD_eq_getD_sub_one (A ++ B) (by intro h; rw [List.append_eq_nil_iff] at h; exact hB h.2),
      getLastD_eq_getD_sub_one B hB]
  have hlen : 1 ≤ B.length := by cases B with | nil => exact False.elim (hB rfl) | cons _ _ => simp
  have heq : (A ++ B).length - 1 = A.length + (B.length - 1) := by simp; omega
  rw [heq, list_getD_append_right]

theorem properRunList_append_of_boundary {st : DetLCStore} {lvl : Nat} {A B : List Nat}
    (hA : ProperRunList st lvl A) (hB : ProperRunList st lvl B)
    (hbd : A ≠ [] → B ≠ [] → runChild st (A.getLastD 0) ≠ runChild st (B.headD 0)) :
    ProperRunList st lvl (A ++ B) := by
  refine ⟨fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2
      · exact hA.1 u h1
      · exact hB.1 u h2,
    fun i hi => ?_⟩
  by_cases hlt : i + 1 < A.length
  · rw [list_getD_append_left A B i (by omega), list_getD_append_left A B (i + 1) hlt]
    exact hA.2 i hlt
  · by_cases heq : i + 1 = A.length
    · have hAne : A ≠ [] := by cases A with | nil => simp only [List.length_nil] at heq; omega | cons _ _ => intro h; cases h
      have hBne : B ≠ [] := by
        cases B with
        | nil => simp only [List.length_append, List.length_nil] at hi; omega
        | cons _ _ => intro h; cases h
      rw [list_getD_append_left A B i (by omega),
          show i + 1 = A.length + 0 by omega, list_getD_append_right A B 0,
          show i = A.length - 1 by omega, ← getLastD_eq_getD_sub_one A hAne]
      have hhd : B.getD 0 0 = B.headD 0 := by cases B with | nil => rfl | cons _ _ => rfl
      rw [hhd]; exact hbd hAne hBne
    · have hge : A.length ≤ i := by omega
      have e1 : i = A.length + (i - A.length) := by omega
      have e2 : i + 1 = A.length + (i - A.length + 1) := by omega
      rw [e1, list_getD_append_right A B (i - A.length),
          show A.length + (i - A.length) + 1 = A.length + (i - A.length + 1) by omega,
          list_getD_append_right A B (i - A.length + 1)]
      exact hB.2 (i - A.length) (by simp at hi; omega)

theorem properRunList_boundary_ne {st : DetLCStore} {lvl : Nat} {A B : List Nat}
    (hp : ProperRunList st lvl (A ++ B)) (hA : A ≠ []) (hB : B ≠ []) :
    runChild st (A.getLastD 0) ≠ runChild st (B.headD 0) := by
  have hAl : 1 ≤ A.length := by cases A with | nil => exact False.elim (hA rfl) | cons _ _ => simp
  have hBl : 1 ≤ B.length := by cases B with | nil => exact False.elim (hB rfl) | cons _ _ => simp
  have hne := hp.2 (A.length - 1) (by simp; omega)
  rw [list_getD_append_left A B (A.length - 1) (by omega),
      show A.length - 1 + 1 = A.length + 0 by omega, list_getD_append_right A B 0,
      ← getLastD_eq_getD_sub_one A hA] at hne
  have hhd : B.getD 0 0 = B.headD 0 := by cases B with | nil => rfl | cons _ _ => rfl
  rw [hhd] at hne; exact hne

theorem list_flatten_len_ge_two_mul {xs : List (List Nat)} (h2 : ∀ x ∈ xs, 2 ≤ x.length) :
    2 * xs.length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    have ha := h2 a List.mem_cons_self
    have hsub := ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

theorem list_append_cancel_both {α : Type} {A C M1 M2 : List α}
    (h : A ++ M1 ++ C = A ++ M2 ++ C) : M1 = M2 := by
  have h1 : A ++ (M1 ++ C) = A ++ (M2 ++ C) := by simpa [List.append_assoc] using h
  have h2 : M1 ++ C = M2 ++ C := List.append_cancel_left h1
  exact List.append_cancel_right h2

/-- Per-iteration store node growth budget & work budget for `reparseLoop`. -/
def iterNodeBudget (B H : Nat) : Nat := (cvRounds B + 18) * (H + 35)

def iterWorkBudget (B H S : Nat) : Nat :=
  50 * iterNodeBudget B H * (S + 1) + 600 * (iterNodeBudget B H) ^ 3

theorem iterWorkBudget_mono {B H S1 S2 : Nat} (h : S1 ≤ S2) :
    iterWorkBudget B H S1 ≤ iterWorkBudget B H S2 := by
  unfold iterWorkBudget
  have hm := Nat.mul_le_mul_left (50 * iterNodeBudget B H) (by omega : S1 + 1 ≤ S2 + 1)
  omega

/-- Outcome of a single odd-level step `2*j + 1 → 2*(j+1) + 1` in `reparseLoop`. -/
inductive ReparseStepRes where
  | done (st : DetLCStore) (root : Nat) (work : Nat)
  | cont (st : DetLCStore) (L_hi : List (List Nat)) (mid : List Nat) (R_hi : List (List Nat)) (work : Nat)

/-- Single executable level step of `reparseLoop` at odd level `lvl = 2 * j + 1`. -/
def reparseStep (B j : Nat) (st : DetLCStore)
    (L_hi : List (List Nat)) (mid : List Nat) (R_hi : List (List Nat)) : ReparseStepRes :=
  let lvl := 2 * j + 1
  let r := cvRounds B
  if isAllEmpty L_hi && isAllEmpty R_hi && mid.length == 1 then
    .done st (mid.headD 0) 1
  else
    let (st1, L_hi1, pBlks, w1) := popRightKBlks st (lvl + 2) (r + 8) L_hi
    let (st2, qBlks, R_hi1, w2) := popLeftKBlks st1 (lvl + 2) 8 R_hi
    let pFlat := pBlks.flatMap (blkChildren st2)
    let qFlat := qBlks.flatMap (blkChildren st2)
    let M := pFlat ++ mid ++ qFlat
    let hasL := !(isAllEmpty L_hi1)
    let hasR := !(isAllEmpty R_hi1)
    let (ctxL, wCtxL) :=
      if hasL then
        let (_, _, optBlk, wl) := popRightOneBlk st2 (lvl + 2) L_hi1
        match optBlk with
        | some blk => ([(blkChildren st2 blk).getLastD 0], wl + 1)
        | none => ([], wl + 1)
      else ([], 1)
    let (ctxR, wCtxR) :=
      if hasR then
        let (_, rBlks, _, wr) := popLeftKBlks st2 (lvl + 2) (r + 1) R_hi1
        ((rBlks.flatMap (blkChildren st2)).take (r + 1), wr + 1)
      else ([], 1)
    let chunks := localMinBlocksWindow B ctxL M ctxR hasL hasR
    let winLen := ctxL.length + M.length + ctxR.length + 1
    let wWin := (r + 2) * winLen * winLen
    let (st3, midEven, w3) := internBlks st2 (lvl + 1) chunks
    if !hasL && !hasR && midEven.length == 1 then
      .done st3 (midEven.headD 0) (w1 + w2 + wCtxL + wCtxR + wWin + w3 + 1)
    else
      let (st4, midRuns, w4) := rleCondenseNodes st3 (lvl + 2) midEven
      let (st5, L_hi_next, lRuns, w5) := extractBottomLeft st4 (lvl + 2) L_hi1
      let (st6, rRuns, R_hi_next, w6) := extractBottomRight st5 (lvl + 2) R_hi1
      let (st7, midNext, w7) := mergeRuns st6 (lvl + 2) (lRuns ++ midRuns ++ rRuns)
      .cont st7 L_hi_next midNext R_hi_next (w1 + w2 + wCtxL + wCtxR + wWin + w3 + w4 + w5 + w6 + w7 + 1)

theorem reparseStep_spec (B H j : Nat) (u_opt v_opt : Option Nat) (w : List Nat) (hw_ne : w ≠ [])
    (st : DetLCStore) (hwf : StoreWF st) (hint : StoreInterned st)
    (L_hi : List (List Nat)) (mid : List Nat) (R_hi : List (List Nat))
    (hL_inv : LeftBucketsInv st B u_opt (2 * j + 3) L_hi) (hL_len : L_hi.length ≤ H)
    (hR_inv : RightBucketsInv st B v_opt (2 * j + 3) R_hi) (hR_len : R_hi.length ≤ H)
    (hmid_len : mid.length ≤ 11 * cvRounds B + 220)
    (hseq : IsCanonLevelSeq st B w (2 * j + 1)
      ((expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st))) :
    match reparseStep B j st L_hi mid R_hi with
    | .done st' root work =>
        StoreWF st' ∧ StoreInterned st' ∧ StoreExtends st st' ∧
        IsCanonRoot st' B root ∧ nodeFlatten st' root = w ∧
        st'.length ≤ st.length + iterNodeBudget B H ∧
        work ≤ iterWorkBudget B H st'.length
    | .cont st' L' mid' R' work =>
        StoreWF st' ∧ StoreInterned st' ∧ StoreExtends st st' ∧
        LeftBucketsInv st' B u_opt (2 * (j + 1) + 3) L' ∧ L'.length ≤ H ∧
        RightBucketsInv st' B v_opt (2 * (j + 1) + 3) R' ∧ R'.length ≤ H ∧
        mid'.length ≤ 11 * cvRounds B + 220 ∧
        IsCanonLevelSeq st' B w (2 * (j + 1) + 1)
          ((expandLeftEven st' L').flatMap (blkChildren st') ++ mid' ++ (expandRightEven st' R').flatMap (blkChildren st')) ∧
        st'.length ≤ st.length + iterNodeBudget B H ∧
        work ≤ iterWorkBudget B H st'.length := by
  let lvl := 2 * j + 1
  let r := cvRounds B
  let P := iterNodeBudget B H
  have hP_def : P = (r + 18) * (H + 35) := rfl
  have hP_ge : 630 ≤ P := Nat.le_trans (by decide : 630 ≤ 18 * 35) (Nat.mul_le_mul (by omega) (by omega))
  unfold reparseStep; dsimp only
  by_cases hdone1 : (isAllEmpty L_hi && isAllEmpty R_hi && (mid.length == 1)) = true
  · rw [if_pos hdone1]
    simp only [Bool.and_eq_true, nat_beq_eq_true_iff] at hdone1
    rcases hdone1 with ⟨⟨hLe, hRe⟩, hml1⟩
    have hL0 : expandLeftEven st L_hi = [] := by unfold expandLeftEven; rw [expandLeftOdd_allEmpty st L_hi hLe]; rfl
    have hR0 : expandRightEven st R_hi = [] := by unfold expandRightEven; rw [expandRightOdd_allEmpty st R_hi hRe]; rfl
    cases mid with
    | nil => exact False.elim (by simp only [List.length_nil] at hml1; omega)
    | cons root mt =>
      cases mt with
      | cons _ _ => exact False.elim (by simp only [List.length_cons] at hml1; omega)
      | nil =>
        rw [hL0, hR0] at hseq
        simp only [List.flatMap_nil, List.nil_append, List.append_nil] at hseq
        have hcr := isCanonLevelSeq_singleton_isCanonRoot hwf (by omega) hseq
        refine ⟨hwf, hint, storeExtends_refl st, hcr.1, hcr.2, Nat.le_add_right _ _, ?_⟩
        unfold iterWorkBudget; change 1 ≤ 50 * P * (st.length + 1) + 600 * P ^ 3
        have : 1 ≤ 50 * P * (st.length + 1) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
        omega
  · rw [if_neg hdone1]
    -- Pop K_L = r + 8 from L_hi and K_R = 8 from R_hi
    have hpopL := popRightKBlks_spec st B u_opt (lvl + 2) (by omega) (r + 8) L_hi hwf hint hL_inv
    rcases hc1 : popRightKBlks st (lvl + 2) (r + 8) L_hi with ⟨st1, L_hi1, pBlks, w1⟩
    rw [hc1] at hpopL; dsimp only at hpopL ⊢
    rcases hpopL with ⟨hwf1, hint1, hext1, hlen1, hLlen1, hLinv1, hLev1, hplen1, hpne1, hw1⟩
    have hRinv1 := rightBucketsInv_extends hwf hext1 (by omega) hR_inv
    have hpopR := popLeftKBlks_spec st1 B v_opt (lvl + 2) (by omega) 8 R_hi hwf1 hint1 hRinv1
    rcases hc2 : popLeftKBlks st1 (lvl + 2) 8 R_hi with ⟨st2, qBlks, R_hi1, w2⟩
    rw [hc2] at hpopR; dsimp only at hpopR ⊢
    rcases hpopR with ⟨hwf2, hint2, hext2, hlen2, hRlen2, hRinv2, hRev2, hqlen2, hqne2, hw2⟩
    have hext02 := storeExtends_trans hext1 hext2
    have hLinv2 := leftBucketsInv_extends hwf1 hext2 (by omega) hLinv1
    have hseq2 := isCanonLevelSeq_extends hwf hext02 hseq
    -- Show `pBlks` & `qBlks` are valid blocks of `u`/`v` with fanout in `[2, 11]`!
    have hB_L_info : ∀ b ∈ expandLeftEven st L_hi,
        b < st.length ∧ 2 ≤ (blkChildren st2 b).length ∧ (blkChildren st2 b).length ≤ 11 ∧
        blkChildren st2 b = blkChildren st b := by
      intro b hb
      have hne_L : isAllEmpty L_hi = false := by
        cases h : isAllEmpty L_hi with
        | false => rfl
        | true =>
          have h0 : expandLeftEven st L_hi = [] := by unfold expandLeftEven; rw [expandLeftOdd_allEmpty st L_hi h]; rfl
          rw [h0] at hb; cases hb
      cases L_hi with
      | nil => simp [isAllEmpty] at hne_L
      | cons lb lr =>
        rcases hL_inv.2.2.2.2 hne_L with ⟨u, _, hcb, hlv, suff, hsuff⟩
        have hmem_u : b ∈ nodeExpToLvl st (lvl + 1) u := by
          have e : 2 * j + 3 - 1 = lvl + 1 := by omega
          rw [e] at hsuff; rw [hsuff]; exact List.mem_append_left _ hb
        have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) u hcb.1.1 (by omega) b hmem_u).1
        have hbe := storeExtends_blkChildren hext02 hblt
        have h2_11 := hcb.2 lvl (by omega) (by omega) b hmem_u
        exact ⟨hblt, by rw [hbe]; exact h2_11.1, by rw [hbe]; exact h2_11.2, hbe⟩
    have hB_R_info : ∀ b ∈ expandRightEven st R_hi,
        b < st.length ∧ 2 ≤ (blkChildren st2 b).length ∧ (blkChildren st2 b).length ≤ 11 ∧
        blkChildren st2 b = blkChildren st b := by
      intro b hb
      have hne_R : isAllEmpty R_hi = false := by
        cases h : isAllEmpty R_hi with
        | false => rfl
        | true =>
          have h0 : expandRightEven st R_hi = [] := by unfold expandRightEven; rw [expandRightOdd_allEmpty st R_hi h]; rfl
          rw [h0] at hb; cases hb
      cases R_hi with
      | nil => simp [isAllEmpty] at hne_R
      | cons rb rr =>
        rcases hR_inv.2.2.2.2 hne_R with ⟨v, _, hcb, hlv, pref, hpref⟩
        have hmem_v : b ∈ nodeExpToLvl st (lvl + 1) v := by
          have e : 2 * j + 3 - 1 = lvl + 1 := by omega
          rw [e] at hpref; rw [hpref]; exact List.mem_append_right _ hb
        have hblt := (nodeExpToLvl_mem_spec st hwf (lvl + 1) v hcb.1.1 (by omega) b hmem_v).1
        have hbe := storeExtends_blkChildren hext02 hblt
        have h2_11 := hcb.2 lvl (by omega) (by omega) b hmem_v
        exact ⟨hblt, by rw [hbe]; exact h2_11.1, by rw [hbe]; exact h2_11.2, hbe⟩
    -- Express `S := seq_{2j+1}` as `L_flat ++ M ++ R_flat`!
    let B_L1 := expandLeftEven st2 L_hi1
    let B_R1 := expandRightEven st2 R_hi1
    let L_flat := B_L1.flatMap (blkChildren st2)
    let pFlat := pBlks.flatMap (blkChildren st2)
    let qFlat := qBlks.flatMap (blkChildren st2)
    let M := pFlat ++ mid ++ qFlat
    let R_flat := B_R1.flatMap (blkChildren st2)
    let S := L_flat ++ M ++ R_flat
    have hBL1_eq : B_L1 = expandLeftEven st1 L_hi1 := expandLeftEven_extends hwf1 hext2 (by omega) hLinv1
    have hLev02 : expandLeftEven st L_hi = B_L1 ++ pBlks := by rw [hBL1_eq]; exact hLev1
    have hRev02 : expandRightEven st R_hi = qBlks ++ B_R1 := by
      rw [← expandRightEven_extends hwf hext1 (by omega) hR_inv]; exact hRev2
    have hL_split : (expandLeftEven st L_hi).flatMap (blkChildren st) = L_flat ++ pFlat := by
      have hcongr : (expandLeftEven st L_hi).flatMap (blkChildren st) = (expandLeftEven st L_hi).flatMap (blkChildren st2) :=
        flatMap_congr fun b hb => (hB_L_info b hb).2.2.2.symm
      rw [hcongr, hLev02, List.flatMap_append]
    have hR_split : (expandRightEven st R_hi).flatMap (blkChildren st) = qFlat ++ R_flat := by
      have hcongr : (expandRightEven st R_hi).flatMap (blkChildren st) = (expandRightEven st R_hi).flatMap (blkChildren st2) :=
        flatMap_congr fun b hb => (hB_R_info b hb).2.2.2.symm
      rw [hcongr, hRev02, List.flatMap_append]
    have hS_eq : (expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st) = S := by
      rw [hL_split, hR_split]; simp [S, M, List.append_assoc]
    rw [hS_eq] at hseq2
    -- Length bounds on `pFlat`, `qFlat`, `M`!
    have hflat_le11 : ∀ (l : List Nat), (∀ b ∈ l, (blkChildren st2 b).length ≤ 11) →
        (l.flatMap (blkChildren st2)).length ≤ 11 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons b bt ih =>
        have h1 := hl b List.mem_cons_self
        have hsub := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have hpFlat_le : pFlat.length ≤ 11 * (r + 8) :=
      Nat.le_trans (hflat_le11 pBlks fun b hb => (hB_L_info b (by rw [hLev02]; exact List.mem_append_right _ hb)).2.2.1)
        (Nat.mul_le_mul_left 11 hplen1)
    have hqFlat_le : qFlat.length ≤ 88 :=
      Nat.le_trans (hflat_le11 qBlks fun b hb => (hB_R_info b (by rw [hRev02]; exact List.mem_append_left _ hb)).2.2.1)
        (Nat.mul_le_mul_left 11 hqlen2)
    have hM_le : M.length ≤ 22 * r + 396 := by simp [M]; omega
    have hM_ge2 : 2 ≤ M.length := by
      by_cases hLe : isAllEmpty L_hi = false
      · have hne_ev := expandLeftEven_ne_nil_of_not_allEmpty (by omega) hL_inv hLe
        have hp_ne : pBlks ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hLev02
          have hne_L1 : isAllEmpty L_hi1 = false := by
            cases h : isAllEmpty L_hi1 with
            | false => rfl
            | true =>
              have h0 : B_L1 = [] := by unfold B_L1 expandLeftEven; rw [expandLeftOdd_allEmpty st2 L_hi1 h]; rfl
              rw [h0] at hLev02; exact False.elim (hne_ev hLev02)
          have hplen := hpne1 hne_L1; rw [hnil] at hplen; simp only [List.length_nil] at hplen; omega
        cases hp : pBlks with
        | nil => exact False.elim (hp_ne hp)
        | cons b bt =>
          have h2 := (hB_L_info b (by rw [hLev02, hp]; exact List.mem_append_right _ List.mem_cons_self)).2.1
          simp [M, pFlat, hp]; omega
      · have hLe_t : isAllEmpty L_hi = true := by cases h : isAllEmpty L_hi with | true => rfl | false => exact False.elim (hLe h)
        by_cases hRe : isAllEmpty R_hi = false
        · have hne_ev := expandRightEven_ne_nil_of_not_allEmpty (by omega) hR_inv hRe
          have hq_ne : qBlks ≠ [] := by
            intro hnil; rw [hnil, List.nil_append] at hRev02
            have hne_R1 : isAllEmpty R_hi1 = false := by
              cases h : isAllEmpty R_hi1 with
              | false => rfl
              | true =>
                have h0 : B_R1 = [] := by unfold B_R1 expandRightEven; rw [expandRightOdd_allEmpty st2 R_hi1 h]; rfl
                rw [h0] at hRev02; exact False.elim (hne_ev hRev02)
            have hqlen := hqne2 hne_R1; rw [hnil] at hqlen; simp only [List.length_nil] at hqlen; omega
          cases hq : qBlks with
          | nil => exact False.elim (hq_ne hq)
          | cons b bt =>
            have h2 := (hB_R_info b (by rw [hRev02, hq]; exact List.mem_append_left _ List.mem_cons_self)).2.1
            simp [M, qFlat, hq]; omega
        · have hRe_t : isAllEmpty R_hi = true := by cases h : isAllEmpty R_hi with | true => rfl | false => exact False.elim (hRe h)
          have hS_ne := isCanonLevelSeq_nonempty_of_w hw_ne (2 * j + 1) S hseq2
          have hL0 : expandLeftEven st L_hi = [] := by unfold expandLeftEven; rw [expandLeftOdd_allEmpty st L_hi hLe_t]; rfl
          have hR0 : expandRightEven st R_hi = [] := by unfold expandRightEven; rw [expandRightOdd_allEmpty st R_hi hRe_t]; rfl
          have hmid_ne1 : mid.length ≠ 1 := by
            intro hm1; apply hdone1
            have hm1' : (mid.length == 1) = true := nat_beq_true hm1
            simp only [hLe_t, hRe_t, hm1', Bool.and_self]
          have hS_mid : S = mid := by
            rw [← hS_eq, hL0, hR0]; simp only [List.flatMap_nil, List.nil_append, List.append_nil]
          rw [hS_mid] at hS_ne
          have hmid_ge2 : 2 ≤ mid.length := by
            cases mid with | nil => exact False.elim (hS_ne rfl) | cons _ tl => cases tl with | nil => exact False.elim (hmid_ne1 rfl) | cons _ _ => simp only [List.length_cons]; omega
          simp [M]; omega
    -- Analyze `ctxL` and `ctxR` + their work bounds!
    let hasL := !(isAllEmpty L_hi1)
    let hasR := !(isAllEmpty R_hi1)
    have hL_empty_iff : L_flat = [] ↔ isAllEmpty L_hi1 = true := by
      constructor
      · intro hnil
        cases h : isAllEmpty L_hi1 with
        | true => rfl
        | false =>
          have hne := expandLeftEven_ne_nil_of_not_allEmpty (by omega) hLinv2 h
          cases hb : B_L1 with
          | nil => exact False.elim (hne hb)
          | cons b bt =>
            have h2 := (hB_L_info b (by rw [hLev02, hb]; exact List.mem_append_left _ List.mem_cons_self)).2.1
            unfold L_flat at hnil; rw [hb, List.flatMap_cons, List.append_eq_nil_iff] at hnil
            rw [hnil.1] at h2; simp only [List.length_nil] at h2; omega
      · intro ht
        have h0 : B_L1 = [] := by unfold B_L1 expandLeftEven; rw [expandLeftOdd_allEmpty st2 L_hi1 ht]; rfl
        unfold L_flat; rw [h0]; rfl
    have hR_empty_iff : R_flat = [] ↔ isAllEmpty R_hi1 = true := by
      constructor
      · intro hnil
        cases h : isAllEmpty R_hi1 with
        | true => rfl
        | false =>
          have hne := expandRightEven_ne_nil_of_not_allEmpty (by omega) hRinv2 h
          cases hb : B_R1 with
          | nil => exact False.elim (hne hb)
          | cons b bt =>
            have h2 := (hB_R_info b (by rw [hRev02, hb]; exact List.mem_append_right _ List.mem_cons_self)).2.1
            unfold R_flat at hnil; rw [hb, List.flatMap_cons, List.append_eq_nil_iff] at hnil
            rw [hnil.1] at h2; simp only [List.length_nil] at h2; omega
      · intro ht
        have h0 : B_R1 = [] := by unfold B_R1 expandRightEven; rw [expandRightOdd_allEmpty st2 R_hi1 ht]; rfl
        unfold R_flat; rw [h0]; rfl
    have hhasL_eq : (!L_flat.isEmpty) = hasL := by
      unfold hasL
      cases h : isAllEmpty L_hi1 with
      | true => rw [hL_empty_iff.mpr h]; rfl
      | false =>
        have hne : L_flat ≠ [] := fun hn => by rw [hL_empty_iff.mp hn] at h; cases h
        cases hl : L_flat with | nil => exact False.elim (hne hl) | cons _ _ => rfl
    have hhasR_eq : (!R_flat.isEmpty) = hasR := by
      unfold hasR
      cases h : isAllEmpty R_hi1 with
      | true => rw [hR_empty_iff.mpr h]; rfl
      | false =>
        have hne : R_flat ≠ [] := fun hn => by rw [hR_empty_iff.mp hn] at h; cases h
        cases hr : R_flat with | nil => exact False.elim (hne hr) | cons _ _ => rfl
    -- Evaluate `ctxL` and `ctxR`!
    let ctxL_pair :=
      if hasL then
        let (_, _, optBlk, wl) := popRightOneBlk st2 (lvl + 2) L_hi1
        match optBlk with
        | some blk => ([(blkChildren st2 blk).getLastD 0], wl + 1)
        | none => ([], wl + 1)
      else ([], 1)
    let ctxR_pair :=
      if hasR then
        let (_, rBlks, _, wr) := popLeftKBlks st2 (lvl + 2) (r + 1) R_hi1
        ((rBlks.flatMap (blkChildren st2)).take (r + 1), wr + 1)
      else ([], 1)
    have hctxL_spec :
        ctxL_pair.1.length ≤ 1 ∧
        ctxL_pair.2 ≤ (H + 1) * (st2.length + H + 2) + 1 ∧
        ((L_flat = [] ∧ ctxL_pair.1 = [] ∧ B_L1 = []) ∨
         (2 ≤ L_flat.length ∧ 13 ≤ S.length ∧
          isLocalMin (cvColorTo6 B S) L_flat.length = true ∧
          ctxL_pair.1 = [L_flat.getD (L_flat.length - 1) 0] ∧
          sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin (cvColorTo6 B S)) 2 (L_flat.length - 2) ++ [L_flat.length])) =
            B_L1.map (blkChildren st2))) := by
      unfold ctxL_pair
      cases hLe1 : isAllEmpty L_hi1 with
      | true =>
        have hhf : hasL = false := by simp [hasL, hLe1]
        rw [if_neg (by rw [hhf]; decide)]
        have h0 : B_L1 = [] := by unfold B_L1 expandLeftEven; rw [expandLeftOdd_allEmpty st2 L_hi1 hLe1]; rfl
        have h1 : L_flat = [] := by unfold L_flat; rw [h0]; rfl
        refine ⟨by simp, by omega, Or.inl ⟨h1, rfl, h0⟩⟩
      | false =>
        have hht : hasL = true := by simp [hasL, hLe1]
        rw [if_pos hht]
        have hpk := popRightOneBlk_spec st2 B u_opt (lvl + 2) (by omega) L_hi1 hwf2 hint2 hLinv2
        rcases hcp : popRightOneBlk st2 (lvl + 2) L_hi1 with ⟨stP, LP, optB, wl⟩
        rw [hcp] at hpk; dsimp only at hpk ⊢
        rcases hpk with ⟨_, _, _, hstP_le, _, _, hoptB, hwl⟩
        cases hob : optB with
        | none =>
          rw [hob] at hoptB
          exact False.elim (expandLeftEven_ne_nil_of_not_allEmpty (by omega) hLinv2 hLe1 hoptB.1)
        | some blk =>
          rw [hob] at hoptB
          change B_L1 = expandLeftEven stP LP ++ [blk] at hoptB
          have hwl_bd : wl + 1 ≤ (H + 1) * (st2.length + H + 2) + 1 := by
            have ha : L_hi1.length + 1 ≤ H + 1 := by omega
            have hb : stP.length + 2 ≤ st2.length + H + 2 := by omega
            exact Nat.add_le_add_right (Nat.le_trans hwl (Nat.mul_le_mul ha hb)) 1
          have hBL1_ne : B_L1 ≠ [] := expandLeftEven_ne_nil_of_not_allEmpty (by omega) hLinv2 hLe1
          have hblk_ne : blkChildren st2 blk ≠ [] := by
            have h2 := (hB_L_info blk (by rw [hLev02, hoptB]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))).2.1
            intro hnil; rw [hnil] at h2; simp only [List.length_nil] at h2; omega
          have hlast_eq : (blkChildren st2 blk).getLastD 0 = L_flat.getD (L_flat.length - 1) 0 := by
            have hL_ne : L_flat ≠ [] := fun hnil => by rw [hL_empty_iff.mp hnil] at hLe1; cases hLe1
            rw [← getLastD_eq_getD_sub_one L_flat hL_ne]
            symm; change (B_L1.flatMap (blkChildren st2)).getLastD 0 = _
            rw [hoptB, List.flatMap_append, List.flatMap_singleton, getLastD_append_right _ _ hblk_ne]
          -- Apply `canon_left_prefix_blocks_stitch`!
          have hL_hi_ne : isAllEmpty L_hi = false := by
            cases h : isAllEmpty L_hi with
            | false => rfl
            | true =>
              have h0 : expandLeftEven st L_hi = [] := by unfold expandLeftEven; rw [expandLeftOdd_allEmpty st L_hi h]; rfl
              rw [h0] at hLev02; have := congrArg List.length hLev02; simp only [List.length_nil, List.length_append] at this
              exact False.elim (hBL1_ne (List.eq_nil_of_length_eq_zero (by omega)))
          cases L_hi with
          | nil => simp [isAllEmpty] at hL_hi_ne
          | cons lb lr =>
            rcases hL_inv.2.2.2.2 hL_hi_ne with ⟨u, _, hcb, hlv, suff, hsuff⟩
            have hcb2 := canonRootBounded_extends hwf hext02 hcb
            have hBu2 : nodeExpToLvl st2 (lvl + 1) u = B_L1 ++ pBlks ++ suff := by
              have e : 2 * j + 3 - 1 = lvl + 1 := by omega
              rw [e] at hsuff
              rw [nodeExpToLvl_extends hwf hext02 (lvl + 1) hcb.1.1, hsuff, hLev02, List.append_assoc]
            have hp_len : r + 8 ≤ pBlks.length := by
              have := hpne1 hLe1; omega
            have hst_L := canon_left_prefix_blocks_stitch st2 hwf2 B u lvl (by omega) hcb2
              (by rw [storeExtends_nodeLvl hext02 hcb.1.1]; omega) B_L1 pBlks suff hBL1_ne hp_len hBu2
              (mid ++ qFlat) R_flat
            dsimp only at hst_L
            have hS_re : B_L1.flatMap (blkChildren st2) ++ (pBlks.flatMap (blkChildren st2) ++ (mid ++ qFlat)) ++ R_flat = S := by
              simp [S, M, L_flat, pFlat, List.append_assoc]
            rw [hS_re] at hst_L
            dsimp only
            refine ⟨by simp, hwl_bd, Or.inr ⟨hst_L.1, hst_L.2.1, hst_L.2.2.1, by rw [hlast_eq], hst_L.2.2.2⟩⟩
    have hctxR_spec :
        ctxR_pair.1.length ≤ r + 1 ∧
        ctxR_pair.2 ≤ (r + 2) * (H + 1) * (st2.length + (r + 1) * H + 3) + 1 ∧
        ((R_flat = [] ∧ ctxR_pair.1 = [] ∧ B_R1 = []) ∨
         (2 ≤ R_flat.length ∧ 13 ≤ S.length ∧
          isLocalMin (cvColorTo6 B S) (L_flat.length + M.length) = true ∧
          ((R_flat.length ≤ r + 1 ∧ ctxR_pair.1 = R_flat) ∨
           (r + 1 < R_flat.length ∧ ctxR_pair.1 = R_flat.take (r + 1))) ∧
          sliceBlocks S (cutsToBlocks ((L_flat.length + M.length) ::
            filterRangeAux (isLocalMin (cvColorTo6 B S)) (L_flat.length + M.length + 1) (R_flat.length - 2) ++ [S.length])) =
            B_R1.map (blkChildren st2))) := by
      unfold ctxR_pair
      cases hRe1 : isAllEmpty R_hi1 with
      | true =>
        have hhf : hasR = false := by simp [hasR, hRe1]
        rw [if_neg (by rw [hhf]; decide)]
        have h0 : B_R1 = [] := by unfold B_R1 expandRightEven; rw [expandRightOdd_allEmpty st2 R_hi1 hRe1]; rfl
        have h1 : R_flat = [] := by unfold R_flat; rw [h0]; rfl
        refine ⟨by simp, by omega, Or.inl ⟨h1, rfl, h0⟩⟩
      | false =>
        have hht : hasR = true := by simp [hasR, hRe1]
        rw [if_pos hht]
        have hpk := popLeftKBlks_spec st2 B v_opt (lvl + 2) (by omega) (r + 1) R_hi1 hwf2 hint2 hRinv2
        rcases hcp : popLeftKBlks st2 (lvl + 2) (r + 1) R_hi1 with ⟨stP, rBlks, RP, wr⟩
        rw [hcp] at hpk; dsimp only at hpk ⊢
        rcases hpk with ⟨_, _, _, hstP_le, _, _, hRevP, hrlenP, hrneP, hwr⟩
        change B_R1 = rBlks ++ expandRightEven stP RP at hRevP
        have hwr_bd : wr + 1 ≤ (r + 2) * (H + 1) * (st2.length + (r + 1) * H + 3) + 1 := by
          have ha : (r + 1 + 1) * (R_hi1.length + 1) ≤ (r + 2) * (H + 1) :=
            Nat.mul_le_mul (Nat.le_refl _) (by omega)
          have hb : stP.length + 3 ≤ st2.length + (r + 1) * H + 3 := by
            have hm : (r + 1) * R_hi1.length ≤ (r + 1) * H := Nat.mul_le_mul_left _ (by omega)
            omega
          exact Nat.add_le_add_right (Nat.le_trans hwr (Nat.mul_le_mul ha hb)) 1
        have hBR1_ne : B_R1 ≠ [] := expandRightEven_ne_nil_of_not_allEmpty (by omega) hRinv2 hRe1
        have hctxR_ok : (R_flat.length ≤ r + 1 ∧ (rBlks.flatMap (blkChildren st2)).take (r + 1) = R_flat) ∨
                        (r + 1 < R_flat.length ∧ (rBlks.flatMap (blkChildren st2)).take (r + 1) = R_flat.take (r + 1)) := by
          cases hRP : isAllEmpty RP with
          | true =>
            have hrem0 : expandRightEven stP RP = [] := by
              unfold expandRightEven; rw [expandRightOdd_allEmpty stP RP hRP]; rfl
            have hreq : B_R1 = rBlks := by rw [hRevP, hrem0, List.append_nil]
            have hfeq : rBlks.flatMap (blkChildren st2) = R_flat := by unfold R_flat; rw [hreq]
            rw [hfeq]
            by_cases hle : R_flat.length ≤ r + 1
            · exact Or.inl ⟨hle, List.take_of_length_le hle⟩
            · exact Or.inr ⟨by omega, rfl⟩
          | false =>
            have hrl := hrneP hRP
            have hr_ge : 2 * (r + 1) ≤ (rBlks.flatMap (blkChildren st2)).length := by
              have h1 : ∀ l : List Nat, (∀ b ∈ l, 2 ≤ (blkChildren st2 b).length) →
                  2 * l.length ≤ (l.flatMap (blkChildren st2)).length := by
                intro l hl; induction l with
                | nil => simp
                | cons b bt ih =>
                  have h2 := hl b List.mem_cons_self
                  have hs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                  simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
              rw [← hrl]
              exact h1 rBlks (fun b hb => (hB_R_info b (by rw [hRev02, hRevP]; exact List.mem_append_right _ (List.mem_append_left _ hb))).2.1)
            have hR_split_p : R_flat = rBlks.flatMap (blkChildren st2) ++ (expandRightEven stP RP).flatMap (blkChildren st2) := by
              unfold R_flat; rw [hRevP, List.flatMap_append]
            refine Or.inr ⟨by rw [hR_split_p, List.length_append]; omega, ?_⟩
            rw [hR_split_p, List.take_append_of_le_length (by omega)]
        -- Apply `canon_right_suffix_blocks_stitch`!
        have hR_hi_ne : isAllEmpty R_hi = false := by
          cases h : isAllEmpty R_hi with
          | false => rfl
          | true =>
            have h0 : expandRightEven st R_hi = [] := by unfold expandRightEven; rw [expandRightOdd_allEmpty st R_hi h]; rfl
            rw [h0] at hRev02; have := congrArg List.length hRev02; simp only [List.length_nil, List.length_append] at this
            exact False.elim (hBR1_ne (List.eq_nil_of_length_eq_zero (by omega)))
        cases R_hi with
        | nil => simp [isAllEmpty] at hR_hi_ne
        | cons rb rr =>
          rcases hR_inv.2.2.2.2 hR_hi_ne with ⟨v, _, hcb, hlv, pref, hpref⟩
          have hcb2 := canonRootBounded_extends hwf hext02 hcb
          have hBv2 : nodeExpToLvl st2 (lvl + 1) v = pref ++ qBlks ++ B_R1 := by
            have e : 2 * j + 3 - 1 = lvl + 1 := by omega
            rw [e] at hpref
            rw [nodeExpToLvl_extends hwf hext02 (lvl + 1) hcb.1.1, hpref, hRev02, List.append_assoc]
          have hq_len : 8 ≤ qBlks.length := by have := hqne2 hRe1; omega
          have hst_R := canon_right_suffix_blocks_stitch st2 hwf2 B v lvl (by omega) hcb2
            (by rw [storeExtends_nodeLvl hext02 hcb.1.1]; omega) pref qBlks B_R1 hBR1_ne hq_len hBv2
            L_flat (pFlat ++ mid)
          dsimp only at hst_R
          have hM_re : (pFlat ++ mid) ++ qBlks.flatMap (blkChildren st2) = M := rfl
          have hR_re : B_R1.flatMap (blkChildren st2) = R_flat := rfl
          rw [hM_re, hR_re] at hst_R
          refine ⟨by rw [List.length_take]; exact Nat.min_le_left _ _, hwr_bd, Or.inr ⟨hst_R.1, hst_R.2.1, hst_R.2.2.1, hctxR_ok, hst_R.2.2.2⟩⟩
    -- Apply `theorem_localMinBlocksWindow_stitch`!
    let chunks := localMinBlocksWindow B ctxL_pair.1 M ctxR_pair.1 hasL hasR
    have hstitch : sliceBlocks S (localMinBlocks (cvColorTo6 B S)) =
        B_L1.map (blkChildren st2) ++ chunks ++ B_R1.map (blkChildren st2) := by
      have hL_st : (L_flat = [] ∧ ctxL_pair.1 = []) ∨
          (2 ≤ L_flat.length ∧ isLocalMin (cvColorTo6 B (L_flat ++ M ++ R_flat)) L_flat.length = true ∧
           ctxL_pair.1 = [L_flat.getD (L_flat.length - 1) 0]) := by
        rcases hctxL_spec.2.2 with ⟨h1, h2, _⟩ | ⟨h1, _, h3, h4, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3, h4⟩
      have hR_st : (R_flat = [] ∧ ctxR_pair.1 = []) ∨
          (2 ≤ R_flat.length ∧ isLocalMin (cvColorTo6 B (L_flat ++ M ++ R_flat)) (L_flat.length + M.length) = true ∧
           ((R_flat.length ≤ r + 1 ∧ ctxR_pair.1 = R_flat) ∨
            (r + 1 < R_flat.length ∧ ctxR_pair.1 = R_flat.take (r + 1)))) := by
        rcases hctxR_spec.2.2 with ⟨h1, h2, _⟩ | ⟨h1, _, h3, h4, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3, h4⟩
      have h13_st : (L_flat ≠ [] ∨ R_flat ≠ []) → 13 ≤ (L_flat ++ M ++ R_flat).length := by
        intro hor
        rcases hor with hLne | hRne
        · rcases hctxL_spec.2.2 with ⟨h0, _, _⟩ | ⟨_, h13, _, _, _⟩
          · exact False.elim (hLne h0)
          · exact h13
        · rcases hctxR_spec.2.2 with ⟨h0, _, _⟩ | ⟨_, h13, _, _, _⟩
          · exact False.elim (hRne h0)
          · exact h13
      have hst := theorem_localMinBlocksWindow_stitch B L_flat M R_flat ctxL_pair.1 ctxR_pair.1
        hM_ge2 hL_st hR_st h13_st
      dsimp only at hst
      rw [hhasL_eq, hhasR_eq] at hst
      rw [hst]
      have hP_eq : (if L_flat = [] then [] else sliceBlocks S (cutsToBlocks (0 :: filterRangeAux (isLocalMin (cvColorTo6 B S)) 2 (L_flat.length - 2) ++ [L_flat.length]))) =
                   B_L1.map (blkChildren st2) := by
        rcases hctxL_spec.2.2 with ⟨h0, _, hB0⟩ | ⟨h2, _, _, _, hbl⟩
        · rw [if_pos h0, hB0]; rfl
        · rw [if_neg (by intro h; rw [h] at h2; simp only [List.length_nil] at h2; omega)]; exact hbl
      have hQ_eq : (if R_flat = [] then [] else sliceBlocks S (cutsToBlocks ((L_flat.length + M.length) :: filterRangeAux (isLocalMin (cvColorTo6 B S)) (L_flat.length + M.length + 1) (R_flat.length - 2) ++ [S.length]))) =
                   B_R1.map (blkChildren st2) := by
        rcases hctxR_spec.2.2 with ⟨h0, _, hB0⟩ | ⟨h2, _, _, _, hbl⟩
        · rw [if_pos h0, hB0]; rfl
        · rw [if_neg (by intro h; rw [h] at h2; simp only [List.length_nil] at h2; omega)]; exact hbl
      rw [hP_eq, hQ_eq]
    -- Every chunk in `chunks` has length ≥ 2, `chunks.flatten = M`, `2 * chunks.length ≤ M.length`!
    have hS_ge2 : 2 ≤ S.length := by simp [S]; omega
    have hch_ge2 : ∀ ch ∈ chunks, 2 ≤ ch.length := by
      intro ch hch
      have hmem_s : ch ∈ sliceBlocks S (localMinBlocks (cvColorTo6 B S)) := by
        rw [hstitch]; exact List.mem_append_left _ (List.mem_append_right _ hch)
      unfold sliceBlocks at hmem_s
      rcases List.mem_map.mp hmem_s with ⟨⟨a, b⟩, hab, hsl⟩
      have hclen := cvColorTo6_length B S
      have hlow := (localMinBlocks_unconditional_halving (cvColorTo6 B S) (by omega)).1 (a, b) hab
      have hhi := localMinBlocks_hi_le_len (cvColorTo6 B S) (a, b) hab
      rw [← hsl, List.length_take, List.length_drop]; omega
    have hchunks_flat : chunks.flatten = M := by
      have hfl := congrArg List.flatten hstitch
      rw [sliceBlocks_localMin_flatten_unconditional B S hS_ge2,
          List.flatten_append, List.flatten_append, map_flatten_eq_flatMap, map_flatten_eq_flatMap] at hfl
      exact (list_append_cancel_both hfl).symm
    have hchunks_len : chunks.length ≤ 11 * r + 198 := by
      have h2 := list_flatten_len_ge_two_mul hch_ge2
      rw [hchunks_flat] at h2; omega
    have hchunks_ok : ∀ ch ∈ chunks, ch ≠ [] ∧ ∀ c ∈ ch, c < st2.length ∧ nodeLvl st2 c + 1 = lvl + 1 := by
      intro ch hch
      have h2 := hch_ge2 ch hch
      refine ⟨by intro hn; rw [hn] at h2; simp only [List.length_nil] at h2; omega, fun c hc => ?_⟩
      have hcm : c ∈ S := by
        have hcmM : c ∈ M := by rw [← hchunks_flat]; exact List.mem_flatten.mpr ⟨ch, hch, hc⟩
        simp only [S, List.mem_append]; exact Or.inl (Or.inr hcmM)
      have hsp := isCanonLevelSeq_mem_lvl hseq2 c hcm
      exact ⟨hsp.1, by omega⟩
    -- Intern `chunks` into `midEven`!
    have hintern := internBlks_spec st2 (lvl + 1) (by omega) (by omega) chunks hwf2 hint2 hchunks_ok
    rcases hc3 : internBlks st2 (lvl + 1) chunks with ⟨st3, midEven, w3⟩
    rw [hc3] at hintern; dsimp only at hintern ⊢
    rcases hintern with ⟨hwf3, hint3, hext3, hlen3, hmlen3, hmem3, hmap3, hw3⟩
    have hseq3 := isCanonLevelSeq_extends hwf2 hext3 hseq2
    have hLinv3 := leftBucketsInv_extends hwf2 hext3 (by omega) hLinv2
    have hRinv3 := rightBucketsInv_extends hwf2 hext3 (by omega) hRinv2
    -- Prove `IsBlkStep st3 B lvl S (B_L1 ++ midEven ++ B_R1)`!
    have hBL1_mem3 : ∀ b ∈ B_L1, ∃ ch len, b < st3.length ∧ st3[b]? = some (.blk (lvl + 1) ch len) := by
      intro b hb
      have hne_L : isAllEmpty L_hi = false := by
        cases h : isAllEmpty L_hi with
        | false => rfl
        | true =>
          have h0 : expandLeftEven st L_hi = [] := by unfold expandLeftEven; rw [expandLeftOdd_allEmpty st L_hi h]; rfl
          rw [h0] at hLev02; have := congrArg List.length hLev02; simp only [List.length_nil, List.length_append] at this
          have := List.eq_nil_of_length_eq_zero (by omega : B_L1.length = 0); rw [this] at hb; cases hb
      cases L_hi with
      | nil => simp [isAllEmpty] at hne_L
      | cons lb lr =>
        rcases hL_inv.2.2.2.2 hne_L with ⟨u, _, hcb, hlv, suff, hsuff⟩
        have hmem_u : b ∈ nodeExpToLvl st (lvl + 1) u := by
          have e : 2 * j + 3 - 1 = lvl + 1 := by omega
          rw [e] at hsuff; rw [hsuff, hLev02]; exact List.mem_append_left _ (List.mem_append_left _ hb)
        have hblk_u := (hcb.1.2.2 lvl (by omega)).2.1 (by omega)
        rcases hblk_u.2.1 b hmem_u with ⟨ch, len, hlt, hget⟩
        have hext03 := storeExtends_trans hext02 hext3
        exact ⟨ch, len, Nat.lt_of_lt_of_le hlt (storeExtends_length_le hext03),
               by rw [storeExtends_getElem? hext03 hlt]; exact hget⟩
    have hBR1_mem3 : ∀ b ∈ B_R1, ∃ ch len, b < st3.length ∧ st3[b]? = some (.blk (lvl + 1) ch len) := by
      intro b hb
      have hne_R : isAllEmpty R_hi = false := by
        cases h : isAllEmpty R_hi with
        | false => rfl
        | true =>
          have h0 : expandRightEven st R_hi = [] := by unfold expandRightEven; rw [expandRightOdd_allEmpty st R_hi h]; rfl
          rw [h0] at hRev02; have := congrArg List.length hRev02; simp only [List.length_nil, List.length_append] at this
          have := List.eq_nil_of_length_eq_zero (by omega : B_R1.length = 0); rw [this] at hb; cases hb
      cases R_hi with
      | nil => simp [isAllEmpty] at hne_R
      | cons rb rr =>
        rcases hR_inv.2.2.2.2 hne_R with ⟨v, _, hcb, hlv, pref, hpref⟩
        have hmem_v : b ∈ nodeExpToLvl st (lvl + 1) v := by
          have e : 2 * j + 3 - 1 = lvl + 1 := by omega
          rw [e] at hpref; rw [hpref, hRev02]; exact List.mem_append_right _ (List.mem_append_right _ hb)
        have hblk_v := (hcb.1.2.2 lvl (by omega)).2.1 (by omega)
        rcases hblk_v.2.1 b hmem_v with ⟨ch, len, hlt, hget⟩
        have hext03 := storeExtends_trans hext02 hext3
        exact ⟨ch, len, Nat.lt_of_lt_of_le hlt (storeExtends_length_le hext03),
               by rw [storeExtends_getElem? hext03 hlt]; exact hget⟩
    have hBlk3 : IsBlkStep st3 B lvl S (B_L1 ++ midEven ++ B_R1) := by
      refine ⟨hS_ge2, fun b hb => ?_, ?_⟩
      · rcases List.mem_append.mp hb with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hBL1_mem3 b h1
          · exact hmem3 b h2
        · exact hBR1_mem3 b h3
      · rw [List.map_append, List.map_append, hmap3, hstitch]
        have hmL : B_L1.map (blkChildren st3) = B_L1.map (blkChildren st2) :=
          List.map_congr_left fun b hb =>
            storeExtends_blkChildren hext3 (Nat.lt_of_lt_of_le (hB_L_info b (by rw [hLev02]; exact List.mem_append_left _ hb)).1 (storeExtends_length_le hext02))
        have hmR : B_R1.map (blkChildren st3) = B_R1.map (blkChildren st2) :=
          List.map_congr_left fun b hb =>
            storeExtends_blkChildren hext3 (Nat.lt_of_lt_of_le (hB_R_info b (by rw [hRev02]; exact List.mem_append_right _ hb)).1 (storeExtends_length_le hext02))
        rw [hmL, hmR]
    have hseqE3 : IsCanonLevelSeq st3 B w (lvl + 1) (B_L1 ++ midEven ++ B_R1) :=
      ⟨S, hseq3, by rw [if_neg (by omega : lvl % 2 ≠ 0)]; exact hBlk3, fun _ => hS_ge2⟩
    -- Common work bound helper for steps 1..3!
    have hwin_bd : (r + 2) * (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) *
        (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) ≤ 600 * P ^ 3 := by
      have hwl : ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1 ≤ 23 * r + 399 := by
        have := hctxL_spec.1; have := hctxR_spec.1; omega
      have h23 : 23 * r + 399 ≤ 23 * P := by
        have h1 : 18 * (H + 35) ≥ 630 := by omega
        have h2 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
        have h3 : r * 35 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
        omega
      have hrP : r + 2 ≤ P := by
        have h1 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
        have h2 : r * 1 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
        omega
      have ha := Nat.mul_le_mul hrP (Nat.le_trans hwl h23)
      have hb := Nat.mul_le_mul ha (Nat.le_trans hwl h23)
      have hc : P * (23 * P) * (23 * P) = 529 * P ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have e1 : P * (23 * P) = 23 * (P * P) := by rw [Nat.mul_left_comm]
        rw [e1, Nat.mul_assoc, Nat.mul_left_comm (P * P) 23 P, ← Nat.mul_assoc]
      have hd : 529 * P ^ 3 ≤ 600 * P ^ 3 := Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_trans hb (by rw [hc]; exact hd)
    -- Check even-level stopping condition!
    by_cases hdone2 : ((!hasL && !hasR && (midEven.length == 1)) = true)
    · rw [if_pos hdone2]
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_true_iff] at hdone2
      rcases hdone2 with ⟨⟨hhL, hhR⟩, hme1⟩
      have hLe1 : isAllEmpty L_hi1 = true := by unfold hasL at hhL; cases h : isAllEmpty L_hi1 <;> simp [h] at hhL ⊢
      have hRe1 : isAllEmpty R_hi1 = true := by unfold hasR at hhR; cases h : isAllEmpty R_hi1 <;> simp [h] at hhR ⊢
      have hBL0 : B_L1 = [] := by unfold B_L1 expandLeftEven; rw [expandLeftOdd_allEmpty st2 L_hi1 hLe1]; rfl
      have hBR0 : B_R1 = [] := by unfold B_R1 expandRightEven; rw [expandRightOdd_allEmpty st2 R_hi1 hRe1]; rfl
      cases midEven with
      | nil => exact False.elim (by simp only [List.length_nil] at hme1; omega)
      | cons bRoot mt =>
        cases mt with
        | cons _ _ => exact False.elim (by simp only [List.length_cons] at hme1; omega)
        | nil =>
          rw [hBL0, hBR0] at hseqE3
          simp only [List.nil_append, List.append_nil] at hseqE3
          have hcr := isCanonLevelSeq_singleton_isCanonRoot hwf3 (by omega) hseqE3
          have hst3_bd : st3.length ≤ st.length + P := by
            have h1 : (r + 8) * L_hi.length ≤ (r + 8) * H := Nat.mul_le_mul_left _ hL_len
            have h2 : 8 * R_hi.length ≤ 8 * H := Nat.mul_le_mul_left _ hR_len
            have h3 : (r + 16) * H + (11 * r + 198) ≤ (r + 18) * (H + 35) := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              have hr1 : 11 * r ≤ r * 35 := by omega
              omega
            have h4 : (r + 16) * H = (r + 8) * H + 8 * H := by
              rw [show r + 16 = (r + 8) + 8 by omega, Nat.add_mul]
            omega
          have hle13 : st1.length ≤ st3.length := storeExtends_length_le (storeExtends_trans hext2 hext3)
          have hle23 : st2.length ≤ st3.length := storeExtends_length_le hext3
          have hw_bd : w1 + w2 + ctxL_pair.2 + ctxR_pair.2 +
              (r + 2) * (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) *
                (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) + w3 + 1 ≤
              iterWorkBudget B H st3.length := by
            have hP1 : (r + 9) * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
            have hP2 : 9 * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
            have hP3 : (r + 2) * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
            have hP4 : 11 * r + 199 ≤ 11 * P := by
              have : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
              have : r * 35 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
              omega
            have hH_le_P : (r + 1) * H + 3 ≤ P := by
              have h1 : (r + 1) * H ≤ (r + 18) * H := Nat.mul_le_mul_right H (by omega)
              have h2 : P = (r + 18) * H + (r + 18) * 35 := Nat.mul_add _ _ _
              omega
            have hw1' : w1 ≤ P * (st3.length + 3) :=
              Nat.le_trans hw1 (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (by omega)) hP1) (by omega))
            have hw2' : w2 ≤ P * (st3.length + 3) :=
              Nat.le_trans hw2 (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (by omega)) hP2) (by omega))
            have hwl' : ctxL_pair.2 ≤ P * (st3.length + P) + 1 :=
              Nat.le_trans hctxL_spec.2.1 (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
            have hwr' : ctxR_pair.2 ≤ P * (st3.length + P) + 1 :=
              Nat.le_trans hctxR_spec.2.1 (Nat.add_le_add_right (Nat.mul_le_mul hP3 (by omega)) 1)
            have hw3' : w3 ≤ 11 * P * (st3.length + 2) :=
              Nat.le_trans hw3 (Nat.mul_le_mul (by omega) (Nat.le_refl _))
            have h2P2 : 2 * (P * P) ≤ 70 * P ^ 3 := by
              have hp2 : P * P ≤ P ^ 3 := by
                rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
                exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (P * P)).symm)
                  (Nat.mul_le_mul_left (P * P) (by omega : 1 ≤ P))
              omega
            have hwin529 : (r + 2) * (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) *
                (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) ≤ 529 * P ^ 3 := by
              have hwl0 : ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1 ≤ 23 * r + 399 := by
                have := hctxL_spec.1; have := hctxR_spec.1; omega
              have h23 : 23 * r + 399 ≤ 23 * P := by
                have h2 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
                have h3 : r * 35 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
                omega
              have hrP : r + 2 ≤ P := by
                have h2 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
                have h3 : r * 1 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
                omega
              have hb := Nat.mul_le_mul (Nat.mul_le_mul hrP (Nat.le_trans hwl0 h23)) (Nat.le_trans hwl0 h23)
              have hc : P * (23 * P) * (23 * P) = 529 * P ^ 3 := by
                rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
                have e1 : P * (23 * P) = 23 * (P * P) := by rw [Nat.mul_left_comm]
                rw [e1, Nat.mul_assoc, Nat.mul_left_comm (P * P) 23 P, ← Nat.mul_assoc]
              exact Nat.le_trans hb (by rw [hc]; exact Nat.le_refl _)
            have hS1 : P * (st3.length + 3) = P * (st3.length + 1) + 2 * P := by
              rw [show st3.length + 3 = (st3.length + 1) + 2 by omega, Nat.mul_add, Nat.mul_comm P 2]
            have hS2 : P * (st3.length + 2) = P * (st3.length + 1) + P := by
              rw [show st3.length + 2 = (st3.length + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            have hSP : P * (st3.length + P) ≤ P * (st3.length + 1) + P * P := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            have h11S : 11 * P * (st3.length + 2) = 11 * (P * (st3.length + 1)) + 11 * P := by
              rw [Nat.mul_assoc, hS2, Nat.mul_add, ← Nat.mul_assoc]
            have hP_le : P ≤ P * (st3.length + 1) :=
              Nat.le_trans (Nat.le_of_eq (Nat.mul_one P).symm) (Nat.mul_le_mul_left P (by omega : 1 ≤ st3.length + 1))
            have h50 : 50 * P * (st3.length + 1) = 50 * (P * (st3.length + 1)) := Nat.mul_assoc 50 P _
            unfold iterWorkBudget; change _ ≤ 50 * P * (st3.length + 1) + 600 * P ^ 3
            rw [hS1] at hw1' hw2'
            rw [h11S] at hw3'
            omega
          exact ⟨hwf3, hint3, storeExtends_trans hext02 hext3, hcr.1, hcr.2, hst3_bd, hw_bd⟩
    · rw [if_neg hdone2]
      -- Step 7: RLE condense `midEven`, extract bottom runs from `L_hi1` and `R_hi1`, and `mergeRuns`!
      have hmidEven_ok : ∀ x ∈ midEven, x < st3.length ∧ nodeLvl st3 x + 1 = lvl + 2 := by
        intro x hx; rcases hmem3 x hx with ⟨ch, len, hlt, hget⟩
        exact ⟨hlt, by unfold nodeLvl; rw [hget]; rfl⟩
      have hrle := rleCondenseNodes_spec st3 (lvl + 2) (by omega) midEven hwf3 hint3 hmidEven_ok
      rcases hc4 : rleCondenseNodes st3 (lvl + 2) midEven with ⟨st4, midRuns, w4⟩
      rw [hc4] at hrle; dsimp only at hrle ⊢
      rcases hrle with ⟨hwf4, hint4, hext4, hlen4, hmrlen4, hmrprop4, hmrexp4, hw4⟩
      have hLinv4 := leftBucketsInv_extends hwf3 hext4 (by omega) hLinv3
      have hRinv4 := rightBucketsInv_extends hwf3 hext4 (by omega) hRinv3
      have hexL := extractBottomLeft_spec st4 B u_opt (lvl + 2) (by omega) L_hi1 hwf4 hint4 hLinv4
      rcases hc5 : extractBottomLeft st4 (lvl + 2) L_hi1 with ⟨st5, L_hi_next, lRuns, w5⟩
      rw [hc5] at hexL; dsimp only at hexL ⊢
      rcases hexL with ⟨hwf5, hint5, hext5, hlen5, hLnext_len, hLinv5, hlval5, hllen5, hLodd5, hlne5, hw5⟩
      have hRinv5 := rightBucketsInv_extends hwf4 hext5 (by omega) hRinv4
      have hexR := extractBottomRight_spec st5 B v_opt (lvl + 2) (by omega) R_hi1 hwf5 hint5 hRinv5
      rcases hc6 : extractBottomRight st5 (lvl + 2) R_hi1 with ⟨st6, rRuns, R_hi_next, w6⟩
      rw [hc6] at hexR; dsimp only at hexR ⊢
      rcases hexR with ⟨hwf6, hint6, hext6, hlen6, hRnext_len, hRinv6, hrval6, hrlen6, hRodd6, hrne6, hw6⟩
      have hLinv6 := leftBucketsInv_extends hwf5 hext6 (by omega) hLinv5
      have hmrprop6 := properRunList_extends (storeExtends_trans hext5 hext6) hmrprop4
      have hlval6 := validRunList_extends hext6 hlval5
      have hall_val6 : ValidRunList st6 (lvl + 2) (lRuns ++ midRuns ++ rRuns) := fun u hu => by
        rcases List.mem_append.mp hu with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hlval6 u h1
          · exact hmrprop6.1 u h2
        · exact hrval6 u h3
      have hmg := mergeRuns_spec st6 (lvl + 2) (by omega) (lRuns ++ midRuns ++ rRuns) hwf6 hint6 hall_val6
      rcases hc7 : mergeRuns st6 (lvl + 2) (lRuns ++ midRuns ++ rRuns) with ⟨st7, midNext, w7⟩
      rw [hc7] at hmg; dsimp only at hmg ⊢
      rcases hmg with ⟨hwf7, hint7, hext7, hlen7, hmnlen7, hmnprop7, hmnexp7, hmnne7, hw7⟩
      have hLinv7 := leftBucketsInv_extends hwf6 hext7 (by omega) hLinv6
      have hRinv7 := rightBucketsInv_extends hwf6 hext7 (by omega) hRinv6
      have hext37 := storeExtends_trans hext4 (storeExtends_trans hext5 (storeExtends_trans hext6 hext7))
      have hext07 := storeExtends_trans (storeExtends_trans hext02 hext3) hext37
      have hseqE7 := isCanonLevelSeq_extends hwf3 hext37 hseqE3
      -- Prove `2 ≤ (B_L1 ++ midEven ++ B_R1).length` (since `!hdone2` and `w ≠ []`)!
      have hE_ge2 : 2 ≤ (B_L1 ++ midEven ++ B_R1).length := by
        have hE_ne := isCanonLevelSeq_nonempty_of_w hw_ne (lvl + 1) _ hseqE3
        by_cases hLne : B_L1 ≠ []
        · have hM_ne : midEven ≠ [] := by
            intro hme; rw [hme, List.map_nil] at hmap3
            rw [← hmap3, List.flatten_nil] at hchunks_flat; rw [← hchunks_flat, List.length_nil] at hM_ge2; omega
          cases hBL : B_L1 with
          | nil => exact False.elim (hLne hBL)
          | cons _ _ =>
            cases midEven with | nil => exact False.elim (hM_ne rfl) | cons _ _ => simp only [List.length_append, List.length_cons]; omega
        · by_cases hRne : B_R1 ≠ []
          · have hM_ne : midEven ≠ [] := by
              intro hme; rw [hme, List.map_nil] at hmap3
              rw [← hmap3, List.flatten_nil] at hchunks_flat; rw [← hchunks_flat, List.length_nil] at hM_ge2; omega
            cases hBR : B_R1 with
            | nil => exact False.elim (hRne hBR)
            | cons _ _ =>
              cases midEven with | nil => exact False.elim (hM_ne rfl) | cons _ _ => simp only [List.length_append, List.length_cons]; omega
          · have hL0 : B_L1 = [] := by cases hBL : B_L1 with | nil => rfl | cons _ _ => exact False.elim (hLne (by rw [hBL]; intro h; cases h))
            have hR0 : B_R1 = [] := by cases hBR : B_R1 with | nil => rfl | cons _ _ => exact False.elim (hRne (by rw [hBR]; intro h; cases h))
            have hLe1 : isAllEmpty L_hi1 = true := by
              cases h : isAllEmpty L_hi1 with
              | true => rfl
              | false => exact False.elim (expandLeftEven_ne_nil_of_not_allEmpty (by omega) hLinv2 h hL0)
            have hRe1 : isAllEmpty R_hi1 = true := by
              cases h : isAllEmpty R_hi1 with
              | true => rfl
              | false => exact False.elim (expandRightEven_ne_nil_of_not_allEmpty (by omega) hRinv2 h hR0)
            have hme_ne1 : midEven.length ≠ 1 := by
              intro h1; apply hdone2
              have hmeq : (midEven.length == 1) = true := nat_beq_true h1
              simp only [hasL, hasR, hLe1, hRe1, hmeq, Bool.not_true, Bool.not_false, Bool.and_self]
            rw [hL0, hR0] at hE_ne ⊢; simp only [List.nil_append, List.append_nil] at hE_ne ⊢
            cases midEven with
            | nil => exact False.elim (hE_ne rfl)
            | cons _ tl => cases tl with | nil => exact False.elim (hme_ne1 rfl) | cons _ _ => simp only [List.length_cons]; omega
      -- Prove `IsRLEStep st7 (lvl + 1) (B_L1 ++ midEven ++ B_R1) (P_next ++ midNext ++ Q_next)`!
      let P_next := (expandLeftEven st7 L_hi_next).flatMap (blkChildren st7)
      let Q_next := (expandRightEven st7 R_hi_next).flatMap (blkChildren st7)
      have hP_next_eq : P_next = (expandLeftEven st5 L_hi_next).flatMap (blkChildren st5) := by
        have hext57 := storeExtends_trans hext6 hext7
        unfold P_next; rw [expandLeftEven_extends hwf5 hext57 (by omega) hLinv5]
        cases L_hi_next with
        | nil => rfl
        | cons b_n r_n =>
          apply flatMap_congr; intro x hx
          rcases List.mem_flatMap.mp hx with ⟨r0, hr0, hxr0⟩
          rcases hLinv5.2.2.1.1 r0 hr0 with ⟨rc, rcnt, rlen, hr0lt, hr0get, _⟩
          have hr0get' : st5[r0]'hr0lt = .run (lvl + 4) rc rcnt rlen :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hr0lt]; exact hr0get)
          have hwf5r := hwf5 r0 hr0lt; rw [hr0get'] at hwf5r
          unfold expandOne at hxr0; rw [hr0get] at hxr0
          rw [List.eq_of_mem_replicate hxr0]
          exact storeExtends_blkChildren hext57 (Nat.lt_trans hwf5r.1 hr0lt)
      have hQ_next_eq : Q_next = (expandRightEven st6 R_hi_next).flatMap (blkChildren st6) := by
        unfold Q_next; rw [expandRightEven_extends hwf6 hext7 (by omega) hRinv6]
        cases R_hi_next with
        | nil => rfl
        | cons b_n r_n =>
          apply flatMap_congr; intro x hx
          rcases List.mem_flatMap.mp hx with ⟨r0, hr0, hxr0⟩
          rcases hRinv6.2.2.1.1 r0 hr0 with ⟨rc, rcnt, rlen, hr0lt, hr0get, _⟩
          have hr0get' : st6[r0]'hr0lt = .run (lvl + 4) rc rcnt rlen :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hr0lt]; exact hr0get)
          have hwf6r := hwf6 r0 hr0lt; rw [hr0get'] at hwf6r
          unfold expandOne at hxr0; rw [hr0get] at hxr0
          rw [List.eq_of_mem_replicate hxr0]
          exact storeExtends_blkChildren hext7 (Nat.lt_trans hwf6r.1 hr0lt)
      have hLodd_prop7 : ProperRunList st7 (lvl + 2) (P_next ++ lRuns) := by
        rw [hP_next_eq, ← hLodd5]
        have hprop4 : ProperRunList st4 (lvl + 2) (expandLeftOdd st4 L_hi1) := by
          cases L_hi1 with
          | nil => exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [expandLeftOdd, List.length_nil] at hi; omega)⟩
          | cons _ _ => exact hLinv4.2.2.1
        exact properRunList_extends (storeExtends_trans hext5 (storeExtends_trans hext6 hext7)) hprop4
      have hRodd_prop7 : ProperRunList st7 (lvl + 2) (rRuns ++ Q_next) := by
        rw [hQ_next_eq, ← hRodd6]
        have hprop5 : ProperRunList st5 (lvl + 2) (expandRightOdd st5 R_hi1) := by
          cases R_hi1 with
          | nil => exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [expandRightOdd, List.length_nil] at hi; omega)⟩
          | cons _ _ => exact hRinv5.2.2.1
        exact properRunList_extends (storeExtends_trans hext6 hext7) hprop5
      have hprop_all7 : ProperRunList st7 (lvl + 2) (P_next ++ midNext ++ Q_next) := by
        have hPM : ProperRunList st7 (lvl + 2) (P_next ++ midNext) := by
          apply properRunList_append_of_boundary (properRunList_prefix hLodd_prop7) hmnprop7
          intro hPne hMne
          have hLodd_ne : expandLeftOdd st4 L_hi1 ≠ [] := by
            rw [hLodd5, ← hP_next_eq]; intro h; rw [List.append_eq_nil_iff] at h; exact hPne h.1
          have hlne : lRuns ≠ [] := hlne5 hLodd_ne
          have hne_all : lRuns ++ midRuns ++ rRuns ≠ [] := by
            intro h; rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h; exact hlne h.1.1
          have hhd := (hmnne7 hne_all).2.1
          have hhd_l : (lRuns ++ midRuns ++ rRuns).headD 0 = lRuns.headD 0 := by
            cases lRuns with | nil => exact False.elim (hlne rfl) | cons _ _ => rfl
          rw [hhd, hhd_l]
          have hlhd_lt : lRuns.headD 0 < st6.length := by
            cases hl : lRuns with
            | nil => exact False.elim (hlne hl)
            | cons a _ =>
              rcases hlval6 a (by rw [hl]; exact List.mem_cons_self) with ⟨_, _, _, hlt, _, _⟩
              exact hlt
          rw [← storeExtends_runChild hext7 hlhd_lt]
          exact properRunList_boundary_ne hLodd_prop7 hPne hlne
        apply properRunList_append_of_boundary hPM (properRunList_suffix hRodd_prop7)
        intro hPMne hQne
        have hRodd_ne : expandRightOdd st5 R_hi1 ≠ [] := by
          rw [hRodd6, ← hQ_next_eq]; intro h; rw [List.append_eq_nil_iff] at h; exact hQne h.2
        have hrne : rRuns ≠ [] := hrne6 hRodd_ne
        have hne_all : lRuns ++ midRuns ++ rRuns ≠ [] := by
          intro h; rw [List.append_eq_nil_iff] at h; exact hrne h.2
        have hmn_ne : midNext ≠ [] := (hmnne7 hne_all).1
        rw [getLastD_append_right P_next midNext hmn_ne, (hmnne7 hne_all).2.2,
            getLastD_append_right (lRuns ++ midRuns) rRuns hrne]
        have hrlt_last : rRuns.getLastD 0 < st6.length := by
          have hmem : rRuns.getLastD 0 ∈ rRuns := by
            rw [getLastD_eq_getD_sub_one rRuns hrne]
            have hlt : rRuns.length - 1 < rRuns.length := by
              cases rRuns with | nil => exact False.elim (hrne rfl) | cons _ _ => simp only [List.length_cons]; omega
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
          rcases hrval6 _ hmem with ⟨_, _, _, hlt, _, _⟩; exact hlt
        rw [← storeExtends_runChild hext7 hrlt_last]
        exact properRunList_boundary_ne hRodd_prop7 hrne hQne
      have hexp_all7 : (P_next ++ midNext ++ Q_next).flatMap (expandOne st7) = B_L1 ++ midEven ++ B_R1 := by
        have hP_exp : (P_next ++ lRuns).flatMap (expandOne st7) = B_L1 := by
          rw [hP_next_eq, ← hLodd5]
          have h1 : (expandLeftOdd st4 L_hi1).flatMap (expandOne st7) = (expandLeftOdd st4 L_hi1).flatMap (expandOne st4) := by
            apply flatMap_congr; intro u hu
            have hlt : u < st4.length := by
              cases L_hi1 with
              | nil => simp [expandLeftOdd] at hu
              | cons _ _ => rcases hLinv4.2.2.1.1 u hu with ⟨_, _, _, h, _, _⟩; exact h
            unfold expandOne; rw [storeExtends_getElem? (storeExtends_trans hext5 (storeExtends_trans hext6 hext7)) hlt]
          rw [h1]
          change expandLeftEven st4 L_hi1 = expandLeftEven st2 L_hi1
          exact expandLeftEven_extends hwf2 (storeExtends_trans hext3 hext4) (by omega) hLinv2
        have hQ_exp : (rRuns ++ Q_next).flatMap (expandOne st7) = B_R1 := by
          rw [hQ_next_eq, ← hRodd6]
          have h1 : (expandRightOdd st5 R_hi1).flatMap (expandOne st7) = (expandRightOdd st5 R_hi1).flatMap (expandOne st5) := by
            apply flatMap_congr; intro u hu
            have hlt : u < st5.length := by
              cases R_hi1 with
              | nil => simp [expandRightOdd] at hu
              | cons _ _ => rcases hRinv5.2.2.1.1 u hu with ⟨_, _, _, h, _, _⟩; exact h
            unfold expandOne; rw [storeExtends_getElem? (storeExtends_trans hext6 hext7) hlt]
          rw [h1]
          change expandRightEven st5 R_hi1 = expandRightEven st2 R_hi1
          exact expandRightEven_extends hwf2 (storeExtends_trans hext3 (storeExtends_trans hext4 hext5)) (by omega) hRinv2
        have hmid_exp6 : midRuns.flatMap (expandOne st6) = midEven := by
          rw [← hmrexp4]; apply flatMap_congr; intro u hu
          rcases hmrprop4.1 u hu with ⟨_, _, _, hlt, _, _⟩
          unfold expandOne; rw [storeExtends_getElem? (storeExtends_trans hext5 hext6) hlt]
        have hl_exp6 : lRuns.flatMap (expandOne st6) = lRuns.flatMap (expandOne st7) :=
          flatMap_congr fun u hu => by rcases hlval6 u hu with ⟨_, _, _, hlt, _, _⟩; unfold expandOne; rw [storeExtends_getElem? hext7 hlt]
        have hr_exp6 : rRuns.flatMap (expandOne st6) = rRuns.flatMap (expandOne st7) :=
          flatMap_congr fun u hu => by rcases hrval6 u hu with ⟨_, _, _, hlt, _, _⟩; unfold expandOne; rw [storeExtends_getElem? hext7 hlt]
        rw [List.flatMap_append, List.flatMap_append, hmnexp7, List.flatMap_append, List.flatMap_append,
            hmid_exp6, hl_exp6, hr_exp6]
        have h1 : P_next.flatMap (expandOne st7) ++ lRuns.flatMap (expandOne st7) = B_L1 := by
          rw [← List.flatMap_append, hP_exp]
        have h2 : rRuns.flatMap (expandOne st7) ++ Q_next.flatMap (expandOne st7) = B_R1 := by
          rw [← List.flatMap_append, hQ_exp]
        rw [← h1, ← h2]
        simp only [List.append_assoc]
      have hRLE7 : IsRLEStep st7 (lvl + 1) (B_L1 ++ midEven ++ B_R1) (P_next ++ midNext ++ Q_next) :=
        ⟨hprop_all7.1, hprop_all7.2, hexp_all7⟩
      have hseq_next : IsCanonLevelSeq st7 B w (2 * (j + 1) + 1) (P_next ++ midNext ++ Q_next) := by
        rw [show 2 * (j + 1) + 1 = (lvl + 1) + 1 by omega]
        exact ⟨B_L1 ++ midEven ++ B_R1, hseqE7, by rw [if_pos (by omega : (lvl + 1) % 2 = 0)]; exact hRLE7, fun _ => hE_ge2⟩
      have hmidNext_bd : midNext.length ≤ 11 * r + 220 := by
        simp only [List.length_append] at hmnlen7; omega
      have hst7_bd : st7.length ≤ st.length + P := by
        have h1 : (r + 8) * L_hi.length ≤ (r + 8) * H := Nat.mul_le_mul_left _ hL_len
        have h2 : 8 * R_hi.length ≤ 8 * H := Nat.mul_le_mul_left _ hR_len
        have h3 : (r + 18) * H + (33 * r + 616) ≤ P := by
          rw [hP_def, Nat.mul_add]
          have : 33 * r + 616 ≤ (r + 18) * 35 := by rw [Nat.add_mul]; omega
          omega
        have h4 : (r + 18) * H = (r + 8) * H + 8 * H + H + H := by
          rw [Nat.add_mul, Nat.add_mul]; omega
        simp only [List.length_append] at hlen7
        omega
      have hw_bd : w1 + w2 + ctxL_pair.2 + ctxR_pair.2 +
          (r + 2) * (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) *
            (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) +
          w3 + w4 + w5 + w6 + w7 + 1 ≤ iterWorkBudget B H st7.length := by
        have hle17 : st1.length ≤ st7.length := storeExtends_length_le (storeExtends_trans hext2 (storeExtends_trans hext3 hext37))
        have hle27 : st2.length ≤ st7.length := storeExtends_length_le (storeExtends_trans hext3 hext37)
        have hle37 : st3.length ≤ st7.length := storeExtends_length_le hext37
        have hle47 : st4.length ≤ st7.length := storeExtends_length_le (storeExtends_trans hext5 (storeExtends_trans hext6 hext7))
        have hle57 : st5.length ≤ st7.length := storeExtends_length_le (storeExtends_trans hext6 hext7)
        have hle67 : st6.length ≤ st7.length := storeExtends_length_le hext7
        have hP1 : (r + 9) * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
        have hP2 : 9 * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
        have hP3 : (r + 2) * (H + 1) ≤ P := Nat.mul_le_mul (by omega) (by omega)
        have hP4 : 11 * r + 221 ≤ 11 * P := by
          have : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
          have : r * 35 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
          omega
        have hH_le_P : (r + 1) * H + 3 ≤ P := by
          have h1 : (r + 1) * H ≤ (r + 18) * H := Nat.mul_le_mul_right H (by omega)
          have h2 : P = (r + 18) * H + (r + 18) * 35 := Nat.mul_add _ _ _
          omega
        have hw1' : w1 ≤ P * (st7.length + 3) :=
          Nat.le_trans hw1 (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (by omega)) hP1) (by omega))
        have hw2' : w2 ≤ P * (st7.length + 3) :=
          Nat.le_trans hw2 (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (by omega)) hP2) (by omega))
        have hwl' : ctxL_pair.2 ≤ P * (st7.length + P) + 1 :=
          Nat.le_trans hctxL_spec.2.1 (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
        have hwr' : ctxR_pair.2 ≤ P * (st7.length + P) + 1 :=
          Nat.le_trans hctxR_spec.2.1 (Nat.add_le_add_right (Nat.mul_le_mul hP3 (by omega)) 1)
        have hw3' : w3 ≤ 11 * P * (st7.length + 2) :=
          Nat.le_trans hw3 (Nat.mul_le_mul (by omega) (by omega))
        have hw4' : w4 ≤ 11 * P * (st7.length + 2) :=
          Nat.le_trans hw4 (Nat.mul_le_mul (by omega) (by omega))
        have hw5' : w5 ≤ P * (st7.length + 2) :=
          Nat.le_trans hw5 (Nat.mul_le_mul (by omega) (by omega))
        have hw6' : w6 ≤ P * (st7.length + 2) :=
          Nat.le_trans hw6 (Nat.mul_le_mul (by omega) (by omega))
        have hw7' : w7 ≤ 11 * P * (st7.length + 2) := by
          simp only [List.length_append] at hw7
          exact Nat.le_trans hw7 (Nat.mul_le_mul (by omega) (by omega))
        have h3P2 : 3 * (P * P) ≤ 70 * P ^ 3 := by
          have hp2 : P * P ≤ P ^ 3 := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
            exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (P * P)).symm)
              (Nat.mul_le_mul_left (P * P) (by omega : 1 ≤ P))
          omega
        have h39P : 39 * P + 3 ≤ P * P := by
          have h40 := Nat.mul_le_mul_right P (by omega : 40 ≤ P)
          omega
        -- Re-derive `wWin ≤ 529 * P^3` cleanly so `wWin + 2*P^2 ≤ 600 * P^3`!
        have hwin529 : (r + 2) * (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) *
            (ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1) ≤ 529 * P ^ 3 := by
          have hwl0 : ctxL_pair.1.length + M.length + ctxR_pair.1.length + 1 ≤ 23 * r + 399 := by
            have := hctxL_spec.1; have := hctxR_spec.1; omega
          have h23 : 23 * r + 399 ≤ 23 * P := by
            have h2 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
            have h3 : r * 35 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
            omega
          have hrP : r + 2 ≤ P := by
            have h2 : P = r * (H + 35) + 18 * (H + 35) := by rw [hP_def, Nat.add_mul]
            have h3 : r * 1 ≤ r * (H + 35) := Nat.mul_le_mul_left r (by omega)
            omega
          have hb := Nat.mul_le_mul (Nat.mul_le_mul hrP (Nat.le_trans hwl0 h23)) (Nat.le_trans hwl0 h23)
          have hc : P * (23 * P) * (23 * P) = 529 * P ^ 3 := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
            have e1 : P * (23 * P) = 23 * (P * P) := by rw [Nat.mul_left_comm]
            rw [e1, Nat.mul_assoc, Nat.mul_left_comm (P * P) 23 P, ← Nat.mul_assoc]
          exact Nat.le_trans hb (by rw [hc]; exact Nat.le_refl _)
        have hS1 : P * (st7.length + 3) = P * (st7.length + 1) + 2 * P := by
          rw [show st7.length + 3 = (st7.length + 1) + 2 by omega, Nat.mul_add, Nat.mul_comm P 2]
        have hS2 : P * (st7.length + 2) = P * (st7.length + 1) + P := by
          rw [show st7.length + 2 = (st7.length + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        have hSP : P * (st7.length + P) ≤ P * (st7.length + 1) + P * P := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        have h11S : 11 * P * (st7.length + 2) = 11 * (P * (st7.length + 1)) + 11 * P := by
          rw [Nat.mul_assoc, hS2, Nat.mul_add, ← Nat.mul_assoc]
        have hP_le : P ≤ P * (st7.length + 1) :=
          Nat.le_trans (Nat.le_of_eq (Nat.mul_one P).symm) (Nat.mul_le_mul_left P (by omega : 1 ≤ st7.length + 1))
        have h50 : 50 * P * (st7.length + 1) = 50 * (P * (st7.length + 1)) := Nat.mul_assoc 50 P _
        unfold iterWorkBudget; change _ ≤ 50 * P * (st7.length + 1) + 600 * P ^ 3
        rw [hS1] at hw1' hw2'
        rw [hS2] at hw5' hw6'
        rw [h11S] at hw3' hw4' hw7'
        omega
      refine ⟨hwf7, hint7, hext07, hLinv7, by omega, hRinv7, by omega, hmidNext_bd, hseq_next, hst7_bd, hw_bd⟩

/-- Fuel-bounded multi-level `DetLC` seam-reparsing loop. -/
def reparseLoop (B : Nat) :
    Nat → Nat → DetLCStore → List (List Nat) → List Nat → List (List Nat) →
    DetLCStore × Nat × Nat
  | 0, _, st, _, mid, _ => (st, mid.headD 0, 1)
  | fuel + 1, j, st, L_hi, mid, R_hi =>
    match reparseStep B j st L_hi mid R_hi with
    | .done st' root w1 => (st', root, w1)
    | .cont st1 L1 mid1 R1 w1 =>
      let (st2, root, w2) := reparseLoop B fuel (j + 1) st1 L1 mid1 R1
      (st2, root, w1 + w2 + 1)

theorem reparseLoop_spec (B H : Nat) (u_opt v_opt : Option Nat) (w : List Nat) (hw_ne : w ≠ []) :
    ∀ (fuel j : Nat) (st : DetLCStore) (L_hi : List (List Nat)) (mid : List Nat) (R_hi : List (List Nat)),
      StoreWF st → StoreInterned st →
      LeftBucketsInv st B u_opt (2 * j + 3) L_hi → L_hi.length ≤ H →
      RightBucketsInv st B v_opt (2 * j + 3) R_hi → R_hi.length ≤ H →
      mid.length ≤ 11 * cvRounds B + 220 →
      IsCanonLevelSeq st B w (2 * j + 1)
        ((expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st)) →
      natLog2 w.length < j + fuel →
      let res := reparseLoop B fuel j st L_hi mid R_hi
      StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
      IsCanonRoot res.1 B res.2.1 ∧ nodeFlatten res.1 res.2.1 = w ∧
      res.1.length ≤ st.length + fuel * iterNodeBudget B H ∧
      res.2.2 ≤ fuel * (iterWorkBudget B H res.1.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j st L_hi mid R_hi _ _ _ _ _ _ _ hseq hfuel
    -- Impossible: `natLog2 w.length < j` implies `2^j ≥ 2^(natLog2 w.length + 1) > w.length`,
    -- contradicting `2^j * seq.length ≤ w.length` with `seq.length ≥ 1`!
    have hhalf := isCanonLevelSeq_len_halves j _ hseq
    have hne := isCanonLevelSeq_nonempty_of_w hw_ne (2 * j + 1) _ hseq
    have hlen1 : 1 ≤ ((expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st)).length := by
      cases h : (expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st) with
      | nil => exact False.elim (hne h)
      | cons _ _ => simp
    have hpow1 : 2 ^ (natLog2 w.length + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hpow2 : w.length < 2 ^ (natLog2 w.length + 1) := natLog2_pow_bound w.length
    have hmul1 : 2 ^ j * 1 ≤ 2 ^ j * ((expandLeftEven st L_hi).flatMap (blkChildren st) ++ mid ++ (expandRightEven st R_hi).flatMap (blkChildren st)).length :=
      Nat.mul_le_mul_left _ hlen1
    rw [Nat.mul_one] at hmul1
    exact False.elim (by omega)
  | succ f ih =>
    intro j st L_hi mid R_hi hwf hint hLinv hLlen hRinv hRlen hmlen hseq hfuel
    have hst := reparseStep_spec B H j u_opt v_opt w hw_ne st hwf hint L_hi mid R_hi hLinv hLlen hRinv hRlen hmlen hseq
    unfold reparseLoop
    cases hstep : reparseStep B j st L_hi mid R_hi with
    | done st' root w1 =>
      rw [hstep] at hst; dsimp only at hst ⊢
      rcases hst with ⟨hwf', hint', hext', hcr, hflat, hlen', hw1⟩
      have hnb : iterNodeBudget B H ≤ (f + 1) * iterNodeBudget B H := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (iterNodeBudget B H) (by omega : 1 ≤ f + 1)
      have hwb : iterWorkBudget B H st'.length ≤ (f + 1) * (iterWorkBudget B H st'.length + 1) := by
        have h1 : 1 * (iterWorkBudget B H st'.length + 1) ≤ (f + 1) * (iterWorkBudget B H st'.length + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h1; omega
      exact ⟨hwf', hint', hext', hcr, hflat, by omega, by omega⟩
    | cont st1 L1 mid1 R1 w1 =>
      rw [hstep] at hst; dsimp only at hst ⊢
      rcases hst with ⟨hwf1, hint1, hext1, hLinv1, hLlen1, hRinv1, hRlen1, hmlen1, hseq1, hlen1, hw1⟩
      have hsub := ih (j + 1) st1 L1 mid1 R1 hwf1 hint1 hLinv1 hLlen1 hRinv1 hRlen1 hmlen1 hseq1 (by omega)
      rcases hcall : reparseLoop B f (j + 1) st1 L1 mid1 R1 with ⟨st2, root, w2⟩
      rw [hcall] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf2, hint2, hext2, hcr2, hflat2, hlen2, hw2⟩
      have hw1_mono : w1 ≤ iterWorkBudget B H st2.length :=
        Nat.le_trans hw1 (iterWorkBudget_mono (storeExtends_length_le hext2))
      have hmul_n : (f + 1) * iterNodeBudget B H = f * iterNodeBudget B H + iterNodeBudget B H := by
        rw [Nat.add_mul, Nat.one_mul]
      have hmul_w : (f + 1) * (iterWorkBudget B H st2.length + 1) =
                    f * (iterWorkBudget B H st2.length + 1) + (iterWorkBudget B H st2.length + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, hcr2, hflat2, by omega, by omega⟩

/-- Universal seam-reparsing entry point from level-1 bucket stacks `(L0, R0)`! -/
def reparseBuckets (B fuel : Nat) (st : DetLCStore)
    (L0 R0 : List (List Nat)) : DetLCStore × Nat × Nat :=
  let (st1, L_hi, lRuns, w1) := extractBottomLeft st 1 L0
  let (st2, rRuns, R_hi, w2) := extractBottomRight st1 1 R0
  let (st3, mid0, w3) := mergeRuns st2 1 (lRuns ++ rRuns)
  let (st4, root, w4) := reparseLoop B fuel 0 st3 L_hi mid0 R_hi
  (st4, root, w1 + w2 + w3 + w4 + 1)

theorem reparseBuckets_spec (B H fuel : Nat) (u_opt v_opt : Option Nat) (w : List Nat) (hw_ne : w ≠ [])
    (st : DetLCStore) (hwf : StoreWF st) (hint : StoreInterned st)
    (L0 R0 : List (List Nat))
    (hL0 : LeftBucketsInv st B u_opt 1 L0) (hL0_len : L0.length ≤ H)
    (hR0 : RightBucketsInv st B v_opt 1 R0) (hR0_len : R0.length ≤ H)
    (hw0 : (expandLeftEven st L0 ++ expandRightEven st R0).flatMap (nodeFlatten st) = w)
    (hsyms0 : ∀ x ∈ expandLeftEven st L0 ++ expandRightEven st R0, ∃ a, x < st.length ∧ st[x]? = some (.sym a))
    (hfuel : natLog2 w.length < fuel) :
    let res := reparseBuckets B fuel st L0 R0
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    IsCanonRoot res.1 B res.2.1 ∧ nodeFlatten res.1 res.2.1 = w ∧
    res.1.length ≤ st.length + (fuel + 1) * iterNodeBudget B H ∧
    res.2.2 ≤ (fuel + 1) * (iterWorkBudget B H res.1.length + 1) := by
  unfold reparseBuckets
  have hexL := extractBottomLeft_spec st B u_opt 1 rfl L0 hwf hint hL0
  rcases hc1 : extractBottomLeft st 1 L0 with ⟨st1, L_hi, lRuns, w1⟩
  rw [hc1] at hexL; dsimp only at hexL ⊢
  rcases hexL with ⟨hwf1, hint1, hext1, hlen1, hLhi_len, hLinv1, hlval1, hllen1, hLodd1, hlne1, hw1⟩
  have hRinv1 := rightBucketsInv_extends hwf hext1 rfl hR0
  have hexR := extractBottomRight_spec st1 B v_opt 1 rfl R0 hwf1 hint1 hRinv1
  rcases hc2 : extractBottomRight st1 1 R0 with ⟨st2, rRuns, R_hi, w2⟩
  rw [hc2] at hexR; dsimp only at hexR ⊢
  rcases hexR with ⟨hwf2, hint2, hext2, hlen2, hRhi_len, hRinv2, hrval2, hrlen2, hRodd2, hrne2, hw2⟩
  have hLinv2 := leftBucketsInv_extends hwf1 hext2 (by omega) hLinv1
  have hlval2 := validRunList_extends hext2 hlval1
  have hlr_val : ValidRunList st2 1 (lRuns ++ rRuns) := fun u hu => by
    rcases List.mem_append.mp hu with h1 | h2
    · exact hlval2 u h1
    · exact hrval2 u h2
  have hmg := mergeRuns_spec st2 1 rfl (lRuns ++ rRuns) hwf2 hint2 hlr_val
  rcases hc3 : mergeRuns st2 1 (lRuns ++ rRuns) with ⟨st3, mid0, w3⟩
  rw [hc3] at hmg; dsimp only at hmg ⊢
  rcases hmg with ⟨hwf3, hint3, hext3, hlen3, hmid0_len, hmid0_prop, hmid0_exp, hmid0_ne, hw3⟩
  have hext03 := storeExtends_trans hext1 (storeExtends_trans hext2 hext3)
  have hLinv3 := leftBucketsInv_extends hwf2 hext3 (by omega) hLinv2
  have hRinv3 := rightBucketsInv_extends hwf2 hext3 (by omega) hRinv2
  -- Build `IsCanonLevelSeq st3 B w 1 (P0 ++ mid0 ++ Q0)`!
  let P0 := (expandLeftEven st3 L_hi).flatMap (blkChildren st3)
  let Q0 := (expandRightEven st3 R_hi).flatMap (blkChildren st3)
  have hP0_eq : P0 = (expandLeftEven st1 L_hi).flatMap (blkChildren st1) := by
    have hext13 := storeExtends_trans hext2 hext3
    unfold P0; rw [expandLeftEven_extends hwf1 hext13 (by omega) hLinv1]
    cases L_hi with
    | nil => rfl
    | cons bn rn =>
      apply flatMap_congr; intro x hx
      rcases List.mem_flatMap.mp hx with ⟨r0, hr0, hxr0⟩
      rcases hLinv1.2.2.1.1 r0 hr0 with ⟨rc, rcnt, rlen, hr0lt, hr0get, _⟩
      have hr0get' : st1[r0]'hr0lt = .run 3 rc rcnt rlen :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hr0lt]; exact hr0get)
      have hwf1r := hwf1 r0 hr0lt; rw [hr0get'] at hwf1r
      unfold expandOne at hxr0; rw [hr0get] at hxr0
      rw [List.eq_of_mem_replicate hxr0]
      exact storeExtends_blkChildren hext13 (Nat.lt_trans hwf1r.1 hr0lt)
  have hQ0_eq : Q0 = (expandRightEven st2 R_hi).flatMap (blkChildren st2) := by
    unfold Q0; rw [expandRightEven_extends hwf2 hext3 (by omega) hRinv2]
    cases R_hi with
    | nil => rfl
    | cons bn rn =>
      apply flatMap_congr; intro x hx
      rcases List.mem_flatMap.mp hx with ⟨r0, hr0, hxr0⟩
      rcases hRinv2.2.2.1.1 r0 hr0 with ⟨rc, rcnt, rlen, hr0lt, hr0get, _⟩
      have hr0get' : st2[r0]'hr0lt = .run 3 rc rcnt rlen :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hr0lt]; exact hr0get)
      have hwf2r := hwf2 r0 hr0lt; rw [hr0get'] at hwf2r
      unfold expandOne at hxr0; rw [hr0get] at hxr0
      rw [List.eq_of_mem_replicate hxr0]
      exact storeExtends_blkChildren hext3 (Nat.lt_trans hwf2r.1 hr0lt)
  have hLodd_prop3 : ProperRunList st3 1 (P0 ++ lRuns) := by
    rw [hP0_eq, ← hLodd1]
    have hp0 : ProperRunList st 1 (expandLeftOdd st L0) := by
      cases L0 with
      | nil => exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp [expandLeftOdd] at hi)⟩
      | cons _ _ => exact hL0.2.2.1
    exact properRunList_extends hext03 hp0
  have hRodd_prop3 : ProperRunList st3 1 (rRuns ++ Q0) := by
    rw [hQ0_eq, ← hRodd2]
    have hp1 : ProperRunList st1 1 (expandRightOdd st1 R0) := by
      cases R0 with
      | nil => exact ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp [expandRightOdd] at hi)⟩
      | cons _ _ => exact hRinv1.2.2.1
    exact properRunList_extends (storeExtends_trans hext2 hext3) hp1
  have hprop_all3 : ProperRunList st3 1 (P0 ++ mid0 ++ Q0) := by
    have hPM : ProperRunList st3 1 (P0 ++ mid0) := by
      apply properRunList_append_of_boundary (properRunList_prefix hLodd_prop3) hmid0_prop
      intro hPne _
      have hLodd_ne : expandLeftOdd st L0 ≠ [] := by
        rw [hLodd1, ← hP0_eq]; intro h; rw [List.append_eq_nil_iff] at h; exact hPne h.1
      have hlne : lRuns ≠ [] := hlne1 hLodd_ne
      have hlr_ne : lRuns ++ rRuns ≠ [] := by intro h; rw [List.append_eq_nil_iff] at h; exact hlne h.1
      have hhd := (hmid0_ne hlr_ne).2.1
      have hhd_l : (lRuns ++ rRuns).headD 0 = lRuns.headD 0 := by
        cases lRuns with | nil => exact False.elim (hlne rfl) | cons _ _ => rfl
      rw [hhd, hhd_l]
      have hlt : lRuns.headD 0 < st2.length := by
        cases hl : lRuns with
        | nil => exact False.elim (hlne hl)
        | cons a _ => rcases hlval2 a (by rw [hl]; exact List.mem_cons_self) with ⟨_, _, _, h, _, _⟩; exact h
      rw [← storeExtends_runChild hext3 hlt]
      exact properRunList_boundary_ne hLodd_prop3 hPne hlne
    apply properRunList_append_of_boundary hPM (properRunList_suffix hRodd_prop3)
    intro _ hQne
    have hRodd_ne : expandRightOdd st1 R0 ≠ [] := by
      rw [hRodd2, ← hQ0_eq]; intro h; rw [List.append_eq_nil_iff] at h; exact hQne h.2
    have hrne : rRuns ≠ [] := hrne2 hRodd_ne
    have hlr_ne : lRuns ++ rRuns ≠ [] := by intro h; rw [List.append_eq_nil_iff] at h; exact hrne h.2
    have hm_ne : mid0 ≠ [] := (hmid0_ne hlr_ne).1
    rw [getLastD_append_right P0 mid0 hm_ne, (hmid0_ne hlr_ne).2.2, getLastD_append_right lRuns rRuns hrne]
    have hlt : rRuns.getLastD 0 < st2.length := by
      have hmem : rRuns.getLastD 0 ∈ rRuns := by
        rw [getLastD_eq_getD_sub_one rRuns hrne]
        have hi : rRuns.length - 1 < rRuns.length := by
          cases rRuns with | nil => exact False.elim (hrne rfl) | cons _ _ => simp
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
      rcases hrval2 _ hmem with ⟨_, _, _, h, _, _⟩; exact h
    rw [← storeExtends_runChild hext3 hlt]
    exact properRunList_boundary_ne hRodd_prop3 hrne hQne
  have hexp_all3 : (P0 ++ mid0 ++ Q0).flatMap (expandOne st3) = expandLeftEven st L0 ++ expandRightEven st R0 := by
    have hP_exp : (P0 ++ lRuns).flatMap (expandOne st3) = expandLeftEven st L0 := by
      rw [hP0_eq, ← hLodd1]; unfold expandLeftEven
      apply flatMap_congr; intro u hu
      have hlt : u < st.length := by
        cases L0 with
        | nil => simp [expandLeftOdd] at hu
        | cons _ _ => rcases hL0.2.2.1.1 u hu with ⟨_, _, _, h, _, _⟩; exact h
      unfold expandOne; rw [storeExtends_getElem? hext03 hlt]
    have hQ_exp : (rRuns ++ Q0).flatMap (expandOne st3) = expandRightEven st R0 := by
      rw [hQ0_eq, ← hRodd2]
      have h1 : (expandRightOdd st1 R0).flatMap (expandOne st3) = (expandRightOdd st1 R0).flatMap (expandOne st1) := by
        apply flatMap_congr; intro u hu
        have hlt : u < st1.length := by
          cases R0 with
          | nil => simp [expandRightOdd] at hu
          | cons _ _ => rcases hRinv1.2.2.1.1 u hu with ⟨_, _, _, h, _, _⟩; exact h
        unfold expandOne; rw [storeExtends_getElem? (storeExtends_trans hext2 hext3) hlt]
      rw [h1]
      exact expandRightEven_extends hwf hext1 rfl hR0
    have hl_exp : lRuns.flatMap (expandOne st2) = lRuns.flatMap (expandOne st3) :=
      flatMap_congr fun u hu => by rcases hlval2 u hu with ⟨_, _, _, h, _, _⟩; unfold expandOne; rw [storeExtends_getElem? hext3 h]
    have hr_exp : rRuns.flatMap (expandOne st2) = rRuns.flatMap (expandOne st3) :=
      flatMap_congr fun u hu => by rcases hrval2 u hu with ⟨_, _, _, h, _, _⟩; unfold expandOne; rw [storeExtends_getElem? hext3 h]
    rw [List.flatMap_append, List.flatMap_append, hmid0_exp, List.flatMap_append, hl_exp, hr_exp,
        ← List.append_assoc, ← List.flatMap_append, hP_exp, List.append_assoc, ← List.flatMap_append, hQ_exp]
  have hseq0 : IsCanonLevelSeq st3 B w 0 (expandLeftEven st L0 ++ expandRightEven st R0) :=
    isCanonLevelSeq_extends hwf hext03 (k := 0) ⟨hsyms0, hw0⟩
  have hseq1 : IsCanonLevelSeq st3 B w 1 (P0 ++ mid0 ++ Q0) :=
    ⟨expandLeftEven st L0 ++ expandRightEven st R0, hseq0,
     by simp only [Nat.zero_mod, ite_true]; exact ⟨hprop_all3.1, hprop_all3.2, hexp_all3⟩,
     by intro h; cases h⟩
  have hmid0_bd : mid0.length ≤ 11 * cvRounds B + 220 := by
    simp only [List.length_append] at hmid0_len; omega
  have hloop := reparseLoop_spec B H u_opt v_opt w hw_ne fuel 0 st3 L_hi mid0 R_hi
    hwf3 hint3 hLinv3 (by omega) hRinv3 (by omega) hmid0_bd hseq1 (by omega)
  rcases hc4 : reparseLoop B fuel 0 st3 L_hi mid0 R_hi with ⟨st4, root, w4⟩
  rw [hc4] at hloop; dsimp only at hloop ⊢
  rcases hloop with ⟨hwf4, hint4, hext4, hcr4, hflat4, hlen4, hw4⟩
  have hst3_bd : st3.length ≤ st.length + iterNodeBudget B H := by
    have hP : 2 * H + 22 ≤ iterNodeBudget B H := by
      unfold iterNodeBudget; rw [Nat.mul_add, Nat.add_mul]; omega
    simp only [List.length_append] at hlen3; omega
  have hmul_n : (fuel + 1) * iterNodeBudget B H = fuel * iterNodeBudget B H + iterNodeBudget B H := by
    rw [Nat.add_mul, Nat.one_mul]
  have hw_pre : w1 + w2 + w3 + 1 ≤ iterWorkBudget B H st4.length + 1 := by
    let P := iterNodeBudget B H
    have hle14 : st1.length ≤ st4.length := storeExtends_length_le (storeExtends_trans hext2 (storeExtends_trans hext3 hext4))
    have hle24 : st2.length ≤ st4.length := storeExtends_length_le (storeExtends_trans hext3 hext4)
    have hle34 : st3.length ≤ st4.length := storeExtends_length_le hext4
    have hHP : H + 1 ≤ P := by unfold P iterNodeBudget; rw [Nat.mul_add, Nat.add_mul]; omega
    have h23P : 23 ≤ P := by unfold P iterNodeBudget; rw [Nat.mul_add, Nat.add_mul]; omega
    have hw1' : w1 ≤ P * (st4.length + 2) := Nat.le_trans hw1 (Nat.mul_le_mul (by omega) (by omega))
    have hw2' : w2 ≤ P * (st4.length + 2) := Nat.le_trans hw2 (Nat.mul_le_mul (by omega) (by omega))
    have hw3' : w3 ≤ P * (st4.length + 2) := by
      simp only [List.length_append] at hw3
      exact Nat.le_trans hw3 (Nat.mul_le_mul (by omega) (by omega))
    have hS2 : P * (st4.length + 2) = P * (st4.length + 1) + P := by
      rw [show st4.length + 2 = (st4.length + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    have hP_le : P ≤ P * (st4.length + 1) := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left P (by omega : 1 ≤ st4.length + 1)
    have h50 : 50 * P * (st4.length + 1) = 50 * (P * (st4.length + 1)) := Nat.mul_assoc 50 P _
    unfold iterWorkBudget; change w1 + w2 + w3 + 1 ≤ 50 * P * (st4.length + 1) + 600 * P ^ 3 + 1
    rw [hS2] at hw1' hw2' hw3'; omega
  have hmul_w : (fuel + 1) * (iterWorkBudget B H st4.length + 1) =
                fuel * (iterWorkBudget B H st4.length + 1) + (iterWorkBudget B H st4.length + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  exact ⟨hwf4, hint4, storeExtends_trans hext03 hext4, hcr4, hflat4, by omega, by omega⟩

/-! ============================================================================
    SECTION 2B-2C: Complete Dynamic `DetLCRope` API
    (`detLCSingle`, `detLCConcat`, `detLCPrefix`, `detLCSuffix`, `detLCSplit`,
     `detLCLCP`) with Exact Semantics & Explicit Polynomial Store/Work Bounds
    ============================================================================ -/

abbrev DetLCRope := Option Nat

def ropeFlatten (st : DetLCStore) : DetLCRope → List Nat
  | none => []
  | some u => nodeFlatten st u

def ropeLen (st : DetLCStore) : DetLCRope → Nat
  | none => 0
  | some u => nodeLen st u

def IsCanonRope (st : DetLCStore) (B : Nat) : DetLCRope → Prop
  | none => True
  | some u => IsCanonRoot st B u

def CanonRopeBounded (st : DetLCStore) (B : Nat) : DetLCRope → Prop
  | none => True
  | some u => CanonRootBounded st B u

theorem ropeLen_eq_flatten_length {st : DetLCStore} (hwf : StoreWF st) {B : Nat} {r : DetLCRope}
    (hr : IsCanonRope st B r) : ropeLen st r = (ropeFlatten st r).length := by
  cases r with
  | none => rfl
  | some u => exact nodeLen_eq_flatten_length st hwf u hr.1

theorem ropeFlatten_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {r : DetLCRope} (hr : IsCanonRope s1 B r) :
    ropeFlatten s2 r = ropeFlatten s1 r := by
  cases r with
  | none => rfl
  | some u => exact nodeFlatten_extends hwf hext hr.1

theorem ropeLen_extends {s1 s2 : DetLCStore} (hext : StoreExtends s1 s2)
    {B : Nat} {r : DetLCRope} (hr : IsCanonRope s1 B r) :
    ropeLen s2 r = ropeLen s1 r := by
  cases r with
  | none => rfl
  | some u => exact storeExtends_nodeLen hext hr.1

theorem isCanonRope_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {r : DetLCRope} (hr : IsCanonRope s1 B r) : IsCanonRope s2 B r := by
  cases r with
  | none => trivial
  | some u => exact isCanonRoot_extends hwf hext hr

theorem canonRopeBounded_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {r : DetLCRope} (hr : CanonRopeBounded s1 B r) : CanonRopeBounded s2 B r := by
  cases r with
  | none => trivial
  | some u => exact canonRootBounded_extends hwf hext hr

theorem isCanonRope_to_bounded {st : DetLCStore} (hwf : StoreWF st) {B : Nat} (hB : 1 ≤ B)
    {r : DetLCRope} (hr : IsCanonRope st B r) (hst : st.length ≤ 2 ^ B) :
    CanonRopeBounded st B r := by
  cases r with
  | none => trivial
  | some u => exact isCanonRoot_to_bounded hwf hB hr hst

theorem theorem_canonRope_unique {st : DetLCStore} (hwf : StoreWF st) (hint : StoreInterned st)
    {B : Nat} {r1 r2 : DetLCRope} (h1 : IsCanonRope st B r1) (h2 : IsCanonRope st B r2) :
    ropeFlatten st r1 = ropeFlatten st r2 ↔ r1 = r2 := by
  cases r1 with
  | none =>
    cases r2 with
    | none => simp [ropeFlatten]
    | some v =>
      constructor
      · intro hf
        have hlen := nodeLen_eq_flatten_length st hwf v h2.1
        have hpos := nodeLen_pos st hwf v h2.1
        simp only [ropeFlatten] at hf; rw [← hf] at hlen; simp at hlen; omega
      · intro h; cases h
  | some u =>
    cases r2 with
    | none =>
      constructor
      · intro hf
        have hlen := nodeLen_eq_flatten_length st hwf u h1.1
        have hpos := nodeLen_pos st hwf u h1.1
        simp only [ropeFlatten] at hf; rw [hf] at hlen; simp at hlen; omega
      · intro h; cases h
    | some v =>
      simp only [ropeFlatten, Option.some.injEq]
      exact theorem_canonRoot_unique hwf hint h1 h2

/-- Construct a 1-character canonical `DetLCRope` for symbol `a`. -/
def detLCSingle (st : DetLCStore) (a : Nat) : DetLCStore × DetLCRope × Nat :=
  let (st1, s, w1) := intern st (.sym a)
  let (st2, r, w2) := intern st1 (.run 1 s 1 1)
  (st2, some r, w1 + w2 + 1)

theorem theorem_detLCSingle_spec (st : DetLCStore) (B a : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st) :
    let res := detLCSingle st a
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    CanonRopeBounded res.1 B res.2.1 ∧
    ropeFlatten res.1 res.2.1 = [a] ∧
    res.1.length ≤ st.length + 2 ∧
    res.2.2 ≤ 2 * (res.1.length + 1) + 1 := by
  unfold detLCSingle
  have h1 := intern_spec st (.sym a) hwf hint trivial
  rcases hc1 : intern st (.sym a) with ⟨st1, s, w1⟩
  rw [hc1] at h1; dsimp only at h1 ⊢
  rcases h1 with ⟨hwf1, hint1, hext1, hlen1, hs_lt, hs_get, hw1⟩
  have hrun_wf : ValidNewNode st1 (.run 1 s 1 1) := by
    refine ⟨hs_lt, by omega, rfl, ?_, ?_⟩
    · unfold nodeLvl; rw [hs_get]; rfl
    · unfold nodeLen; rw [hs_get]; rfl
  have h2 := intern_spec st1 (.run 1 s 1 1) hwf1 hint1 hrun_wf
  rcases hc2 : intern st1 (.run 1 s 1 1) with ⟨st2, r, w2⟩
  rw [hc2] at h2; dsimp only at h2 ⊢
  rcases h2 with ⟨hwf2, hint2, hext2, hlen2, hr_lt, hr_get, hw2⟩
  have hs_lt2 : s < st2.length := Nat.lt_of_lt_of_le hs_lt (storeExtends_length_le hext2)
  have hs_get2 : st2[s]? = some (.sym a) := by rw [storeExtends_getElem? hext2 hs_lt]; exact hs_get
  have hrlv : nodeLvl st2 r = 1 := by unfold nodeLvl; rw [hr_get]; rfl
  have hexp0 : nodeExpToLvl st2 0 r = [s] := by
    have h1 := nodeExpToLvl_one_step st2 hwf2 hr_lt (by omega : 0 < nodeLvl st2 r)
    rw [show 0 + 1 = nodeLvl st2 r by omega, nodeExpToLvl_self hr_lt (Nat.le_refl _)] at h1
    simp [expandOne, hr_get] at h1; exact h1.symm
  have hexp1 : nodeExpToLvl st2 1 r = [r] := by
    rw [← hrlv]; exact nodeExpToLvl_self hr_lt (Nat.le_refl _)
  have hcr : IsCanonRoot st2 B r := by
    refine ⟨hr_lt, by omega, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨fun _ => ?_, fun hodd => False.elim (by omega), fun h1 => False.elim (by omega)⟩
    rw [hexp0, hexp1]
    refine ⟨fun u hu => ?_, fun i hi => False.elim (by simp only [List.length_singleton] at hi; omega), ?_⟩
    · simp only [List.mem_singleton] at hu; subst hu
      exact ⟨s, 1, 1, hr_lt, hr_get, by omega⟩
    · simp [expandOne, hr_get]
  have hcb : CanonRootBounded st2 B r :=
    ⟨hcr, fun k hk hodd => False.elim (by omega)⟩
  have hflat : nodeFlatten st2 r = [a] := by
    rw [nodeFlatten_run hwf2 hr_lt hr_get, nodeFlatten_sym hs_get2]; rfl
  have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
  have hle02 : st.length ≤ st2.length := storeExtends_length_le (storeExtends_trans hext1 hext2)
  exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, hcb, hflat, by omega, by omega⟩

/-! ### Helper Lemmas: Prepending Empty Buckets, `rootToBuckets`, & `ProperRunList` Replacement -/

private theorem flatMap_flatMap {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

theorem repeatList_eq_replicate_flatten (cnt : Nat) (w : List Nat) :
    repeatList cnt w = (List.replicate cnt w).flatten := by
  induction cnt with
  | zero => rfl
  | succ m ih => simp [repeatList, List.replicate_succ, List.flatten_cons, ih]

theorem replicate_flatten_length (q : Nat) (w : List Nat) :
    (List.replicate q w).flatten.length = q * w.length := by
  induction q with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]; omega

theorem expandOne_flatten_eq {st : DetLCStore} (hwf : StoreWF st) {u : Nat} (hu : u < st.length)
    (hlv : 1 ≤ nodeLvl st u) :
    (expandOne st u).flatMap (nodeFlatten st) = nodeFlatten st u := by
  have h1 := nodeExpToLvl_flatten st hwf (nodeLvl st u - 1) u hu (by omega)
  have h2 := nodeExpToLvl_one_step st hwf (k := nodeLvl st u - 1) hu (by omega)
  rw [show nodeLvl st u - 1 + 1 = nodeLvl st u by omega, nodeExpToLvl_self hu (Nat.le_refl _),
      List.flatMap_singleton] at h2
  rw [h2]; exact h1

theorem properRunList_replace_last_same_child {st : DetLCStore} {lvl : Nat} {P : List Nat} {x y : Nat}
    (hp : ProperRunList st lvl (P ++ [x]))
    (hy : ∃ c cnt len, y < st.length ∧ st[y]? = some (.run lvl c cnt len) ∧ 1 ≤ cnt)
    (hch : runChild st y = runChild st x) :
    ProperRunList st lvl (P ++ [y]) := by
  apply properRunList_append_of_boundary (properRunList_prefix hp)
  · refine ⟨fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hy,
            fun i hi => False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))⟩
  · intro hPne _
    have hbd := properRunList_boundary_ne hp hPne (by intro h; cases h)
    simp only [List.headD_cons] at hbd ⊢
    rw [hch]; exact hbd

theorem properRunList_replace_head_same_child {st : DetLCStore} {lvl : Nat} {Q : List Nat} {x y : Nat}
    (hp : ProperRunList st lvl (x :: Q))
    (hy : ∃ c cnt len, y < st.length ∧ st[y]? = some (.run lvl c cnt len) ∧ 1 ≤ cnt)
    (hch : runChild st y = runChild st x) :
    ProperRunList st lvl (y :: Q) := by
  have hp' : ProperRunList st lvl ([x] ++ Q) := hp
  change ProperRunList st lvl ([y] ++ Q)
  apply properRunList_append_of_boundary
  · refine ⟨fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hy,
            fun i hi => False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))⟩
  · exact properRunList_suffix hp'
  · intro _ hQne
    have hbd := properRunList_boundary_ne hp' (by intro h; cases h) hQne
    change runChild st y ≠ runChild st (Q.headD 0)
    rw [hch]; exact hbd

theorem leftBucketsInv_cons_nil {st : DetLCStore} (hwf : StoreWF st) {B u lvl : Nat}
    (hodd : lvl % 2 = 1) (hcb : CanonRootBounded st B u) (hlv : lvl + 1 ≤ nodeLvl st u)
    {L : List (List Nat)} (hinv : LeftBucketsInv st B (some u) (lvl + 2) L)
    {suff : List Nat} (hsuff : nodeExpToLvl st (lvl + 1) u = expandLeftEven st L ++ suff) :
    LeftBucketsInv st B (some u) lvl ([] :: L) ∧
    (∃ suff', nodeExpToLvl st (lvl - 1) u = expandLeftEven st ([] :: L) ++ suff') ∧
    (expandLeftEven st ([] :: L)).flatMap (nodeFlatten st) =
      (expandLeftEven st L).flatMap (nodeFlatten st) := by
  have hblk_u := (hcb.1.2.2 lvl (by omega)).2.1 hodd
  have hrle_u := (hcb.1.2.2 (lvl - 1) (by omega)).1 (by omega)
  have hsub_eq : lvl - 1 + 1 = lvl := by omega
  rw [hsub_eq] at hrle_u
  have hodd_step : nodeExpToLvl st lvl u = expandLeftOdd st ([] :: L) ++ suff.flatMap (blkChildren st) := by
    have h1 := isBlkStep_expandOne hblk_u
    have h2 : ∀ l : List Nat, (∀ b ∈ l, ∃ ch len, b < st.length ∧ st[b]? = some (.blk (lvl + 1) ch len)) →
        l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
      flatMap_congr fun b hb => by rcases hl b hb with ⟨ch, len, _, hget⟩; simp [expandOne, blkChildren, hget]
    rw [← h1, h2 _ hblk_u.2.1, hsuff, List.flatMap_append]
    simp [expandLeftOdd, expandLeftEven]
  have hprop_odd : ProperRunList st lvl (expandLeftOdd st ([] :: L)) := by
    have hval : ValidRunList st lvl (nodeExpToLvl st lvl u) := fun x hx => by
      rcases hrle_u.1 x hx with ⟨c, cnt, len, h1, h2, h3⟩
      exact ⟨c, cnt, len, h1, by rwa [show lvl - 1 + 1 = lvl by omega] at h2, h3⟩
    have hp : ProperRunList st lvl (nodeExpToLvl st lvl u) := ⟨hval, hrle_u.2.1⟩
    rw [hodd_step] at hp
    exact properRunList_prefix hp
  have hev_step : nodeExpToLvl st (lvl - 1) u =
      expandLeftEven st ([] :: L) ++ (suff.flatMap (blkChildren st)).flatMap (expandOne st) := by
    rw [← hrle_u.2.2, hodd_step, List.flatMap_append]; rfl
  have hflat : (expandLeftEven st ([] :: L)).flatMap (nodeFlatten st) =
      (expandLeftEven st L).flatMap (nodeFlatten st) := by
    change ((expandLeftOdd st ([] :: L)).flatMap (expandOne st)).flatMap (nodeFlatten st) = _
    rw [flatMap_flatMap]
    have h1 : (expandLeftOdd st ([] :: L)).flatMap (fun x => (expandOne st x).flatMap (nodeFlatten st)) =
              (expandLeftOdd st ([] :: L)).flatMap (nodeFlatten st) :=
      flatMap_congr fun x hx => by
        rcases hprop_odd.1 x hx with ⟨_, _, _, hlt, hget, _⟩
        exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl]; omega)
    rw [h1]
    change ((expandLeftEven st L).flatMap (blkChildren st) ++ []).flatMap (nodeFlatten st) = _
    rw [List.append_nil, flatMap_flatMap]
    apply flatMap_congr; intro b hb
    have hbm : b ∈ nodeExpToLvl st (lvl + 1) u := by rw [hsuff]; exact List.mem_append_left _ hb
    rcases hblk_u.2.1 b hbm with ⟨ch, len, hlt, hget⟩
    have hbc : blkChildren st b = expandOne st b := by simp [blkChildren, expandOne, hget]
    rw [hbc]
    exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
  refine ⟨⟨fun _ h => False.elim (by cases h), by simp, hprop_odd, hinv, fun _ =>
      ⟨u, rfl, hcb, by omega, _, hev_step⟩⟩, ⟨_, hev_step⟩, hflat⟩

theorem leftBucketsInv_prepend_nils {st : DetLCStore} (hwf : StoreWF st) {B u : Nat}
    (hcb : CanonRootBounded st B u) :
    ∀ (j : Nat) (L : List (List Nat)),
      2 * j ≤ nodeLvl st u →
      LeftBucketsInv st B (some u) (2 * j + 1) L →
      (∃ suff, nodeExpToLvl st (2 * j) u = expandLeftEven st L ++ suff) →
      LeftBucketsInv st B (some u) 1 (List.replicate j [] ++ L) ∧
      (∃ suff0, nodeExpToLvl st 0 u = expandLeftEven st (List.replicate j [] ++ L) ++ suff0) ∧
      (expandLeftEven st (List.replicate j [] ++ L)).flatMap (nodeFlatten st) =
        (expandLeftEven st L).flatMap (nodeFlatten st) := by
  intro j
  induction j with
  | zero =>
    intro L _ hinv hsuff
    exact ⟨hinv, hsuff, rfl⟩
  | succ m ih =>
    intro L hlv hinv hsuff
    rcases hsuff with ⟨suff, hsuff⟩
    have hstep := leftBucketsInv_cons_nil hwf (lvl := 2 * m + 1) (by omega) hcb (by omega) hinv hsuff
    have hsub := ih ([] :: L) (by omega) hstep.1 hstep.2.1
    have hrep : List.replicate (m + 1) ([] : List Nat) ++ L = List.replicate m [] ++ ([] :: L) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep]
    exact ⟨hsub.1, hsub.2.1, hsub.2.2.trans hstep.2.2⟩

theorem rightBucketsInv_cons_nil {st : DetLCStore} (hwf : StoreWF st) {B v lvl : Nat}
    (hodd : lvl % 2 = 1) (hcb : CanonRootBounded st B v) (hlv : lvl + 1 ≤ nodeLvl st v)
    {R : List (List Nat)} (hinv : RightBucketsInv st B (some v) (lvl + 2) R)
    {pref : List Nat} (hpref : nodeExpToLvl st (lvl + 1) v = pref ++ expandRightEven st R) :
    RightBucketsInv st B (some v) lvl ([] :: R) ∧
    (∃ pref', nodeExpToLvl st (lvl - 1) v = pref' ++ expandRightEven st ([] :: R)) ∧
    (expandRightEven st ([] :: R)).flatMap (nodeFlatten st) =
      (expandRightEven st R).flatMap (nodeFlatten st) := by
  have hblk_v := (hcb.1.2.2 lvl (by omega)).2.1 hodd
  have hrle_v := (hcb.1.2.2 (lvl - 1) (by omega)).1 (by omega)
  have hsub_eq : lvl - 1 + 1 = lvl := by omega
  rw [hsub_eq] at hrle_v
  have hodd_step : nodeExpToLvl st lvl v = pref.flatMap (blkChildren st) ++ expandRightOdd st ([] :: R) := by
    have h1 := isBlkStep_expandOne hblk_v
    have h2 : ∀ l : List Nat, (∀ b ∈ l, ∃ ch len, b < st.length ∧ st[b]? = some (.blk (lvl + 1) ch len)) →
        l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
      flatMap_congr fun b hb => by rcases hl b hb with ⟨ch, len, _, hget⟩; simp [expandOne, blkChildren, hget]
    rw [← h1, h2 _ hblk_v.2.1, hpref, List.flatMap_append]
    simp [expandRightOdd, expandRightEven]
  have hprop_odd : ProperRunList st lvl (expandRightOdd st ([] :: R)) := by
    have hval : ValidRunList st lvl (nodeExpToLvl st lvl v) := fun x hx => by
      rcases hrle_v.1 x hx with ⟨c, cnt, len, h1, h2, h3⟩
      exact ⟨c, cnt, len, h1, by rwa [show lvl - 1 + 1 = lvl by omega] at h2, h3⟩
    have hp : ProperRunList st lvl (nodeExpToLvl st lvl v) := ⟨hval, hrle_v.2.1⟩
    rw [hodd_step] at hp
    exact properRunList_suffix hp
  have hev_step : nodeExpToLvl st (lvl - 1) v =
      (pref.flatMap (blkChildren st)).flatMap (expandOne st) ++ expandRightEven st ([] :: R) := by
    rw [← hrle_v.2.2, hodd_step, List.flatMap_append]; rfl
  have hflat : (expandRightEven st ([] :: R)).flatMap (nodeFlatten st) =
      (expandRightEven st R).flatMap (nodeFlatten st) := by
    change ((expandRightOdd st ([] :: R)).flatMap (expandOne st)).flatMap (nodeFlatten st) = _
    rw [flatMap_flatMap]
    have h1 : (expandRightOdd st ([] :: R)).flatMap (fun x => (expandOne st x).flatMap (nodeFlatten st)) =
              (expandRightOdd st ([] :: R)).flatMap (nodeFlatten st) :=
      flatMap_congr fun x hx => by
        rcases hprop_odd.1 x hx with ⟨_, _, _, hlt, hget, _⟩
        exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl]; omega)
    rw [h1]
    change ((expandRightEven st R).flatMap (blkChildren st)).flatMap (nodeFlatten st) = _
    rw [flatMap_flatMap]
    apply flatMap_congr; intro b hb
    have hbm : b ∈ nodeExpToLvl st (lvl + 1) v := by rw [hpref]; exact List.mem_append_right _ hb
    rcases hblk_v.2.1 b hbm with ⟨ch, len, hlt, hget⟩
    have hbc : blkChildren st b = expandOne st b := by simp [blkChildren, expandOne, hget]
    rw [hbc]
    exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
  refine ⟨⟨fun _ h => False.elim (by cases h), by simp, hprop_odd, hinv, fun _ =>
      ⟨v, rfl, hcb, by omega, _, hev_step⟩⟩, ⟨_, hev_step⟩, hflat⟩

theorem rightBucketsInv_prepend_nils {st : DetLCStore} (hwf : StoreWF st) {B v : Nat}
    (hcb : CanonRootBounded st B v) :
    ∀ (j : Nat) (R : List (List Nat)),
      2 * j ≤ nodeLvl st v →
      RightBucketsInv st B (some v) (2 * j + 1) R →
      (∃ pref, nodeExpToLvl st (2 * j) v = pref ++ expandRightEven st R) →
      RightBucketsInv st B (some v) 1 (List.replicate j [] ++ R) ∧
      (∃ pref0, nodeExpToLvl st 0 v = pref0 ++ expandRightEven st (List.replicate j [] ++ R)) ∧
      (expandRightEven st (List.replicate j [] ++ R)).flatMap (nodeFlatten st) =
        (expandRightEven st R).flatMap (nodeFlatten st) := by
  intro j
  induction j with
  | zero =>
    intro R _ hinv hpref
    exact ⟨hinv, hpref, rfl⟩
  | succ m ih =>
    intro R hlv hinv hpref
    rcases hpref with ⟨pref, hpref⟩
    have hstep := rightBucketsInv_cons_nil hwf (lvl := 2 * m + 1) (by omega) hcb (by omega) hinv hpref
    have hsub := ih ([] :: R) (by omega) hstep.1 hstep.2.1
    have hrep : List.replicate (m + 1) ([] : List Nat) ++ R = List.replicate m [] ++ ([] :: R) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep]
    exact ⟨hsub.1, hsub.2.1, hsub.2.2.trans hstep.2.2⟩

theorem nodeExpToLvl_zero_syms {st : DetLCStore} (hwf : StoreWF st) {u : Nat} (hu : u < st.length) :
    ∀ x ∈ nodeExpToLvl st 0 u, ∃ a, x < st.length ∧ st[x]? = some (.sym a) := by
  intro x hx
  have hm := nodeExpToLvl_mem_spec st hwf 0 u hu (Nat.zero_le _) x hx
  have hnd := hwf x hm.1
  have hl0 := hm.2
  unfold nodeLvl at hl0; rw [List.getElem?_eq_getElem hm.1] at hl0
  cases hget : st[x]'hm.1 with
  | sym a => exact ⟨a, hm.1, by rw [List.getElem?_eq_getElem hm.1, hget]⟩
  | run _ _ _ _ => rw [hget] at hnd hl0; simp only [DetLCNode.lvl] at hl0; exact False.elim (by omega)
  | blk _ _ _ => rw [hget] at hnd hl0; simp only [DetLCNode.lvl] at hl0; exact False.elim (by omega)

/-- Convert a canonical root `u` directly into an odd-level bucket stack (identical for left & right!). -/
def rootToBuckets (st : DetLCStore) (u : Nat) : List (List Nat) :=
  let lv := nodeLvl st u
  let m := (lv - 1) / 2
  if lv % 2 = 1 then
    List.replicate m [] ++ [[u]]
  else
    List.replicate m [] ++ [blkChildren st u]

theorem rootToBuckets_spec {st : DetLCStore} (hwf : StoreWF st) {B u : Nat}
    (hcb : CanonRootBounded st B u) :
    let Bks := rootToBuckets st u
    Bks.length ≤ natLog2 (nodeLen st u) + 1 ∧
    LeftBucketsInv st B (some u) 1 Bks ∧
    RightBucketsInv st B (some u) 1 Bks ∧
    expandLeftEven st Bks = nodeExpToLvl st 0 u ∧
    expandRightEven st Bks = nodeExpToLvl st 0 u ∧
    (expandLeftEven st Bks).flatMap (nodeFlatten st) = nodeFlatten st u ∧
    (expandRightEven st Bks).flatMap (nodeFlatten st) = nodeFlatten st u ∧
    (∀ x ∈ expandLeftEven st Bks, ∃ a, x < st.length ∧ st[x]? = some (.sym a)) := by
  have hht := theorem_canonRoot_height_bound hwf hcb.1
  have hlv1 := hcb.1.2.1
  let lv := nodeLvl st u
  let m := (lv - 1) / 2
  have hm_le : m ≤ natLog2 (nodeLen st u) := by omega
  unfold rootToBuckets
  by_cases hodd : lv % 2 = 1
  · rw [if_pos hodd]
    have hlv_eq : lv = 2 * m + 1 := by omega
    have hrle := (hcb.1.2.2 (2 * m) (by omega)).1 (by omega)
    have hexp_self : nodeExpToLvl st (2 * m + 1) u = [u] := by
      rw [← hlv_eq]; exact nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)
    rw [hexp_self] at hrle
    have hprop_top : ProperRunList st (2 * m + 1) [u] := ⟨hrle.1, hrle.2.1⟩
    have hev_top : nodeExpToLvl st (2 * m) u = expandLeftEven st [[u]] := by
      simp only [expandLeftEven, expandLeftOdd, List.flatMap_nil, List.nil_append]; exact hrle.2.2.symm
    have hev_top_R : nodeExpToLvl st (2 * m) u = expandRightEven st [[u]] := by
      simp only [expandRightEven, expandRightOdd, List.flatMap_nil, List.append_nil]; exact hrle.2.2.symm
    have hLinv_top : LeftBucketsInv st B (some u) (2 * m + 1) [[u]] :=
      ⟨hprop_top.1, by simp, by simpa [expandLeftOdd] using hprop_top, trivial,
       fun _ => ⟨u, rfl, hcb, by omega, [], by rw [show 2 * m + 1 - 1 = 2 * m by omega, hev_top, List.append_nil]⟩⟩
    have hRinv_top : RightBucketsInv st B (some u) (2 * m + 1) [[u]] :=
      ⟨hprop_top.1, by simp, by simpa [expandRightOdd] using hprop_top, trivial,
       fun _ => ⟨u, rfl, hcb, by omega, [], by rw [show 2 * m + 1 - 1 = 2 * m by omega, hev_top_R, List.nil_append]⟩⟩
    have hL := leftBucketsInv_prepend_nils hwf hcb m [[u]] (by omega) hLinv_top ⟨[], by rw [hev_top, List.append_nil]⟩
    have hR := rightBucketsInv_prepend_nils hwf hcb m [[u]] (by omega) hRinv_top ⟨[], by rw [hev_top_R, List.nil_append]⟩
    have hflat_top : (expandLeftEven st [[u]]).flatMap (nodeFlatten st) = nodeFlatten st u := by
      rw [← hev_top]; exact nodeExpToLvl_flatten st hwf (2 * m) u hcb.1.1 (by omega)
    have hflat_top_R : (expandRightEven st [[u]]).flatMap (nodeFlatten st) = nodeFlatten st u := by
      rw [← hev_top_R]; exact nodeExpToLvl_flatten st hwf (2 * m) u hcb.1.1 (by omega)
    have hflat_L : (expandLeftEven st (List.replicate m [] ++ [[u]])).flatMap (nodeFlatten st) = nodeFlatten st u :=
      hL.2.2.trans hflat_top
    have hflat_R : (expandRightEven st (List.replicate m [] ++ [[u]])).flatMap (nodeFlatten st) = nodeFlatten st u :=
      hR.2.2.trans hflat_top_R
    have hexpL_eq : expandLeftEven st (List.replicate m [] ++ [[u]]) = nodeExpToLvl st 0 u := by
      rcases hL.2.1 with ⟨suff0, hsuff0⟩
      have hfl := congrArg (fun l => l.flatMap (nodeFlatten st)) hsuff0
      dsimp only at hfl
      rw [nodeExpToLvl_flatten st hwf 0 u hcb.1.1 (Nat.zero_le _), List.flatMap_append, hflat_L] at hfl
      have hnil : suff0.flatMap (nodeFlatten st) = [] := by
        have hlen := congrArg List.length hfl; simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hs0 : suff0 = [] := by
        cases hs : suff0 with
        | nil => rfl
        | cons x xt =>
          have hxm : x ∈ nodeExpToLvl st 0 u := by rw [hsuff0, hs]; exact List.mem_append_right _ List.mem_cons_self
          rcases nodeExpToLvl_zero_syms hwf hcb.1.1 x hxm with ⟨a, _, hxget⟩
          rw [hs, List.flatMap_cons, nodeFlatten_sym hxget] at hnil; cases hnil
      rw [hs0, List.append_nil] at hsuff0; exact hsuff0.symm
    have hexpR_eq : expandRightEven st (List.replicate m [] ++ [[u]]) = nodeExpToLvl st 0 u := by
      rcases hR.2.1 with ⟨pref0, hpref0⟩
      have hfl := congrArg (fun l => l.flatMap (nodeFlatten st)) hpref0
      dsimp only at hfl
      rw [nodeExpToLvl_flatten st hwf 0 u hcb.1.1 (Nat.zero_le _), List.flatMap_append, hflat_R] at hfl
      have hnil : pref0.flatMap (nodeFlatten st) = [] := by
        have hlen := congrArg List.length hfl; simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hp0 : pref0 = [] := by
        cases hp : pref0 with
        | nil => rfl
        | cons x xt =>
          have hxm : x ∈ nodeExpToLvl st 0 u := by rw [hpref0, hp]; exact List.mem_append_left _ List.mem_cons_self
          rcases nodeExpToLvl_zero_syms hwf hcb.1.1 x hxm with ⟨a, _, hxget⟩
          rw [hp, List.flatMap_cons, nodeFlatten_sym hxget] at hnil; cases hnil
      rw [hp0, List.nil_append] at hpref0; exact hpref0.symm
    refine ⟨by simp; omega, hL.1, hR.1, hexpL_eq, hexpR_eq, hflat_L, hflat_R,
      fun x hx => nodeExpToLvl_zero_syms hwf hcb.1.1 x (by rw [← hexpL_eq]; exact hx)⟩
  · rw [if_neg hodd]
    have hlv_eq : lv = 2 * m + 2 := by omega
    have hblk := (hcb.1.2.2 (2 * m + 1) (by omega)).2.1 (by omega)
    have hrle := (hcb.1.2.2 (2 * m) (by omega)).1 (by omega)
    have hexp_self : nodeExpToLvl st (2 * m + 2) u = [u] := by
      rw [← hlv_eq]; exact nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)
    have hexp_odd : nodeExpToLvl st (2 * m + 1) u = blkChildren st u := by
      have h1 := isBlkStep_expandOne hblk
      rw [hexp_self] at h1 hblk
      rcases hblk.2.1 u List.mem_cons_self with ⟨ch, len, _, hget⟩
      simp [expandOne, blkChildren, hget] at h1 ⊢
      exact h1.symm
    have hch_le11 : (blkChildren st u).length ≤ 11 :=
      (hcb.2 (2 * m + 1) (by omega) (by omega) u (by rw [hexp_self]; exact List.mem_cons_self)).2
    rw [hexp_odd] at hrle
    have hprop_top : ProperRunList st (2 * m + 1) (blkChildren st u) := ⟨hrle.1, hrle.2.1⟩
    have hev_top : nodeExpToLvl st (2 * m) u = expandLeftEven st [blkChildren st u] := by
      simp only [expandLeftEven, expandLeftOdd, List.flatMap_nil, List.nil_append]; exact hrle.2.2.symm
    have hev_top_R : nodeExpToLvl st (2 * m) u = expandRightEven st [blkChildren st u] := by
      simp only [expandRightEven, expandRightOdd, List.flatMap_nil, List.append_nil]; exact hrle.2.2.symm
    have hLinv_top : LeftBucketsInv st B (some u) (2 * m + 1) [blkChildren st u] :=
      ⟨hprop_top.1, hch_le11, by simpa [expandLeftOdd] using hprop_top, trivial,
       fun _ => ⟨u, rfl, hcb, by omega, [], by rw [show 2 * m + 1 - 1 = 2 * m by omega, hev_top, List.append_nil]⟩⟩
    have hRinv_top : RightBucketsInv st B (some u) (2 * m + 1) [blkChildren st u] :=
      ⟨hprop_top.1, hch_le11, by simpa [expandRightOdd] using hprop_top, trivial,
       fun _ => ⟨u, rfl, hcb, by omega, [], by rw [show 2 * m + 1 - 1 = 2 * m by omega, hev_top_R, List.nil_append]⟩⟩
    have hL := leftBucketsInv_prepend_nils hwf hcb m [blkChildren st u] (by omega) hLinv_top ⟨[], by rw [hev_top, List.append_nil]⟩
    have hR := rightBucketsInv_prepend_nils hwf hcb m [blkChildren st u] (by omega) hRinv_top ⟨[], by rw [hev_top_R, List.nil_append]⟩
    have hflat_top : (expandLeftEven st [blkChildren st u]).flatMap (nodeFlatten st) = nodeFlatten st u := by
      rw [← hev_top]; exact nodeExpToLvl_flatten st hwf (2 * m) u hcb.1.1 (by omega)
    have hflat_top_R : (expandRightEven st [blkChildren st u]).flatMap (nodeFlatten st) = nodeFlatten st u := by
      rw [← hev_top_R]; exact nodeExpToLvl_flatten st hwf (2 * m) u hcb.1.1 (by omega)
    have hflat_L : (expandLeftEven st (List.replicate m [] ++ [blkChildren st u])).flatMap (nodeFlatten st) = nodeFlatten st u :=
      hL.2.2.trans hflat_top
    have hflat_R : (expandRightEven st (List.replicate m [] ++ [blkChildren st u])).flatMap (nodeFlatten st) = nodeFlatten st u :=
      hR.2.2.trans hflat_top_R
    have hexpL_eq : expandLeftEven st (List.replicate m [] ++ [blkChildren st u]) = nodeExpToLvl st 0 u := by
      rcases hL.2.1 with ⟨suff0, hsuff0⟩
      have hfl := congrArg (fun l => l.flatMap (nodeFlatten st)) hsuff0
      dsimp only at hfl
      rw [nodeExpToLvl_flatten st hwf 0 u hcb.1.1 (Nat.zero_le _), List.flatMap_append, hflat_L] at hfl
      have hnil : suff0.flatMap (nodeFlatten st) = [] := by
        have hlen := congrArg List.length hfl; simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hs0 : suff0 = [] := by
        cases hs : suff0 with
        | nil => rfl
        | cons x xt =>
          have hxm : x ∈ nodeExpToLvl st 0 u := by rw [hsuff0, hs]; exact List.mem_append_right _ List.mem_cons_self
          rcases nodeExpToLvl_zero_syms hwf hcb.1.1 x hxm with ⟨a, _, hxget⟩
          rw [hs, List.flatMap_cons, nodeFlatten_sym hxget] at hnil; cases hnil
      rw [hs0, List.append_nil] at hsuff0; exact hsuff0.symm
    have hexpR_eq : expandRightEven st (List.replicate m [] ++ [blkChildren st u]) = nodeExpToLvl st 0 u := by
      rcases hR.2.1 with ⟨pref0, hpref0⟩
      have hfl := congrArg (fun l => l.flatMap (nodeFlatten st)) hpref0
      dsimp only at hfl
      rw [nodeExpToLvl_flatten st hwf 0 u hcb.1.1 (Nat.zero_le _), List.flatMap_append, hflat_R] at hfl
      have hnil : pref0.flatMap (nodeFlatten st) = [] := by
        have hlen := congrArg List.length hfl; simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hp0 : pref0 = [] := by
        cases hp : pref0 with
        | nil => rfl
        | cons x xt =>
          have hxm : x ∈ nodeExpToLvl st 0 u := by rw [hpref0, hp]; exact List.mem_append_left _ List.mem_cons_self
          rcases nodeExpToLvl_zero_syms hwf hcb.1.1 x hxm with ⟨a, _, hxget⟩
          rw [hp, List.flatMap_cons, nodeFlatten_sym hxget] at hnil; cases hnil
      rw [hp0, List.nil_append] at hpref0; exact hpref0.symm
    refine ⟨by simp; omega, hL.1, hR.1, hexpL_eq, hexpR_eq, hflat_L, hflat_R,
      fun x hx => nodeExpToLvl_zero_syms hwf hcb.1.1 x (by rw [← hexpL_eq]; exact hx)⟩

/-! ### Top-Down Prefix & Suffix Bucket Splitting (`splitLeftRoot` & `splitRightRoot`) -/

def findChildAtOffset (st : DetLCStore) : List Nat → Nat → List Nat × Nat × List Nat × Nat
  | [], k => ([], 0, [], k)
  | x :: xs, k =>
    let lx := nodeLen st x
    if k < lx then ([], x, xs, k)
    else
      let (pref, c, suff, k') := findChildAtOffset st xs (k - lx)
      (x :: pref, c, suff, k')

theorem findChildAtOffset_spec (st : DetLCStore) (hwf : StoreWF st) :
    ∀ (ch : List Nat) (k : Nat),
      (∀ x ∈ ch, x < st.length) →
      k < (ch.flatMap (nodeFlatten st)).length →
      let res := findChildAtOffset st ch k
      ch = res.1 ++ [res.2.1] ++ res.2.2.1 ∧
      k = (res.1.flatMap (nodeFlatten st)).length + res.2.2.2 ∧
      res.2.2.2 < nodeLen st res.2.1 := by
  intro ch
  induction ch with
  | nil => intro k _ hk; simp at hk
  | cons x xs ih =>
    intro k hmem hk
    have hxlt := hmem x List.mem_cons_self
    have hxlen := nodeLen_eq_flatten_length st hwf x hxlt
    unfold findChildAtOffset
    by_cases hlt : k < nodeLen st x
    · rw [if_pos hlt]; exact ⟨rfl, by simp, hlt⟩
    · rw [if_neg hlt]
      simp only [List.flatMap_cons, List.length_append] at hk
      have hsub := ih (k - nodeLen st x) (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) (by omega)
      rcases hc : findChildAtOffset st xs (k - nodeLen st x) with ⟨pref, c, suff, k'⟩
      rw [hc] at hsub; dsimp only at hsub ⊢
      refine ⟨by simp [hsub.1], ?_, hsub.2.2⟩
      simp only [List.flatMap_cons, List.length_append]
      omega

theorem replicate_flatMap_take (w : List Nat) (cnt q rem : Nat) (hq : q < cnt) (hrem : rem < w.length) :
    ((List.replicate cnt w).flatten).take (q * w.length + rem) =
      (List.replicate q w).flatten ++ w.take rem := by
  induction q generalizing cnt with
  | zero =>
    cases cnt with
    | zero => omega
    | succ c' =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.flatten_nil, List.nil_append,
        List.replicate_succ, List.flatten_cons]
      rw [List.take_append_of_le_length (by omega)]
  | succ m ih =>
    cases cnt with
    | zero => omega
    | succ c' =>
      simp only [List.replicate_succ, List.flatten_cons, Nat.succ_mul]
      rw [show m * w.length + w.length + rem = w.length + (m * w.length + rem) by omega,
          List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
          ih c' (by omega), List.append_assoc]

theorem replicate_flatMap_drop (w : List Nat) (cnt q rem : Nat) (hq : q < cnt) (hrem : rem < w.length) :
    ((List.replicate cnt w).flatten).drop (q * w.length + rem) =
      w.drop rem ++ (List.replicate (cnt - q - 1) w).flatten := by
  induction q generalizing cnt with
  | zero =>
    cases cnt with
    | zero => omega
    | succ c' =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_succ, List.flatten_cons]
      rw [List.drop_append_of_le_length (by omega), show c' + 1 - 0 - 1 = c' by omega]
  | succ m ih =>
    cases cnt with
    | zero => omega
    | succ c' =>
      simp only [List.replicate_succ, List.flatten_cons, Nat.succ_mul]
      rw [show m * w.length + w.length + rem = w.length + (m * w.length + rem) by omega,
          list_drop_append_add, ih c' (by omega), show c' + 1 - (m + 1) - 1 = c' - m - 1 by omega]

/-- Top-down prefix splitting through an even-level `.blk (2 * j)` node, accumulating `higher`. -/
def splitLeftBlkDown (st : DetLCStore) :
    Nat → Nat → Nat → List (List Nat) → DetLCStore × List (List Nat) × Nat
  | 0, _, _, higher => (st, higher, 1)
  | j' + 1, blk, k, higher =>
    let ch := blkChildren st blk
    let (prefRuns, childRun, _, k') := findChildAtOffset st ch k
    if k' == 0 then
      (st, List.replicate j' [] ++ (prefRuns :: higher), ch.length + 1)
    else
      match st[childRun]? with
      | some (.run lvl c _ _) =>
        let clen := nodeLen st c
        let q := k' / clen
        let rem := k' % clen
        let (st1, b_here, w_int) :=
          if q == 0 then (st, prefRuns, 1)
          else
            let (st1, rL, wi) := intern st (.run lvl c q (q * clen))
            (st1, prefRuns ++ [rL], wi + 1)
        if rem == 0 then
          (st1, List.replicate j' [] ++ (b_here :: higher), ch.length + w_int + 1)
        else
          let (st2, resL, w_sub) := splitLeftBlkDown st1 j' c rem (b_here :: higher)
          (st2, resL, ch.length + w_int + w_sub + 1)
      | _ => (st, List.replicate j' [] ++ (prefRuns :: higher), ch.length + 1)

theorem splitLeftBlkDown_spec (B u : Nat) :
    ∀ (j : Nat) (st : DetLCStore) (blk k : Nat) (higher : List (List Nat)),
      StoreWF st → StoreInterned st →
      CanonRootBounded st B u →
      1 ≤ j → 2 * j ≤ nodeLvl st u →
      LeftBucketsInv st B (some u) (2 * j + 1) higher →
      (∃ suff_u, nodeExpToLvl st (2 * j) u = expandLeftEven st higher ++ [blk] ++ suff_u) →
      0 < k → k < nodeLen st blk →
      let res := splitLeftBlkDown st j blk k higher
      StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
      res.1.length ≤ st.length + j ∧
      res.2.1.length = j + higher.length ∧
      LeftBucketsInv res.1 B (some u) 1 res.2.1 ∧
      (∃ suff0, nodeExpToLvl res.1 0 u = expandLeftEven res.1 res.2.1 ++ suff0) ∧
      (expandLeftEven res.1 res.2.1).flatMap (nodeFlatten res.1) =
        (expandLeftEven st higher).flatMap (nodeFlatten st) ++ (nodeFlatten st blk).take k ∧
      res.2.2 ≤ j * (res.1.length + 16) := by
  intro j
  induction j with
  | zero => intro _ _ _ _ _ _ _ hj; exact False.elim (by omega)
  | succ j' ih =>
    intro st blk k higher hwf hint hcb _ hlv hLinv hsuff hk0 hkl
    rcases hsuff with ⟨suff_u, hsuff_u⟩
    have h2j : 2 * (j' + 1) = 2 * j' + 2 := by omega
    rw [h2j] at hsuff_u
    have hblk_step := (hcb.1.2.2 (2 * j' + 1) (by omega)).2.1 (by omega)
    have hrle_step := (hcb.1.2.2 (2 * j') (by omega)).1 (by omega)
    have hblk_mem : blk ∈ nodeExpToLvl st (2 * j' + 2) u := by
      rw [hsuff_u]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    rcases hblk_step.2.1 blk hblk_mem with ⟨ch, blen, hblk_lt, hblk_get⟩
    have hch_eq : blkChildren st blk = ch := by unfold blkChildren; rw [hblk_get]
    have hch_le11 : ch.length ≤ 11 := by
      rw [← hch_eq]; exact (hcb.2 (2 * j' + 1) (by omega) (by omega) blk hblk_mem).2
    have hblk_flat : nodeFlatten st blk = ch.flatMap (nodeFlatten st) := nodeFlatten_blk hwf hblk_lt hblk_get
    have hblk_len_eq : nodeLen st blk = (ch.flatMap (nodeFlatten st)).length := by
      rw [nodeLen_eq_flatten_length st hwf blk hblk_lt, hblk_flat]
    have hodd_u : nodeExpToLvl st (2 * j' + 1) u =
        (expandLeftEven st higher).flatMap (blkChildren st) ++ ch ++ suff_u.flatMap (blkChildren st) := by
      have h1 := isBlkStep_expandOne hblk_step
      have h2 : ∀ l : List Nat, (∀ b ∈ l, ∃ c0 l0, b < st.length ∧ st[b]? = some (.blk (2 * j' + 2) c0 l0)) →
          l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
        flatMap_congr fun b hb => by rcases hl b hb with ⟨c0, l0, _, hget⟩; simp [expandOne, blkChildren, hget]
      rw [← h1, h2 _ hblk_step.2.1, hsuff_u, List.flatMap_append, List.flatMap_append,
          List.flatMap_singleton, hch_eq]
    have hch_val : ValidRunList st (2 * j' + 1) ch := fun x hx =>
      hrle_step.1 x (by rw [hodd_u]; exact List.mem_append_left _ (List.mem_append_right _ hx))
    have hch_lt : ∀ x ∈ ch, x < st.length := fun x hx => by
      rcases hch_val x hx with ⟨_, _, _, h, _, _⟩; exact h
    have hfind := findChildAtOffset_spec st hwf ch k hch_lt (by omega)
    unfold splitLeftBlkDown; dsimp only
    rw [hch_eq]
    rcases hfc : findChildAtOffset st ch k with ⟨prefRuns, childRun, suffRuns, k'⟩
    rw [hfc] at hfind; dsimp only at hfind ⊢
    rcases hfind with ⟨hch_split, hk_eq, hk'_lt⟩
    have hpref_len_lt : prefRuns.length < ch.length := by
      rw [hch_split]; simp
    have hhigher_flat : ((expandLeftEven st higher).flatMap (blkChildren st)).flatMap (nodeFlatten st) =
        (expandLeftEven st higher).flatMap (nodeFlatten st) := by
      rw [flatMap_flatMap]
      apply flatMap_congr; intro b hb
      have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) u := by
        rw [hsuff_u]; exact List.mem_append_left _ (List.mem_append_left _ hb)
      rcases hblk_step.2.1 b hbm with ⟨c0, l0, hlt, hget⟩
      have hbc : blkChildren st b = expandOne st b := by simp [blkChildren, expandOne, hget]
      rw [hbc]; exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
    have hrun_flat_eq : ∀ l : List Nat, ValidRunList st (2 * j' + 1) l →
        (l.flatMap (expandOne st)).flatMap (nodeFlatten st) = l.flatMap (nodeFlatten st) := by
      intro l hl
      rw [flatMap_flatMap]
      apply flatMap_congr; intro x hx
      rcases hl x hx with ⟨_, _, _, hlt, hget, _⟩
      exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
    by_cases hk'0 : k' = 0
    · rw [if_pos (nat_beq_true hk'0)]; dsimp only
      have hprop_pref : ProperRunList st (2 * j' + 1) (expandLeftOdd st (prefRuns :: higher)) := by
        have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) u) := ⟨hrle_step.1, hrle_step.2.1⟩
        rw [hodd_u, hch_split] at hp
        have hre : (expandLeftEven st higher).flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
            suff_u.flatMap (blkChildren st) =
            ((expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns) ++
            ([childRun] ++ suffRuns ++ suff_u.flatMap (blkChildren st)) := by simp [List.append_assoc]
        rw [hre] at hp
        exact properRunList_prefix hp
      have hev_pref : nodeExpToLvl st (2 * j') u =
          expandLeftEven st (prefRuns :: higher) ++
          (([childRun] ++ suffRuns ++ suff_u.flatMap (blkChildren st)).flatMap (expandOne st)) := by
        rw [← hrle_step.2.2, hodd_u, hch_split]
        have hre : (expandLeftEven st higher).flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
            suff_u.flatMap (blkChildren st) =
            expandLeftOdd st (prefRuns :: higher) ++ ([childRun] ++ suffRuns ++ suff_u.flatMap (blkChildren st)) := by
          simp [expandLeftOdd, expandLeftEven, List.append_assoc]
        rw [hre, List.flatMap_append]; rfl
      have hLinv_here : LeftBucketsInv st B (some u) (2 * j' + 1) (prefRuns :: higher) :=
        ⟨fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx)),
         by omega, hprop_pref, hLinv, fun _ => ⟨u, rfl, hcb, by omega, _, by simpa using hev_pref⟩⟩
      have hflat_here : (expandLeftEven st (prefRuns :: higher)).flatMap (nodeFlatten st) =
          (expandLeftEven st higher).flatMap (nodeFlatten st) ++ (nodeFlatten st blk).take k := by
        unfold expandLeftEven
        rw [hrun_flat_eq _ hprop_pref.1]
        simp only [expandLeftOdd, List.flatMap_append]
        rw [show ((expandLeftOdd st higher).flatMap (expandOne st)).flatMap (blkChildren st) =
                 (expandLeftEven st higher).flatMap (blkChildren st) from rfl, hhigher_flat]
        congr 1
        rw [hblk_flat, hch_split, List.flatMap_append, List.flatMap_append, hk_eq, hk'0, Nat.add_zero]
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hw_bd : ch.length + 1 ≤ (j' + 1) * (st.length + 16) := by
        have h1 : 1 * (st.length + 16) ≤ (j' + 1) * (st.length + 16) := Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h1; omega
      have hlen_l : (List.replicate j' ([] : List Nat) ++ (prefRuns :: higher)).length = j' + 1 + higher.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hprep := leftBucketsInv_prepend_nils hwf hcb j' (prefRuns :: higher) (by omega) hLinv_here ⟨_, hev_pref⟩
      refine ⟨hwf, hint, storeExtends_refl st, Nat.le_add_right _ _, hlen_l,
        hprep.1, hprep.2.1, hprep.2.2.trans hflat_here, hw_bd⟩
    · rw [if_neg (nat_beq_ne hk'0)]
      have hcr_mem : childRun ∈ ch := by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      rcases hch_val childRun hcr_mem with ⟨c, cnt, rlen, hcr_lt, hcr_get, hcnt1⟩
      rw [hcr_get]; dsimp only
      have hcr_wf := hwf childRun hcr_lt
      have hcr_get' : st[childRun]'hcr_lt = .run (2 * j' + 1) c cnt rlen :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hcr_lt]; exact hcr_get)
      rw [hcr_get'] at hcr_wf
      rcases hcr_wf with ⟨hc_lt, _, _, hc_lvl, hrlen_eq⟩
      have hclen_pos : 1 ≤ nodeLen st c := nodeLen_pos st hwf c (Nat.lt_trans hc_lt hcr_lt)
      have hcr_len : nodeLen st childRun = cnt * nodeLen st c := by
        unfold nodeLen; rw [hcr_get]; exact hrlen_eq
      let clen := nodeLen st c
      change nodeLen st childRun = cnt * clen at hcr_len
      let q := k' / clen
      let rem := k' % clen
      have hdiv : k' = q * clen + rem := by
        have := Nat.div_add_mod k' clen
        rw [Nat.mul_comm] at this; exact this.symm
      have hrem_lt : rem < clen := Nat.mod_lt k' hclen_pos
      have hq_lt : q < cnt := by
        by_cases h : q < cnt
        · exact h
        · have hge : cnt ≤ q := by omega
          have hm := Nat.mul_le_mul_right clen hge
          omega
      have hcr_flat : nodeFlatten st childRun = (List.replicate cnt (nodeFlatten st c)).flatten := by
        rw [nodeFlatten_run hwf hcr_lt hcr_get, repeatList_eq_replicate_flatten]
      have hc_flat_len : (nodeFlatten st c).length = clen :=
        (nodeLen_eq_flatten_length st hwf c (Nat.lt_trans hc_lt hcr_lt)).symm
      -- Build `(st1, b_here, w_int)` and prove its invariants!
      let pair1 :=
        if q == 0 then (st, prefRuns, 1)
        else
          let (st1, rL, wi) := intern st (.run (2 * j' + 1) c q (q * clen))
          (st1, prefRuns ++ [rL], wi + 1)
      have hp1_spec :
          StoreWF pair1.1 ∧ StoreInterned pair1.1 ∧ StoreExtends st pair1.1 ∧
          pair1.1.length ≤ st.length + 1 ∧
          pair1.2.1.length ≤ 11 ∧
          ValidRunList pair1.1 (2 * j' + 1) pair1.2.1 ∧
          ProperRunList pair1.1 (2 * j' + 1) (expandLeftOdd pair1.1 (pair1.2.1 :: higher)) ∧
          pair1.2.1.flatMap (expandOne pair1.1) = prefRuns.flatMap (expandOne st) ++ List.replicate q c ∧
          pair1.2.2 ≤ pair1.1.length + 2 := by
        unfold pair1
        by_cases hq0 : q = 0
        · rw [if_pos (nat_beq_true hq0)]; dsimp only
          have hprop : ProperRunList st (2 * j' + 1) (expandLeftOdd st (prefRuns :: higher)) := by
            have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) u) := ⟨hrle_step.1, hrle_step.2.1⟩
            rw [hodd_u, hch_split] at hp
            have hre : (expandLeftEven st higher).flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
                suff_u.flatMap (blkChildren st) =
                ((expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns) ++
                ([childRun] ++ suffRuns ++ suff_u.flatMap (blkChildren st)) := by simp [List.append_assoc]
            rw [hre] at hp; exact properRunList_prefix hp
          exact ⟨hwf, hint, storeExtends_refl st, by omega, by omega,
            fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx)),
            hprop, by simp [hq0], by omega⟩
        · rw [if_neg (nat_beq_ne hq0)]; dsimp only
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
          have hrL_wf : ValidNewNode st (.run (2 * j' + 1) c q (q * clen)) :=
            ⟨Nat.lt_trans hc_lt hcr_lt, hq1, by omega, hc_lvl, rfl⟩
          have hi1 := intern_spec st (.run (2 * j' + 1) c q (q * clen)) hwf hint hrL_wf
          rcases hci : intern st (.run (2 * j' + 1) c q (q * clen)) with ⟨st1, rL, wi⟩
          rw [hci] at hi1; dsimp only at hi1 ⊢
          rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrL_lt, hrL_get, hwi⟩
          have hLinv1 := leftBucketsInv_extends hwf hext1 (by omega) hLinv
          have hval_pref1 : ValidRunList st1 (2 * j' + 1) prefRuns :=
            validRunList_extends hext1 (fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx)))
          have hval_bh : ValidRunList st1 (2 * j' + 1) (prefRuns ++ [rL]) := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hval_pref1 x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨c, q, q * clen, hrL_lt, hrL_get, hq1⟩
          have hprop_cr : ProperRunList st1 (2 * j' + 1) (((expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns) ++ [childRun]) := by
            have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) u) := ⟨hrle_step.1, hrle_step.2.1⟩
            rw [hodd_u, hch_split] at hp
            have hre : (expandLeftEven st higher).flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
                suff_u.flatMap (blkChildren st) =
                (((expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns) ++ [childRun]) ++
                (suffRuns ++ suff_u.flatMap (blkChildren st)) := by simp [List.append_assoc]
            rw [hre] at hp
            exact properRunList_extends hext1 (properRunList_prefix hp)
          have hodd_eq1 : expandLeftOdd st1 ((prefRuns ++ [rL]) :: higher) =
              ((expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns) ++ [rL] := by
            change (expandLeftEven st1 higher).flatMap (blkChildren st1) ++ (prefRuns ++ [rL]) = _
            rw [expandLeftEven_extends hwf hext1 (by omega) hLinv]
            have hbc : (expandLeftEven st higher).flatMap (blkChildren st1) =
                (expandLeftEven st higher).flatMap (blkChildren st) :=
              flatMap_congr fun b hb => by
                have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) u := by
                  rw [hsuff_u]; exact List.mem_append_left _ (List.mem_append_left _ hb)
                rcases hblk_step.2.1 b hbm with ⟨_, _, hblt, _⟩
                exact storeExtends_blkChildren hext1 hblt
            rw [hbc, List.append_assoc]
          have hrc_eq : runChild st1 rL = runChild st1 childRun := by
            unfold runChild; rw [hrL_get, storeExtends_getElem? hext1 hcr_lt, hcr_get]
          have hprop_bh : ProperRunList st1 (2 * j' + 1) (expandLeftOdd st1 ((prefRuns ++ [rL]) :: higher)) := by
            rw [hodd_eq1]; exact properRunList_replace_last_same_child hprop_cr ⟨c, q, q * clen, hrL_lt, hrL_get, hq1⟩ hrc_eq
          have hexp_bh : (prefRuns ++ [rL]).flatMap (expandOne st1) = prefRuns.flatMap (expandOne st) ++ List.replicate q c := by
            rw [List.flatMap_append, List.flatMap_singleton]
            have hpe : prefRuns.flatMap (expandOne st1) = prefRuns.flatMap (expandOne st) :=
              flatMap_congr fun x hx => by
                have hxlt := hch_lt x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx))
                unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
            rw [hpe]; simp [expandOne, hrL_get]
          have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
          exact ⟨hwf1, hint1, hext1, hlen1, by simp; omega, hval_bh, hprop_bh, hexp_bh, by omega⟩
      rcases hpair : pair1 with ⟨st1, b_here, w_int⟩
      rw [hpair] at hp1_spec; dsimp only at hp1_spec
      rcases hp1_spec with ⟨hwf1, hint1, hext1, hlen1, hbh_le11, hbh_val, hbh_prop, hbh_exp, hw1_bd⟩
      have hcb1 := canonRootBounded_extends hwf hext1 hcb
      have hLinv1 := leftBucketsInv_extends hwf hext1 (by omega) hLinv
      have hev_higher_eq : expandLeftEven st1 higher = expandLeftEven st higher :=
        expandLeftEven_extends hwf hext1 (by omega) hLinv
      have hodd_higher_eq : (expandLeftEven st1 higher).flatMap (blkChildren st1) =
          (expandLeftEven st higher).flatMap (blkChildren st) := by
        rw [hev_higher_eq]
        exact flatMap_congr fun b hb => by
          have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) u := by
            rw [hsuff_u]; exact List.mem_append_left _ (List.mem_append_left _ hb)
          rcases hblk_step.2.1 b hbm with ⟨_, _, hblt, _⟩
          exact storeExtends_blkChildren hext1 hblt
      have hodd_higher_exp : ((expandLeftEven st higher).flatMap (blkChildren st)).flatMap (expandOne st1) =
          ((expandLeftEven st higher).flatMap (blkChildren st)).flatMap (expandOne st) :=
        flatMap_congr fun x hx => by
          have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) u := by
            rw [hodd_u]; exact List.mem_append_left _ (List.mem_append_left _ hx)
          rcases hrle_step.1 x hxm with ⟨_, _, _, hxlt, _, _⟩
          unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
      have hcr_exp : expandOne st childRun = List.replicate q c ++ [c] ++ List.replicate (cnt - q - 1) c := by
        simp only [expandOne, hcr_get]
        rw [← List.replicate_one (a := c), ← list_replicate_add, ← list_replicate_add]
        congr 1; omega
      have hev_u1 : nodeExpToLvl st1 (2 * j') u =
          expandLeftEven st1 (b_here :: higher) ++ [c] ++
          (List.replicate (cnt - q - 1) c ++ (suffRuns ++ suff_u.flatMap (blkChildren st)).flatMap (expandOne st)) := by
        rw [nodeExpToLvl_extends hwf hext1 (2 * j') hcb.1.1, ← hrle_step.2.2, hodd_u, hch_split]
        have hre : (expandLeftEven st higher).flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
            suff_u.flatMap (blkChildren st) =
            (expandLeftEven st higher).flatMap (blkChildren st) ++ prefRuns ++ [childRun] ++
            (suffRuns ++ suff_u.flatMap (blkChildren st)) := by simp [List.append_assoc]
        rw [hre, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hcr_exp]
        change _ = (((expandLeftEven st1 higher).flatMap (blkChildren st1) ++ b_here).flatMap (expandOne st1) ++ [c]) ++ _
        rw [hodd_higher_eq, List.flatMap_append (xs := (expandLeftEven st higher).flatMap (blkChildren st)) (ys := b_here),
            hodd_higher_exp, hbh_exp]
        simp only [List.append_assoc]
      have hLinv_here : LeftBucketsInv st1 B (some u) (2 * j' + 1) (b_here :: higher) :=
        ⟨hbh_val, hbh_le11, hbh_prop, hLinv1,
         fun _ => ⟨u, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega, _, by simpa [List.append_assoc] using hev_u1⟩⟩
      have hflat_here : (expandLeftEven st1 (b_here :: higher)).flatMap (nodeFlatten st1) =
          (expandLeftEven st higher).flatMap (nodeFlatten st) ++
          prefRuns.flatMap (nodeFlatten st) ++ (List.replicate q (nodeFlatten st c)).flatten := by
        change (((expandLeftEven st1 higher).flatMap (blkChildren st1) ++ b_here).flatMap (expandOne st1)).flatMap (nodeFlatten st1) = _
        rw [List.flatMap_append, hodd_higher_eq, hodd_higher_exp, hbh_exp,
            List.flatMap_append, List.flatMap_append]
        have h1 : (((expandLeftEven st higher).flatMap (blkChildren st)).flatMap (expandOne st)).flatMap (nodeFlatten st1) =
                  (expandLeftEven st higher).flatMap (nodeFlatten st) := by
          rw [← hhigher_flat, ← hrun_flat_eq _ (fun x hx => hrle_step.1 x (by rw [hodd_u]; exact List.mem_append_left _ (List.mem_append_left _ hx)))]
          apply flatMap_congr; intro y hy
          rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
          have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) u := by rw [hodd_u]; exact List.mem_append_left _ (List.mem_append_left _ hx)
          rcases hrle_step.1 x hxm with ⟨xc, _, _, hxlt, hxget, _⟩
          have hxget' : st[x]'hxlt = .run (2 * j' + 1) xc _ _ :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hxlt]; exact hxget)
          have hwf_x := hwf x hxlt; rw [hxget'] at hwf_x
          unfold expandOne at hyx; rw [hxget] at hyx; rw [List.eq_of_mem_replicate hyx]
          exact nodeFlatten_extends hwf hext1 (Nat.lt_trans hwf_x.1 hxlt)
        have h2 : (prefRuns.flatMap (expandOne st)).flatMap (nodeFlatten st1) = prefRuns.flatMap (nodeFlatten st) := by
          rw [← hrun_flat_eq prefRuns (fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx)))]
          apply flatMap_congr; intro y hy
          rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
          rcases hch_val x (by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_left _ hx)) with ⟨xc, _, _, hxlt, hxget, _⟩
          have hxget' : st[x]'hxlt = .run (2 * j' + 1) xc _ _ :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hxlt]; exact hxget)
          have hwf_x := hwf x hxlt; rw [hxget'] at hwf_x
          unfold expandOne at hyx; rw [hxget] at hyx; rw [List.eq_of_mem_replicate hyx]
          exact nodeFlatten_extends hwf hext1 (Nat.lt_trans hwf_x.1 hxlt)
        have h3 : (List.replicate q c).flatMap (nodeFlatten st1) = (List.replicate q (nodeFlatten st c)).flatten := by
          rw [← map_flatten_eq_flatMap, List.map_replicate,
              nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hcr_lt)]
        rw [h1, h2, h3]
        simp only [List.append_assoc]
      have htake_blk : (nodeFlatten st blk).take k =
          prefRuns.flatMap (nodeFlatten st) ++ (List.replicate q (nodeFlatten st c)).flatten ++
          (nodeFlatten st c).take rem := by
        rw [hblk_flat, hch_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
            hk_eq, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        rw [List.take_append_of_le_length (by rw [← nodeLen_eq_flatten_length st hwf childRun hcr_lt]; omega)]
        rw [hcr_flat, hdiv, ← hc_flat_len, replicate_flatMap_take _ cnt q rem hq_lt (by omega)]
        simp only [List.append_assoc]
      have hrew : (if q == 0 then (st, prefRuns, 1)
                   else let (st1, rL, wi) := intern st (.run (2 * j' + 1) c q (q * clen)); (st1, prefRuns ++ [rL], wi + 1)) =
                  (st1, b_here, w_int) := hpair
      have hcl_eq : nodeLen st c = clen := rfl
      have hq_eq : k' / clen = q := rfl
      have hrem_eq : k' % clen = rem := rfl
      rw [hcl_eq, hq_eq, hrem_eq, hrew]; dsimp only
      by_cases hrem0 : rem = 0
      · rw [if_pos (nat_beq_true hrem0)]; dsimp only
        have hw_bd : ch.length + w_int + 1 ≤ (j' + 1) * (st1.length + 16) := by
          have h1 : 1 * (st1.length + 16) ≤ (j' + 1) * (st1.length + 16) := Nat.mul_le_mul_right _ (by omega)
          simp only [Nat.one_mul] at h1; omega
        have hst1_bd : st1.length ≤ st.length + (j' + 1) := by omega
        have hlen_l : (List.replicate j' ([] : List Nat) ++ (b_here :: higher)).length = j' + 1 + higher.length := by
          simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        have hprep := leftBucketsInv_prepend_nils hwf1 hcb1 j' (b_here :: higher)
          (by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega) hLinv_here ⟨_, by simpa [List.append_assoc] using hev_u1⟩
        have hflat_fin : (expandLeftEven st1 (List.replicate j' [] ++ (b_here :: higher))).flatMap (nodeFlatten st1) =
            (expandLeftEven st higher).flatMap (nodeFlatten st) ++ (nodeFlatten st blk).take k := by
          rw [hprep.2.2, hflat_here, htake_blk, hrem0, List.take_zero, List.append_nil, List.append_assoc]
        refine ⟨hwf1, hint1, hext1, hst1_bd, hlen_l, hprep.1, hprep.2.1, hflat_fin, hw_bd⟩
      · rw [if_neg (nat_beq_ne hrem0)]; dsimp only
        have hj'_pos : 1 ≤ j' := by
          by_cases hj0 : j' = 0
          · subst hj0
            have hcl0 : nodeLvl st c = 0 := by omega
            have hnd := hwf c (Nat.lt_trans hc_lt hcr_lt)
            unfold nodeLvl at hcl0; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hcr_lt)] at hcl0
            cases hcg : st[c]'(Nat.lt_trans hc_lt hcr_lt) with
            | sym a =>
              have hcl1 : clen = 1 := by
                unfold clen nodeLen; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hcr_lt), hcg]; rfl
              have : rem = 0 := by unfold rem; rw [hcl1]; exact Nat.mod_one k'
              exact False.elim (hrem0 this)
            | run _ _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
            | blk _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
          · omega
        have hsub := ih st1 c rem (b_here :: higher) hwf1 hint1 hcb1 hj'_pos
          (by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega) hLinv_here ⟨_, hev_u1⟩
          (by omega) (by rw [storeExtends_nodeLen hext1 (Nat.lt_trans hc_lt hcr_lt)]; exact hrem_lt)
        rcases hcs : splitLeftBlkDown st1 j' c rem (b_here :: higher) with ⟨st2, resL, w_sub⟩
        rw [hcs] at hsub; dsimp only at hsub ⊢
        rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hLlen2, hLinv2, hsuff2, hflat2, hw2⟩
        have hflat_fin : (expandLeftEven st2 resL).flatMap (nodeFlatten st2) =
            (expandLeftEven st higher).flatMap (nodeFlatten st) ++ (nodeFlatten st blk).take k := by
          rw [hflat2, hflat_here, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hcr_lt), htake_blk]
          simp only [List.append_assoc]
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hw_bd : ch.length + w_int + w_sub + 1 ≤ (j' + 1) * (st2.length + 16) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by omega, by simp at hLlen2 ⊢; omega,
          hLinv2, hsuff2, hflat_fin, hw_bd⟩

/-- Top-level prefix bucket split of a canonical root `u` at `0 < k < nodeLen st u`. -/
def splitLeftRoot (st : DetLCStore) (u k : Nat) : DetLCStore × List (List Nat) × Nat :=
  let lv := nodeLvl st u
  let m := (lv - 1) / 2
  if lv % 2 = 0 then
    splitLeftBlkDown st (m + 1) u k []
  else
    match st[u]? with
    | some (.run lvl c _ _) =>
      let clen := nodeLen st c
      let q := k / clen
      let rem := k % clen
      let (st1, b_here, w_int) :=
        if q == 0 then (st, [], 1)
        else
          let (st1, rL, wi) := intern st (.run lvl c q (q * clen))
          (st1, [rL], wi + 1)
      if rem == 0 then
        (st1, List.replicate m [] ++ [b_here], w_int + 1)
      else
        let (st2, resL, w_sub) := splitLeftBlkDown st1 m c rem [b_here]
        (st2, resL, w_int + w_sub + 1)
    | _ => (st, [], 1)

theorem splitLeftRoot_spec (st : DetLCStore) (B u k : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hcb : CanonRootBounded st B u) (hk0 : 0 < k) (hkl : k < nodeLen st u) :
    let res := splitLeftRoot st u k
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + (natLog2 (nodeLen st u) + 1) ∧
    res.2.1.length ≤ natLog2 (nodeLen st u) + 1 ∧
    LeftBucketsInv res.1 B (some u) 1 res.2.1 ∧
    (expandLeftEven res.1 res.2.1).flatMap (nodeFlatten res.1) = (nodeFlatten st u).take k ∧
    (∀ x ∈ expandLeftEven res.1 res.2.1, ∃ a, x < res.1.length ∧ res.1[x]? = some (.sym a)) ∧
    res.2.2 ≤ (natLog2 (nodeLen st u) + 1) * (res.1.length + 16) := by
  have hht := theorem_canonRoot_height_bound hwf hcb.1
  have hlv1 := hcb.1.2.1
  let lv := nodeLvl st u
  let m := (lv - 1) / 2
  have hm_le : m ≤ natLog2 (nodeLen st u) := by omega
  unfold splitLeftRoot
  by_cases hev : lv % 2 = 0
  · rw [if_pos hev]
    have hlv_eq : lv = 2 * (m + 1) := by omega
    have hsub := splitLeftBlkDown_spec B u (m + 1) st u k [] hwf hint hcb (by omega) (by omega)
      trivial ⟨[], by rw [← hlv_eq, nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)]; rfl⟩ hk0 hkl
    rcases hc : splitLeftBlkDown st (m + 1) u k [] with ⟨st', L', w⟩
    rw [hc] at hsub; dsimp only at hsub ⊢
    rcases hsub with ⟨hwf', hint', hext', hlen', hLlen', hLinv', ⟨suff0, hsuff0⟩, hflat', hw'⟩
    have hsyms : ∀ x ∈ expandLeftEven st' L', ∃ a, x < st'.length ∧ st'[x]? = some (.sym a) := fun x hx =>
      nodeExpToLvl_zero_syms hwf' (Nat.lt_of_lt_of_le hcb.1.1 (storeExtends_length_le hext')) x
        (by rw [hsuff0]; exact List.mem_append_left _ hx)
    have hwm : (m + 1) * (st'.length + 16) ≤ (natLog2 (nodeLen st u) + 1) * (st'.length + 16) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨hwf', hint', hext', by omega, by simp at hLlen'; omega, hLinv',
      by simpa [expandLeftEven, expandLeftOdd] using hflat', hsyms, Nat.le_trans hw' hwm⟩
  · rw [if_neg hev]
    have hlv_eq : lv = 2 * m + 1 := by omega
    have hrle := (hcb.1.2.2 (2 * m) (by omega)).1 (by omega)
    have hexp_self : nodeExpToLvl st (2 * m + 1) u = [u] := by
      rw [← hlv_eq]; exact nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)
    rw [hexp_self] at hrle
    rcases hrle.1 u List.mem_cons_self with ⟨c, cnt, rlen, hu_lt, hu_get, hcnt1⟩
    rw [hu_get]; dsimp only
    have hu_wf := hwf u hu_lt
    have hu_get' : st[u]'hu_lt = .run (2 * m + 1) c cnt rlen :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hu_lt]; exact hu_get)
    rw [hu_get'] at hu_wf
    rcases hu_wf with ⟨hc_lt, _, _, hc_lvl, hrlen_eq⟩
    have hclen_pos : 1 ≤ nodeLen st c := nodeLen_pos st hwf c (Nat.lt_trans hc_lt hu_lt)
    have hu_len : nodeLen st u = cnt * nodeLen st c := by unfold nodeLen; rw [hu_get]; exact hrlen_eq
    let clen := nodeLen st c
    change nodeLen st u = cnt * clen at hu_len
    let q := k / clen
    let rem := k % clen
    have hdiv : k = q * clen + rem := by have := Nat.div_add_mod k clen; rw [Nat.mul_comm] at this; exact this.symm
    have hrem_lt : rem < clen := Nat.mod_lt k hclen_pos
    have hq_lt : q < cnt := by
      by_cases h : q < cnt
      · exact h
      · have := Nat.mul_le_mul_right clen (by omega : cnt ≤ q); omega
    have hu_flat : nodeFlatten st u = (List.replicate cnt (nodeFlatten st c)).flatten := by
      rw [nodeFlatten_run hwf hu_lt hu_get, repeatList_eq_replicate_flatten]
    have hc_flat_len : (nodeFlatten st c).length = clen :=
      (nodeLen_eq_flatten_length st hwf c (Nat.lt_trans hc_lt hu_lt)).symm
    let pair1 :=
      if q == 0 then (st, ([] : List Nat), 1)
      else
        let (st1, rL, wi) := intern st (.run (2 * m + 1) c q (q * clen))
        (st1, [rL], wi + 1)
    have hp1 : StoreWF pair1.1 ∧ StoreInterned pair1.1 ∧ StoreExtends st pair1.1 ∧
        pair1.1.length ≤ st.length + 1 ∧
        LeftBucketsInv pair1.1 B (some u) (2 * m + 1) [pair1.2.1] ∧
        nodeExpToLvl pair1.1 (2 * m) u = expandLeftEven pair1.1 [pair1.2.1] ++ [c] ++ List.replicate (cnt - q - 1) c ∧
        (expandLeftEven pair1.1 [pair1.2.1]).flatMap (nodeFlatten pair1.1) = (List.replicate q (nodeFlatten st c)).flatten ∧
        pair1.2.2 ≤ pair1.1.length + 2 := by
      unfold pair1
      have hexp_u : nodeExpToLvl st (2 * m) u = List.replicate q c ++ [c] ++ List.replicate (cnt - q - 1) c := by
        rw [← hrle.2.2]; simp only [List.flatMap_singleton, expandOne, hu_get]
        rw [← List.replicate_one (a := c), ← list_replicate_add, ← list_replicate_add]
        congr 1; omega
      by_cases hq0 : q = 0
      · rw [if_pos (nat_beq_true hq0)]; dsimp only
        have hprop : ProperRunList st (2 * m + 1) [] :=
          ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩
        have hLinv : LeftBucketsInv st B (some u) (2 * m + 1) [[]] :=
          ⟨hprop.1, by simp, by simpa [expandLeftOdd] using hprop, trivial,
           fun hne => False.elim (by simp [isAllEmpty] at hne)⟩
        exact ⟨hwf, hint, storeExtends_refl st, by omega, hLinv,
          by simpa [expandLeftEven, expandLeftOdd, hq0] using hexp_u,
          by simp [expandLeftEven, expandLeftOdd, hq0], by omega⟩
      · rw [if_neg (nat_beq_ne hq0)]; dsimp only
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hrL_wf : ValidNewNode st (.run (2 * m + 1) c q (q * clen)) :=
          ⟨Nat.lt_trans hc_lt hu_lt, hq1, by omega, hc_lvl, rfl⟩
        have hi1 := intern_spec st (.run (2 * m + 1) c q (q * clen)) hwf hint hrL_wf
        rcases hci : intern st (.run (2 * m + 1) c q (q * clen)) with ⟨st1, rL, wi⟩
        rw [hci] at hi1; dsimp only at hi1 ⊢
        rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrL_lt, hrL_get, hwi⟩
        have hcb1 := canonRootBounded_extends hwf hext1 hcb
        have hprop : ProperRunList st1 (2 * m + 1) [rL] :=
          ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨c, q, q * clen, hrL_lt, hrL_get, hq1⟩,
           fun _ hi => False.elim (by simp only [List.length_singleton] at hi; omega)⟩
        have hev_rL : expandLeftEven st1 [[rL]] = List.replicate q c := by
          simp [expandLeftEven, expandLeftOdd, expandOne, hrL_get]
        have hev_eq : nodeExpToLvl st1 (2 * m) u = expandLeftEven st1 [[rL]] ++ [c] ++ List.replicate (cnt - q - 1) c := by
          rw [nodeExpToLvl_extends hwf hext1 (2 * m) hu_lt, hexp_u, hev_rL]
        have hLinv : LeftBucketsInv st1 B (some u) (2 * m + 1) [[rL]] :=
          ⟨hprop.1, by simp, by simpa [expandLeftOdd] using hprop, trivial,
           fun _ => ⟨u, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hu_lt]; omega, _, by simpa [List.append_assoc] using hev_eq⟩⟩
        have hfl : (expandLeftEven st1 [[rL]]).flatMap (nodeFlatten st1) = (List.replicate q (nodeFlatten st c)).flatten := by
          rw [hev_rL, ← map_flatten_eq_flatMap, List.map_replicate, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hu_lt)]
        have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
        exact ⟨hwf1, hint1, hext1, hlen1, hLinv, hev_eq, hfl, by omega⟩
    rcases hpair : pair1 with ⟨st1, b_here, w_int⟩
    rw [hpair] at hp1; dsimp only at hp1
    rcases hp1 with ⟨hwf1, hint1, hext1, hlen1, hLinv1, hev1, hfl1, hw1⟩
    have hcb1 := canonRootBounded_extends hwf hext1 hcb
    have htake_u : (nodeFlatten st u).take k = (List.replicate q (nodeFlatten st c)).flatten ++ (nodeFlatten st c).take rem := by
      rw [hu_flat, hdiv, ← hc_flat_len, replicate_flatMap_take _ cnt q rem hq_lt (by omega)]
    have hrew : (if q == 0 then (st, ([] : List Nat), 1)
                 else let (st1, rL, wi) := intern st (.run (2 * m + 1) c q (q * clen)); (st1, [rL], wi + 1)) =
                (st1, b_here, w_int) := hpair
    have hcl_eq : nodeLen st c = clen := rfl
    have hq_eq : k / clen = q := rfl
    have hrem_eq : k % clen = rem := rfl
    rw [hcl_eq, hq_eq, hrem_eq, hrew]; dsimp only
    by_cases hrem0 : rem = 0
    · rw [if_pos (nat_beq_true hrem0)]; dsimp only
      have hprep := leftBucketsInv_prepend_nils hwf1 hcb1 m [b_here]
        (by rw [storeExtends_nodeLvl hext1 hu_lt]; omega) hLinv1 ⟨_, by simpa [List.append_assoc] using hev1⟩
      rcases hprep.2.1 with ⟨suff0, hsuff0⟩
      have hsyms : ∀ x ∈ expandLeftEven st1 (List.replicate m [] ++ [b_here]),
          ∃ a, x < st1.length ∧ st1[x]? = some (.sym a) := fun x hx =>
        nodeExpToLvl_zero_syms hwf1 (Nat.lt_of_lt_of_le hu_lt (storeExtends_length_le hext1)) x
          (by rw [hsuff0]; exact List.mem_append_left _ hx)
      have hflat_fin : (expandLeftEven st1 (List.replicate m [] ++ [b_here])).flatMap (nodeFlatten st1) =
          (nodeFlatten st u).take k := by
        rw [hprep.2.2, hfl1, htake_u, hrem0, List.take_zero, List.append_nil]
      have hw_bd : w_int + 1 ≤ (natLog2 (nodeLen st u) + 1) * (st1.length + 16) := by
        have h1 : 1 * (st1.length + 16) ≤ (natLog2 (nodeLen st u) + 1) * (st1.length + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h1; omega
      exact ⟨hwf1, hint1, hext1, by omega, by simp; omega, hprep.1, hflat_fin, hsyms, hw_bd⟩
    · rw [if_neg (nat_beq_ne hrem0)]; dsimp only
      have hm_pos : 1 ≤ m := by
        by_cases hm0 : m = 0
        · rw [hm0] at hlv_eq hc_lvl
          have hcl0 : nodeLvl st c = 0 := by omega
          have hnd := hwf c (Nat.lt_trans hc_lt hu_lt)
          unfold nodeLvl at hcl0; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hu_lt)] at hcl0
          cases hcg : st[c]'(Nat.lt_trans hc_lt hu_lt) with
          | sym a =>
            have hcl1 : clen = 1 := by
              unfold clen nodeLen; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hu_lt), hcg]; rfl
            have : rem = 0 := by unfold rem; rw [hcl1]; exact Nat.mod_one k
            exact False.elim (hrem0 this)
          | run _ _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
          | blk _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
        · omega
      have hsub := splitLeftBlkDown_spec B u m st1 c rem [b_here] hwf1 hint1 hcb1 hm_pos
        (by rw [storeExtends_nodeLvl hext1 hu_lt]; omega) hLinv1 ⟨_, hev1⟩
        (by omega) (by rw [storeExtends_nodeLen hext1 (Nat.lt_trans hc_lt hu_lt)]; exact hrem_lt)
      rcases hcs : splitLeftBlkDown st1 m c rem [b_here] with ⟨st2, resL, w_sub⟩
      rw [hcs] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hLlen2, hLinv2, ⟨suff0, hsuff0⟩, hflat2, hw2⟩
      have hsyms : ∀ x ∈ expandLeftEven st2 resL, ∃ a, x < st2.length ∧ st2[x]? = some (.sym a) := fun x hx =>
        nodeExpToLvl_zero_syms hwf2 (Nat.lt_of_lt_of_le hu_lt (storeExtends_length_le (storeExtends_trans hext1 hext2))) x
          (by rw [hsuff0]; exact List.mem_append_left _ hx)
      have hflat_fin : (expandLeftEven st2 resL).flatMap (nodeFlatten st2) = (nodeFlatten st u).take k := by
        rw [hflat2, hfl1, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hu_lt), htake_u]
      have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
      have hw_bd : w_int + w_sub + 1 ≤ (natLog2 (nodeLen st u) + 1) * (st2.length + 16) := by
        have h1 : (m + 1) * (st2.length + 16) ≤ (natLog2 (nodeLen st u) + 1) * (st2.length + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by omega, by simp at hLlen2; omega,
        hLinv2, hflat_fin, hsyms, hw_bd⟩

/-- Top-down suffix splitting (drop first `k` chars) through an even-level `.blk (2 * j)` node, accumulating `higher`. -/
def splitRightBlkDown (st : DetLCStore) :
    Nat → Nat → Nat → List (List Nat) → DetLCStore × List (List Nat) × Nat
  | 0, _, _, higher => (st, higher, 1)
  | j' + 1, blk, k, higher =>
    let ch := blkChildren st blk
    let (_, childRun, suffRuns, k') := findChildAtOffset st ch k
    if k' == 0 then
      (st, List.replicate j' [] ++ ((childRun :: suffRuns) :: higher), ch.length + 1)
    else
      match st[childRun]? with
      | some (.run lvl c cnt _) =>
        let clen := nodeLen st c
        let q := k' / clen
        let rem := k' % clen
        if rem == 0 then
          let keep := cnt - q
          let (st1, rR, wi) := intern st (.run lvl c keep (keep * clen))
          (st1, List.replicate j' [] ++ ((rR :: suffRuns) :: higher), ch.length + wi + 2)
        else
          let keep := cnt - q - 1
          let (st1, b_here, w_int) :=
            if keep == 0 then (st, suffRuns, 1)
            else
              let (st1, rR, wi) := intern st (.run lvl c keep (keep * clen))
              (st1, rR :: suffRuns, wi + 1)
          let (st2, resR, w_sub) := splitRightBlkDown st1 j' c rem (b_here :: higher)
          (st2, resR, ch.length + w_int + w_sub + 1)
      | _ => (st, List.replicate j' [] ++ (suffRuns :: higher), ch.length + 1)

theorem splitRightBlkDown_spec (B v : Nat) :
    ∀ (j : Nat) (st : DetLCStore) (blk k : Nat) (higher : List (List Nat)),
      StoreWF st → StoreInterned st →
      CanonRootBounded st B v →
      1 ≤ j → 2 * j ≤ nodeLvl st v →
      RightBucketsInv st B (some v) (2 * j + 1) higher →
      (∃ pref_v, nodeExpToLvl st (2 * j) v = pref_v ++ [blk] ++ expandRightEven st higher) →
      0 < k → k < nodeLen st blk →
      let res := splitRightBlkDown st j blk k higher
      StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
      res.1.length ≤ st.length + j ∧
      res.2.1.length = j + higher.length ∧
      RightBucketsInv res.1 B (some v) 1 res.2.1 ∧
      (∃ pref0, nodeExpToLvl res.1 0 v = pref0 ++ expandRightEven res.1 res.2.1) ∧
      (expandRightEven res.1 res.2.1).flatMap (nodeFlatten res.1) =
        (nodeFlatten st blk).drop k ++ (expandRightEven st higher).flatMap (nodeFlatten st) ∧
      res.2.2 ≤ j * (res.1.length + 16) := by
  intro j
  induction j with
  | zero => intro _ _ _ _ _ _ _ hj; exact False.elim (by omega)
  | succ j' ih =>
    intro st blk k higher hwf hint hcb _ hlv hRinv hpref hk0 hkl
    rcases hpref with ⟨pref_v, hpref_v⟩
    have h2j : 2 * (j' + 1) = 2 * j' + 2 := by omega
    rw [h2j] at hpref_v
    have hblk_step := (hcb.1.2.2 (2 * j' + 1) (by omega)).2.1 (by omega)
    have hrle_step := (hcb.1.2.2 (2 * j') (by omega)).1 (by omega)
    have hblk_mem : blk ∈ nodeExpToLvl st (2 * j' + 2) v := by
      rw [hpref_v]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    rcases hblk_step.2.1 blk hblk_mem with ⟨ch, blen, hblk_lt, hblk_get⟩
    have hch_eq : blkChildren st blk = ch := by unfold blkChildren; rw [hblk_get]
    have hch_le11 : ch.length ≤ 11 := by
      rw [← hch_eq]; exact (hcb.2 (2 * j' + 1) (by omega) (by omega) blk hblk_mem).2
    have hblk_flat : nodeFlatten st blk = ch.flatMap (nodeFlatten st) := nodeFlatten_blk hwf hblk_lt hblk_get
    have hblk_len_eq : nodeLen st blk = (ch.flatMap (nodeFlatten st)).length := by
      rw [nodeLen_eq_flatten_length st hwf blk hblk_lt, hblk_flat]
    have hodd_v : nodeExpToLvl st (2 * j' + 1) v =
        pref_v.flatMap (blkChildren st) ++ ch ++ (expandRightEven st higher).flatMap (blkChildren st) := by
      have h1 := isBlkStep_expandOne hblk_step
      have h2 : ∀ l : List Nat, (∀ b ∈ l, ∃ c0 l0, b < st.length ∧ st[b]? = some (.blk (2 * j' + 2) c0 l0)) →
          l.flatMap (expandOne st) = l.flatMap (blkChildren st) := fun l hl =>
        flatMap_congr fun b hb => by rcases hl b hb with ⟨c0, l0, _, hget⟩; simp [expandOne, blkChildren, hget]
      rw [← h1, h2 _ hblk_step.2.1, hpref_v, List.flatMap_append, List.flatMap_append,
          List.flatMap_singleton, hch_eq]
    have hch_val : ValidRunList st (2 * j' + 1) ch := fun x hx =>
      hrle_step.1 x (by rw [hodd_v]; exact List.mem_append_left _ (List.mem_append_right _ hx))
    have hch_lt : ∀ x ∈ ch, x < st.length := fun x hx => by
      rcases hch_val x hx with ⟨_, _, _, h, _, _⟩; exact h
    have hfind := findChildAtOffset_spec st hwf ch k hch_lt (by omega)
    unfold splitRightBlkDown; dsimp only
    rw [hch_eq]
    rcases hfc : findChildAtOffset st ch k with ⟨prefRuns, childRun, suffRuns, k'⟩
    rw [hfc] at hfind; dsimp only at hfind ⊢
    rcases hfind with ⟨hch_split, hk_eq, hk'_lt⟩
    have hsuff_len_lt : suffRuns.length < ch.length := by rw [hch_split]; simp; omega
    have hhigher_flat : ((expandRightEven st higher).flatMap (blkChildren st)).flatMap (nodeFlatten st) =
        (expandRightEven st higher).flatMap (nodeFlatten st) := by
      rw [flatMap_flatMap]
      apply flatMap_congr; intro b hb
      have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) v := by rw [hpref_v]; exact List.mem_append_right _ hb
      rcases hblk_step.2.1 b hbm with ⟨c0, l0, hlt, hget⟩
      have hbc : blkChildren st b = expandOne st b := by simp [blkChildren, expandOne, hget]
      rw [hbc]; exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
    have hrun_flat_eq : ∀ l : List Nat, ValidRunList st (2 * j' + 1) l →
        (l.flatMap (expandOne st)).flatMap (nodeFlatten st) = l.flatMap (nodeFlatten st) := by
      intro l hl
      rw [flatMap_flatMap]
      apply flatMap_congr; intro x hx
      rcases hl x hx with ⟨_, _, _, hlt, hget, _⟩
      exact expandOne_flatten_eq hwf hlt (by unfold nodeLvl; rw [hget]; simp [DetLCNode.lvl])
    by_cases hk'0 : k' = 0
    · rw [if_pos (nat_beq_true hk'0)]; dsimp only
      have hprop_suff : ProperRunList st (2 * j' + 1) (expandRightOdd st ((childRun :: suffRuns) :: higher)) := by
        have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) v) := ⟨hrle_step.1, hrle_step.2.1⟩
        rw [hodd_v, hch_split] at hp
        have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
            (expandRightEven st higher).flatMap (blkChildren st) =
            (pref_v.flatMap (blkChildren st) ++ prefRuns) ++
            ((childRun :: suffRuns) ++ (expandRightEven st higher).flatMap (blkChildren st)) := by
          simp [List.append_assoc]
        rw [hre] at hp; exact properRunList_suffix hp
      have hev_suff : nodeExpToLvl st (2 * j') v =
          (pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st) ++
          expandRightEven st ((childRun :: suffRuns) :: higher) := by
        rw [← hrle_step.2.2, hodd_v, hch_split]
        have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
            (expandRightEven st higher).flatMap (blkChildren st) =
            (pref_v.flatMap (blkChildren st) ++ prefRuns) ++ expandRightOdd st ((childRun :: suffRuns) :: higher) := by
          simp [expandRightOdd, expandRightEven, List.append_assoc]
        rw [hre, List.flatMap_append]; rfl
      have hval_here : ValidRunList st (2 * j' + 1) (childRun :: suffRuns) := by
        intro x hx
        apply hch_val x
        rw [hch_split]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        · exact List.mem_append_right _ hx'
      have hRinv_here : RightBucketsInv st B (some v) (2 * j' + 1) ((childRun :: suffRuns) :: higher) :=
        ⟨hval_here, by simp; omega, hprop_suff, hRinv, fun _ =>
          ⟨v, rfl, hcb, by omega, (pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st),
           by rw [show 2 * j' + 1 - 1 = 2 * j' by omega]; exact hev_suff⟩⟩
      have hflat_here : (expandRightEven st ((childRun :: suffRuns) :: higher)).flatMap (nodeFlatten st) =
          (nodeFlatten st blk).drop k ++ (expandRightEven st higher).flatMap (nodeFlatten st) := by
        unfold expandRightEven
        rw [hrun_flat_eq _ hprop_suff.1]
        simp only [expandRightOdd, List.flatMap_append]
        rw [show ((expandRightOdd st higher).flatMap (expandOne st)).flatMap (blkChildren st) =
                 (expandRightEven st higher).flatMap (blkChildren st) from rfl, hhigher_flat]
        congr 1
        rw [hblk_flat, hch_split, List.flatMap_append, List.flatMap_append, hk_eq, hk'0, Nat.add_zero]
        rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
        simp [List.flatMap_cons]
      have hw_bd : ch.length + 1 ≤ (j' + 1) * (st.length + 16) := by
        have h1 : 1 * (st.length + 16) ≤ (j' + 1) * (st.length + 16) := Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h1; omega
      have hlen_r : (List.replicate j' ([] : List Nat) ++ (childRun :: suffRuns) :: higher).length = j' + 1 + higher.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hprep := rightBucketsInv_prepend_nils hwf hcb j' ((childRun :: suffRuns) :: higher) (by omega) hRinv_here ⟨_, hev_suff⟩
      exact ⟨hwf, hint, storeExtends_refl st, Nat.le_add_right _ _, hlen_r,
        hprep.1, hprep.2.1, hprep.2.2.trans hflat_here, hw_bd⟩
    · rw [if_neg (nat_beq_ne hk'0)]
      have hcr_mem : childRun ∈ ch := by rw [hch_split]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      rcases hch_val childRun hcr_mem with ⟨c, cnt, rlen, hcr_lt, hcr_get, hcnt1⟩
      rw [hcr_get]; dsimp only
      have hcr_wf := hwf childRun hcr_lt
      have hcr_get' : st[childRun]'hcr_lt = .run (2 * j' + 1) c cnt rlen :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hcr_lt]; exact hcr_get)
      rw [hcr_get'] at hcr_wf
      rcases hcr_wf with ⟨hc_lt, _, _, hc_lvl, hrlen_eq⟩
      have hclen_pos : 1 ≤ nodeLen st c := nodeLen_pos st hwf c (Nat.lt_trans hc_lt hcr_lt)
      have hcr_len : nodeLen st childRun = cnt * nodeLen st c := by unfold nodeLen; rw [hcr_get]; exact hrlen_eq
      let clen := nodeLen st c
      change nodeLen st childRun = cnt * clen at hcr_len
      let q := k' / clen
      let rem := k' % clen
      have hdiv : k' = q * clen + rem := by have := Nat.div_add_mod k' clen; rw [Nat.mul_comm] at this; exact this.symm
      have hrem_lt : rem < clen := Nat.mod_lt k' hclen_pos
      have hq_lt : q < cnt := by
        by_cases h : q < cnt
        · exact h
        · have := Nat.mul_le_mul_right clen (by omega : cnt ≤ q); omega
      have hcr_flat : nodeFlatten st childRun = (List.replicate cnt (nodeFlatten st c)).flatten := by
        rw [nodeFlatten_run hwf hcr_lt hcr_get, repeatList_eq_replicate_flatten]
      have hc_flat_len : (nodeFlatten st c).length = clen :=
        (nodeLen_eq_flatten_length st hwf c (Nat.lt_trans hc_lt hcr_lt)).symm
      have hdrop_blk : (nodeFlatten st blk).drop k =
          (nodeFlatten st c).drop rem ++ (List.replicate (cnt - q - 1) (nodeFlatten st c)).flatten ++
          suffRuns.flatMap (nodeFlatten st) := by
        rw [hblk_flat, hch_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
            hk_eq, List.append_assoc, list_drop_append_add,
            List.drop_append_of_le_length (by rw [← nodeLen_eq_flatten_length st hwf childRun hcr_lt]; omega)]
        rw [hcr_flat, hdiv, ← hc_flat_len, replicate_flatMap_drop _ cnt q rem hq_lt (by omega)]
      have hcl_eq : nodeLen st c = clen := rfl
      have hq_eq : k' / clen = q := rfl
      have hrem_eq : k' % clen = rem := rfl
      rw [hcl_eq, hq_eq, hrem_eq]
      by_cases hrem0 : rem = 0
      · rw [if_pos (nat_beq_true hrem0)]; dsimp only
        let keep := cnt - q
        have hkeep_pos : 1 ≤ keep := by omega
        have hrR_wf : ValidNewNode st (.run (2 * j' + 1) c keep (keep * clen)) :=
          ⟨Nat.lt_trans hc_lt hcr_lt, hkeep_pos, by omega, hc_lvl, rfl⟩
        have hi1 := intern_spec st (.run (2 * j' + 1) c keep (keep * clen)) hwf hint hrR_wf
        rcases hci : intern st (.run (2 * j' + 1) c keep (keep * clen)) with ⟨st1, rR, wi⟩
        rw [hci] at hi1; dsimp only at hi1 ⊢
        rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrR_lt, hrR_get, hwi⟩
        have hcb1 := canonRootBounded_extends hwf hext1 hcb
        have hRinv1 := rightBucketsInv_extends hwf hext1 (by omega) hRinv
        have hval_suff1 : ValidRunList st1 (2 * j' + 1) suffRuns :=
          validRunList_extends hext1 (fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_right _ hx))
        have hval_bh : ValidRunList st1 (2 * j' + 1) (rR :: suffRuns) := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h2
          · exact ⟨c, keep, keep * clen, hrR_lt, hrR_get, hkeep_pos⟩
          · exact hval_suff1 x h2
        have hodd_higher_eq : (expandRightEven st1 higher).flatMap (blkChildren st1) =
            (expandRightEven st higher).flatMap (blkChildren st) := by
          rw [expandRightEven_extends hwf hext1 (by omega) hRinv]
          exact flatMap_congr fun b hb => by
            have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) v := by rw [hpref_v]; exact List.mem_append_right _ hb
            rcases hblk_step.2.1 b hbm with ⟨_, _, hblt, _⟩
            exact storeExtends_blkChildren hext1 hblt
        have hprop_cr : ProperRunList st1 (2 * j' + 1) (childRun :: (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st))) := by
          have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) v) := ⟨hrle_step.1, hrle_step.2.1⟩
          rw [hodd_v, hch_split] at hp
          have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
              (expandRightEven st higher).flatMap (blkChildren st) =
              (pref_v.flatMap (blkChildren st) ++ prefRuns) ++
              (childRun :: (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st))) := by
            simp [List.append_assoc]
          rw [hre] at hp; exact properRunList_extends hext1 (properRunList_suffix hp)
        have hrc_eq : runChild st1 rR = runChild st1 childRun := by
          unfold runChild; rw [hrR_get, storeExtends_getElem? hext1 hcr_lt, hcr_get]
        have hprop_bh : ProperRunList st1 (2 * j' + 1) (expandRightOdd st1 ((rR :: suffRuns) :: higher)) := by
          change ProperRunList st1 (2 * j' + 1) ((rR :: suffRuns) ++ (expandRightEven st1 higher).flatMap (blkChildren st1))
          rw [hodd_higher_eq, List.cons_append]
          exact properRunList_replace_head_same_child hprop_cr ⟨c, keep, keep * clen, hrR_lt, hrR_get, hkeep_pos⟩ hrc_eq
        have hev_v1 : nodeExpToLvl st1 (2 * j') v =
            ((pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st) ++ List.replicate q c) ++
            expandRightEven st1 ((rR :: suffRuns) :: higher) := by
          rw [nodeExpToLvl_extends hwf hext1 (2 * j') hcb.1.1, ← hrle_step.2.2, hodd_v, hch_split]
          have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
              (expandRightEven st higher).flatMap (blkChildren st) =
              (pref_v.flatMap (blkChildren st) ++ prefRuns) ++ [childRun] ++
              (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st)) := by simp [List.append_assoc]
          have hcr_e : expandOne st childRun = List.replicate q c ++ List.replicate keep c := by
            unfold expandOne; rw [hcr_get, ← list_replicate_add, show q + keep = cnt by omega]
          have hsuff_e : (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st)).flatMap (expandOne st1) =
              (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st)).flatMap (expandOne st) :=
            flatMap_congr fun x hx => by
              have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) v := by
                rw [hodd_v, hch_split]
                rcases List.mem_append.mp hx with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h1))
                · exact List.mem_append_right _ h2
              rcases hrle_step.1 x hxm with ⟨_, _, _, hxlt, _, _⟩
              unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
          rw [hre, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hcr_e]
          change _ = _ ++ ((rR :: suffRuns) ++ (expandRightEven st1 higher).flatMap (blkChildren st1)).flatMap (expandOne st1)
          rw [hodd_higher_eq, List.cons_append, List.flatMap_cons, hsuff_e]
          simp only [expandOne, hrR_get, List.append_assoc]
        have hRinv_here : RightBucketsInv st1 B (some v) (2 * j' + 1) ((rR :: suffRuns) :: higher) :=
          ⟨hval_bh, by simp; omega, hprop_bh, hRinv1,
           fun _ => ⟨v, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega,
             (pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st) ++ List.replicate q c,
             by rw [show 2 * j' + 1 - 1 = 2 * j' by omega]; exact hev_v1⟩⟩
        have hflat_here : (expandRightEven st1 ((rR :: suffRuns) :: higher)).flatMap (nodeFlatten st1) =
            (nodeFlatten st blk).drop k ++ (expandRightEven st higher).flatMap (nodeFlatten st) := by
          change ((expandRightOdd st1 ((rR :: suffRuns) :: higher)).flatMap (expandOne st1)).flatMap (nodeFlatten st1) = _
          rw [flatMap_flatMap]
          have h1 : (expandRightOdd st1 ((rR :: suffRuns) :: higher)).flatMap (fun x => (expandOne st1 x).flatMap (nodeFlatten st1)) =
                    (expandRightOdd st1 ((rR :: suffRuns) :: higher)).flatMap (nodeFlatten st1) :=
            flatMap_congr fun x hx => by
              rcases hprop_bh.1 x hx with ⟨_, _, _, hxlt, hxget, _⟩
              exact expandOne_flatten_eq hwf1 hxlt (by unfold nodeLvl; rw [hxget]; simp [DetLCNode.lvl])
          rw [h1]
          change ((rR :: suffRuns) ++ (expandRightEven st1 higher).flatMap (blkChildren st1)).flatMap (nodeFlatten st1) = _
          rw [hodd_higher_eq, List.flatMap_append, List.flatMap_cons]
          have hrR_fl : nodeFlatten st1 rR = (List.replicate keep (nodeFlatten st c)).flatten := by
            rw [nodeFlatten_run hwf1 hrR_lt hrR_get, repeatList_eq_replicate_flatten,
                nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hcr_lt)]
          have hsuff_fl : suffRuns.flatMap (nodeFlatten st1) = suffRuns.flatMap (nodeFlatten st) :=
            flatMap_congr fun x hx => nodeFlatten_extends hwf hext1 (hch_lt x (by rw [hch_split]; exact List.mem_append_right _ hx))
          have hhi_fl : ((expandRightEven st higher).flatMap (blkChildren st)).flatMap (nodeFlatten st1) =
              (expandRightEven st higher).flatMap (nodeFlatten st) := by
            rw [← hhigher_flat]; apply flatMap_congr; intro x hx
            have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) v := by rw [hodd_v]; exact List.mem_append_right _ hx
            rcases hrle_step.1 x hxm with ⟨_, _, _, hxlt, _, _⟩
            exact nodeFlatten_extends hwf hext1 hxlt
          rw [hrR_fl, hsuff_fl, hhi_fl, hdrop_blk, hrem0, List.drop_zero]
          have hkeep_split : keep = 1 + (cnt - q - 1) := by omega
          rw [hkeep_split, list_replicate_add, List.flatten_append, List.replicate_one,
              List.flatten_cons, List.flatten_nil, List.append_nil]
        have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
        have hw_bd : ch.length + wi + 2 ≤ (j' + 1) * (st1.length + 16) := by
          have h1 : 1 * (st1.length + 16) ≤ (j' + 1) * (st1.length + 16) := Nat.mul_le_mul_right _ (by omega)
          simp only [Nat.one_mul] at h1; omega
        have hst1_bd : st1.length ≤ st.length + (j' + 1) := by omega
        have hlen_r : (List.replicate j' ([] : List Nat) ++ (rR :: suffRuns) :: higher).length = j' + 1 + higher.length := by
          simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        have hprep := rightBucketsInv_prepend_nils hwf1 hcb1 j' ((rR :: suffRuns) :: higher)
          (by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega) hRinv_here ⟨_, hev_v1⟩
        exact ⟨hwf1, hint1, hext1, hst1_bd, hlen_r, hprep.1, hprep.2.1, hprep.2.2.trans hflat_here, hw_bd⟩
      · rw [if_neg (nat_beq_ne hrem0)]; dsimp only
        let keep := cnt - q - 1
        let pair1 :=
          if keep == 0 then (st, suffRuns, 1)
          else
            let (st1, rR, wi) := intern st (.run (2 * j' + 1) c keep (keep * clen))
            (st1, rR :: suffRuns, wi + 1)
        have hp1_spec :
            StoreWF pair1.1 ∧ StoreInterned pair1.1 ∧ StoreExtends st pair1.1 ∧
            pair1.1.length ≤ st.length + 1 ∧
            pair1.2.1.length ≤ 11 ∧
            ValidRunList pair1.1 (2 * j' + 1) pair1.2.1 ∧
            ProperRunList pair1.1 (2 * j' + 1) (expandRightOdd pair1.1 (pair1.2.1 :: higher)) ∧
            pair1.2.1.flatMap (expandOne pair1.1) = List.replicate keep c ++ suffRuns.flatMap (expandOne st) ∧
            pair1.2.2 ≤ pair1.1.length + 2 := by
          unfold pair1
          by_cases hk0' : keep = 0
          · rw [if_pos (nat_beq_true hk0')]; dsimp only
            have hprop : ProperRunList st (2 * j' + 1) (expandRightOdd st (suffRuns :: higher)) := by
              have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) v) := ⟨hrle_step.1, hrle_step.2.1⟩
              rw [hodd_v, hch_split] at hp
              have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
                  (expandRightEven st higher).flatMap (blkChildren st) =
                  (pref_v.flatMap (blkChildren st) ++ prefRuns ++ [childRun]) ++
                  (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st)) := by simp [List.append_assoc]
              rw [hre] at hp; exact properRunList_suffix hp
            exact ⟨hwf, hint, storeExtends_refl st, by omega, by omega,
              fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_right _ hx),
              hprop, by simp [hk0'], by omega⟩
          · rw [if_neg (nat_beq_ne hk0')]; dsimp only
            have hkeep1 : 1 ≤ keep := Nat.pos_of_ne_zero hk0'
            have hrR_wf : ValidNewNode st (.run (2 * j' + 1) c keep (keep * clen)) :=
              ⟨Nat.lt_trans hc_lt hcr_lt, hkeep1, by omega, hc_lvl, rfl⟩
            have hi1 := intern_spec st (.run (2 * j' + 1) c keep (keep * clen)) hwf hint hrR_wf
            rcases hci : intern st (.run (2 * j' + 1) c keep (keep * clen)) with ⟨st1, rR, wi⟩
            rw [hci] at hi1; dsimp only at hi1 ⊢
            rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrR_lt, hrR_get, hwi⟩
            have hval_suff1 : ValidRunList st1 (2 * j' + 1) suffRuns :=
              validRunList_extends hext1 (fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_right _ hx))
            have hval_bh : ValidRunList st1 (2 * j' + 1) (rR :: suffRuns) := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h2
              · exact ⟨c, keep, keep * clen, hrR_lt, hrR_get, hkeep1⟩
              · exact hval_suff1 x h2
            have hodd_higher_eq : (expandRightEven st1 higher).flatMap (blkChildren st1) =
                (expandRightEven st higher).flatMap (blkChildren st) := by
              rw [expandRightEven_extends hwf hext1 (by omega) hRinv]
              exact flatMap_congr fun b hb => by
                have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) v := by rw [hpref_v]; exact List.mem_append_right _ hb
                rcases hblk_step.2.1 b hbm with ⟨_, _, hblt, _⟩
                exact storeExtends_blkChildren hext1 hblt
            have hprop_cr : ProperRunList st1 (2 * j' + 1) (childRun :: (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st))) := by
              have hp : ProperRunList st (2 * j' + 1) (nodeExpToLvl st (2 * j' + 1) v) := ⟨hrle_step.1, hrle_step.2.1⟩
              rw [hodd_v, hch_split] at hp
              have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
                  (expandRightEven st higher).flatMap (blkChildren st) =
                  (pref_v.flatMap (blkChildren st) ++ prefRuns) ++
                  (childRun :: (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st))) := by
                simp [List.append_assoc]
              rw [hre] at hp; exact properRunList_extends hext1 (properRunList_suffix hp)
            have hrc_eq : runChild st1 rR = runChild st1 childRun := by
              unfold runChild; rw [hrR_get, storeExtends_getElem? hext1 hcr_lt, hcr_get]
            have hprop_bh : ProperRunList st1 (2 * j' + 1) (expandRightOdd st1 ((rR :: suffRuns) :: higher)) := by
              change ProperRunList st1 (2 * j' + 1) ((rR :: suffRuns) ++ (expandRightEven st1 higher).flatMap (blkChildren st1))
              rw [hodd_higher_eq, List.cons_append]
              exact properRunList_replace_head_same_child hprop_cr ⟨c, keep, keep * clen, hrR_lt, hrR_get, hkeep1⟩ hrc_eq
            have hexp_bh : (rR :: suffRuns).flatMap (expandOne st1) =
                List.replicate keep c ++ suffRuns.flatMap (expandOne st) := by
              rw [List.flatMap_cons]
              have hse : suffRuns.flatMap (expandOne st1) = suffRuns.flatMap (expandOne st) :=
                flatMap_congr fun x hx => by
                  have hxlt := hch_lt x (by rw [hch_split]; exact List.mem_append_right _ hx)
                  unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
              rw [hse]; simp [expandOne, hrR_get]
            have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
            exact ⟨hwf1, hint1, hext1, hlen1, by simp; omega, hval_bh, hprop_bh, hexp_bh, by omega⟩
        rcases hpair : pair1 with ⟨st1, b_here, w_int⟩
        rw [hpair] at hp1_spec; dsimp only at hp1_spec
        rcases hp1_spec with ⟨hwf1, hint1, hext1, hlen1, hbh_le11, hbh_val, hbh_prop, hbh_exp, hw1_bd⟩
        have hcb1 := canonRootBounded_extends hwf hext1 hcb
        have hRinv1 := rightBucketsInv_extends hwf hext1 (by omega) hRinv
        have hodd_higher_eq : (expandRightEven st1 higher).flatMap (blkChildren st1) =
            (expandRightEven st higher).flatMap (blkChildren st) := by
          rw [expandRightEven_extends hwf hext1 (by omega) hRinv]
          exact flatMap_congr fun b hb => by
            have hbm : b ∈ nodeExpToLvl st (2 * j' + 2) v := by rw [hpref_v]; exact List.mem_append_right _ hb
            rcases hblk_step.2.1 b hbm with ⟨_, _, hblt, _⟩
            exact storeExtends_blkChildren hext1 hblt
        have hodd_higher_exp : ((expandRightEven st higher).flatMap (blkChildren st)).flatMap (expandOne st1) =
            ((expandRightEven st higher).flatMap (blkChildren st)).flatMap (expandOne st) :=
          flatMap_congr fun x hx => by
            have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) v := by rw [hodd_v]; exact List.mem_append_right _ hx
            rcases hrle_step.1 x hxm with ⟨_, _, _, hxlt, _, _⟩
            unfold expandOne; rw [storeExtends_getElem? hext1 hxlt]
        have hcr_exp : expandOne st childRun = List.replicate q c ++ [c] ++ List.replicate keep c := by
          simp only [expandOne, hcr_get]
          rw [← List.replicate_one (a := c), ← list_replicate_add, ← list_replicate_add]
          congr 1; omega
        have hev_v1 : nodeExpToLvl st1 (2 * j') v =
            ((pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st) ++ List.replicate q c) ++
            [c] ++ expandRightEven st1 (b_here :: higher) := by
          rw [nodeExpToLvl_extends hwf hext1 (2 * j') hcb.1.1, ← hrle_step.2.2, hodd_v, hch_split]
          have hre : pref_v.flatMap (blkChildren st) ++ (prefRuns ++ [childRun] ++ suffRuns) ++
              (expandRightEven st higher).flatMap (blkChildren st) =
              (pref_v.flatMap (blkChildren st) ++ prefRuns) ++ [childRun] ++
              (suffRuns ++ (expandRightEven st higher).flatMap (blkChildren st)) := by simp [List.append_assoc]
          rw [hre, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hcr_exp,
              List.flatMap_append (xs := suffRuns)]
          change _ = _ ++ _ ++ ((b_here ++ (expandRightEven st1 higher).flatMap (blkChildren st1)).flatMap (expandOne st1))
          rw [List.flatMap_append (xs := b_here), hodd_higher_eq, hodd_higher_exp, hbh_exp]
          simp only [List.append_assoc]
        have hRinv_here : RightBucketsInv st1 B (some v) (2 * j' + 1) (b_here :: higher) :=
          ⟨hbh_val, hbh_le11, hbh_prop, hRinv1,
           fun _ => ⟨v, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega,
             ((pref_v.flatMap (blkChildren st) ++ prefRuns).flatMap (expandOne st) ++ List.replicate q c) ++ [c],
             by rw [show 2 * j' + 1 - 1 = 2 * j' by omega]; exact hev_v1⟩⟩
        have hflat_here : (expandRightEven st1 (b_here :: higher)).flatMap (nodeFlatten st1) =
            (List.replicate keep (nodeFlatten st c)).flatten ++
            suffRuns.flatMap (nodeFlatten st) ++ (expandRightEven st higher).flatMap (nodeFlatten st) := by
          change ((b_here ++ (expandRightEven st1 higher).flatMap (blkChildren st1)).flatMap (expandOne st1)).flatMap (nodeFlatten st1) = _
          rw [List.flatMap_append, hodd_higher_eq, hodd_higher_exp, hbh_exp,
              List.flatMap_append, List.flatMap_append]
          have h1 : (List.replicate keep c).flatMap (nodeFlatten st1) = (List.replicate keep (nodeFlatten st c)).flatten := by
            rw [← map_flatten_eq_flatMap, List.map_replicate, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hcr_lt)]
          have h2 : (suffRuns.flatMap (expandOne st)).flatMap (nodeFlatten st1) = suffRuns.flatMap (nodeFlatten st) := by
            rw [← hrun_flat_eq suffRuns (fun x hx => hch_val x (by rw [hch_split]; exact List.mem_append_right _ hx))]
            apply flatMap_congr; intro y hy
            rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
            rcases hch_val x (by rw [hch_split]; exact List.mem_append_right _ hx) with ⟨xc, _, _, hxlt, hxget, _⟩
            have hxget' : st[x]'hxlt = .run (2 * j' + 1) xc _ _ :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hxlt]; exact hxget)
            have hwf_x := hwf x hxlt; rw [hxget'] at hwf_x
            unfold expandOne at hyx; rw [hxget] at hyx; rw [List.eq_of_mem_replicate hyx]
            exact nodeFlatten_extends hwf hext1 (Nat.lt_trans hwf_x.1 hxlt)
          have h3 : (((expandRightEven st higher).flatMap (blkChildren st)).flatMap (expandOne st)).flatMap (nodeFlatten st1) =
                    (expandRightEven st higher).flatMap (nodeFlatten st) := by
            rw [← hhigher_flat, ← hrun_flat_eq _ (fun x hx => hrle_step.1 x (by rw [hodd_v]; exact List.mem_append_right _ hx))]
            apply flatMap_congr; intro y hy
            rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
            have hxm : x ∈ nodeExpToLvl st (2 * j' + 1) v := by rw [hodd_v]; exact List.mem_append_right _ hx
            rcases hrle_step.1 x hxm with ⟨xc, _, _, hxlt, hxget, _⟩
            have hxget' : st[x]'hxlt = .run (2 * j' + 1) xc _ _ :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hxlt]; exact hxget)
            have hwf_x := hwf x hxlt; rw [hxget'] at hwf_x
            unfold expandOne at hyx; rw [hxget] at hyx; rw [List.eq_of_mem_replicate hyx]
            exact nodeFlatten_extends hwf hext1 (Nat.lt_trans hwf_x.1 hxlt)
          rw [h1, h2, h3]
        have hj'_pos : 1 ≤ j' := by
          by_cases hj0 : j' = 0
          · subst hj0
            have hcl0 : nodeLvl st c = 0 := by omega
            have hnd := hwf c (Nat.lt_trans hc_lt hcr_lt)
            unfold nodeLvl at hcl0; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hcr_lt)] at hcl0
            cases hcg : st[c]'(Nat.lt_trans hc_lt hcr_lt) with
            | sym a =>
              have hcl1 : clen = 1 := by
                unfold clen nodeLen; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hcr_lt), hcg]; rfl
              have : rem = 0 := by unfold rem; rw [hcl1]; exact Nat.mod_one k'
              exact False.elim (hrem0 this)
            | run _ _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
            | blk _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
          · omega
        have hsub := ih st1 c rem (b_here :: higher) hwf1 hint1 hcb1 hj'_pos
          (by rw [storeExtends_nodeLvl hext1 hcb.1.1]; omega) hRinv_here ⟨_, hev_v1⟩
          (by omega) (by rw [storeExtends_nodeLen hext1 (Nat.lt_trans hc_lt hcr_lt)]; exact hrem_lt)
        have hkeep_eq : cnt - q - 1 = keep := rfl
        have hrew : (if keep == 0 then (st, suffRuns, 1)
                     else let (st1, rR, wi) := intern st (.run (2 * j' + 1) c keep (keep * clen)); (st1, rR :: suffRuns, wi + 1)) =
                    (st1, b_here, w_int) := hpair
        rw [hkeep_eq, hrew]; dsimp only
        rcases hcs : splitRightBlkDown st1 j' c rem (b_here :: higher) with ⟨st2, resR, w_sub⟩
        rw [hcs] at hsub; dsimp only at hsub ⊢
        rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hRlen2, hRinv2, hpref2, hflat2, hw2⟩
        have hflat_fin : (expandRightEven st2 resR).flatMap (nodeFlatten st2) =
            (nodeFlatten st blk).drop k ++ (expandRightEven st higher).flatMap (nodeFlatten st) := by
          rw [hflat2, hflat_here, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hcr_lt), hdrop_blk]
          dsimp only [keep]
          simp only [List.append_assoc]
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hw_bd : ch.length + w_int + w_sub + 1 ≤ (j' + 1) * (st2.length + 16) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by omega, by simp at hRlen2 ⊢; omega,
          hRinv2, hpref2, hflat_fin, hw_bd⟩

/-- Top-level suffix bucket split (drop first `k` chars) of a canonical root `v` at `0 < k < nodeLen st v`. -/
def splitRightRoot (st : DetLCStore) (v k : Nat) : DetLCStore × List (List Nat) × Nat :=
  let lv := nodeLvl st v
  let m := (lv - 1) / 2
  if lv % 2 = 0 then
    splitRightBlkDown st (m + 1) v k []
  else
    match st[v]? with
    | some (.run lvl c cnt _) =>
      let clen := nodeLen st c
      let q := k / clen
      let rem := k % clen
      if rem == 0 then
        let keep := cnt - q
        let (st1, rR, wi) := intern st (.run lvl c keep (keep * clen))
        (st1, List.replicate m [] ++ [[rR]], wi + 2)
      else
        let keep := cnt - q - 1
        let (st1, b_here, w_int) :=
          if keep == 0 then (st, [], 1)
          else
            let (st1, rR, wi) := intern st (.run lvl c keep (keep * clen))
            (st1, [rR], wi + 1)
        let (st2, resR, w_sub) := splitRightBlkDown st1 m c rem [b_here]
        (st2, resR, w_int + w_sub + 1)
    | _ => (st, [], 1)

theorem splitRightRoot_spec (st : DetLCStore) (B v k : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hcb : CanonRootBounded st B v) (hk0 : 0 < k) (hkl : k < nodeLen st v) :
    let res := splitRightRoot st v k
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.1.length ≤ st.length + (natLog2 (nodeLen st v) + 1) ∧
    res.2.1.length ≤ natLog2 (nodeLen st v) + 1 ∧
    RightBucketsInv res.1 B (some v) 1 res.2.1 ∧
    (expandRightEven res.1 res.2.1).flatMap (nodeFlatten res.1) = (nodeFlatten st v).drop k ∧
    (∀ x ∈ expandRightEven res.1 res.2.1, ∃ a, x < res.1.length ∧ res.1[x]? = some (.sym a)) ∧
    res.2.2 ≤ (natLog2 (nodeLen st v) + 1) * (res.1.length + 16) := by
  have hht := theorem_canonRoot_height_bound hwf hcb.1
  have hlv1 := hcb.1.2.1
  let lv := nodeLvl st v
  let m := (lv - 1) / 2
  have hm_le : m ≤ natLog2 (nodeLen st v) := by omega
  unfold splitRightRoot
  by_cases hev : lv % 2 = 0
  · rw [if_pos hev]
    have hlv_eq : lv = 2 * (m + 1) := by omega
    have hsub := splitRightBlkDown_spec B v (m + 1) st v k [] hwf hint hcb (by omega) (by omega)
      trivial ⟨[], by rw [← hlv_eq, nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)]; rfl⟩ hk0 hkl
    rcases hc : splitRightBlkDown st (m + 1) v k [] with ⟨st', R', w⟩
    rw [hc] at hsub; dsimp only at hsub ⊢
    rcases hsub with ⟨hwf', hint', hext', hlen', hRlen', hRinv', ⟨pref0, hpref0⟩, hflat', hw'⟩
    have hsyms : ∀ x ∈ expandRightEven st' R', ∃ a, x < st'.length ∧ st'[x]? = some (.sym a) := fun x hx =>
      nodeExpToLvl_zero_syms hwf' (Nat.lt_of_lt_of_le hcb.1.1 (storeExtends_length_le hext')) x
        (by rw [hpref0]; exact List.mem_append_right _ hx)
    have hwm : (m + 1) * (st'.length + 16) ≤ (natLog2 (nodeLen st v) + 1) * (st'.length + 16) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨hwf', hint', hext', by omega, by simp at hRlen'; omega, hRinv',
      by simpa [expandRightEven, expandRightOdd] using hflat', hsyms, Nat.le_trans hw' hwm⟩
  · rw [if_neg hev]
    have hlv_eq : lv = 2 * m + 1 := by omega
    have hrle := (hcb.1.2.2 (2 * m) (by omega)).1 (by omega)
    have hexp_self : nodeExpToLvl st (2 * m + 1) v = [v] := by
      rw [← hlv_eq]; exact nodeExpToLvl_self hcb.1.1 (Nat.le_refl _)
    rw [hexp_self] at hrle
    rcases hrle.1 v List.mem_cons_self with ⟨c, cnt, rlen, hv_lt, hv_get, hcnt1⟩
    rw [hv_get]; dsimp only
    have hv_wf := hwf v hv_lt
    have hv_get' : st[v]'hv_lt = .run (2 * m + 1) c cnt rlen :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hv_lt]; exact hv_get)
    rw [hv_get'] at hv_wf
    rcases hv_wf with ⟨hc_lt, _, _, hc_lvl, hrlen_eq⟩
    have hclen_pos : 1 ≤ nodeLen st c := nodeLen_pos st hwf c (Nat.lt_trans hc_lt hv_lt)
    have hv_len : nodeLen st v = cnt * nodeLen st c := by unfold nodeLen; rw [hv_get]; exact hrlen_eq
    let clen := nodeLen st c
    change nodeLen st v = cnt * clen at hv_len
    let q := k / clen
    let rem := k % clen
    have hdiv : k = q * clen + rem := by have := Nat.div_add_mod k clen; rw [Nat.mul_comm] at this; exact this.symm
    have hrem_lt : rem < clen := Nat.mod_lt k hclen_pos
    have hq_lt : q < cnt := by
      by_cases h : q < cnt
      · exact h
      · have := Nat.mul_le_mul_right clen (by omega : cnt ≤ q); omega
    have hv_flat : nodeFlatten st v = (List.replicate cnt (nodeFlatten st c)).flatten := by
      rw [nodeFlatten_run hwf hv_lt hv_get, repeatList_eq_replicate_flatten]
    have hc_flat_len : (nodeFlatten st c).length = clen :=
      (nodeLen_eq_flatten_length st hwf c (Nat.lt_trans hc_lt hv_lt)).symm
    have hdrop_v : (nodeFlatten st v).drop k =
        (nodeFlatten st c).drop rem ++ (List.replicate (cnt - q - 1) (nodeFlatten st c)).flatten := by
      rw [hv_flat, hdiv, ← hc_flat_len, replicate_flatMap_drop _ cnt q rem hq_lt (by omega)]
    by_cases hrem0 : rem = 0
    · rw [if_pos (nat_beq_true hrem0)]; dsimp only
      let keep := cnt - q
      have hrR_wf : ValidNewNode st (.run (2 * m + 1) c keep (keep * clen)) :=
        ⟨Nat.lt_trans hc_lt hv_lt, by omega, by omega, hc_lvl, rfl⟩
      have hi1 := intern_spec st (.run (2 * m + 1) c keep (keep * clen)) hwf hint hrR_wf
      rcases hci : intern st (.run (2 * m + 1) c keep (keep * clen)) with ⟨st1, rR, wi⟩
      rw [hci] at hi1; dsimp only at hi1 ⊢
      rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrR_lt, hrR_get, hwi⟩
      have hcb1 := canonRootBounded_extends hwf hext1 hcb
      have hprop : ProperRunList st1 (2 * m + 1) [rR] :=
        ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨c, keep, keep * clen, hrR_lt, hrR_get, by omega⟩,
         fun _ hi => False.elim (by simp only [List.length_singleton] at hi; omega)⟩
      have hev_rR : expandRightEven st1 [[rR]] = List.replicate keep c := by
        simp [expandRightEven, expandRightOdd, expandOne, hrR_get]
      have hev1 : nodeExpToLvl st1 (2 * m) v = List.replicate q c ++ expandRightEven st1 [[rR]] := by
        rw [nodeExpToLvl_extends hwf hext1 (2 * m) hv_lt, ← hrle.2.2, hev_rR]
        simp only [List.flatMap_singleton, expandOne, hv_get]
        rw [← list_replicate_add, show q + keep = cnt by omega]
      have hRinv1 : RightBucketsInv st1 B (some v) (2 * m + 1) [[rR]] :=
        ⟨hprop.1, by simp, by simpa [expandRightOdd] using hprop, trivial,
         fun _ => ⟨v, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hv_lt]; omega, _, by simpa using hev1⟩⟩
      have hprep := rightBucketsInv_prepend_nils hwf1 hcb1 m [[rR]]
        (by rw [storeExtends_nodeLvl hext1 hv_lt]; omega) hRinv1 ⟨_, hev1⟩
      rcases hprep.2.1 with ⟨pref0, hpref0⟩
      have hsyms : ∀ x ∈ expandRightEven st1 (List.replicate m [] ++ [[rR]]),
          ∃ a, x < st1.length ∧ st1[x]? = some (.sym a) := fun x hx =>
        nodeExpToLvl_zero_syms hwf1 (Nat.lt_of_lt_of_le hv_lt (storeExtends_length_le hext1)) x
          (by rw [hpref0]; exact List.mem_append_right _ hx)
      have hflat_fin : (expandRightEven st1 (List.replicate m [] ++ [[rR]])).flatMap (nodeFlatten st1) =
          (nodeFlatten st v).drop k := by
        rw [hprep.2.2, hev_rR, ← map_flatten_eq_flatMap, List.map_replicate,
            nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hv_lt), hdrop_v, hrem0, List.drop_zero]
        have hks : keep = 1 + (cnt - q - 1) := by omega
        rw [hks, list_replicate_add, List.flatten_append, List.replicate_one,
            List.flatten_cons, List.flatten_nil, List.append_nil]
      have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
      have hw_bd : wi + 2 ≤ (natLog2 (nodeLen st v) + 1) * (st1.length + 16) := by
        have h1 : 1 * (st1.length + 16) ≤ (natLog2 (nodeLen st v) + 1) * (st1.length + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h1; omega
      exact ⟨hwf1, hint1, hext1, by omega, by simp; omega, hprep.1, hflat_fin, hsyms, hw_bd⟩
    · rw [if_neg (nat_beq_ne hrem0)]; dsimp only
      let keep := cnt - q - 1
      let pair1 :=
        if keep == 0 then (st, ([] : List Nat), 1)
        else
          let (st1, rR, wi) := intern st (.run (2 * m + 1) c keep (keep * clen))
          (st1, [rR], wi + 1)
      have hp1 : StoreWF pair1.1 ∧ StoreInterned pair1.1 ∧ StoreExtends st pair1.1 ∧
          pair1.1.length ≤ st.length + 1 ∧
          RightBucketsInv pair1.1 B (some v) (2 * m + 1) [pair1.2.1] ∧
          nodeExpToLvl pair1.1 (2 * m) v = List.replicate q c ++ [c] ++ expandRightEven pair1.1 [pair1.2.1] ∧
          (expandRightEven pair1.1 [pair1.2.1]).flatMap (nodeFlatten pair1.1) = (List.replicate keep (nodeFlatten st c)).flatten ∧
          pair1.2.2 ≤ pair1.1.length + 2 := by
        unfold pair1
        have hexp_v : nodeExpToLvl st (2 * m) v = List.replicate q c ++ [c] ++ List.replicate keep c := by
          rw [← hrle.2.2]; simp only [List.flatMap_singleton, expandOne, hv_get]
          have h1 : cnt = q + 1 + keep := by omega
          rw [h1, list_replicate_add, list_replicate_add, List.replicate_one]
        by_cases hk0' : keep = 0
        · rw [if_pos (nat_beq_true hk0')]; dsimp only
          have hprop : ProperRunList st (2 * m + 1) [] :=
            ⟨fun _ h => False.elim (by cases h), fun _ hi => False.elim (by simp only [List.length_nil] at hi; omega)⟩
          have hRinv : RightBucketsInv st B (some v) (2 * m + 1) [[]] :=
            ⟨hprop.1, by simp, by simpa [expandRightOdd] using hprop, trivial,
             fun hne => False.elim (by simp [isAllEmpty] at hne)⟩
          exact ⟨hwf, hint, storeExtends_refl st, by omega, hRinv,
            by simpa [expandRightEven, expandRightOdd, hk0'] using hexp_v,
            by simp [expandRightEven, expandRightOdd, hk0'], by omega⟩
        · rw [if_neg (nat_beq_ne hk0')]; dsimp only
          have hkeep1 : 1 ≤ keep := Nat.pos_of_ne_zero hk0'
          have hrR_wf : ValidNewNode st (.run (2 * m + 1) c keep (keep * clen)) :=
            ⟨Nat.lt_trans hc_lt hv_lt, hkeep1, by omega, hc_lvl, rfl⟩
          have hi1 := intern_spec st (.run (2 * m + 1) c keep (keep * clen)) hwf hint hrR_wf
          rcases hci : intern st (.run (2 * m + 1) c keep (keep * clen)) with ⟨st1, rR, wi⟩
          rw [hci] at hi1; dsimp only at hi1 ⊢
          rcases hi1 with ⟨hwf1, hint1, hext1, hlen1, hrR_lt, hrR_get, hwi⟩
          have hcb1 := canonRootBounded_extends hwf hext1 hcb
          have hprop : ProperRunList st1 (2 * m + 1) [rR] :=
            ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨c, keep, keep * clen, hrR_lt, hrR_get, hkeep1⟩,
             fun _ hi => False.elim (by simp only [List.length_singleton] at hi; omega)⟩
          have hev_rR : expandRightEven st1 [[rR]] = List.replicate keep c := by
            simp [expandRightEven, expandRightOdd, expandOne, hrR_get]
          have hev_eq : nodeExpToLvl st1 (2 * m) v = List.replicate q c ++ [c] ++ expandRightEven st1 [[rR]] := by
            rw [nodeExpToLvl_extends hwf hext1 (2 * m) hv_lt, hexp_v, hev_rR]
          have hRinv : RightBucketsInv st1 B (some v) (2 * m + 1) [[rR]] :=
            ⟨hprop.1, by simp, by simpa [expandRightOdd] using hprop, trivial,
             fun _ => ⟨v, rfl, hcb1, by rw [storeExtends_nodeLvl hext1 hv_lt]; omega, List.replicate q c ++ [c],
               by rw [show 2 * m + 1 - 1 = 2 * m by omega]; exact hev_eq⟩⟩
          have hfl : (expandRightEven st1 [[rR]]).flatMap (nodeFlatten st1) = (List.replicate keep (nodeFlatten st c)).flatten := by
            rw [hev_rR, ← map_flatten_eq_flatMap, List.map_replicate, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hv_lt)]
          have hst_le1 : st.length ≤ st1.length := storeExtends_length_le hext1
          exact ⟨hwf1, hint1, hext1, hlen1, hRinv, hev_eq, hfl, by omega⟩
      rcases hp1 with ⟨hwf1, hint1, hext1, hlen1, hRinv1, hev1, hfl1, hw1⟩
      have hcb1 := canonRootBounded_extends hwf hext1 hcb
      have hm_pos : 1 ≤ m := by
        by_cases hm0 : m = 0
        · rw [hm0] at hlv_eq hc_lvl
          have hcl0 : nodeLvl st c = 0 := by omega
          have hnd := hwf c (Nat.lt_trans hc_lt hv_lt)
          unfold nodeLvl at hcl0; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hv_lt)] at hcl0
          cases hcg : st[c]'(Nat.lt_trans hc_lt hv_lt) with
          | sym a =>
            have hcl1 : clen = 1 := by
              unfold clen nodeLen; rw [List.getElem?_eq_getElem (Nat.lt_trans hc_lt hv_lt), hcg]; rfl
            have : rem = 0 := by unfold rem; rw [hcl1]; exact Nat.mod_one k
            exact False.elim (hrem0 this)
          | run _ _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
          | blk _ _ _ => rw [hcg] at hnd hcl0; simp [DetLCNode.lvl] at hcl0; omega
        · omega
      have hsub := splitRightBlkDown_spec B v m pair1.1 c rem [pair1.2.1] hwf1 hint1 hcb1 hm_pos
        (by rw [storeExtends_nodeLvl hext1 hv_lt]; omega) hRinv1 ⟨_, hev1⟩
        (by omega) (by rw [storeExtends_nodeLen hext1 (Nat.lt_trans hc_lt hv_lt)]; exact hrem_lt)
      change let res := let (st2, resR, w_sub) := splitRightBlkDown pair1.1 m c rem [pair1.2.1]
                        (st2, resR, pair1.2.2 + w_sub + 1)
             _
      rcases hcs : splitRightBlkDown pair1.1 m c rem [pair1.2.1] with ⟨st2, resR, w_sub⟩
      rw [hcs] at hsub; dsimp only at hsub ⊢
      rcases hsub with ⟨hwf2, hint2, hext2, hlen2, hRlen2, hRinv2, ⟨pref0, hpref0⟩, hflat2, hw2⟩
      have hsyms : ∀ x ∈ expandRightEven st2 resR, ∃ a, x < st2.length ∧ st2[x]? = some (.sym a) := fun x hx =>
        nodeExpToLvl_zero_syms hwf2 (Nat.lt_of_lt_of_le hv_lt (storeExtends_length_le (storeExtends_trans hext1 hext2))) x
          (by rw [hpref0]; exact List.mem_append_right _ hx)
      have hflat_fin : (expandRightEven st2 resR).flatMap (nodeFlatten st2) = (nodeFlatten st v).drop k := by
        rw [hflat2, hfl1, nodeFlatten_extends hwf hext1 (Nat.lt_trans hc_lt hv_lt), hdrop_v]
      have hle12 : pair1.1.length ≤ st2.length := storeExtends_length_le hext2
      have hw_bd : pair1.2.2 + w_sub + 1 ≤ (natLog2 (nodeLen st v) + 1) * (st2.length + 16) := by
        have h1 : (m + 1) * (st2.length + 16) ≤ (natLog2 (nodeLen st v) + 1) * (st2.length + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, by omega, by simp at hRlen2; omega,
        hRinv2, hflat_fin, hsyms, hw_bd⟩

/-! ### Top-Level Dynamic `DetLCRope` Operations: `concat`, `prefix`, `suffix`, `split`, `lcp` -/

def opNodeBudget (B H : Nat) : Nat := (H + 2) * iterNodeBudget B H

def opWorkBudget (B H S : Nat) : Nat := (H + 3) * (iterWorkBudget B H S + 1)

theorem opWorkBudget_mono {B H S1 S2 : Nat} (h : S1 ≤ S2) :
    opWorkBudget B H S1 ≤ opWorkBudget B H S2 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (iterWorkBudget_mono h) 1)

theorem one_le_opWorkBudget (B H S : Nat) : 1 ≤ opWorkBudget B H S := by
  unfold opWorkBudget
  exact Nat.mul_le_mul (by omega : 1 ≤ H + 3) (by omega : 1 ≤ iterWorkBudget B H S + 1)

def detLCConcat (B : Nat) (st : DetLCStore) (r1 r2 : DetLCRope) : DetLCStore × DetLCRope × Nat :=
  match r1, r2 with
  | none, r2 => (st, r2, 1)
  | r1, none => (st, r1, 1)
  | some u, some v =>
    let L0 := rootToBuckets st u
    let R0 := rootToBuckets st v
    let fuel := natLog2 (nodeLen st u + nodeLen st v) + 1
    let (st', root, w) := reparseBuckets B fuel st L0 R0
    (st', some root, w + L0.length + R0.length + 1)

theorem theorem_detLCConcat_spec (B H : Nat) (st : DetLCStore) (r1 r2 : DetLCRope)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (h1 : CanonRopeBounded st B r1) (h2 : CanonRopeBounded st B r2)
    (hH : natLog2 (ropeLen st r1 + ropeLen st r2) + 1 ≤ H) :
    let res := detLCConcat B st r1 r2
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    IsCanonRope res.1 B res.2.1 ∧
    ropeFlatten res.1 res.2.1 = ropeFlatten st r1 ++ ropeFlatten st r2 ∧
    res.1.length ≤ st.length + opNodeBudget B H ∧
    res.2.2 ≤ opWorkBudget B H res.1.length := by
  cases r1 with
  | none =>
    cases r2 with
    | none =>
      unfold detLCConcat; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, trivial, rfl, Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
    | some v =>
      unfold detLCConcat; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, h2.1, rfl, Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
  | some u =>
    cases r2 with
    | none =>
      unfold detLCConcat; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, h1.1, by simp [ropeFlatten], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
    | some v =>
      unfold detLCConcat; dsimp only
      have hru := rootToBuckets_spec hwf h1
      have hrv := rootToBuckets_spec hwf h2
      let L0 := rootToBuckets st u
      let R0 := rootToBuckets st v
      let w := nodeFlatten st u ++ nodeFlatten st v
      have hw_len : w.length = nodeLen st u + nodeLen st v := by
        simp only [w, List.length_append, ← nodeLen_eq_flatten_length st hwf u h1.1.1,
          ← nodeLen_eq_flatten_length st hwf v h2.1.1]
      have hw_ne : w ≠ [] := by
        have hpos := nodeLen_pos st hwf u h1.1.1
        intro hnil; rw [hnil] at hw_len; simp at hw_len; omega
      have hL0_le : L0.length ≤ H := by
        have hlog : natLog2 (nodeLen st u) ≤ natLog2 (nodeLen st u + nodeLen st v) :=
          natLog2_mono (Nat.le_add_right _ _)
        have h1' : L0.length ≤ natLog2 (nodeLen st u) + 1 := hru.1
        simp [ropeLen] at hH; omega
      have hR0_le : R0.length ≤ H := by
        have hlog : natLog2 (nodeLen st v) ≤ natLog2 (nodeLen st u + nodeLen st v) :=
          natLog2_mono (Nat.le_add_left _ _)
        have h2' : R0.length ≤ natLog2 (nodeLen st v) + 1 := hrv.1
        simp [ropeLen] at hH; omega
      have hw0 : (expandLeftEven st L0 ++ expandRightEven st R0).flatMap (nodeFlatten st) = w := by
        rw [List.flatMap_append, hru.2.2.2.2.2.1, hrv.2.2.2.2.2.2.1]
      have hsyms0 : ∀ x ∈ expandLeftEven st L0 ++ expandRightEven st R0, ∃ a, x < st.length ∧ st[x]? = some (.sym a) := by
        intro x hx
        rcases List.mem_append.mp hx with hxL | hxR
        · exact hru.2.2.2.2.2.2.2 x hxL
        · rw [hrv.2.2.2.2.1] at hxR; exact nodeExpToLvl_zero_syms hwf h2.1.1 x hxR
      let fuel := natLog2 (nodeLen st u + nodeLen st v) + 1
      have hfuel_le : fuel + 1 ≤ H + 2 := by simp [fuel, ropeLen] at hH ⊢; omega
      have hrep := reparseBuckets_spec B H fuel (some u) (some v) w hw_ne st hwf hint L0 R0
        hru.2.1 hL0_le hrv.2.2.1 hR0_le hw0 hsyms0 (by rw [hw_len]; omega)
      rcases hc : reparseBuckets B fuel st L0 R0 with ⟨st', root, wr⟩
      rw [hc] at hrep; dsimp only at hrep ⊢
      rcases hrep with ⟨hwf', hint', hext', hcr', hflat', hlen', hwr⟩
      have hnb : (fuel + 1) * iterNodeBudget B H ≤ opNodeBudget B H :=
        Nat.mul_le_mul_right _ hfuel_le
      have hwb : wr + L0.length + R0.length + 1 ≤ opWorkBudget B H st'.length := by
        have h1 : (fuel + 1) * (iterWorkBudget B H st'.length + 1) ≤ (H + 2) * (iterWorkBudget B H st'.length + 1) :=
          Nat.mul_le_mul_right _ hfuel_le
        have h2 : L0.length + R0.length + 1 ≤ iterWorkBudget B H st'.length + 1 := by
          unfold iterWorkBudget iterNodeBudget
          have hp : 18 * (H + 35) ≤ (cvRounds B + 18) * (H + 35) := Nat.mul_le_mul_right _ (by omega)
          have hps : (cvRounds B + 18) * (H + 35) ≤ (cvRounds B + 18) * (H + 35) * (st'.length + 1) :=
            by simpa [Nat.mul_one] using Nat.mul_le_mul_left ((cvRounds B + 18) * (H + 35)) (by omega : 1 ≤ st'.length + 1)
          have h50 : 50 * ((cvRounds B + 18) * (H + 35)) * (st'.length + 1) =
                     50 * (((cvRounds B + 18) * (H + 35)) * (st'.length + 1)) := Nat.mul_assoc 50 _ _
          omega
        unfold opWorkBudget
        rw [show H + 3 = (H + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
      exact ⟨hwf', hint', hext', hcr', hflat', by omega, hwb⟩

def detLCPrefix (B : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat) : DetLCStore × DetLCRope × Nat :=
  match r with
  | none => (st, none, 1)
  | some u =>
    if k == 0 then (st, none, 1)
    else if nodeLen st u ≤ k then (st, some u, 1)
    else
      let (st1, L0, w1) := splitLeftRoot st u k
      let fuel := natLog2 k + 1
      let (st2, root, w2) := reparseBuckets B fuel st1 L0 []
      (st2, some root, w1 + w2 + 1)

theorem theorem_detLCPrefix_spec (B H : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hr : CanonRopeBounded st B r)
    (hH : natLog2 (ropeLen st r) + 1 ≤ H) :
    let res := detLCPrefix B st r k
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    IsCanonRope res.1 B res.2.1 ∧
    ropeFlatten res.1 res.2.1 = (ropeFlatten st r).take k ∧
    res.1.length ≤ st.length + opNodeBudget B H ∧
    res.2.2 ≤ opWorkBudget B H res.1.length := by
  cases r with
  | none =>
    unfold detLCPrefix; dsimp only
    exact ⟨hwf, hint, storeExtends_refl st, trivial, by simp [ropeFlatten], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
  | some u =>
    unfold detLCPrefix; dsimp only
    by_cases hk0 : k = 0
    · rw [if_pos (nat_beq_true hk0)]; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, trivial, by simp [ropeFlatten, hk0], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
    · rw [if_neg (nat_beq_ne hk0)]
      by_cases hle : nodeLen st u ≤ k
      · rw [if_pos hle]; dsimp only
        have hfl_len := nodeLen_eq_flatten_length st hwf u hr.1.1
        exact ⟨hwf, hint, storeExtends_refl st, hr.1,
          by simp only [ropeFlatten]; rw [List.take_of_length_le (by omega)], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
      · rw [if_neg hle]; dsimp only
        have hsp := splitLeftRoot_spec st B u k hwf hint hr (by omega) (by omega)
        rcases hc1 : splitLeftRoot st u k with ⟨st1, L0, w1⟩
        rw [hc1] at hsp; dsimp only at hsp ⊢
        rcases hsp with ⟨hwf1, hint1, hext1, hlen1, hL0_len, hLinv1, hL0_flat, hL0_syms, hw1⟩
        let w := (nodeFlatten st u).take k
        have hw_len : w.length = k := by
          have hfl_len := nodeLen_eq_flatten_length st hwf u hr.1.1
          simp only [w, List.length_take]; omega
        have hw_ne : w ≠ [] := by intro hnil; rw [hnil] at hw_len; simp at hw_len; omega
        have hlog_k : natLog2 k ≤ natLog2 (nodeLen st u) := natLog2_mono (by omega)
        simp only [ropeLen] at hH
        let fuel := natLog2 k + 1
        have hrep := reparseBuckets_spec B H fuel (some u) none w hw_ne st1 hwf1 hint1 L0 []
          hLinv1 (by omega) trivial (by simp)
          (by simpa [expandRightEven, expandRightOdd] using hL0_flat)
          (by simpa [expandRightEven, expandRightOdd] using hL0_syms)
          (by rw [hw_len]; omega)
        rcases hc2 : reparseBuckets B fuel st1 L0 [] with ⟨st2, root, w2⟩
        rw [hc2] at hrep; dsimp only at hrep ⊢
        rcases hrep with ⟨hwf2, hint2, hext2, hcr2, hflat2, hlen2, hw2⟩
        have hP_ge : H ≤ iterNodeBudget B H := by
          unfold iterNodeBudget; rw [Nat.mul_add, Nat.add_mul]; omega
        have hnb : st2.length ≤ st.length + opNodeBudget B H := by
          have h1 : (fuel + 1) * iterNodeBudget B H ≤ (H + 1) * iterNodeBudget B H :=
            Nat.mul_le_mul_right _ (by omega)
          unfold opNodeBudget; rw [show H + 2 = (H + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hwb : w1 + w2 + 1 ≤ opWorkBudget B H st2.length := by
          have hw1_le : w1 ≤ H * (st2.length + 16) :=
            Nat.le_trans hw1 (Nat.mul_le_mul (by omega) (by omega))
          have h1 : H * (st2.length + 16) ≤ iterWorkBudget B H st2.length := by
            unfold iterWorkBudget
            let P := iterNodeBudget B H
            have hHP : H ≤ P := hP_ge
            have h16P : 16 * H ≤ P * (st2.length + 1) := by
              have h16 : 16 * H ≤ P := by
                unfold P iterNodeBudget; rw [Nat.add_mul, Nat.mul_add]; omega
              exact Nat.le_trans h16 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left P (by omega : 1 ≤ st2.length + 1))
            have hmul : H * (st2.length + 16) = H * st2.length + 16 * H := by
              rw [Nat.mul_add, Nat.mul_comm H 16]
            have hHs : H * st2.length ≤ P * (st2.length + 1) := Nat.mul_le_mul hHP (by omega)
            have h50 : 50 * P * (st2.length + 1) = 50 * (P * (st2.length + 1)) := Nat.mul_assoc 50 P _
            change H * (st2.length + 16) ≤ 50 * P * (st2.length + 1) + 600 * P ^ 3
            omega
          have h2 : (fuel + 1) * (iterWorkBudget B H st2.length + 1) ≤ (H + 1) * (iterWorkBudget B H st2.length + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          unfold opWorkBudget
          rw [show H + 3 = (H + 1) + 2 by omega, Nat.add_mul]; omega
        exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, hcr2, hflat2, hnb, hwb⟩

def detLCSuffix (B : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat) : DetLCStore × DetLCRope × Nat :=
  match r with
  | none => (st, none, 1)
  | some v =>
    if k == 0 then (st, some v, 1)
    else if nodeLen st v ≤ k then (st, none, 1)
    else
      let (st1, R0, w1) := splitRightRoot st v k
      let fuel := natLog2 (nodeLen st v - k) + 1
      let (st2, root, w2) := reparseBuckets B fuel st1 [] R0
      (st2, some root, w1 + w2 + 1)

theorem theorem_detLCSuffix_spec (B H : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hr : CanonRopeBounded st B r)
    (hH : natLog2 (ropeLen st r) + 1 ≤ H) :
    let res := detLCSuffix B st r k
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    IsCanonRope res.1 B res.2.1 ∧
    ropeFlatten res.1 res.2.1 = (ropeFlatten st r).drop k ∧
    res.1.length ≤ st.length + opNodeBudget B H ∧
    res.2.2 ≤ opWorkBudget B H res.1.length := by
  cases r with
  | none =>
    unfold detLCSuffix; dsimp only
    exact ⟨hwf, hint, storeExtends_refl st, trivial, by simp [ropeFlatten], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
  | some v =>
    unfold detLCSuffix; dsimp only
    by_cases hk0 : k = 0
    · rw [if_pos (nat_beq_true hk0)]; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, hr.1, by simp [ropeFlatten, hk0], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
    · rw [if_neg (nat_beq_ne hk0)]
      by_cases hle : nodeLen st v ≤ k
      · rw [if_pos hle]; dsimp only
        have hfl_len := nodeLen_eq_flatten_length st hwf v hr.1.1
        exact ⟨hwf, hint, storeExtends_refl st, trivial,
          by simp only [ropeFlatten]; rw [List.drop_of_length_le (by omega)], Nat.le_add_right _ _, one_le_opWorkBudget B H st.length⟩
      · rw [if_neg hle]; dsimp only
        have hsp := splitRightRoot_spec st B v k hwf hint hr (by omega) (by omega)
        rcases hc1 : splitRightRoot st v k with ⟨st1, R0, w1⟩
        rw [hc1] at hsp; dsimp only at hsp ⊢
        rcases hsp with ⟨hwf1, hint1, hext1, hlen1, hR0_len, hRinv1, hR0_flat, hR0_syms, hw1⟩
        let w := (nodeFlatten st v).drop k
        have hw_len : w.length = nodeLen st v - k := by
          have hfl_len := nodeLen_eq_flatten_length st hwf v hr.1.1
          simp only [w, List.length_drop]; omega
        have hw_ne : w ≠ [] := by intro hnil; rw [hnil] at hw_len; simp at hw_len; omega
        have hlog_rem : natLog2 (nodeLen st v - k) ≤ natLog2 (nodeLen st v) := natLog2_mono (by omega)
        simp only [ropeLen] at hH
        let fuel := natLog2 (nodeLen st v - k) + 1
        have hrep := reparseBuckets_spec B H fuel none (some v) w hw_ne st1 hwf1 hint1 [] R0
          trivial (by simp) hRinv1 (by omega)
          (by simpa [expandLeftEven, expandLeftOdd] using hR0_flat)
          (by simpa [expandLeftEven, expandLeftOdd] using hR0_syms)
          (by rw [hw_len]; omega)
        rcases hc2 : reparseBuckets B fuel st1 [] R0 with ⟨st2, root, w2⟩
        rw [hc2] at hrep; dsimp only at hrep ⊢
        rcases hrep with ⟨hwf2, hint2, hext2, hcr2, hflat2, hlen2, hw2⟩
        have hP_ge : H ≤ iterNodeBudget B H := by
          unfold iterNodeBudget; rw [Nat.mul_add, Nat.add_mul]; omega
        have hnb : st2.length ≤ st.length + opNodeBudget B H := by
          have h1 : (fuel + 1) * iterNodeBudget B H ≤ (H + 1) * iterNodeBudget B H :=
            Nat.mul_le_mul_right _ (by omega)
          unfold opNodeBudget; rw [show H + 2 = (H + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
        have hle12 : st1.length ≤ st2.length := storeExtends_length_le hext2
        have hwb : w1 + w2 + 1 ≤ opWorkBudget B H st2.length := by
          have hw1_le : w1 ≤ H * (st2.length + 16) :=
            Nat.le_trans hw1 (Nat.mul_le_mul (by omega) (by omega))
          have h1 : H * (st2.length + 16) ≤ iterWorkBudget B H st2.length := by
            unfold iterWorkBudget
            let P := iterNodeBudget B H
            have hHP : H ≤ P := hP_ge
            have h16P : 16 * H ≤ P * (st2.length + 1) := by
              have h16 : 16 * H ≤ P := by
                unfold P iterNodeBudget; rw [Nat.add_mul, Nat.mul_add]; omega
              exact Nat.le_trans h16 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left P (by omega : 1 ≤ st2.length + 1))
            have hmul : H * (st2.length + 16) = H * st2.length + 16 * H := by
              rw [Nat.mul_add, Nat.mul_comm H 16]
            have hHs : H * st2.length ≤ P * (st2.length + 1) := Nat.mul_le_mul hHP (by omega)
            have h50 : 50 * P * (st2.length + 1) = 50 * (P * (st2.length + 1)) := Nat.mul_assoc 50 P _
            change H * (st2.length + 16) ≤ 50 * P * (st2.length + 1) + 600 * P ^ 3
            omega
          have h2 : (fuel + 1) * (iterWorkBudget B H st2.length + 1) ≤ (H + 1) * (iterWorkBudget B H st2.length + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          unfold opWorkBudget
          rw [show H + 3 = (H + 1) + 2 by omega, Nat.add_mul]; omega
        exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2, hcr2, hflat2, hnb, hwb⟩

def detLCSplit (B : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat) :
    DetLCStore × DetLCRope × DetLCRope × Nat :=
  let (st1, pref, w1) := detLCPrefix B st r k
  let (st2, suff, w2) := detLCSuffix B st1 r k
  (st2, pref, suff, w1 + w2 + 1)

theorem theorem_detLCSplit_spec (B H : Nat) (st : DetLCStore) (r : DetLCRope) (k : Nat)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (hr : CanonRopeBounded st B r)
    (hH : natLog2 (ropeLen st r) + 1 ≤ H) :
    let res := detLCSplit B st r k
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    IsCanonRope res.1 B res.2.1 ∧ IsCanonRope res.1 B res.2.2.1 ∧
    ropeFlatten res.1 res.2.1 = (ropeFlatten st r).take k ∧
    ropeFlatten res.1 res.2.2.1 = (ropeFlatten st r).drop k ∧
    res.1.length ≤ st.length + 2 * opNodeBudget B H ∧
    res.2.2.2 ≤ 2 * opWorkBudget B H res.1.length + 1 := by
  unfold detLCSplit
  have hp := theorem_detLCPrefix_spec B H st r k hwf hint hr hH
  rcases hc1 : detLCPrefix B st r k with ⟨st1, pref, w1⟩
  rw [hc1] at hp; dsimp only at hp ⊢
  rcases hp with ⟨hwf1, hint1, hext1, hcr_p1, hfl_p1, hlen1, hw1⟩
  have hr1 := canonRopeBounded_extends hwf hext1 hr
  have hlen_r1 : ropeLen st1 r = ropeLen st r := ropeLen_extends hext1 (by cases r with | none => trivial | some _ => exact hr.1)
  have hs := theorem_detLCSuffix_spec B H st1 r k hwf1 hint1 hr1 (by rw [hlen_r1]; exact hH)
  rcases hc2 : detLCSuffix B st1 r k with ⟨st2, suff, w2⟩
  rw [hc2] at hs; dsimp only at hs ⊢
  rcases hs with ⟨hwf2, hint2, hext2, hcr_s2, hfl_s2, hlen2, hw2⟩
  have hfl_r1 : ropeFlatten st1 r = ropeFlatten st r :=
    ropeFlatten_extends hwf hext1 (by cases r with | none => trivial | some _ => exact hr.1)
  have hw1_mono : w1 ≤ opWorkBudget B H st2.length :=
    Nat.le_trans hw1 (opWorkBudget_mono (storeExtends_length_le hext2))
  exact ⟨hwf2, hint2, storeExtends_trans hext1 hext2,
    isCanonRope_extends hwf1 hext2 hcr_p1, hcr_s2,
    by rw [ropeFlatten_extends hwf1 hext2 hcr_p1, hfl_p1],
    by rw [hfl_s2, hfl_r1], by omega, by omega⟩

/-! ### Exact Constructive Longest Common Prefix (`listLCPNat` & `detLCLCP`) -/

def listLCPNat : List Nat → List Nat → Nat
  | a :: as, b :: bs => if a == b then 1 + listLCPNat as bs else 0
  | _, _ => 0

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

theorem listLCPNat_take_eq_iff (a b : List Nat) (k : Nat) (hk1 : k ≤ a.length) (hk2 : k ≤ b.length) :
    a.take k = b.take k ↔ k ≤ listLCPNat a b := by
  induction a generalizing b k with
  | nil =>
    have hk0 : k = 0 := by simp only [List.length_nil] at hk1; omega
    subst hk0; simp [listLCPNat]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases b with
      | nil => exact False.elim (by simp only [List.length_nil] at hk2; omega)
      | cons y ys =>
        simp only [List.take_succ_cons, List.cons.injEq]
        unfold listLCPNat
        by_cases hxy : x = y
        · rw [if_pos (nat_beq_true hxy)]
          simp only [hxy, true_and]
          rw [ih ys k' (by simp only [List.length_cons] at hk1; omega) (by simp only [List.length_cons] at hk2; omega)]
          constructor <;> intro h <;> omega
        · rw [if_neg (nat_beq_ne hxy)]
          constructor
          · intro h; exact False.elim (hxy h.1)
          · intro h; exact False.elim (by omega)

/-- Binary-search LCP on canonical `DetLCRope`s using ONLY `detLCPrefix` + `O(1)` canonical ID comparison `==`! -/
def lcpBinSearch (B : Nat) :
    Nat → DetLCStore → DetLCRope → DetLCRope → Nat → Nat → DetLCStore × Nat × Nat
  | 0, st, _, _, lo, _ => (st, lo, 1)
  | steps + 1, st, r1, r2, lo, hi =>
    if hi ≤ lo then (st, lo, 1)
    else
      let mid := (lo + hi + 1) / 2
      let (st1, p1, w1) := detLCPrefix B st r1 mid
      let (st2, p2, w2) := detLCPrefix B st1 r2 mid
      if p1 == p2 then
        let (st3, ans, w3) := lcpBinSearch B steps st2 r1 r2 mid hi
        (st3, ans, w1 + w2 + w3 + 1)
      else
        let (st3, ans, w3) := lcpBinSearch B steps st2 r1 r2 lo (mid - 1)
        (st3, ans, w1 + w2 + w3 + 1)

theorem lcpBinSearch_spec (B H : Nat) (r1 r2 : DetLCRope) :
    ∀ (steps : Nat) (st : DetLCStore) (lo hi : Nat),
      StoreWF st → StoreInterned st →
      CanonRopeBounded st B r1 → CanonRopeBounded st B r2 →
      natLog2 (ropeLen st r1) + 1 ≤ H →
      natLog2 (ropeLen st r2) + 1 ≤ H →
      lo ≤ listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) →
      listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) ≤ hi →
      hi ≤ min (ropeLen st r1) (ropeLen st r2) →
      hi - lo < 2 ^ steps →
      let res := lcpBinSearch B steps st r1 r2 lo hi
      StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
      res.2.1 = listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) ∧
      res.1.length ≤ st.length + 2 * steps * opNodeBudget B H ∧
      res.2.2 ≤ steps * (2 * opWorkBudget B H res.1.length + 1) + 1 := by
  intro steps
  induction steps with
  | zero =>
    intro st lo hi hwf hint h1 h2 _ _ hlo hhi _ hspan
    unfold lcpBinSearch; dsimp only
    simp only [Nat.pow_zero] at hspan
    refine ⟨hwf, hint, storeExtends_refl st, by omega, by simp, by simp⟩
  | succ s ih =>
    intro st lo hi hwf hint h1 h2 hH1 hH2 hlo hhi hhim hspan
    unfold lcpBinSearch; dsimp only
    by_cases hdone : hi ≤ lo
    · rw [if_pos hdone]; dsimp only
      exact ⟨hwf, hint, storeExtends_refl st, by omega, Nat.le_add_right _ _, by omega⟩
    · rw [if_neg hdone]
      let mid := (lo + hi + 1) / 2
      have hmid_gt : lo < mid := by omega
      have hmid_le : mid ≤ hi := by omega
      have hcr1_base : IsCanonRope st B r1 := by cases r1 with | none => trivial | some _ => exact h1.1
      have hcr2_base : IsCanonRope st B r2 := by cases r2 with | none => trivial | some _ => exact h2.1
      have hp1 := theorem_detLCPrefix_spec B H st r1 mid hwf hint h1 hH1
      rcases hc1 : detLCPrefix B st r1 mid with ⟨st1, p1, w1⟩
      rw [hc1] at hp1; dsimp only at hp1 ⊢
      rcases hp1 with ⟨hwf1, hint1, hext1, hcr_p1, hfl_p1, hlen1, hw1⟩
      have h2_1 := canonRopeBounded_extends hwf hext1 h2
      have hlen2_1 : ropeLen st1 r2 = ropeLen st r2 := ropeLen_extends hext1 hcr2_base
      have hp2 := theorem_detLCPrefix_spec B H st1 r2 mid hwf1 hint1 h2_1 (by rw [hlen2_1]; exact hH2)
      rcases hc2 : detLCPrefix B st1 r2 mid with ⟨st2, p2, w2⟩
      rw [hc2] at hp2; dsimp only at hp2 ⊢
      rcases hp2 with ⟨hwf2, hint2, hext2, hcr_p2, hfl_p2, hlen2, hw2⟩
      have hext02 := storeExtends_trans hext1 hext2
      have h1_2 := canonRopeBounded_extends hwf hext02 h1
      have h2_2 := canonRopeBounded_extends hwf hext02 h2
      have hfl1_2 : ropeFlatten st2 r1 = ropeFlatten st r1 := ropeFlatten_extends hwf hext02 hcr1_base
      have hfl2_2 : ropeFlatten st2 r2 = ropeFlatten st r2 := ropeFlatten_extends hwf hext02 hcr2_base
      have hlen1_2 : ropeLen st2 r1 = ropeLen st r1 := ropeLen_extends hext02 hcr1_base
      have hlen2_2 : ropeLen st2 r2 = ropeLen st r2 := ropeLen_extends hext02 hcr2_base
      have hfl_p1_2 : ropeFlatten st2 p1 = (ropeFlatten st r1).take mid := by
        rw [ropeFlatten_extends hwf1 hext2 hcr_p1, hfl_p1]
      have hfl_p2_2 : ropeFlatten st2 p2 = (ropeFlatten st r2).take mid := by
        rw [hfl_p2, ropeFlatten_extends hwf hext1 hcr2_base]
      have hcr_p1_2 := isCanonRope_extends hwf1 hext2 hcr_p1
      have hlen_fl1 := ropeLen_eq_flatten_length hwf hcr1_base
      have hlen_fl2 := ropeLen_eq_flatten_length hwf hcr2_base
      have hmid_iff : p1 = p2 ↔ mid ≤ listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) := by
        rw [← theorem_canonRope_unique hwf2 hint2 hcr_p1_2 hcr_p2, hfl_p1_2, hfl_p2_2]
        exact listLCPNat_take_eq_iff (ropeFlatten st r1) (ropeFlatten st r2) mid (by omega) (by omega)
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      by_cases heq : p1 = p2
      · rw [if_pos (optNat_beq_true heq)]; dsimp only
        have hmid_le_lcp := hmid_iff.mp heq
        clear hmid_iff
        have hsub := ih st2 mid hi hwf2 hint2 h1_2 h2_2 (by rw [hlen1_2]; exact hH1)
          (by rw [hlen2_2]; exact hH2) (by rw [hfl1_2, hfl2_2]; exact hmid_le_lcp)
          (by rw [hfl1_2, hfl2_2]; exact hhi) (by rw [hlen1_2, hlen2_2]; exact hhim) (by omega)
        rcases hc3 : lcpBinSearch B s st2 r1 r2 mid hi with ⟨st3, ans, w3⟩
        rw [hc3] at hsub; dsimp only at hsub ⊢
        rcases hsub with ⟨hwf3, hint3, hext3, hans3, hlen3, hw3⟩
        have hw1_m : w1 ≤ opWorkBudget B H st3.length :=
          Nat.le_trans hw1 (opWorkBudget_mono (storeExtends_length_le (storeExtends_trans hext2 hext3)))
        have hw2_m : w2 ≤ opWorkBudget B H st3.length :=
          Nat.le_trans hw2 (opWorkBudget_mono (storeExtends_length_le hext3))
        have hn_mul : 2 * (s + 1) * opNodeBudget B H = 2 * s * opNodeBudget B H + 2 * opNodeBudget B H := by
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.add_mul]
        have hw_mul : (s + 1) * (2 * opWorkBudget B H st3.length + 1) =
                      s * (2 * opWorkBudget B H st3.length + 1) + (2 * opWorkBudget B H st3.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        exact ⟨hwf3, hint3, storeExtends_trans hext02 hext3, by rw [hans3, hfl1_2, hfl2_2], by omega, by omega⟩
      · rw [if_neg (optNat_beq_ne heq)]; dsimp only
        have hlcp_lt : listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) < mid := by
          by_cases h : listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) < mid
          · exact h
          · exact False.elim (heq (hmid_iff.mpr (by omega)))
        clear hmid_iff
        have hsub := ih st2 lo (mid - 1) hwf2 hint2 h1_2 h2_2 (by rw [hlen1_2]; exact hH1)
          (by rw [hlen2_2]; exact hH2) (by rw [hfl1_2, hfl2_2]; exact hlo)
          (by rw [hfl1_2, hfl2_2]; omega) (by rw [hlen1_2, hlen2_2]; omega) (by omega)
        rcases hc3 : lcpBinSearch B s st2 r1 r2 lo (mid - 1) with ⟨st3, ans, w3⟩
        rw [hc3] at hsub; dsimp only at hsub ⊢
        rcases hsub with ⟨hwf3, hint3, hext3, hans3, hlen3, hw3⟩
        have hw1_m : w1 ≤ opWorkBudget B H st3.length :=
          Nat.le_trans hw1 (opWorkBudget_mono (storeExtends_length_le (storeExtends_trans hext2 hext3)))
        have hw2_m : w2 ≤ opWorkBudget B H st3.length :=
          Nat.le_trans hw2 (opWorkBudget_mono (storeExtends_length_le hext3))
        have hn_mul : 2 * (s + 1) * opNodeBudget B H = 2 * s * opNodeBudget B H + 2 * opNodeBudget B H := by
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.add_mul]
        have hw_mul : (s + 1) * (2 * opWorkBudget B H st3.length + 1) =
                      s * (2 * opWorkBudget B H st3.length + 1) + (2 * opWorkBudget B H st3.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        exact ⟨hwf3, hint3, storeExtends_trans hext02 hext3, by rw [hans3, hfl1_2, hfl2_2], by omega, by omega⟩

def lcpNodeBudget (B H : Nat) : Nat := 2 * H * opNodeBudget B H
def lcpWorkBudget (B H S : Nat) : Nat := H * (2 * opWorkBudget B H S + 1) + 1

def detLCLCP (B : Nat) (st : DetLCStore) (r1 r2 : DetLCRope) : DetLCStore × Nat × Nat :=
  let m := min (ropeLen st r1) (ropeLen st r2)
  lcpBinSearch B (natLog2 m + 1) st r1 r2 0 m

/-- **Headline Dynamic `DetLC` LCP Theorem (`theorem_detLCLCP_spec` — ZERO `Classical.choice`!)**:
    Computes the EXACT longest common prefix of two arbitrary canonical `DetLCRope`s without ever
    flattening them, in `O(poly(B, H, |st|))` deterministic RAM steps (`H ≤ log₂ M + 1`)! -/
theorem theorem_detLCLCP_spec (B H : Nat) (st : DetLCStore) (r1 r2 : DetLCRope)
    (hwf : StoreWF st) (hint : StoreInterned st)
    (h1 : CanonRopeBounded st B r1) (h2 : CanonRopeBounded st B r2)
    (hH1 : natLog2 (ropeLen st r1) + 1 ≤ H)
    (hH2 : natLog2 (ropeLen st r2) + 1 ≤ H) :
    let res := detLCLCP B st r1 r2
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    res.2.1 = listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) ∧
    res.1.length ≤ st.length + lcpNodeBudget B H ∧
    res.2.2 ≤ lcpWorkBudget B H res.1.length := by
  unfold detLCLCP
  let m := min (ropeLen st r1) (ropeLen st r2)
  have hcr1 : IsCanonRope st B r1 := by cases r1 with | none => trivial | some _ => exact h1.1
  have hcr2 : IsCanonRope st B r2 := by cases r2 with | none => trivial | some _ => exact h2.1
  have hl1 := ropeLen_eq_flatten_length hwf hcr1
  have hl2 := ropeLen_eq_flatten_length hwf hcr2
  have hlcp_le : listLCPNat (ropeFlatten st r1) (ropeFlatten st r2) ≤ m := by
    have a := listLCPNat_le_left (ropeFlatten st r1) (ropeFlatten st r2)
    have b := listLCPNat_le_right (ropeFlatten st r1) (ropeFlatten st r2)
    omega
  have hsub := lcpBinSearch_spec B H r1 r2 (natLog2 m + 1) st 0 m hwf hint h1 h2 hH1 hH2
    (Nat.zero_le _) hlcp_le (Nat.le_refl _) (by simp [Nat.sub_zero]; exact natLog2_pow_bound m)
  rcases hc : lcpBinSearch B (natLog2 m + 1) st r1 r2 0 m with ⟨st', ans, w⟩
  rw [hc] at hsub; dsimp only at hsub ⊢
  rcases hsub with ⟨hwf', hint', hext', hans', hlen', hw'⟩
  have hsteps_le : natLog2 m + 1 ≤ H := by
    have h1 : natLog2 m ≤ natLog2 (ropeLen st r1) := natLog2_mono (Nat.min_le_left (ropeLen st r1) (ropeLen st r2))
    omega
  have hnb : 2 * (natLog2 m + 1) * opNodeBudget B H ≤ lcpNodeBudget B H :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsteps_le)
  have hwb : (natLog2 m + 1) * (2 * opWorkBudget B H st'.length + 1) + 1 ≤ lcpWorkBudget B H st'.length :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hsteps_le) 1
  exact ⟨hwf', hint', hext', hans', by omega, Nat.le_trans hw' hwb⟩

/-! ============================================================================
    SECTION 3: World's First Standalone Zero-`Classical.choice` Proof of
               Lohrey's Theorem `CompWP(F_2) ∈ P` on Dynamic `DetLCRope`
    ============================================================================ -/

/-! ### Part 3.1: Free Group `F_2 = <a, b>`, Canonical Reduction, & `Nat` Encoding -/

/-- Free group `F_2 = <a, b>` generator literals (`a, a⁻¹, b, b⁻¹`). -/
inductive F2Lit where
  | aPos | aNeg | bPos | bNeg
deriving DecidableEq, Repr

def invLit : F2Lit → F2Lit
  | .aPos => .aNeg
  | .aNeg => .aPos
  | .bPos => .bNeg
  | .bNeg => .bPos

def sigmaLit : F2Lit → F2Lit
  | .aPos => .aPos
  | .aNeg => .aNeg
  | .bPos => .bNeg
  | .bNeg => .bPos

def invF2Word (w : List F2Lit) : List F2Lit := (w.map invLit).reverse
def sigmaF2Word (w : List F2Lit) : List F2Lit := w.map sigmaLit

def reduceF2Step : F2Lit → List F2Lit → List F2Lit
  | x, [] => [x]
  | x, y :: ys => if invLit x = y then ys else x :: y :: ys

def reduceF2 : List F2Lit → List F2Lit
  | [] => []
  | x :: xs => reduceF2Step x (reduceF2 xs)

def F2Eq (u v : List F2Lit) : Prop := reduceF2 u = reduceF2 v

instance : DecidableRel F2Eq := fun u v =>
  inferInstanceAs (Decidable (reduceF2 u = reduceF2 v))

theorem invLit_invLit (x : F2Lit) : invLit (invLit x) = x := by cases x <;> rfl
theorem sigmaLit_sigmaLit (x : F2Lit) : sigmaLit (sigmaLit x) = x := by cases x <;> rfl
theorem sigmaLit_invLit (x : F2Lit) : sigmaLit (invLit x) = invLit (sigmaLit x) := by cases x <;> rfl

/-- Exact reduced-word `F_2` predicate (no adjacent inverse pair). -/
def IsF2Reduced : List F2Lit → Prop
  | [] => True
  | [_] => True
  | x :: y :: tl => invLit x ≠ y ∧ IsF2Reduced (y :: tl)

private theorem reduceF2Step_isReduced (x : F2Lit) (ys : List F2Lit) (h : IsF2Reduced ys) :
    IsF2Reduced (reduceF2Step x ys) := by
  cases ys with
  | nil => trivial
  | cons y tl =>
    simp only [reduceF2Step]
    by_cases hxy : invLit x = y
    · subst hxy; simp only [ite_true]
      cases tl with
      | nil => trivial
      | cons z zs => exact h.2
    · simp only [hxy, ite_false]; exact ⟨hxy, h⟩

theorem reduceF2_isReduced (u : List F2Lit) : IsF2Reduced (reduceF2 u) := by
  induction u with
  | nil => trivial
  | cons x xs ih => exact reduceF2Step_isReduced x (reduceF2 xs) ih

theorem reduceF2_of_isF2Reduced (u : List F2Lit) (hu : IsF2Reduced u) : reduceF2 u = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y tl =>
      rw [reduceF2, ih hu.2, reduceF2Step, if_neg hu.1]

private theorem reduceF2Step_cancel (x : F2Lit) (ys : List F2Lit) (hys : IsF2Reduced ys) :
    reduceF2Step x (reduceF2Step (invLit x) ys) = ys := by
  cases ys with
  | nil => simp [reduceF2Step]
  | cons y tl =>
    simp only [reduceF2Step]
    by_cases h : invLit (invLit x) = y
    · rw [invLit_invLit] at h; subst h
      simp only [invLit_invLit, ite_true]
      cases tl with
      | nil => rfl
      | cons z zs =>
        have hxz : invLit x ≠ z := hys.1
        simp [hxz]
    · rw [invLit_invLit] at h
      simp only [invLit_invLit, h, ite_false, ite_true]

theorem reduceF2_append_left (u v : List F2Lit) :
    reduceF2 (u ++ v) = reduceF2 (reduceF2 u ++ v) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, reduceF2]
    rw [ih]
    generalize reduceF2 xs = r
    cases r with
    | nil => simp [reduceF2Step, reduceF2]
    | cons y tl =>
      simp only [reduceF2Step]
      by_cases h : invLit x = y
      · subst h
        simp only [ite_true, List.cons_append, reduceF2]
        exact reduceF2Step_cancel x (reduceF2 (tl ++ v)) (reduceF2_isReduced (tl ++ v))
      · simp only [h, ite_false, List.cons_append, reduceF2]; rfl

theorem reduceF2_idem (u : List F2Lit) : reduceF2 (reduceF2 u) = reduceF2 u := by
  have h := reduceF2_append_left u []
  simpa using h.symm

theorem reduceF2_append_right (u v : List F2Lit) :
    reduceF2 (u ++ v) = reduceF2 (u ++ reduceF2 v) := by
  induction u with
  | nil => exact (reduceF2_idem v).symm
  | cons x xs ih => simp only [List.cons_append, reduceF2, ih]

theorem reduceF2_sigma (w : List F2Lit) :
    reduceF2 (sigmaF2Word w) = sigmaF2Word (reduceF2 w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [sigmaF2Word, List.map_cons, reduceF2]
    change reduceF2Step (sigmaLit x) (reduceF2 (sigmaF2Word xs)) = sigmaF2Word (reduceF2Step x (reduceF2 xs))
    rw [ih]
    cases h : reduceF2 xs with
    | nil => rfl
    | cons y tl =>
      simp only [sigmaF2Word, List.map_cons, reduceF2Step]
      by_cases hxy : invLit x = y
      · subst hxy
        have hs : invLit (sigmaLit x) = sigmaLit (invLit x) := (sigmaLit_invLit x).symm
        simp [hs]
      · have hs : invLit (sigmaLit x) ≠ sigmaLit y := by
          intro hc; apply hxy
          have h1 : sigmaLit (invLit (sigmaLit x)) = sigmaLit (sigmaLit y) := congrArg sigmaLit hc
          rw [← sigmaLit_invLit, sigmaLit_sigmaLit, sigmaLit_sigmaLit] at h1
          exact h1
        simp [hxy, hs]

theorem reduceF2_mul_inv (u : List F2Lit) : reduceF2 (u ++ invF2Word u) = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    unfold invF2Word at ih ⊢
    simp only [List.map_cons, List.reverse_cons, List.cons_append, ← List.append_assoc, reduceF2]
    rw [reduceF2_append_left (xs ++ (xs.map invLit).reverse) [invLit x], ih]
    simp [reduceF2, reduceF2Step]

theorem invF2Word_invF2Word (w : List F2Lit) : invF2Word (invF2Word w) = w := by
  unfold invF2Word
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have h : invLit ∘ invLit = id := funext invLit_invLit
  simp [h]

theorem invF2Word_append (u v : List F2Lit) : invF2Word (u ++ v) = invF2Word v ++ invF2Word u := by
  simp [invF2Word, List.map_append, List.reverse_append]

theorem invF2Word_length (w : List F2Lit) : (invF2Word w).length = w.length := by
  simp [invF2Word]

theorem sigmaF2Word_sigmaF2Word (w : List F2Lit) : sigmaF2Word (sigmaF2Word w) = w := by
  unfold sigmaF2Word
  rw [List.map_map]
  have h : sigmaLit ∘ sigmaLit = id := funext sigmaLit_sigmaLit
  simp [h]

theorem sigmaF2Word_append (u v : List F2Lit) :
    sigmaF2Word (u ++ v) = sigmaF2Word u ++ sigmaF2Word v := by
  simp [sigmaF2Word, List.map_append]

theorem sigmaF2Word_invF2Word (w : List F2Lit) :
    sigmaF2Word (invF2Word w) = invF2Word (sigmaF2Word w) := by
  unfold sigmaF2Word invF2Word
  rw [List.map_reverse, List.map_map, List.map_map]
  have h : sigmaLit ∘ invLit = invLit ∘ sigmaLit := funext sigmaLit_invLit
  rw [h]

theorem sigmaF2Word_length (w : List F2Lit) : (sigmaF2Word w).length = w.length := by
  simp [sigmaF2Word]

theorem sigmaF2Word_take (k : Nat) (w : List F2Lit) :
    (sigmaF2Word w).take k = sigmaF2Word (w.take k) := by
  simp [sigmaF2Word, List.map_take]

theorem sigmaF2Word_drop (k : Nat) (w : List F2Lit) :
    (sigmaF2Word w).drop k = sigmaF2Word (w.drop k) := by
  simp [sigmaF2Word, List.map_drop]

theorem f2Eq_iff_mul_inv_nil (u v : List F2Lit) :
    F2Eq u v ↔ F2Eq (u ++ invF2Word v) [] := by
  unfold F2Eq
  constructor
  · intro h
    rw [reduceF2_append_left, h, ← reduceF2_append_left, reduceF2_mul_inv]; rfl
  · intro h
    have h0 : reduceF2 (u ++ invF2Word v) = [] := h
    have h1 : reduceF2 (u ++ invF2Word v ++ v) = reduceF2 v := by
      rw [reduceF2_append_left, h0]; rfl
    have h2 : reduceF2 (u ++ (invF2Word v ++ v)) = reduceF2 u := by
      have hvv : reduceF2 (invF2Word v ++ v) = [] := by
        have hm := reduceF2_mul_inv (invF2Word v)
        rwa [invF2Word_invF2Word] at hm
      rw [reduceF2_append_right, hvv, List.append_nil]
    rw [List.append_assoc] at h1
    rw [← h2, h1]

theorem reduceF2_length_le (w : List F2Lit) : (reduceF2 w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [reduceF2, List.length_cons]
    cases h : reduceF2 xs with
    | nil => simp [reduceF2Step]
    | cons y ys =>
      rw [h] at ih
      simp only [reduceF2Step]
      by_cases hxy : invLit x = y
      · rw [if_pos hxy]; simp at ih ⊢; omega
      · rw [if_neg hxy]; simp at ih ⊢; omega

theorem isF2Reduced_take (k : Nat) (w : List F2Lit) (hw : IsF2Reduced w) :
    IsF2Reduced (w.take k) := by
  induction w generalizing k with
  | nil => simp; trivial
  | cons x xs ih =>
    cases k with
    | zero => simp; trivial
    | succ k' =>
      cases xs with
      | nil => simp; trivial
      | cons y ys =>
        cases k' with
        | zero => simp; trivial
        | succ k'' =>
          simp only [List.take_succ_cons, IsF2Reduced]
          exact ⟨hw.1, ih (k'' + 1) hw.2⟩

theorem isF2Reduced_drop (k : Nat) (w : List F2Lit) (hw : IsF2Reduced w) :
    IsF2Reduced (w.drop k) := by
  induction k generalizing w with
  | zero => exact hw
  | succ k' ih =>
    cases w with
    | nil => trivial
    | cons x xs =>
      simp only [List.drop_succ_cons]
      have hxs : IsF2Reduced xs := by
        cases xs with
        | nil => trivial
        | cons _ _ => exact hw.2
      exact ih xs hxs

theorem isF2Reduced_append_of_boundary (u v : List F2Lit)
    (hu : IsF2Reduced u) (hv : IsF2Reduced v)
    (hbd : ∀ a b, u.getLast? = some a → v.head? = some b → invLit a ≠ b) :
    IsF2Reduced (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => trivial
      | cons b bs =>
        simp only [List.cons_append, List.nil_append, IsF2Reduced]
        exact ⟨hbd x b rfl rfl, hv⟩
    | cons y ys =>
      simp only [List.cons_append, IsF2Reduced]
      refine ⟨hu.1, ih hu.2 fun a b ha hb => hbd a b ?_ hb⟩
      simpa [List.getLast?_cons_cons] using ha

theorem invF2Word_drop (w : List F2Lit) (c : Nat) (_ : c ≤ w.length) :
    invF2Word (w.drop c) = (invF2Word w).take (w.length - c) := by
  have hlen : (invF2Word (w.drop c)).length = w.length - c := by
    rw [invF2Word_length, List.length_drop]
  have h1 : (invF2Word (w.take c ++ w.drop c)).take (w.length - c) = invF2Word (w.drop c) := by
    rw [invF2Word_append, List.take_append_of_le_length (by omega), ← hlen, List.take_length]
  rw [List.take_append_drop] at h1
  exact h1.symm

theorem invF2Word_take_right (w : List F2Lit) (c : Nat) (hc : c ≤ w.length) :
    invF2Word (w.take (w.length - c)) = (invF2Word w).drop c := by
  let a := invF2Word (w.drop (w.length - c))
  let b := invF2Word (w.take (w.length - c))
  have hlen : a.length = c := by simp only [a, invF2Word_length, List.length_drop]; omega
  have h1 : (invF2Word (w.take (w.length - c) ++ w.drop (w.length - c))).drop c = b := by
    rw [invF2Word_append]
    change (a ++ b).drop c = b
    rw [List.drop_append, ← hlen, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
  rw [List.take_append_drop] at h1
  exact h1.symm

theorem invF2Word_drop_right (w : List F2Lit) (c : Nat) (hc : c ≤ w.length) :
    invF2Word (w.drop (w.length - c)) = (invF2Word w).take c := by
  let a := invF2Word (w.drop (w.length - c))
  let b := invF2Word (w.take (w.length - c))
  have hlen : a.length = c := by simp only [a, invF2Word_length, List.length_drop]; omega
  have h1 : (invF2Word (w.take (w.length - c) ++ w.drop (w.length - c))).take c = a := by
    rw [invF2Word_append]
    change (a ++ b).take c = a
    rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
  rw [List.take_append_drop] at h1
  exact h1.symm

/-- Injective encoding of `F_2` literals into `Nat` (`0, 1, 2, 3`) for `DetLCRope`. -/
def encF2Lit : F2Lit → Nat
  | .aPos => 0
  | .aNeg => 1
  | .bPos => 2
  | .bNeg => 3

def encF2Word (w : List F2Lit) : List Nat := w.map encF2Lit

theorem encF2Lit_inj {x y : F2Lit} (h : encF2Lit x = encF2Lit y) : x = y := by
  cases x <;> cases y <;> simp [encF2Lit] at h ⊢

theorem encF2Word_inj {u v : List F2Lit} (h : encF2Word u = encF2Word v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [encF2Word] at h
  | cons x xs ih =>
    cases v with
    | nil => simp [encF2Word] at h
    | cons y ys =>
      simp only [encF2Word, List.map_cons, List.cons.injEq] at h
      rw [encF2Lit_inj h.1, ih h.2]

theorem encF2Word_length (w : List F2Lit) : (encF2Word w).length = w.length := by
  simp [encF2Word]

theorem encF2Word_append (u v : List F2Lit) : encF2Word (u ++ v) = encF2Word u ++ encF2Word v := by
  simp [encF2Word, List.map_append]

theorem encF2Word_take (k : Nat) (w : List F2Lit) : (encF2Word w).take k = encF2Word (w.take k) := by
  simp [encF2Word, List.map_take]

theorem encF2Word_drop (k : Nat) (w : List F2Lit) : (encF2Word w).drop k = encF2Word (w.drop k) := by
  simp [encF2Word, List.map_drop]

/-! ### Part 3.2: Exact Free-Group Cancellation-via-LCP Theorem -/

private theorem getLast?_eq_some_split {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) :
    ∃ init : List α, l = init ++ [a] := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      exact ⟨[], by simp [h]⟩
    | cons y ys =>
      simp only [List.getLast?_cons_cons] at h
      rcases ih h with ⟨init, hinit⟩
      exact ⟨x :: init, by simp [hinit]⟩

private theorem head?_eq_some_split {α : Type} {l : List α} {b : α} (h : l.head? = some b) :
    ∃ tail : List α, l = b :: tail := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨xs, by rw [h]⟩

/-- **Exact Free-Group Cancellation-via-LCP Law (`theorem_f2_reduce_append_via_lcp` — ZERO `Classical.choice`!)**:
    For ANY two freely reduced `F_2` words `u, v`, letting `c := listLCPNat (encF2Word (invF2Word u)) (encF2Word v)`:
    1. `c ≤ u.length ∧ c ≤ v.length`;
    2. `u.take (u.length - c) ++ v.drop c` is freely reduced and equals `reduceF2 (u ++ v)`;
    3. All 4 components `(fwd, revInv, sig, sigRevInv)` of `reduceF2 (u ++ v)` are exact cut-and-concats
       of the corresponding components of `u` and `v` at `(u.length - c, c)` and `(v.length - c, c)`! -/
theorem theorem_f2_reduce_append_via_lcp (u v : List F2Lit)
    (hu : IsF2Reduced u) (hv : IsF2Reduced v) :
    let c := listLCPNat (encF2Word (invF2Word u)) (encF2Word v)
    c ≤ u.length ∧ c ≤ v.length ∧
    IsF2Reduced (u.take (u.length - c) ++ v.drop c) ∧
    reduceF2 (u ++ v) = u.take (u.length - c) ++ v.drop c ∧
    invF2Word (reduceF2 (u ++ v)) = (invF2Word v).take (v.length - c) ++ (invF2Word u).drop c ∧
    sigmaF2Word (reduceF2 (u ++ v)) = (sigmaF2Word u).take (u.length - c) ++ (sigmaF2Word v).drop c ∧
    sigmaF2Word (invF2Word (reduceF2 (u ++ v))) =
      (sigmaF2Word (invF2Word v)).take (v.length - c) ++ (sigmaF2Word (invF2Word u)).drop c := by
  dsimp only
  let c := listLCPNat (encF2Word (invF2Word u)) (encF2Word v)
  have hcu : c ≤ u.length := by
    have h := listLCPNat_le_left (encF2Word (invF2Word u)) (encF2Word v)
    rw [encF2Word_length, invF2Word_length] at h; exact h
  have hcv : c ≤ v.length := by
    have h := listLCPNat_le_right (encF2Word (invF2Word u)) (encF2Word v)
    rw [encF2Word_length] at h; exact h
  let u1 := u.take (u.length - c)
  let u2 := u.drop (u.length - c)
  let v1 := v.take c
  let v2 := v.drop c
  have hu_sp : u = u1 ++ u2 := (List.take_append_drop (u.length - c) u).symm
  have hv_sp : v = v1 ++ v2 := (List.take_append_drop c v).symm
  have hu2_len : u2.length = c := by simp only [u2, List.length_drop]; omega
  have hv1_len : v1.length = c := by simp only [v1, List.length_take]; omega
  have htake_c : (invF2Word u).take c = v1 := by
    have henc : (encF2Word (invF2Word u)).take c = (encF2Word v).take c :=
      (listLCPNat_take_eq_iff (encF2Word (invF2Word u)) (encF2Word v) c
        (by rw [encF2Word_length, invF2Word_length]; exact hcu)
        (by rw [encF2Word_length]; exact hcv)).mpr (Nat.le_refl c)
    rw [encF2Word_take, encF2Word_take] at henc
    exact encF2Word_inj henc
  have hu2_inv : invF2Word u2 = v1 := by
    rw [invF2Word_drop_right u c hcu]; exact htake_c
  have hu2_eq : u2 = invF2Word v1 := by
    rw [← hu2_inv, invF2Word_invF2Word]
  have hred_res : IsF2Reduced (u1 ++ v2) := by
    apply isF2Reduced_append_of_boundary u1 v2 (isF2Reduced_take _ u hu) (isF2Reduced_drop _ v hv)
    intro a b ha hb
    intro hinv_eq
    rcases getLast?_eq_some_split ha with ⟨init, hinit⟩
    rcases head?_eq_some_split hb with ⟨tail, htail⟩
    have hu1_pos : 1 ≤ u1.length := by rw [hinit]; simp
    have hv2_pos : 1 ≤ v2.length := by rw [htail]; simp
    have hc_lt_u : c + 1 ≤ u.length := by
      have hlen : u1.length = u.length - c := by simp only [u1, List.length_take]; omega
      omega
    have hc_lt_v : c + 1 ≤ v.length := by
      have hlen : v2.length = v.length - c := by simp only [v2, List.length_drop]
      omega
    have hinv_u_take : (invF2Word u).take (c + 1) = invF2Word u2 ++ [invLit a] := by
      have hu_dec : u = init ++ ([a] ++ u2) := by rw [hu_sp, hinit, List.append_assoc]
      rw [hu_dec, invF2Word_append, invF2Word_append]
      have h1 : invF2Word [a] = [invLit a] := rfl
      rw [h1]
      have hlen : (invF2Word u2 ++ [invLit a]).length = c + 1 := by
        simp [invF2Word_length, hu2_len]
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have hv_take : v.take (c + 1) = v1 ++ [b] := by
      have hv_dec : v = (v1 ++ [b]) ++ tail := by rw [hv_sp, htail]; simp [List.append_assoc]
      rw [hv_dec]
      have hlen : (v1 ++ [b]).length = c + 1 := by simp [hv1_len]
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have heq_c1 : (encF2Word (invF2Word u)).take (c + 1) = (encF2Word v).take (c + 1) := by
      rw [encF2Word_take, encF2Word_take, hinv_u_take, hv_take, hu2_inv, hinv_eq]
    have hle_c1 : c + 1 ≤ c :=
      (listLCPNat_take_eq_iff (encF2Word (invF2Word u)) (encF2Word v) (c + 1)
        (by rw [encF2Word_length, invF2Word_length]; exact hc_lt_u)
        (by rw [encF2Word_length]; exact hc_lt_v)).mp heq_c1
    omega
  have hred_eq : reduceF2 (u ++ v) = u1 ++ v2 := by
    have hcat : u ++ v = u1 ++ ((invF2Word v1 ++ v1) ++ v2) := by
      rw [hu_sp, hv_sp, hu2_eq]; simp [List.append_assoc]
    rw [hcat, reduceF2_append_right u1 ((invF2Word v1 ++ v1) ++ v2),
        reduceF2_append_left (invF2Word v1 ++ v1) v2]
    have hvv : reduceF2 (invF2Word v1 ++ v1) = [] := by
      have hm := reduceF2_mul_inv (invF2Word v1)
      rwa [invF2Word_invF2Word] at hm
    rw [hvv, List.nil_append, ← reduceF2_append_right]
    exact reduceF2_of_isF2Reduced (u1 ++ v2) hred_res
  have hinv_res : invF2Word (reduceF2 (u ++ v)) = (invF2Word v).take (v.length - c) ++ (invF2Word u).drop c := by
    rw [hred_eq, invF2Word_append]
    rw [invF2Word_drop v c hcv, invF2Word_take_right u c hcu]
  have hsig_res : sigmaF2Word (reduceF2 (u ++ v)) = (sigmaF2Word u).take (u.length - c) ++ (sigmaF2Word v).drop c := by
    rw [hred_eq, sigmaF2Word_append, sigmaF2Word_take, sigmaF2Word_drop]
  have hsig_inv_res : sigmaF2Word (invF2Word (reduceF2 (u ++ v))) =
      (sigmaF2Word (invF2Word v)).take (v.length - c) ++ (sigmaF2Word (invF2Word u)).drop c := by
    rw [hinv_res, sigmaF2Word_append, sigmaF2Word_take, sigmaF2Word_drop]
  exact ⟨hcu, hcv, hred_res, hred_eq, hinv_res, hsig_res, hsig_inv_res⟩

/-! ### Part 3.3: `F2SLP` Straight-Line Programs over `F_2` -/

inductive F2Gate where
  | lit (x : F2Lit)
  | cat (u v : Nat)
  | sigma (u : Nat)
deriving DecidableEq, Repr

abbrev F2SLPStore := List F2Gate

def evalF2SLP (S : F2SLPStore) : Nat → List F2Lit
  | i =>
    match S.getD i (.lit .aPos) with
    | .lit x => [x]
    | .cat u v => if _ : u < i then if _ : v < i then evalF2SLP S u ++ evalF2SLP S v else [] else []
    | .sigma u => if _ : u < i then sigmaF2Word (evalF2SLP S u) else []
termination_by i => i

def WFF2SLP (S : F2SLPStore) : Prop :=
  ∀ i : Nat, i < S.length →
    match S.getD i (.lit .aPos) with
    | .lit _ => True
    | .cat u v => u < i ∧ v < i
    | .sigma u => u < i

theorem evalF2SLP_length_le_pow2 (S : F2SLPStore) : ∀ i : Nat, (evalF2SLP S i).length ≤ 2 ^ i := by
  intro i
  induction i using nat_strong_ind with
  | step i ih =>
    rw [evalF2SLP]
    cases S.getD i (.lit .aPos) with
    | lit x =>
      have hp := pow2_pos i
      simp; omega
    | cat u v =>
      by_cases hu : u < i
      · by_cases hv : v < i
        · simp only [hu, hv, dite_true, List.length_append]
          have h1 := ih u hu
          have h2 := ih v hv
          have hp1 : 2 ^ u ≤ 2 ^ (i - 1) := nat_pow_mono_exp (by omega) (by omega)
          have hp2 : 2 ^ v ≤ 2 ^ (i - 1) := nat_pow_mono_exp (by omega) (by omega)
          have hsum : 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i := by
            have h2 : 2 ^ ((i - 1) + 1) = 2 ^ (i - 1) * 2 := Nat.pow_succ 2 (i - 1)
            rw [show (i - 1) + 1 = i by omega] at h2; omega
          omega
        · simp [hu, hv]
      · simp [hu]
    | sigma u =>
      by_cases hu : u < i
      · simp only [hu, dite_true, sigmaF2Word_length]
        have h1 := ih u hu
        have hp1 : 2 ^ u ≤ 2 ^ i := nat_pow_mono_exp (by omega) (by omega)
        omega
      · simp [hu]

/-! ### Part 3.4: 4-Tuple `DetLCF2Rope` & Executable Lohrey `reduceF2SLP` Engine -/

/-- Compressed `DetLC` representation of a freely reduced `F_2` word `w` storing
    all 4 symmetries `(w, w⁻¹, σ(w), σ(w⁻¹))` so `inv` and `σ` are `O(1)` swaps! -/
structure DetLCF2Rope where
  fwd : DetLCRope
  revInv : DetLCRope
  sig : DetLCRope
  sigRevInv : DetLCRope
deriving DecidableEq, Repr

def DetLCF2Rope.empty : DetLCF2Rope := ⟨none, none, none, none⟩

def DetLCF2Rope.applySigma (r : DetLCF2Rope) : DetLCF2Rope :=
  ⟨r.sig, r.sigRevInv, r.fwd, r.revInv⟩

def DetLCF2Rope.applyInv (r : DetLCF2Rope) : DetLCF2Rope :=
  ⟨r.revInv, r.fwd, r.sigRevInv, r.sig⟩

/-- Structural invariant for a 4-tuple `DetLCF2Rope` of uniform length `L` (no `WFF2SLP` needed!). -/
def ValidF2RopeStruct (st : DetLCStore) (B : Nat) (r : DetLCF2Rope) (L : Nat) : Prop :=
  CanonRopeBounded st B r.fwd ∧
  CanonRopeBounded st B r.revInv ∧
  CanonRopeBounded st B r.sig ∧
  CanonRopeBounded st B r.sigRevInv ∧
  ropeLen st r.fwd = L ∧
  ropeLen st r.revInv = L ∧
  ropeLen st r.sig = L ∧
  ropeLen st r.sigRevInv = L

/-- Exact semantic invariant for a 4-tuple `DetLCF2Rope` representing `F_2` word `w`. -/
def ValidF2Rope (st : DetLCStore) (B : Nat) (r : DetLCF2Rope) (w : List F2Lit) : Prop :=
  ValidF2RopeStruct st B r w.length ∧
  ropeFlatten st r.fwd = encF2Word w ∧
  ropeFlatten st r.revInv = encF2Word (invF2Word w) ∧
  ropeFlatten st r.sig = encF2Word (sigmaF2Word w) ∧
  ropeFlatten st r.sigRevInv = encF2Word (sigmaF2Word (invF2Word w))

private theorem canonRopeBounded_to_isCanon {st : DetLCStore} {B : Nat} {r : DetLCRope}
    (h : CanonRopeBounded st B r) : IsCanonRope st B r := by
  cases r with
  | none => trivial
  | some _ => exact h.1

theorem validF2RopeStruct_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B L : Nat} {r : DetLCF2Rope} (hr : ValidF2RopeStruct s1 B r L) :
    ValidF2RopeStruct s2 B r L := by
  rcases hr with ⟨h1, h2, h3, h4, l1, l2, l3, l4⟩
  exact ⟨canonRopeBounded_extends hwf hext h1,
         canonRopeBounded_extends hwf hext h2,
         canonRopeBounded_extends hwf hext h3,
         canonRopeBounded_extends hwf hext h4,
         by rw [ropeLen_extends hext (canonRopeBounded_to_isCanon h1), l1],
         by rw [ropeLen_extends hext (canonRopeBounded_to_isCanon h2), l2],
         by rw [ropeLen_extends hext (canonRopeBounded_to_isCanon h3), l3],
         by rw [ropeLen_extends hext (canonRopeBounded_to_isCanon h4), l4]⟩

theorem validF2Rope_extends {s1 s2 : DetLCStore} (hwf : StoreWF s1) (hext : StoreExtends s1 s2)
    {B : Nat} {r : DetLCF2Rope} {w : List F2Lit} (hr : ValidF2Rope s1 B r w) :
    ValidF2Rope s2 B r w := by
  rcases hr with ⟨hs, f1, f2, f3, f4⟩
  exact ⟨validF2RopeStruct_extends hwf hext hs,
         by rw [ropeFlatten_extends hwf hext (canonRopeBounded_to_isCanon hs.1), f1],
         by rw [ropeFlatten_extends hwf hext (canonRopeBounded_to_isCanon hs.2.1), f2],
         by rw [ropeFlatten_extends hwf hext (canonRopeBounded_to_isCanon hs.2.2.1), f3],
         by rw [ropeFlatten_extends hwf hext (canonRopeBounded_to_isCanon hs.2.2.2.1), f4]⟩

theorem validF2RopeStruct_empty (st : DetLCStore) (B : Nat) :
    ValidF2RopeStruct st B .empty 0 :=
  ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, rfl⟩

theorem validF2RopeStruct_applySigma {st : DetLCStore} {B L : Nat} {r : DetLCF2Rope}
    (hr : ValidF2RopeStruct st B r L) :
    ValidF2RopeStruct st B r.applySigma L := by
  rcases hr with ⟨h1, h2, h3, h4, l1, l2, l3, l4⟩
  exact ⟨h3, h4, h1, h2, l3, l4, l1, l2⟩

theorem validF2Rope_applySigma {st : DetLCStore} {B : Nat} {r : DetLCF2Rope} {w : List F2Lit}
    (hr : ValidF2Rope st B r w) :
    ValidF2Rope st B r.applySigma (sigmaF2Word w) := by
  rcases hr with ⟨hs, f1, f2, f3, f4⟩
  refine ⟨by rw [sigmaF2Word_length]; exact validF2RopeStruct_applySigma hs, f3, ?_, ?_, ?_⟩
  · rw [← sigmaF2Word_invF2Word]; exact f4
  · rw [sigmaF2Word_sigmaF2Word]; exact f1
  · rw [← sigmaF2Word_invF2Word, sigmaF2Word_sigmaF2Word]; exact f2

/-- Single-literal 4-tuple constructor (`≤ 8` store nodes, `O(|st|)` work). -/
def detLCF2Single (st : DetLCStore) (x : F2Lit) : DetLCStore × DetLCF2Rope × Nat :=
  let (st1, rF, w1) := detLCSingle st (encF2Lit x)
  let (st2, rI, w2) := detLCSingle st1 (encF2Lit (invLit x))
  let (st3, rS, w3) := detLCSingle st2 (encF2Lit (sigmaLit x))
  let (st4, rSI, w4) := detLCSingle st3 (encF2Lit (sigmaLit (invLit x)))
  (st4, ⟨rF, rI, rS, rSI⟩, w1 + w2 + w3 + w4 + 1)

theorem detLCF2Single_spec (st : DetLCStore) (B : Nat) (x : F2Lit)
    (hwf : StoreWF st) (hint : StoreInterned st) :
    let res := detLCF2Single st x
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    ValidF2Rope res.1 B res.2.1 [x] ∧
    res.1.length ≤ st.length + 8 ∧
    res.2.2 ≤ 12 * (res.1.length + 1) + 8 := by
  unfold detLCF2Single
  have h1 := theorem_detLCSingle_spec st B (encF2Lit x) hwf hint
  rcases hc1 : detLCSingle st (encF2Lit x) with ⟨st1, rF, w1⟩
  rw [hc1] at h1; dsimp only at h1 ⊢
  rcases h1 with ⟨hwf1, hint1, hext1, hcb1, hfl1, hlen1, hw1⟩
  have h2 := theorem_detLCSingle_spec st1 B (encF2Lit (invLit x)) hwf1 hint1
  rcases hc2 : detLCSingle st1 (encF2Lit (invLit x)) with ⟨st2, rI, w2⟩
  rw [hc2] at h2; dsimp only at h2 ⊢
  rcases h2 with ⟨hwf2, hint2, hext2, hcb2, hfl2, hlen2, hw2⟩
  have h3 := theorem_detLCSingle_spec st2 B (encF2Lit (sigmaLit x)) hwf2 hint2
  rcases hc3 : detLCSingle st2 (encF2Lit (sigmaLit x)) with ⟨st3, rS, w3⟩
  rw [hc3] at h3; dsimp only at h3 ⊢
  rcases h3 with ⟨hwf3, hint3, hext3, hcb3, hfl3, hlen3, hw3⟩
  have h4 := theorem_detLCSingle_spec st3 B (encF2Lit (sigmaLit (invLit x))) hwf3 hint3
  rcases hc4 : detLCSingle st3 (encF2Lit (sigmaLit (invLit x))) with ⟨st4, rSI, w4⟩
  rw [hc4] at h4; dsimp only at h4 ⊢
  rcases h4 with ⟨hwf4, hint4, hext4, hcb4, hfl4, hlen4, hw4⟩
  have he14 := storeExtends_trans hext2 (storeExtends_trans hext3 hext4)
  have he24 := storeExtends_trans hext3 hext4
  have he04 := storeExtends_trans hext1 he14
  have hcb1_4 := canonRopeBounded_extends hwf1 he14 hcb1
  have hcb2_4 := canonRopeBounded_extends hwf2 he24 hcb2
  have hcb3_4 := canonRopeBounded_extends hwf3 hext4 hcb3
  have hfl1_4 : ropeFlatten st4 rF = [encF2Lit x] := by
    rw [ropeFlatten_extends hwf1 he14 (canonRopeBounded_to_isCanon hcb1), hfl1]
  have hfl2_4 : ropeFlatten st4 rI = [encF2Lit (invLit x)] := by
    rw [ropeFlatten_extends hwf2 he24 (canonRopeBounded_to_isCanon hcb2), hfl2]
  have hfl3_4 : ropeFlatten st4 rS = [encF2Lit (sigmaLit x)] := by
    rw [ropeFlatten_extends hwf3 hext4 (canonRopeBounded_to_isCanon hcb3), hfl3]
  have hl1 : ropeLen st4 rF = 1 := by
    rw [ropeLen_eq_flatten_length hwf4 (canonRopeBounded_to_isCanon hcb1_4), hfl1_4]; rfl
  have hl2 : ropeLen st4 rI = 1 := by
    rw [ropeLen_eq_flatten_length hwf4 (canonRopeBounded_to_isCanon hcb2_4), hfl2_4]; rfl
  have hl3 : ropeLen st4 rS = 1 := by
    rw [ropeLen_eq_flatten_length hwf4 (canonRopeBounded_to_isCanon hcb3_4), hfl3_4]; rfl
  have hl4 : ropeLen st4 rSI = 1 := by
    rw [ropeLen_eq_flatten_length hwf4 (canonRopeBounded_to_isCanon hcb4), hfl4]; rfl
  have hs14 : st1.length ≤ st4.length := storeExtends_length_le he14
  have hs24 : st2.length ≤ st4.length := storeExtends_length_le he24
  have hs34 : st3.length ≤ st4.length := storeExtends_length_le hext4
  refine ⟨hwf4, hint4, he04, ⟨⟨hcb1_4, hcb2_4, hcb3_4, hcb4, hl1, hl2, hl3, hl4⟩,
    hfl1_4, hfl2_4, hfl3_4, hfl4⟩, by omega, by omega⟩

/-- Cut-and-concat helper: `detLCConcat (detLCPrefix rA kA) (detLCSuffix rB kB)`. -/
def cutConcat (B : Nat) (st : DetLCStore) (rA rB : DetLCRope) (kA kB : Nat) :
    DetLCStore × DetLCRope × Nat :=
  let (st1, prefA, w1) := detLCPrefix B st rA kA
  let (st2, suffB, w2) := detLCSuffix B st1 rB kB
  let (st3, cat, w3) := detLCConcat B st2 prefA suffB
  (st3, cat, w1 + w2 + w3 + 1)

theorem cutConcat_spec (B H : Nat) (st : DetLCStore) (rA rB : DetLCRope) (kA kB : Nat)
    (hB : 1 ≤ B) (hwf : StoreWF st) (hint : StoreInterned st)
    (hA : CanonRopeBounded st B rA) (hBr : CanonRopeBounded st B rB)
    (hHA : natLog2 (ropeLen st rA) + 1 ≤ H)
    (hHB : natLog2 (ropeLen st rB) + 1 ≤ H)
    (hHsum : natLog2 (ropeLen st rA + ropeLen st rB) + 1 ≤ H)
    (hcap : st.length + 3 * opNodeBudget B H ≤ 2 ^ B) :
    let res := cutConcat B st rA rB kA kB
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    CanonRopeBounded res.1 B res.2.1 ∧
    ropeFlatten res.1 res.2.1 = (ropeFlatten st rA).take kA ++ (ropeFlatten st rB).drop kB ∧
    res.1.length ≤ st.length + 3 * opNodeBudget B H ∧
    res.2.2 ≤ 3 * opWorkBudget B H res.1.length + 1 := by
  unfold cutConcat
  have hp := theorem_detLCPrefix_spec B H st rA kA hwf hint hA hHA
  rcases hc1 : detLCPrefix B st rA kA with ⟨st1, prefA, w1⟩
  rw [hc1] at hp; dsimp only at hp ⊢
  rcases hp with ⟨hwf1, hint1, hext1, hcr_p1, hfl_p1, hlen1, hw1⟩
  have hBr1 := canonRopeBounded_extends hwf hext1 hBr
  have hlenB1 : ropeLen st1 rB = ropeLen st rB := ropeLen_extends hext1 (canonRopeBounded_to_isCanon hBr)
  have hs := theorem_detLCSuffix_spec B H st1 rB kB hwf1 hint1 hBr1 (by rw [hlenB1]; exact hHB)
  rcases hc2 : detLCSuffix B st1 rB kB with ⟨st2, suffB, w2⟩
  rw [hc2] at hs; dsimp only at hs ⊢
  rcases hs with ⟨hwf2, hint2, hext2, hcr_s2, hfl_s2, hlen2, hw2⟩
  have hcr_p2 := isCanonRope_extends hwf1 hext2 hcr_p1
  have hcb_p2 := isCanonRope_to_bounded hwf2 hB hcr_p2 (by omega)
  have hcb_s2 := isCanonRope_to_bounded hwf2 hB hcr_s2 (by omega)
  have hfl_p2 : ropeFlatten st2 prefA = (ropeFlatten st rA).take kA := by
    rw [ropeFlatten_extends hwf1 hext2 hcr_p1, hfl_p1]
  have hfl_s2' : ropeFlatten st2 suffB = (ropeFlatten st rB).drop kB := by
    rw [hfl_s2, ropeFlatten_extends hwf hext1 (canonRopeBounded_to_isCanon hBr)]
  have hlen_p2 : ropeLen st2 prefA ≤ ropeLen st rA := by
    rw [ropeLen_eq_flatten_length hwf2 hcr_p2, hfl_p2, List.length_take,
        ← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hA)]
    exact Nat.min_le_right _ _
  have hlen_s2 : ropeLen st2 suffB ≤ ropeLen st rB := by
    rw [ropeLen_eq_flatten_length hwf2 hcr_s2, hfl_s2', List.length_drop,
        ← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hBr)]
    omega
  have hHcat : natLog2 (ropeLen st2 prefA + ropeLen st2 suffB) + 1 ≤ H := by
    have hm := natLog2_mono (by omega : ropeLen st2 prefA + ropeLen st2 suffB ≤ ropeLen st rA + ropeLen st rB)
    omega
  have hc := theorem_detLCConcat_spec B H st2 prefA suffB hwf2 hint2 hcb_p2 hcb_s2 hHcat
  rcases hc3 : detLCConcat B st2 prefA suffB with ⟨st3, cat, w3⟩
  rw [hc3] at hc; dsimp only at hc ⊢
  rcases hc with ⟨hwf3, hint3, hext3, hcr_c3, hfl_c3, hlen3, hw3⟩
  have hcb_c3 := isCanonRope_to_bounded hwf3 hB hcr_c3 (by omega)
  have he02 := storeExtends_trans hext1 hext2
  have hw1_m : w1 ≤ opWorkBudget B H st3.length :=
    Nat.le_trans hw1 (opWorkBudget_mono (storeExtends_length_le (storeExtends_trans hext2 hext3)))
  have hw2_m : w2 ≤ opWorkBudget B H st3.length :=
    Nat.le_trans hw2 (opWorkBudget_mono (storeExtends_length_le hext3))
  exact ⟨hwf3, hint3, storeExtends_trans he02 hext3, hcb_c3,
    by rw [hfl_c3, hfl_p2, hfl_s2'], by omega, by omega⟩

/-- Per-gate store node budget and RAM work budget for Lohrey `CompWP(F_2)`. -/
def gateNodeBudget (B H : Nat) : Nat := lcpNodeBudget B H + 12 * opNodeBudget B H + 8

def gateWorkBudget (B H S : Nat) : Nat :=
  lcpWorkBudget B H S + 12 * opWorkBudget B H S + 12 * (S + 1) + 8

theorem lcpWorkBudget_mono {B H S1 S2 : Nat} (h : S1 ≤ S2) :
    lcpWorkBudget B H S1 ≤ lcpWorkBudget B H S2 := by
  unfold lcpWorkBudget
  have h1 := opWorkBudget_mono (B := B) (H := H) h
  have h2 := Nat.mul_le_mul_left H (by omega : 2 * opWorkBudget B H S1 + 1 ≤ 2 * opWorkBudget B H S2 + 1)
  omega

theorem gateWorkBudget_mono {B H S1 S2 : Nat} (h : S1 ≤ S2) :
    gateWorkBudget B H S1 ≤ gateWorkBudget B H S2 := by
  unfold gateWorkBudget
  have h1 := lcpWorkBudget_mono (B := B) (H := H) h
  have h2 := opWorkBudget_mono (B := B) (H := H) h
  omega

/-- Single-gate Lohrey free-group multiplication on 4-tuple `DetLCF2Rope`s (`1` `detLCLCP` + `4` `cutConcat`s). -/
def detLCF2Mul (B : Nat) (st : DetLCStore) (ru rv : DetLCF2Rope) :
    DetLCStore × DetLCF2Rope × Nat :=
  let lenU := ropeLen st ru.fwd
  let lenV := ropeLen st rv.fwd
  let (st1, c, w0) := detLCLCP B st ru.revInv rv.fwd
  let (st2, rF, w1) := cutConcat B st1 ru.fwd rv.fwd (lenU - c) c
  let (st3, rI, w2) := cutConcat B st2 rv.revInv ru.revInv (lenV - c) c
  let (st4, rS, w3) := cutConcat B st3 ru.sig rv.sig (lenU - c) c
  let (st5, rSI, w4) := cutConcat B st4 rv.sigRevInv ru.sigRevInv (lenV - c) c
  (st5, ⟨rF, rI, rS, rSI⟩, w0 + w1 + w2 + w3 + w4 + 1)

theorem detLCF2Mul_spec (B H : Nat) (st : DetLCStore) (ru rv : DetLCF2Rope) (LU LV : Nat)
    (hB : 1 ≤ B) (hwf : StoreWF st) (hint : StoreInterned st)
    (hu : ValidF2RopeStruct st B ru LU) (hv : ValidF2RopeStruct st B rv LV)
    (hHsum : natLog2 (LU + LV) + 1 ≤ H)
    (hcap : st.length + gateNodeBudget B H ≤ 2 ^ B) :
    let res := detLCF2Mul B st ru rv
    let c := listLCPNat (ropeFlatten st ru.revInv) (ropeFlatten st rv.fwd)
    StoreWF res.1 ∧ StoreInterned res.1 ∧ StoreExtends st res.1 ∧
    ValidF2RopeStruct res.1 B res.2.1 ((LU - c) + (LV - c)) ∧
    ropeFlatten res.1 res.2.1.fwd = (ropeFlatten st ru.fwd).take (LU - c) ++ (ropeFlatten st rv.fwd).drop c ∧
    ropeFlatten res.1 res.2.1.revInv = (ropeFlatten st rv.revInv).take (LV - c) ++ (ropeFlatten st ru.revInv).drop c ∧
    ropeFlatten res.1 res.2.1.sig = (ropeFlatten st ru.sig).take (LU - c) ++ (ropeFlatten st rv.sig).drop c ∧
    ropeFlatten res.1 res.2.1.sigRevInv = (ropeFlatten st rv.sigRevInv).take (LV - c) ++ (ropeFlatten st ru.sigRevInv).drop c ∧
    res.1.length ≤ st.length + gateNodeBudget B H ∧
    res.2.2 ≤ gateWorkBudget B H res.1.length := by
  unfold detLCF2Mul
  have hHU : natLog2 LU + 1 ≤ H := by have := natLog2_mono (Nat.le_add_right LU LV); omega
  have hHV : natLog2 LV + 1 ≤ H := by have := natLog2_mono (Nat.le_add_left LV LU); omega
  have hlcp := theorem_detLCLCP_spec B H st ru.revInv rv.fwd hwf hint hu.2.1 hv.1
    (by rw [hu.2.2.2.2.2.1]; exact hHU) (by rw [hv.2.2.2.2.1]; exact hHV)
  rcases hc0 : detLCLCP B st ru.revInv rv.fwd with ⟨st1, c, w0⟩
  rw [hc0] at hlcp; dsimp only at hlcp ⊢
  rcases hlcp with ⟨hwf1, hint1, hext1, hc_eq, hlen1, hw0⟩
  have hu1 := validF2RopeStruct_extends hwf hext1 hu
  have hv1 := validF2RopeStruct_extends hwf hext1 hv
  have hcap1 : st1.length + 3 * opNodeBudget B H ≤ 2 ^ B := by unfold gateNodeBudget at hcap; omega
  have hcc1 := cutConcat_spec B H st1 ru.fwd rv.fwd (ropeLen st ru.fwd - c) c hB hwf1 hint1
    hu1.1 hv1.1 (by rw [hu1.2.2.2.2.1]; exact hHU) (by rw [hv1.2.2.2.2.1]; exact hHV)
    (by rw [hu1.2.2.2.2.1, hv1.2.2.2.2.1]; exact hHsum) hcap1
  rcases hc1 : cutConcat B st1 ru.fwd rv.fwd (ropeLen st ru.fwd - c) c with ⟨st2, rF, w1⟩
  rw [hc1] at hcc1; dsimp only at hcc1 ⊢
  rcases hcc1 with ⟨hwf2, hint2, hext2, hcb_F2, hfl_F2, hlen2, hw1⟩
  have hu2 := validF2RopeStruct_extends hwf1 hext2 hu1
  have hv2 := validF2RopeStruct_extends hwf1 hext2 hv1
  have hcap2 : st2.length + 3 * opNodeBudget B H ≤ 2 ^ B := by unfold gateNodeBudget at hcap; omega
  have hcc2 := cutConcat_spec B H st2 rv.revInv ru.revInv (ropeLen st rv.fwd - c) c hB hwf2 hint2
    hv2.2.1 hu2.2.1 (by rw [hv2.2.2.2.2.2.1]; exact hHV) (by rw [hu2.2.2.2.2.2.1]; exact hHU)
    (by rw [hv2.2.2.2.2.2.1, hu2.2.2.2.2.2.1, Nat.add_comm LV LU]; exact hHsum) hcap2
  rcases hc2 : cutConcat B st2 rv.revInv ru.revInv (ropeLen st rv.fwd - c) c with ⟨st3, rI, w2⟩
  rw [hc2] at hcc2; dsimp only at hcc2 ⊢
  rcases hcc2 with ⟨hwf3, hint3, hext3, hcb_I3, hfl_I3, hlen3, hw2⟩
  have hu3 := validF2RopeStruct_extends hwf2 hext3 hu2
  have hv3 := validF2RopeStruct_extends hwf2 hext3 hv2
  have hcap3 : st3.length + 3 * opNodeBudget B H ≤ 2 ^ B := by unfold gateNodeBudget at hcap; omega
  have hcc3 := cutConcat_spec B H st3 ru.sig rv.sig (ropeLen st ru.fwd - c) c hB hwf3 hint3
    hu3.2.2.1 hv3.2.2.1 (by rw [hu3.2.2.2.2.2.2.1]; exact hHU) (by rw [hv3.2.2.2.2.2.2.1]; exact hHV)
    (by rw [hu3.2.2.2.2.2.2.1, hv3.2.2.2.2.2.2.1]; exact hHsum) hcap3
  rcases hc3 : cutConcat B st3 ru.sig rv.sig (ropeLen st ru.fwd - c) c with ⟨st4, rS, w3⟩
  rw [hc3] at hcc3; dsimp only at hcc3 ⊢
  rcases hcc3 with ⟨hwf4, hint4, hext4, hcb_S4, hfl_S4, hlen4, hw3⟩
  have hu4 := validF2RopeStruct_extends hwf3 hext4 hu3
  have hv4 := validF2RopeStruct_extends hwf3 hext4 hv3
  have hcap4 : st4.length + 3 * opNodeBudget B H ≤ 2 ^ B := by unfold gateNodeBudget at hcap; omega
  have hcc4 := cutConcat_spec B H st4 rv.sigRevInv ru.sigRevInv (ropeLen st rv.fwd - c) c hB hwf4 hint4
    hv4.2.2.2.1 hu4.2.2.2.1 (by rw [hv4.2.2.2.2.2.2.2]; exact hHV) (by rw [hu4.2.2.2.2.2.2.2]; exact hHU)
    (by rw [hv4.2.2.2.2.2.2.2, hu4.2.2.2.2.2.2.2, Nat.add_comm LV LU]; exact hHsum) hcap4
  rcases hc4 : cutConcat B st4 rv.sigRevInv ru.sigRevInv (ropeLen st rv.fwd - c) c with ⟨st5, rSI, w4⟩
  rw [hc4] at hcc4; dsimp only at hcc4 ⊢
  rcases hcc4 with ⟨hwf5, hint5, hext5, hcb_SI5, hfl_SI5, hlen5, hw4⟩
  have he25 := storeExtends_trans hext3 (storeExtends_trans hext4 hext5)
  have he35 := storeExtends_trans hext4 hext5
  have he15 := storeExtends_trans hext2 he25
  have he02 := storeExtends_trans hext1 hext2
  have he03 := storeExtends_trans he02 hext3
  have he04 := storeExtends_trans he03 hext4
  have he05 := storeExtends_trans he04 hext5
  have hcb_F5 := canonRopeBounded_extends hwf2 he25 hcb_F2
  have hcb_I5 := canonRopeBounded_extends hwf3 he35 hcb_I3
  have hcb_S5 := canonRopeBounded_extends hwf4 hext5 hcb_S4
  have hfl_F5 : ropeFlatten st5 rF = (ropeFlatten st ru.fwd).take (LU - c) ++ (ropeFlatten st rv.fwd).drop c := by
    rw [ropeFlatten_extends hwf2 he25 (canonRopeBounded_to_isCanon hcb_F2), hfl_F2,
        ropeFlatten_extends hwf hext1 (canonRopeBounded_to_isCanon hu.1),
        ropeFlatten_extends hwf hext1 (canonRopeBounded_to_isCanon hv.1), hu.2.2.2.2.1]
  have hfl_I5 : ropeFlatten st5 rI = (ropeFlatten st rv.revInv).take (LV - c) ++ (ropeFlatten st ru.revInv).drop c := by
    rw [ropeFlatten_extends hwf3 he35 (canonRopeBounded_to_isCanon hcb_I3), hfl_I3,
        ropeFlatten_extends hwf he02 (canonRopeBounded_to_isCanon hv.2.1),
        ropeFlatten_extends hwf he02 (canonRopeBounded_to_isCanon hu.2.1), hv.2.2.2.2.1]
  have hfl_S5 : ropeFlatten st5 rS = (ropeFlatten st ru.sig).take (LU - c) ++ (ropeFlatten st rv.sig).drop c := by
    rw [ropeFlatten_extends hwf4 hext5 (canonRopeBounded_to_isCanon hcb_S4), hfl_S4,
        ropeFlatten_extends hwf he03 (canonRopeBounded_to_isCanon hu.2.2.1),
        ropeFlatten_extends hwf he03 (canonRopeBounded_to_isCanon hv.2.2.1), hu.2.2.2.2.1]
  have hfl_SI5 : ropeFlatten st5 rSI = (ropeFlatten st rv.sigRevInv).take (LV - c) ++ (ropeFlatten st ru.sigRevInv).drop c := by
    rw [hfl_SI5,
        ropeFlatten_extends hwf he04 (canonRopeBounded_to_isCanon hv.2.2.2.1),
        ropeFlatten_extends hwf he04 (canonRopeBounded_to_isCanon hu.2.2.2.1), hv.2.2.2.2.1]
  have hlu_fl1 : (ropeFlatten st ru.fwd).length = LU := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hu.1), hu.2.2.2.2.1]
  have hlu_fl2 : (ropeFlatten st ru.revInv).length = LU := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hu.2.1), hu.2.2.2.2.2.1]
  have hlu_fl3 : (ropeFlatten st ru.sig).length = LU := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hu.2.2.1), hu.2.2.2.2.2.2.1]
  have hlu_fl4 : (ropeFlatten st ru.sigRevInv).length = LU := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hu.2.2.2.1), hu.2.2.2.2.2.2.2]
  have hlv_fl1 : (ropeFlatten st rv.fwd).length = LV := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hv.1), hv.2.2.2.2.1]
  have hlv_fl2 : (ropeFlatten st rv.revInv).length = LV := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hv.2.1), hv.2.2.2.2.2.1]
  have hlv_fl3 : (ropeFlatten st rv.sig).length = LV := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hv.2.2.1), hv.2.2.2.2.2.2.1]
  have hlv_fl4 : (ropeFlatten st rv.sigRevInv).length = LV := by
    rw [← ropeLen_eq_flatten_length hwf (canonRopeBounded_to_isCanon hv.2.2.2.1), hv.2.2.2.2.2.2.2]
  have hc_le_u : c ≤ LU := by
    rw [hc_eq]; have := listLCPNat_le_left (ropeFlatten st ru.revInv) (ropeFlatten st rv.fwd); omega
  have hc_le_v : c ≤ LV := by
    rw [hc_eq]; have := listLCPNat_le_right (ropeFlatten st ru.revInv) (ropeFlatten st rv.fwd); omega
  have hl_F : ropeLen st5 rF = (LU - c) + (LV - c) := by
    rw [ropeLen_eq_flatten_length hwf5 (canonRopeBounded_to_isCanon hcb_F5), hfl_F5,
        List.length_append, List.length_take, List.length_drop, hlu_fl1, hlv_fl1]; omega
  have hl_I : ropeLen st5 rI = (LU - c) + (LV - c) := by
    rw [ropeLen_eq_flatten_length hwf5 (canonRopeBounded_to_isCanon hcb_I5), hfl_I5,
        List.length_append, List.length_take, List.length_drop, hlv_fl2, hlu_fl2]; omega
  have hl_S : ropeLen st5 rS = (LU - c) + (LV - c) := by
    rw [ropeLen_eq_flatten_length hwf5 (canonRopeBounded_to_isCanon hcb_S5), hfl_S5,
        List.length_append, List.length_take, List.length_drop, hlu_fl3, hlv_fl3]; omega
  have hl_SI : ropeLen st5 rSI = (LU - c) + (LV - c) := by
    rw [ropeLen_eq_flatten_length hwf5 (canonRopeBounded_to_isCanon hcb_SI5), hfl_SI5,
        List.length_append, List.length_take, List.length_drop, hlv_fl4, hlu_fl4]; omega
  have hw0_m : w0 ≤ lcpWorkBudget B H st5.length :=
    Nat.le_trans hw0 (lcpWorkBudget_mono (storeExtends_length_le he15))
  have hw1_m : w1 ≤ 3 * opWorkBudget B H st5.length + 1 := by
    have := opWorkBudget_mono (B := B) (H := H) (storeExtends_length_le he25); omega
  have hw2_m : w2 ≤ 3 * opWorkBudget B H st5.length + 1 := by
    have := opWorkBudget_mono (B := B) (H := H) (storeExtends_length_le he35); omega
  have hw3_m : w3 ≤ 3 * opWorkBudget B H st5.length + 1 := by
    have := opWorkBudget_mono (B := B) (H := H) (storeExtends_length_le hext5); omega
  have hst_bd : st5.length ≤ st.length + gateNodeBudget B H := by unfold gateNodeBudget; omega
  have hw_bd : w0 + w1 + w2 + w3 + w4 + 1 ≤ gateWorkBudget B H st5.length := by
    unfold gateWorkBudget; omega
  rw [← hc_eq]
  exact ⟨hwf5, hint5, he05, ⟨hcb_F5, hcb_I5, hcb_S5, hcb_SI5, hl_F, hl_I, hl_S, hl_SI⟩,
    hfl_F5, hfl_I5, hfl_S5, hfl_SI5, hst_bd, hw_bd⟩

/-! ### Part 3.5: Unconditional Bitwidth `lohreyBits`, Store Cap, & Polynomial Work Algebra -/

/-- Unconditional bitwidth `B(N) = 5 · ⌊log₂(N + 37)⌋ + 20` guaranteeing `st.length ≤ 2^B`
    at EVERY step of Lohrey's algorithm on ANY `F2SLPStore` of length `N`! -/
def lohreyBits (N : Nat) : Nat := 5 * natLog2 (N + 37) + 20

private theorem lin_le_pow2_shift (t : Nat) : 15 * t + 117 ≤ 2 ^ (t + 8) := by
  induction t with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 1 + 8) = 2 ^ (k + 8) + 2 ^ (k + 8) := by
      rw [show k + 1 + 8 = (k + 8) + 1 by omega, Nat.pow_succ]; omega
    have hge : 256 ≤ 2 ^ (k + 8) := by
      have := nat_pow_mono_exp (a := 2) (k1 := 8) (k2 := k + 8) (by omega) (by omega)
      simpa using this
    omega

private theorem mul_const_pow (C M k : Nat) : M * (C * M ^ k) = C * M ^ (k + 1) := by
  rw [Nat.mul_left_comm M C (M ^ k), Nat.mul_comm M (M ^ k), ← Nat.pow_succ]

theorem gateNodeBudget_le_cubic (N : Nat) :
    let B := lohreyBits N
    let H := N + 2
    let M := N + 37
    gateNodeBudget B H ≤ 3 * (B + 19) * M ^ 3 := by
  dsimp only
  let B := lohreyBits N
  let H := N + 2
  let M := N + 37
  have hcv : cvRounds B ≤ B + 1 := cvRounds_le_succ B
  have hP : iterNodeBudget B H ≤ (B + 19) * M := by
    unfold iterNodeBudget
    exact Nat.mul_le_mul (by omega) (by omega)
  have hOp : opNodeBudget B H ≤ (B + 19) * M ^ 2 := by
    unfold opNodeBudget
    have h1 := Nat.mul_le_mul (by omega : H + 2 ≤ M) hP
    have h2 : M * ((B + 19) * M) = (B + 19) * M ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one, Nat.mul_left_comm]
    rwa [h2] at h1
  have hLcp : lcpNodeBudget B H ≤ 2 * (B + 19) * M ^ 3 := by
    unfold lcpNodeBudget
    have h1 := Nat.mul_le_mul (by omega : 2 * H ≤ 2 * M) hOp
    have h2 : (2 * M) * ((B + 19) * M ^ 2) = 2 * (B + 19) * M ^ 3 := by
      rw [Nat.mul_assoc 2 M _, mul_const_pow (B + 19) M 2, ← Nat.mul_assoc]
    rwa [h2] at h1
  have hOp13 : 12 * opNodeBudget B H + 8 ≤ (B + 19) * M ^ 3 := by
    have h1 : 12 * opNodeBudget B H + 8 ≤ 13 * ((B + 19) * M ^ 2) := by
      have hge : 8 ≤ (B + 19) * M ^ 2 := by
        have hM2 : 1 ≤ M ^ 2 := by
          have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 2) (by omega) (Nat.zero_le 2); simpa using this
        have hB8 : 8 ≤ B + 19 := by unfold B lohreyBits; omega
        exact Nat.le_trans hB8 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left (B + 19) hM2)
      omega
    have h2 : 13 * ((B + 19) * M ^ 2) ≤ M * ((B + 19) * M ^ 2) :=
      Nat.mul_le_mul_right _ (by omega : 13 ≤ M)
    rw [mul_const_pow (B + 19) M 2] at h2
    change 13 * ((B + 19) * M ^ 2) ≤ (B + 19) * M ^ 3 at h2
    omega
  change lcpNodeBudget B H + 12 * opNodeBudget B H + 8 ≤ 3 * (B + 19) * M ^ 3
  have h3 : 3 * (B + 19) * M ^ 3 = 2 * (B + 19) * M ^ 3 + (B + 19) * M ^ 3 := by
    rw [show 3 * (B + 19) = 2 * (B + 19) + (B + 19) by omega, Nat.add_mul]
  omega

theorem lohreyBits_store_bound (N : Nat) :
    (N + 1) * gateNodeBudget (lohreyBits N) (N + 2) ≤ 2 ^ (lohreyBits N) := by
  let B := lohreyBits N
  let M := N + 37
  let t := natLog2 M
  have hcub := gateNodeBudget_le_cubic N
  have h1 : (N + 1) * gateNodeBudget B (N + 2) ≤ 3 * (B + 19) * M ^ 4 := by
    have ha := Nat.mul_le_mul (by omega : N + 1 ≤ M) hcub
    rw [mul_const_pow (3 * (B + 19)) M 3] at ha
    exact ha
  have hM_lt : M ≤ 2 ^ (t + 1) := Nat.le_of_lt (natLog2_pow_bound M)
  have hM4 : M ^ 4 ≤ 2 ^ (4 * t + 4) := by
    have ha := nat_pow_mono_base (k := 4) hM_lt
    have heq : (2 ^ (t + 1)) ^ 4 = 2 ^ (4 * t + 4) := by
      rw [← Nat.pow_mul, show (t + 1) * 4 = 4 * t + 4 by omega]
    rwa [heq] at ha
  have hB3 : 3 * (B + 19) ≤ 2 ^ (t + 8) := by
    have heq : 3 * (B + 19) = 15 * t + 117 := by dsimp only [B, t, M]; unfold lohreyBits; omega
    rw [heq]; exact lin_le_pow2_shift t
  have hprod := Nat.mul_le_mul hB3 hM4
  rw [← Nat.pow_add] at hprod
  have hexp : 2 ^ (t + 8 + (4 * t + 4)) ≤ 2 ^ B :=
    nat_pow_mono_exp (by omega) (by dsimp only [B, t, M]; unfold lohreyBits; omega)
  exact Nat.le_trans h1 (Nat.le_trans hprod hexp)

/-- Explicit polynomial degree and coefficient for Lohrey's Theorem `CompWP(F_2) ∈ P`. -/
def lohreyPolyDeg : Nat := 10
def lohreyPolyCoeff : Nat := 3000001 * 37 ^ 10 + 10

theorem lohrey_work_poly_bound (N S_fin : Nat)
    (hS : S_fin ≤ N * gateNodeBudget (lohreyBits N) (N + 2)) :
    N * gateWorkBudget (lohreyBits N) (N + 2) S_fin + 3 ≤
      lohreyPolyCoeff * (N + 1) ^ lohreyPolyDeg := by
  let B := lohreyBits N
  let H := N + 2
  let M := N + 37
  have hM1 : 1 ≤ M := by omega
  have hB_le : B + 19 ≤ 7 * M := by
    have hl : natLog2 M ≤ M := natLog2_le_self M
    dsimp only [B, M] at hl ⊢; unfold lohreyBits; omega
  have hP : iterNodeBudget B H ≤ 7 * M ^ 2 := by
    have hcv := cvRounds_le_succ B
    have h1 : iterNodeBudget B H ≤ (7 * M) * M := by
      unfold iterNodeBudget; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (7 * M) * M = 7 * M ^ 2 := by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
    rwa [h2] at h1
  have hS_le : S_fin + 1 ≤ 22 * M ^ 5 := by
    have hcub := gateNodeBudget_le_cubic N
    have h1 : N * gateNodeBudget B H ≤ M * (3 * (7 * M) * M ^ 3) :=
      Nat.mul_le_mul (by omega) (Nat.le_trans hcub (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hB_le)))
    have h2 : M * (3 * (7 * M) * M ^ 3) = 21 * M ^ 5 := by
      have e1 : 3 * (7 * M) * M ^ 3 = 21 * M ^ 4 := by
        rw [← Nat.mul_assoc 3 7 M, show 3 * 7 = 21 by rfl, Nat.mul_assoc 21 M (M ^ 3),
            Nat.mul_comm M (M ^ 3), ← Nat.pow_succ]
      rw [e1, mul_const_pow 21 M 4]
    rw [h2] at h1
    have hM5 : 1 ≤ M ^ 5 := by
      have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 5) hM1 (Nat.zero_le 5); simpa using this
    change S_fin ≤ N * gateNodeBudget B H at hS
    omega
  have hIterW : iterWorkBudget B H S_fin + 1 ≤ 213501 * M ^ 7 := by
    unfold iterWorkBudget
    have hA : 50 * iterNodeBudget B H * (S_fin + 1) ≤ 7700 * M ^ 7 := by
      have ha := Nat.mul_le_mul (Nat.mul_le_mul_left 50 hP) hS_le
      have heq : 50 * (7 * M ^ 2) * (22 * M ^ 5) = 7700 * M ^ 7 := by
        have hp : M ^ 2 * M ^ 5 = M ^ 7 := by rw [← Nat.pow_add]
        calc 50 * (7 * M ^ 2) * (22 * M ^ 5)
            = (50 * 7 * 22) * (M ^ 2 * M ^ 5) := by
                rw [← Nat.mul_assoc 50 7 (M ^ 2), Nat.mul_assoc (50 * 7) (M ^ 2),
                    Nat.mul_left_comm (M ^ 2) 22 (M ^ 5), ← Nat.mul_assoc]
          _ = 7700 * M ^ 7 := by rw [hp]
      rwa [heq] at ha
    have hB3 : 600 * (iterNodeBudget B H) ^ 3 ≤ 205800 * M ^ 7 := by
      have hp3 : (iterNodeBudget B H) ^ 3 ≤ (7 * M ^ 2) ^ 3 := nat_pow_mono_base hP
      have heq : 600 * (7 * M ^ 2) ^ 3 = 205800 * M ^ 6 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      have h67 : M ^ 6 ≤ M ^ 7 := nat_pow_mono_exp hM1 (by omega)
      have ha := Nat.mul_le_mul_left 600 hp3
      rw [heq] at ha
      exact Nat.le_trans ha (Nat.mul_le_mul_left 205800 h67)
    have hM7 : 1 ≤ M ^ 7 := by
      have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 7) hM1 (Nat.zero_le 7); simpa using this
    omega
  have hOpW : opWorkBudget B H S_fin ≤ 213501 * M ^ 8 := by
    unfold opWorkBudget
    have ha := Nat.mul_le_mul (by omega : H + 3 ≤ M) hIterW
    rw [mul_const_pow 213501 M 7] at ha; exact ha
  have hLcpW : lcpWorkBudget B H S_fin ≤ 427004 * M ^ 9 := by
    unfold lcpWorkBudget
    have hM8 : 1 ≤ M ^ 8 := by
      have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 8) hM1 (Nat.zero_le 8); simpa using this
    have hM9 : 1 ≤ M ^ 9 := by
      have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 9) hM1 (Nat.zero_le 9); simpa using this
    have ha := Nat.mul_le_mul (by omega : H ≤ M) (by omega : 2 * opWorkBudget B H S_fin + 1 ≤ 427003 * M ^ 8)
    rw [mul_const_pow 427003 M 8] at ha
    change H * (2 * opWorkBudget B H S_fin + 1) ≤ 427003 * M ^ 9 at ha
    omega
  have hGateW : gateWorkBudget B H S_fin ≤ 3000000 * M ^ 9 := by
    unfold gateWorkBudget
    have h89 : M ^ 8 ≤ M ^ 9 := nat_pow_mono_exp hM1 (by omega)
    have h59 : M ^ 5 ≤ M ^ 9 := nat_pow_mono_exp hM1 (by omega)
    have hM9 : 1 ≤ M ^ 9 := by
      have := nat_pow_mono_exp (a := M) (k1 := 0) (k2 := 9) hM1 (Nat.zero_le 9); simpa using this
    have h12op : 12 * opWorkBudget B H S_fin ≤ 2562012 * M ^ 9 := by
      have := Nat.mul_le_mul_left 12 (Nat.le_trans hOpW (Nat.mul_le_mul_left 213501 h89))
      rw [← Nat.mul_assoc] at this; exact this
    have h12s : 12 * (S_fin + 1) ≤ 264 * M ^ 9 := by
      have := Nat.mul_le_mul_left 12 (Nat.le_trans hS_le (Nat.mul_le_mul_left 22 h59))
      rw [← Nat.mul_assoc] at this; exact this
    omega
  have hTotM : N * gateWorkBudget B H S_fin + 3 ≤ 3000001 * M ^ 10 := by
    have ha := Nat.mul_le_mul (by omega : N ≤ M) hGateW
    rw [mul_const_pow 3000000 M 9] at ha
    change N * gateWorkBudget B H S_fin ≤ 3000000 * M ^ 10 at ha
    have hM10 : 3 ≤ M ^ 10 := by
      have := nat_pow_mono_exp (a := M) (k1 := 1) (k2 := 10) hM1 (by omega)
      simp only [Nat.pow_one] at this; omega
    omega
  have hM_le : M ≤ 37 * (N + 1) := by omega
  have hM10 : M ^ 10 ≤ 37 ^ 10 * (N + 1) ^ 10 := by
    have := nat_pow_mono_base (k := 10) hM_le
    simpa [Nat.mul_pow] using this
  have hfin := Nat.le_trans hTotM (Nat.mul_le_mul_left 3000001 hM10)
  rw [← Nat.mul_assoc] at hfin
  unfold lohreyPolyCoeff lohreyPolyDeg
  have hle : 3000001 * 37 ^ 10 ≤ 3000001 * 37 ^ 10 + 10 := Nat.le_add_right _ _
  exact Nat.le_trans hfin (Nat.mul_le_mul_right _ hle)

/-! ### Part 3.6: Executable Lohrey `reduceF2SLP` & Headline `CompWP(F_2) ∈ P` Theorems -/

/-- Executable single-loop Lohrey `F_2` SLP reducer over dynamic `DetLCRope` (NEVER flattens!). -/
def reduceF2SLPLoop (B : Nat) (S : F2SLPStore) :
    Nat → DetLCStore × List DetLCF2Rope × Nat
  | 0 => ([], [], 1)
  | k + 1 =>
    let (st, tbl, wPrev) := reduceF2SLPLoop B S k
    match S.getD k (.lit .aPos) with
    | .lit x =>
      let (st', r, wg) := detLCF2Single st x
      (st', tbl ++ [r], wPrev + wg)
    | .sigma u =>
      let ru := tbl.getD u .empty
      (st, tbl ++ [ru.applySigma], wPrev + 1)
    | .cat u v =>
      let ru := tbl.getD u .empty
      let rv := tbl.getD v .empty
      let (st', r, wg) := detLCF2Mul B st ru rv
      (st', tbl ++ [r], wPrev + wg)

def reduceF2SLP (S : F2SLPStore) : DetLCStore × List DetLCF2Rope × Nat :=
  reduceF2SLPLoop (lohreyBits S.length) S S.length

/-- Extract the canonical reduced `DetLCRope` for gate `u` of `S`. -/
def lohreyReducedRope (S : F2SLPStore) (u : Nat) : DetLCStore × DetLCRope × Nat :=
  let (st, tbl, w) := reduceF2SLP S
  (st, (tbl.getD u .empty).fwd, w)

/-- Deterministic polynomial-time `CompWP(F_2)` triviality decider (`evalF2SLP S u = 1` in `F_2`). -/
def lohreyDecideTrivial (S : F2SLPStore) (u : Nat) : Bool :=
  let (_, tbl, _) := reduceF2SLP S
  (tbl.getD u .empty).fwd.isNone

/-- Deterministic polynomial-time `CompWP(F_2)` equivalence decider (`evalF2SLP S u = evalF2SLP S v` in `F_2`):
    `O(1)` canonical `DetLCRope` ID equality check via `theorem_canonRope_unique`! -/
def lohreyDecideEq (S : F2SLPStore) (u v : Nat) : Bool :=
  let (_, tbl, _) := reduceF2SLP S
  (tbl.getD u .empty).fwd == (tbl.getD v .empty).fwd

/-- Explicit deterministic RAM work counter of `lohreyDecideTrivial` / `lohreyDecideEq`. -/
def lohreyCompWPCost (S : F2SLPStore) : Nat :=
  (reduceF2SLP S).2.2 + 2

private theorem list_getD_append_left_eq {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem list_getD_append_last {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD, List.getElem?_append_right (Nat.le_refl xs.length), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem list_getD_ge_length {α : Type} (xs : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

/-- Unconditional structural & polynomial-RAM complexity invariant of `reduceF2SLPLoop`
    (holds for EVERY `S : F2SLPStore`, even without assuming `WFF2SLP S`!). -/
theorem reduceF2SLPLoop_struct_spec (S : F2SLPStore) :
    ∀ k : Nat, k ≤ S.length →
      let res := reduceF2SLPLoop (lohreyBits S.length) S k
      StoreWF res.1 ∧ StoreInterned res.1 ∧
      res.2.1.length = k ∧
      res.1.length ≤ k * gateNodeBudget (lohreyBits S.length) (S.length + 2) ∧
      res.2.2 ≤ k * gateWorkBudget (lohreyBits S.length) (S.length + 2) res.1.length + 1 ∧
      (∀ i < k, ∃ L, L ≤ 2 ^ i ∧ ValidF2RopeStruct res.1 (lohreyBits S.length) (res.2.1.getD i .empty) L) := by
  intro k
  have hB1 : 1 ≤ lohreyBits S.length := by unfold lohreyBits; omega
  have hcapAll := lohreyBits_store_bound S.length
  induction k with
  | zero =>
    intro _
    dsimp only [reduceF2SLPLoop]
    refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      rfl, Nat.zero_le _, by simp, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k' ih =>
    intro hk
    have hprev := ih (by omega)
    dsimp only at hprev
    unfold reduceF2SLPLoop; dsimp only
    rcases hc0 : reduceF2SLPLoop (lohreyBits S.length) S k' with ⟨st, tbl, wPrev⟩
    rw [hc0] at hprev; dsimp only at hprev ⊢
    rcases hprev with ⟨hwf, hint, htbl_len, hst_len, hw_prev, hvalid⟩
    have hstep_cap : st.length + gateNodeBudget (lohreyBits S.length) (S.length + 2) ≤ 2 ^ lohreyBits S.length := by
      have h1 : (k' + 1) * gateNodeBudget (lohreyBits S.length) (S.length + 2) ≤
                (S.length + 1) * gateNodeBudget (lohreyBits S.length) (S.length + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hmul_k : (k' + 1) * gateNodeBudget (lohreyBits S.length) (S.length + 2) =
                  k' * gateNodeBudget (lohreyBits S.length) (S.length + 2) + gateNodeBudget (lohreyBits S.length) (S.length + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    cases S.getD k' (.lit .aPos) with
    | lit x =>
      dsimp only
      have hsg := detLCF2Single_spec st (lohreyBits S.length) x hwf hint
      rcases hc1 : detLCF2Single st x with ⟨st', r, wg⟩
      rw [hc1] at hsg; dsimp only at hsg ⊢
      rcases hsg with ⟨hwf', hint', hext', hvr, hst', hwg⟩
      have hwg_le : wg ≤ gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length := by
        unfold gateWorkBudget; omega
      have hwprev_m : wPrev ≤ k' * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length + 1 := by
        have hm := gateWorkBudget_mono (B := lohreyBits S.length) (H := S.length + 2) (storeExtends_length_le hext')
        have := Nat.mul_le_mul_left k' hm; omega
      have hwm : (k' + 1) * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length =
                 k' * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length +
                 gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length := by
        rw [Nat.add_mul, Nat.one_mul]
      have hg8 : 8 ≤ gateNodeBudget (lohreyBits S.length) (S.length + 2) := by unfold gateNodeBudget; omega
      refine ⟨hwf', hint', by simp [htbl_len], by omega, by omega, ?_⟩
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [r] i .empty (by omega)]
        rcases hvalid i hilt with ⟨L, hL, hvs⟩
        exact ⟨L, hL, validF2RopeStruct_extends hwf hext' hvs⟩
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        exact ⟨1, pow2_pos i, hvr.1⟩
    | sigma u =>
      dsimp only
      let ru := tbl.getD u .empty
      have hru_ex : ∃ L, L ≤ 2 ^ k' ∧ ValidF2RopeStruct st (lohreyBits S.length) ru L := by
        by_cases hu : u < k'
        · rcases hvalid u hu with ⟨L, hL, hvs⟩
          exact ⟨L, Nat.le_trans hL (nat_pow_mono_exp (by omega) (by omega)), hvs⟩
        · have hem : ru = .empty := list_getD_ge_length tbl u .empty (by omega)
          rw [hem]; exact ⟨0, Nat.zero_le _, validF2RopeStruct_empty st (lohreyBits S.length)⟩
      rcases hru_ex with ⟨L, hL, hvs⟩
      have hgw1 : 1 ≤ gateWorkBudget (lohreyBits S.length) (S.length + 2) st.length := by
        unfold gateWorkBudget; omega
      have hwm : (k' + 1) * gateWorkBudget (lohreyBits S.length) (S.length + 2) st.length =
                 k' * gateWorkBudget (lohreyBits S.length) (S.length + 2) st.length +
                 gateWorkBudget (lohreyBits S.length) (S.length + 2) st.length := by
        rw [Nat.add_mul, Nat.one_mul]
      refine ⟨hwf, hint, by simp [htbl_len], by omega, by omega, ?_⟩
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [ru.applySigma] i .empty (by omega)]
        exact hvalid i hilt
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        exact ⟨L, hL, validF2RopeStruct_applySigma hvs⟩
    | cat u v =>
      dsimp only
      let ru := tbl.getD u .empty
      let rv := tbl.getD v .empty
      have hru_ex : ∃ LU, (k' = 0 → LU = 0) ∧ (1 ≤ k' → LU ≤ 2 ^ (k' - 1)) ∧ ValidF2RopeStruct st (lohreyBits S.length) ru LU := by
        by_cases hu : u < k'
        · rcases hvalid u hu with ⟨LU, hLU, hvs⟩
          exact ⟨LU, fun h0 => False.elim (by omega),
            fun _ => Nat.le_trans hLU (nat_pow_mono_exp (by omega) (by omega)), hvs⟩
        · have hem : ru = .empty := list_getD_ge_length tbl u .empty (by omega)
          rw [hem]; exact ⟨0, fun _ => rfl, fun _ => Nat.zero_le _, validF2RopeStruct_empty st (lohreyBits S.length)⟩
      have hrv_ex : ∃ LV, (k' = 0 → LV = 0) ∧ (1 ≤ k' → LV ≤ 2 ^ (k' - 1)) ∧ ValidF2RopeStruct st (lohreyBits S.length) rv LV := by
        by_cases hv : v < k'
        · rcases hvalid v hv with ⟨LV, hLV, hvs⟩
          exact ⟨LV, fun h0 => False.elim (by omega),
            fun _ => Nat.le_trans hLV (nat_pow_mono_exp (by omega) (by omega)), hvs⟩
        · have hem : rv = .empty := list_getD_ge_length tbl v .empty (by omega)
          rw [hem]; exact ⟨0, fun _ => rfl, fun _ => Nat.zero_le _, validF2RopeStruct_empty st (lohreyBits S.length)⟩
      rcases hru_ex with ⟨LU, hLU0, hLU1, hvsU⟩
      rcases hrv_ex with ⟨LV, hLV0, hLV1, hvsV⟩
      have hsum_le : LU + LV ≤ 2 ^ k' := by
        cases k' with
        | zero => rw [hLU0 rfl, hLV0 rfl]; simp
        | succ m =>
          have a := hLU1 (by omega)
          have b := hLV1 (by omega)
          have hp : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
          simp only [Nat.add_sub_cancel] at a b
          omega
      have hHsum : natLog2 (LU + LV) + 1 ≤ S.length + 2 := by
        have hlt : LU + LV < 2 ^ (S.length + 1) := by
          have hp : 2 ^ k' < 2 ^ (k' + 1) := by rw [Nat.pow_succ]; have := pow2_pos k'; omega
          have hp2 : 2 ^ (k' + 1) ≤ 2 ^ (S.length + 1) := nat_pow_mono_exp (by omega) (by omega)
          omega
        have := natLog2_le_of_lt_pow2 hlt
        omega
      have hmul := detLCF2Mul_spec (lohreyBits S.length) (S.length + 2) st ru rv LU LV hB1 hwf hint hvsU hvsV hHsum hstep_cap
      rcases hc1 : detLCF2Mul (lohreyBits S.length) st ru rv with ⟨st', r, wg⟩
      rw [hc1] at hmul; dsimp only at hmul ⊢
      rcases hmul with ⟨hwf', hint', hext', hvsR, _, _, _, _, hst', hwg⟩
      have hwprev_m : wPrev ≤ k' * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length + 1 := by
        have hm := gateWorkBudget_mono (B := lohreyBits S.length) (H := S.length + 2) (storeExtends_length_le hext')
        have := Nat.mul_le_mul_left k' hm; omega
      have hwm : (k' + 1) * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length =
                 k' * gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length +
                 gateWorkBudget (lohreyBits S.length) (S.length + 2) st'.length := by
        rw [Nat.add_mul, Nat.one_mul]
      refine ⟨hwf', hint', by simp [htbl_len], by omega, by omega, ?_⟩
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [r] i .empty (by omega)]
        rcases hvalid i hilt with ⟨L, hL, hvs⟩
        exact ⟨L, hL, validF2RopeStruct_extends hwf hext' hvs⟩
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        exact ⟨_, by omega, hvsR⟩

/-- Exact semantic invariant of `reduceF2SLPLoop` on any well-formed `F2SLPStore`:
    every gate `i < k` stores the exact canonical `DetLCF2Rope` of `reduceF2 (evalF2SLP S i)`! -/
theorem reduceF2SLPLoop_exact_spec (S : F2SLPStore) (hS : WFF2SLP S) :
    ∀ k : Nat, k ≤ S.length →
      let res := reduceF2SLPLoop (lohreyBits S.length) S k
      ∀ i < k, ValidF2Rope res.1 (lohreyBits S.length) (res.2.1.getD i .empty) (reduceF2 (evalF2SLP S i)) := by
  intro k
  have hB1 : 1 ≤ lohreyBits S.length := by unfold lohreyBits; omega
  have hcapAll := lohreyBits_store_bound S.length
  induction k with
  | zero =>
    intro _
    dsimp only
    intro _ h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ k' ih =>
    intro hk
    have hst_prev := reduceF2SLPLoop_struct_spec S k' (by omega)
    have hex_prev := ih (by omega)
    dsimp only at hst_prev hex_prev
    unfold reduceF2SLPLoop; dsimp only
    rcases hc0 : reduceF2SLPLoop (lohreyBits S.length) S k' with ⟨st, tbl, wPrev⟩
    rw [hc0] at hst_prev hex_prev; dsimp only at hst_prev hex_prev ⊢
    rcases hst_prev with ⟨hwf, hint, htbl_len, hst_len, _, _⟩
    have hstep_cap : st.length + gateNodeBudget (lohreyBits S.length) (S.length + 2) ≤ 2 ^ lohreyBits S.length := by
      have h1 : (k' + 1) * gateNodeBudget (lohreyBits S.length) (S.length + 2) ≤
                (S.length + 1) * gateNodeBudget (lohreyBits S.length) (S.length + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hwf_k := hS k' (by omega)
    cases hgate : S.getD k' (.lit .aPos) with
    | lit x =>
      dsimp only
      have hsg := detLCF2Single_spec st (lohreyBits S.length) x hwf hint
      rcases hc1 : detLCF2Single st x with ⟨st', r, wg⟩
      rw [hc1] at hsg; dsimp only at hsg ⊢
      rcases hsg with ⟨_, _, hext', hvr, _, _⟩
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [r] i .empty (by omega)]
        exact validF2Rope_extends hwf hext' (hex_prev i hilt)
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        have hev : evalF2SLP S i = [x] := by rw [evalF2SLP, hgate]
        rw [hev]; exact hvr
    | sigma u =>
      dsimp only
      rw [hgate] at hwf_k
      have hu_lt : u < k' := hwf_k
      let ru := tbl.getD u .empty
      have hvu : ValidF2Rope st (lohreyBits S.length) ru (reduceF2 (evalF2SLP S u)) := hex_prev u hu_lt
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [ru.applySigma] i .empty (by omega)]
        exact hex_prev i hilt
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        have hev : reduceF2 (evalF2SLP S i) = sigmaF2Word (reduceF2 (evalF2SLP S u)) := by
          rw [evalF2SLP, hgate]; simp only [hu_lt, dite_true]; exact reduceF2_sigma _
        rw [hev]; exact validF2Rope_applySigma hvu
    | cat u v =>
      dsimp only
      rw [hgate] at hwf_k
      rcases hwf_k with ⟨hu_lt, hv_lt⟩
      let ru := tbl.getD u .empty
      let rv := tbl.getD v .empty
      let wu := reduceF2 (evalF2SLP S u)
      let wv := reduceF2 (evalF2SLP S v)
      have hvu : ValidF2Rope st (lohreyBits S.length) ru wu := hex_prev u hu_lt
      have hvv : ValidF2Rope st (lohreyBits S.length) rv wv := hex_prev v hv_lt
      have hsum_le : wu.length + wv.length ≤ 2 ^ k' := by
        have h1 : wu.length ≤ 2 ^ u := Nat.le_trans (reduceF2_length_le _) (evalF2SLP_length_le_pow2 S u)
        have h2 : wv.length ≤ 2 ^ v := Nat.le_trans (reduceF2_length_le _) (evalF2SLP_length_le_pow2 S v)
        have hp1 : 2 ^ u ≤ 2 ^ (k' - 1) := nat_pow_mono_exp (by omega) (by omega)
        have hp2 : 2 ^ v ≤ 2 ^ (k' - 1) := nat_pow_mono_exp (by omega) (by omega)
        have hsum : 2 ^ (k' - 1) + 2 ^ (k' - 1) = 2 ^ k' := by
          have h2 : 2 ^ ((k' - 1) + 1) = 2 ^ (k' - 1) * 2 := Nat.pow_succ 2 (k' - 1)
          rw [show (k' - 1) + 1 = k' by omega] at h2; omega
        omega
      have hHsum : natLog2 (wu.length + wv.length) + 1 ≤ S.length + 2 := by
        have hlt : wu.length + wv.length < 2 ^ (S.length + 1) := by
          have hp : 2 ^ k' < 2 ^ (k' + 1) := by rw [Nat.pow_succ]; have := pow2_pos k'; omega
          have hp2 : 2 ^ (k' + 1) ≤ 2 ^ (S.length + 1) := nat_pow_mono_exp (by omega) (by omega)
          omega
        have := natLog2_le_of_lt_pow2 hlt
        omega
      have hmul := detLCF2Mul_spec (lohreyBits S.length) (S.length + 2) st ru rv wu.length wv.length hB1 hwf hint hvu.1 hvv.1 hHsum hstep_cap
      rcases hc1 : detLCF2Mul (lohreyBits S.length) st ru rv with ⟨st', r, wg⟩
      rw [hc1] at hmul; dsimp only at hmul ⊢
      rcases hmul with ⟨_, _, hext', hvsR, hflF, hflI, hflS, hflSI, _, _⟩
      intro i hi
      by_cases hilt : i < k'
      · rw [list_getD_append_left_eq tbl [r] i .empty (by omega)]
        exact validF2Rope_extends hwf hext' (hex_prev i hilt)
      · have hieq : i = k' := by omega
        subst hieq; rw [← htbl_len, list_getD_append_last, htbl_len]
        have hev : reduceF2 (evalF2SLP S i) = reduceF2 (wu ++ wv) := by
          rw [evalF2SLP, hgate]; simp only [hu_lt, hv_lt, dite_true]
          rw [reduceF2_append_left, reduceF2_append_right]
        have hcancel := theorem_f2_reduce_append_via_lcp wu wv (reduceF2_isReduced _) (reduceF2_isReduced _)
        dsimp only at hcancel
        let c := listLCPNat (encF2Word (invF2Word wu)) (encF2Word wv)
        have hc_eq : listLCPNat (ropeFlatten st ru.revInv) (ropeFlatten st rv.fwd) = c := by
          rw [hvu.2.2.1, hvv.2.1]
        rw [hc_eq] at hvsR hflF hflI hflS hflSI
        have hlen_red : (reduceF2 (wu ++ wv)).length = (wu.length - c) + (wv.length - c) := by
          rw [hcancel.2.2.2.1, List.length_append, List.length_take, List.length_drop]
          have := hcancel.1; omega
        rw [hev]
        refine ⟨by rw [hlen_red]; exact hvsR, ?_, ?_, ?_, ?_⟩
        · rw [hflF, hvu.2.1, hvv.2.1, encF2Word_take, encF2Word_drop, ← encF2Word_append, ← hcancel.2.2.2.1]
        · rw [hflI, hvv.2.2.1, hvu.2.2.1, encF2Word_take, encF2Word_drop, ← encF2Word_append, ← hcancel.2.2.2.2.1]
        · rw [hflS, hvu.2.2.2.1, hvv.2.2.2.1, encF2Word_take, encF2Word_drop, ← encF2Word_append, ← hcancel.2.2.2.2.2.1]
        · rw [hflSI, hvv.2.2.2.2, hvu.2.2.2.2, encF2Word_take, encF2Word_drop, ← encF2Word_append, ← hcancel.2.2.2.2.2.2]

/-- **Headline Theorem 3.1 (`theorem_reduceF2SLP_freely_reduced` — ZERO `Classical.choice`!)**:
    The reduced `DetLCRope` computed by `reduceF2SLP` always represents a 100% freely reduced `F_2` word! -/
theorem theorem_reduceF2SLP_freely_reduced (S : F2SLPStore) (hS : WFF2SLP S) (u : Nat) (hu : u < S.length) :
    let res := lohreyReducedRope S u
    ∃ w : List F2Lit, IsF2Reduced w ∧ ropeFlatten res.1 res.2.1 = encF2Word w := by
  unfold lohreyReducedRope reduceF2SLP
  have hex := reduceF2SLPLoop_exact_spec S hS S.length (Nat.le_refl _) u hu
  rcases hc : reduceF2SLPLoop (lohreyBits S.length) S S.length with ⟨st, tbl, w⟩
  rw [hc] at hex; dsimp only at hex ⊢
  exact ⟨reduceF2 (evalF2SLP S u), reduceF2_isReduced _, hex.2.1⟩

/-- **Headline Theorem 3.2 (`theorem_reduceF2SLP_exact` — ZERO `Classical.choice`!)**:
    The reduced `DetLCRope` computed by `reduceF2SLP` flattens bit-for-bit to `encF2Word (reduceF2 (evalF2SLP S u))`! -/
theorem theorem_reduceF2SLP_exact (S : F2SLPStore) (hS : WFF2SLP S) (u : Nat) (hu : u < S.length) :
    let res := lohreyReducedRope S u
    StoreWF res.1 ∧ StoreInterned res.1 ∧
    IsCanonRope res.1 (lohreyBits S.length) res.2.1 ∧
    ropeFlatten res.1 res.2.1 = encF2Word (reduceF2 (evalF2SLP S u)) := by
  unfold lohreyReducedRope reduceF2SLP
  have hst := reduceF2SLPLoop_struct_spec S S.length (Nat.le_refl _)
  have hex := reduceF2SLPLoop_exact_spec S hS S.length (Nat.le_refl _) u hu
  dsimp only at hst hex
  rcases hc : reduceF2SLPLoop (lohreyBits S.length) S S.length with ⟨st, tbl, w⟩
  rw [hc] at hst hex; dsimp only at hst hex ⊢
  exact ⟨hst.1, hst.2.1, canonRopeBounded_to_isCanon hex.1.1, hex.2.1⟩

/-- **Headline Theorem 3.3 (`theorem_lohrey_compWP_F2_decides_exact` — ZERO `Classical.choice`!)**:
    1. `lohreyDecideTrivial S u = true ↔ reduceF2 (evalF2SLP S u) = []` (exact triviality in `F_2`);
    2. `lohreyDecideEq S u v = true ↔ F2Eq (evalF2SLP S u) (evalF2SLP S v)` (exact word-problem equality in `F_2`,
       decided in `O(1)` via canonical `DetLCRope` root ID equality!). -/
theorem theorem_lohrey_compWP_F2_decides_exact (S : F2SLPStore) (hS : WFF2SLP S) :
    (∀ u < S.length, lohreyDecideTrivial S u = true ↔ reduceF2 (evalF2SLP S u) = []) ∧
    (∀ u < S.length, ∀ v < S.length,
      lohreyDecideEq S u v = true ↔ F2Eq (evalF2SLP S u) (evalF2SLP S v)) := by
  have hst := reduceF2SLPLoop_struct_spec S S.length (Nat.le_refl _)
  have hex := reduceF2SLPLoop_exact_spec S hS S.length (Nat.le_refl _)
  dsimp only at hst hex
  unfold lohreyDecideTrivial lohreyDecideEq reduceF2SLP
  rcases hc : reduceF2SLPLoop (lohreyBits S.length) S S.length with ⟨st, tbl, w⟩
  rw [hc] at hst hex; dsimp only at hst hex ⊢
  rcases hst with ⟨hwf, hint, _, _, _, _⟩
  constructor
  · intro u hu
    have hvu := hex u hu
    have hcr := canonRopeBounded_to_isCanon hvu.1.1
    have huniq := theorem_canonRope_unique hwf hint hcr (r2 := none) trivial
    change ropeFlatten st (tbl.getD u .empty).fwd = [] ↔ (tbl.getD u .empty).fwd = none at huniq
    rw [hvu.2.1] at huniq
    have hnone : ((tbl.getD u .empty).fwd).isNone = true ↔ (tbl.getD u .empty).fwd = none := by
      cases (tbl.getD u .empty).fwd <;> simp
    rw [hnone, ← huniq]
    constructor
    · intro h; exact encF2Word_inj h
    · intro h; rw [h]; rfl
  · intro u hu v hv
    have hvu := hex u hu
    have hvv := hex v hv
    have hcrU := canonRopeBounded_to_isCanon hvu.1.1
    have hcrV := canonRopeBounded_to_isCanon hvv.1.1
    have huniq := theorem_canonRope_unique hwf hint hcrU hcrV
    rw [hvu.2.1, hvv.2.1] at huniq
    simp only [optNat_beq_eq_true_iff, ← huniq]
    unfold F2Eq
    exact ⟨encF2Word_inj, fun h => by rw [h]⟩

/-- **Headline Theorem 3.4 (`theorem_lohrey_compWP_F2_poly_ram_time` — ZERO `Classical.choice`!)**:
    Unconditional deterministic polynomial RAM time bound for Lohrey's `CompWP(F_2)` algorithm:
    for EVERY `S : F2SLPStore`, `lohreyCompWPCost S ≤ lohreyPolyCoeff * (S.length + 1) ^ 10`! -/
theorem theorem_lohrey_compWP_F2_poly_ram_time (S : F2SLPStore) :
    lohreyCompWPCost S ≤ lohreyPolyCoeff * (S.length + 1) ^ lohreyPolyDeg := by
  unfold lohreyCompWPCost reduceF2SLP
  have hst := reduceF2SLPLoop_struct_spec S S.length (Nat.le_refl _)
  dsimp only at hst
  rcases hc : reduceF2SLPLoop (lohreyBits S.length) S S.length with ⟨st, tbl, w⟩
  rw [hc] at hst; dsimp only at hst ⊢
  rcases hst with ⟨_, _, _, hst_len, hw_bd, _⟩
  have hpoly := lohrey_work_poly_bound S.length st.length hst_len
  omega

/-- **Headline Theorem 3.5 (`theorem_lohrey_compWP_F2_in_P` — WORLD'S FIRST STANDALONE ZERO-`Classical.choice`
    LEAN `4.24.0` PROOF OF LOHREY'S THEOREM `CompWP(F_2) ∈ P`!)**:
    Combines exact free reduction, exact triviality & equivalence decision, and explicit deterministic
    polynomial RAM time `≤ lohreyPolyCoeff * (|S| + 1)^10` with ZERO randomness and ZERO hashing! -/
theorem theorem_lohrey_compWP_F2_in_P :
    (∀ (S : F2SLPStore), WFF2SLP S → ∀ u < S.length,
      let res := lohreyReducedRope S u
      IsF2Reduced (reduceF2 (evalF2SLP S u)) ∧
      ropeFlatten res.1 res.2.1 = encF2Word (reduceF2 (evalF2SLP S u)) ∧
      (lohreyDecideTrivial S u = true ↔ reduceF2 (evalF2SLP S u) = [])) ∧
    (∀ (S : F2SLPStore), WFF2SLP S → ∀ u < S.length, ∀ v < S.length,
      lohreyDecideEq S u v = true ↔ F2Eq (evalF2SLP S u) (evalF2SLP S v)) ∧
    (∀ (S : F2SLPStore), lohreyCompWPCost S ≤ lohreyPolyCoeff * (S.length + 1) ^ lohreyPolyDeg) := by
  refine ⟨?_, ?_, theorem_lohrey_compWP_F2_poly_ram_time⟩
  · intro S hS u hu
    have hex := theorem_reduceF2SLP_exact S hS u hu
    have hdec := (theorem_lohrey_compWP_F2_decides_exact S hS).1 u hu
    exact ⟨reduceF2_isReduced _, hex.2.2.2, hdec⟩
  · intro S hS u hu v hv
    exact (theorem_lohrey_compWP_F2_decides_exact S hS).2 u hu v hv

/-! ### Part 4.2: Faithful Embedding `W = *_o C_2 ↪ F_2 ⋊_{σ_{F_2}} C_2` & Linear `COMM` Compiler -/

def reduceWStep : Nat → List Nat → List Nat
  | x, [] => [x]
  | x, y :: ys => if x = y then ys else x :: y :: ys

def reduceW : List Nat → List Nat
  | [] => []
  | x :: xs => reduceWStep x (reduceW xs)

def ReflEq (u v : List Nat) : Prop := reduceW u = reduceW v

instance : DecidableRel ReflEq := fun u v =>
  inferInstanceAs (Decidable (reduceW u = reduceW v))

def reflConj (h l : List Nat) : List Nat := h ++ l ++ h

def IsWReduced : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: tl => x ≠ y ∧ IsWReduced (y :: tl)

private theorem reduceWStep_isReduced (x : Nat) (ys : List Nat) (h : IsWReduced ys) :
    IsWReduced (reduceWStep x ys) := by
  cases ys with
  | nil => trivial
  | cons y tl =>
    simp only [reduceWStep]
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true]
      cases tl with
      | nil => trivial
      | cons z zs => exact h.2
    · simp only [hxy, ite_false]; exact ⟨hxy, h⟩

theorem reduceW_isReduced (u : List Nat) : IsWReduced (reduceW u) := by
  induction u with
  | nil => trivial
  | cons x xs ih => exact reduceWStep_isReduced x (reduceW xs) ih

def semiMul (p q : List F2Lit × Bool) : List F2Lit × Bool :=
  (p.1 ++ (if p.2 then sigmaF2Word q.1 else q.1), xor p.2 q.2)

def SemiEq (p q : List F2Lit × Bool) : Prop :=
  F2Eq p.1 q.1 ∧ p.2 = q.2

def nielsenAtom (o : Nat) : List F2Lit :=
  List.replicate o .aPos ++ [.bNeg] ++ List.replicate o .aNeg

def embedW : List Nat → List F2Lit × Bool
  | [] => ([], false)
  | o :: os => semiMul (nielsenAtom o, true) (embedW os)

private def decodeBPosGo (curA : Int) (p : Bool) : List F2Lit → List Nat
  | [] => []
  | .aPos :: tl => decodeBPosGo (curA + 1) p tl
  | .aNeg :: tl => decodeBPosGo (curA - 1) p tl
  | .bNeg :: tl => curA.toNat :: decodeBPosGo curA (!p) tl
  | .bPos :: tl => curA.toNat :: decodeBPosGo curA (!p) tl

private theorem sigmaF2Word_replicate_aPos (o : Nat) :
    sigmaF2Word (List.replicate o .aPos) = List.replicate o .aPos := by
  induction o with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]; simp only [sigmaF2Word, List.map_cons, sigmaLit]
    exact congrArg (List.cons .aPos) ih

private theorem sigmaF2Word_replicate_aNeg (o : Nat) :
    sigmaF2Word (List.replicate o .aNeg) = List.replicate o .aNeg := by
  induction o with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]; simp only [sigmaF2Word, List.map_cons, sigmaLit]
    exact congrArg (List.cons .aNeg) ih

private theorem reduceF2_replicate_aNeg_aPos_cancel (o : Nat) (tl : List F2Lit) :
    reduceF2 (List.replicate o .aNeg ++ List.replicate o .aPos ++ tl) = reduceF2 tl := by
  induction o generalizing tl with
  | zero => simp
  | succ k ih =>
    have h1 : List.replicate (k + 1) F2Lit.aNeg = List.replicate k F2Lit.aNeg ++ [.aNeg] :=
      List.replicate_succ'
    rw [h1, List.replicate_succ, List.append_assoc, List.append_assoc, List.cons_append, List.nil_append]
    have hmid : reduceF2 (.aNeg :: (.aPos :: List.replicate k .aPos ++ tl)) =
                reduceF2 (List.replicate k .aPos ++ tl) := by
      simp only [List.cons_append, reduceF2]
      exact reduceF2Step_cancel .aNeg (reduceF2 (List.replicate k .aPos ++ tl)) (reduceF2_isReduced _)
    rw [reduceF2_append_right (List.replicate k .aNeg), hmid, ← reduceF2_append_right, ← List.append_assoc]
    exact ih tl

private theorem reduceF2_nielsen_self_cancel (o : Nat) :
    reduceF2 (nielsenAtom o ++ sigmaF2Word (nielsenAtom o)) = [] := by
  unfold nielsenAtom
  have hs : sigmaF2Word (List.replicate o F2Lit.aPos ++ [F2Lit.bNeg] ++ List.replicate o F2Lit.aNeg) =
            List.replicate o F2Lit.aPos ++ [F2Lit.bPos] ++ List.replicate o F2Lit.aNeg := by
    simp only [sigmaF2Word, List.map_append, List.map_cons, List.map_nil, sigmaLit]
    have hp := sigmaF2Word_replicate_aPos o
    have hn := sigmaF2Word_replicate_aNeg o
    unfold sigmaF2Word at hp hn; rw [hp, hn]
  rw [hs]
  have hassoc :
      (List.replicate o F2Lit.aPos ++ [F2Lit.bNeg] ++ List.replicate o F2Lit.aNeg) ++
      (List.replicate o F2Lit.aPos ++ [F2Lit.bPos] ++ List.replicate o F2Lit.aNeg) =
      List.replicate o F2Lit.aPos ++ (F2Lit.bNeg :: (List.replicate o F2Lit.aNeg ++ List.replicate o F2Lit.aPos ++ ([F2Lit.bPos] ++ List.replicate o F2Lit.aNeg))) := by
    simp [List.append_assoc]
  rw [hassoc, reduceF2_append_right (List.replicate o F2Lit.aPos)]
  simp only [reduceF2]
  rw [reduceF2_replicate_aNeg_aPos_cancel o ([F2Lit.bPos] ++ List.replicate o F2Lit.aNeg)]
  simp only [List.cons_append, List.nil_append, reduceF2]
  change reduceF2 (List.replicate o F2Lit.aPos ++
    reduceF2Step F2Lit.bNeg (reduceF2Step (invLit F2Lit.bNeg) (reduceF2 (List.replicate o F2Lit.aNeg)))) = []
  rw [reduceF2Step_cancel F2Lit.bNeg (reduceF2 (List.replicate o F2Lit.aNeg)) (reduceF2_isReduced _)]
  rw [← reduceF2_append_right]
  have hrev : ∀ n : Nat, List.replicate n F2Lit.aNeg = invF2Word (List.replicate n F2Lit.aPos) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold invF2Word at ih ⊢
      rw [List.replicate_succ', List.replicate_succ (n := k) (a := F2Lit.aPos),
          List.map_cons, List.reverse_cons, ih]; rfl
  rw [hrev o]
  exact reduceF2_mul_inv (List.replicate o F2Lit.aPos)

theorem embedW_parity (u : List Nat) : (embedW u).2 = decide (u.length % 2 = 1) := by
  induction u with
  | nil => rfl
  | cons o os ih =>
    simp only [embedW, semiMul, ih, List.length_cons]
    cases h : os.length % 2 with
    | zero =>
      have h1 : (os.length + 1) % 2 = 1 := by omega
      simp [h1]
    | succ r =>
      have h1 : r = 0 := by omega
      subst h1
      have h2 : (os.length + 1) % 2 = 0 := by omega
      simp [h2]

theorem embedW_hom_append (u v : List Nat) :
    SemiEq (embedW (u ++ v)) (semiMul (embedW u) (embedW v)) := by
  induction u with
  | nil => simp [embedW, semiMul, SemiEq, F2Eq]
  | cons o os ih =>
    rcases ih with ⟨hf, hp⟩
    unfold SemiEq at *
    simp only [List.cons_append, embedW, semiMul, ite_true] at *
    constructor
    · unfold F2Eq at hf ⊢
      rw [reduceF2_append_right, reduceF2_sigma, hf, ← reduceF2_sigma, ← reduceF2_append_right]
      simp only [sigmaF2Word, List.map_append, List.append_assoc]
      cases hpar : (embedW os).2 with
      | false => simp only [Bool.xor_false, Bool.false_eq_true, ite_false, ite_true]
      | true =>
        simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        change reduceF2 (nielsenAtom o ++ (sigmaF2Word (embedW os).1 ++ sigmaF2Word (sigmaF2Word (embedW v).1))) =
               reduceF2 (nielsenAtom o ++ (sigmaF2Word (embedW os).1 ++ (embedW v).1))
        rw [sigmaF2Word_sigmaF2Word]
    · rw [hp]; cases (embedW os).2 <;> cases (embedW v).2 <;> rfl

theorem embedW_respects_reduceW (u : List Nat) : SemiEq (embedW u) (embedW (reduceW u)) := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rcases ih with ⟨hf, hp⟩
    simp only [reduceW]
    cases hr : reduceW os with
    | nil =>
      rw [hr] at hf hp
      simp only [reduceWStep, embedW, semiMul, SemiEq, F2Eq, ite_true] at hf hp ⊢
      exact ⟨by rw [reduceF2_append_right, reduceF2_sigma, hf, ← reduceF2_sigma, ← reduceF2_append_right], by rw [hp]⟩
    | cons y tl =>
      rw [hr] at hf hp
      simp only [reduceWStep]
      by_cases hoy : o = y
      · subst hoy
        simp only [ite_true, embedW, semiMul, SemiEq, F2Eq] at hf hp ⊢
        constructor
        · rw [reduceF2_append_right, reduceF2_sigma, hf, ← reduceF2_sigma, ← reduceF2_append_right]
          have h1 : sigmaF2Word (nielsenAtom o ++ sigmaF2Word (embedW tl).1) =
                    sigmaF2Word (nielsenAtom o) ++ (embedW tl).1 := by
            rw [sigmaF2Word_append, sigmaF2Word_sigmaF2Word]
          rw [h1, ← List.append_assoc, reduceF2_append_left, reduceF2_nielsen_self_cancel o]; rfl
        · rw [hp]; cases (embedW tl).2 <;> rfl
      · simp only [hoy, ite_false, embedW, semiMul, SemiEq, F2Eq, ite_true] at hf hp ⊢
        exact ⟨by rw [reduceF2_append_right, reduceF2_sigma, hf, ← reduceF2_sigma, ← reduceF2_append_right], by rw [hp]⟩

def aPow (z : Int) : List F2Lit :=
  if 0 ≤ z then List.replicate z.toNat .aPos else List.replicate (-z).toNat .aNeg

def normalF2FromW (curA : Int) (par : Bool) : List Nat → List F2Lit
  | [] => aPow (-curA)
  | o :: os =>
    aPow ((o : Int) - curA) ++ [if par then .bPos else .bNeg] ++ normalF2FromW (o : Int) (!par) os

private theorem decodeBPosGo_aPow (curA z : Int) (par : Bool) (rest : List F2Lit) :
    decodeBPosGo curA par (aPow z ++ rest) = decodeBPosGo (curA + z) par rest := by
  unfold aPow
  by_cases hz : 0 ≤ z
  · simp only [hz, ite_true]
    have hgo : ∀ (k : Nat) (c : Int),
        decodeBPosGo c par (List.replicate k .aPos ++ rest) = decodeBPosGo (c + (k : Int)) par rest := by
      intro k; induction k with
      | zero => intro c; simp
      | succ k' ih =>
        intro c; simp only [List.replicate_succ, List.cons_append, decodeBPosGo]
        rw [ih (c + 1), show c + 1 + (k' : Int) = c + ((k' + 1 : Nat) : Int) by omega]
    rw [hgo z.toNat curA, Int.toNat_of_nonneg hz]
  · simp only [hz, ite_false]
    have hgo : ∀ (k : Nat) (c : Int),
        decodeBPosGo c par (List.replicate k .aNeg ++ rest) = decodeBPosGo (c - (k : Int)) par rest := by
      intro k; induction k with
      | zero => intro c; simp
      | succ k' ih =>
        intro c; simp only [List.replicate_succ, List.cons_append, decodeBPosGo]
        rw [ih (c - 1), show c - 1 - (k' : Int) = c - ((k' + 1 : Nat) : Int) by omega]
    rw [hgo (-z).toNat curA, Int.toNat_of_nonneg (by omega : 0 ≤ -z), show curA - -z = curA + z by omega]

private theorem decodeBPosGo_normalF2FromW (curA : Int) (par : Bool) (w : List Nat) :
    decodeBPosGo curA par (normalF2FromW curA par w) = w := by
  induction w generalizing curA par with
  | nil =>
    unfold normalF2FromW
    have h := decodeBPosGo_aPow curA (-curA) par []
    simp only [List.append_nil] at h; rw [h]; rfl
  | cons o os ih =>
    unfold normalF2FromW
    rw [List.append_assoc, decodeBPosGo_aPow, show curA + ((o : Int) - curA) = (o : Int) by omega]
    cases par <;> simp [decodeBPosGo, ih]

private theorem reduceF2_aPow_add (x y : Int) :
    reduceF2 (aPow x ++ aPow y) = aPow (x + y) := by
  have hredPos : ∀ k : Nat, reduceF2 (List.replicate k .aPos) = List.replicate k .aPos := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [List.replicate_succ, reduceF2, ih]
      cases k' <;> simp [List.replicate_succ, reduceF2Step, invLit]
  have hredNeg : ∀ k : Nat, reduceF2 (List.replicate k .aNeg) = List.replicate k .aNeg := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [List.replicate_succ, reduceF2, ih]
      cases k' <;> simp [List.replicate_succ, reduceF2Step, invLit]
  have hposNeg : ∀ a b : Nat,
      reduceF2 (List.replicate a .aPos ++ List.replicate b .aNeg) =
      if b ≤ a then List.replicate (a - b) .aPos else List.replicate (b - a) .aNeg := by
    intro a; induction a with
    | zero =>
      intro b; simp only [List.replicate_zero, List.nil_append, hredNeg]
      cases b with
      | zero => rw [if_pos (Nat.le_refl 0)]; rfl
      | succ b' => rw [if_neg (by omega)]; rfl
    | succ a' ih =>
      intro b; cases b with
      | zero => rw [List.replicate_zero, List.append_nil, hredPos, if_pos (Nat.zero_le _), Nat.sub_zero]
      | succ b' =>
        rw [List.replicate_succ', List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
        have hm : reduceF2 (.aPos :: .aNeg :: List.replicate b' .aNeg) = reduceF2 (List.replicate b' .aNeg) := by
          simp only [reduceF2]
          exact reduceF2Step_cancel .aPos (reduceF2 (List.replicate b' .aNeg)) (reduceF2_isReduced _)
        rw [reduceF2_append_right (List.replicate a' .aPos), hm, ← reduceF2_append_right, ih b']
        by_cases hle : b' ≤ a'
        · rw [if_pos hle, if_pos (by omega : b' + 1 ≤ a' + 1), show a' + 1 - (b' + 1) = a' - b' by omega]
        · rw [if_neg hle, if_neg (by omega : ¬ (b' + 1 ≤ a' + 1)), show b' + 1 - (a' + 1) = b' - a' by omega]
  have hnegPos : ∀ a b : Nat,
      reduceF2 (List.replicate a .aNeg ++ List.replicate b .aPos) =
      if b ≤ a then List.replicate (a - b) .aNeg else List.replicate (b - a) .aPos := by
    intro a; induction a with
    | zero =>
      intro b; simp only [List.replicate_zero, List.nil_append, hredPos]
      cases b with
      | zero => rw [if_pos (Nat.le_refl 0)]; rfl
      | succ b' => rw [if_neg (by omega)]; rfl
    | succ a' ih =>
      intro b; cases b with
      | zero => rw [List.replicate_zero, List.append_nil, hredNeg, if_pos (Nat.zero_le _), Nat.sub_zero]
      | succ b' =>
        rw [List.replicate_succ', List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
        have hm : reduceF2 (.aNeg :: .aPos :: List.replicate b' .aPos) = reduceF2 (List.replicate b' .aPos) := by
          simp only [reduceF2]
          exact reduceF2Step_cancel .aNeg (reduceF2 (List.replicate b' .aPos)) (reduceF2_isReduced _)
        rw [reduceF2_append_right (List.replicate a' .aNeg), hm, ← reduceF2_append_right, ih b']
        by_cases hle : b' ≤ a'
        · rw [if_pos hle, if_pos (by omega : b' + 1 ≤ a' + 1), show a' + 1 - (b' + 1) = a' - b' by omega]
        · rw [if_neg hle, if_neg (by omega : ¬ (b' + 1 ≤ a' + 1)), show b' + 1 - (a' + 1) = b' - a' by omega]
  unfold aPow
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x + y := by omega
    simp only [hx, hy, hxy, ite_true, ← list_replicate_add, hredPos]
    rw [show x.toNat + y.toNat = (x + y).toNat by omega]
  · simp only [hx, hy, ite_true, ite_false, hposNeg]
    by_cases hxy : 0 ≤ x + y
    · rw [if_pos (by omega : (-y).toNat ≤ x.toNat), if_pos hxy, show x.toNat - (-y).toNat = (x + y).toNat by omega]
    · rw [if_neg (by omega : ¬ ((-y).toNat ≤ x.toNat)), if_neg hxy, show (-y).toNat - x.toNat = (-(x + y)).toNat by omega]
  · simp only [hx, hy, ite_true, ite_false, hnegPos]
    by_cases hxy : 0 ≤ x + y
    · by_cases heq : x + y = 0
      · rw [if_pos (by omega : y.toNat ≤ (-x).toNat), if_pos hxy, show (-x).toNat - y.toNat = 0 by omega, heq]; rfl
      · rw [if_neg (by omega : ¬ (y.toNat ≤ (-x).toNat)), if_pos hxy, show y.toNat - (-x).toNat = (x + y).toNat by omega]
    · rw [if_pos (by omega : y.toNat ≤ (-x).toNat), if_neg hxy, show (-x).toNat - y.toNat = (-(x + y)).toNat by omega]
  · have hxy : ¬ (0 ≤ x + y) := by omega
    simp only [hx, hy, hxy, ite_false, ← list_replicate_add, hredNeg]
    rw [show (-x).toNat + (-y).toNat = (-(x + y)).toNat by omega]

private theorem reduceF2_aPow_cons_b (z : Int) (b : F2Lit) (hb : b = .bPos ∨ b = .bNeg) (tl : List F2Lit)
    (htl : reduceF2 tl = tl) (hhead : ∀ h r, tl = h :: r → invLit b ≠ h) :
    reduceF2 (aPow z ++ b :: tl) = aPow z ++ b :: tl := by
  have hb_step : reduceF2 (b :: tl) = b :: tl := by
    simp only [reduceF2, htl]
    cases tl with
    | nil => rfl
    | cons h r => unfold reduceF2Step; simp [hhead h r rfl]
  have ha_pos : ∀ k : Nat, reduceF2 (List.replicate k .aPos ++ b :: tl) = List.replicate k .aPos ++ b :: tl := by
    intro k; induction k with
    | zero => exact hb_step
    | succ k' ih =>
      simp only [List.replicate_succ, List.cons_append, reduceF2, ih]
      cases k' with
      | zero => simp only [List.replicate_zero, List.nil_append, reduceF2Step, invLit]; rcases hb with rfl | rfl <;> rfl
      | succ k'' => simp [List.replicate_succ, reduceF2Step, invLit]
  have ha_neg : ∀ k : Nat, reduceF2 (List.replicate k .aNeg ++ b :: tl) = List.replicate k .aNeg ++ b :: tl := by
    intro k; induction k with
    | zero => exact hb_step
    | succ k' ih =>
      simp only [List.replicate_succ, List.cons_append, reduceF2, ih]
      cases k' with
      | zero => simp only [List.replicate_zero, List.nil_append, reduceF2Step, invLit]; rcases hb with rfl | rfl <;> rfl
      | succ k'' => simp [List.replicate_succ, reduceF2Step, invLit]
  unfold aPow
  by_cases hz : 0 ≤ z
  · simp only [hz, ite_true]; exact ha_pos z.toNat
  · simp only [hz, ite_false]; exact ha_neg (-z).toNat

private theorem normalF2FromW_is_reduced (curA : Int) (par : Bool) (w : List Nat)
    (hw : IsWReduced w) (hcur : ∀ o os, w = o :: os → (o : Int) ≠ curA) :
    reduceF2 (normalF2FromW curA par w) = normalF2FromW curA par w ∧
    (∀ h r, normalF2FromW curA par w = h :: r → (h = .aPos ∨ h = .aNeg) ∨ (w = [] ∧ False)) := by
  induction w generalizing curA par with
  | nil =>
    unfold normalF2FromW
    have h0 := reduceF2_aPow_add (-curA) 0
    simp only [Int.add_zero] at h0
    have ha0 : aPow 0 = [] := rfl
    rw [ha0, List.append_nil] at h0
    refine ⟨h0, ?_⟩
    intro h r heq
    unfold aPow at heq
    by_cases hc : 0 ≤ -curA
    · simp only [hc, ite_true] at heq
      cases htn : (-curA).toNat with
      | zero => rw [htn] at heq; cases heq
      | succ k => rw [htn, List.replicate_succ] at heq; cases heq; exact Or.inl (Or.inl rfl)
    · simp only [hc, ite_false] at heq
      cases htn : (-(-curA)).toNat with
      | zero => rw [htn] at heq; cases heq
      | succ k => rw [htn, List.replicate_succ] at heq; cases heq; exact Or.inl (Or.inr rfl)
  | cons o os ih =>
    have hdiff : (o : Int) - curA ≠ 0 := by have hne := hcur o os rfl; omega
    have hos_red : IsWReduced os := by cases os with | nil => trivial | cons _ _ => exact hw.2
    have hos_ne : ∀ o2 os2, os = o2 :: os2 → (o2 : Int) ≠ (o : Int) := by
      intro o2 os2 heq; subst heq; have h1 : o ≠ o2 := hw.1; omega
    rcases ih (o : Int) (!par) hos_red hos_ne with ⟨hred_os, hhead_os⟩
    have hnot_inv : ∀ h r, normalF2FromW (o : Int) (!par) os = h :: r →
        invLit (if par then .bPos else .bNeg) ≠ h := by
      intro h r hhr
      rcases hhead_os h r hhr with (rfl | rfl) | ⟨_, hf⟩
      · cases par <;> decide
      · cases par <;> decide
      · exact False.elim hf
    have hred := reduceF2_aPow_cons_b ((o : Int) - curA) (if par then .bPos else .bNeg)
      (by cases par <;> simp) (normalF2FromW (o : Int) (!par) os) hred_os hnot_inv
    unfold normalF2FromW
    rw [List.append_assoc]
    refine ⟨hred, ?_⟩
    intro h r heq
    unfold aPow at heq
    by_cases hz : 0 ≤ (o : Int) - curA
    · simp only [hz, ite_true] at heq
      have hpos : 1 ≤ ((o : Int) - curA).toNat := by omega
      cases htn : ((o : Int) - curA).toNat with
      | zero => omega
      | succ k => rw [htn, List.replicate_succ, List.cons_append] at heq; cases heq; exact Or.inl (Or.inl rfl)
    · simp only [hz, ite_false] at heq
      have hpos : 1 ≤ (-((o : Int) - curA)).toNat := by omega
      cases htn : (-((o : Int) - curA)).toNat with
      | zero => omega
      | succ k => rw [htn, List.replicate_succ, List.cons_append] at heq; cases heq; exact Or.inl (Or.inr rfl)

private theorem sigmaF2Word_aPow (z : Int) : sigmaF2Word (aPow z) = aPow z := by
  unfold aPow
  by_cases hz : 0 ≤ z
  · simp only [hz, ite_true]; exact sigmaF2Word_replicate_aPos z.toNat
  · simp only [hz, ite_false]; exact sigmaF2Word_replicate_aNeg (-z).toNat

private theorem sigmaF2Word_normalF2FromW (curA : Int) (par : Bool) (w : List Nat) :
    sigmaF2Word (normalF2FromW curA par w) = normalF2FromW curA (!par) w := by
  induction w generalizing curA par with
  | nil => unfold normalF2FromW; exact sigmaF2Word_aPow (-curA)
  | cons o os ih =>
    unfold normalF2FromW
    simp only [sigmaF2Word, List.map_append, List.map_cons, List.map_nil]
    change sigmaF2Word (aPow ((o : Int) - curA)) ++ [sigmaLit (if par then .bPos else .bNeg)] ++
           sigmaF2Word (normalF2FromW (o : Int) (!par) os) =
           aPow ((o : Int) - curA) ++ [if !par then .bPos else .bNeg] ++
           normalF2FromW (o : Int) (!(!par)) os
    rw [sigmaF2Word_aPow, ih (o : Int) (!par)]
    cases par <;> rfl

private theorem reduceF2_embedW_eq_normal (w : List Nat) (hw : IsWReduced w) :
    reduceF2 (embedW w).1 = normalF2FromW 0 false w := by
  induction w with
  | nil => rfl
  | cons o os ih =>
    have hos : IsWReduced os := by cases os with | nil => trivial | cons _ _ => exact hw.2
    have hih := ih hos
    simp only [embedW, semiMul, ite_true]
    rw [reduceF2_append_right, reduceF2_sigma, hih, sigmaF2Word_normalF2FromW]
    unfold nielsenAtom
    have h1 : (List.replicate o .aPos ++ [.bNeg] ++ List.replicate o .aNeg) ++
              normalF2FromW 0 true os =
              aPow ((o : Int) - 0) ++ [.bNeg] ++ (aPow (-(o : Int)) ++ normalF2FromW 0 true os) := by
      have ha1 : aPow ((o : Int) - 0) = List.replicate o .aPos := by unfold aPow; simp
      have ha2 : aPow (-(o : Int)) = List.replicate o .aNeg := by
        unfold aPow
        cases o with
        | zero => rfl
        | succ k =>
          rw [if_neg (by omega : ¬ (0 ≤ -((k + 1 : Nat) : Int))), show (-(-((k + 1 : Nat) : Int))).toNat = k + 1 by omega]
      rw [ha1, ha2]; simp [List.append_assoc]
    simp only [Bool.not_false]
    rw [h1]
    have htail : reduceF2 (aPow (-(o : Int)) ++ normalF2FromW 0 true os) = normalF2FromW (o : Int) true os := by
      cases os with
      | nil =>
        unfold normalF2FromW
        have h0 : aPow (-0) = [] := rfl
        rw [h0, List.append_nil]
        have := reduceF2_aPow_add (-(o : Int)) 0
        have ha0 : aPow 0 = [] := rfl
        simpa [ha0] using this
      | cons o2 os2 =>
        unfold normalF2FromW
        have hassoc_t :
            aPow (-(o : Int)) ++ (aPow ((o2 : Int) - 0) ++ [if true = true then F2Lit.bPos else F2Lit.bNeg] ++ normalF2FromW (o2 : Int) (!true) os2) =
            (aPow (-(o : Int)) ++ aPow ((o2 : Int) - 0)) ++ ([F2Lit.bPos] ++ normalF2FromW (o2 : Int) false os2) := by
          simp [List.append_assoc]
        rw [hassoc_t, reduceF2_append_left, reduceF2_aPow_add, show -(o : Int) + ((o2 : Int) - 0) = (o2 : Int) - (o : Int) by omega]
        have hred := (normalF2FromW_is_reduced (o : Int) true (o2 :: os2) hos (fun a b hab => by
          cases hab; have := hw.1; omega)).1
        simpa [normalF2FromW, List.append_assoc] using hred
    rw [reduceF2_append_right (aPow ((o : Int) - 0) ++ [F2Lit.bNeg]) (aPow (-(o : Int)) ++ normalF2FromW 0 true os), htail]
    have hred_os := normalF2FromW_is_reduced (o : Int) true os hos (fun a b hab => by
      subst hab; have := hw.1; omega)
    have hni : ∀ h r, normalF2FromW (o : Int) true os = h :: r → invLit .bNeg ≠ h := by
      intro h r hhr
      rcases hred_os.2 h r hhr with (rfl | rfl) | ⟨_, hf⟩
      · decide
      · decide
      · exact False.elim hf
    have hfin := reduceF2_aPow_cons_b ((o : Int) - 0) .bNeg (Or.inr rfl) (normalF2FromW (o : Int) true os) hred_os.1 hni
    simpa [normalF2FromW, List.append_assoc] using hfin

/-- **Exact Faithful Embedding `W = *_o C_2 ↪ F_2 ⋊_{σ_{F_2}} C_2` (ZERO `Classical.choice`!)**. -/
theorem theorem_W_embeds_faithfully_F2Semi (u v : List Nat) :
    (ReflEq u v ↔ SemiEq (embedW u) (embedW v)) ∧
    (u.length % 2 = 1 → v.length % 2 = 1 →
      (ReflEq u v ↔ F2Eq ((embedW u).1 ++ invF2Word (embedW v).1) [])) := by
  have hu := embedW_respects_reduceW u
  have hv := embedW_respects_reduceW v
  have hiff : ReflEq u v ↔ SemiEq (embedW u) (embedW v) := by
    constructor
    · intro h; unfold ReflEq at h
      exact ⟨hu.1.trans (by rw [h]; exact hv.1.symm), hu.2.trans (by rw [h]; exact hv.2.symm)⟩
    · rintro ⟨hf, _⟩
      have hf' : F2Eq (embedW (reduceW u)).1 (embedW (reduceW v)).1 := hu.1.symm.trans (hf.trans hv.1)
      unfold F2Eq at hf'
      rw [reduceF2_embedW_eq_normal (reduceW u) (reduceW_isReduced u),
          reduceF2_embedW_eq_normal (reduceW v) (reduceW_isReduced v)] at hf'
      have hdec := congrArg (decodeBPosGo 0 false) hf'
      rw [decodeBPosGo_normalF2FromW, decodeBPosGo_normalF2FromW] at hdec
      exact hdec
  refine ⟨hiff, ?_⟩
  intro hu1 hv1
  rw [hiff, ← f2Eq_iff_mul_inv_nil]
  unfold SemiEq
  have hp1 : (embedW u).2 = true := by rw [embedW_parity, hu1]; rfl
  have hp2 : (embedW v).2 = true := by rw [embedW_parity, hv1]; rfl
  rw [hp1, hp2]; simp

private theorem evalF2SLP_append_left (S ext : F2SLPStore) (hS : WFF2SLP S) :
    ∀ i : Nat, i < S.length → evalF2SLP (S ++ ext) i = evalF2SLP S i := by
  intro i
  induction i using nat_strong_ind with
  | step i ih =>
    intro hi
    have hwf := hS i hi
    rw [evalF2SLP, evalF2SLP, list_getD_append_left_eq S ext i (.lit .aPos) hi]
    cases hg : S.getD i (.lit .aPos) with
    | lit x => rfl
    | cat u v =>
      rw [hg] at hwf; simp only [hwf.1, hwf.2, dite_true]
      rw [ih u hwf.1 (Nat.lt_trans hwf.1 hi), ih v hwf.2 (Nat.lt_trans hwf.2 hi)]
    | sigma u =>
      rw [hg] at hwf; simp only [hwf, dite_true]
      rw [ih u hwf (Nat.lt_trans hwf hi)]

def appendCommConjF2SLP (S : F2SLPStore) (hId lId : Nat) : F2SLPStore × Nat :=
  let n := S.length
  (S ++ [.sigma lId, .cat hId n, .cat (n + 1) hId], n + 2)

theorem appendCommConjF2SLP_spec (S : F2SLPStore) (hS : WFF2SLP S) (hId lId : Nat)
    (hh : hId < S.length) (hl : lId < S.length)
    (wh wl : List Nat) (hwh : F2Eq (evalF2SLP S hId) (embedW wh).1)
    (hwl : F2Eq (evalF2SLP S lId) (embedW wl).1)
    (hph : wh.length % 2 = 1) (hpl : wl.length % 2 = 1) :
    let res := appendCommConjF2SLP S hId lId
    WFF2SLP res.1 ∧
    res.1.length = S.length + 3 ∧
    res.2 < res.1.length ∧
    (∀ j : Nat, j < S.length → evalF2SLP res.1 j = evalF2SLP S j) ∧
    F2Eq (evalF2SLP res.1 res.2) (embedW (reflConj wh wl)).1 := by
  let ext : F2SLPStore := [.sigma lId, .cat hId S.length, .cat (S.length + 1) hId]
  have hlen : (S ++ ext).length = S.length + 3 := by simp [ext]
  have hgetK : ∀ k, (S ++ ext).getD (S.length + k) (.lit .aPos) = ext.getD k (.lit .aPos) := by
    intro k; simp [List.getD, List.getElem?_append_right (Nat.le_add_right S.length k)]
  have hwf_new : WFF2SLP (S ++ ext) := by
    intro i hi
    by_cases hlt : i < S.length
    · rw [list_getD_append_left_eq S ext i _ hlt]; exact hS i hlt
    · have hi3 : i = S.length ∨ i = S.length + 1 ∨ i = S.length + 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · have h0 := hgetK 0; simp only [Nat.add_zero] at h0; rw [h0]; simpa [ext] using hl
      · rw [hgetK 1]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact ⟨by omega, by omega⟩
      · rw [hgetK 2]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact ⟨by omega, by omega⟩
  have hpres := evalF2SLP_append_left S ext hS
  have he0 : evalF2SLP (S ++ ext) S.length = sigmaF2Word (evalF2SLP S lId) := by
    rw [evalF2SLP]; have h0 := hgetK 0; simp only [Nat.add_zero] at h0; rw [h0]; simp [ext, hl, hpres lId hl]
  have he1 : evalF2SLP (S ++ ext) (S.length + 1) = evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) := by
    rw [evalF2SLP, hgetK 1]
    have hh1 : hId < S.length + 1 := by omega
    simp [ext, hh1, hpres hId hh, he0]
  have he2 : evalF2SLP (S ++ ext) (S.length + 2) =
             evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) ++ evalF2SLP S hId := by
    rw [evalF2SLP, hgetK 2]
    have hh2 : hId < S.length + 2 := by omega
    simp [ext, hh2, hpres hId hh, he1]
  refine ⟨hwf_new, hlen, by simp only [appendCommConjF2SLP, List.length_append, List.length_cons, List.length_nil]; omega, hpres, ?_⟩
  change F2Eq (evalF2SLP (S ++ ext) (S.length + 2)) (embedW (wh ++ wl ++ wh)).1
  rw [he2]
  have hhom1 := embedW_hom_append (wh ++ wl) wh
  have hhom2 := embedW_hom_append wh wl
  have hparH : (embedW wh).2 = true := by rw [embedW_parity, hph]; rfl
  have hparL : (embedW wl).2 = true := by rw [embedW_parity, hpl]; rfl
  have hparHL : (embedW (wh ++ wl)).2 = false := by rw [hhom2.2]; simp [semiMul, hparH, hparL]
  have htarget : F2Eq (embedW (wh ++ wl ++ wh)).1
                      ((embedW wh).1 ++ sigmaF2Word (embedW wl).1 ++ (embedW wh).1) := by
    unfold F2Eq at *
    have h1 := hhom1.1
    simp only [semiMul, hparHL, Bool.false_eq_true, ite_false] at h1
    rw [h1, reduceF2_append_left, hhom2.1]
    simp only [semiMul, hparH, ite_true]
    rw [← reduceF2_append_left]
  apply Eq.trans _ htarget.symm
  unfold F2Eq at hwh hwl
  have hmid : reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId)) =
              reduceF2 ((embedW wh).1 ++ sigmaF2Word (embedW wl).1) := by
    calc reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId))
        = reduceF2 (reduceF2 (evalF2SLP S hId) ++ sigmaF2Word (evalF2SLP S lId)) := reduceF2_append_left _ _
      _ = reduceF2 (reduceF2 (embedW wh).1 ++ sigmaF2Word (evalF2SLP S lId)) := by rw [hwh]
      _ = reduceF2 ((embedW wh).1 ++ sigmaF2Word (evalF2SLP S lId)) := (reduceF2_append_left _ _).symm
      _ = reduceF2 ((embedW wh).1 ++ reduceF2 (sigmaF2Word (evalF2SLP S lId))) := reduceF2_append_right _ _
      _ = reduceF2 ((embedW wh).1 ++ sigmaF2Word (reduceF2 (evalF2SLP S lId))) := by rw [reduceF2_sigma]
      _ = reduceF2 ((embedW wh).1 ++ sigmaF2Word (reduceF2 (embedW wl).1)) := by rw [hwl]
      _ = reduceF2 ((embedW wh).1 ++ reduceF2 (sigmaF2Word (embedW wl).1)) := by rw [← reduceF2_sigma]
      _ = reduceF2 ((embedW wh).1 ++ sigmaF2Word (embedW wl).1) := (reduceF2_append_right _ _).symm
  calc reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) ++ evalF2SLP S hId)
      = reduceF2 (reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId)) ++ evalF2SLP S hId) :=
          reduceF2_append_left _ _
    _ = reduceF2 (reduceF2 ((embedW wh).1 ++ sigmaF2Word (embedW wl).1) ++ evalF2SLP S hId) := by rw [hmid]
    _ = reduceF2 (((embedW wh).1 ++ sigmaF2Word (embedW wl).1) ++ evalF2SLP S hId) :=
          (reduceF2_append_left _ _).symm
    _ = reduceF2 (((embedW wh).1 ++ sigmaF2Word (embedW wl).1) ++ reduceF2 (evalF2SLP S hId)) :=
          reduceF2_append_right _ _
    _ = reduceF2 (((embedW wh).1 ++ sigmaF2Word (embedW wl).1) ++ reduceF2 (embedW wh).1) := by rw [hwh]
    _ = reduceF2 ((embedW wh).1 ++ sigmaF2Word (embedW wl).1 ++ (embedW wh).1) :=
          (reduceF2_append_right _ _).symm


/-! ============================================================================
    SECTION 4: Concrete S8S10 Operational `OpNet` Machine, Constructive `PosRat` /
               `PosHomeo` / `WireSem`, & Universal All-Schedule `a_inf = 0`
               Conservation Law (100% ZERO `Classical.choice`!)
    ============================================================================ -/

/-! ### Part 4.1: Constructive `PosRat`, `PosHomeo`, & `WireSem` (ZERO `Classical.choice`) -/

structure QPos where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl
theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm

theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) :
    QPos.equiv a c := by
  unfold QPos.equiv at *
  have hm : (a.num * b.den) * c.den = (b.num * a.den) * c.den := congrArg (· * c.den) h1
  have h1' : (a.num * c.den) * b.den = (b.num * c.den) * a.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := hm
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  rw [h2] at h1'
  have h2' : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (c.num * b.den) * a.den := h1'
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right b.hden h2'

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩

def PosRat : Type := Quotient QPos.setoid

def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat :=
  Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩

def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.three : PosRat := PosRat.mkQ 3 1 (by decide) (by decide)
def PosRat.four : PosRat := PosRat.mkQ 4 1 (by decide) (by decide)
def PosRat.five : PosRat := PosRat.mkQ 5 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.quarter : PosRat := PosRat.mkQ 1 4 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mkQ 3 4 (by decide) (by decide)
def PosRat.sevenEighths : PosRat := PosRat.mkQ 7 8 (by decide) (by decide)
def PosRat.fifteenSixteenths : PosRat := PosRat.mkQ 15 16 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mkQ 3 2 (by decide) (by decide)
def PosRat.sevenQuarters : PosRat := PosRat.mkQ 7 4 (by decide) (by decide)
def PosRat.nineHalves : PosRat := PosRat.mkQ 9 2 (by decide) (by decide)

def QPos.addNat (k : Nat) (a : QPos) : QPos :=
  ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩

private theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]

def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, Nat.mul_pos (by decide) a.hden⟩

private theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := by rw [Nat.mul_left_comm]
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := by rw [Nat.mul_left_comm]

def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_equiv h))

def QPos.double (a : QPos) : QPos :=
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.hnum, a.hden⟩

private theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := Nat.mul_assoc _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = 2 * b.num * a.den := (Nat.mul_assoc _ _ _).symm

def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_equiv h))

def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else a

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))

private theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h
  unfold QPos.subOne
  have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor
    · intro ha
      have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden
      rw [h] at h1
      have h2 : b.den * a.den < b.num * a.den := by rw [Nat.mul_comm b.den a.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
  by_cases ha : a.den < a.num
  · have hb : b.den < b.num := hiff.mp ha
    rw [dif_pos ha, dif_pos hb]
    unfold QPos.equiv
    have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    have hcomm : a.den * b.den = b.den * a.den := Nat.mul_comm _ _
    have hsum : (a.num - a.den) * b.den + a.den * b.den = (b.num - b.den) * a.den + a.den * b.den := by
      rw [hmul1, h, ← hmul2, hcomm]
    exact Nat.add_right_cancel hsum
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    rw [dif_neg ha, dif_neg hb]
    exact h

def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a))
    (fun _ _ h => Quotient.sound (QPos.subOne_equiv h))

def PosRat.subNat : Nat → PosRat → PosRat
  | 0, r => r
  | k + 1, r => PosRat.subNat k (PosRat.subOne r)

def PosRat.shiftInt (z : Int) (r : PosRat) : PosRat :=
  if 0 ≤ z then PosRat.addNat z.toNat r else PosRat.subNat (-z).toNat r

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)

private theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos}
    (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.leBool a1 b1 = QPos.leBool a2 b2 := by
  unfold QPos.equiv at ha hb
  unfold QPos.leBool
  have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
    have hpos1 : 0 < a2.den * b2.den := Nat.mul_pos a2.hden b2.hden
    have hpos2 : 0 < a1.den * b1.den := Nat.mul_pos a1.hden b1.hden
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm b1.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm a2.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm a1.den a2.den, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc, Nat.mul_comm b1.den a1.den]
    constructor
    · intro h1
      have h2 := Nat.mul_le_mul_right (a2.den * b2.den) h1
      rw [hL, hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos2
    · intro h1
      have h2 := Nat.mul_le_mul_right (a1.den * b1.den) h1
      rw [← hL, ← hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos1
  by_cases h1 : a1.num * b1.den ≤ b1.num * a1.den
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 : ¬ a2.num * b2.den ≤ b2.num * a2.den := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]

def PosRat.leBool (x y : PosRat) : Bool :=
  Quotient.liftOn₂ x y QPos.leBool (fun _ _ _ _ ha hb => QPos.leBool_equiv ha hb)

def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false

instance : LE PosRat := ⟨PosRat.le⟩
instance : LT PosRat := ⟨PosRat.lt⟩
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))

theorem PosRat.le_refl (x : PosRat) : x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ a.num * a.den) = true; simp

theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * a.den ≤ a.num * b.den) = true at h2
  rw [decide_eq_true_iff] at h1 h2
  exact Quotient.sound (show a.num * b.den = b.num * a.den by omega)

instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))

theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * c.den ≤ c.num * b.den) = true at h2
  change decide (a.num * c.den ≤ c.num * a.den) = true
  rw [decide_eq_true_iff] at h1 h2 ⊢
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  have heq1 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := Nat.mul_right_comm _ _ _
  have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  rw [heq1, heq2] at hm1; rw [heq3] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]
  by_cases h : a.num * b.den ≤ b.num * a.den
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]; intro hyx; exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := by
  rw [PosRat.lt_iff_not_le]; exact fun h => h (PosRat.le_refl x)

theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (0 * a.den + a.num) * a.den = a.num * a.den; simp

theorem PosRat.addNat_add (j k : Nat) (r : PosRat) :
    PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (j * a.den + (k * a.den + a.num)) * a.den = ((j + k) * a.den + a.num) * a.den
  rw [Nat.add_mul j k a.den, Nat.add_assoc]

theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  have hlt : a.den < 1 * a.den + a.num := by have := a.hnum; omega
  change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a
  unfold QPos.equiv QPos.subOne QPos.addNat
  simp only [hlt, ↓reduceDIte]
  have hsub : 1 * a.den + a.num - a.den = a.num := by omega
  rw [hsub]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound
  change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne
  simp only [hlt, ↓reduceDIte]
  have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  rw [hadd]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
  rw [decide_eq_false_iff_not]; have := a.hnum; omega

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; exact Nat.add_le_add_iff_left

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]
  constructor
  · exact fun h => Nat.le_of_mul_le_mul_left h (by decide)
  · exact Nat.mul_le_mul_left 2

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.le_double (x : PosRat) : x ≤ PosRat.double x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ 2 * a.num * a.den) = true
  rw [decide_eq_true_iff]; rw [Nat.mul_assoc]; omega

theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ (k * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff, Nat.add_mul]; omega

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by
  change decide (2 * 1 ≤ 1 * 1) = false; decide

theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
  exact PosRat.lt_iff_not_le.mp h

/-- Constructive order-preserving homeomorphism of positive rationals (Thompson's `F` semantics). -/
structure PosHomeo where
  fwd : PosRat → PosRat
  bwd : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hfy : y ≤ x := by simpa [f.fwd_bwd] using f.mono hge
    have heq : x = y := PosRat.le_antisymm h hfy
    rw [heq]; exact PosRat.le_refl _

theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩

theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

def PosHomeo.id : PosHomeo where
  fwd x := x
  bwd x := x
  fwd_bwd _ := rfl
  bwd_fwd _ := rfl
  mono h := h

def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd
  mono h := f.bwd_mono h

def PosHomeo.comp (f g : PosHomeo) : PosHomeo where
  fwd x := g.fwd (f.fwd x)
  bwd x := f.bwd (g.bwd x)
  fwd_bwd x := by rw [f.fwd_bwd, g.fwd_bwd]
  bwd_fwd x := by rw [g.bwd_fwd, f.bwd_fwd]
  mono h := g.mono (f.mono h)

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hhalf : PosRat.half t ≤ PosRat.one := by
        rw [← PosRat.double_le_two_iff, PosRat.double_half]; exact ht
      simp only [ht, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht
      have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
      have h1sub : PosRat.one < PosRat.subOne t := by
        rw [PosRat.lt_iff_not_le]; intro hle
        have hadd := (PosRat.addNat_le_addNat 1).mpr hle
        rw [PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one] at hadd
        exact ht hadd
      have hnot : ¬ (PosRat.subOne t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp h1sub
      simp only [ht, ↓reduceIte, hnot, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · have hd2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht
      simp only [ht, ↓reduceIte, hd2, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have h2a : PosRat.two < PosRat.addNat 1 t := PosRat.two_lt_addNat_one_of_one_lt h1t
      have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2a
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]
        have h2a : PosRat.double a ≤ PosRat.two := PosRat.double_le_two_iff.mpr ha
        have h2b : PosRat.two ≤ PosRat.addNat 1 b :=
          PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb))
        exact PosRat.le_trans h2a h2b
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      have h1a : PosRat.one < a := PosRat.lt_iff_not_le.mpr ha
      have h1b : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb
      have hsub : PosRat.subOne a ≤ PosRat.subOne b := (PosRat.subOne_le_subOne h1a h1b).mpr hab
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono hsub)

def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

def posHomeoTopSign (w : PosHomeo) : Bool := decide (PosRat.one < w.fwd PosRat.one)

def posHomeoSignAtOne (w : PosHomeo) : Int :=
  if PosRat.one < w.fwd PosRat.one then 1
  else if w.fwd PosRat.one < PosRat.one then -1
  else 0

theorem genx_ge_id (t : PosRat) : t ≤ genx.fwd t := by
  change t ≤ if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  by_cases h : t ≤ PosRat.one
  · rw [if_pos h]; exact PosRat.le_double t
  · rw [if_neg h]; exact PosRat.le_addNat 1 t

theorem genX_le_id (t : PosRat) : genX.fwd t ≤ t := by
  have h := genx_ge_id (genX.fwd t)
  change genX.fwd t ≤ genx.fwd (genx.bwd t) at h
  rwa [genx.fwd_bwd] at h

/-- Exact wire semantics pairing a `PosHomeo` with its asymptotic shift at infinity `aInf : Int`. -/
structure WireSem where
  h    : PosHomeo
  aInf : Int

def WireSem.id : WireSem := ⟨PosHomeo.id, 0⟩
def WireSem.inv (w : WireSem) : WireSem := ⟨w.h.inv, -w.aInf⟩
def WireSem.comp (u v : WireSem) : WireSem := ⟨PosHomeo.comp u.h v.h, u.aInf + v.aInf⟩
def WireSem.genx : WireSem := ⟨S8S10.RLEStackTopSignAndS4bHunt.genx, 1⟩
def WireSem.genX : WireSem := ⟨S8S10.RLEStackTopSignAndS4bHunt.genX, -1⟩
def WireSem.lift (w : WireSem) : WireSem := ⟨liftHomeo w.h, w.aInf⟩
def WireSem.betaFreeBridge (w : WireSem) : WireSem := ⟨S8S10.RLEStackTopSignAndS4bHunt.betaFreeBridge w.h, w.aInf - 1⟩
def WireSem.nativeBetaBridge (w : WireSem) : WireSem := ⟨S8S10.RLEStackTopSignAndS4bHunt.nativeBetaBridge w.h, w.aInf - 1⟩
def WireSem.dupLamFan (wb w : WireSem) : WireSem := ⟨S8S10.RLEStackTopSignAndS4bHunt.dupLamFan wb.h w.h, wb.aInf - w.aInf + 1⟩

def iterateWireSem (w : WireSem) : Nat → WireSem
  | 0 => WireSem.id
  | k + 1 => WireSem.comp (iterateWireSem w k) w

theorem iterateWireSem_aInf (w : WireSem) (k : Nat) :
    (iterateWireSem w k).aInf = (k : Int) * w.aInf := by
  induction k with
  | zero => simp [iterateWireSem, WireSem.id]
  | succ m ih =>
    simp only [iterateWireSem, WireSem.comp, ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-! ### Part 4.2: Concrete S8S10 `OpNet` Architecture & All 9 Core Transitions -/

inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.size : UTLC → Nat
  | .var _ => 1
  | .lam b => b.size + 1
  | .app f a => f.size + a.size + 1

def UTLC.ClosedAt (k : Nat) : UTLC → Prop
  | .var i => i < k
  | .lam b => b.ClosedAt (k + 1)
  | .app f a => f.ClosedAt k ∧ a.ClosedAt k

structure ClosedTerm where
  term   : UTLC
  closed : term.ClosedAt 0

inductive PosTag where
  | lam | lapp | nfrcPos | eraPos | dupPos
  deriving DecidableEq, Repr

inductive NegTag where
  | app | frc | nfrcNeg | eraNeg | dupNeg
  deriving DecidableEq, Repr

inductive NodeTag where
  | posTag (t : PosTag)
  | negTag (t : NegTag)
  deriving DecidableEq, Repr

def isFanTag (tg : NodeTag) : Prop :=
  tg = .posTag .dupPos ∨ tg = .negTag .dupNeg

inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

/-- Concrete S8S10 operational `OpNet` node carrying `id`, `tag`, `origin`, and `fanWire`. -/
structure OpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  fanWire : WireSem

def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.h.fwd PosRat.one

structure OpWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : WireSem

structure OpNet where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

/-- Exact query homeomorphism `g = wa ; w_edge ; wb⁻¹` at a live `(dupPos, dupNeg)` redex. -/
def pnQueryWire (u v : OpNode) (em : OpWire) : WireSem :=
  WireSem.comp (WireSem.comp u.fanWire em.weight) v.fanWire.inv

theorem theorem_pn_query_homeo_iff (u v : OpNode) (em : OpWire) :
    let g := pnQueryWire u v em
    (em.weight.h.fwd u.fanPt = v.fanPt ↔ g.h.fwd PosRat.one = PosRat.one) ∧
    (v.fanPt < em.weight.h.fwd u.fanPt ↔ PosRat.one < g.h.fwd PosRat.one) ∧
    (em.weight.h.fwd u.fanPt < v.fanPt ↔ g.h.fwd PosRat.one < PosRat.one) := by
  dsimp only [pnQueryWire, OpNode.fanPt, WireSem.comp, WireSem.inv, PosHomeo.comp, PosHomeo.inv]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; rw [h, v.fanWire.h.bwd_fwd]
    · intro h; have h1 := congrArg v.fanWire.h.fwd h; rwa [v.fanWire.h.fwd_bwd] at h1
  · constructor
    · intro h
      have h0 : v.fanWire.h.fwd PosRat.one <
                v.fanWire.h.fwd (v.fanWire.h.bwd (em.weight.h.fwd (u.fanWire.h.fwd PosRat.one))) := by
        rw [v.fanWire.h.fwd_bwd]; exact h
      exact (v.fanWire.h.fwd_lt_iff).mp h0
    · intro h
      have h1 := (v.fanWire.h.fwd_lt_iff).mpr h
      rwa [v.fanWire.h.fwd_bwd] at h1
  · constructor
    · intro h
      have h0 : v.fanWire.h.fwd (v.fanWire.h.bwd (em.weight.h.fwd (u.fanWire.h.fwd PosRat.one))) <
                v.fanWire.h.fwd PosRat.one := by
        rw [v.fanWire.h.fwd_bwd]; exact h
      exact (v.fanWire.h.fwd_lt_iff).mp h0
    · intro h
      have h1 := (v.fanWire.h.fwd_lt_iff).mpr h
      rwa [v.fanWire.h.fwd_bwd] at h1

/-- Concrete UTLC → `OpNet` compiler (`compileOpRec`, `wireVarUsesOp`, `translateOpNet`). -/
inductive OpPlug where
  | port (ep : PortEndpoint) (w : WireSem)
  | var  (dbIdx : Nat)

structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, orig, WireSem.id⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : WireSem) :
    OpCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesOp (X : WireSem) (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) WireSem.id
  | [(ep, k)] =>
    st.addWire srcEp ep (iterateWireSem X.inv k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) WireSem.id
    let st3 := st2.addWire (.node dupId .p1) ep1 (iterateWireSem X.inv k1)
    wireVarUsesOp X (.node dupId .p2) rest st3

def compileOpRec (X : WireSem) (t : UTLC) (st : OpCompileState) :
    OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec X body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep w => (bodyEnv, st2.addWire ep (.node lid .p2) w)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesOp X (.node lid .p1) boundUses st3
    (.port (.node lid .p0) WireSem.id, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileOpRec X fn st1
    let (argPlug, argEnv, st3) := compileOpRec X arg st2
    let (env1, st4) := match fnPlug with
      | .port ep w => (fnEnv, st3.addWire ep (.node aid .p0) w)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep w => (argEnv, st4.addWire ep (.node aid .p1) w)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) WireSem.id, env1 ++ env2, st5)

def translateOpNet (X : WireSem) (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let res := compileOpRec X ct.term st0
  let stFinal := match res.1 with
    | .port ep w => res.2.2.addWire ep .root w
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

inductive PNKind where | ann | comm deriving DecidableEq, Repr

def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep

def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, WireSem.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4Op (ws : List OpWire) : List OpWire :=
  contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))

/-- Concrete operational `OpNet` stage-1 transition covering ALL 9 core S8S10 rules. -/
def stepOpStage1 (bridgeOf : Nat → WireSem → WireSem) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, WireSem.id⟩ :: ⟨e2, .posTag .eraPos, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, WireSem.id⟩ :: ⟨.node e2 .p0, .sock 3, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, WireSem.id⟩ :: ⟨e2, .posTag .eraPos, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, WireSem.id⟩ :: ⟨.node e2 .p0, .sock 3, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, WireSem.id⟩ :: ⟨e2, .negTag .eraNeg, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, WireSem.id⟩ :: ⟨.sock 1, .node e2 .p0, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, WireSem.id⟩ :: ⟨e2, .negTag .eraNeg, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, WireSem.id⟩ :: ⟨.sock 1, .node e2 .p0, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := bridgeOf net.eventClock w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.h.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := WireSem.comp v.fanWire w.inv
        let wP := WireSem.comp u.fanWire w
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, wP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, WireSem.id⟩ :: ⟨.sock 1, .node cn1 .p0, WireSem.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, WireSem.id⟩ :: ⟨.node cp1 .p0, .sock 3, WireSem.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := WireSem.comp u.fanWire w
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, WireSem.id⟩ :: ⟨a1, .negTag .app, 0, WireSem.id⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, WireSem.id⟩ :: ⟨.node fP .p0, .sock 3, WireSem.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, WireSem.id⟩ :: ⟨.node fN .p2, .node a1 .p1, WireSem.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, WireSem.id⟩ :: ⟨.node a1 .p2, .node fP .p2, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := WireSem.dupLamFan v.fanWire w
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, WireSem.id⟩ :: ⟨l1, .posTag .lam, 0, WireSem.id⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, WireSem.id⟩ :: ⟨.sock 1, .node fN .p0, WireSem.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, WireSem.id⟩ :: ⟨.node l1 .p1, .node fP .p2, WireSem.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, WireSem.id⟩ :: ⟨.node fN .p2, .node l1 .p2, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNet (bridgeOf : Nat → WireSem → WireSem) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1 bridgeOf net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)

def runOpSched (bridgeOf : Nat → WireSem → WireSem) :
    OpNet → List (Nat × Nat) → OpNet × List (Option PNKind)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, pn) := stepOpNet bridgeOf net uid vid
    let (netF, pns) := runOpSched bridgeOf net1 rest
    (netF, pn :: pns)

/-! ### Part 4.3: BRAND-NEW Universal All-Schedule `a_inf = 0` Conservation Law (ZERO `Classical.choice`!) -/

structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires,
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId)

/-- Universal Asymptotic-at-`∞` 1-Cocycle (`AInfCocycle`): preserved unconditionally by EVERY
    closed UTLC compilation and ALL 9 core `OpNet` transitions (even WITH arbitrary `COMM`!). -/
structure AInfCocycle (net : OpNet) where
  phi        : PortEndpoint → Int
  origBase   : Nat → Int
  wireLaw    : ∀ e ∈ net.wires, phi e.src + e.weight.aInf = phi e.dst
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) + 1 ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0) + 1
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPortLaw : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanAInfLaw : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 nd.fanWire.aInf = phi (.node nd.id .p0) - origBase nd.origin

def HasAInfCocycle (net : OpNet) : Prop := Nonempty (AInfCocycle net)

private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false =>
      rw [hpx] at h
      obtain ⟨hmem, hpa⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hpa⟩

private theorem contractOneSocketOp_wireLaw (sid : Nat) (ws : List OpWire) (phi : PortEndpoint → Int)
    (hws : ∀ e ∈ ws, phi e.src + e.weight.aInf = phi e.dst) :
    ∀ e ∈ contractOneSocketOp sid ws, phi e.src + e.weight.aInf = phi e.dst := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc
          obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout
          have h1d : e1.dst = PortEndpoint.sock sid := beq_iff_eq.mp h1b
          have h2s : e2.src = PortEndpoint.sock sid := beq_iff_eq.mp h2b
          have hw1 := hws e1 h1m; have hw2 := hws e2 h2m
          rw [h1d] at hw1; rw [h2s] at hw2
          change phi e1.src + (e1.weight.aInf + e2.weight.aInf) = phi e2.dst
          omega
        · exact hws e (List.mem_filter.mp hrest).1

private theorem contractOneSocketOp_epProp (sid : Nat) (ws : List OpWire) (P : PortEndpoint → Prop)
    (hws : ∀ e ∈ ws, P e.src ∧ P e.dst) :
    ∀ e ∈ contractOneSocketOp sid ws, P e.src ∧ P e.dst := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(hws e1 (mem_of_find?_eq_some hinc).1).1, (hws e2 (mem_of_find?_eq_some hout).1).2⟩
        · exact hws e (List.mem_filter.mp hrest).1

private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) :
    ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none =>
    intro e he; have hf := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none =>
      intro e he; have hf := (List.mem_filter.mp he).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop
          exact hloop
        · have hf := (List.mem_filter.mp hrest).2
          simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf

private theorem contractSockets4Op_noSock (ws : List OpWire)
    (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) :
    ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  unfold contractSockets4Op
  intro e he k
  by_cases h3 : k = 3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · by_cases h2 : k = 2
    · subst h2
      exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 2)
        (contractOneSocketOp_no_sid 2 _) e he
    · by_cases h1 : k = 1
      · subst h1
        exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 1)
          (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock 1)
            (contractOneSocketOp_no_sid 1 _)) e he
      · by_cases h0 : k = 0
        · subst h0
          exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 0)
            (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock 0)
              (contractOneSocketOp_epProp 1 _ (fun ep => ep ≠ .sock 0)
                (contractOneSocketOp_no_sid 0 _))) e he
        · have hk4 : 4 ≤ k := by omega
          exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock k)
            (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock k)
              (contractOneSocketOp_epProp 1 _ (fun ep => ep ≠ .sock k)
                (contractOneSocketOp_epProp 0 _ (fun ep => ep ≠ .sock k)
                  (fun w hw => hge4 w hw k hk4)))) e he

private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat)
    (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) :
    ∀ e ∈ contractSockets4Op ws,
      (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) := by
  unfold contractSockets4Op
  exact contractOneSocketOp_epProp 3 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
    (contractOneSocketOp_epProp 2 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
      (contractOneSocketOp_epProp 1 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
        (contractOneSocketOp_epProp 0 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound) hws)))

private theorem contractSockets4Op_wireLaw (ws : List OpWire) (phi : PortEndpoint → Int)
    (hws : ∀ e ∈ ws, phi e.src + e.weight.aInf = phi e.dst) :
    ∀ e ∈ contractSockets4Op ws, phi e.src + e.weight.aInf = phi e.dst := by
  unfold contractSockets4Op
  exact contractOneSocketOp_wireLaw 3 _ phi
    (contractOneSocketOp_wireLaw 2 _ phi
      (contractOneSocketOp_wireLaw 1 _ phi
        (contractOneSocketOp_wireLaw 0 _ phi hws)))

/-- Update potential `phi` on sockets `0..3` and up to 4 freshly allocated nodes `base .. base+3`. -/
def updateCocyclePhi (phi : PortEndpoint → Int) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Int) : PortEndpoint → Int
  | .sock 0 => phi (.node uid .p1)
  | .sock 1 => phi (.node uid .p2)
  | .sock 2 => phi (.node vid .p1)
  | .sock 3 => phi (.node vid .p2)
  | .node id sl =>
    if id = base then v0 sl
    else if id = base + 1 then v1 sl
    else if id = base + 2 then v2 sl
    else if id = base + 3 then v3 sl
    else phi (.node id sl)
  | ep => phi ep

private theorem updateCocyclePhi_old_node (phi : PortEndpoint → Int) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Int) {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateCocyclePhi phi uid vid base v0 v1 v2 v3 (.node id sl) = phi (.node id sl) := by
  unfold updateCocyclePhi
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem updateCocyclePhi_detachAux4 (phi : PortEndpoint → Int) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Int) (ep : PortEndpoint)
    (hnoSock : ∀ k : Nat, ep ≠ .sock k)
    (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateCocyclePhi phi uid vid base v0 v1 v2 v3 (detachAux4 uid vid ep) = phi ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0]; have heq := beq_iff_eq.mp h0; rw [heq]; rfl
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1]; have heq := beq_iff_eq.mp h1; rw [heq]; rfl
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2]; have heq := beq_iff_eq.mp h2; rw [heq]; rfl
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3]; have heq := beq_iff_eq.mp h3; rw [heq]; rfl
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | sock sid => exact False.elim (hnoSock sid rfl)
          | node id sl => exact updateCocyclePhi_old_node phi uid vid base v0 v1 v2 v3 (hlt id sl rfl) sl

private theorem baseWires_fresh_and_law (net : OpNet) (hW : OpNetFreshWF net) (C : AInfCocycle net)
    (uid vid : Nat) (v0 v1 v2 v3 : PortSlot → Int) (extra : Nat) :
    let phi' := updateCocyclePhi C.phi uid vid net.nextId v0 v1 v2 v3
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    (∀ e ∈ bw, phi' e.src + e.weight.aInf = phi' e.dst) ∧
    (∀ e ∈ bw, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ e ∈ bw, (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧
               (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0
    have hlt := hW.wireLt e0 he0
    dsimp only
    rw [updateCocyclePhi_detachAux4 C.phi uid vid net.nextId v0 v1 v2 v3 e0.src (fun k => (hns k).1) hlt.1,
        updateCocyclePhi_detachAux4 C.phi uid vid net.nextId v0 v1 v2 v3 e0.dst (fun k => (hns k).2) hlt.2]
    exact C.wireLaw e0 he0
  · intro e he k hk
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0 k
    have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
      intro ep hep; unfold detachAux4
      split
      · intro h; cases h; omega
      · split
        · intro h; cases h; omega
        · split
          · intro h; cases h; omega
          · split
            · intro h; cases h; omega
            · exact hep
    exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hlt := hW.wireLt e0 he0
    have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
        ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + extra := by
      intro ep hep id sl hdet; unfold detachAux4 at hdet
      split at hdet
      · cases hdet
      · split at hdet
        · cases hdet
        · split at hdet
          · cases hdet
          · split at hdet
            · cases hdet
            · have := hep id sl hdet; omega
    exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩

private theorem baseNodes_nodup_lt (net : OpNet) (hW : OpNetFreshWF net) (uid vid extra : Nat) :
    let bn := removeOpNodes uid vid net.nodes
    (∀ nd ∈ bn, nd.id < net.nextId) ∧
    (∀ nd ∈ bn, nd.id < net.nextId + extra) ∧
    (∀ u ∈ bn, ∀ v ∈ bn, u.id = v.id → u = v) := by
  dsimp only
  refine ⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
          fun nd h => by have := hW.idLt nd (List.mem_filter.mp h).1; omega,
          fun u hu v hv heq => hW.nodup u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 heq⟩

/-- **Headline Theorem 4.1 (`theorem_stepOpNet_freshWF_and_aInfCocycle` — ZERO `Classical.choice`!)**:
    ALL 9 core `OpNet` rules (`era`×5, `beta` with ANY bridge satisfying `(bridgeOf k w).aInf = w.aInf - 1`,
    `dup_ann`, `dup_comm`, `PA`, `LN`) + 4-socket contraction unconditionally preserve `OpNetFreshWF`
    AND `HasAInfCocycle` (even WITH arbitrary `COMM`!). -/
theorem theorem_stepOpNet_freshWF_and_aInfCocycle
    (bridgeOf : Nat → WireSem → WireSem)
    (hBridge : ∀ k w, (bridgeOf k w).aInf = w.aInf - 1)
    {net : OpNet} (hW : OpNetFreshWF net) (hC : HasAInfCocycle net) (uid vid : Nat) :
    OpNetFreshWF (stepOpNet bridgeOf net uid vid).1 ∧
    HasAInfCocycle (stepOpNet bridgeOf net uid vid).1 := by
  rcases hC with ⟨C⟩
  unfold stepOpNet stepOpStage1
  cases hfu : findOpNode net.nodes uid with
  | none =>
    dsimp only
    exact ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
            contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
           ⟨⟨C.phi, C.origBase, contractSockets4Op_wireLaw net.wires C.phi C.wireLaw,
             C.lamLaw, C.appLaw, C.fanPortLaw, C.fanAInfLaw⟩⟩⟩
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none =>
      dsimp only
      exact ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
              contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
             ⟨⟨C.phi, C.origBase, contractSockets4Op_wireLaw net.wires C.phi C.wireLaw,
               C.lamLaw, C.appLaw, C.fanPortLaw, C.fanAInfLaw⟩⟩⟩
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none =>
        dsimp only
        exact ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
                contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
               ⟨⟨C.phi, C.origBase, contractSockets4Op_wireLaw net.wires C.phi C.wireLaw,
                 C.lamLaw, C.appLaw, C.fanPortLaw, C.fanAInfLaw⟩⟩⟩
      | some em =>
        dsimp only
        obtain ⟨hu, hub⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, hvb⟩ := mem_of_find?_eq_some hfv
        obtain ⟨hem, hemb⟩ := mem_of_find?_eq_some hfm
        have huid : u.id = uid := beq_iff_eq.mp hub
        have hvid : v.id = vid := beq_iff_eq.mp hvb
        have hemb' := Bool.and_eq_true_iff.mp hemb
        have hems : em.src = .node uid .p0 := beq_iff_eq.mp hemb'.1
        have hemd : em.dst = .node vid .p0 := beq_iff_eq.mp hemb'.2
        have hemLaw : C.phi (.node uid .p0) + em.weight.aInf = C.phi (.node vid .p0) := by
          have h := C.wireLaw em hem; rwa [hems, hemd] at h
        have hfallback :
            OpNetFreshWF { net with wires := contractSockets4Op net.wires } ∧
            HasAInfCocycle { net with wires := contractSockets4Op net.wires } :=
          ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
            contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
           ⟨⟨C.phi, C.origBase, contractSockets4Op_wireLaw net.wires C.phi C.wireLaw,
             C.lamLaw, C.appLaw, C.fanPortLaw, C.fanAInfLaw⟩⟩⟩
        -- Helper to finish any rule given `phi'` matching old nodes + wire laws + node laws!
        have hold_laws : ∀ (v0 v1 v2 v3 : PortSlot → Int),
            let phi' := updateCocyclePhi C.phi uid vid net.nextId v0 v1 v2 v3
            let bn := removeOpNodes uid vid net.nodes
            (∀ nd ∈ bn, nd.tag = .posTag .lam → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) + 1 ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0) + 1) ∧
            (∀ nd ∈ bn, nd.tag = .negTag .app → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0)) ∧
            (∀ nd ∈ bn, isFanTag nd.tag → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0)) ∧
            (∀ nd ∈ bn, isFanTag nd.tag → nd.fanWire.aInf = phi' (.node nd.id .p0) - C.origBase nd.origin) := by
          intro v0 v1 v2 v3; dsimp only
          have hlt := (baseNodes_nodup_lt net hW uid vid 0).1
          refine ⟨fun nd h ht => ?_, fun nd h ht => ?_, fun nd h ht => ?_, fun nd h ht => ?_⟩
          · rw [updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.lamLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.appLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.fanPortLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateCocyclePhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.fanAInfLaw nd (List.mem_filter.mp h).1 ht
        cases hut : u.tag with
        | negTag _ => exact hfallback
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfallback
          | negTag nt =>
            cases pt with
            | lapp => exact hfallback
            | nfrcPos => exact hfallback
            | eraPos =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid z z z z 0
                have hbn := baseNodes_nodup_lt net hW uid vid 0
                have hol := hold_laws z z z z
                exact ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock _ hbw.2.1,
                        contractSockets4Op_wireLt _ _ (by simpa using hbw.2.2)⟩,
                       ⟨⟨updateCocyclePhi C.phi uid vid net.nextId z z z z, C.origBase, contractSockets4Op_wireLaw _ _ hbw.1, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩⟩
              | app =>
                dsimp only
                let v0 : PortSlot → Int := fun _ => C.phi (.node vid .p1)
                let v1 : PortSlot → Int := fun _ => C.phi (.node vid .p2)
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid v0 v1 z z 2
                have hbn := baseNodes_nodup_lt net hW uid vid 2
                have hol := hold_laws v0 v1 z z
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId v0 v1 z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · exact hbn.2.1 nd h2
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                    · exact hbn.2.2 a ha2 b hb2 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h), (fun id sl h => by cases h; dsimp only; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun id sl h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                    · exact hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, WireSem.id, v0, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · have hne : net.nextId + 1 ≠ net.nextId := by omega
                      simp only [updateCocyclePhi, WireSem.id, v1, hne, ↓reduceIte]; omega
                    · exact hbw.1 e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.2 nd h2 ht
              | dupNeg =>
                dsimp only
                let v0 : PortSlot → Int := fun _ => C.phi (.node vid .p1)
                let v1 : PortSlot → Int := fun _ => C.phi (.node vid .p2)
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid v0 v1 z z 2
                have hbn := baseNodes_nodup_lt net hW uid vid 2
                have hol := hold_laws v0 v1 z z
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId v0 v1 z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · exact hbn.2.1 nd h2
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                    · exact hbn.2.2 a ha2 b hb2 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun id sl h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun id sl h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                    · exact hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, WireSem.id, v0, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · have hne : net.nextId + 1 ≠ net.nextId := by omega
                      simp only [updateCocyclePhi, WireSem.id, v1, hne, ↓reduceIte]; omega
                    · exact hbw.1 e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.2 nd h2 ht
            | lam =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                let v0 : PortSlot → Int := fun _ => C.phi (.node uid .p1)
                let v1 : PortSlot → Int := fun _ => C.phi (.node uid .p2)
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid v0 v1 z z 2
                have hbn := baseNodes_nodup_lt net hW uid vid 2
                have hol := hold_laws v0 v1 z z
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId v0 v1 z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · exact hbn.2.1 nd h2
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                    · exact hbn.2.2 a ha2 b hb2 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun id sl h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h), (fun id sl h => by cases h; dsimp only; omega)⟩
                    · exact hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, WireSem.id, v0, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · have hne : net.nextId + 1 ≠ net.nextId := by omega
                      simp only [updateCocyclePhi, WireSem.id, v1, hne, ↓reduceIte]; omega
                    · exact hbw.1 e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.2 nd h2 ht
              | app =>
                -- `beta(lam, app)` with ANY bridge satisfying `(bridgeOf k w).aInf = w.aInf - 1`!
                dsimp only
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid z z z z 0
                have hbn := baseNodes_nodup_lt net hW uid vid 0
                have hol := hold_laws z z z z
                have hlam := C.lamLaw u hu hut; rw [huid] at hlam
                have happ := C.appLaw v hv hvt; rw [hvid] at happ
                have hB := hBridge net.eventClock em.weight
                refine ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId z z z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩⟩
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    · simpa using hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · change C.phi (.node vid .p1) + -(bridgeOf net.eventClock em.weight).aInf = C.phi (.node uid .p1)
                    omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · change C.phi (.node uid .p2) + (bridgeOf net.eventClock em.weight).aInf = C.phi (.node vid .p2)
                      omega
                    · exact hbw.1 e h2
              | dupNeg =>
                -- `LN` (`dup_lam`): `l0, l1` at `phi(u.p0)` (`.p1/.p2 = +1`), `fP, fN` at `phi(u.p0) + 1`!
                dsimp only
                let lamV : PortSlot → Int := fun sl =>
                  match sl with | .p0 => C.phi (.node uid .p0) | .p1 => C.phi (.node uid .p0) + 1 | .p2 => C.phi (.node uid .p0) + 1
                let fanV : PortSlot → Int := fun _ => C.phi (.node uid .p0) + 1
                have hbw := baseWires_fresh_and_law net hW C uid vid lamV lamV fanV fanV 4
                have hbn := baseNodes_nodup_lt net hW uid vid 4
                have hol := hold_laws lamV lamV fanV fanV
                have hlam := C.lamLaw u hu hut; rw [huid] at hlam
                have hfp := C.fanPortLaw v hv (Or.inr hvt); rw [hvid] at hfp
                have hfa := C.fanAInfLaw v hv (Or.inr hvt); rw [hvid] at hfa
                have hne10 : net.nextId + 1 ≠ net.nextId := by omega
                have hne20 : net.nextId + 2 ≠ net.nextId := by omega
                have hne21 : net.nextId + 2 ≠ net.nextId + 1 := by omega
                have hne30 : net.nextId + 3 ≠ net.nextId := by omega
                have hne31 : net.nextId + 3 ≠ net.nextId + 1 := by omega
                have hne32 : net.nextId + 3 ≠ net.nextId + 2 := by omega
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId lamV lamV fanV fanV, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · exact hbn.2.1 nd h4
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                      · rfl
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                        · rfl
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                        · exact hbn.2.2 a ha4 b hb4 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                                · exact hbw.2.2 e h8
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, lamV, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [updateCocyclePhi, lamV, hne10, ↓reduceIte]; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, fanV, WireSem.id, hne20, hne21, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, fanV, WireSem.id, hne30, hne31, hne32, ↓reduceIte]; omega
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · simp only [updateCocyclePhi, lamV, fanV, WireSem.id, hne20, hne21, ↓reduceIte]; omega
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · simp only [updateCocyclePhi, lamV, fanV, WireSem.id, hne10, hne20, hne21, ↓reduceIte]; omega
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · simp only [updateCocyclePhi, lamV, fanV, WireSem.id, hne30, hne31, hne32, ↓reduceIte]; omega
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · simp only [updateCocyclePhi, lamV, fanV, WireSem.id, hne10, hne30, hne31, hne32, ↓reduceIte]; omega
                                · exact hbw.1 e h8
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · simp only [updateCocyclePhi, lamV, ↓reduceIte]; exact ⟨trivial, trivial⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [updateCocyclePhi, lamV, hne10, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, fanV, hne20, hne21, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, fanV, hne30, hne31, hne32, ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · exact hol.2.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, fanV, WireSem.dupLamFan, hne20, hne21, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, fanV, WireSem.dupLamFan, hne30, hne31, hne32, ↓reduceIte]; omega
                        · exact hol.2.2.2 nd h4 ht
            | dupPos =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                let v0 : PortSlot → Int := fun _ => C.phi (.node uid .p1)
                let v1 : PortSlot → Int := fun _ => C.phi (.node uid .p2)
                let z : PortSlot → Int := fun _ => 0
                have hbw := baseWires_fresh_and_law net hW C uid vid v0 v1 z z 2
                have hbn := baseNodes_nodup_lt net hW uid vid 2
                have hol := hold_laws v0 v1 z z
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId v0 v1 z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · exact hbn.2.1 nd h2
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · have := hbn.1 b hb2; exact False.elim (by dsimp only at hab; omega)
                    · have := hbn.1 a ha2; exact False.elim (by dsimp only at hab; omega)
                    · exact hbn.2.2 a ha2 b hb2 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                    · exact hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, WireSem.id, v0, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · have hne : net.nextId + 1 ≠ net.nextId := by omega
                      simp only [updateCocyclePhi, WireSem.id, v1, hne, ↓reduceIte]; omega
                    · exact hbw.1 e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hol.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.1 nd h2 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hol.2.2.2 nd h2 ht
              | app =>
                -- `PA` (`dup_app`): all 4 new nodes `a0, a1, fN, fP` sit at `phi(v.p0)`!
                dsimp only
                let appV : PortSlot → Int := fun _ => C.phi (.node vid .p0)
                have hbw := baseWires_fresh_and_law net hW C uid vid appV appV appV appV 4
                have hbn := baseNodes_nodup_lt net hW uid vid 4
                have hol := hold_laws appV appV appV appV
                have hfp := C.fanPortLaw u hu (Or.inl hut); rw [huid] at hfp
                have hfa := C.fanAInfLaw u hu (Or.inl hut); rw [huid] at hfa
                have happ := C.appLaw v hv hvt; rw [hvid] at happ
                have hne10 : net.nextId + 1 ≠ net.nextId := by omega
                have hne20 : net.nextId + 2 ≠ net.nextId := by omega
                have hne21 : net.nextId + 2 ≠ net.nextId + 1 := by omega
                have hne30 : net.nextId + 3 ≠ net.nextId := by omega
                have hne31 : net.nextId + 3 ≠ net.nextId + 1 := by omega
                have hne32 : net.nextId + 3 ≠ net.nextId + 2 := by omega
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        ⟨⟨updateCocyclePhi C.phi uid vid net.nextId appV appV appV appV, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · exact hbn.2.1 nd h4
                · intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                      · rfl
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                        · rfl
                        · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                        · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                        · exact hbn.2.2 a ha4 b hb4 hab
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                                · exact hbw.2.2 e h8
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [updateCocyclePhi, appV, ↓reduceIte]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [updateCocyclePhi, appV, hne10, ↓reduceIte]; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, appV, WireSem.id, hne20, hne21, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, appV, WireSem.id, hne30, hne31, hne32, ↓reduceIte]; omega
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · simp only [updateCocyclePhi, appV, WireSem.id, hne20, hne21, ↓reduceIte]; omega
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · simp only [updateCocyclePhi, appV, WireSem.id, hne10, hne20, hne21, ↓reduceIte]; omega
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · simp only [updateCocyclePhi, appV, WireSem.id, hne30, hne31, hne32, ↓reduceIte]; omega
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · simp only [updateCocyclePhi, appV, WireSem.id, hne10, hne30, hne31, hne32, ↓reduceIte]; omega
                                · exact hbw.1 e h8
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · simp only [updateCocyclePhi, appV, ↓reduceIte]; exact ⟨trivial, trivial⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [updateCocyclePhi, appV, hne10, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, appV, hne20, hne21, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, appV, hne30, hne31, hne32, ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · exact hol.2.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [updateCocyclePhi, appV, WireSem.comp, hne20, hne21, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [updateCocyclePhi, appV, WireSem.comp, hne30, hne31, hne32, ↓reduceIte]; omega
                        · exact hol.2.2.2 nd h4 ht
              | dupNeg =>
                -- `PN`: BOTH `dup_ann` AND `dup_comm` preserve `AInfCocycle` unconditionally!
                dsimp only
                have hfpu := C.fanPortLaw u hu (Or.inl hut); rw [huid] at hfpu
                have hfpv := C.fanPortLaw v hv (Or.inr hvt); rw [hvid] at hfpv
                have hfau := C.fanAInfLaw u hu (Or.inl hut); rw [huid] at hfau
                have hfav := C.fanAInfLaw v hv (Or.inr hvt); rw [hvid] at hfav
                by_cases hann : em.weight.h.fwd u.fanPt = v.fanPt
                · rw [if_pos hann]; dsimp only
                  let z : PortSlot → Int := fun _ => 0
                  have hbw := baseWires_fresh_and_law net hW C uid vid z z z z 0
                  have hbn := baseNodes_nodup_lt net hW uid vid 0
                  have hol := hold_laws z z z z
                  refine ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                          ⟨⟨updateCocyclePhi C.phi uid vid net.nextId z z z z, C.origBase, contractSockets4Op_wireLaw _ _ ?_, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩⟩
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
                      · exact hbw.2.1 e h2 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                      · simpa using hbw.2.2 e h2
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · change C.phi (.node uid .p1) + em.weight.aInf = C.phi (.node vid .p1); omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · change C.phi (.node uid .p2) + em.weight.aInf = C.phi (.node vid .p2); omega
                      · exact hbw.1 e h2
                · rw [if_neg hann]; dsimp only
                  let nV : PortSlot → Int := fun _ => C.phi (.node uid .p0)
                  let pV : PortSlot → Int := fun _ => C.phi (.node vid .p0)
                  have hbw := baseWires_fresh_and_law net hW C uid vid nV nV pV pV 4
                  have hbn := baseNodes_nodup_lt net hW uid vid 4
                  have hol := hold_laws nV nV pV pV
                  have hne10 : net.nextId + 1 ≠ net.nextId := by omega
                  have hne20 : net.nextId + 2 ≠ net.nextId := by omega
                  have hne21 : net.nextId + 2 ≠ net.nextId + 1 := by omega
                  have hne30 : net.nextId + 3 ≠ net.nextId := by omega
                  have hne31 : net.nextId + 3 ≠ net.nextId + 1 := by omega
                  have hne32 : net.nextId + 3 ≠ net.nextId + 2 := by omega
                  refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                          ⟨⟨updateCocyclePhi C.phi uid vid net.nextId nV nV pV pV, C.origBase, contractSockets4Op_wireLaw _ _ ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                  · intro nd hnd
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · dsimp only; omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · dsimp only; omega
                          · exact hbn.2.1 nd h4
                  · intro a ha b hb hab
                    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                    · rfl
                    · rcases List.mem_cons.mp hb1 with rfl | hb2
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp hb2 with rfl | hb3
                        · exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha1 with rfl | ha2
                      · exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha2 with rfl | ha3
                        · exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                    · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                      · rfl
                      · rcases List.mem_cons.mp hb2 with rfl | hb3
                        · exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha2 with rfl | ha3
                        · exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                      · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                        · rfl
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                        · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                          · rfl
                          · have := hbn.1 b hb4; exact False.elim (by dsimp only at hab; omega)
                          · have := hbn.1 a ha4; exact False.elim (by dsimp only at hab; omega)
                          · exact hbn.2.2 a ha4 b hb4 hab
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
                                  · exact hbw.2.1 e h8 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; dsimp only; omega)⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h)⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨(fun _ _ h => by cases h; dsimp only; omega), (fun _ _ h => by cases h; dsimp only; omega)⟩
                                  · exact hbw.2.2 e h8
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · simp only [updateCocyclePhi, nV, WireSem.id, ↓reduceIte]; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [updateCocyclePhi, nV, WireSem.id, hne10, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [updateCocyclePhi, pV, WireSem.id, hne20, hne21, ↓reduceIte]; omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [updateCocyclePhi, pV, WireSem.id, hne30, hne31, hne32, ↓reduceIte]; omega
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · simp only [updateCocyclePhi, nV, pV, hne20, hne21, ↓reduceIte]; omega
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · simp only [updateCocyclePhi, nV, pV, hne30, hne31, hne32, ↓reduceIte]; omega
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · simp only [updateCocyclePhi, nV, pV, hne10, hne20, hne21, ↓reduceIte]; omega
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · simp only [updateCocyclePhi, nV, pV, hne10, hne30, hne31, hne32, ↓reduceIte]; omega
                                  · exact hbw.1 e h8
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hol.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hol.2.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · simp only [updateCocyclePhi, nV, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [updateCocyclePhi, nV, hne10, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [updateCocyclePhi, pV, hne20, hne21, ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [updateCocyclePhi, pV, hne30, hne31, hne32, ↓reduceIte]; exact ⟨trivial, trivial⟩
                          · exact hol.2.2.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · simp only [updateCocyclePhi, nV, WireSem.comp, WireSem.inv, ↓reduceIte]; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [updateCocyclePhi, nV, WireSem.comp, WireSem.inv, hne10, ↓reduceIte]; omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [updateCocyclePhi, pV, WireSem.comp, hne20, hne21, ↓reduceIte]; omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [updateCocyclePhi, pV, WireSem.comp, hne30, hne31, hne32, ↓reduceIte]; omega
                          · exact hol.2.2.2 nd h4 ht

theorem theorem_runOpSched_freshWF_and_aInfCocycle
    (bridgeOf : Nat → WireSem → WireSem)
    (hBridge : ∀ k w, (bridgeOf k w).aInf = w.aInf - 1) :
    ∀ (sched : List (Nat × Nat)) {net : OpNet},
      OpNetFreshWF net → HasAInfCocycle net →
      OpNetFreshWF (runOpSched bridgeOf net sched).1 ∧
      HasAInfCocycle (runOpSched bridgeOf net sched).1
  | [], _, hW, hC => ⟨hW, hC⟩
  | (uid, vid) :: rest, net, hW, hC => by
    unfold runOpSched; dsimp only
    have h1 := theorem_stepOpNet_freshWF_and_aInfCocycle bridgeOf hBridge hW hC uid vid
    exact theorem_runOpSched_freshWF_and_aInfCocycle bridgeOf hBridge rest h1.1 h1.2

/-! #### Unconditional Base Case: `translateOpNet X ct` Satisfies `OpNetFreshWF ∧ HasAInfCocycle` -/

structure CompileAInfInv (st : OpCompileState) (phi : PortEndpoint → Int) (origBase : Nat → Int) : Prop where
  idLt       : ∀ nd ∈ st.nodes, nd.id < st.nextId
  origPos    : 1 ≤ st.nextOrigin
  origLt     : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.origin < st.nextOrigin
  nodup      : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock     : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt     : ∀ e ∈ st.wires,
    (∀ id sl, e.src = .node id sl → id < st.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < st.nextId)
  wireLaw    : ∀ e ∈ st.wires, phi e.src + e.weight.aInf = phi e.dst
  lamLaw     : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) + 1 ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0) + 1
  appLaw     : ∀ nd ∈ st.nodes, nd.tag = .negTag .app →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPortLaw : ∀ nd ∈ st.nodes, isFanTag nd.tag →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanAInfLaw : ∀ nd ∈ st.nodes, isFanTag nd.tag →
                 nd.fanWire.aInf = phi (.node nd.id .p0) - origBase nd.origin

private def setNodePhi (phi : PortEndpoint → Int) (nid : Nat) (f : PortSlot → Int) : PortEndpoint → Int
  | .node id sl => if id = nid then f sl else phi (.node id sl)
  | ep => phi ep

private def setOrigBase (ob : Nat → Int) (o : Nat) (val : Int) : Nat → Int :=
  fun k => if k = o then val else ob k

private theorem wireVarUsesOp_preserves_inv (X : WireSem) (hX : X.aInf = -1) :
    ∀ (uses : List (PortEndpoint × Nat)) (srcEp : PortEndpoint) (st : OpCompileState)
      (phi : PortEndpoint → Int) (ob : Nat → Int) (d : Int),
      CompileAInfInv st phi ob →
      (∀ k : Nat, srcEp ≠ .sock k) →
      (∀ id sl, srcEp = .node id sl → id < st.nextId) →
      phi srcEp = d →
      (∀ p ∈ uses, (∀ k : Nat, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ phi p.1 = d + (p.2 : Int)) →
      ∃ phi' ob',
        CompileAInfInv (wireVarUsesOp X srcEp uses st) phi' ob' ∧
        st.nextId ≤ (wireVarUsesOp X srcEp uses st).nextId ∧
        st.nextOrigin ≤ (wireVarUsesOp X srcEp uses st).nextOrigin ∧
        (∀ id sl, id < st.nextId → phi' (.node id sl) = phi (.node id sl)) ∧
        phi' .root = phi .root := by
  intro uses
  induction uses with
  | nil =>
    intro srcEp st phi ob d hI hns hlt hsrc _
    unfold wireVarUsesOp OpCompileState.addNode OpCompileState.addWire; dsimp only
    let phi' := setNodePhi phi st.nextId (fun _ => d)
    have hkeep : ∀ id sl, id < st.nextId → phi' (.node id sl) = phi (.node id sl) := by
      intro id sl hid; simp [phi', setNodePhi, show id ≠ st.nextId by omega]
    have hkeepEp : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < st.nextId) → phi' ep = phi ep := by
      intro ep h1 h2; cases ep with
      | root => rfl
      | sock sid => exact False.elim (h1 sid rfl)
      | node id sl => exact hkeep id sl (h2 id sl rfl)
    refine ⟨phi', ob, ?_, by omega, Nat.le_refl _, hkeep, rfl⟩
    refine ⟨?_, hI.origPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
      · dsimp only; omega
      · have := hI.idLt nd h1; dsimp only; omega
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · rcases ht with h | h <;> cases h
      · exact hI.origLt nd h1 ht
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
      · rfl
      · have := hI.idLt b hb1; exact False.elim (by dsimp only at hab; omega)
      · have := hI.idLt a ha1; exact False.elim (by dsimp only at hab; omega)
      · exact hI.nodup a ha1 b hb1 hab
    · intro e he k; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨hns k, fun h => by cases h⟩
      · exact hI.noSock e h1 k
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun id sl h => by have := hlt id sl h; dsimp only; omega, fun id sl h => by cases h; dsimp only; omega⟩
      · have hw := hI.wireLt e h1
        exact ⟨fun id sl h => by have := hw.1 id sl h; dsimp only; omega, fun id sl h => by have := hw.2 id sl h; dsimp only; omega⟩
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · dsimp only [WireSem.id]
        rw [hkeepEp srcEp hns hlt, hsrc]; simp [phi', setNodePhi]
      · have hns1 := hI.noSock e h1; have hlt1 := hI.wireLt e h1
        rw [hkeepEp e.src (fun k => (hns1 k).1) hlt1.1, hkeepEp e.dst (fun k => (hns1 k).2) hlt1.2]
        exact hI.wireLaw e h1
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · have hid := hI.idLt nd h1
        rw [hkeep _ _ hid, hkeep _ _ hid, hkeep _ _ hid]; exact hI.lamLaw nd h1 ht
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · have hid := hI.idLt nd h1
        rw [hkeep _ _ hid, hkeep _ _ hid, hkeep _ _ hid]; exact hI.appLaw nd h1 ht
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · rcases ht with h | h <;> cases h
      · have hid := hI.idLt nd h1
        rw [hkeep _ _ hid, hkeep _ _ hid, hkeep _ _ hid]; exact hI.fanPortLaw nd h1 ht
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · rcases ht with h | h <;> cases h
      · rw [hkeep _ _ (hI.idLt nd h1)]; exact hI.fanAInfLaw nd h1 ht
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro srcEp st phi ob d hI hns hlt hsrc huses
      unfold wireVarUsesOp OpCompileState.addWire; dsimp only
      have hp := huses p (List.mem_cons_self ..)
      refine ⟨phi, ob, ?_, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
      refine ⟨hI.idLt, hI.origPos, hI.origLt, hI.nodup, ?_, ?_, ?_, hI.lamLaw, hI.appLaw, hI.fanPortLaw, hI.fanAInfLaw⟩
      · intro e he k; rcases List.mem_cons.mp he with rfl | h1
        · exact ⟨hns k, hp.1 k⟩
        · exact hI.noSock e h1 k
      · intro e he; rcases List.mem_cons.mp he with rfl | h1
        · exact ⟨hlt, hp.2.1⟩
        · exact hI.wireLt e h1
      · intro e he; rcases List.mem_cons.mp he with rfl | h1
        · dsimp only; rw [hsrc, hp.2.2, iterateWireSem_aInf]
          simp only [WireSem.inv, hX]; omega
        · exact hI.wireLaw e h1
    | cons p2 rest2 =>
      intro srcEp st phi ob d hI hns hlt hsrc huses
      unfold wireVarUsesOp OpCompileState.addNode OpCompileState.addWire; dsimp only
      let orig := st.nextOrigin
      let dupId := st.nextId
      let phi1 := setNodePhi phi dupId (fun _ => d)
      let ob1 := setOrigBase ob orig d
      have hkeep1 : ∀ id sl, id < dupId → phi1 (.node id sl) = phi (.node id sl) := by
        intro id sl hid; simp [phi1, setNodePhi, show id ≠ dupId by omega]
      have hkeepEp1 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < dupId) → phi1 ep = phi ep := by
        intro ep h1 h2; cases ep with
        | root => rfl
        | sock sid => exact False.elim (h1 sid rfl)
        | node id sl => exact hkeep1 id sl (h2 id sl rfl)
      have hp1 := huses p (List.mem_cons_self ..)
      have horig_ne0 : orig ≠ 0 := by have := hI.origPos; omega
      have hst3_inv : CompileAInfInv
          ⟨⟨dupId, .negTag .dupNeg, orig, WireSem.id⟩ :: st.nodes,
           ⟨.node dupId .p1, p.1, iterateWireSem X.inv p.2⟩ :: ⟨srcEp, .node dupId .p0, WireSem.id⟩ :: st.wires,
           dupId + 1, if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩ phi1 ob1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
          · dsimp only; omega
          · have := hI.idLt nd h1; dsimp only [dupId]; omega
        · simp only [horig_ne0, ↓reduceIte]; have := hI.origPos; omega
        · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
          · simp only [horig_ne0, ↓reduceIte]; omega
          · have ho := hI.origLt nd h1 ht
            simp only [horig_ne0, ↓reduceIte]; omega
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · have := hI.idLt b hb1; exact False.elim (by dsimp only at hab; omega)
          · have := hI.idLt a ha1; exact False.elim (by dsimp only at hab; omega)
          · exact hI.nodup a ha1 b hb1 hab
        · intro e he k; rcases List.mem_cons.mp he with rfl | h1
          · exact ⟨(fun h => by cases h), hp1.1 k⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨hns k, (fun h => by cases h)⟩
            · exact hI.noSock e h2 k
        · intro e he; rcases List.mem_cons.mp he with rfl | h1
          · exact ⟨fun id sl h => by cases h; dsimp only; omega, fun id sl h => by have := hp1.2.1 id sl h; dsimp only [dupId]; omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨fun id sl h => by have := hlt id sl h; dsimp only [dupId]; omega, fun id sl h => by cases h; dsimp only; omega⟩
            · have hw := hI.wireLt e h2
              exact ⟨fun id sl h => by have := hw.1 id sl h; dsimp only [dupId]; omega, fun id sl h => by have := hw.2 id sl h; dsimp only [dupId]; omega⟩
        · intro e he; rcases List.mem_cons.mp he with rfl | h1
          · dsimp only
            rw [hkeepEp1 p.1 hp1.1 hp1.2.1, hp1.2.2, iterateWireSem_aInf]
            simp only [phi1, setNodePhi, ↓reduceIte, WireSem.inv, hX]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · dsimp only [WireSem.id]
              rw [hkeepEp1 srcEp hns hlt, hsrc]; simp [phi1, setNodePhi]
            · have hns2 := hI.noSock e h2; have hlt2 := hI.wireLt e h2
              rw [hkeepEp1 e.src (fun k => (hns2 k).1) hlt2.1, hkeepEp1 e.dst (fun k => (hns2 k).2) hlt2.2]
              exact hI.wireLaw e h2
        · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
          · cases ht
          · have hid := hI.idLt nd h1
            rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.lamLaw nd h1 ht
        · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
          · cases ht
          · have hid := hI.idLt nd h1
            rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.appLaw nd h1 ht
        · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
          · simp [phi1, setNodePhi]
          · have hid := hI.idLt nd h1
            rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.fanPortLaw nd h1 ht
        · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
          · simp [phi1, setNodePhi, ob1, setOrigBase, WireSem.id]
          · have hid := hI.idLt nd h1; have ho := hI.origLt nd h1 ht
            rw [hkeep1 _ _ hid]; simp only [ob1, setOrigBase, show nd.origin ≠ orig by omega, ↓reduceIte]
            exact hI.fanAInfLaw nd h1 ht
      have hsub := ih (.node dupId .p2) _ phi1 ob1 d hst3_inv
        (fun k h => by cases h) (fun id sl h => by cases h; dsimp only; omega) (by simp [phi1, setNodePhi])
        (fun q hq => by
          have hqm := huses q (List.mem_cons_of_mem _ hq)
          exact ⟨hqm.1, fun id sl h => by have := hqm.2.1 id sl h; dsimp only [dupId]; omega,
                 by rw [hkeepEp1 q.1 hqm.1 hqm.2.1]; exact hqm.2.2⟩)
      rcases hsub with ⟨phi', ob', hinv', hnid', hnorig', hkp', hrt'⟩
      dsimp only [dupId, orig] at hnid' hnorig' hkp' hinv'
      refine ⟨phi', ob', hinv', by omega, ?_, fun id sl hid => ?_, ?_⟩
      · have hor0 : st.nextOrigin ≠ 0 := horig_ne0
        simp only [hor0, ↓reduceIte] at hnorig' ⊢
        omega
      · rw [hkp' id sl (by omega), hkeep1 id sl hid]
      · exact hrt'

private theorem compileOpRec_preserves_inv (X : WireSem) (hX : X.aInf = -1) :
    ∀ (t : UTLC) (st : OpCompileState) (phi : PortEndpoint → Int) (ob : Nat → Int) (d : Int),
      CompileAInfInv st phi ob →
      let res := compileOpRec X t st
      ∃ phi' ob',
        CompileAInfInv res.2.2 phi' ob' ∧
        st.nextId ≤ res.2.2.nextId ∧
        st.nextOrigin ≤ res.2.2.nextOrigin ∧
        (∀ id sl, id < st.nextId → phi' (.node id sl) = phi (.node id sl)) ∧
        phi' .root = phi .root ∧
        (∀ ep w, res.1 = .port ep w →
          (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ phi' ep + w.aInf = d) ∧
        (∀ e ∈ res.2.1,
          (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ phi' e.2.1 = d + (e.2.2 : Int)) := by
  intro t
  induction t with
  | var k =>
    intro st phi ob d hI
    refine ⟨phi, ob, hI, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, rfl,
            (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | lam body ih =>
    intro st phi ob d hI
    unfold compileOpRec OpCompileState.addNode; dsimp only
    let lid := st.nextId
    let phi1 := setNodePhi phi lid (fun sl => match sl with | .p0 => d | .p1 => d + 1 | .p2 => d + 1)
    have hkeep1 : ∀ id sl, id < lid → phi1 (.node id sl) = phi (.node id sl) := by
      intro id sl hid; simp [phi1, setNodePhi, show id ≠ lid by omega]
    have hkeepEp1 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < lid) → phi1 ep = phi ep := by
      intro ep h1 h2; cases ep with
      | root => rfl
      | sock sid => exact False.elim (h1 sid rfl)
      | node id sl => exact hkeep1 id sl (h2 id sl rfl)
    let st1 : OpCompileState := ⟨⟨lid, .posTag .lam, 0, WireSem.id⟩ :: st.nodes, st.wires, lid + 1, st.nextOrigin⟩
    have hst1_inv : CompileAInfInv st1 phi1 ob := by
      refine ⟨?_, hI.origPos, ?_, ?_, hI.noSock, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
        · dsimp only [st1]; omega
        · have := hI.idLt nd h1; dsimp only [st1, lid]; omega
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · exact hI.origLt nd h1 ht
      · intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
        · rfl
        · have := hI.idLt b hb1; exact False.elim (by dsimp only at hab; omega)
        · have := hI.idLt a ha1; exact False.elim (by dsimp only at hab; omega)
        · exact hI.nodup a ha1 b hb1 hab
      · intro e he; have hw := hI.wireLt e he
        exact ⟨fun id sl h => by have := hw.1 id sl h; dsimp only [st1, lid]; omega, fun id sl h => by have := hw.2 id sl h; dsimp only [st1, lid]; omega⟩
      · intro e he; have hns := hI.noSock e he; have hlt := hI.wireLt e he
        rw [hkeepEp1 e.src (fun k => (hns k).1) hlt.1, hkeepEp1 e.dst (fun k => (hns k).2) hlt.2]
        exact hI.wireLaw e he
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · simp [phi1, setNodePhi]
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.lamLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · cases ht
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.appLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.fanPortLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · rw [hkeep1 _ _ (hI.idLt nd h1)]; exact hI.fanAInfLaw nd h1 ht
    have hbody := ih st1 phi1 ob (d + 1) hst1_inv
    rcases hcb : compileOpRec X body st1 with ⟨bodyPlug, bodyEnv, st2⟩
    rw [hcb] at hbody; dsimp only [st1, lid] at hcb; simp only [↓reduceIte]; rw [hcb]; dsimp only at hbody ⊢
    rcases hbody with ⟨phi2, ob2, hinv2, hnid2, hnorig2, hkp2, hrt2, hplug2, henv2⟩
    have hlid_lt2 : lid < st2.nextId := by change lid + 1 ≤ st2.nextId at hnid2; omega
    have hphi2_lid : ∀ sl, phi2 (.node lid sl) = phi1 (.node lid sl) := fun sl => hkp2 lid sl (by change lid < lid + 1; omega)
    have hst3 : ∀ (bp : OpPlug),
        (∀ ep w, bp = .port ep w → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < st2.nextId) ∧ phi2 ep + w.aInf = d + 1) →
        ∃ (envWithBody : List (Nat × PortEndpoint × Nat)) (st3 : OpCompileState),
        (match bp with
          | .port ep w => (bodyEnv, st2.addWire ep (.node lid .p2) w)
          | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)) = (envWithBody, st3) ∧
        CompileAInfInv st3 phi2 ob2 ∧
        st3.nextId = st2.nextId ∧ st3.nextOrigin = st2.nextOrigin ∧
        (∀ e ∈ envWithBody, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < st3.nextId) ∧ phi2 e.2.1 = d + 1 + (e.2.2 : Int)) := by
      intro bp hbp
      cases bp with
      | port ep w =>
        rcases hbp ep w rfl with ⟨hns_p, hlt_p, hphi_p⟩
        refine ⟨bodyEnv, st2.addWire ep (.node lid .p2) w, rfl, ?_, rfl, rfl, henv2⟩
        refine ⟨hinv2.idLt, hinv2.origPos, hinv2.origLt, hinv2.nodup, ?_, ?_, ?_, hinv2.lamLaw, hinv2.appLaw, hinv2.fanPortLaw, hinv2.fanAInfLaw⟩
        · intro e he k; rcases List.mem_cons.mp he with rfl | h1
          · exact ⟨hns_p k, fun h => by cases h⟩
          · exact hinv2.noSock e h1 k
        · intro e he; rcases List.mem_cons.mp he with rfl | h1
          · exact ⟨hlt_p, fun id sl h => by cases h; exact hlid_lt2⟩
          · exact hinv2.wireLt e h1
        · intro e he; rcases List.mem_cons.mp he with rfl | h1
          · dsimp only; rw [hphi2_lid]; simp only [phi1, setNodePhi, ↓reduceIte]; exact hphi_p
          · exact hinv2.wireLaw e h1
      | var k =>
        refine ⟨(k, .node lid .p2, 0) :: bodyEnv, st2, rfl, hinv2, rfl, rfl, ?_⟩
        intro e he; rcases List.mem_cons.mp he with rfl | h1
        · refine ⟨(fun _ h => by cases h), (fun id sl h => by cases h; exact hlid_lt2), ?_⟩
          dsimp only; rw [hphi2_lid]; simp only [phi1, setNodePhi, ↓reduceIte]; omega
        · exact henv2 e h1
    rcases hst3 bodyPlug hplug2 with ⟨envWB, st3, heq3, hinv3, hnid3, hnorig3, henv3⟩
    dsimp only [lid] at heq3
    rw [heq3]; dsimp only
    let boundUses := envWB.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWB.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    have hbu : ∀ p ∈ boundUses,
        (∀ k, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st3.nextId) ∧ phi2 p.1 = d + 1 + (p.2 : Int) := by
      intro p hp
      rcases List.mem_filterMap.mp hp with ⟨e, he, hfm⟩
      by_cases h0 : e.1 = 0
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hfm; subst hfm; exact henv3 e he
      · simp only [h0, ↓reduceIte] at hfm; cases hfm
    have hwire := wireVarUsesOp_preserves_inv X hX boundUses (.node lid .p1) st3 phi2 ob2 (d + 1) hinv3
      (fun _ h => by cases h) (fun id sl h => by cases h; omega)
      (by rw [hphi2_lid]; simp [phi1, setNodePhi]) hbu
    rcases hwire with ⟨phi4, ob4, hinv4, hnid4, hnorig4, hkp4, hrt4⟩
    dsimp only [lid, boundUses, st1] at hnid2 hnorig2 hnid4 hnorig4
    refine ⟨phi4, ob4, hinv4, by omega, by omega, fun id sl hid => ?_, ?_, ?_, ?_⟩
    · rw [hkp4 id sl (by omega), hkp2 id sl (by change id < lid + 1; omega), hkeep1 id sl hid]
    · exact hrt4.trans hrt2
    · intro ep w hport; cases hport
      refine ⟨(fun _ h => by cases h), (fun id sl h => by cases h; dsimp only [lid] at *; omega), ?_⟩
      rw [hkp4 lid .p0 (by omega), hphi2_lid]; simp [phi1, setNodePhi, WireSem.id]
    · intro e he
      rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases h0 : e0.1 = 0
      · simp only [h0, ↓reduceIte] at hfm; cases hfm
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hfm; subst hfm
        rcases henv3 e0 he0 with ⟨hns0, hlt0, hphi0⟩
        refine ⟨hns0, fun id sl h => by have := hlt0 id sl h; omega, ?_⟩
        dsimp only
        have hkeep4Ep : phi4 e0.2.1 = phi2 e0.2.1 := by
          cases heep : e0.2.1 with
          | root => exact hrt4
          | sock sid => exact False.elim (hns0 sid heep)
          | node id sl => exact hkp4 id sl (hlt0 id sl heep)
        rw [hkeep4Ep, hphi0]; omega
  | app fn arg ihFn ihArg =>
    intro st phi ob d hI
    unfold compileOpRec OpCompileState.addNode; dsimp only
    let aid := st.nextId
    let phi1 := setNodePhi phi aid (fun _ => d)
    have hkeep1 : ∀ id sl, id < aid → phi1 (.node id sl) = phi (.node id sl) := by
      intro id sl hid; simp [phi1, setNodePhi, show id ≠ aid by omega]
    have hkeepEp1 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < aid) → phi1 ep = phi ep := by
      intro ep h1 h2; cases ep with
      | root => rfl
      | sock sid => exact False.elim (h1 sid rfl)
      | node id sl => exact hkeep1 id sl (h2 id sl rfl)
    let st1 : OpCompileState := ⟨⟨aid, .negTag .app, 0, WireSem.id⟩ :: st.nodes, st.wires, aid + 1, st.nextOrigin⟩
    have hst1_inv : CompileAInfInv st1 phi1 ob := by
      refine ⟨?_, hI.origPos, ?_, ?_, hI.noSock, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
        · dsimp only [st1]; omega
        · have := hI.idLt nd h1; dsimp only [st1, aid]; omega
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · exact hI.origLt nd h1 ht
      · intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
        · rfl
        · have := hI.idLt b hb1; exact False.elim (by dsimp only at hab; omega)
        · have := hI.idLt a ha1; exact False.elim (by dsimp only at hab; omega)
        · exact hI.nodup a ha1 b hb1 hab
      · intro e he; have hw := hI.wireLt e he
        exact ⟨fun id sl h => by have := hw.1 id sl h; dsimp only [st1, aid]; omega, fun id sl h => by have := hw.2 id sl h; dsimp only [st1, aid]; omega⟩
      · intro e he; have hns := hI.noSock e he; have hlt := hI.wireLt e he
        rw [hkeepEp1 e.src (fun k => (hns k).1) hlt.1, hkeepEp1 e.dst (fun k => (hns k).2) hlt.2]
        exact hI.wireLaw e he
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · cases ht
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.lamLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · simp [phi1, setNodePhi]
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.appLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · have hid := hI.idLt nd h1
          rw [hkeep1 _ _ hid, hkeep1 _ _ hid, hkeep1 _ _ hid]; exact hI.fanPortLaw nd h1 ht
      · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
        · rcases ht with h | h <;> cases h
        · rw [hkeep1 _ _ (hI.idLt nd h1)]; exact hI.fanAInfLaw nd h1 ht
    have hfn := ihFn st1 phi1 ob d hst1_inv
    rcases hcf : compileOpRec X fn st1 with ⟨fnPlug, fnEnv, st2⟩
    rw [hcf] at hfn; dsimp only [st1, aid] at hcf; simp only [↓reduceIte]; rw [hcf]; dsimp only at hfn ⊢
    rcases hfn with ⟨phi2, ob2, hinv2, hnid2, hnorig2, hkp2, hrt2, hplug2, henv2⟩
    have harg := ihArg st2 phi2 ob2 d hinv2
    rcases hca : compileOpRec X arg st2 with ⟨argPlug, argEnv, st3⟩
    rw [hca] at harg; dsimp only at harg ⊢
    rcases harg with ⟨phi3, ob3, hinv3, hnid3, hnorig3, hkp3, hrt3, hplug3, henv3⟩
    have haid_lt2 : aid < st2.nextId := by change aid + 1 ≤ st2.nextId at hnid2; omega
    have haid_lt3 : aid < st3.nextId := by omega
    have hphi3_aid : ∀ sl, phi3 (.node aid sl) = d := fun sl => by
      rw [hkp3 aid sl haid_lt2, hkp2 aid sl (by change aid < aid + 1; omega)]; simp [phi1, setNodePhi]
    have hkeep3Ep : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < st2.nextId) → phi3 ep = phi2 ep := by
      intro ep h1 h2; cases ep with
      | root => exact hrt3
      | sock sid => exact False.elim (h1 sid rfl)
      | node id sl => exact hkp3 id sl (h2 id sl rfl)
    have hst4 : ∀ (fp : OpPlug),
        (∀ ep w, fp = .port ep w → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < st2.nextId) ∧ phi2 ep + w.aInf = d) →
        ∃ (env1 : List (Nat × PortEndpoint × Nat)) (st4 : OpCompileState),
        (match fp with
          | .port ep w => (fnEnv, st3.addWire ep (.node aid .p0) w)
          | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)) = (env1, st4) ∧
        CompileAInfInv st4 phi3 ob3 ∧ st4.nextId = st3.nextId ∧ st4.nextOrigin = st3.nextOrigin ∧
        (∀ e ∈ env1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < st4.nextId) ∧ phi3 e.2.1 = d + (e.2.2 : Int)) := by
      have hfnEnv3 : ∀ e ∈ fnEnv, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < st3.nextId) ∧ phi3 e.2.1 = d + (e.2.2 : Int) := by
        intro e he; rcases henv2 e he with ⟨h1, h2, h3⟩
        exact ⟨h1, fun id sl h => by have := h2 id sl h; omega, by rw [hkeep3Ep e.2.1 h1 h2]; exact h3⟩
      intro fp hfp
      cases fp with
      | port ep w =>
        rcases hfp ep w rfl with ⟨h1, h2, h3⟩
        refine ⟨fnEnv, st3.addWire ep (.node aid .p0) w, rfl, ?_, rfl, rfl, hfnEnv3⟩
        refine ⟨hinv3.idLt, hinv3.origPos, hinv3.origLt, hinv3.nodup, ?_, ?_, ?_, hinv3.lamLaw, hinv3.appLaw, hinv3.fanPortLaw, hinv3.fanAInfLaw⟩
        · intro e he k; rcases List.mem_cons.mp he with rfl | hl
          · exact ⟨h1 k, fun h => by cases h⟩
          · exact hinv3.noSock e hl k
        · intro e he; rcases List.mem_cons.mp he with rfl | hl
          · exact ⟨fun id sl h => by have := h2 id sl h; dsimp only [OpCompileState.addWire]; omega, fun id sl h => by cases h; exact haid_lt3⟩
          · exact hinv3.wireLt e hl
        · intro e he; rcases List.mem_cons.mp he with rfl | hl
          · dsimp only; rw [hkeep3Ep ep h1 h2, hphi3_aid]; exact h3
          · exact hinv3.wireLaw e hl
      | var k =>
        refine ⟨(k, .node aid .p0, 0) :: fnEnv, st3, rfl, hinv3, rfl, rfl, ?_⟩
        intro e he; rcases List.mem_cons.mp he with rfl | hl
        · refine ⟨(fun _ h => by cases h), (fun id sl h => by cases h; exact haid_lt3), ?_⟩
          dsimp only; rw [hphi3_aid]; omega
        · exact hfnEnv3 e hl
    rcases hst4 fnPlug hplug2 with ⟨env1, st4, heq4, hinv4, hnid4, hnorig4, henv4⟩
    dsimp only [aid] at heq4
    rw [heq4]; dsimp only
    have hst5 : ∀ (ap : OpPlug),
        (∀ ep w, ap = .port ep w → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < st3.nextId) ∧ phi3 ep + w.aInf = d) →
        ∃ (env2 : List (Nat × PortEndpoint × Nat)) (st5 : OpCompileState),
        (match ap with
          | .port ep w => (argEnv, st4.addWire ep (.node aid .p1) w)
          | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)) = (env2, st5) ∧
        CompileAInfInv st5 phi3 ob3 ∧ st5.nextId = st3.nextId ∧ st5.nextOrigin = st3.nextOrigin ∧
        (∀ e ∈ env2, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < st5.nextId) ∧ phi3 e.2.1 = d + (e.2.2 : Int)) := by
      intro ap hap
      cases ap with
      | port ep w =>
        rcases hap ep w rfl with ⟨h1, h2, h3⟩
        refine ⟨argEnv, st4.addWire ep (.node aid .p1) w, rfl, ?_, hnid4, hnorig4, by simpa [OpCompileState.addWire, hnid4] using henv3⟩
        refine ⟨hinv4.idLt, hinv4.origPos, hinv4.origLt, hinv4.nodup, ?_, ?_, ?_, hinv4.lamLaw, hinv4.appLaw, hinv4.fanPortLaw, hinv4.fanAInfLaw⟩
        · intro e he k; rcases List.mem_cons.mp he with rfl | hl
          · exact ⟨h1 k, fun h => by cases h⟩
          · exact hinv4.noSock e hl k
        · intro e he; rcases List.mem_cons.mp he with rfl | hl
          · exact ⟨fun id sl h => by have := h2 id sl h; dsimp only [OpCompileState.addWire]; omega, fun id sl h => by cases h; dsimp only [OpCompileState.addWire]; omega⟩
          · exact hinv4.wireLt e hl
        · intro e he; rcases List.mem_cons.mp he with rfl | hl
          · dsimp only; rw [hphi3_aid]; exact h3
          · exact hinv4.wireLaw e hl
      | var k =>
        refine ⟨(k, .node aid .p1, 0) :: argEnv, st4, rfl, hinv4, hnid4, hnorig4, ?_⟩
        intro e he; rcases List.mem_cons.mp he with rfl | hl
        · refine ⟨(fun _ h => by cases h), (fun id sl h => by cases h; omega), ?_⟩
          dsimp only; rw [hphi3_aid]; omega
        · have h := henv3 e hl; exact ⟨h.1, fun id sl heq => by have := h.2.1 id sl heq; omega, h.2.2⟩
    rcases hst5 argPlug hplug3 with ⟨env2, st5, heq5, hinv5, hnid5, hnorig5, henv5⟩
    dsimp only [aid] at heq5
    rw [heq5]; dsimp only
    dsimp only [st1, aid] at hnid2 hnorig2
    refine ⟨phi3, ob3, hinv5, by omega, by omega, fun id sl hid => ?_, hrt3.trans hrt2, ?_, ?_⟩
    · rw [hkp3 id sl (by change aid + 1 ≤ st2.nextId at hnid2; omega),
          hkp2 id sl (by change id < aid + 1; omega), hkeep1 id sl hid]
    · intro ep w hport; cases hport
      refine ⟨(fun _ h => by cases h), (fun id sl h => by cases h; dsimp only [aid] at *; omega), ?_⟩
      rw [hphi3_aid]; simp [WireSem.id]
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · have := henv4 e h1; exact ⟨this.1, fun id sl heq => by have := this.2.1 id sl heq; omega, this.2.2⟩
      · exact henv5 e h2

/-- **Headline Theorem 4.2 (`theorem_translateOpNet_freshWF_and_aInfCocycle` — ZERO `Classical.choice`!)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiled with ANY shift `X` satisfying `X.aInf = -1`
    unconditionally satisfies `OpNetFreshWF (translateOpNet X ct) ∧ HasAInfCocycle (translateOpNet X ct)`. -/
theorem theorem_translateOpNet_freshWF_and_aInfCocycle (X : WireSem) (hX : X.aInf = -1) (ct : ClosedTerm) :
    OpNetFreshWF (translateOpNet X ct) ∧ HasAInfCocycle (translateOpNet X ct) := by
  unfold translateOpNet; dsimp only
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  have hst0 : CompileAInfInv st0 (fun _ => 0) (fun _ => 0) :=
    ⟨(fun _ h => by cases h), (by dsimp only [st0]; omega), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hcomp := compileOpRec_preserves_inv X hX ct.term st0 (fun _ => 0) (fun _ => 0) 0 hst0
  rcases hc : compileOpRec X ct.term st0 with ⟨plug, env, stF⟩
  rw [hc] at hcomp; dsimp only at hcomp ⊢
  rcases hcomp with ⟨phi, ob, hinv, _, _, _, hrt, hplug, _⟩
  cases plug with
  | var _ =>
    exact ⟨⟨hinv.idLt, hinv.nodup, hinv.noSock, hinv.wireLt⟩,
           ⟨⟨phi, ob, hinv.wireLaw, hinv.lamLaw, hinv.appLaw, hinv.fanPortLaw, hinv.fanAInfLaw⟩⟩⟩
  | port ep w =>
    rcases hplug ep w rfl with ⟨hns, hlt, hphi⟩
    refine ⟨⟨hinv.idLt, hinv.nodup, ?_, ?_⟩,
            ⟨⟨phi, ob, ?_, hinv.lamLaw, hinv.appLaw, hinv.fanPortLaw, hinv.fanAInfLaw⟩⟩⟩
    · intro e he k; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨hns k, fun h => by cases h⟩
      · exact hinv.noSock e h1 k
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨hlt, fun _ _ h => by cases h⟩
      · exact hinv.wireLt e h1
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · dsimp only; rw [hrt]; exact hphi
      · exact hinv.wireLaw e h1

/-- **Headline Theorem 4.3 (`theorem_opNet_sameOrigin_aInf_zero` — BRAND-NEW SPRINT 58C UNIVERSAL
    CONSERVATION LAW, 100% UNCONDITIONAL, ZERO `Classical.choice`!)**:
    Across EVERY closed UTLC term `ct`, ANY shift `X` with `X.aInf = -1`, ANY bridge schedule `bridgeOf`
    with `(bridgeOf k w).aInf = w.aInf - 1` (covering BOTH `betaFreeBridge` AND `nativeBetaBridge`!),
    and EVERY reduction schedule `sched` (even WITH arbitrary `dup_comm`!), EVERY live `(dupPos, dupNeg)`
    collision `(u, v, em)` with `u.origin = v.origin` unconditionally satisfies
    `(pnQueryWire u v em).aInf = 0` (`a_inf(wa ; w_edge ; wb⁻¹) = 0`)! -/
theorem theorem_opNet_sameOrigin_aInf_zero
    (X : WireSem) (hX : X.aInf = -1)
    (bridgeOf : Nat → WireSem → WireSem) (hBridge : ∀ k w, (bridgeOf k w).aInf = w.aInf - 1)
    (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    let net := (runOpSched bridgeOf (translateOpNet X ct) sched).1
    ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, ∀ em ∈ net.wires,
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
      u.origin = v.origin →
      (pnQueryWire u v em).aInf = 0 := by
  have hbase := theorem_translateOpNet_freshWF_and_aInfCocycle X hX ct
  have hrun := theorem_runOpSched_freshWF_and_aInfCocycle bridgeOf hBridge sched hbase.1 hbase.2
  rcases hrun.2 with ⟨C⟩
  dsimp only
  intro u hu v hv em hem hut hvt hes hed ho
  have hw := C.wireLaw em hem; rw [hes, hed] at hw
  have hfa := C.fanAInfLaw u hu (Or.inl hut)
  have hfb := C.fanAInfLaw v hv (Or.inr hvt)
  rw [ho] at hfa
  change (u.fanWire.aInf + em.weight.aInf) + -v.fanWire.aInf = 0
  omega

/-! ============================================================================
    SECTION 5: Concrete `54A` + `57C` Operational Highway #3 Machine (`H3OpNet`)
               & Exact Step / Trace Bisimulation (100% ZERO `Classical.choice`!)
    ============================================================================ -/

structure NoWeightNode where
  id     : Nat
  tag    : NodeTag
  origin : Nat
  deriving DecidableEq, Repr

structure NoWeightWire where
  src : PortEndpoint
  dst : PortEndpoint
  deriving DecidableEq, Repr

structure NoWeightNet where
  nodes      : List NoWeightNode
  wires      : List NoWeightWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def eraseOpNode (nd : OpNode) : NoWeightNode := ⟨nd.id, nd.tag, nd.origin⟩
def eraseOpWire (e : OpWire) : NoWeightWire := ⟨e.src, e.dst⟩

def eraseOpNet (net : OpNet) : NoWeightNet :=
  ⟨net.nodes.map eraseOpNode, net.wires.map eraseOpWire, net.nextId, net.nextOrigin, net.eventClock⟩

/-- Concrete Operational Highway #3 node: stores `id`, `tag`, `origin` (for `54A` `O(1)` fast-reject),
    and `reflGate : Nat` (index in `H3OpNet.slp : F2SLPStore` for `57C` constructive Lohrey `CompWP(F_2)`!). -/
structure H3Node where
  id       : Nat
  tag      : NodeTag
  origin   : Nat
  reflGate : Nat
  deriving DecidableEq, Repr

structure H3Wire where
  src : PortEndpoint
  dst : PortEndpoint
  deriving DecidableEq, Repr

structure H3OpNet where
  nodes      : List H3Node
  wires      : List H3Wire
  slp        : F2SLPStore
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat
  ramCost    : Nat

def eraseH3Node (nd : H3Node) : NoWeightNode := ⟨nd.id, nd.tag, nd.origin⟩
def eraseH3Wire (e : H3Wire) : NoWeightWire := ⟨e.src, e.dst⟩

def eraseH3OpNet (h3 : H3OpNet) : NoWeightNet :=
  ⟨h3.nodes.map eraseH3Node, h3.wires.map eraseH3Wire, h3.nextId, h3.nextOrigin, h3.eventClock⟩

def findH3Node (nodes : List H3Node) (nid : Nat) : Option H3Node :=
  nodes.find? (fun nd => nd.id == nid)

def removeH3Nodes (uid vid : Nat) (ns : List H3Node) : List H3Node :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainH3Wire (uid vid : Nat) (ws : List H3Wire) : List H3Wire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapH3Wires (f : PortEndpoint → PortEndpoint) (ws : List H3Wire) : List H3Wire :=
  ws.map fun e => ⟨f e.src, f e.dst⟩

def contractOneSocketH3 (sid : Nat) (ws : List H3Wire) : List H3Wire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst⟩ :: rest
  | _, _ => rest

def contractSockets4H3 (ws : List H3Wire) : List H3Wire :=
  contractOneSocketH3 3 (contractOneSocketH3 2 (contractOneSocketH3 1 (contractOneSocketH3 0 ws)))

/-- Stratified `PN` Query Classification (Exact Mirror of Pillar 1 Census!). -/
inductive PNStratum where
  | stratum0_diffOrigin
  | stratum1_lohreyAnn
  | stratum2_monotone
  | stratum2_boundedDSep
  | stratumResidual
  deriving DecidableEq, Repr

/-- Per-step `TopSign` direction callback passed to `H3OpNet` (returns `(isPGreater, dirCost)`),
    invoked ONLY on `dup_comm` to update `H3OpNet.slp` via `appendCommConjF2SLP` (`+3` gates!). -/
abbrev H3DirCallback := Nat → Nat → Bool × Nat

/-- **Concrete Operational Highway #3 Stage-1 Machine (`stepH3Stage1`)**:
    1. Fires `54A`'s `O(1)` `u.origin != v.origin` fast-reject FIRST (ZERO `CompWP(F_2)` calls on Stratum 0!);
    2. When `u.origin == v.origin`, runs `57C`'s **ACTUAL self-contained constructive `DetLC` + Lohrey
       `lohreyDecideEq h3.slp u.reflGate v.reflGate`** (`cost = lohreyCompWPCost h3.slp`)!
       - If `true`: immediately fires `dup_ann` (`+0` SLP gates, ZERO `TopSign` calls!);
       - If `false`: fires `dup_comm` and appends `+3` gates via `appendCommConjF2SLP` using `dirCb`!
    3. All non-`PN` rules (`era`×5, `beta`, `PA`, `LN`) execute in `≤ 17` constant RAM ops with `+0` SLP gates! -/
def stepH3Stage1 (dirCb : H3DirCallback) (h3 : H3OpNet) (uid vid : Nat) :
    H3OpNet × Option PNKind :=
  match findH3Node h3.nodes uid, findH3Node h3.nodes vid,
        h3.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some _ =>
    let baseNodes := removeH3Nodes uid vid h3.nodes
    let baseWires := remapH3Wires (detachAux4 uid vid) (removeMainH3Wire uid vid h3.wires)
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, h3.slp, h3.nextId, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := h3.nextId; let e2 := h3.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, 0⟩ :: ⟨e2, .posTag .eraPos, 0, 0⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0⟩ :: ⟨.node e2 .p0, .sock 3⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 2, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := h3.nextId; let e2 := h3.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, 0⟩ :: ⟨e2, .posTag .eraPos, 0, 0⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2⟩ :: ⟨.node e2 .p0, .sock 3⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 2, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := h3.nextId; let e2 := h3.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, 0⟩ :: ⟨e2, .negTag .eraNeg, 0, 0⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0⟩ :: ⟨.sock 1, .node e2 .p0⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 2, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := h3.nextId; let e2 := h3.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, 0⟩ :: ⟨e2, .negTag .eraNeg, 0, 0⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0⟩ :: ⟨.sock 1, .node e2 .p0⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 2, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .lam, .negTag .app =>
      let ws := ⟨.sock 2, .sock 0⟩ :: ⟨.sock 1, .sock 3⟩ :: baseWires
      (⟨baseNodes, ws, h3.slp, h3.nextId, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if u.origin != v.origin then
        -- **STRATUM 0 (`54A` `OriginFastReject`)**: `O(1)` `dup_comm` with ZERO Lohrey `CompWP(F_2)`!
        let (pHi, dirCost) := dirCb uid vid
        let (slp', gConj) :=
          if pHi then appendCommConjF2SLP h3.slp u.reflGate v.reflGate
          else appendCommConjF2SLP h3.slp v.reflGate u.reflGate
        let gN0 := v.reflGate
        let gN1 := if pHi then gConj else v.reflGate
        let gP0 := u.reflGate
        let gP1 := if pHi then u.reflGate else gConj
        let cn0 := h3.nextId; let cn1 := h3.nextId + 1; let cp0 := h3.nextId + 2; let cp1 := h3.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, gN0⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, gN1⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, gP0⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, gP1⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0⟩ :: ⟨.sock 1, .node cn1 .p0⟩ ::
          ⟨.node cp0 .p0, .sock 2⟩ :: ⟨.node cp1 .p0, .sock 3⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1⟩ :: ⟨.node cn0 .p2, .node cp1 .p1⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2⟩ :: ⟨.node cn1 .p2, .node cp1 .p2⟩ :: baseWires
        (⟨ns, ws, slp', h3.nextId + 4, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17 + dirCost⟩, some .comm)
      else
        -- **STRATUM 1 (`57C` Constructive Lohrey `CompWP(F_2)` on Dynamic `DetLC`)**:
        let lohreyCost := lohreyCompWPCost h3.slp
        if lohreyDecideEq h3.slp u.reflGate v.reflGate then
          let ws := ⟨.sock 0, .sock 2⟩ :: ⟨.sock 1, .sock 3⟩ :: baseWires
          (⟨baseNodes, ws, h3.slp, h3.nextId, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17 + lohreyCost⟩, some .ann)
        else
          -- **STRATUM 2 / RESIDUAL KERNEL (`oa = ob`, `w_W ≠ 1`)**:
          let (pHi, dirCost) := dirCb uid vid
          let (slp', gConj) :=
            if pHi then appendCommConjF2SLP h3.slp u.reflGate v.reflGate
            else appendCommConjF2SLP h3.slp v.reflGate u.reflGate
          let gN0 := v.reflGate
          let gN1 := if pHi then gConj else v.reflGate
          let gP0 := u.reflGate
          let gP1 := if pHi then u.reflGate else gConj
          let cn0 := h3.nextId; let cn1 := h3.nextId + 1; let cp0 := h3.nextId + 2; let cp1 := h3.nextId + 3
          let ns :=
            ⟨cn0, .negTag .dupNeg, v.origin, gN0⟩ ::
            ⟨cn1, .negTag .dupNeg, v.origin, gN1⟩ ::
            ⟨cp0, .posTag .dupPos, u.origin, gP0⟩ ::
            ⟨cp1, .posTag .dupPos, u.origin, gP1⟩ :: baseNodes
          let ws :=
            ⟨.sock 0, .node cn0 .p0⟩ :: ⟨.sock 1, .node cn1 .p0⟩ ::
            ⟨.node cp0 .p0, .sock 2⟩ :: ⟨.node cp1 .p0, .sock 3⟩ ::
            ⟨.node cn0 .p1, .node cp0 .p1⟩ :: ⟨.node cn0 .p2, .node cp1 .p1⟩ ::
            ⟨.node cn1 .p1, .node cp0 .p2⟩ :: ⟨.node cn1 .p2, .node cp1 .p2⟩ :: baseWires
          (⟨ns, ws, slp', h3.nextId + 4, h3.nextOrigin, h3.eventClock + 1,
            h3.ramCost + 17 + lohreyCost + dirCost⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let a0 := h3.nextId; let a1 := h3.nextId + 1; let fN := h3.nextId + 2; let fP := h3.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, 0⟩ :: ⟨a1, .negTag .app, 0, 0⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, u.reflGate⟩ :: ⟨fP, .posTag .dupPos, u.origin, u.reflGate⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0⟩ :: ⟨.sock 1, .node a1 .p0⟩ ::
        ⟨.sock 2, .node fN .p0⟩ :: ⟨.node fP .p0, .sock 3⟩ ::
        ⟨.node fN .p1, .node a0 .p1⟩ :: ⟨.node fN .p2, .node a1 .p1⟩ ::
        ⟨.node a0 .p2, .node fP .p1⟩ :: ⟨.node a1 .p2, .node fP .p2⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 4, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let l0 := h3.nextId; let l1 := h3.nextId + 1; let fP := h3.nextId + 2; let fN := h3.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, 0⟩ :: ⟨l1, .posTag .lam, 0, 0⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, v.reflGate⟩ :: ⟨fN, .negTag .dupNeg, v.origin, v.reflGate⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2⟩ :: ⟨.node l1 .p0, .sock 3⟩ ::
        ⟨.node fP .p0, .sock 0⟩ :: ⟨.sock 1, .node fN .p0⟩ ::
        ⟨.node l0 .p1, .node fP .p1⟩ :: ⟨.node l1 .p1, .node fP .p2⟩ ::
        ⟨.node fN .p1, .node l0 .p2⟩ :: ⟨.node fN .p2, .node l1 .p2⟩ :: baseWires
      (⟨ns, ws, h3.slp, h3.nextId + 4, h3.nextOrigin, h3.eventClock + 1, h3.ramCost + 17⟩, none)
    | _, _ => (h3, none)
  | _, _, _ => (h3, none)

def stepH3OpNet (dirCb : H3DirCallback) (h3 : H3OpNet) (uid vid : Nat) :
    H3OpNet × Option PNKind :=
  let (st1, pn) := stepH3Stage1 dirCb h3 uid vid
  ({ st1 with wires := contractSockets4H3 st1.wires }, pn)

def runH3OpSched (stepDir : Nat → H3DirCallback) :
    Nat → H3OpNet → List (Nat × Nat) → H3OpNet × List (Option PNKind)
  | _, h3, [] => (h3, [])
  | idx, h3, (uid, vid) :: rest =>
    let (h3', pn) := stepH3OpNet (stepDir idx) h3 uid vid
    let (h3F, pns) := runH3OpSched stepDir (idx + 1) h3' rest
    (h3F, pn :: pns)

/-- Exact operational coupling between exact `OpNet` and compressed `H3OpNet`:
    1. Identical underlying net topology, node tags, and `origin` IDs (`eraseOpNet net = eraseH3OpNet h3`);
    2. `WFF2SLP h3.slp` and every fan's `reflGate < h3.slp.length`;
    3. `54A` `OriginFastReject`: `dup_ann → u.origin = v.origin` (equivalently `u.origin ≠ v.origin → dup_comm`);
    4. `W`-faithfulness on `F2SLP`: `F2Eq (evalF2SLP h3.slp u.reflGate) (evalF2SLP h3.slp v.reflGate) ↔ em.weight.h.fwd u.fanPt = v.fanPt`! -/
structure H3OpCoupled (net : OpNet) (h3 : H3OpNet) : Prop where
  topoEq        : eraseOpNet net = eraseH3OpNet h3
  slpWF         : WFF2SLP h3.slp
  fanGatesBound : ∀ nd ∈ h3.nodes, isFanTag nd.tag → nd.reflGate < h3.slp.length
  originReject  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, ∀ em ∈ net.wires,
    u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
    em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
    em.weight.h.fwd u.fanPt = v.fanPt → u.origin = v.origin
  wFaithful     : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, ∀ em ∈ net.wires,
    ∀ hu ∈ h3.nodes, ∀ hv ∈ h3.nodes,
    u.id = hu.id → v.id = hv.id →
    u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
    em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
    (F2Eq (evalF2SLP h3.slp hu.reflGate) (evalF2SLP h3.slp hv.reflGate) ↔
      em.weight.h.fwd u.fanPt = v.fanPt)

private theorem list_find?_map_58 {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (l : List α), (l.map f).find? p = (l.find? (fun a => p (f a))).map f
  | [] => rfl
  | a :: t => by
    dsimp only [List.map, List.find?]
    cases p (f a)
    · exact list_find?_map_58 f p t
    · rfl

private theorem list_filter_map_58 {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (l : List α), (l.map f).filter p = (l.filter (fun a => p (f a))).map f
  | [] => rfl
  | a :: t => by
    dsimp only [List.map, List.filter]
    cases p (f a)
    · exact list_filter_map_58 f p t
    · exact congrArg (f a :: ·) (list_filter_map_58 f p t)

private theorem erase_contractOneSocket_eq (sid : Nat) (wsOp : List OpWire) (wsH3 : List H3Wire)
    (heq : wsOp.map eraseOpWire = wsH3.map eraseH3Wire) :
    (contractOneSocketOp sid wsOp).map eraseOpWire = (contractOneSocketH3 sid wsH3).map eraseH3Wire := by
  unfold contractOneSocketOp contractOneSocketH3; dsimp only
  have hf1 : (wsOp.find? fun e => e.dst == .sock sid).map eraseOpWire =
             (wsH3.find? fun e => e.dst == .sock sid).map eraseH3Wire := by
    have h1 := list_find?_map_58 eraseOpWire (fun e => e.dst == .sock sid) wsOp
    have h2 := list_find?_map_58 eraseH3Wire (fun e => e.dst == .sock sid) wsH3
    change (wsOp.map eraseOpWire).find? (fun e => e.dst == .sock sid) = _ at h1
    change (wsH3.map eraseH3Wire).find? (fun e => e.dst == .sock sid) = _ at h2
    rw [heq] at h1; exact h1.symm.trans h2
  have hf2 : (wsOp.find? fun e => e.src == .sock sid).map eraseOpWire =
             (wsH3.find? fun e => e.src == .sock sid).map eraseH3Wire := by
    have h1 := list_find?_map_58 eraseOpWire (fun e => e.src == .sock sid) wsOp
    have h2 := list_find?_map_58 eraseH3Wire (fun e => e.src == .sock sid) wsH3
    change (wsOp.map eraseOpWire).find? (fun e => e.src == .sock sid) = _ at h1
    change (wsH3.map eraseH3Wire).find? (fun e => e.src == .sock sid) = _ at h2
    rw [heq] at h1; exact h1.symm.trans h2
  have hfr : (wsOp.filter fun e => e.src != .sock sid && e.dst != .sock sid).map eraseOpWire =
             (wsH3.filter fun e => e.src != .sock sid && e.dst != .sock sid).map eraseH3Wire := by
    have h1 := list_filter_map_58 eraseOpWire (fun e => e.src != .sock sid && e.dst != .sock sid) wsOp
    have h2 := list_filter_map_58 eraseH3Wire (fun e => e.src != .sock sid && e.dst != .sock sid) wsH3
    rw [heq] at h1; exact h1.symm.trans h2
  cases hio : wsOp.find? (fun e => e.dst == .sock sid) <;> cases hih : wsH3.find? (fun e => e.dst == .sock sid)
  · exact hfr
  · rw [hio, hih] at hf1; cases hf1
  · rw [hio, hih] at hf1; cases hf1
  · rename_i e1o e1h
    rw [hio, hih] at hf1; simp only [Option.map_some, Option.some.injEq] at hf1
    cases hoo : wsOp.find? (fun e => e.src == .sock sid) <;> cases hoh : wsH3.find? (fun e => e.src == .sock sid)
    · exact hfr
    · rw [hoo, hoh] at hf2; cases hf2
    · rw [hoo, hoh] at hf2; cases hf2
    · rename_i e2o e2h
      rw [hoo, hoh] at hf2; simp only [Option.map_some, Option.some.injEq] at hf2
      have hsrc : e1o.src = e1h.src := congrArg NoWeightWire.src hf1
      have hdst : e2o.dst = e2h.dst := congrArg NoWeightWire.dst hf2
      dsimp only
      rw [hsrc, hdst]
      by_cases hl : (e1h.src == PortEndpoint.sock sid || e2h.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hl, if_pos hl]; exact hfr
      · rw [if_neg hl, if_neg hl]; simp only [List.map_cons, eraseOpWire, eraseH3Wire, hfr]

private theorem erase_contractSockets4_eq (wsOp : List OpWire) (wsH3 : List H3Wire)
    (heq : wsOp.map eraseOpWire = wsH3.map eraseH3Wire) :
    (contractSockets4Op wsOp).map eraseOpWire = (contractSockets4H3 wsH3).map eraseH3Wire := by
  unfold contractSockets4Op contractSockets4H3
  exact erase_contractOneSocket_eq 3 _ _
    (erase_contractOneSocket_eq 2 _ _
      (erase_contractOneSocket_eq 1 _ _
        (erase_contractOneSocket_eq 0 _ _ heq)))

private theorem appendCommConjF2SLP_wf_and_len (S : F2SLPStore) (hS : WFF2SLP S)
    (hId lId : Nat) (hh : hId < S.length) (hl : lId < S.length) :
    let res := appendCommConjF2SLP S hId lId
    WFF2SLP res.1 ∧ res.1.length = S.length + 3 ∧ res.2 < res.1.length := by
  unfold appendCommConjF2SLP; dsimp only
  let ext : F2SLPStore := [.sigma lId, .cat hId S.length, .cat (S.length + 1) hId]
  have hlen : (S ++ ext).length = S.length + 3 := by simp [ext]
  have hgetK : ∀ k, (S ++ ext).getD (S.length + k) (.lit .aPos) = ext.getD k (.lit .aPos) := by
    intro k; simp [List.getD, List.getElem?_append_right (Nat.le_add_right S.length k)]
  refine ⟨?_, hlen, by rw [hlen]; omega⟩
  intro i hi
  by_cases hlt : i < S.length
  · have hgl : (S ++ ext).getD i (.lit .aPos) = S.getD i (.lit .aPos) := by
      simp [List.getD, List.getElem?_append_left hlt]
    rw [hgl]; exact hS i hlt
  · have hi3 : i = S.length ∨ i = S.length + 1 ∨ i = S.length + 2 := by rw [hlen] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · have h0 := hgetK 0; simp only [Nat.add_zero] at h0; rw [h0]; simpa [ext] using hl
    · rw [hgetK 1]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      exact ⟨by omega, by omega⟩
    · rw [hgetK 2]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      exact ⟨by omega, by omega⟩

/-- **Headline Theorem 5.1 (`theorem_opNet_highway3_step_bisim` — ZERO `Classical.choice`!)**:
    Exact single-step operational bisimulation between full `PosRat`/`PosHomeo` `OpNet` (`stepOpNet`)
    and the concrete `54A` + `57C` Highway #3 machine (`stepH3OpNet`), proving:
    1. Exact topology, node tag, and `origin` equality (`eraseOpNet net' = eraseH3OpNet h3'`);
    2. Exact `Option PNKind` (`ann`/`comm`/`none`) agreement;
    3. `WFF2SLP h3'.slp`, linear SLP growth (`≤ +3` gates), and fan gate bounds preserved;
    4. Exact executable RAM cost bound charging `≤ 17` on non-`PN`, `≤ 17 + dirCost` on Stratum 0
       (`oa ≠ ob`, ZERO `CompWP(F_2)`!), `≤ 17 + lohreyCompWPCost h3.slp` on Stratum 1 (`dup_ann`,
       ZERO `TopSign`!), and `≤ 17 + lohreyCompWPCost h3.slp + dirCost` on `oa = ob` `dup_comm`! -/
theorem theorem_opNet_highway3_step_bisim
    (bridgeOf : Nat → WireSem → WireSem) (dirCb : H3DirCallback)
    {net : OpNet} {h3 : H3OpNet} (hC : H3OpCoupled net h3) (uid vid : Nat) :
    let rOp := stepOpNet bridgeOf net uid vid
    let rH3 := stepH3OpNet dirCb h3 uid vid
    eraseOpNet rOp.1 = eraseH3OpNet rH3.1 ∧
    rOp.2 = rH3.2 ∧
    WFF2SLP rH3.1.slp ∧
    rH3.1.slp.length ≤ h3.slp.length + 3 ∧
    (∀ nd ∈ rH3.1.nodes, isFanTag nd.tag → nd.reflGate < rH3.1.slp.length) ∧
    rH3.1.ramCost ≤ h3.ramCost + 17 + lohreyCompWPCost h3.slp + (dirCb uid vid).2 := by
  have hNodesEq : net.nodes.map eraseOpNode = h3.nodes.map eraseH3Node := congrArg NoWeightNet.nodes hC.topoEq
  have hWiresEq : net.wires.map eraseOpWire = h3.wires.map eraseH3Wire := congrArg NoWeightNet.wires hC.topoEq
  have hIdEq : net.nextId = h3.nextId := congrArg NoWeightNet.nextId hC.topoEq
  have hOrEq : net.nextOrigin = h3.nextOrigin := congrArg NoWeightNet.nextOrigin hC.topoEq
  have hCkEq : net.eventClock = h3.eventClock := congrArg NoWeightNet.eventClock hC.topoEq
  have hfu_eq : (findOpNode net.nodes uid).map eraseOpNode = (findH3Node h3.nodes uid).map eraseH3Node := by
    unfold findOpNode findH3Node
    have h1 := list_find?_map_58 eraseOpNode (fun nd => nd.id == uid) net.nodes
    have h2 := list_find?_map_58 eraseH3Node (fun nd => nd.id == uid) h3.nodes
    rw [hNodesEq] at h1; exact h1.symm.trans h2
  have hfv_eq : (findOpNode net.nodes vid).map eraseOpNode = (findH3Node h3.nodes vid).map eraseH3Node := by
    unfold findOpNode findH3Node
    have h1 := list_find?_map_58 eraseOpNode (fun nd => nd.id == vid) net.nodes
    have h2 := list_find?_map_58 eraseH3Node (fun nd => nd.id == vid) h3.nodes
    rw [hNodesEq] at h1; exact h1.symm.trans h2
  have hfm_eq : (net.wires.find? fun e => e.src == .node uid .p0 && e.dst == .node vid .p0).map eraseOpWire =
                (h3.wires.find? fun e => e.src == .node uid .p0 && e.dst == .node vid .p0).map eraseH3Wire := by
    have h1 := list_find?_map_58 eraseOpWire (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) net.wires
    have h2 := list_find?_map_58 eraseH3Wire (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) h3.wires
    rw [hWiresEq] at h1; exact h1.symm.trans h2
  have hStage1 :
      let sOp := stepOpStage1 bridgeOf net uid vid
      let sH3 := stepH3Stage1 dirCb h3 uid vid
      eraseOpNet sOp.1 = eraseH3OpNet sH3.1 ∧
      sOp.2 = sH3.2 ∧
      WFF2SLP sH3.1.slp ∧
      sH3.1.slp.length ≤ h3.slp.length + 3 ∧
      (∀ nd ∈ sH3.1.nodes, isFanTag nd.tag → nd.reflGate < sH3.1.slp.length) ∧
      sH3.1.ramCost ≤ h3.ramCost + 17 + lohreyCompWPCost h3.slp + (dirCb uid vid).2 := by
    unfold stepOpStage1 stepH3Stage1
    cases hfuO : findOpNode net.nodes uid <;> cases hfuH : findH3Node h3.nodes uid
    · dsimp only; exact ⟨hC.topoEq, rfl, hC.slpWF, by omega, hC.fanGatesBound, by omega⟩
    · rw [hfuO, hfuH] at hfu_eq; cases hfu_eq
    · rw [hfuO, hfuH] at hfu_eq; cases hfu_eq
    · rename_i uOp uH3
      rw [hfuO, hfuH] at hfu_eq; simp only [Option.map_some, Option.some.injEq] at hfu_eq
      have huId : uOp.id = uH3.id := congrArg NoWeightNode.id hfu_eq
      have huTag : uOp.tag = uH3.tag := congrArg NoWeightNode.tag hfu_eq
      have huOr : uOp.origin = uH3.origin := congrArg NoWeightNode.origin hfu_eq
      cases hfvO : findOpNode net.nodes vid <;> cases hfvH : findH3Node h3.nodes vid
      · dsimp only; exact ⟨hC.topoEq, rfl, hC.slpWF, by omega, hC.fanGatesBound, by omega⟩
      · rw [hfvO, hfvH] at hfv_eq; cases hfv_eq
      · rw [hfvO, hfvH] at hfv_eq; cases hfv_eq
      · rename_i vOp vH3
        rw [hfvO, hfvH] at hfv_eq; simp only [Option.map_some, Option.some.injEq] at hfv_eq
        have hvId : vOp.id = vH3.id := congrArg NoWeightNode.id hfv_eq
        have hvTag : vOp.tag = vH3.tag := congrArg NoWeightNode.tag hfv_eq
        have hvOr : vOp.origin = vH3.origin := congrArg NoWeightNode.origin hfv_eq
        cases hfmO : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) <;>
        cases hfmH : h3.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
        · dsimp only; exact ⟨hC.topoEq, rfl, hC.slpWF, by omega, hC.fanGatesBound, by omega⟩
        · rw [hfmO, hfmH] at hfm_eq; cases hfm_eq
        · rw [hfmO, hfmH] at hfm_eq; cases hfm_eq
        · rename_i emOp emH3
          dsimp only
          have hbn : (removeOpNodes uid vid net.nodes).map eraseOpNode =
                     (removeH3Nodes uid vid h3.nodes).map eraseH3Node := by
            unfold removeOpNodes removeH3Nodes
            have h1 := list_filter_map_58 eraseOpNode (fun nd => nd.id != uid && nd.id != vid) net.nodes
            have h2 := list_filter_map_58 eraseH3Node (fun nd => nd.id != uid && nd.id != vid) h3.nodes
            rw [hNodesEq] at h1; exact h1.symm.trans h2
          have hbw : (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)).map eraseOpWire =
                     (remapH3Wires (detachAux4 uid vid) (removeMainH3Wire uid vid h3.wires)).map eraseH3Wire := by
            unfold remapOpWires remapH3Wires removeMainOpWire removeMainH3Wire
            have h1 := list_filter_map_58 eraseOpWire (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)) net.wires
            have h2 := list_filter_map_58 eraseH3Wire (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)) h3.wires
            rw [hWiresEq] at h1
            have hf : (net.wires.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)).map eraseOpWire =
                      (h3.wires.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)).map eraseH3Wire :=
              h1.symm.trans h2
            have hm := congrArg (List.map fun (e : NoWeightWire) => (⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst⟩ : NoWeightWire)) hf
            simpa [List.map_map, Function.comp, eraseOpWire, eraseH3Wire] using hm
          have hfg_bn : ∀ nd ∈ removeH3Nodes uid vid h3.nodes, isFanTag nd.tag → nd.reflGate < h3.slp.length :=
            fun nd hnd ht => hC.fanGatesBound nd (List.mem_filter.mp hnd).1 ht
          have htriv : eraseOpNet net = eraseH3OpNet h3 ∧ (none : Option PNKind) = none ∧
              WFF2SLP h3.slp ∧ h3.slp.length ≤ h3.slp.length + 3 ∧
              (∀ nd ∈ h3.nodes, isFanTag nd.tag → nd.reflGate < h3.slp.length) ∧
              h3.ramCost ≤ h3.ramCost + 17 + lohreyCompWPCost h3.slp + (dirCb uid vid).2 :=
            ⟨hC.topoEq, rfl, hC.slpWF, by omega, hC.fanGatesBound, by omega⟩
          rw [← huTag, ← hvTag]
          cases hut : uOp.tag with
          | negTag _ => exact htriv
          | posTag pt =>
            cases hvt : vOp.tag with
            | posTag _ => cases pt <;> exact htriv
            | negTag nt =>
              cases pt with
              | lapp => exact htriv
              | nfrcPos => exact htriv
              | eraPos =>
                cases nt with
                | frc => exact htriv
                | nfrcNeg => exact htriv
                | eraNeg =>
                  dsimp only
                  exact ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                         rfl, hC.slpWF, by omega, hfg_bn, by omega⟩
                | app =>
                  dsimp only
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hfg_bn nd h2 ht
                | dupNeg =>
                  dsimp only
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hfg_bn nd h2 ht
              | lam =>
                cases nt with
                | frc => exact htriv
                | nfrcNeg => exact htriv
                | eraNeg =>
                  dsimp only
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hfg_bn nd h2 ht
                | app =>
                  dsimp only
                  exact ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                         rfl, hC.slpWF, by omega, hfg_bn, by omega⟩
                | dupNeg =>
                  dsimp only
                  have hvH_mem := (mem_of_find?_eq_some hfvH).1
                  have hvG : vH3.reflGate < h3.slp.length := hC.fanGatesBound vH3 hvH_mem (Or.inr (hvTag ▸ hvt))
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq, hvOr],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3m
                      · exact hvG
                      · rcases List.mem_cons.mp h3m with rfl | h4m
                        · exact hvG
                        · exact hfg_bn nd h4m ht
              | dupPos =>
                cases nt with
                | frc => exact htriv
                | nfrcNeg => exact htriv
                | eraNeg =>
                  dsimp only
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · exact hfg_bn nd h2 ht
                | app =>
                  dsimp only
                  have huH_mem := (mem_of_find?_eq_some hfuH).1
                  have huG : uH3.reflGate < h3.slp.length := hC.fanGatesBound uH3 huH_mem (Or.inl (huTag ▸ hut))
                  refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq, huOr],
                          rfl, hC.slpWF, by omega, ?_, by omega⟩
                  intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3m
                      · exact huG
                      · rcases List.mem_cons.mp h3m with rfl | h4m
                        · exact huG
                        · exact hfg_bn nd h4m ht
                | dupNeg =>
                  -- **CORE `PN` BISIMULATION (`54A` `oa ≠ ob` → `57C` Lohrey `CompWP(F_2)` → `dup_comm`!)**
                  dsimp only
                  obtain ⟨huO_m, huO_b⟩ := mem_of_find?_eq_some hfuO
                  obtain ⟨hvO_m, hvO_b⟩ := mem_of_find?_eq_some hfvO
                  obtain ⟨hemO_m, hemO_b⟩ := mem_of_find?_eq_some hfmO
                  have huH_m := (mem_of_find?_eq_some hfuH).1
                  have hvH_m := (mem_of_find?_eq_some hfvH).1
                  have huG : uH3.reflGate < h3.slp.length := hC.fanGatesBound uH3 huH_m (Or.inl (huTag ▸ hut))
                  have hvG : vH3.reflGate < h3.slp.length := hC.fanGatesBound vH3 hvH_m (Or.inr (hvTag ▸ hvt))
                  have hemb' := Bool.and_eq_true_iff.mp hemO_b
                  have hems : emOp.src = .node uOp.id .p0 := (beq_iff_eq.mp hemb'.1).trans (by rw [beq_iff_eq.mp huO_b])
                  have hemd : emOp.dst = .node vOp.id .p0 := (beq_iff_eq.mp hemb'.2).trans (by rw [beq_iff_eq.mp hvO_b])
                  -- Helper for the `dup_comm` branch (shared by Stratum 0 & Stratum 2/Residual!)
                  have hcomm_slp : ∀ (pHi : Bool),
                      let pair := if pHi then appendCommConjF2SLP h3.slp uH3.reflGate vH3.reflGate
                                  else appendCommConjF2SLP h3.slp vH3.reflGate uH3.reflGate
                      WFF2SLP pair.1 ∧ pair.1.length = h3.slp.length + 3 ∧ pair.2 < pair.1.length := by
                    intro pHi; cases pHi
                    · exact appendCommConjF2SLP_wf_and_len h3.slp hC.slpWF vH3.reflGate uH3.reflGate hvG huG
                    · exact appendCommConjF2SLP_wf_and_len h3.slp hC.slpWF uH3.reflGate vH3.reflGate huG hvG
                  by_cases hdiff : (uH3.origin != vH3.origin) = true
                  · -- **Stratum 0 (`54A` `oa ≠ ob` → `dup_comm` in `O(1)`, ZERO Lohrey!)**
                    have hneO : uOp.origin ≠ vOp.origin := by
                      rw [huOr, hvOr]; exact bne_iff_ne.mp hdiff
                    have hnotAnn : emOp.weight.h.fwd uOp.fanPt ≠ vOp.fanPt := fun hann =>
                      hneO (hC.originReject uOp huO_m vOp hvO_m emOp hemO_m hut hvt hems hemd hann)
                    rw [if_neg hnotAnn, if_pos hdiff]; dsimp only
                    have hslp := hcomm_slp (dirCb uid vid).1
                    rcases hcslp : (if (dirCb uid vid).1 then appendCommConjF2SLP h3.slp uH3.reflGate vH3.reflGate
                                    else appendCommConjF2SLP h3.slp vH3.reflGate uH3.reflGate) with ⟨slp', gConj⟩
                    rw [hcslp] at hslp; dsimp only at hslp ⊢
                    have hlen_slp : slp'.length = h3.slp.length + 3 := hslp.2.1
                    refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq, huOr, hvOr],
                            rfl, hslp.1, by omega, ?_, by omega⟩
                    intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases hpHi : (dirCb uid vid).1
                        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                        · simp only [↓reduceIte]; exact hslp.2.2
                      · rcases List.mem_cons.mp h2 with rfl | h3m
                        · dsimp only; omega
                        · rcases List.mem_cons.mp h3m with rfl | h4m
                          · cases hpHi : (dirCb uid vid).1
                            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hslp.2.2
                            · simp only [↓reduceIte]; omega
                          · have := hfg_bn nd h4m ht; omega
                  · -- **`u.origin = v.origin` → `57C` Constructive Lohrey `CompWP(F_2)`!**
                    rw [if_neg hdiff]
                    have hloh := (theorem_lohrey_compWP_F2_decides_exact h3.slp hC.slpWF).2 uH3.reflGate huG vH3.reflGate hvG
                    have hwF := hC.wFaithful uOp huO_m vOp hvO_m emOp hemO_m uH3 huH_m vH3 hvH_m huId hvId hut hvt hems hemd
                    have hiff : lohreyDecideEq h3.slp uH3.reflGate vH3.reflGate = true ↔
                                emOp.weight.h.fwd uOp.fanPt = vOp.fanPt := hloh.trans hwF
                    cases hdec : lohreyDecideEq h3.slp uH3.reflGate vH3.reflGate with
                    | true =>
                      -- **Stratum 1 (`dup_ann`)**
                      have hann : emOp.weight.h.fwd uOp.fanPt = vOp.fanPt := hiff.mp hdec
                      rw [if_pos hann]; simp only [↓reduceIte]
                      exact ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq],
                             trivial, hC.slpWF, by omega, hfg_bn, by omega⟩
                    | false =>
                      -- **Stratum 2 / Residual Kernel (`oa = ob`, `w_W ≠ 1` → `dup_comm`)**
                      have hnotAnn : emOp.weight.h.fwd uOp.fanPt ≠ vOp.fanPt := fun hann => by
                        have ht := hiff.mpr hann; rw [hdec] at ht; cases ht
                      rw [if_neg hnotAnn]; simp only [Bool.false_eq_true, ↓reduceIte]
                      have hslp := hcomm_slp (dirCb uid vid).1
                      rcases hcslp : (if (dirCb uid vid).1 then appendCommConjF2SLP h3.slp uH3.reflGate vH3.reflGate
                                      else appendCommConjF2SLP h3.slp vH3.reflGate uH3.reflGate) with ⟨slp', gConj⟩
                      rw [hcslp] at hslp; dsimp only at hslp ⊢
                      have hlen_slp : slp'.length = h3.slp.length + 3 := hslp.2.1
                      refine ⟨by unfold eraseOpNet eraseH3OpNet; dsimp only [List.map, eraseOpNode, eraseH3Node, eraseOpWire, eraseH3Wire]; rw [hbn, hbw, hIdEq, hOrEq, hCkEq, huOr, hvOr],
                              trivial, hslp.1, by omega, ?_, by omega⟩
                      intro nd hnd ht
                      rcases List.mem_cons.mp hnd with rfl | h1
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · cases hpHi : (dirCb uid vid).1
                          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                          · simp only [↓reduceIte]; exact hslp.2.2
                        · rcases List.mem_cons.mp h2 with rfl | h3m
                          · dsimp only; omega
                          · rcases List.mem_cons.mp h3m with rfl | h4m
                            · cases hpHi : (dirCb uid vid).1
                              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hslp.2.2
                              · simp only [↓reduceIte]; omega
                            · have := hfg_bn nd h4m ht; omega
  unfold stepOpNet stepH3OpNet; dsimp only
  rcases hStage1 with ⟨hTop, hPn, hWF, hLen, hFG, hCost⟩
  refine ⟨?_, hPn, hWF, hLen, hFG, hCost⟩
  have hN := congrArg NoWeightNet.nodes hTop
  have hW := congrArg NoWeightNet.wires hTop
  have hI := congrArg NoWeightNet.nextId hTop
  have hO := congrArg NoWeightNet.nextOrigin hTop
  have hK := congrArg NoWeightNet.eventClock hTop
  unfold eraseOpNet eraseH3OpNet at *
  dsimp only at hN hW hI hO hK ⊢
  rw [hN, hI, hO, hK, erase_contractSockets4_eq _ _ hW]

/-- Coupling preservation invariant along a multi-step trace (`H3TraceCoupled`):
    states that `54A` `OriginFastReject` and `W`-faithfulness hold at each step of the schedule. -/
def H3TraceCoupled (bridgeOf : Nat → WireSem → WireSem) (stepDir : Nat → H3DirCallback) :
    Nat → OpNet → H3OpNet → List (Nat × Nat) → Prop
  | _, net, h3, [] => H3OpCoupled net h3
  | idx, net, h3, (uid, vid) :: rest =>
      H3OpCoupled net h3 ∧
      H3TraceCoupled bridgeOf stepDir (idx + 1)
        (stepOpNet bridgeOf net uid vid).1 (stepH3OpNet (stepDir idx) h3 uid vid).1 rest

/-- **Headline Theorem 5.2 (`theorem_opNet_highway3_trace_bisim` — ZERO `Classical.choice`!)**:
    Multi-step operational trace bisimulation over ANY schedule `sched` of length `u`:
    1. Exact final net topology & `origin` equality (`eraseOpNet = eraseH3OpNet`);
    2. Exact full `Option PNKind` trace equality;
    3. Exact linear `F2SLPStore` bound `h3F.slp.length ≤ h3.slp.length + 3 * sched.length` and `WFF2SLP`;
    4. Explicit total RAM work bound summing `17 + lohreyCompWPCost + dirCost` over all steps! -/
theorem theorem_opNet_highway3_trace_bisim
    (bridgeOf : Nat → WireSem → WireSem) (stepDir : Nat → H3DirCallback)
    (Dmax : Nat) (hDirBound : ∀ idx uid vid, (stepDir idx uid vid).2 ≤ Dmax) :
    ∀ (sched : List (Nat × Nat)) (idx : Nat) (net : OpNet) (h3 : H3OpNet),
      H3TraceCoupled bridgeOf stepDir idx net h3 sched →
      let rOp := runOpSched bridgeOf net sched
      let rH3 := runH3OpSched stepDir idx h3 sched
      eraseOpNet rOp.1 = eraseH3OpNet rH3.1 ∧
      rOp.2 = rH3.2 ∧
      WFF2SLP rH3.1.slp ∧
      rH3.1.slp.length ≤ h3.slp.length + 3 * sched.length ∧
      rH3.1.ramCost ≤ h3.ramCost +
        sched.length * (17 + lohreyPolyCoeff * (h3.slp.length + 3 * sched.length + 1) ^ lohreyPolyDeg + Dmax) := by
  intro sched
  induction sched with
  | nil =>
    intro idx net h3 hC
    unfold runOpSched runH3OpSched
    exact ⟨hC.topoEq, rfl, hC.slpWF, by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    intro idx net h3 ⟨hC0, hCrest⟩
    unfold runOpSched runH3OpSched; dsimp only
    have h1 := theorem_opNet_highway3_step_bisim bridgeOf (stepDir idx) hC0 uid vid
    have h2 := ih (idx + 1) (stepOpNet bridgeOf net uid vid).1 (stepH3OpNet (stepDir idx) h3 uid vid).1 hCrest
    dsimp only at h1 h2 ⊢
    rcases h1 with ⟨_, hpn1, _, hslp1, _, hcost1⟩
    rcases h2 with ⟨htop2, hpns2, hwf2, hslp2, hcost2⟩
    refine ⟨htop2, by rw [hpn1, hpns2], hwf2, by simp only [List.length_cons]; omega, ?_⟩
    have hloh_bd := theorem_lohrey_compWP_F2_poly_ram_time h3.slp
    have hdir1 := hDirBound idx uid vid
    let Smax := h3.slp.length + 3 * (rest.length + 1) + 1
    have hS1_le : h3.slp.length + 1 ≤ Smax := by omega
    have hS2_le : (stepH3OpNet (stepDir idx) h3 uid vid).1.slp.length + 3 * rest.length + 1 ≤ Smax := by omega
    have hp1 : (h3.slp.length + 1) ^ lohreyPolyDeg ≤ Smax ^ lohreyPolyDeg := nat_pow_mono_base hS1_le
    have hp2 : ((stepH3OpNet (stepDir idx) h3 uid vid).1.slp.length + 3 * rest.length + 1) ^ lohreyPolyDeg ≤
               Smax ^ lohreyPolyDeg := nat_pow_mono_base hS2_le
    have hm1 : lohreyCompWPCost h3.slp ≤ lohreyPolyCoeff * Smax ^ lohreyPolyDeg :=
      Nat.le_trans hloh_bd (Nat.mul_le_mul_left lohreyPolyCoeff hp1)
    have hm2 : rest.length * (17 + lohreyPolyCoeff * ((stepH3OpNet (stepDir idx) h3 uid vid).1.slp.length + 3 * rest.length + 1) ^ lohreyPolyDeg + Dmax) ≤
               rest.length * (17 + lohreyPolyCoeff * Smax ^ lohreyPolyDeg + Dmax) := by
      apply Nat.mul_le_mul_left rest.length
      have := Nat.mul_le_mul_left lohreyPolyCoeff hp2
      omega
    have hadd_mul : (rest.length + 1) * (17 + lohreyPolyCoeff * Smax ^ lohreyPolyDeg + Dmax) =
                    rest.length * (17 + lohreyPolyCoeff * Smax ^ lohreyPolyDeg + Dmax) +
                    (17 + lohreyPolyCoeff * Smax ^ lohreyPolyDeg + Dmax) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons]
    dsimp only [Smax] at hadd_mul hm1 hm2
    omega



/-! ============================================================================
    SECTION 6: Canonical `RLEDyadic` Representation, Exact `O(1)` Power-Run
               Skipping (`x_0^M`, `X_0^M`, `x_1^M`, `X_1^M`, `F_c^M`, `F_c^{-M}`),
               & Exact `O(1)` `TopSign` Comparison (100% ZERO `Classical.choice`!)
    ============================================================================ -/

abbrev DyadPos : Type := PosRat

private theorem rle_nat_beq_self (n : Nat) : (n == n) = true := beq_iff_eq.mpr rfl

private theorem rle_list_replicate_add {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

def fracPosVal : List Bool → DyadPos
  | [] => PosRat.one
  | false :: rest => PosRat.half (fracPosVal rest)
  | true :: rest => PosRat.half (PosRat.addNat 1 (fracPosVal rest))

def halfPow : Nat → DyadPos → DyadPos
  | 0, x => x
  | k + 1, x => PosRat.half (halfPow k x)

theorem halfPow_add (a b : Nat) (x : DyadPos) :
    halfPow (a + b) x = halfPow a (halfPow b x) := by
  induction a with
  | zero => simp [halfPow]
  | succ k ih => rw [Nat.succ_add]; simp only [halfPow, ih]

theorem fracPosVal_le_one (bs : List Bool) : fracPosVal bs ≤ PosRat.one := by
  induction bs with
  | nil => exact PosRat.le_refl _
  | cons b tl ih =>
    cases b with
    | false =>
      change PosRat.half (fracPosVal tl) ≤ PosRat.one
      have h1 : PosRat.half (fracPosVal tl) ≤ PosRat.half PosRat.one := PosRat.half_le_half.mpr ih
      have h2 : PosRat.half PosRat.one ≤ PosRat.one := by
        rw [PosRat.half_one]; change decide (1 * 1 ≤ 1 * 2) = true; decide
      exact PosRat.le_trans h1 h2
    | true =>
      change PosRat.half (PosRat.addNat 1 (fracPosVal tl)) ≤ PosRat.one
      rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_one, ← PosRat.addNat_one_one]
      exact (PosRat.addNat_le_addNat 1).mpr ih

theorem fracPosVal_eq_one_iff (bs : List Bool) :
    fracPosVal bs = PosRat.one ↔ bs.all (fun b => b) = true := by
  induction bs with
  | nil => simp [fracPosVal]
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [List.all_cons, Bool.false_and, Bool.false_eq_true, iff_false]
      intro h
      have hle : PosRat.half (fracPosVal tl) ≤ PosRat.halfOne := by
        rw [← PosRat.half_one]; exact PosRat.half_le_half.mpr (fracPosVal_le_one tl)
      change PosRat.half (fracPosVal tl) = PosRat.one at h
      rw [h] at hle
      have hlt : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
      exact (PosRat.lt_iff_not_le.mp hlt) hle
    | true =>
      simp only [List.all_cons, Bool.true_and, ← ih]
      change PosRat.half (PosRat.addNat 1 (fracPosVal tl)) = PosRat.one ↔ fracPosVal tl = PosRat.one
      constructor
      · intro h
        have h1 := congrArg PosRat.double h
        rw [PosRat.double_half, PosRat.double_one, ← PosRat.addNat_one_one] at h1
        have h2 := congrArg PosRat.subOne h1
        rwa [PosRat.subOne_addNat_one, PosRat.subOne_addNat_one] at h2
      · intro h; rw [h, PosRat.addNat_one_one, ← PosRat.double_one, PosRat.half_double]

theorem fracPosVal_replicate_true (m : Nat) :
    fracPosVal (List.replicate m true) = PosRat.one := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change PosRat.half (PosRat.addNat 1 (fracPosVal (List.replicate k true))) = PosRat.one
    rw [ih, PosRat.addNat_one_one, ← PosRat.double_one, PosRat.half_double]

theorem fracPosVal_replicate_false (m : Nat) (bs : List Bool) :
    fracPosVal (List.replicate m false ++ bs) = halfPow m (fracPosVal bs) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change PosRat.half (fracPosVal (List.replicate k false ++ bs)) = PosRat.half (halfPow k (fracPosVal bs))
    rw [ih]

theorem fracPosVal_congr_append {p q1 q2 : List Bool} (h : fracPosVal q1 = fracPosVal q2) :
    fracPosVal (p ++ q1) = fracPosVal (p ++ q2) := by
  induction p with
  | nil => exact h
  | cons b tl ih =>
    cases b with
    | false => exact congrArg PosRat.half ih
    | true => exact congrArg (fun x => PosRat.half (PosRat.addNat 1 x)) ih

/-- **Canonical RLE-Encoded Dyadic Point (`RLEDyadic`)**:
    Represents `slot + fracPosVal (expandRuns runs) ∈ (slot, slot + 1]`. -/
structure RLEDyadic where
  slot : Nat
  runs : List (Bool × Nat)
  deriving DecidableEq, Repr

def rleOne : RLEDyadic := ⟨0, []⟩
def rleHalf : RLEDyadic := ⟨0, [(false, 1)]⟩

def rleStackDepth (x : RLEDyadic) : Nat := x.runs.length

def rleRawBitDepthList : List (Bool × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m + rleRawBitDepthList rest

def rleRawBitDepth (x : RLEDyadic) : Nat := rleRawBitDepthList x.runs

def rleLead1Depth (x : RLEDyadic) : Nat :=
  if 0 < x.slot then 0
  else match x.runs with
    | [] => 0
    | (true, m) :: _ => m + 1
    | (false, _) :: _ => 1

def expandRuns : List (Bool × Nat) → List Bool
  | [] => []
  | (b, m) :: rest => List.replicate m b ++ expandRuns rest

theorem expandRuns_append (a b : List (Bool × Nat)) :
    expandRuns (a ++ b) = expandRuns a ++ expandRuns b := by
  induction a with
  | nil => rfl
  | cons r tl ih =>
    rcases r with ⟨bit, m⟩
    simp only [List.cons_append, expandRuns, ih, List.append_assoc]

def evalRLEDyadic (x : RLEDyadic) : DyadPos :=
  PosRat.addNat x.slot (fracPosVal (expandRuns x.runs))

/-- Canonical RLE invariant: every run has length `> 0`, adjacent runs alternate bits,
    and if nonempty the last run has bit `false` (no redundant trailing `true` runs). -/
def RunsCanonical : List (Bool × Nat) → Prop
  | [] => True
  | [(b, m)] => 0 < m ∧ b = false
  | (b1, m1) :: (b2, m2) :: rest => 0 < m1 ∧ b1 ≠ b2 ∧ RunsCanonical ((b2, m2) :: rest)

def RLEDyadic.WF (x : RLEDyadic) : Prop := RunsCanonical x.runs

theorem rleOne_wf : rleOne.WF := trivial
theorem rleOne_eval : evalRLEDyadic rleOne = PosRat.one := PosRat.addNat_zero PosRat.one

theorem rleHalf_wf : rleHalf.WF := ⟨by decide, rfl⟩
theorem rleHalf_eval : evalRLEDyadic rleHalf = PosRat.halfOne := by
  change PosRat.addNat 0 (PosRat.half PosRat.one) = PosRat.halfOne
  rw [PosRat.addNat_zero, PosRat.half_one]

theorem runsCanonical_nonempty_has_false :
    ∀ {rs : List (Bool × Nat)}, RunsCanonical rs → rs ≠ [] →
      (expandRuns rs).all (fun b => b) = false
  | [], _, hne => False.elim (hne rfl)
  | [(b, m)], hwf, _ => by
    rcases hwf with ⟨hm, rfl⟩
    cases m with
    | zero => omega
    | succ k => simp [expandRuns, List.replicate_succ]
  | (b1, m1) :: (b2, m2) :: rest, hwf, _ => by
    rcases hwf with ⟨_, _, hrest⟩
    have ih := runsCanonical_nonempty_has_false hrest (by simp)
    change (List.replicate m1 b1 ++ expandRuns ((b2, m2) :: rest)).all (fun b => b) = false
    rw [List.all_append, ih, Bool.and_false]

/-- **`O(1)` `TopSign` Comparison on Canonical `RLEDyadic`**:
    Inspects ONLY `0 < x.slot` and whether `x.runs` is empty — completely independent of ALL run exponents `M`. -/
def rleCompareToOne (x : RLEDyadic) : Int :=
  if 0 < x.slot then 1
  else match x.runs with
    | [] => 0
    | _ :: _ => -1

def rleTopSign (x : RLEDyadic) : Bool := decide (0 < x.slot)

/-- **Headline Theorem 6.1 (`theorem_rle_compareToOne_exact` — `O(1)` Exact `TopSign`, ZERO `Classical.choice`!)** -/
theorem theorem_rle_compareToOne_exact (x : RLEDyadic) (hx : x.WF) :
    (rleCompareToOne x = 1 ↔ PosRat.one < evalRLEDyadic x) ∧
    (rleCompareToOne x = 0 ↔ evalRLEDyadic x = PosRat.one) ∧
    (rleCompareToOne x = -1 ↔ evalRLEDyadic x < PosRat.one) ∧
    (rleTopSign x = true ↔ PosRat.one < evalRLEDyadic x) := by
  unfold rleCompareToOne rleTopSign evalRLEDyadic
  by_cases hp : 0 < x.slot
  · have hgt : PosRat.one < PosRat.addNat x.slot (fracPosVal (expandRuns x.runs)) := by
      have hk : x.slot = 1 + (x.slot - 1) := by omega
      rw [hk, ← PosRat.addNat_add]
      exact PosRat.one_lt_addNat_one _
    refine ⟨⟨fun _ => hgt, fun _ => by rw [if_pos hp]⟩,
            ⟨fun h => by rw [if_pos hp] at h; omega, fun h => False.elim (PosRat.lt_irrefl _ (h ▸ hgt))⟩,
            ⟨fun h => by rw [if_pos hp] at h; omega, fun h => False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans h hgt))⟩,
            ⟨fun _ => hgt, fun _ => decide_eq_true hp⟩⟩
  · have hz : x.slot = 0 := by omega
    cases hr : x.runs with
    | nil =>
      have hev : PosRat.addNat x.slot (fracPosVal (expandRuns [])) = PosRat.one := by
        rw [hz, PosRat.addNat_zero]; rfl
      rw [hev]
      have hcmp : (if 0 < x.slot then (1 : Int) else match ([] : List (Bool × Nat)) with | [] => 0 | _ :: _ => -1) = 0 := by
        rw [if_neg hp]
      have hts : decide (0 < x.slot) = false := decide_eq_false hp
      rw [hcmp, hts]
      refine ⟨⟨fun h => False.elim (by omega), fun h => False.elim (PosRat.lt_irrefl _ h)⟩,
              ⟨fun _ => rfl, fun _ => rfl⟩,
              ⟨fun h => False.elim (by omega), fun h => False.elim (PosRat.lt_irrefl _ h)⟩,
              ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (PosRat.lt_irrefl _ h)⟩⟩
    | cons hd tl =>
      have hwf' : RunsCanonical (hd :: tl) := hr ▸ hx
      have hfalse := runsCanonical_nonempty_has_false hwf' (by simp)
      have hne : fracPosVal (expandRuns (hd :: tl)) ≠ PosRat.one := fun h => by
        have ht := (fracPosVal_eq_one_iff _).mp h
        rw [hfalse] at ht; cases ht
      have hlt : fracPosVal (expandRuns (hd :: tl)) < PosRat.one :=
        PosRat.lt_of_le_of_ne (fracPosVal_le_one _) hne
      have hev : PosRat.addNat x.slot (fracPosVal (expandRuns (hd :: tl))) = fracPosVal (expandRuns (hd :: tl)) := by
        rw [hz, PosRat.addNat_zero]
      rw [hev]
      have hcmp : (if 0 < x.slot then (1 : Int) else match hd :: tl with | [] => 0 | _ :: _ => -1) = -1 := by
        rw [if_neg hp]
      have hts : decide (0 < x.slot) = false := decide_eq_false hp
      rw [hcmp, hts]
      refine ⟨⟨fun h => False.elim (by omega), fun h => False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans hlt h))⟩,
              ⟨fun h => False.elim (by omega), fun h => False.elim (hne h)⟩,
              ⟨fun _ => hlt, fun _ => rfl⟩,
              ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans hlt h))⟩⟩

/-! ### Part 6.2: Canonical `O(1)` Run Primitives & Exact Soundness of `x_0, X_0, x_1, X_1, F_c, F_c⁻¹` -/

def rlePush (b : Bool) (m : Nat) (rs : List (Bool × Nat)) : List (Bool × Nat) :=
  if m == 0 then rs
  else match rs with
    | [] => if b then [] else [(false, m)]
    | (b0, k) :: rest =>
      if b == b0 then (b0, k + m) :: rest
      else (b, m) :: (b0, k) :: rest

theorem rlePush_wf (b : Bool) (m : Nat) (rs : List (Bool × Nat)) (hrs : RunsCanonical rs) :
    RunsCanonical (rlePush b m rs) := by
  unfold rlePush
  cases hm : (m == 0) with
  | true => simp only [↓reduceIte]; exact hrs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmp : 0 < m := by
      cases m with | zero => exact False.elim (Bool.noConfusion hm) | succ _ => exact Nat.succ_pos _
    cases rs with
    | nil =>
      cases b with
      | true => trivial
      | false => exact ⟨hmp, rfl⟩
    | cons r rest =>
      rcases r with ⟨b0, k⟩
      dsimp only
      cases hbb : (b == b0) with
      | true =>
        rw [if_pos rfl]
        cases rest with
        | nil => rcases hrs with ⟨hk, hb0⟩; exact ⟨by omega, hb0⟩
        | cons r2 rest2 =>
          rcases r2 with ⟨b2, k2⟩
          rcases hrs with ⟨hk, hne, hrc⟩
          exact ⟨by omega, hne, hrc⟩
      | false =>
        rw [if_neg Bool.false_ne_true]
        have hne : b ≠ b0 := by intro h; subst h; simp at hbb
        exact ⟨hmp, hne, hrs⟩

theorem fracPosVal_rlePush (b : Bool) (m : Nat) (rs : List (Bool × Nat)) :
    fracPosVal (expandRuns (rlePush b m rs)) = fracPosVal (List.replicate m b ++ expandRuns rs) := by
  unfold rlePush
  cases hm : (m == 0) with
  | true =>
    have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp at hm
    subst hm0; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases rs with
    | nil =>
      cases b with
      | true => simp [expandRuns, fracPosVal, fracPosVal_replicate_true]
      | false => simp [expandRuns]
    | cons r rest =>
      rcases r with ⟨b0, k⟩
      dsimp only
      cases hbb : (b == b0) with
      | true =>
        have hbeq : b = b0 := by cases b <;> cases b0 <;> simp at hbb ⊢
        subst hbeq
        rw [if_pos rfl]
        simp only [expandRuns]
        rw [Nat.add_comm k m, rle_list_replicate_add, List.append_assoc]
      | false =>
        rw [if_neg Bool.false_ne_true]; rfl

def rleDecRun (b : Bool) (k : Nat) (rest : List (Bool × Nat)) : List (Bool × Nat) :=
  if k ≤ 1 then rest else (b, k - 1) :: rest

private theorem rleDecRun_wf (b : Bool) (k : Nat) (rest : List (Bool × Nat))
    (h : RunsCanonical ((b, k) :: rest)) : RunsCanonical (rleDecRun b k rest) := by
  unfold rleDecRun
  by_cases hk : k ≤ 1
  · rw [if_pos hk]
    cases rest with
    | nil => trivial
    | cons _ _ => exact h.2.2
  · rw [if_neg hk]
    cases rest with
    | nil => rcases h with ⟨_, hb⟩; exact ⟨by omega, hb⟩
    | cons r2 rest2 =>
      rcases r2 with ⟨b2, k2⟩
      rcases h with ⟨_, hne, hrc⟩
      exact ⟨by omega, hne, hrc⟩

private theorem expandRuns_decRun (b : Bool) (k : Nat) (rest : List (Bool × Nat)) (hk : 0 < k) :
    expandRuns ((b, k) :: rest) = b :: expandRuns (rleDecRun b k rest) := by
  unfold rleDecRun
  by_cases h1 : k ≤ 1
  · have hk1 : k = 1 := by omega
    subst hk1; rw [if_pos (Nat.le_refl 1)]; simp [expandRuns]
  · rw [if_neg h1]
    have hkeq : k = (k - 1) + 1 := by omega
    have hrep : List.replicate k b = b :: List.replicate (k - 1) b := by
      calc List.replicate k b = List.replicate ((k - 1) + 1) b := by rw [← hkeq]
        _ = b :: List.replicate (k - 1) b := List.replicate_succ
    change List.replicate k b ++ expandRuns rest = b :: (List.replicate (k - 1) b ++ expandRuns rest)
    rw [hrep, List.cons_append]

def rleX0 (x : RLEDyadic) : RLEDyadic :=
  if 0 < x.slot then ⟨x.slot + 1, x.runs⟩
  else match x.runs with
    | [] => ⟨1, []⟩
    | (false, k) :: rest => ⟨0, rleDecRun false k rest⟩
    | (true, k) :: rest => ⟨1, rleDecRun true k rest⟩

def rleX0Inv (x : RLEDyadic) : RLEDyadic :=
  match x.slot with
  | 0 => ⟨0, rlePush false 1 x.runs⟩
  | 1 => ⟨0, rlePush true 1 x.runs⟩
  | s + 2 => ⟨s + 1, x.runs⟩

def rleX1 (x : RLEDyadic) : RLEDyadic :=
  match x.slot with
  | 0 => x
  | s + 1 => let y := rleX0 ⟨s, x.runs⟩; ⟨y.slot + 1, y.runs⟩

def rleX1Inv (x : RLEDyadic) : RLEDyadic :=
  match x.slot with
  | 0 => x
  | s + 1 => let y := rleX0Inv ⟨s, x.runs⟩; ⟨y.slot + 1, y.runs⟩

def fcHomeo : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) genX) genX

def rleFc (x : RLEDyadic) : RLEDyadic := rleX0Inv (rleX0Inv (rleX1 (rleX0 x)))
def rleFcInv (x : RLEDyadic) : RLEDyadic := rleX0Inv (rleX1Inv (rleX0 (rleX0 x)))

theorem rleX0_wf (x : RLEDyadic) (hx : x.WF) : (rleX0 x).WF := by
  unfold rleX0
  by_cases hp : 0 < x.slot
  · rw [if_pos hp]; exact hx
  · rw [if_neg hp]
    cases hr : x.runs with
    | nil => trivial
    | cons r rest =>
      rcases r with ⟨b, k⟩
      have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
      cases b with
      | false => exact rleDecRun_wf false k rest hwf
      | true => exact rleDecRun_wf true k rest hwf

theorem rleX0_exact (x : RLEDyadic) (hx : x.WF) :
    evalRLEDyadic (rleX0 x) = genx.fwd (evalRLEDyadic x) := by
  unfold rleX0 evalRLEDyadic genx; dsimp only
  by_cases hp : 0 < x.slot
  · rw [if_pos hp]
    have hgt : PosRat.one < PosRat.addNat x.slot (fracPosVal (expandRuns x.runs)) := by
      have hk : x.slot = 1 + (x.slot - 1) := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt), PosRat.addNat_add, Nat.add_comm 1 x.slot]
  · have hz : x.slot = 0 := by omega
    rw [if_neg hp, hz, PosRat.addNat_zero]
    rw [if_pos (fracPosVal_le_one _)]
    cases hr : x.runs with
    | nil =>
      change PosRat.addNat 1 PosRat.one = PosRat.double PosRat.one
      rw [PosRat.addNat_one_one, PosRat.double_one]
    | cons r rest =>
      rcases r with ⟨b, k⟩
      have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
      have hkpos : 0 < k := by
        cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
      rw [expandRuns_decRun b k rest hkpos]
      cases b with
      | false =>
        dsimp only; rw [PosRat.addNat_zero]
        change fracPosVal _ = PosRat.double (PosRat.half (fracPosVal _))
        rw [PosRat.double_half]
      | true =>
        dsimp only
        change PosRat.addNat 1 (fracPosVal _) = PosRat.double (PosRat.half (PosRat.addNat 1 (fracPosVal _)))
        rw [PosRat.double_half]

theorem rleX0Inv_wf (x : RLEDyadic) (hx : x.WF) : (rleX0Inv x).WF := by
  unfold rleX0Inv
  cases x.slot with
  | zero => exact rlePush_wf false 1 x.runs hx
  | succ s =>
    cases s with
    | zero => exact rlePush_wf true 1 x.runs hx
    | succ _ => exact hx

theorem rleX0Inv_exact (x : RLEDyadic) :
    evalRLEDyadic (rleX0Inv x) = genX.fwd (evalRLEDyadic x) := by
  rcases x with ⟨slot, runs⟩
  unfold rleX0Inv evalRLEDyadic genX PosHomeo.inv genx; dsimp only
  cases slot with
  | zero =>
    rw [PosRat.addNat_zero, PosRat.addNat_zero]
    have hle : fracPosVal (expandRuns runs) ≤ PosRat.two :=
      PosRat.le_trans (fracPosVal_le_one _) (PosRat.le_of_lt PosRat.one_lt_two)
    rw [if_pos hle, fracPosVal_rlePush]; rfl
  | succ s =>
    cases s with
    | zero =>
      rw [PosRat.addNat_zero]
      have hle : PosRat.addNat 1 (fracPosVal (expandRuns runs)) ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]
        exact (PosRat.addNat_le_addNat 1).mpr (fracPosVal_le_one _)
      rw [if_pos hle, fracPosVal_rlePush]; rfl
    | succ s' =>
      dsimp only
      have hgt : PosRat.two < PosRat.addNat (s' + 2) (fracPosVal (expandRuns runs)) := by
        have h1 : PosRat.one < PosRat.addNat (s' + 1) (fracPosVal (expandRuns runs)) := by
          have hk : s' + 1 = 1 + s' := by omega
          rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
        have hk2 : s' + 2 = 1 + (s' + 1) := by omega
        rw [hk2, ← PosRat.addNat_add]
        exact PosRat.two_lt_addNat_one_of_one_lt h1
      rw [if_neg (PosRat.lt_iff_not_le.mp hgt)]
      have hk2 : s' + 1 + 1 = 1 + (s' + 1) := by omega
      have hsub : (PosRat.addNat (s' + 1 + 1) (fracPosVal (expandRuns runs))).subOne =
                  PosRat.addNat (s' + 1) (fracPosVal (expandRuns runs)) := by
        rw [hk2, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
      exact hsub.symm

theorem rleX1_wf (x : RLEDyadic) (hx : x.WF) : (rleX1 x).WF := by
  unfold rleX1
  cases x.slot with
  | zero => exact hx
  | succ s => exact rleX0_wf ⟨s, x.runs⟩ hx

theorem rleX1_exact (x : RLEDyadic) (hx : x.WF) :
    evalRLEDyadic (rleX1 x) = (liftHomeo genx).fwd (evalRLEDyadic x) := by
  rcases x with ⟨slot, runs⟩
  unfold rleX1 liftHomeo evalRLEDyadic; dsimp only
  cases slot with
  | zero => rw [PosRat.addNat_zero, if_pos (fracPosVal_le_one _)]
  | succ s =>
    dsimp only
    have hgt : PosRat.one < PosRat.addNat (s + 1) (fracPosVal (expandRuns runs)) := by
      have hk : s + 1 = 1 + s := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt)]
    have hsub : PosRat.subOne (PosRat.addNat (s + 1) (fracPosVal (expandRuns runs))) =
                PosRat.addNat s (fracPosVal (expandRuns runs)) := by
      have hk : s + 1 = 1 + s := by omega
      rw [hk, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
    rw [hsub]
    have hstep := rleX0_exact ⟨s, runs⟩ hx
    unfold evalRLEDyadic at hstep; dsimp only at hstep
    rw [← hstep, PosRat.addNat_add, Nat.add_comm 1]

theorem rleX1Inv_wf (x : RLEDyadic) (hx : x.WF) : (rleX1Inv x).WF := by
  unfold rleX1Inv
  cases x.slot with
  | zero => exact hx
  | succ s => exact rleX0Inv_wf ⟨s, x.runs⟩ hx

theorem rleX1Inv_exact (x : RLEDyadic) :
    evalRLEDyadic (rleX1Inv x) = (liftHomeo genX).fwd (evalRLEDyadic x) := by
  rcases x with ⟨slot, runs⟩
  unfold rleX1Inv liftHomeo evalRLEDyadic; dsimp only
  cases slot with
  | zero => rw [PosRat.addNat_zero, if_pos (fracPosVal_le_one _)]
  | succ s =>
    dsimp only
    have hgt : PosRat.one < PosRat.addNat (s + 1) (fracPosVal (expandRuns runs)) := by
      have hk : s + 1 = 1 + s := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt)]
    have hsub : PosRat.subOne (PosRat.addNat (s + 1) (fracPosVal (expandRuns runs))) =
                PosRat.addNat s (fracPosVal (expandRuns runs)) := by
      have hk : s + 1 = 1 + s := by omega
      rw [hk, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
    rw [hsub]
    have hstep := rleX0Inv_exact ⟨s, runs⟩
    unfold evalRLEDyadic at hstep; dsimp only at hstep
    rw [← hstep, PosRat.addNat_add, Nat.add_comm 1]

theorem rleFc_wf (x : RLEDyadic) (hx : x.WF) : (rleFc x).WF :=
  rleX0Inv_wf _ (rleX0Inv_wf _ (rleX1_wf _ (rleX0_wf x hx)))

theorem rleFc_exact (x : RLEDyadic) (hx : x.WF) :
    evalRLEDyadic (rleFc x) = fcHomeo.fwd (evalRLEDyadic x) := by
  unfold rleFc fcHomeo PosHomeo.comp; dsimp only
  rw [rleX0Inv_exact, rleX0Inv_exact, rleX1_exact _ (rleX0_wf x hx), rleX0_exact x hx]

theorem rleFcInv_wf (x : RLEDyadic) (hx : x.WF) : (rleFcInv x).WF :=
  rleX0Inv_wf _ (rleX1Inv_wf _ (rleX0_wf _ (rleX0_wf x hx)))

theorem rleFcInv_exact (x : RLEDyadic) (hx : x.WF) :
    evalRLEDyadic (rleFcInv x) = fcHomeo.bwd (evalRLEDyadic x) := by
  unfold rleFcInv fcHomeo PosHomeo.comp; dsimp only
  rw [rleX0Inv_exact, rleX1Inv_exact, rleX0_exact _ (rleX0_wf x hx), rleX0_exact x hx]
  rfl

/-! ### Part 6.3: `O(1)` Power-Run Skipping (`x_0^M`, `X_0^M`, `x_1^M`, `X_1^M`, `F_c^M`, `F_c^{-M}`) -/

def iterPosHomeo (h : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterPosHomeo h k) h

theorem iterPosHomeo_add (h : PosHomeo) (a b : Nat) (x : PosRat) :
    (iterPosHomeo h (a + b)).fwd x = (iterPosHomeo h b).fwd ((iterPosHomeo h a).fwd x) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    change h.fwd ((iterPosHomeo h (a + k)).fwd x) = h.fwd ((iterPosHomeo h k).fwd ((iterPosHomeo h a).fwd x))
    rw [ih]

def rleX0Pow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  if M == 0 then x
  else if 0 < x.slot then ⟨x.slot + M, x.runs⟩
  else match x.runs with
    | [] => ⟨M, []⟩
    | (true, k) :: rest => ⟨M, rleDecRun true k rest⟩
    | (false, k) :: rest =>
      if M < k then ⟨0, (false, k - M) :: rest⟩
      else if M == k then ⟨0, rest⟩
      else match rest with
        | [] => ⟨M - k, []⟩
        | (b2, k2) :: rest2 => ⟨M - k, rleDecRun b2 k2 rest2⟩

def rleX0InvPow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  if M == 0 then x
  else if M + 1 ≤ x.slot then ⟨x.slot - M, x.runs⟩
  else if 1 ≤ x.slot then
    let rem := M - (x.slot - 1)
    ⟨0, rlePush false (rem - 1) (rlePush true 1 x.runs)⟩
  else ⟨0, rlePush false M x.runs⟩

def rleX1Pow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  match x.slot with
  | 0 => x
  | s + 1 => let y := rleX0Pow M ⟨s, x.runs⟩; ⟨y.slot + 1, y.runs⟩

def rleX1InvPow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  match x.slot with
  | 0 => x
  | s + 1 => let y := rleX0InvPow M ⟨s, x.runs⟩; ⟨y.slot + 1, y.runs⟩

def rleFcPow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  if M == 0 || 0 < x.slot then x
  else match x.runs with
    | [] => ⟨0, []⟩
    | (false, k) :: rest => ⟨0, (false, k + M) :: rest⟩
    | (true, k) :: rest =>
      if M + 1 ≤ k then ⟨0, (true, k - M) :: rest⟩
      else match rest with
        | [] => ⟨0, []⟩
        | (false, k2) :: rest2 =>
          let rem := M - (k - 1)
          ⟨0, rlePush false rem (rlePush true 1 (rleDecRun false k2 rest2))⟩
        | (true, _) :: _ => x

def rleFcInvPow (M : Nat) (x : RLEDyadic) : RLEDyadic :=
  if M == 0 || 0 < x.slot then x
  else match x.runs with
    | [] => ⟨0, []⟩
    | (true, k) :: rest => ⟨0, (true, k + M) :: rest⟩
    | (false, k) :: rest =>
      if M + 1 ≤ k then ⟨0, (false, k - M) :: rest⟩
      else
        let rem := M - (k - 1)
        match rest with
        | [] => ⟨0, [(true, rem), (false, 1)]⟩
        | (true, k2) :: rest2 =>
          ⟨0, rlePush true rem (rlePush false 1 (rleDecRun true k2 rest2))⟩
        | (false, _) :: _ => x

theorem rleX0Pow_succ (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    rleX0Pow (M + 1) x = rleX0 (rleX0Pow M x) := by
  cases M with
  | zero =>
    unfold rleX0Pow rleX0
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    by_cases hp : 0 < x.slot
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      cases hr : x.runs with
      | nil => rfl
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | true => rfl
        | false =>
          have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
          dsimp only
          by_cases h1 : 1 < k
          · rw [if_pos h1]; unfold rleDecRun; rw [if_neg (by omega)]
          · have hk1 : k = 1 := by omega
            subst hk1; rw [if_neg (by omega), if_pos rfl]; unfold rleDecRun; rw [if_pos (by omega)]
  | succ m =>
    unfold rleX0Pow rleX0
    have hne1 : (m + 1 == 0) = false := rfl
    have hne2 : (m + 1 + 1 == 0) = false := rfl
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : 0 < x.slot
    · simp only [hp, ↓reduceIte]
      have hp2 : 0 < x.slot + (m + 1) := by omega
      rw [if_pos hp2]; rfl
    · simp only [hp, ↓reduceIte]
      cases hr : x.runs with
      | nil => dsimp only; rw [if_pos (Nat.succ_pos m)]
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | true => dsimp only; rw [if_pos (Nat.succ_pos m)]
        | false =>
          dsimp only
          by_cases hlt : m + 1 < k
          · rw [if_pos hlt]
            by_cases hlt2 : m + 2 < k
            · rw [if_pos hlt2]; dsimp only
              rw [if_neg (by omega)]; unfold rleDecRun; rw [if_neg (by omega)]; rfl
            · have hkeq : k = m + 2 := by omega
              subst hkeq
              have hbe : (m + 1 + 1 == m + 2) = true := beq_iff_eq.mpr rfl
              rw [if_neg (by omega), if_pos hbe]; dsimp only
              rw [if_neg (by omega)]; unfold rleDecRun; rw [if_pos (by omega)]
          · by_cases heq : m + 1 = k
            · subst heq
              have hbe1 : (m + 1 == m + 1) = true := rle_nat_beq_self _
              have hbe2 : (m + 1 + 1 == m + 1) = false := beq_false_of_ne (by omega)
              rw [if_neg (by omega : ¬ (m + 1 + 1 < m + 1)), if_neg (by rw [hbe2]; exact Bool.false_ne_true),
                  if_neg (by omega : ¬ (m + 1 < m + 1)), if_pos hbe1]
              dsimp only
              rw [if_neg (by omega)]
              have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
              rw [hsub]
              cases rest with
              | nil => rfl
              | cons r2 rest2 =>
                rcases r2 with ⟨b2, k2⟩
                have hb2 : b2 = true := by
                  rcases hwf with ⟨_, hne, _⟩
                  cases b2 with | true => rfl | false => exact False.elim (hne rfl)
                subst hb2; rfl
            · have hklt : k < m + 1 := by omega
              have hlt2 : ¬ (m + 1 + 1 < k) := by omega
              have hbe1 : (m + 1 == k) = false := beq_false_of_ne heq
              have hbe2 : (m + 1 + 1 == k) = false := beq_false_of_ne (by omega)
              simp only [hlt, hlt2, hbe1, hbe2, Bool.false_eq_true, ↓reduceIte]
              cases rest with
              | nil => dsimp only; rw [if_pos (by omega)]; congr 1; omega
              | cons r2 rest2 =>
                rcases r2 with ⟨b2, k2⟩
                dsimp only; rw [if_pos (by omega)]; congr 1; omega

theorem rleX0Pow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleX0Pow M x).WF ∧ evalRLEDyadic (rleX0Pow M x) = (iterPosHomeo genx M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [rleX0Pow_succ m x hx]
    exact ⟨rleX0_wf _ ih.1, by rw [rleX0_exact _ ih.1, ih.2]; rfl⟩

private theorem rlePush_false_combine (a b : Nat) (rs : List (Bool × Nat)) :
    rlePush false a (rlePush false b rs) = rlePush false (b + a) rs := by
  unfold rlePush
  cases ha : (a == 0) with
  | true =>
    have ha0 : a = 0 := by cases a with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion ha)
    subst ha0; rw [Nat.add_zero]; rfl
  | false =>
    cases hb : (b == 0) with
    | true =>
      have hb0 : b = 0 := by cases b with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion hb)
      subst hb0; rw [Nat.zero_add, ha]; simp only [Bool.false_eq_true, ↓reduceIte]
    | false =>
      have hba : (b + a == 0) = false := by
        cases a with | zero => exact False.elim (Bool.noConfusion ha) | succ a' => rw [Nat.add_succ]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hba]
      cases rs with
      | nil => simp only [show (false == false) = true from rfl, ↓reduceIte]
      | cons r rest =>
        rcases r with ⟨b0, k⟩
        cases b0 with
        | false => simp only [show (false == false) = true from rfl, ↓reduceIte]; rw [Nat.add_assoc]
        | true => rfl

theorem rleX0InvPow_succ (M : Nat) (x : RLEDyadic) :
    rleX0InvPow (M + 1) x = rleX0Inv (rleX0InvPow M x) := by
  cases M with
  | zero =>
    unfold rleX0InvPow rleX0Inv
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    cases hs : x.slot with
    | zero => rfl
    | succ s =>
      cases s with
      | zero => rfl
      | succ s' => rw [if_pos (by omega)]; rfl
  | succ m =>
    unfold rleX0InvPow rleX0Inv
    have hne1 : (m + 1 == 0) = false := rfl
    have hne2 : (m + 1 + 1 == 0) = false := rfl
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    by_cases hhi : m + 1 + 1 ≤ x.slot
    · rw [if_pos hhi]
      by_cases hhi2 : m + 1 + 1 + 1 ≤ x.slot
      · rw [if_pos hhi2]
        have hge2 : ∃ s', x.slot - (m + 1) = s' + 2 := ⟨x.slot - (m + 3), by omega⟩
        rcases hge2 with ⟨s', hs'⟩
        dsimp only; rw [hs']; congr 1; omega
      · rw [if_neg hhi2, if_pos (by omega)]
        have hs1 : x.slot - (m + 1) = 1 := by omega
        dsimp only; rw [hs1]
        have hrem : m + 1 + 1 - (x.slot - 1) - 1 = 0 := by omega
        rw [hrem]; rfl
    · rw [if_neg hhi, if_neg (by omega)]
      by_cases h1 : 1 ≤ x.slot
      · rw [if_pos h1, if_pos h1]; dsimp only
        rw [rlePush_false_combine]; congr 2; omega
      · rw [if_neg h1, if_neg h1]; dsimp only
        rw [rlePush_false_combine]

theorem rleX0InvPow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleX0InvPow M x).WF ∧ evalRLEDyadic (rleX0InvPow M x) = (iterPosHomeo genX M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [rleX0InvPow_succ m x]
    exact ⟨rleX0Inv_wf _ ih.1, by rw [rleX0Inv_exact, ih.2]; rfl⟩

theorem rleX1Pow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleX1Pow M x).WF ∧ evalRLEDyadic (rleX1Pow M x) = (iterPosHomeo (liftHomeo genx) M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero =>
    rcases x with ⟨slot, runs⟩
    unfold rleX1Pow rleX0Pow
    cases slot with
    | zero => exact ⟨hx, rfl⟩
    | succ s => exact ⟨hx, rfl⟩
  | succ m ih =>
    have hstep : rleX1Pow (m + 1) x = rleX1 (rleX1Pow m x) := by
      rcases x with ⟨slot, runs⟩
      unfold rleX1Pow rleX1
      cases slot with
      | zero => rfl
      | succ s => dsimp only; rw [rleX0Pow_succ m ⟨s, runs⟩ hx]
    rw [hstep]
    exact ⟨rleX1_wf _ ih.1, by rw [rleX1_exact _ ih.1, ih.2]; rfl⟩

theorem rleX1InvPow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleX1InvPow M x).WF ∧ evalRLEDyadic (rleX1InvPow M x) = (iterPosHomeo (liftHomeo genX) M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero =>
    rcases x with ⟨slot, runs⟩
    unfold rleX1InvPow rleX0InvPow
    cases slot with
    | zero => exact ⟨hx, rfl⟩
    | succ s => exact ⟨hx, rfl⟩
  | succ m ih =>
    have hstep : rleX1InvPow (m + 1) x = rleX1Inv (rleX1InvPow m x) := by
      rcases x with ⟨slot, runs⟩
      unfold rleX1InvPow rleX1Inv
      cases slot with
      | zero => rfl
      | succ s => dsimp only; rw [rleX0InvPow_succ m ⟨s, runs⟩]
    rw [hstep]
    exact ⟨rleX1Inv_wf _ ih.1, by rw [rleX1Inv_exact, ih.2]; rfl⟩

private theorem rleFc_cases_eval (x : RLEDyadic) (hx : x.WF) :
    (0 < x.slot → rleFc x = x) ∧
    (x.slot = 0 → x.runs = [] → rleFc x = ⟨0, []⟩) ∧
    (∀ k rest, x.slot = 0 → x.runs = (false, k) :: rest → rleFc x = ⟨0, (false, k + 1) :: rest⟩) ∧
    (∀ k rest, x.slot = 0 → x.runs = (true, k + 2) :: rest → rleFc x = ⟨0, (true, k + 1) :: rest⟩) ∧
    (∀ k2 rest2, x.slot = 0 → x.runs = (true, 1) :: (false, k2) :: rest2 →
      rleFc x = ⟨0, rlePush false 1 (rlePush true 1 (rleDecRun false k2 rest2))⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    rcases x with ⟨s, rs⟩; dsimp only at hp
    cases s with
    | zero => omega
    | succ s' =>
      change rleX0Inv (rleX0Inv (rleX1 (rleX0 ⟨s' + 1, rs⟩))) = ⟨s' + 1, rs⟩
      have h1 : rleX0 ⟨s' + 1, rs⟩ = ⟨s' + 2, rs⟩ := by unfold rleX0; simp
      have h2 : rleX1 ⟨s' + 2, rs⟩ = ⟨s' + 3, rs⟩ := by unfold rleX1 rleX0; simp
      rw [h1, h2]; rfl
  · intro hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr; decide
  · intro k rest hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    have hwf : RunsCanonical ((false, k) :: rest) := hx
    have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
    change rleX0Inv (rleX0Inv (rleX1 (rleX0 ⟨0, (false, k) :: rest⟩))) = ⟨0, (false, k + 1) :: rest⟩
    have h0 : rleX0 ⟨0, (false, k) :: rest⟩ = ⟨0, rleDecRun false k rest⟩ := rfl
    rw [h0]
    change RLEDyadic.mk 0 (rlePush false 1 (rlePush false 1 (rleDecRun false k rest))) =
           RLEDyadic.mk 0 ((false, k + 1) :: rest)
    rw [rlePush_false_combine]
    by_cases h1 : k ≤ 1
    · have hk1 : k = 1 := by omega
      subst hk1; unfold rleDecRun; rw [if_pos (Nat.le_refl 1)]
      unfold rlePush; simp only [beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons r2 rest2 =>
        rcases r2 with ⟨b2, k2⟩
        have hb2 : b2 = true := by
          rcases hwf with ⟨_, hne, _⟩
          cases b2 with | true => rfl | false => exact False.elim (hne rfl)
        subst hb2; rfl
    · unfold rleDecRun; rw [if_neg h1]
      unfold rlePush; simp only [beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, beq_self_eq_true]
      have hadd : k - 1 + (1 + 1) = k + 1 := by omega
      rw [hadd]
  · intro k rest hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    have hwf : RunsCanonical ((true, k + 2) :: rest) := hx
    change rleX0Inv (rleX0Inv (rleX1 (rleX0 ⟨0, (true, k + 2) :: rest⟩))) = ⟨0, (true, k + 1) :: rest⟩
    have h0 : rleX0 ⟨0, (true, k + 2) :: rest⟩ = ⟨1, (true, k + 1) :: rest⟩ := by
      unfold rleX0 rleDecRun; simp [show ¬ (k + 2 ≤ 1) by omega]
    have h1 : rleX1 ⟨1, (true, k + 1) :: rest⟩ = ⟨2, rleDecRun true (k + 1) rest⟩ := rfl
    rw [h0, h1]
    change RLEDyadic.mk 0 (rlePush true 1 (rleDecRun true (k + 1) rest)) =
           RLEDyadic.mk 0 ((true, k + 1) :: rest)
    by_cases hk0 : k = 0
    · subst hk0; unfold rleDecRun; rw [if_pos (Nat.le_refl 1)]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
      cases rest with
      | nil => exact False.elim (Bool.noConfusion hwf.2)
      | cons r2 rest2 =>
        rcases r2 with ⟨b2, k2⟩
        have hb2 : b2 = false := by
          rcases hwf with ⟨_, hne, _⟩
          cases b2 with | false => rfl | true => exact False.elim (hne rfl)
        subst hb2; rfl
    · unfold rleDecRun; rw [if_neg (by omega)]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, beq_self_eq_true]
      have hadd : k + 1 - 1 + 1 = k + 1 := by omega
      rw [hadd]
  · intro k2 rest2 hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    change rleX0Inv (rleX0Inv (rleX1 (rleX0 ⟨0, (true, 1) :: (false, k2) :: rest2⟩))) = _
    have h0 : rleX0 ⟨0, (true, 1) :: (false, k2) :: rest2⟩ = ⟨1, (false, k2) :: rest2⟩ := rfl
    have h1 : rleX1 ⟨1, (false, k2) :: rest2⟩ = ⟨1, rleDecRun false k2 rest2⟩ := rfl
    rw [h0, h1]; rfl

theorem rleFcPow_succ (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    rleFcPow (M + 1) x = rleFc (rleFcPow M x) := by
  have hfc := rleFc_cases_eval
  cases M with
  | zero =>
    unfold rleFcPow
    by_cases hp : 0 < x.slot
    · simp only [hp, decide_true, Bool.or_true, ↓reduceIte]
      exact ((hfc x hx).1 hp).symm
    · have hs : x.slot = 0 := by omega
      have h1f : (0 + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      have h0t : (0 == 0 || decide (0 < x.slot)) = true := rfl
      rw [h1f, h0t]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hr : x.runs with
      | nil => exact ((hfc x hx).2.1 hs hr).symm
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | false => exact ((hfc x hx).2.2.1 k rest hs hr).symm
        | true =>
          dsimp only
          by_cases hk2 : 2 ≤ k
          · rw [if_pos (by omega)]
            have hkeq : k = (k - 2) + 2 := by omega
            have hr' : x.runs = (true, (k - 2) + 2) :: rest := by rw [← hkeq]; exact hr
            rw [(hfc x hx).2.2.2.1 (k - 2) rest hs hr']
            have hsub : k - (0 + 1) = k - 2 + 1 := by omega
            rw [hsub]
          · rw [if_neg (by omega)]
            have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
            have hk1 : k = 1 := by omega
            subst hk1
            cases rest with
            | nil => exact False.elim (Bool.noConfusion hwf.2)
            | cons r2 rest2 =>
              rcases r2 with ⟨b2, k2⟩
              have hb2 : b2 = false := by
                rcases hwf with ⟨_, hne, _⟩
                cases b2 with | false => rfl | true => exact False.elim (hne rfl)
              subst hb2
              exact ((hfc x hx).2.2.2.2 k2 rest2 hs hr).symm
  | succ m =>
    unfold rleFcPow
    by_cases hp : 0 < x.slot
    · simp only [hp, decide_true, Bool.or_true, ↓reduceIte]
      exact ((hfc x hx).1 hp).symm
    · have hs : x.slot = 0 := by omega
      have hf1 : (m + 1 + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      have hf0 : (m + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      rw [hf1, hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hr : x.runs with
      | nil => exact ((hfc ⟨0, []⟩ rleOne_wf).2.1 rfl rfl).symm
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | false =>
          have hwf1 : RunsCanonical ((false, k + (m + 1)) :: rest) := by
            cases rest with
            | nil => rcases hwf with ⟨_, hb⟩; exact ⟨by omega, hb⟩
            | cons _ _ => rcases hwf with ⟨_, hne, hrc⟩; exact ⟨by omega, hne, hrc⟩
          rw [(hfc ⟨0, (false, k + (m + 1)) :: rest⟩ hwf1).2.2.1 (k + (m + 1)) rest rfl rfl]; rfl
        | true =>
          dsimp only
          by_cases hle : m + 1 + 1 ≤ k
          · rw [if_pos hle]
            by_cases hle2 : m + 1 + 1 + 1 ≤ k
            · rw [if_pos hle2]
              have hwf1 : RunsCanonical ((true, k - (m + 1)) :: rest) := by
                cases rest with
                | nil => exact False.elim (Bool.noConfusion hwf.2)
                | cons _ _ => rcases hwf with ⟨_, hne, hrc⟩; exact ⟨by omega, hne, hrc⟩
              have heq2 : k - (m + 1) = (k - (m + 3)) + 2 := by omega
              rw [(hfc ⟨0, (true, k - (m + 1)) :: rest⟩ hwf1).2.2.2.1 (k - (m + 3)) rest rfl (by rw [heq2])]
              have hsub : k - (m + 1 + 1) = k - (m + 3) + 1 := by omega
              rw [hsub]
            · have hkeq : k = m + 2 := by omega
              subst hkeq; rw [if_neg (by omega)]
              cases rest with
              | nil => exact False.elim (Bool.noConfusion hwf.2)
              | cons r2 rest2 =>
                rcases r2 with ⟨b2, k2⟩
                have hb2 : b2 = false := by
                  rcases hwf with ⟨_, hne, _⟩
                  cases b2 with | false => rfl | true => exact False.elim (hne rfl)
                subst hb2
                have hwf1 : RunsCanonical ((true, 1) :: (false, k2) :: rest2) := ⟨by decide, by decide, hwf.2.2⟩
                have hsub1 : m + 2 - (m + 1) = 1 := by omega
                have hrem : m + 1 + 1 - (m + 2 - 1) = 1 := by omega
                dsimp only; rw [hsub1, hrem]
                exact ((hfc ⟨0, (true, 1) :: (false, k2) :: rest2⟩ hwf1).2.2.2.2 k2 rest2 rfl rfl).symm
          · rw [if_neg hle, if_neg (by omega)]
            cases rest with
            | nil => exact False.elim (Bool.noConfusion hwf.2)
            | cons r2 rest2 =>
              rcases r2 with ⟨b2, k2⟩
              have hb2 : b2 = false := by
                rcases hwf with ⟨_, hne, _⟩
                cases b2 with | false => rfl | true => exact False.elim (hne rfl)
              subst hb2
              dsimp only
              have hkpos : 0 < k := hwf.1
              have hrempos : 0 < m + 1 - (k - 1) := by omega
              have hbasewf : RunsCanonical (rlePush true 1 (rleDecRun false k2 rest2)) :=
                rlePush_wf true 1 _ (rleDecRun_wf false k2 rest2 hwf.2.2)
              have hpushwf : RunsCanonical (rlePush false (m + 1 - (k - 1)) (rlePush true 1 (rleDecRun false k2 rest2))) :=
                rlePush_wf false _ _ hbasewf
              have hhead : ∃ c rest',
                  rlePush false (m + 1 - (k - 1)) (rlePush true 1 (rleDecRun false k2 rest2)) = (false, c) :: rest' ∧
                  rlePush false (m + 1 + 1 - (k - 1)) (rlePush true 1 (rleDecRun false k2 rest2)) = (false, c + 1) :: rest' := by
                have hrem_eq : m + 1 + 1 - (k - 1) = (m + 1 - (k - 1)) + 1 := by omega
                rw [hrem_eq, ← rlePush_false_combine 1 (m + 1 - (k - 1))]
                generalize rlePush true 1 (rleDecRun false k2 rest2) = q
                have hne0 : (m + 1 - (k - 1) == 0) = false := by
                  cases hm : m + 1 - (k - 1) with | zero => omega | succ _ => rfl
                cases q with
                | nil => refine ⟨m + 1 - (k - 1), [], by unfold rlePush; rw [hne0]; rfl, by unfold rlePush; rw [hne0]; rfl⟩
                | cons rq rqt =>
                  rcases rq with ⟨bq, kq⟩
                  cases bq with
                  | false => refine ⟨kq + (m + 1 - (k - 1)), rqt, by unfold rlePush; rw [hne0]; rfl, by unfold rlePush; rw [hne0]; rfl⟩
                  | true => refine ⟨m + 1 - (k - 1), (true, kq) :: rqt, by unfold rlePush; rw [hne0]; rfl, by unfold rlePush; rw [hne0]; rfl⟩
              rcases hhead with ⟨c, rest', h1, h2⟩
              rw [h1, h2]
              exact ((hfc ⟨0, (false, c) :: rest'⟩ (h1 ▸ hpushwf)).2.2.1 c rest' rfl rfl).symm

theorem rleFcPow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleFcPow M x).WF ∧ evalRLEDyadic (rleFcPow M x) = (iterPosHomeo fcHomeo M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [rleFcPow_succ m x hx]
    exact ⟨rleFc_wf _ ih.1, by rw [rleFc_exact _ ih.1, ih.2]; rfl⟩

private theorem rleFcInv_cases_eval (x : RLEDyadic) (hx : x.WF) :
    (0 < x.slot → rleFcInv x = x) ∧
    (x.slot = 0 → x.runs = [] → rleFcInv x = ⟨0, []⟩) ∧
    (∀ k rest, x.slot = 0 → x.runs = (true, k) :: rest → rleFcInv x = ⟨0, (true, k + 1) :: rest⟩) ∧
    (∀ k rest, x.slot = 0 → x.runs = (false, k + 2) :: rest → rleFcInv x = ⟨0, (false, k + 1) :: rest⟩) ∧
    (x.slot = 0 → x.runs = [(false, 1)] → rleFcInv x = ⟨0, [(true, 1), (false, 1)]⟩) ∧
    (∀ k2 rest2, x.slot = 0 → x.runs = (false, 1) :: (true, k2) :: rest2 →
      rleFcInv x = ⟨0, rlePush true 1 (rlePush false 1 (rleDecRun true k2 rest2))⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    rcases x with ⟨s, rs⟩; dsimp only at hp
    cases s with
    | zero => omega
    | succ s' =>
      change rleX0Inv (rleX1Inv (rleX0 (rleX0 ⟨s' + 1, rs⟩))) = ⟨s' + 1, rs⟩
      have h1 : rleX0 ⟨s' + 1, rs⟩ = ⟨s' + 2, rs⟩ := by unfold rleX0; simp
      have h2 : rleX0 ⟨s' + 2, rs⟩ = ⟨s' + 3, rs⟩ := by unfold rleX0; simp
      rw [h1, h2]; rfl
  · intro hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr; decide
  · intro k rest hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    have hwf : RunsCanonical ((true, k) :: rest) := hx
    have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
    change rleX0Inv (rleX1Inv (rleX0 (rleX0 ⟨0, (true, k) :: rest⟩))) = ⟨0, (true, k + 1) :: rest⟩
    have h1 : rleX0 ⟨0, (true, k) :: rest⟩ = ⟨1, rleDecRun true k rest⟩ := rfl
    have h2 : rleX0 ⟨1, rleDecRun true k rest⟩ = ⟨2, rleDecRun true k rest⟩ := by unfold rleX0; simp
    have h3 : rleX1Inv ⟨2, rleDecRun true k rest⟩ = ⟨1, rlePush true 1 (rleDecRun true k rest)⟩ := rfl
    rw [h1, h2, h3]
    change RLEDyadic.mk 0 (rlePush true 1 (rlePush true 1 (rleDecRun true k rest))) =
           RLEDyadic.mk 0 ((true, k + 1) :: rest)
    by_cases h1le : k ≤ 1
    · have hk1 : k = 1 := by omega
      subst hk1; unfold rleDecRun; rw [if_pos (Nat.le_refl 1)]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
      cases rest with
      | nil => exact False.elim (Bool.noConfusion hwf.2)
      | cons r2 rest2 =>
        rcases r2 with ⟨b2, k2⟩
        have hb2 : b2 = false := by
          rcases hwf with ⟨_, hne, _⟩
          cases b2 with | false => rfl | true => exact False.elim (hne rfl)
        subst hb2; rfl
    · unfold rleDecRun; rw [if_neg h1le]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, beq_self_eq_true]
      have hadd : k - 1 + 1 + 1 = k + 1 := by omega
      rw [hadd]
  · intro k rest hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    have hwf : RunsCanonical ((false, k + 2) :: rest) := hx
    change rleX0Inv (rleX1Inv (rleX0 (rleX0 ⟨0, (false, k + 2) :: rest⟩))) = ⟨0, (false, k + 1) :: rest⟩
    have h1 : rleX0 ⟨0, (false, k + 2) :: rest⟩ = ⟨0, (false, k + 1) :: rest⟩ := by
      unfold rleX0 rleDecRun; simp [show ¬ (k + 2 ≤ 1) by omega]
    have h2 : rleX0 ⟨0, (false, k + 1) :: rest⟩ = ⟨0, rleDecRun false (k + 1) rest⟩ := rfl
    rw [h1, h2]
    change RLEDyadic.mk 0 (rlePush false 1 (rleDecRun false (k + 1) rest)) =
           RLEDyadic.mk 0 ((false, k + 1) :: rest)
    by_cases hk0 : k = 0
    · subst hk0; unfold rleDecRun; rw [if_pos (Nat.le_refl 1)]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons r2 rest2 =>
        rcases r2 with ⟨b2, k2⟩
        have hb2 : b2 = true := by
          rcases hwf with ⟨_, hne, _⟩
          cases b2 with | true => rfl | false => exact False.elim (hne rfl)
        subst hb2; rfl
    · unfold rleDecRun; rw [if_neg (by omega)]
      unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, beq_self_eq_true]
      have hadd : k + 1 - 1 + 1 = k + 1 := by omega
      rw [hadd]
  · intro hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr; decide
  · intro k2 rest2 hs hr
    rcases x with ⟨s, rs⟩; dsimp only at hs hr; subst hs; subst hr
    unfold rleFcInv rleX0 rleX1Inv rleX0Inv rleDecRun; simp

private theorem rlePush_true_combine (a b : Nat) (rs : List (Bool × Nat)) :
    rlePush true a (rlePush true b rs) = rlePush true (b + a) rs := by
  unfold rlePush
  cases ha : (a == 0) with
  | true =>
    have ha0 : a = 0 := by cases a with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion ha)
    subst ha0; rw [Nat.add_zero]; rfl
  | false =>
    cases hb : (b == 0) with
    | true =>
      have hb0 : b = 0 := by cases b with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion hb)
      subst hb0; rw [Nat.zero_add, ha]; simp only [Bool.false_eq_true, ↓reduceIte]
    | false =>
      have hba : (b + a == 0) = false := by
        cases a with | zero => exact False.elim (Bool.noConfusion ha) | succ a' => rw [Nat.add_succ]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hba]
      cases rs with
      | nil => rfl
      | cons r rest =>
        rcases r with ⟨b0, k⟩
        cases b0 with
        | true => simp only [show (true == true) = true from rfl, ↓reduceIte]; rw [Nat.add_assoc]
        | false => rfl

theorem rleFcInvPow_succ (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    rleFcInvPow (M + 1) x = rleFcInv (rleFcInvPow M x) := by
  have hfc := rleFcInv_cases_eval
  cases M with
  | zero =>
    unfold rleFcInvPow
    by_cases hp : 0 < x.slot
    · simp only [hp, decide_true, Bool.or_true, ↓reduceIte]
      exact ((hfc x hx).1 hp).symm
    · have hs : x.slot = 0 := by omega
      have h1f : (0 + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      have h0t : (0 == 0 || decide (0 < x.slot)) = true := rfl
      rw [h1f, h0t]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hr : x.runs with
      | nil => exact ((hfc x hx).2.1 hs hr).symm
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | true => exact ((hfc x hx).2.2.1 k rest hs hr).symm
        | false =>
          dsimp only
          by_cases hk2 : 2 ≤ k
          · rw [if_pos (by omega)]
            have hkeq : k = (k - 2) + 2 := by omega
            have hr' : x.runs = (false, (k - 2) + 2) :: rest := by rw [← hkeq]; exact hr
            rw [(hfc x hx).2.2.2.1 (k - 2) rest hs hr']
            have hsub : k - (0 + 1) = k - 2 + 1 := by omega
            rw [hsub]
          · rw [if_neg (by omega)]
            have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
            have hk1 : k = 1 := by omega
            subst hk1
            cases rest with
            | nil => exact ((hfc x hx).2.2.2.2.1 hs hr).symm
            | cons r2 rest2 =>
              rcases r2 with ⟨b2, k2⟩
              have hb2 : b2 = true := by
                rcases hwf with ⟨_, hne, _⟩
                cases b2 with | true => rfl | false => exact False.elim (hne rfl)
              subst hb2
              exact ((hfc x hx).2.2.2.2.2 k2 rest2 hs hr).symm
  | succ m =>
    unfold rleFcInvPow
    by_cases hp : 0 < x.slot
    · simp only [hp, decide_true, Bool.or_true, ↓reduceIte]
      exact ((hfc x hx).1 hp).symm
    · have hs : x.slot = 0 := by omega
      have hf1 : (m + 1 + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      have hf0 : (m + 1 == 0 || decide (0 < x.slot)) = false := by rw [hs]; rfl
      rw [hf1, hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hr : x.runs with
      | nil => exact ((hfc ⟨0, []⟩ rleOne_wf).2.1 rfl rfl).symm
      | cons r rest =>
        rcases r with ⟨b, k⟩
        have hwf : RunsCanonical ((b, k) :: rest) := hr ▸ hx
        cases b with
        | true =>
          have hwf1 : RunsCanonical ((true, k + (m + 1)) :: rest) := by
            cases rest with
            | nil => exact False.elim (Bool.noConfusion hwf.2)
            | cons _ _ => rcases hwf with ⟨_, hne, hrc⟩; exact ⟨by omega, hne, hrc⟩
          rw [(hfc ⟨0, (true, k + (m + 1)) :: rest⟩ hwf1).2.2.1 (k + (m + 1)) rest rfl rfl]; rfl
        | false =>
          dsimp only
          by_cases hle : m + 1 + 1 ≤ k
          · rw [if_pos hle]
            by_cases hle2 : m + 1 + 1 + 1 ≤ k
            · rw [if_pos hle2]
              have hwf1 : RunsCanonical ((false, k - (m + 1)) :: rest) := by
                cases rest with
                | nil => rcases hwf with ⟨_, hb⟩; exact ⟨by omega, hb⟩
                | cons _ _ => rcases hwf with ⟨_, hne, hrc⟩; exact ⟨by omega, hne, hrc⟩
              have heq2 : k - (m + 1) = (k - (m + 3)) + 2 := by omega
              rw [(hfc ⟨0, (false, k - (m + 1)) :: rest⟩ hwf1).2.2.2.1 (k - (m + 3)) rest rfl (by rw [heq2])]
              have hsub : k - (m + 1 + 1) = k - (m + 3) + 1 := by omega
              rw [hsub]
            · have hkeq : k = m + 2 := by omega
              subst hkeq; rw [if_neg (by omega)]
              have hsub1 : m + 2 - (m + 1) = 1 := by omega
              have hrem : m + 1 + 1 - (m + 2 - 1) = 1 := by omega
              rw [hsub1, hrem]
              cases rest with
              | nil =>
                have hwf1 : RunsCanonical [(false, 1)] := ⟨by decide, rfl⟩
                exact ((hfc ⟨0, [(false, 1)]⟩ hwf1).2.2.2.2.1 rfl rfl).symm
              | cons r2 rest2 =>
                rcases r2 with ⟨b2, k2⟩
                have hb2 : b2 = true := by
                  rcases hwf with ⟨_, hne, _⟩
                  cases b2 with | true => rfl | false => exact False.elim (hne rfl)
                subst hb2
                have hwf1 : RunsCanonical ((false, 1) :: (true, k2) :: rest2) := ⟨by decide, by decide, hwf.2.2⟩
                exact ((hfc ⟨0, (false, 1) :: (true, k2) :: rest2⟩ hwf1).2.2.2.2.2 k2 rest2 rfl rfl).symm
          · rw [if_neg hle, if_neg (by omega)]
            have hkpos : 0 < k := by cases rest with | nil => exact hwf.1 | cons _ _ => exact hwf.1
            cases rest with
            | nil =>
              have hrempos : 0 < m + 1 - (k - 1) := by omega
              have hwf1 : RunsCanonical [(true, m + 1 - (k - 1)), (false, 1)] :=
                ⟨hrempos, by decide, ⟨by decide, rfl⟩⟩
              rw [(hfc ⟨0, [(true, m + 1 - (k - 1)), (false, 1)]⟩ hwf1).2.2.1 (m + 1 - (k - 1)) [(false, 1)] rfl rfl]
              have hrem_eq : m + 1 + 1 - (k - 1) = m + 1 - (k - 1) + 1 := by omega
              rw [hrem_eq]
            | cons r2 rest2 =>
              rcases r2 with ⟨b2, k2⟩
              have hb2 : b2 = true := by
                rcases hwf with ⟨_, hne, _⟩
                cases b2 with | true => rfl | false => exact False.elim (hne rfl)
              subst hb2
              dsimp only
              have hrempos : 0 < m + 1 - (k - 1) := by omega
              have hdecwf : RunsCanonical (rleDecRun true k2 rest2) := rleDecRun_wf true k2 rest2 hwf.2.2
              have hbasewf : RunsCanonical (rlePush false 1 (rleDecRun true k2 rest2)) :=
                rlePush_wf false 1 _ hdecwf
              have hpushwf : RunsCanonical (rlePush true (m + 1 - (k - 1)) (rlePush false 1 (rleDecRun true k2 rest2))) :=
                rlePush_wf true _ _ hbasewf
              have hne_base : rlePush false 1 (rleDecRun true k2 rest2) ≠ [] := by
                unfold rlePush; simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
                cases rleDecRun true k2 rest2 with
                | nil => simp
                | cons r0 t0 => rcases r0 with ⟨b0, k0⟩; cases b0 <;> simp
              have hhead : ∃ c rest',
                  rlePush true (m + 1 - (k - 1)) (rlePush false 1 (rleDecRun true k2 rest2)) = (true, c) :: rest' ∧
                  rlePush true (m + 1 + 1 - (k - 1)) (rlePush false 1 (rleDecRun true k2 rest2)) = (true, c + 1) :: rest' := by
                have hrem_eq : m + 1 + 1 - (k - 1) = (m + 1 - (k - 1)) + 1 := by omega
                rw [hrem_eq, ← rlePush_true_combine 1 (m + 1 - (k - 1))]
                generalize hq : rlePush false 1 (rleDecRun true k2 rest2) = q at hne_base ⊢
                have hne0 : (m + 1 - (k - 1) == 0) = false := by
                  cases hm : m + 1 - (k - 1) with | zero => omega | succ _ => rfl
                cases q with
                | nil => exact False.elim (hne_base rfl)
                | cons rq rqt =>
                  rcases rq with ⟨bq, kq⟩
                  cases bq with
                  | true => refine ⟨kq + (m + 1 - (k - 1)), rqt, by unfold rlePush; rw [hne0]; rfl, by unfold rlePush; rw [hne0]; rfl⟩
                  | false => refine ⟨m + 1 - (k - 1), (false, kq) :: rqt, by unfold rlePush; rw [hne0]; rfl, by unfold rlePush; rw [hne0]; rfl⟩
              rcases hhead with ⟨c, rest', h1, h2⟩
              rw [h1, h2]
              exact ((hfc ⟨0, (true, c) :: rest'⟩ (h1 ▸ hpushwf)).2.2.1 c rest' rfl rfl).symm

theorem rleFcInvPow_wf_and_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    (rleFcInvPow M x).WF ∧ evalRLEDyadic (rleFcInvPow M x) = (iterPosHomeo fcHomeo.inv M).fwd (evalRLEDyadic x) := by
  induction M with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [rleFcInvPow_succ m x hx]
    exact ⟨rleFcInv_wf _ ih.1, by rw [rleFcInv_exact _ ih.1, ih.2]; rfl⟩

/-- **Headline Theorem 6.2 (`theorem_rle_ops_exact` — ZERO `Classical.choice`!)**:
    Exact canonical preservation and semantic soundness of ALL `6` primitive generators
    (`x_0, X_0, x_1, X_1, F_c, F_c⁻¹`) AND ALL `6` `O(1)` power-run skipping operators
    (`x_0^M, X_0^M, x_1^M, X_1^M, F_c^M, F_c^{-M}`) on `RLEDyadic`! -/
theorem theorem_rle_ops_exact (M : Nat) (x : RLEDyadic) (hx : x.WF) :
    ((rleX0 x).WF ∧ evalRLEDyadic (rleX0 x) = genx.fwd (evalRLEDyadic x)) ∧
    ((rleX0Inv x).WF ∧ evalRLEDyadic (rleX0Inv x) = genX.fwd (evalRLEDyadic x)) ∧
    ((rleX1 x).WF ∧ evalRLEDyadic (rleX1 x) = (liftHomeo genx).fwd (evalRLEDyadic x)) ∧
    ((rleX1Inv x).WF ∧ evalRLEDyadic (rleX1Inv x) = (liftHomeo genX).fwd (evalRLEDyadic x)) ∧
    ((rleFc x).WF ∧ evalRLEDyadic (rleFc x) = fcHomeo.fwd (evalRLEDyadic x)) ∧
    ((rleFcInv x).WF ∧ evalRLEDyadic (rleFcInv x) = fcHomeo.bwd (evalRLEDyadic x)) ∧
    ((rleX0Pow M x).WF ∧ evalRLEDyadic (rleX0Pow M x) = (iterPosHomeo genx M).fwd (evalRLEDyadic x)) ∧
    ((rleX0InvPow M x).WF ∧ evalRLEDyadic (rleX0InvPow M x) = (iterPosHomeo genX M).fwd (evalRLEDyadic x)) ∧
    ((rleX1Pow M x).WF ∧ evalRLEDyadic (rleX1Pow M x) = (iterPosHomeo (liftHomeo genx) M).fwd (evalRLEDyadic x)) ∧
    ((rleX1InvPow M x).WF ∧ evalRLEDyadic (rleX1InvPow M x) = (iterPosHomeo (liftHomeo genX) M).fwd (evalRLEDyadic x)) ∧
    ((rleFcPow M x).WF ∧ evalRLEDyadic (rleFcPow M x) = (iterPosHomeo fcHomeo M).fwd (evalRLEDyadic x)) ∧
    ((rleFcInvPow M x).WF ∧ evalRLEDyadic (rleFcInvPow M x) = (iterPosHomeo fcHomeo.inv M).fwd (evalRLEDyadic x)) :=
  ⟨⟨rleX0_wf x hx, rleX0_exact x hx⟩,
   ⟨rleX0Inv_wf x hx, rleX0Inv_exact x⟩,
   ⟨rleX1_wf x hx, rleX1_exact x hx⟩,
   ⟨rleX1Inv_wf x hx, rleX1Inv_exact x⟩,
   ⟨rleFc_wf x hx, rleFc_exact x hx⟩,
   ⟨rleFcInv_wf x hx, rleFcInv_exact x hx⟩,
   rleX0Pow_wf_and_exact M x hx,
   rleX0InvPow_wf_and_exact M x hx,
   rleX1Pow_wf_and_exact M x hx,
   rleX1InvPow_wf_and_exact M x hx,
   rleFcPow_wf_and_exact M x hx,
   rleFcInvPow_wf_and_exact M x hx⟩

/-! ============================================================================
    SECTION 7: Executable `RLEPiece` Engine on `FSLP` (`CompDAG`), Exponential
               `d_fwd` vs `O(1)` `d_sep_stack` & `d_trace_stack` Separation,
               & Abstract `d_trace_stack` vs `d_sep_stack` Separation (ZERO `Classical.choice`!)
    ============================================================================ -/

inductive RLEPiece where
  | empty
  | ray (thresh : Nat) (shift : Int)
  | cell (inSlot : Nat) (inPref : List (Bool × Nat)) (outSlot : Nat) (outPref : List (Bool × Nat))
  deriving DecidableEq, Repr

def rlePieceDepth : RLEPiece → Nat
  | .empty => 0
  | .ray _ _ => 0
  | .cell _ p1 _ p2 => max p1.length p2.length

def rleCat : List (Bool × Nat) → List (Bool × Nat) → List (Bool × Nat)
  | [], b => b
  | [(b1, m1)], [] => if m1 == 0 then [] else [(b1, m1)]
  | [(b1, m1)], (b2, m2) :: bs =>
    if m1 == 0 then (b2, m2) :: bs
    else if b1 == b2 then (b1, m1 + m2) :: bs
    else (b1, m1) :: (b2, m2) :: bs
  | r :: r2 :: rs, b => r :: rleCat (r2 :: rs) b

theorem expandRuns_rleCat (a b : List (Bool × Nat)) :
    expandRuns (rleCat a b) = expandRuns a ++ expandRuns b := by
  induction a with
  | nil => rfl
  | cons r1 t1 ih =>
    rcases r1 with ⟨b1, m1⟩
    cases t1 with
    | nil =>
      cases b with
      | nil =>
        dsimp only [rleCat, expandRuns]
        cases hm : (m1 == 0) with
        | true =>
          have hm0 : m1 = 0 := by cases m1 with | zero => rfl | succ _ => simp at hm
          subst hm0; simp [expandRuns]
        | false => simp [expandRuns]
      | cons r2 bs =>
        rcases r2 with ⟨b2, m2⟩
        dsimp only [rleCat]
        cases hm : (m1 == 0) with
        | true =>
          have hm0 : m1 = 0 := by cases m1 with | zero => rfl | succ _ => simp at hm
          subst hm0; simp [expandRuns]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbb : (b1 == b2) with
          | true =>
            have hbeq : b1 = b2 := by cases b1 <;> cases b2 <;> simp at hbb ⊢
            subst hbeq
            simp only [↓reduceIte, expandRuns, rle_list_replicate_add, List.append_assoc, List.nil_append]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, expandRuns, List.append_assoc, List.nil_append]
    | cons r2 t2 =>
      rcases r2 with ⟨b2, m2⟩
      dsimp only [rleCat, expandRuns] at ih ⊢
      rw [ih]; simp only [List.append_assoc]

def rleCanon : List (Bool × Nat) → List (Bool × Nat)
  | [] => []
  | (b, m) :: rest => rlePush b m (rleCanon rest)

theorem rleCanon_wf (rs : List (Bool × Nat)) : RunsCanonical (rleCanon rs) := by
  induction rs with
  | nil => trivial
  | cons r rest ih => rcases r with ⟨b, m⟩; exact rlePush_wf b m _ ih

theorem fracPosVal_rleCanon (rs : List (Bool × Nat)) :
    fracPosVal (expandRuns (rleCanon rs)) = fracPosVal (expandRuns rs) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    rcases r with ⟨b, m⟩
    dsimp only [rleCanon, expandRuns]
    rw [fracPosVal_rlePush]
    exact fracPosVal_congr_append ih

def rleStripPrefix : List (Bool × Nat) → List (Bool × Nat) → Option (List (Bool × Nat))
  | rs, [] => some rs
  | rs, (_, 0) :: ps => rleStripPrefix rs ps
  | [], (true, _) :: ps => rleStripPrefix [] ps
  | [], (false, _ + 1) :: _ => none
  | (_, 0) :: rs, (pb, pm + 1) :: ps => rleStripPrefix rs ((pb, pm + 1) :: ps)
  | (rb, rm + 1) :: rs, (pb, pm + 1) :: ps =>
    if rb != pb then none
    else if rm + 1 < pm + 1 then rleStripPrefix rs ((pb, pm - rm) :: ps)
    else if rm + 1 == pm + 1 then rleStripPrefix rs ps
    else rleStripPrefix ((rb, rm - pm) :: rs) ps
  termination_by rs ps => rs.length + ps.length

theorem fracPosVal_rleStripPrefix :
    ∀ (rs pref tail : List (Bool × Nat)),
      rleStripPrefix rs pref = some tail →
      fracPosVal (expandRuns rs) = fracPosVal (expandRuns pref ++ expandRuns tail)
  | rs, [], tail, h => by simp only [rleStripPrefix, Option.some.injEq] at h; subst h; rfl
  | rs, (_, 0) :: ps, tail, h => by
    simp only [rleStripPrefix] at h; exact fracPosVal_rleStripPrefix rs ps tail h
  | [], (true, m) :: ps, tail, h => by
    cases m with
    | zero => simp only [rleStripPrefix] at h; exact fracPosVal_rleStripPrefix [] ps tail h
    | succ k =>
      simp only [rleStripPrefix] at h
      have ih := fracPosVal_rleStripPrefix [] ps tail h
      simp only [expandRuns] at ih ⊢
      rw [List.append_assoc]
      calc PosRat.one
          = fracPosVal (List.replicate (k + 1) true) := (fracPosVal_replicate_true (k + 1)).symm
        _ = fracPosVal (List.replicate (k + 1) true ++ []) := by simp
        _ = fracPosVal (List.replicate (k + 1) true ++ (expandRuns ps ++ expandRuns tail)) :=
              fracPosVal_congr_append ih
  | [], (false, _ + 1) :: _, _, h => by simp [rleStripPrefix] at h
  | (_, 0) :: rs, (pb, pm + 1) :: ps, tail, h => by
    simp only [rleStripPrefix] at h; exact fracPosVal_rleStripPrefix rs ((pb, pm + 1) :: ps) tail h
  | (rb, rm + 1) :: rs, (pb, pm + 1) :: ps, tail, h => by
    unfold rleStripPrefix at h
    by_cases hne : (rb != pb) = true
    · rw [if_pos hne] at h; cases h
    · have hbeq : rb = pb := by cases rb <;> cases pb <;> simp at hne ⊢
      subst hbeq; rw [if_neg hne] at h
      by_cases hlt : rm + 1 < pm + 1
      · rw [if_pos hlt] at h
        have ih := fracPosVal_rleStripPrefix rs ((rb, pm - rm) :: ps) tail h
        simp only [expandRuns] at ih ⊢
        have hrep : List.replicate (pm + 1) rb = List.replicate (rm + 1) rb ++ List.replicate (pm - rm) rb := by
          rw [← rle_list_replicate_add]; congr 1; omega
        rw [hrep, List.append_assoc, List.append_assoc]
        rw [List.append_assoc] at ih
        exact fracPosVal_congr_append ih
      · rw [if_neg hlt] at h
        by_cases heq : rm + 1 = pm + 1
        · have hbe : (rm + 1 == pm + 1) = true := beq_iff_eq.mpr heq
          rw [if_pos hbe] at h
          have ih := fracPosVal_rleStripPrefix rs ps tail h
          have hrm : rm = pm := by omega
          subst hrm; simp only [expandRuns, List.append_assoc]
          exact fracPosVal_congr_append ih
        · have hbe : (rm + 1 == pm + 1) = false := beq_false_of_ne heq
          rw [if_neg (by simp [hbe])] at h
          have ih := fracPosVal_rleStripPrefix ((rb, rm - pm) :: rs) ps tail h
          simp only [expandRuns] at ih ⊢
          have hrep : List.replicate (rm + 1) rb = List.replicate (pm + 1) rb ++ List.replicate (rm - pm) rb := by
            rw [← rle_list_replicate_add]; congr 1; omega
          rw [hrep, List.append_assoc, List.append_assoc]
          exact fracPosVal_congr_append ih
  termination_by rs pref => rs.length + pref.length

def rleStrictStripPrefix : List (Bool × Nat) → List (Bool × Nat) → Option (List (Bool × Nat))
  | rs, [] => some rs
  | rs, (_, 0) :: ps => rleStrictStripPrefix rs ps
  | [], (_, _ + 1) :: _ => none
  | (_, 0) :: rs, (pb, pm + 1) :: ps => rleStrictStripPrefix rs ((pb, pm + 1) :: ps)
  | (rb, rm + 1) :: rs, (pb, pm + 1) :: ps =>
    if rb != pb then none
    else if rm + 1 < pm + 1 then rleStrictStripPrefix rs ((pb, pm - rm) :: ps)
    else if rm + 1 == pm + 1 then rleStrictStripPrefix rs ps
    else rleStrictStripPrefix ((rb, rm - pm) :: rs) ps
  termination_by rs ps => rs.length + ps.length

theorem expandRuns_rleStrictStripPrefix :
    ∀ (rs pref tail : List (Bool × Nat)),
      rleStrictStripPrefix rs pref = some tail →
      expandRuns rs = expandRuns pref ++ expandRuns tail
  | rs, [], tail, h => by simp only [rleStrictStripPrefix, Option.some.injEq] at h; subst h; rfl
  | rs, (_, 0) :: ps, tail, h => by
    simp only [rleStrictStripPrefix] at h
    simpa [expandRuns] using expandRuns_rleStrictStripPrefix rs ps tail h
  | [], (_, _ + 1) :: _, _, h => by simp [rleStrictStripPrefix] at h
  | (_, 0) :: rs, (pb, pm + 1) :: ps, tail, h => by
    simp only [rleStrictStripPrefix] at h
    simpa [expandRuns] using expandRuns_rleStrictStripPrefix rs ((pb, pm + 1) :: ps) tail h
  | (rb, rm + 1) :: rs, (pb, pm + 1) :: ps, tail, h => by
    unfold rleStrictStripPrefix at h
    by_cases hne : (rb != pb) = true
    · rw [if_pos hne] at h; cases h
    · have hbeq : rb = pb := by cases rb <;> cases pb <;> simp at hne ⊢
      subst hbeq; rw [if_neg hne] at h
      by_cases hlt : rm + 1 < pm + 1
      · rw [if_pos hlt] at h
        have ih := expandRuns_rleStrictStripPrefix rs ((rb, pm - rm) :: ps) tail h
        simp only [expandRuns] at ih ⊢
        have hrep : List.replicate (pm + 1) rb = List.replicate (rm + 1) rb ++ List.replicate (pm - rm) rb := by
          rw [← rle_list_replicate_add]; congr 1; omega
        rw [hrep, List.append_assoc, List.append_assoc, ih, List.append_assoc]
      · rw [if_neg hlt] at h
        by_cases heq : rm + 1 = pm + 1
        · have hbe : (rm + 1 == pm + 1) = true := beq_iff_eq.mpr heq
          rw [if_pos hbe] at h
          have ih := expandRuns_rleStrictStripPrefix rs ps tail h
          have hrm : rm = pm := by omega
          subst hrm; simp only [expandRuns, List.append_assoc, ih]
        · have hbe : (rm + 1 == pm + 1) = false := beq_false_of_ne heq
          rw [if_neg (by simp [hbe])] at h
          have ih := expandRuns_rleStrictStripPrefix ((rb, rm - pm) :: rs) ps tail h
          simp only [expandRuns] at ih ⊢
          have hrep : List.replicate (rm + 1) rb = List.replicate (pm + 1) rb ++ List.replicate (rm - pm) rb := by
            rw [← rle_list_replicate_add]; congr 1; omega
          rw [hrep, List.append_assoc, List.append_assoc, ih]
  termination_by rs pref => rs.length + pref.length

def applyRLEPiece (pc : RLEPiece) (x : RLEDyadic) : Option RLEDyadic :=
  match pc with
  | .empty => none
  | .ray thresh shift =>
    if thresh ≤ x.slot && decide (0 ≤ (x.slot : Int) + shift) then
      some ⟨((x.slot : Int) + shift).toNat, x.runs⟩
    else none
  | .cell s1 p1 s2 p2 =>
    if x.slot == s1 then
      match rleStripPrefix x.runs p1 with
      | some tail => some ⟨s2, rleCanon (rleCat p2 tail)⟩
      | none => none
    else none

def RLEPiece.Sound (pc : RLEPiece) (h : PosHomeo) : Prop :=
  match pc with
  | .empty => True
  | .ray thresh shift =>
    ∀ (s : Nat) (bs : List Bool), thresh ≤ s →
      0 ≤ (s : Int) + shift ∧
      h.fwd (PosRat.addNat s (fracPosVal bs)) =
        PosRat.addNat ((s : Int) + shift).toNat (fracPosVal bs)
  | .cell s1 p1 s2 p2 =>
    ∀ (tail : List Bool),
      h.fwd (PosRat.addNat s1 (fracPosVal (expandRuns p1 ++ tail))) =
        PosRat.addNat s2 (fracPosVal (expandRuns p2 ++ tail))

theorem applyRLEPiece_sound {pc : RLEPiece} {h : PosHomeo} (hpc : pc.Sound h)
    {x y : RLEDyadic} (hx : x.WF) (happ : applyRLEPiece pc x = some y) :
    y.WF ∧ evalRLEDyadic y = h.fwd (evalRLEDyadic x) := by
  cases pc with
  | empty => cases happ
  | ray thresh shift =>
    unfold applyRLEPiece at happ; dsimp only at happ
    by_cases hc : (thresh ≤ x.slot && decide (0 ≤ (x.slot : Int) + shift)) = true
    · rw [if_pos hc] at happ; simp only [Option.some.injEq] at happ; subst happ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hx, ((hpc x.slot (expandRuns x.runs) hc.1).2).symm⟩
    · rw [if_neg hc] at happ; cases happ
  | cell s1 p1 s2 p2 =>
    unfold applyRLEPiece at happ; dsimp only at happ
    by_cases hxs : (x.slot == s1) = true
    · rw [if_pos hxs] at happ
      have hxeq : x.slot = s1 := beq_iff_eq.mp hxs
      cases hst : rleStripPrefix x.runs p1 with
      | none => rw [hst] at happ; cases happ
      | some tail =>
        rw [hst] at happ; simp only [Option.some.injEq] at happ; subst happ
        refine ⟨rleCanon_wf _, ?_⟩
        unfold evalRLEDyadic; dsimp only
        rw [fracPosVal_rleCanon, expandRuns_rleCat, hxeq, fracPosVal_rleStripPrefix x.runs p1 tail hst]
        exact (hpc (expandRuns tail)).symm
    · rw [if_neg hxs] at happ; cases happ

def rleDiffPrefix (p q : List (Bool × Nat)) : Option (Bool × List (Bool × Nat)) :=
  match rleStrictStripPrefix p q with
  | some rem => some (true, rem)
  | none =>
    match rleStrictStripPrefix q p with
    | some need => some (false, need)
    | none => none

def compRLEPiece (pu pv : RLEPiece) : RLEPiece :=
  match pu, pv with
  | .empty, _ => .empty
  | _, .empty => .empty
  | .ray r1 a1, .ray r2 a2 =>
    let need1 := if a1 < 0 then (-a1).toNat else 0
    let need2 := if a1 < (r2 : Int) then ((r2 : Int) - a1).toNat else 0
    .ray (max r1 (max need1 need2)) (a1 + a2)
  | .ray r1 a1, .cell s2 q1 s3 q2 =>
    if (r1 : Int) ≤ (s2 : Int) - a1 && decide (0 ≤ (s2 : Int) - a1) then
      .cell ((s2 : Int) - a1).toNat q1 s3 q2
    else .empty
  | .cell s1 p1 s2 p2, .ray r2 a2 =>
    if r2 ≤ s2 && decide (0 ≤ (s2 : Int) + a2) then
      .cell s1 p1 ((s2 : Int) + a2).toNat p2
    else .empty
  | .cell s1 p1 s2 p2, .cell s2' q1 s3 q2 =>
    if s2 == s2' then
      match rleDiffPrefix p2 q1 with
      | some (true, rem) => .cell s1 p1 s3 (rleCat q2 rem)
      | some (false, need) => .cell s1 (rleCat p1 need) s3 q2
      | none => .empty
    else .empty

theorem compRLEPiece_sound {pu pv : RLEPiece} {hu hv : PosHomeo}
    (hsu : pu.Sound hu) (hsv : pv.Sound hv) :
    (compRLEPiece pu pv).Sound (PosHomeo.comp hu hv) := by
  cases pu with
  | empty => cases pv <;> trivial
  | ray r1 a1 =>
    cases pv with
    | empty => trivial
    | ray r2 a2 =>
      intro s bs hs
      have hr1 : r1 ≤ s := Nat.le_trans (Nat.le_max_left _ _) hs
      have hn2 : (if a1 < (r2 : Int) then ((r2 : Int) - a1).toNat else 0) ≤ s :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hs)
      have hu' := hsu s bs hr1
      have hr2 : r2 ≤ ((s : Int) + a1).toNat := by
        by_cases ha : a1 < (r2 : Int)
        · rw [if_pos ha] at hn2; omega
        · have := hu'.1; omega
      have hv' := hsv ((s : Int) + a1).toNat bs hr2
      have hnn1 := hu'.1
      have hnn2 := hv'.1
      have hnn : 0 ≤ (s : Int) + (a1 + a2) := by omega
      have hcast : (((s : Int) + a1).toNat : Int) + a2 = (s : Int) + (a1 + a2) := by omega
      refine ⟨hnn, ?_⟩
      change hv.fwd (hu.fwd _) = _
      rw [hu'.2, hv'.2, hcast]
    | cell s2 q1 s3 q2 =>
      unfold compRLEPiece; dsimp only
      by_cases hc : ((r1 : Int) ≤ (s2 : Int) - a1 && decide (0 ≤ (s2 : Int) - a1)) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        intro tail
        change hv.fwd (hu.fwd _) = _
        have hr1 : r1 ≤ ((s2 : Int) - a1).toNat := by omega
        have hu' := hsu ((s2 : Int) - a1).toNat (expandRuns q1 ++ tail) hr1
        have hmid : ((((s2 : Int) - a1).toNat : Int) + a1).toNat = s2 := by omega
        rw [hu'.2, hmid, hsv tail]
      · rw [if_neg hc]; trivial
  | cell s1 p1 s2 p2 =>
    cases pv with
    | empty => unfold compRLEPiece; trivial
    | ray r2 a2 =>
      unfold compRLEPiece; dsimp only
      by_cases hc : (r2 ≤ s2 && decide (0 ≤ (s2 : Int) + a2)) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        intro tail
        change hv.fwd (hu.fwd _) = _
        rw [hsu tail, (hsv s2 (expandRuns p2 ++ tail) hc.1).2]
      · rw [if_neg hc]; trivial
    | cell s2' q1 s3 q2 =>
      unfold compRLEPiece; dsimp only
      by_cases hs2 : (s2 == s2') = true
      · have hs2eq : s2 = s2' := beq_iff_eq.mp hs2
        subst hs2eq; rw [if_pos (rle_nat_beq_self s2)]
        unfold rleDiffPrefix
        cases hst1 : rleStrictStripPrefix p2 q1 with
        | some rem =>
          dsimp only; intro tail
          change hv.fwd (hu.fwd _) = _
          rw [hsu tail, expandRuns_rleStrictStripPrefix p2 q1 rem hst1, List.append_assoc, hsv (expandRuns rem ++ tail),
              expandRuns_rleCat, List.append_assoc]
        | none =>
          cases hst2 : rleStrictStripPrefix q1 p2 with
          | some need =>
            dsimp only; intro tail
            change hv.fwd (hu.fwd _) = _
            rw [expandRuns_rleCat, List.append_assoc, hsu (expandRuns need ++ tail), ← List.append_assoc,
                ← expandRuns_rleStrictStripPrefix q1 p2 need hst2, hsv tail]
          | none => trivial
      · rw [if_neg hs2]; trivial

def liftRLEPiece : RLEPiece → RLEPiece
  | .empty => .empty
  | .ray r a => .ray (r + 1) a
  | .cell s1 p1 s2 p2 => .cell (s1 + 1) p1 (s2 + 1) p2

theorem liftRLEPiece_sound {p : RLEPiece} {h : PosHomeo} (hp : p.Sound h) :
    (liftRLEPiece p).Sound (liftHomeo h) := by
  cases p with
  | empty => trivial
  | ray r a =>
    intro s bs hs
    have hgt : PosRat.one < PosRat.addNat s (fracPosVal bs) := by
      have hk : s = 1 + (s - 1) := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    have hsub : PosRat.subOne (PosRat.addNat s (fracPosVal bs)) = PosRat.addNat (s - 1) (fracPosVal bs) := by
      have hk : s = 1 + (s - 1) := by omega
      calc PosRat.subOne (PosRat.addNat s (fracPosVal bs))
          = PosRat.subOne (PosRat.addNat (1 + (s - 1)) (fracPosVal bs)) := by rw [← hk]
        _ = PosRat.addNat (s - 1) (fracPosVal bs) := by rw [← PosRat.addNat_add, PosRat.subOne_addNat_one]
    have hbase := hp (s - 1) bs (by omega)
    have hnn : 0 ≤ (s : Int) + a := by have := hbase.1; omega
    refine ⟨hnn, ?_⟩
    unfold liftHomeo; dsimp only
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt), hsub, hbase.2, PosRat.addNat_add]
    congr 1; have := hbase.1; omega
  | cell s1 p1 s2 p2 =>
    intro tail
    have hgt : PosRat.one < PosRat.addNat (s1 + 1) (fracPosVal (expandRuns p1 ++ tail)) := by
      have hk : s1 + 1 = 1 + s1 := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    have hsub : PosRat.subOne (PosRat.addNat (s1 + 1) (fracPosVal (expandRuns p1 ++ tail))) =
                PosRat.addNat s1 (fracPosVal (expandRuns p1 ++ tail)) := by
      have hk : s1 + 1 = 1 + s1 := by omega
      rw [hk, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
    unfold liftHomeo; dsimp only
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt), hsub, hp tail, PosRat.addNat_add, Nat.add_comm 1 s2]

theorem liftZeroCell_sound (h : PosHomeo) : (RLEPiece.cell 0 [] 0 []).Sound (liftHomeo h) := by
  intro tail
  unfold liftHomeo expandRuns; dsimp only
  rw [PosRat.addNat_zero, if_pos (fracPosVal_le_one _)]

/-! ### Part 7.1: Base Generator Pieces (`x_0^M`, `X_0^M`) & Executable `RLEPiece` `FSLP` Evaluator -/

def pieceGenxPow (M : Nat) (x : RLEDyadic) : RLEPiece :=
  if M == 0 then .ray 0 0
  else if 1 ≤ x.slot then .ray 1 (M : Int)
  else match x.runs with
    | [] => .cell 0 [(true, 1)] M []
    | (true, _) :: _ => .cell 0 [(true, 1)] M []
    | (false, kf) :: _ =>
      if M ≤ kf then .cell 0 [(false, M)] 0 []
      else .cell 0 [(false, kf), (true, 1)] (M - kf) []

def pieceGenXPow (M : Nat) (x : RLEDyadic) : RLEPiece :=
  if M == 0 then .ray 0 0
  else if M + 1 ≤ x.slot then .ray (M + 1) (-(M : Int))
  else if 1 ≤ x.slot then
    let rem := M - (x.slot - 1)
    .cell x.slot [] 0 (if 1 < rem then [(false, rem - 1), (true, 1)] else [(true, 1)])
  else .cell 0 [] 0 [(false, M)]

private theorem iterPosHomeo_genx_ray (M s : Nat) (bs : List Bool) (hs : 1 ≤ s) :
    (iterPosHomeo genx M).fwd (PosRat.addNat s (fracPosVal bs)) =
      PosRat.addNat (s + M) (fracPosVal bs) := by
  induction M with
  | zero => rfl
  | succ k ih =>
    change genx.fwd ((iterPosHomeo genx k).fwd _) = _
    rw [ih]
    have hgt : PosRat.one < PosRat.addNat (s + k) (fracPosVal bs) := by
      have hk : s + k = 1 + (s + k - 1) := by omega
      rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    unfold genx; dsimp only
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt), PosRat.addNat_add]
    congr 1; omega

private theorem iterPosHomeo_genx_false_pop (k : Nat) (tail : List Bool) :
    (iterPosHomeo genx k).fwd (PosRat.addNat 0 (fracPosVal (List.replicate k false ++ tail))) =
      PosRat.addNat 0 (fracPosVal tail) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : (iterPosHomeo genx (m + 1)).fwd (PosRat.addNat 0 (fracPosVal (List.replicate (m + 1) false ++ tail))) =
        (iterPosHomeo genx m).fwd (genx.fwd (PosRat.addNat 0 (fracPosVal (false :: (List.replicate m false ++ tail))))) := by
      have ha := iterPosHomeo_add genx 1 m (PosRat.addNat 0 (fracPosVal (List.replicate (m + 1) false ++ tail)))
      rw [Nat.add_comm 1 m] at ha
      rw [ha]; rfl
    rw [h1]
    have hg : genx.fwd (PosRat.addNat 0 (fracPosVal (false :: (List.replicate m false ++ tail)))) =
              PosRat.addNat 0 (fracPosVal (List.replicate m false ++ tail)) := by
      rw [PosRat.addNat_zero, PosRat.addNat_zero]
      unfold genx; dsimp only
      rw [if_pos (fracPosVal_le_one _)]
      change PosRat.double (PosRat.half _) = _
      exact PosRat.double_half _
    rw [hg, ih]

private theorem iterPosHomeo_genx_true_step (tail : List Bool) :
    genx.fwd (PosRat.addNat 0 (fracPosVal (true :: tail))) = PosRat.addNat 1 (fracPosVal tail) := by
  rw [PosRat.addNat_zero]; unfold genx; dsimp only
  rw [if_pos (fracPosVal_le_one _)]
  change PosRat.double (PosRat.half (PosRat.addNat 1 (fracPosVal tail))) = _
  exact PosRat.double_half _

theorem pieceGenxPow_sound (M : Nat) (x : RLEDyadic) :
    (pieceGenxPow M x).Sound (iterPosHomeo genx M) := by
  unfold pieceGenxPow
  cases hm : (M == 0) with
  | true =>
    have hm0 : M = 0 := by cases M with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion hm)
    subst hm0; simp only [↓reduceIte]; intro s bs _; exact ⟨by omega, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmpos : 0 < M := by cases M with | zero => exact False.elim (Bool.noConfusion hm) | succ _ => exact Nat.succ_pos _
    by_cases hs : 1 ≤ x.slot
    · rw [if_pos hs]
      intro s bs h1
      refine ⟨by omega, ?_⟩
      rw [iterPosHomeo_genx_ray M s bs h1]; rfl
    · rw [if_neg hs]
      have htrue_case : (RLEPiece.cell 0 [(true, 1)] M []).Sound (iterPosHomeo genx M) := by
        intro tail
        have hM : M = 1 + (M - 1) := by omega
        have hstep : (iterPosHomeo genx M).fwd (PosRat.addNat 0 (fracPosVal (expandRuns [(true, 1)] ++ tail))) =
                     (iterPosHomeo genx (M - 1)).fwd (genx.fwd (PosRat.addNat 0 (fracPosVal (true :: tail)))) := by
          have hm' : iterPosHomeo genx M = iterPosHomeo genx (1 + (M - 1)) := by rw [← hM]
          rw [hm', iterPosHomeo_add genx 1 (M - 1)]; rfl
        rw [hstep, iterPosHomeo_genx_true_step, iterPosHomeo_genx_ray (M - 1) 1 tail (Nat.le_refl 1)]
        simp only [expandRuns, List.nil_append]; congr 1; omega
      cases x.runs with
      | nil => exact htrue_case
      | cons r rest =>
        rcases r with ⟨b, kf⟩
        cases b with
        | true => exact htrue_case
        | false =>
          dsimp only
          by_cases hle : M ≤ kf
          · rw [if_pos hle]; intro tail
            simpa [expandRuns] using iterPosHomeo_genx_false_pop M tail
          · rw [if_neg hle]; intro tail
            have hM : M = kf + (1 + (M - kf - 1)) := by omega
            have hstep : (iterPosHomeo genx M).fwd (PosRat.addNat 0 (fracPosVal (expandRuns [(false, kf), (true, 1)] ++ tail))) =
                         (iterPosHomeo genx (M - kf - 1)).fwd
                           (genx.fwd ((iterPosHomeo genx kf).fwd (PosRat.addNat 0 (fracPosVal (List.replicate kf false ++ (true :: tail)))))) := by
              have hm' : iterPosHomeo genx M = iterPosHomeo genx (kf + (1 + (M - kf - 1))) := by rw [← hM]
              rw [hm', iterPosHomeo_add genx kf (1 + (M - kf - 1)), iterPosHomeo_add genx 1 (M - kf - 1)]
              simp only [expandRuns, List.append_assoc, List.replicate_one, List.cons_append, List.nil_append]
              rfl
            rw [hstep, iterPosHomeo_genx_false_pop kf (true :: tail),
                iterPosHomeo_genx_true_step, iterPosHomeo_genx_ray (M - kf - 1) 1 tail (Nat.le_refl 1)]
            simp only [expandRuns, List.nil_append]; congr 1; omega

private theorem iterPosHomeo_genX_ray (M s : Nat) (bs : List Bool) (hs : M + 1 ≤ s) :
    (iterPosHomeo genX M).fwd (PosRat.addNat s (fracPosVal bs)) =
      PosRat.addNat (s - M) (fracPosVal bs) := by
  induction M with
  | zero => simp [iterPosHomeo, PosHomeo.id]
  | succ k ih =>
    change genX.fwd ((iterPosHomeo genX k).fwd _) = _
    rw [ih (by omega)]
    have hgt : PosRat.two < PosRat.addNat (s - k) (fracPosVal bs) := by
      have hk1 : s - k = 1 + (s - k - 1) := by omega
      have hk2 : s - k - 1 = 1 + (s - k - 2) := by omega
      rw [hk1, ← PosRat.addNat_add]
      apply PosRat.two_lt_addNat_one_of_one_lt
      rw [hk2, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
    unfold genX PosHomeo.inv genx; dsimp only
    rw [if_neg (PosRat.lt_iff_not_le.mp hgt)]
    have hk : s - k = 1 + (s - (k + 1)) := by omega
    rw [hk, ← PosRat.addNat_add, PosRat.subOne_addNat_one]

private theorem iterPosHomeo_genX_zero (M : Nat) (bs : List Bool) :
    (iterPosHomeo genX M).fwd (PosRat.addNat 0 (fracPosVal bs)) =
      PosRat.addNat 0 (fracPosVal (List.replicate M false ++ bs)) := by
  induction M with
  | zero => rfl
  | succ k ih =>
    change genX.fwd ((iterPosHomeo genX k).fwd _) = _
    rw [ih, PosRat.addNat_zero, PosRat.addNat_zero]
    unfold genX PosHomeo.inv genx; dsimp only
    have hle : fracPosVal (List.replicate k false ++ bs) ≤ PosRat.two :=
      PosRat.le_trans (fracPosVal_le_one _) (PosRat.le_of_lt PosRat.one_lt_two)
    rw [if_pos hle, List.replicate_succ]; rfl

theorem pieceGenXPow_sound (M : Nat) (x : RLEDyadic) :
    (pieceGenXPow M x).Sound (iterPosHomeo genX M) := by
  unfold pieceGenXPow
  cases hm : (M == 0) with
  | true =>
    have hm0 : M = 0 := by cases M with | zero => rfl | succ _ => exact False.elim (Bool.noConfusion hm)
    subst hm0; simp only [↓reduceIte]; intro s bs _; exact ⟨by omega, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmpos : 0 < M := by cases M with | zero => exact False.elim (Bool.noConfusion hm) | succ _ => exact Nat.succ_pos _
    by_cases hhi : M + 1 ≤ x.slot
    · rw [if_pos hhi]
      intro s bs hs
      refine ⟨by omega, ?_⟩
      rw [iterPosHomeo_genX_ray M s bs hs]; congr 1; omega
    · rw [if_neg hhi]
      by_cases h1 : 1 ≤ x.slot
      · rw [if_pos h1]
        intro tail
        have hM : M = (x.slot - 1) + (1 + (M - (x.slot - 1) - 1)) := by omega
        have hstep : (iterPosHomeo genX M).fwd (PosRat.addNat x.slot (fracPosVal (expandRuns [] ++ tail))) =
                     (iterPosHomeo genX (M - (x.slot - 1) - 1)).fwd
                       ((iterPosHomeo genX 1).fwd ((iterPosHomeo genX (x.slot - 1)).fwd (PosRat.addNat x.slot (fracPosVal tail)))) := by
          have hm' : iterPosHomeo genX M = iterPosHomeo genX ((x.slot - 1) + (1 + (M - (x.slot - 1) - 1))) := by rw [← hM]
          rw [hm', iterPosHomeo_add genX (x.slot - 1) (1 + (M - (x.slot - 1) - 1)),
              iterPosHomeo_add genX 1 (M - (x.slot - 1) - 1)]
          rfl
        rw [hstep, iterPosHomeo_genX_ray (x.slot - 1) x.slot tail (by omega)]
        have hs1 : x.slot - (x.slot - 1) = 1 := by omega
        rw [hs1]
        have hstep1 : (iterPosHomeo genX 1).fwd (PosRat.addNat 1 (fracPosVal tail)) =
                      PosRat.addNat 0 (fracPosVal (true :: tail)) := by
          change genX.fwd (PosRat.addNat 1 (fracPosVal tail)) = _
          unfold genX PosHomeo.inv genx; dsimp only
          have hle : PosRat.addNat 1 (fracPosVal tail) ≤ PosRat.two := by
            rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (fracPosVal_le_one _)
          rw [if_pos hle, PosRat.addNat_zero]; rfl
        rw [hstep1, iterPosHomeo_genX_zero]
        by_cases hr2 : 1 < M - (x.slot - 1)
        · rw [if_pos hr2]; simp [expandRuns, List.append_assoc]
        · rw [if_neg hr2]
          have hr0 : M - (x.slot - 1) - 1 = 0 := by omega
          rw [hr0]; simp [expandRuns]
      · rw [if_neg h1]; intro tail
        simpa [expandRuns] using iterPosHomeo_genX_zero M tail

/-! ### Part 7.2: Compressed `F`-SLP (`FSLPGate`), Executable `evalRLEPieceFSLP` with Squaring Compression -/

inductive FSLPGate where
  | id
  | genxPow (m : Nat)
  | genXPow (m : Nat)
  | lift (g : Nat)
  | cat (u v : Nat)
  | sq (g : Nat)
  deriving DecidableEq, Repr

def WFFSLP (S : List FSLPGate) : Prop :=
  ∀ i, i < S.length →
    match S.getD i .id with
    | .id | .genxPow _ | .genXPow _ => True
    | .lift g => g < i
    | .cat u v => u < i ∧ v < i
    | .sq g => g < i

def evalFSLP (S : List FSLPGate) (gid : Nat) : PosHomeo :=
  match S.getD gid .id with
  | .id => PosHomeo.id
  | .genxPow m => iterPosHomeo genx m
  | .genXPow m => iterPosHomeo genX m
  | .lift g => if g < gid then liftHomeo (evalFSLP S g) else PosHomeo.id
  | .cat u v => if u < gid ∧ v < gid then PosHomeo.comp (evalFSLP S u) (evalFSLP S v) else PosHomeo.id
  | .sq g => if g < gid then PosHomeo.comp (evalFSLP S g) (evalFSLP S g) else PosHomeo.id

structure RLEEvalRes where
  piece         : RLEPiece
  pt            : RLEDyadic
  ops           : Nat
  maxTraceDepth : Nat
  ramCost       : Nat
  deriving DecidableEq, Repr

def evalRLEPieceFSLP (S : List FSLPGate) (gid : Nat) (x : RLEDyadic) : RLEEvalRes :=
  let d0 := rleStackDepth x
  match S.getD gid .id with
  | .id =>
    ⟨.ray 0 0, x, 1, d0, d0 + 1⟩
  | .genxPow m =>
    let pc := pieceGenxPow m x
    let y := rleX0Pow m x
    let dy := max d0 (max (rleStackDepth y) (rlePieceDepth pc))
    ⟨pc, y, 1, dy, dy + 2⟩
  | .genXPow m =>
    let pc := pieceGenXPow m x
    let y := rleX0InvPow m x
    let dy := max d0 (max (rleStackDepth y) (rlePieceDepth pc))
    ⟨pc, y, 1, dy, dy + 2⟩
  | .lift g =>
    if _ : g < gid then
      match x.slot with
      | 0 => ⟨.cell 0 [] 0 [], x, 1, d0, d0 + 2⟩
      | s + 1 =>
        let r := evalRLEPieceFSLP S g ⟨s, x.runs⟩
        let y : RLEDyadic := ⟨r.pt.slot + 1, r.pt.runs⟩
        let pc := liftRLEPiece r.piece
        let dm := max d0 (max r.maxTraceDepth (max (rleStackDepth y) (rlePieceDepth pc)))
        ⟨pc, y, r.ops + 1, dm, r.ramCost + dm + 2⟩
    else ⟨.ray 0 0, x, 1, d0, d0 + 1⟩
  | .cat u v =>
    if _ : u < gid ∧ v < gid then
      let r1 := evalRLEPieceFSLP S u x
      let r2 := evalRLEPieceFSLP S v r1.pt
      let pc := compRLEPiece r1.piece r2.piece
      let dm := max d0 (max r1.maxTraceDepth (max r2.maxTraceDepth (rlePieceDepth pc)))
      ⟨pc, r2.pt, r1.ops + r2.ops + 1, dm, r1.ramCost + r2.ramCost + 4 * dm + 4⟩
    else ⟨.ray 0 0, x, 1, d0, d0 + 1⟩
  | .sq g =>
    if _ : g < gid then
      let r1 := evalRLEPieceFSLP S g x
      match applyRLEPiece r1.piece r1.pt with
      | some y2 =>
        let pc := compRLEPiece r1.piece r1.piece
        let dm := max d0 (max r1.maxTraceDepth (max (rleStackDepth y2) (rlePieceDepth pc)))
        ⟨pc, y2, r1.ops + 1, dm, r1.ramCost + 4 * dm + 4⟩
      | none =>
        let r2 := evalRLEPieceFSLP S g r1.pt
        let pc := compRLEPiece r1.piece r2.piece
        let dm := max d0 (max r1.maxTraceDepth (max r2.maxTraceDepth (rlePieceDepth pc)))
        ⟨pc, r2.pt, r1.ops + r2.ops + 1, dm, r1.ramCost + r2.ramCost + 4 * dm + 4⟩
    else ⟨.ray 0 0, x, 1, d0, d0 + 1⟩

/-- **Headline Theorem 7.1 (`theorem_evalRLEPieceFSLP_exact` — ZERO `Classical.choice`!)** -/
theorem theorem_evalRLEPieceFSLP_exact (S : List FSLPGate) (gid : Nat) (x : RLEDyadic) (hx : x.WF) :
    let res := evalRLEPieceFSLP S gid x
    res.piece.Sound (evalFSLP S gid) ∧
    res.pt.WF ∧
    evalRLEDyadic res.pt = (evalFSLP S gid).fwd (evalRLEDyadic x) ∧
    res.ramCost ≤ res.ops * (4 * res.maxTraceDepth + 4) := by
  have hall : ∀ g, ∀ (x : RLEDyadic), x.WF →
      let res := evalRLEPieceFSLP S g x
      res.piece.Sound (evalFSLP S g) ∧
      res.pt.WF ∧
      evalRLEDyadic res.pt = (evalFSLP S g).fwd (evalRLEDyadic x) ∧
      res.ramCost ≤ res.ops * (4 * res.maxTraceDepth + 4) := by
    intro g0
    refine nat_strong_ind (P := fun g => ∀ (x : RLEDyadic), x.WF →
      let res := evalRLEPieceFSLP S g x
      res.piece.Sound (evalFSLP S g) ∧
      res.pt.WF ∧
      evalRLEDyadic res.pt = (evalFSLP S g).fwd (evalRLEDyadic x) ∧
      res.ramCost ≤ res.ops * (4 * res.maxTraceDepth + 4)) ?_ g0
    intro gid ih x hx
    unfold evalRLEPieceFSLP evalFSLP
    cases hg : S.getD gid .id with
    | id =>
      dsimp only
      refine ⟨fun s bs _ => ⟨by omega, by simp [PosHomeo.id]⟩, hx, rfl, by omega⟩
    | genxPow m =>
      dsimp only
      have h1 := rleX0Pow_wf_and_exact m x hx
      refine ⟨pieceGenxPow_sound m x, h1.1, h1.2, by omega⟩
    | genXPow m =>
      dsimp only
      have h1 := rleX0InvPow_wf_and_exact m x hx
      refine ⟨pieceGenXPow_sound m x, h1.1, h1.2, by omega⟩
    | lift g =>
      dsimp only
      by_cases hlt : g < gid
      · rw [dif_pos hlt, if_pos hlt]
        cases hs : x.slot with
        | zero =>
          dsimp only
          refine ⟨liftZeroCell_sound _, hx, ?_, by omega⟩
          unfold evalRLEDyadic liftHomeo; dsimp only
          rw [hs, PosRat.addNat_zero, if_pos (fracPosVal_le_one _)]
        | succ s =>
          dsimp only
          have hr := ih g hlt ⟨s, x.runs⟩ hx
          dsimp only at hr
          rcases hr with ⟨hpc, hptwf, hpteq, hram⟩
          refine ⟨liftRLEPiece_sound hpc, hptwf, ?_, ?_⟩
          · unfold evalRLEDyadic liftHomeo; dsimp only
            have hgt : PosRat.one < PosRat.addNat (s + 1) (fracPosVal (expandRuns x.runs)) := by
              have hk : s + 1 = 1 + s := by omega
              rw [hk, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
            have hsub : PosRat.subOne (PosRat.addNat (s + 1) (fracPosVal (expandRuns x.runs))) =
                        PosRat.addNat s (fracPosVal (expandRuns x.runs)) := by
              have hk : s + 1 = 1 + s := by omega
              rw [hk, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
            rw [hs, if_neg (PosRat.lt_iff_not_le.mp hgt), hsub]
            unfold evalRLEDyadic at hpteq; dsimp only at hpteq
            rw [← hpteq, PosRat.addNat_add, Nat.add_comm 1]
          · have hdm : (evalRLEPieceFSLP S g ⟨s, x.runs⟩).maxTraceDepth ≤
                max (rleStackDepth x) (max (evalRLEPieceFSLP S g ⟨s, x.runs⟩).maxTraceDepth
                  (max (rleStackDepth ⟨(evalRLEPieceFSLP S g ⟨s, x.runs⟩).pt.slot + 1, (evalRLEPieceFSLP S g ⟨s, x.runs⟩).pt.runs⟩)
                       (rlePieceDepth (liftRLEPiece (evalRLEPieceFSLP S g ⟨s, x.runs⟩).piece)))) :=
              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            generalize (evalRLEPieceFSLP S g ⟨s, x.runs⟩).ramCost = rc at hram ⊢
            generalize (evalRLEPieceFSLP S g ⟨s, x.runs⟩).ops = op at hram ⊢
            generalize (evalRLEPieceFSLP S g ⟨s, x.runs⟩).maxTraceDepth = d1 at hram hdm ⊢
            generalize max (rleStackDepth x) (max d1 (max (rleStackDepth ⟨(evalRLEPieceFSLP S g ⟨s, x.runs⟩).pt.slot + 1, (evalRLEPieceFSLP S g ⟨s, x.runs⟩).pt.runs⟩)
              (rlePieceDepth (liftRLEPiece (evalRLEPieceFSLP S g ⟨s, x.runs⟩).piece)))) = dm at hdm ⊢
            have hr_bd : rc ≤ op * (4 * dm + 4) := Nat.le_trans hram (Nat.mul_le_mul_left op (by omega))
            have hadd : (op + 1) * (4 * dm + 4) = op * (4 * dm + 4) + (4 * dm + 4) := by rw [Nat.add_mul, Nat.one_mul]
            omega
      · rw [dif_neg hlt, if_neg hlt]
        refine ⟨fun s bs _ => ⟨by omega, by simp [PosHomeo.id]⟩, hx, rfl, by dsimp only; omega⟩
    | cat u v =>
      dsimp only
      by_cases hlt : u < gid ∧ v < gid
      · rw [dif_pos hlt, if_pos hlt]
        have hr1 := ih u hlt.1 x hx
        dsimp only at hr1
        rcases hr1 with ⟨hpc1, hwf1, heq1, hram1⟩
        have hr2 := ih v hlt.2 (evalRLEPieceFSLP S u x).pt hwf1
        dsimp only at hr2
        rcases hr2 with ⟨hpc2, hwf2, heq2, hram2⟩
        refine ⟨compRLEPiece_sound hpc1 hpc2, hwf2, by rw [heq2, heq1]; rfl, ?_⟩
        dsimp only
        have hd1 : (evalRLEPieceFSLP S u x).maxTraceDepth ≤
            max (rleStackDepth x) (max (evalRLEPieceFSLP S u x).maxTraceDepth
              (max (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).maxTraceDepth
                   (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S u x).piece (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).piece)))) :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hd2 : (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).maxTraceDepth ≤
            max (rleStackDepth x) (max (evalRLEPieceFSLP S u x).maxTraceDepth
              (max (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).maxTraceDepth
                   (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S u x).piece (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).piece)))) :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        generalize (evalRLEPieceFSLP S u x).ramCost = rc1 at hram1 ⊢
        generalize (evalRLEPieceFSLP S u x).ops = op1 at hram1 ⊢
        generalize (evalRLEPieceFSLP S u x).maxTraceDepth = d1 at hram1 hd1 hd2 ⊢
        generalize (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).ramCost = rc2 at hram2 ⊢
        generalize (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).ops = op2 at hram2 ⊢
        generalize (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).maxTraceDepth = d2 at hram2 hd1 hd2 ⊢
        generalize max (rleStackDepth x) (max d1 (max d2 (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S u x).piece (evalRLEPieceFSLP S v (evalRLEPieceFSLP S u x).pt).piece)))) = dm at hd1 hd2 ⊢
        have hm1 : rc1 ≤ op1 * (4 * dm + 4) := Nat.le_trans hram1 (Nat.mul_le_mul_left op1 (by omega))
        have hm2 : rc2 ≤ op2 * (4 * dm + 4) := Nat.le_trans hram2 (Nat.mul_le_mul_left op2 (by omega))
        have htot : (op1 + op2 + 1) * (4 * dm + 4) = op1 * (4 * dm + 4) + op2 * (4 * dm + 4) + (4 * dm + 4) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      · rw [dif_neg hlt, if_neg hlt]
        refine ⟨fun s bs _ => ⟨by omega, by simp [PosHomeo.id]⟩, hx, rfl, by dsimp only; omega⟩
    | sq g =>
      dsimp only
      by_cases hlt : g < gid
      · rw [dif_pos hlt, if_pos hlt]
        have hr1 := ih g hlt x hx
        dsimp only at hr1
        rcases hr1 with ⟨hpc1, hwf1, heq1, hram1⟩
        cases happ : applyRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g x).pt with
        | some y2 =>
          dsimp only
          rcases applyRLEPiece_sound hpc1 hwf1 happ with ⟨hwf2, heq2⟩
          refine ⟨compRLEPiece_sound hpc1 hpc1, hwf2, by rw [heq2, heq1]; rfl, ?_⟩
          have hd1 : (evalRLEPieceFSLP S g x).maxTraceDepth ≤
              max (rleStackDepth x) (max (evalRLEPieceFSLP S g x).maxTraceDepth
                (max (rleStackDepth y2) (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g x).piece)))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          generalize (evalRLEPieceFSLP S g x).ramCost = rc1 at hram1 ⊢
          generalize (evalRLEPieceFSLP S g x).ops = op1 at hram1 ⊢
          generalize (evalRLEPieceFSLP S g x).maxTraceDepth = d1 at hram1 hd1 ⊢
          generalize max (rleStackDepth x) (max d1 (max (rleStackDepth y2) (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g x).piece)))) = dm at hd1 ⊢
          have hm1 : rc1 ≤ op1 * (4 * dm + 4) := Nat.le_trans hram1 (Nat.mul_le_mul_left op1 (by omega))
          have htot : (op1 + 1) * (4 * dm + 4) = op1 * (4 * dm + 4) + (4 * dm + 4) := by rw [Nat.add_mul, Nat.one_mul]
          omega
        | none =>
          dsimp only
          have hr2 := ih g hlt (evalRLEPieceFSLP S g x).pt hwf1
          dsimp only at hr2
          rcases hr2 with ⟨hpc2, hwf2, heq2, hram2⟩
          refine ⟨compRLEPiece_sound hpc1 hpc2, hwf2, by rw [heq2, heq1]; rfl, ?_⟩
          have hd1 : (evalRLEPieceFSLP S g x).maxTraceDepth ≤
              max (rleStackDepth x) (max (evalRLEPieceFSLP S g x).maxTraceDepth
                (max (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).maxTraceDepth
                     (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).piece)))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          have hd2 : (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).maxTraceDepth ≤
              max (rleStackDepth x) (max (evalRLEPieceFSLP S g x).maxTraceDepth
                (max (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).maxTraceDepth
                     (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).piece)))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          generalize (evalRLEPieceFSLP S g x).ramCost = rc1 at hram1 ⊢
          generalize (evalRLEPieceFSLP S g x).ops = op1 at hram1 ⊢
          generalize (evalRLEPieceFSLP S g x).maxTraceDepth = d1 at hram1 hd1 hd2 ⊢
          generalize (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).ramCost = rc2 at hram2 ⊢
          generalize (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).ops = op2 at hram2 ⊢
          generalize (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).maxTraceDepth = d2 at hram2 hd1 hd2 ⊢
          generalize max (rleStackDepth x) (max d1 (max d2 (rlePieceDepth (compRLEPiece (evalRLEPieceFSLP S g x).piece (evalRLEPieceFSLP S g (evalRLEPieceFSLP S g x).pt).piece)))) = dm at hd1 hd2 ⊢
          have hm1 : rc1 ≤ op1 * (4 * dm + 4) := Nat.le_trans hram1 (Nat.mul_le_mul_left op1 (by omega))
          have hm2 : rc2 ≤ op2 * (4 * dm + 4) := Nat.le_trans hram2 (Nat.mul_le_mul_left op2 (by omega))
          have htot : (op1 + op2 + 1) * (4 * dm + 4) = op1 * (4 * dm + 4) + op2 * (4 * dm + 4) + (4 * dm + 4) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
      · rw [dif_neg hlt, if_neg hlt]
        refine ⟨fun s bs _ => ⟨by omega, by simp [PosHomeo.id]⟩, hx, rfl, by dsimp only; omega⟩
  exact hall gid x hx

/-! ### Part 7.3: Constructive Exponential `d_fwd` vs `O(1)` `d_sep_stack` & `d_trace_stack` Separation -/

def sqChainGates : Nat → List FSLPGate
  | 0 => [.genXPow 1]
  | k + 1 => sqChainGates k ++ [.sq k]

def expDfwdFSLP (k : Nat) : List FSLPGate :=
  sqChainGates k ++ [.lift k, .genxPow 1, .cat (k + 2) (k + 1)]

theorem sqChainGates_length (k : Nat) : (sqChainGates k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [sqChainGates, ih]

theorem expDfwdFSLP_length (k : Nat) : (expDfwdFSLP k).length = k + 4 := by
  simp [expDfwdFSLP, sqChainGates_length]

private theorem sqChainGates_getD_lt :
    ∀ (k i : Nat), i ≤ k →
      (sqChainGates k).getD i .id = (if i == 0 then .genXPow 1 else .sq (i - 1))
  | 0, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | k + 1, i, hi => by
    unfold sqChainGates
    by_cases hle : i ≤ k
    · have hlt : i < (sqChainGates k).length := by rw [sqChainGates_length]; omega
      simp only [List.getD, List.getElem?_append_left hlt]
      exact sqChainGates_getD_lt k i hle
    · have heq : i = k + 1 := by omega
      subst heq
      have hlen : (sqChainGates k).length = k + 1 := sqChainGates_length k
      simp only [List.getD, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
                 List.getElem?_cons_zero, Option.getD_some]
      simp

private theorem expDfwdFSLP_getD_sq (k i : Nat) (hi : i ≤ k) :
    (expDfwdFSLP k).getD i .id = (if i == 0 then .genXPow 1 else .sq (i - 1)) := by
  unfold expDfwdFSLP
  have hlt : i < (sqChainGates k).length := by rw [sqChainGates_length]; omega
  simp only [List.getD, List.getElem?_append_left hlt]
  exact sqChainGates_getD_lt k i hi

private theorem expDfwdFSLP_getD_tail0 (k : Nat) :
    (expDfwdFSLP k).getD (k + 1) .id = .lift k := by
  unfold expDfwdFSLP
  have hlen : (sqChainGates k).length = k + 1 := sqChainGates_length k
  simp only [List.getD, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
             List.getElem?_cons_zero, Option.getD_some]

private theorem expDfwdFSLP_getD_tail1 (k : Nat) :
    (expDfwdFSLP k).getD (k + 2) .id = .genxPow 1 := by
  unfold expDfwdFSLP
  have hlen : (sqChainGates k).length = k + 1 := sqChainGates_length k
  have hle : (sqChainGates k).length ≤ k + 2 := by omega
  have hsub : k + 2 - (k + 1) = 1 := by omega
  simp only [List.getD, List.getElem?_append_right hle, hlen, hsub,
             List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private theorem expDfwdFSLP_getD_tail2 (k : Nat) :
    (expDfwdFSLP k).getD (k + 3) .id = .cat (k + 2) (k + 1) := by
  unfold expDfwdFSLP
  have hlen : (sqChainGates k).length = k + 1 := sqChainGates_length k
  have hle : (sqChainGates k).length ≤ k + 3 := by omega
  have hsub : k + 3 - (k + 1) = 2 := by omega
  simp only [List.getD, List.getElem?_append_right hle, hlen, hsub,
             List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem expDfwdFSLP_wf (k : Nat) : WFFSLP (expDfwdFSLP k) := by
  intro i hi
  rw [expDfwdFSLP_length] at hi
  by_cases h1 : i ≤ k
  · rw [expDfwdFSLP_getD_sq k i h1]
    cases i with
    | zero => trivial
    | succ m =>
      have hne : (m + 1 == 0) = false := rfl
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hcases : i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [expDfwdFSLP_getD_tail0]; omega
    · rw [expDfwdFSLP_getD_tail1]; trivial
    · rw [expDfwdFSLP_getD_tail2]; exact ⟨by omega, by omega⟩

private theorem evalRLEPiece_sqChain (k i : Nat) (hi : i ≤ k) :
    let res := evalRLEPieceFSLP (expDfwdFSLP k) i rleOne
    res.piece = .cell 0 [] 0 [(false, 2 ^ i)] ∧
    res.pt = ⟨0, [(false, 2 ^ i)]⟩ ∧
    res.ops = i + 1 ∧
    res.maxTraceDepth ≤ 1 := by
  induction i with
  | zero =>
    unfold evalRLEPieceFSLP
    rw [expDfwdFSLP_getD_sq k 0 (Nat.zero_le k)]
    have h0 : (0 == 0) = true := rfl
    rw [h0, if_pos rfl]; dsimp only
    refine ⟨rfl, rfl, rfl, by decide⟩
  | succ m ih =>
    have hm : m ≤ k := by omega
    rcases ih hm with ⟨hpc, hpt, hops, hd⟩
    unfold evalRLEPieceFSLP
    rw [expDfwdFSLP_getD_sq k (m + 1) hi]
    have hneq : (m + 1 == 0) = false := rfl
    rw [hneq, if_neg Bool.false_ne_true]; dsimp only
    rw [Nat.add_sub_cancel, dif_pos (Nat.lt_succ_self m)]
    rw [hpc, hpt]
    have happ : applyRLEPiece (.cell 0 [] 0 [(false, 2 ^ m)]) ⟨0, [(false, 2 ^ m)]⟩ =
                some ⟨0, [(false, 2 ^ (m + 1))]⟩ := by
      unfold applyRLEPiece rleStripPrefix rleCat rleCanon rlePush
      have hpos : (2 ^ m == 0) = false := by
        have hgt : 0 < 2 ^ m := Nat.two_pow_pos m
        cases h : 2 ^ m with | zero => omega | succ _ => rfl
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hpos2 : (2 ^ (m + 1) == 0) = false := by
        have hgt : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
        cases h : 2 ^ (m + 1) with | zero => omega | succ _ => rfl
      have h00 : (0 == 0) = true := rfl
      have hff : (false == false) = true := rfl
      simp only [h00, hff, hpos, hpow, hpos2, rleCanon, ↓reduceIte, Bool.false_eq_true]
    rw [happ]; dsimp only
    have hcomp : compRLEPiece (.cell 0 [] 0 [(false, 2 ^ m)]) (.cell 0 [] 0 [(false, 2 ^ m)]) =
                 .cell 0 [] 0 [(false, 2 ^ (m + 1))] := by
      unfold compRLEPiece rleDiffPrefix rleStrictStripPrefix rleCat
      have hpos : (2 ^ m == 0) = false := by
        have hgt : 0 < 2 ^ m := Nat.two_pow_pos m
        cases h : 2 ^ m with | zero => omega | succ _ => rfl
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have h00 : (0 == 0) = true := rfl
      have hff : (false == false) = true := rfl
      simp only [h00, hff, hpos, hpow, ↓reduceIte, Bool.false_eq_true]
    rw [hcomp]
    refine ⟨rfl, rfl, by rw [hops], ?_⟩
    unfold rleOne at hd
    simp only [rleOne, rleStackDepth, rlePieceDepth, List.length_nil, List.length_cons]
    omega

/-- **Headline Theorem 7.2 (`theorem_rle_topsign_poly_despite_exp_dfwd` — ZERO `Classical.choice`!)**:
    Constructive exponential `d_fwd = 2^k` vs `O(k)` deterministic `RLE-Stack TopSign` separation
    (`d_sep_stack = 1`, `d_trace_stack ≤ 2`, `ops = k + 4`, `ramCost ≤ (k + 4) * 12`) plus
    `< 1` twin `1 - 2^{-(2^k + 1)}` (`d_fwd = d_lead1 = 2^k + 1`, `d_sep_stack = 2`). -/
theorem theorem_rle_topsign_poly_despite_exp_dfwd (k : Nat) :
    let S := expDfwdFSLP k
    let res := evalRLEPieceFSLP S (k + 3) rleOne
    let yMinus := rleFcInvPow (2 ^ k) rleHalf
    S.length = k + 4 ∧
    WFFSLP S ∧
    res.pt = ⟨1, [(false, 2 ^ k)]⟩ ∧
    evalRLEDyadic res.pt = (evalFSLP S (k + 3)).fwd PosRat.one ∧
    rleRawBitDepth res.pt = 2 ^ k ∧
    rleStackDepth res.pt = 1 ∧
    res.maxTraceDepth ≤ 2 ∧
    res.ops = k + 4 ∧
    res.ramCost ≤ (k + 4) * 12 ∧
    rleCompareToOne res.pt = 1 ∧
    posHomeoTopSign (evalFSLP S (k + 3)) = true ∧
    yMinus = ⟨0, [(true, 2 ^ k), (false, 1)]⟩ ∧
    rleRawBitDepth yMinus = 2 ^ k + 1 ∧
    rleLead1Depth yMinus = 2 ^ k + 1 ∧
    rleStackDepth yMinus = 2 ∧
    rleCompareToOne yMinus = -1 := by
  have hex := theorem_evalRLEPieceFSLP_exact (expDfwdFSLP k) (k + 3) rleOne rleOne_wf
  dsimp only at hex
  have hsq := evalRLEPiece_sqChain k k (Nat.le_refl k)
  dsimp only at hsq
  rcases hsq with ⟨hsq_pc, hsq_pt, hsq_ops, hsq_d⟩
  have hg2 : evalRLEPieceFSLP (expDfwdFSLP k) (k + 2) rleOne =
      ⟨.cell 0 [(true, 1)] 1 [], ⟨1, []⟩, 1, 1, 3⟩ := by
    unfold evalRLEPieceFSLP
    rw [expDfwdFSLP_getD_tail1]; rfl
  have hg1 :
      let r1 := evalRLEPieceFSLP (expDfwdFSLP k) (k + 1) ⟨1, []⟩
      r1.piece = .cell 1 [] 1 [(false, 2 ^ k)] ∧
      r1.pt = ⟨1, [(false, 2 ^ k)]⟩ ∧
      r1.ops = k + 2 ∧
      r1.maxTraceDepth ≤ 1 := by
    unfold evalRLEPieceFSLP
    rw [expDfwdFSLP_getD_tail0]; dsimp only
    rw [dif_pos (by omega : k < k + 1)]; dsimp only
    unfold rleOne at hsq_pc hsq_pt hsq_ops hsq_d
    rw [hsq_pc, hsq_pt, hsq_ops]
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [rleStackDepth, rlePieceDepth, liftRLEPiece, List.length_nil, List.length_cons]
    omega
  rcases hg1 with ⟨hg1_pc, hg1_pt, hg1_ops, hg1_d⟩
  have hroot :
      let res := evalRLEPieceFSLP (expDfwdFSLP k) (k + 3) rleOne
      res.pt = ⟨1, [(false, 2 ^ k)]⟩ ∧
      res.ops = k + 4 ∧
      res.maxTraceDepth ≤ 2 := by
    unfold evalRLEPieceFSLP
    rw [expDfwdFSLP_getD_tail2]; dsimp only
    rw [dif_pos ⟨by omega, by omega⟩]; dsimp only
    rw [hg2]; dsimp only
    rw [hg1_pc, hg1_pt, hg1_ops]
    refine ⟨rfl, by omega, ?_⟩
    have hcp : rlePieceDepth (compRLEPiece (.cell 0 [(true, 1)] 1 []) (.cell 1 [] 1 [(false, 2 ^ k)])) = 1 := by
      unfold compRLEPiece rleDiffPrefix rleStrictStripPrefix rleCat rlePieceDepth
      have h11 : (1 == 1) = true := rfl
      have hpos : (2 ^ k == 0) = false := by
        have hgt : 0 < 2 ^ k := Nat.two_pow_pos k
        cases h : 2 ^ k with | zero => omega | succ _ => rfl
      simp only [h11, hpos, ↓reduceIte, Bool.false_eq_true]; rfl
    rw [hcp]
    simp only [rleOne, rleStackDepth, List.length_nil]
    omega
  rcases hroot with ⟨hpt, hops, hd⟩
  have hval : evalRLEDyadic (evalRLEPieceFSLP (expDfwdFSLP k) (k + 3) rleOne).pt =
              (evalFSLP (expDfwdFSLP k) (k + 3)).fwd PosRat.one := by
    rw [← rleOne_eval]; exact hex.2.2.1
  have hram : (evalRLEPieceFSLP (expDfwdFSLP k) (k + 3) rleOne).ramCost ≤ (k + 4) * 12 := by
    have h1 := hex.2.2.2
    rw [hops] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (k + 4) (by omega))
  have hcmp : rleCompareToOne (evalRLEPieceFSLP (expDfwdFSLP k) (k + 3) rleOne).pt = 1 := by
    rw [hpt]; rfl
  have hts : posHomeoTopSign (evalFSLP (expDfwdFSLP k) (k + 3)) = true := by
    have hgt : PosRat.one < evalRLEDyadic (evalRLEPieceFSLP (expDfwdFSLP k) (k + 3) rleOne).pt :=
      (theorem_rle_compareToOne_exact _ hex.2.1).1.mp hcmp
    rw [hval] at hgt
    exact decide_eq_true hgt
  have hym : rleFcInvPow (2 ^ k) rleHalf = ⟨0, [(true, 2 ^ k), (false, 1)]⟩ := by
    unfold rleFcInvPow rleHalf
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hne0 : (2 ^ k == 0) = false := by cases h : 2 ^ k with | zero => omega | succ _ => rfl
    have hle : ¬ (2 ^ k + 1 ≤ 1) := by omega
    simp only [hne0, Nat.lt_irrefl, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hle, Nat.sub_self, Nat.sub_zero]
  refine ⟨expDfwdFSLP_length k, expDfwdFSLP_wf k, hpt, hval,
          by rw [hpt]; simp [rleRawBitDepth, rleRawBitDepthList],
          by rw [hpt]; rfl,
          hd, hops, hram, hcmp, hts, hym,
          by rw [hym]; simp [rleRawBitDepth, rleRawBitDepthList],
          by rw [hym]; simp [rleLead1Depth],
          by rw [hym]; rfl,
          by rw [hym]; rfl⟩

/-! ### Part 7.4: Constructive Exponential `d_trace_stack` vs `O(1)` `d_sep_stack` Separation on Abstract `F`-SLPs -/

def altPumpHomeo : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (liftHomeo genX) (liftHomeo genX)) genx

def altFT : Nat → List (Bool × Nat)
  | 0 => []
  | m + 1 => (false, 1) :: (true, 1) :: altFT m

theorem altFT_length (m : Nat) : (altFT m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [altFT, ih]; omega

theorem altPump_step_false (k0 : Nat) (rest0 : List (Bool × Nat))
    (hrs : RunsCanonical ((false, k0) :: rest0)) :
    altPumpHomeo.fwd (evalRLEDyadic ⟨2, (false, k0) :: rest0⟩) =
      evalRLEDyadic ⟨2, (false, 1) :: (true, 1) :: (false, k0) :: rest0⟩ ∧
    RunsCanonical ((false, 1) :: (true, 1) :: (false, k0) :: rest0) := by
  have hwf_out : RunsCanonical ((false, 1) :: (true, 1) :: (false, k0) :: rest0) :=
    ⟨by decide, by decide, ⟨by decide, by decide, hrs⟩⟩
  refine ⟨?_, hwf_out⟩
  have h1 : altPumpHomeo.fwd (evalRLEDyadic ⟨2, (false, k0) :: rest0⟩) =
            evalRLEDyadic (rleX0 (rleX1Inv (rleX1Inv ⟨2, (false, k0) :: rest0⟩))) := by
    unfold altPumpHomeo PosHomeo.comp; dsimp only
    have hw1 : (rleX1Inv ⟨2, (false, k0) :: rest0⟩).WF := rleX1Inv_wf _ hrs
    have hw2 : (rleX1Inv (rleX1Inv ⟨2, (false, k0) :: rest0⟩)).WF := rleX1Inv_wf _ hw1
    rw [rleX0_exact _ hw2, rleX1Inv_exact, rleX1Inv_exact]
  rw [h1]; rfl

theorem altPump_iter_exact (m : Nat) :
    let y := (⟨2, altFT m ++ [(false, 1)]⟩ : RLEDyadic)
    y.WF ∧
    (iterPosHomeo altPumpHomeo m).fwd (evalRLEDyadic ⟨2, [(false, 1)]⟩) = evalRLEDyadic y ∧
    rleStackDepth y = 2 * m + 1 := by
  induction m with
  | zero => exact ⟨⟨by decide, rfl⟩, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hwf, heq, hlen⟩
    have hhead : ∃ k0 rest0, altFT k ++ [(false, 1)] = (false, k0) :: rest0 := by
      cases k with
      | zero => exact ⟨1, [], rfl⟩
      | succ k' => exact ⟨1, (true, 1) :: (altFT k' ++ [(false, 1)]), rfl⟩
    rcases hhead with ⟨k0, rest0, hhd⟩
    have hstep := altPump_step_false k0 rest0 (hhd ▸ hwf)
    have hwf' : RunsCanonical (altFT (k + 1) ++ [(false, 1)]) := by
      change RunsCanonical ((false, 1) :: (true, 1) :: (altFT k ++ [(false, 1)]))
      rw [hhd]; exact hstep.2
    refine ⟨hwf', ?_, ?_⟩
    · change altPumpHomeo.fwd ((iterPosHomeo altPumpHomeo k).fwd (evalRLEDyadic ⟨2, [(false, 1)]⟩)) = _
      rw [heq]
      have hsub : (⟨2, altFT k ++ [(false, 1)]⟩ : RLEDyadic) = ⟨2, (false, k0) :: rest0⟩ := by rw [hhd]
      rw [hsub, hstep.1]
      change evalRLEDyadic ⟨2, (false, 1) :: (true, 1) :: (false, k0) :: rest0⟩ =
             evalRLEDyadic ⟨2, (false, 1) :: (true, 1) :: (altFT k ++ [(false, 1)])⟩
      rw [hhd]
    · unfold rleStackDepth; simp [altFT_length]

/-- **Headline Theorem 7.3 (`theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack` — ZERO `Classical.choice`!)** -/
theorem theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack (k : Nat) :
    let p : PosHomeo := PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx
    let uPow : PosHomeo := iterPosHomeo altPumpHomeo (2 ^ k)
    let gFull : PosHomeo := PosHomeo.comp (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp p uPow) uPow.inv) p.inv) genX
    let yMid : RLEDyadic := ⟨2, altFT (2 ^ k) ++ [(false, 1)]⟩
    yMid.WF ∧
    (PosHomeo.comp p uPow).fwd PosRat.one = evalRLEDyadic yMid ∧
    rleStackDepth yMid = 2 ^ (k + 1) + 1 ∧
    gFull.fwd PosRat.one = evalRLEDyadic rleHalf ∧
    rleStackDepth rleHalf = 1 := by
  have hp1 : (PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx).fwd PosRat.one =
             evalRLEDyadic ⟨2, [(false, 1)]⟩ := by
    rw [← rleOne_eval]
    change genx.fwd ((liftHomeo genX).fwd (genx.fwd (evalRLEDyadic rleOne))) = _
    rw [← rleX0_exact rleOne rleOne_wf, ← rleX1Inv_exact, ← rleX0_exact _ (rleX1Inv_wf _ (rleX0_wf _ rleOne_wf))]
    rfl
  have hmid := altPump_iter_exact (2 ^ k)
  dsimp only at hmid
  rcases hmid with ⟨hwf, heq, hlen⟩
  refine ⟨hwf, ?_, ?_, ?_, rfl⟩
  · change (iterPosHomeo altPumpHomeo (2 ^ k)).fwd ((PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx).fwd PosRat.one) = _
    rw [hp1, heq]
  · rw [hlen, Nat.pow_succ]; omega
  · change genX.fwd ((PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx).bwd
      ((iterPosHomeo altPumpHomeo (2 ^ k)).bwd ((iterPosHomeo altPumpHomeo (2 ^ k)).fwd
      ((PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx).fwd PosRat.one)))) = _
    rw [(iterPosHomeo altPumpHomeo (2 ^ k)).bwd_fwd,
        (PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx).bwd_fwd,
        ← rleOne_eval, ← rleX0Inv_exact]
    rfl

/-! ### Part 7.5: Pure-Kernel Certified Witnesses Matching Pillar 1's Hardest `S4b` & Huge-`d_fwd` Queries -/

def rle_Cpl3way_1493 : RLEDyadic :=
  ⟨0, [(true, 4), (false, 3), (true, 1), (false, 3), (true, 1), (false, 1)]⟩

def rle_CplN5_1063 : RLEDyadic :=
  ⟨0, [(true, 4), (false, 2), (true, 1), (false, 3), (true, 1), (false, 1)]⟩

def rle_CplH7_param (k : Nat) : RLEDyadic :=
  ⟨0, [(true, k - 1), (false, k - 1), (true, 1), (false, 1)]⟩

def rle_Cpl3way_1258_fwd : RLEDyadic := ⟨5, [(false, 4), (true, 1), (false, 1)]⟩
def rle_Cpl3way_1258_inv : RLEDyadic := ⟨0, [(true, 2), (false, 2), (true, 1), (false, 1)]⟩

def rle_RC2_24_st334 : RLEDyadic := ⟨1, [(false, 25165826)]⟩
def rle_RC2_24_st343 : RLEDyadic := ⟨1, [(false, 2), (true, 1), (false, 25165824)]⟩

private def qposFracVal : List Bool → QPos
  | [] => ⟨1, 1, by decide, by decide⟩
  | false :: rest => QPos.half (qposFracVal rest)
  | true :: rest => QPos.half (QPos.addNat 1 (qposFracVal rest))

private theorem fracPosVal_eq_qpos (bs : List Bool) :
    fracPosVal bs = Quotient.mk QPos.setoid (qposFracVal bs) := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b with
    | false => change PosRat.half (fracPosVal tl) = _; rw [ih]; rfl
    | true => change PosRat.half (PosRat.addNat 1 (fracPosVal tl)) = _; rw [ih]; rfl

private theorem evalRLEDyadic_eq_mkQ (x : RLEDyadic) (n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (heq : (QPos.addNat x.slot (qposFracVal (expandRuns x.runs))).num * d =
           n * (QPos.addNat x.slot (qposFracVal (expandRuns x.runs))).den) :
    evalRLEDyadic x = PosRat.mkQ n d hn hd := by
  unfold evalRLEDyadic
  rw [fracPosVal_eq_qpos]
  exact Quotient.sound heq

/-- **Headline Witness Theorem 7.4 (`theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b` — ZERO `Classical.choice`!)** -/
theorem theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b :
    (rle_Cpl3way_1493.WF ∧
      evalRLEDyadic rle_Cpl3way_1493 = PosRat.mkQ 7715 8192 (by decide) (by decide) ∧
      rleRawBitDepth rle_Cpl3way_1493 = 13 ∧ rleStackDepth rle_Cpl3way_1493 = 6 ∧
      rleLead1Depth rle_Cpl3way_1493 = 5 ∧ rleCompareToOne rle_Cpl3way_1493 = -1) ∧
    (rle_CplN5_1063.WF ∧
      evalRLEDyadic rle_CplN5_1063 = PosRat.mkQ 3875 4096 (by decide) (by decide) ∧
      rleRawBitDepth rle_CplN5_1063 = 12 ∧ rleStackDepth rle_CplN5_1063 = 6 ∧
      rleLead1Depth rle_CplN5_1063 = 5 ∧ rleCompareToOne rle_CplN5_1063 = -1) ∧
    (rle_Cpl3way_1258_fwd.WF ∧ rle_Cpl3way_1258_inv.WF ∧
      evalRLEDyadic rle_Cpl3way_1258_fwd = PosRat.mkQ 323 64 (by decide) (by decide) ∧
      evalRLEDyadic rle_Cpl3way_1258_inv = PosRat.mkQ 51 64 (by decide) (by decide) ∧
      rleCompareToOne rle_Cpl3way_1258_fwd = 1 ∧ rleLead1Depth rle_Cpl3way_1258_inv = 3) := by
  refine ⟨⟨⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩⟩⟩⟩,
           evalRLEDyadic_eq_mkQ _ 7715 8192 _ _ (by decide), by decide, by decide, by decide, by decide⟩,
          ⟨⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩⟩⟩⟩,
           evalRLEDyadic_eq_mkQ _ 3875 4096 _ _ (by decide), by decide, by decide, by decide, by decide⟩,
          ⟨⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩,
           ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩⟩,
           evalRLEDyadic_eq_mkQ _ 323 64 _ _ (by decide),
           evalRLEDyadic_eq_mkQ _ 51 64 _ _ (by decide),
           by decide, by decide⟩⟩

/-- **Headline Witness Theorem 7.5 (`theorem_witness_CplH7_parametric_S4b_and_RC2_24` — ZERO `Classical.choice`!)** -/
theorem theorem_witness_CplH7_parametric_S4b_and_RC2_24 :
    (∀ k : Nat, 2 ≤ k →
      (rle_CplH7_param k).WF ∧
      rleRawBitDepth (rle_CplH7_param k) = 2 * k ∧
      rleLead1Depth (rle_CplH7_param k) = k ∧
      rleStackDepth (rle_CplH7_param k) = 4 ∧
      rleCompareToOne (rle_CplH7_param k) = -1) ∧
    (evalRLEDyadic (rle_CplH7_param 4) = PosRat.mkQ 227 256 (by decide) (by decide) ∧
     evalRLEDyadic (rle_CplH7_param 5) = PosRat.mkQ 963 1024 (by decide) (by decide) ∧
     evalRLEDyadic (rle_CplH7_param 6) = PosRat.mkQ 3971 4096 (by decide) (by decide) ∧
     evalRLEDyadic (rle_CplH7_param 8) = PosRat.mkQ 65027 65536 (by decide) (by decide) ∧
     evalRLEDyadic (rle_CplH7_param 10) = PosRat.mkQ 1046531 1048576 (by decide) (by decide)) ∧
    (rle_RC2_24_st334.WF ∧ rleRawBitDepth rle_RC2_24_st334 = 25165826 ∧
      rleStackDepth rle_RC2_24_st334 = 1 ∧ rleCompareToOne rle_RC2_24_st334 = 1) ∧
    (rle_RC2_24_st343.WF ∧ rleRawBitDepth rle_RC2_24_st343 = 25165827 ∧
      rleStackDepth rle_RC2_24_st343 = 3 ∧ rleCompareToOne rle_RC2_24_st343 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨⟨by omega, by decide, ⟨by omega, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩⟩,
            by simp only [rle_CplH7_param, rleRawBitDepth, rleRawBitDepthList]; omega,
            by simp only [rle_CplH7_param, rleLead1Depth, Nat.lt_irrefl, ↓reduceIte]; omega,
            rfl, rfl⟩
  · refine ⟨evalRLEDyadic_eq_mkQ _ 227 256 _ _ (by decide),
            evalRLEDyadic_eq_mkQ _ 963 1024 _ _ (by decide),
            evalRLEDyadic_eq_mkQ _ 3971 4096 _ _ (by decide),
            evalRLEDyadic_eq_mkQ _ 65027 65536 _ _ (by decide),
            evalRLEDyadic_eq_mkQ _ 1046531 1048576 _ _ (by decide)⟩
  · exact ⟨⟨by decide, rfl⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, ⟨by decide, by decide, ⟨by decide, rfl⟩⟩⟩, by decide, by decide, by decide⟩


/-! ============================================================================
    SECTION 8: Concrete Operational `OpNet` Highway #3 `DetPolyRAM` From
               Bounded `d_trace_stack` & Track 59C Crown Master Theorem
               (100% ZERO `Classical.choice`!)
    ============================================================================ -/

/-- Concrete executable `RLE-Stack TopSign` direction callback for `H3OpNet` (`dup_comm`):
    evaluates the compressed `F`-SLP `(S, gid)` on `1` (`rleOne`) using `evalRLEPieceFSLP`
    (with `O(1)` power-run skipping and squaring piece compression) and extracts `TopSign`
    in `O(1)` via `rleTopSign` (`0 < res.pt.slot`) — ZERO flattening, ZERO external oracle,
    ZERO randomness, and ZERO `Classical.choice`! -/
def rleFSLPDirection (S : List FSLPGate) (gid : Nat) : Bool × Nat :=
  let res := evalRLEPieceFSLP S gid rleOne
  (rleTopSign res.pt, res.ramCost + 2)

/-- **Headline Theorem 8.1 (`theorem_rleFSLPDirection_exact_and_poly` — ZERO `Classical.choice`!)**:
    1. For EVERY compressed `F`-SLP `(S, gid)`, `(rleFSLPDirection S gid).1` equals the exact
       semantic `posHomeoTopSign (evalFSLP S gid)` (`decide (1 < g(1))`) AND agrees with
       `rleCompareToOne` (`= 1 ↔ g(1) > 1`, `= 0 ↔ g(1) = 1`, `= -1 ↔ g(1) < 1`).
    2. Whenever `maxTraceDepth ≤ B` and `ops ≤ V`, its exact RAM cost satisfies
       `(rleFSLPDirection S gid).2 ≤ V * (4 * B + 4) + 2` — with ZERO dependence on raw dyadic
       bit-depth `d_fwd`, expanded word length `W_ext`, or raw prefix length `P_raw`! -/
theorem theorem_rleFSLPDirection_exact_and_poly
    (S : List FSLPGate) (gid B V : Nat)
    (hDepth : (evalRLEPieceFSLP S gid rleOne).maxTraceDepth ≤ B)
    (hOps : (evalRLEPieceFSLP S gid rleOne).ops ≤ V) :
    (rleFSLPDirection S gid).1 = posHomeoTopSign (evalFSLP S gid) ∧
    (rleFSLPDirection S gid).2 ≤ V * (4 * B + 4) + 2 := by
  have hex := theorem_evalRLEPieceFSLP_exact S gid rleOne rleOne_wf
  dsimp only at hex
  rcases hex with ⟨_, hwf, hptEq, hram⟩
  rw [rleOne_eval] at hptEq
  have hcmp := (theorem_rle_compareToOne_exact _ hwf).2.2.2
  rw [hptEq] at hcmp
  constructor
  · unfold rleFSLPDirection posHomeoTopSign; dsimp only
    by_cases hgt : PosRat.one < (evalFSLP S gid).fwd PosRat.one
    · rw [decide_eq_true hgt]; exact hcmp.mpr hgt
    · rw [decide_eq_false hgt]
      cases hts : rleTopSign (evalRLEPieceFSLP S gid rleOne).pt with
      | false => rfl
      | true => exact False.elim (hgt (hcmp.mp hts))
  · unfold rleFSLPDirection; dsimp only
    have h1 : (evalRLEPieceFSLP S gid rleOne).ramCost ≤ V * (4 * B + 4) :=
      Nat.le_trans hram (Nat.mul_le_mul hOps (by omega))
    omega

/-- Pure-kernel concrete execution witness for `evalRLEPieceFSLP` on `expDfwdFSLP 24`:
    evaluates `g(1) = 1 + 2^{-16,777,216}` (`d_fwd = 2^{24} = 16,777,216` raw bits!) inside Lean's
    kernel (`by decide`) in ONLY `28` RLE operations with `d_sep_stack = 1`, `d_trace_stack ≤ 2`,
    and `TopSign = true`! -/
theorem theorem_witness_evalRLEPiece_expDfwd24_kernel :
    let res := evalRLEPieceFSLP (expDfwdFSLP 24) 27 rleOne
    res.pt = ⟨1, [(false, 16777216)]⟩ ∧
    rleRawBitDepth res.pt = 16777216 ∧
    rleStackDepth res.pt = 1 ∧
    res.ops = 28 ∧
    res.maxTraceDepth ≤ 2 ∧
    (rleFSLPDirection (expDfwdFSLP 24) 27).1 = true ∧
    (rleFSLPDirection (expDfwdFSLP 24) 27).2 ≤ 338 := by
  have h := theorem_rle_topsign_poly_despite_exp_dfwd 24
  dsimp only at h
  rcases h with ⟨_, _, hpt, _, hraw, hstk, htr, hops, hram, _, _, _, _, _, _, _⟩
  refine ⟨hpt, hraw, hstk, hops, htr, ?_, ?_⟩
  · unfold rleFSLPDirection; dsimp only; rw [hpt]; decide
  · unfold rleFSLPDirection; dsimp only
    change (evalRLEPieceFSLP (expDfwdFSLP 24) (24 + 3) rleOne).ramCost + 2 ≤ 338
    omega

/-- **Headline Theorem 8.2 (`theorem_opNet_detPolyRAM_of_bounded_dTraceStack` — ZERO `Classical.choice`!)**:
    Concrete `OpNet` Highway #3 (`54A` `O(1)` `oa ≠ ob` + `57C`/`58C` Lohrey `CompWP(F_2)` +
    executable `RLE-Stack TopSign` `rleFSLPDirection` on surviving `S3 ∪ S4b` `dup_comm` queries)
    parameterized by explicit trace bounds `d_trace_stack ≤ B` and `ops ≤ V` (with ZERO bound
    on raw `d_fwd`, ZERO bound on `W_ext`, ZERO bound on `P_raw`, ZERO external oracle!). -/
theorem theorem_opNet_detPolyRAM_of_bounded_dTraceStack
    (X : WireSem) (hX : X.aInf = -1)
    (bridgeOf : Nat → WireSem → WireSem) (hBridge : ∀ k w, (bridgeOf k w).aInf = w.aInf - 1)
    (B V B0 : Nat)
    (ct : ClosedTerm) (sched : List (Nat × Nat))
    (h3_0 : H3OpNet) (hSlp0 : h3_0.slp.length ≤ B0 * (ct.term.size + 1)) (hCost0 : h3_0.ramCost = 0)
    (querySLP : Nat → Nat → Nat → List FSLPGate)
    (queryGate : Nat → Nat → Nat → Nat)
    (hTraceBound : ∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).maxTraceDepth ≤ B)
    (hOpsBound : ∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).ops ≤ V)
    (hCoupled : H3TraceCoupled bridgeOf
      (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
      0 (translateOpNet X ct) h3_0 sched) :
    let n := ct.term.size
    let u := sched.length
    let rOp := runOpSched bridgeOf (translateOpNet X ct) sched
    let rH3 := runH3OpSched
      (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
      0 h3_0 sched
    eraseOpNet rOp.1 = eraseH3OpNet rH3.1 ∧
    rOp.2 = rH3.2 ∧
    WFF2SLP rH3.1.slp ∧
    rH3.1.slp.length ≤ B0 * (n + 1) + 3 * u ∧
    rH3.1.ramCost ≤ u * (19 + lohreyPolyCoeff * (B0 * (n + 1) + 3 * u + 1) ^ lohreyPolyDeg + V * (4 * B + 4)) ∧
    (∀ idx uid vid, (rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid)).1 =
      posHomeoTopSign (evalFSLP (querySLP idx uid vid) (queryGate idx uid vid))) ∧
    (∀ uNd ∈ rOp.1.nodes, ∀ vNd ∈ rOp.1.nodes, ∀ em ∈ rOp.1.wires,
      uNd.tag = .posTag .dupPos → vNd.tag = .negTag .dupNeg →
      em.src = .node uNd.id .p0 → em.dst = .node vNd.id .p0 →
      uNd.origin = vNd.origin → (pnQueryWire uNd vNd em).aInf = 0) := by
  let stepDir : Nat → H3DirCallback := fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid)
  have hDirBd : ∀ idx uid vid, (stepDir idx uid vid).2 ≤ V * (4 * B + 4) + 2 :=
    fun idx uid vid => (theorem_rleFSLPDirection_exact_and_poly (querySLP idx uid vid) (queryGate idx uid vid) B V
      (hTraceBound idx uid vid) (hOpsBound idx uid vid)).2
  have htr := theorem_opNet_highway3_trace_bisim bridgeOf stepDir (V * (4 * B + 4) + 2) hDirBd
    sched 0 (translateOpNet X ct) h3_0 hCoupled
  dsimp only at htr ⊢
  rcases htr with ⟨htop, hpns, hwf, hslp, hcost⟩
  refine ⟨htop, hpns, hwf, by dsimp only [stepDir] at hslp; omega, ?_,
    fun idx uid vid => (theorem_rleFSLPDirection_exact_and_poly _ _ B V (hTraceBound idx uid vid) (hOpsBound idx uid vid)).1,
    theorem_opNet_sameOrigin_aInf_zero X hX bridgeOf hBridge ct sched⟩
  rw [hCost0, Nat.zero_add] at hcost
  have hpow : (h3_0.slp.length + 3 * sched.length + 1) ^ lohreyPolyDeg ≤
              (B0 * (ct.term.size + 1) + 3 * sched.length + 1) ^ lohreyPolyDeg :=
    nat_pow_mono_base (by omega)
  have hstep_le : 17 + lohreyPolyCoeff * (h3_0.slp.length + 3 * sched.length + 1) ^ lohreyPolyDeg + (V * (4 * B + 4) + 2) ≤
                  19 + lohreyPolyCoeff * (B0 * (ct.term.size + 1) + 3 * sched.length + 1) ^ lohreyPolyDeg + V * (4 * B + 4) := by
    have hm := Nat.mul_le_mul_left lohreyPolyCoeff hpow
    omega
  exact Nat.le_trans hcost (Nat.mul_le_mul_left sched.length hstep_le)

/-- **Headline Theorem 8.3 (`theorem_opNet_detPolyRAM_of_poly_dTraceStack` — ZERO `Classical.choice`!)**:
    **CONCRETE OPERATIONAL `OpNet` HIGHWAY #3 `DetPolyRAM` FROM POLYNOMIAL `d_trace_stack`**:
    For ANY closed UTLC term `ct : ClosedTerm` (`n = ct.term.size`), ANY `X` with `X.aInf = -1`,
    ANY `bridgeOf` with `(bridgeOf k w).aInf = w.aInf - 1` (covering BOTH `betaFreeBridge` & `nativeBetaBridge`!),
    ANY schedule `sched` of length `u`, initial coupled `H3OpNet` with `h3_0.slp.length ≤ B0 * (n + 1)`
    and `h3_0.ramCost = 0`, and per-step compressed `F`-SLP queries `(querySLP idx uid vid, queryGate idx uid vid)`
    whose RLE-piece evaluation maintains polynomial trace stack depth `d_trace_stack ≤ B ≤ C_b * (n + u + 1)^d_b`
    and polynomial operation count `ops ≤ V ≤ C_v * (n + u + 1)^d_v` (with **ZERO bound on raw dyadic bit-depth
    `d_fwd`, ZERO bound on expanded word length `W_ext`, ZERO bound on raw prefix length `P_raw`, ZERO external
    oracle, ZERO randomness, and ZERO `Classical.choice`!**):
    1. Exact operational bisimulation (`eraseOpNet = eraseH3OpNet` and identical `Option PNKind` trace);
    2. Exact linear `F2SLPStore` bound `≤ B0 * (n + 1) + 3 * u` & `WFF2SLP`;
    3. Explicit deterministic polynomial RAM cost bound `O(u · poly(n + u, B))`:
       `rH3.1.ramCost ≤ (19 + lohreyPolyCoeff * (B0 + 4)^10 + C_v * (4 * C_b + 4)) * (n + u + 1)^(max 10 (d_v + d_b) + 1)`;
    4. Exact semantic `TopSign` soundness of `rleFSLPDirection` on every query;
    5. Universal `a_inf = 0` conservation law on EVERY reachable `oa = ob` `PN` collision!

    *Honest Open Boundary*: Proving worst-case `d_trace_stack ≤ poly(n + u)` universally over arbitrary
    closed-UTLC `OpNet` traces remains `[开放]` — and Theorem 7.3 (`theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack`)
    proves that on abstract `F`-SLPs (without closed-UTLC reachability invariants), `d_trace_stack` can
    exponentially separate from `d_sep_stack` (`2^{k+1} + 1` vs `1`). -/
theorem theorem_opNet_detPolyRAM_of_poly_dTraceStack
    (X : WireSem) (hX : X.aInf = -1)
    (bridgeOf : Nat → WireSem → WireSem) (hBridge : ∀ k w, (bridgeOf k w).aInf = w.aInf - 1)
    (B0 Cb db Cv dv B V : Nat)
    (ct : ClosedTerm) (sched : List (Nat × Nat))
    (hBpoly : B ≤ Cb * (ct.term.size + sched.length + 1) ^ db)
    (hVpoly : V ≤ Cv * (ct.term.size + sched.length + 1) ^ dv)
    (h3_0 : H3OpNet) (hSlp0 : h3_0.slp.length ≤ B0 * (ct.term.size + 1)) (hCost0 : h3_0.ramCost = 0)
    (querySLP : Nat → Nat → Nat → List FSLPGate)
    (queryGate : Nat → Nat → Nat → Nat)
    (hTraceBound : ∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).maxTraceDepth ≤ B)
    (hOpsBound : ∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).ops ≤ V)
    (hCoupled : H3TraceCoupled bridgeOf
      (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
      0 (translateOpNet X ct) h3_0 sched) :
    let n := ct.term.size
    let u := sched.length
    let rOp := runOpSched bridgeOf (translateOpNet X ct) sched
    let rH3 := runH3OpSched
      (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
      0 h3_0 sched
    let coeffTot := 19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)
    let degTot := max lohreyPolyDeg (dv + db) + 1
    eraseOpNet rOp.1 = eraseH3OpNet rH3.1 ∧
    rOp.2 = rH3.2 ∧
    WFF2SLP rH3.1.slp ∧
    rH3.1.slp.length ≤ B0 * (n + 1) + 3 * u ∧
    rH3.1.ramCost ≤ coeffTot * (n + u + 1) ^ degTot ∧
    (∀ idx uid vid, (rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid)).1 =
      posHomeoTopSign (evalFSLP (querySLP idx uid vid) (queryGate idx uid vid))) ∧
    (∀ uNd ∈ rOp.1.nodes, ∀ vNd ∈ rOp.1.nodes, ∀ em ∈ rOp.1.wires,
      uNd.tag = .posTag .dupPos → vNd.tag = .negTag .dupNeg →
      em.src = .node uNd.id .p0 → em.dst = .node vNd.id .p0 →
      uNd.origin = vNd.origin → (pnQueryWire uNd vNd em).aInf = 0) := by
  let n := ct.term.size
  let u := sched.length
  let N := n + u + 1
  have hbase := theorem_opNet_detPolyRAM_of_bounded_dTraceStack X hX bridgeOf hBridge B V B0
    ct sched h3_0 hSlp0 hCost0 querySLP queryGate hTraceBound hOpsBound hCoupled
  dsimp only at hbase ⊢
  rcases hbase with ⟨htop, hpns, hwf, hslp, hcost, hts, hainf⟩
  refine ⟨htop, hpns, hwf, hslp, ?_, hts, hainf⟩
  have hN1 : 1 ≤ N := by omega
  have hS_le : B0 * (n + 1) + 3 * u + 1 ≤ (B0 + 4) * N := by
    have h1 : B0 * (n + 1) ≤ B0 * N := Nat.mul_le_mul_left B0 (by omega)
    have h2 : (B0 + 4) * N = B0 * N + 4 * N := Nat.add_mul B0 4 N
    dsimp only [n, u, N] at h1 h2 ⊢; omega
  have hpowS : (B0 * (n + 1) + 3 * u + 1) ^ lohreyPolyDeg ≤ (B0 + 4) ^ lohreyPolyDeg * N ^ lohreyPolyDeg := by
    have h := nat_pow_mono_base (k := lohreyPolyDeg) hS_le
    simpa [Nat.mul_pow] using h
  have hNdb1 : 1 ≤ N ^ db := by
    have := nat_pow_mono_exp hN1 (Nat.zero_le db); simpa using this
  have h4B4 : 4 * B + 4 ≤ (4 * Cb + 4) * N ^ db := by
    have h1 : 4 * B ≤ 4 * (Cb * N ^ db) := Nat.mul_le_mul_left 4 hBpoly
    have h2 : 4 * (Cb * N ^ db) = (4 * Cb) * N ^ db := (Nat.mul_assoc 4 Cb (N ^ db)).symm
    have h3 : 4 ≤ 4 * N ^ db := by have := Nat.mul_le_mul_left 4 hNdb1; simpa using this
    rw [Nat.add_mul]; omega
  have hVB : V * (4 * B + 4) ≤ Cv * (4 * Cb + 4) * N ^ (dv + db) := by
    have h1 : V * (4 * B + 4) ≤ (Cv * N ^ dv) * ((4 * Cb + 4) * N ^ db) :=
      Nat.mul_le_mul hVpoly h4B4
    have h2 : (Cv * N ^ dv) * ((4 * Cb + 4) * N ^ db) = Cv * (4 * Cb + 4) * N ^ (dv + db) := by
      rw [Nat.pow_add, Nat.mul_assoc, ← Nat.mul_assoc (N ^ dv) (4 * Cb + 4) (N ^ db),
          Nat.mul_comm (N ^ dv) (4 * Cb + 4), Nat.mul_assoc, ← Nat.mul_assoc Cv (4 * Cb + 4)]
    rw [h2] at h1; exact h1
  let degStep := max lohreyPolyDeg (dv + db)
  have hNdegL : N ^ lohreyPolyDeg ≤ N ^ degStep := nat_pow_mono_exp hN1 (Nat.le_max_left _ _)
  have hNdegR : N ^ (dv + db) ≤ N ^ degStep := nat_pow_mono_exp hN1 (Nat.le_max_right _ _)
  have hNdeg1 : 1 ≤ N ^ degStep := by
    have := nat_pow_mono_exp hN1 (Nat.zero_le degStep); simpa using this
  have c1 : lohreyPolyCoeff * (B0 * (n + 1) + 3 * u + 1) ^ lohreyPolyDeg ≤
            lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg * N ^ degStep := by
    have a := Nat.mul_le_mul_left lohreyPolyCoeff hpowS
    rw [← Nat.mul_assoc] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ hNdegL)
  have c2 : V * (4 * B + 4) ≤ Cv * (4 * Cb + 4) * N ^ degStep :=
    Nat.le_trans hVB (Nat.mul_le_mul_left _ hNdegR)
  have c3 : 19 ≤ 19 * N ^ degStep := by
    have := Nat.mul_le_mul_left 19 hNdeg1; simpa using this
  have hstep : 19 + lohreyPolyCoeff * (B0 * (n + 1) + 3 * u + 1) ^ lohreyPolyDeg + V * (4 * B + 4) ≤
               (19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)) * N ^ degStep := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have huN : u ≤ N := by omega
  have htot := Nat.le_trans hcost (Nat.mul_le_mul huN hstep)
  have hpow_s : N * ((19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)) * N ^ degStep) =
                (19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)) * N ^ (degStep + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_comm N (19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)),
        Nat.mul_assoc, Nat.mul_comm N (N ^ degStep)]
  rw [hpow_s] at htot
  exact htot

/-- **TRACK 59C CROWN MASTER THEOREM (`track59c_rle_stack_topsign_and_s4b_master` — 100% ZERO `Classical.choice`!)**:
    Unifies ALL pillars of Track 59C into a single standalone, `Init`-only, zero-`Classical.choice`
    machine-checked statement:
    1. Constructive `DetLC` + Lohrey `CompWP(F_2) ∈ P` (`57C` core);
    2. Exact `RLEDyadic` representation, `O(1)` `TopSign` comparison (`theorem_rle_compareToOne_exact`),
       and exact `O(1)` power-run skipping for `x_0^M, X_0^M, x_1^M, X_1^M, F_c^M, F_c^{-M}` (`theorem_rle_ops_exact`);
    3. Exact `RLEPiece` `F`-SLP evaluation soundness (`theorem_evalRLEPieceFSLP_exact`);
    4. Constructive exponential `d_fwd = 2^k` vs `O(k)` `RLE-Stack TopSign` (`d_sep_stack = 1`, `d_trace_stack ≤ 2`)
       separation (`theorem_rle_topsign_poly_despite_exp_dfwd`);
    5. Constructive abstract `F`-SLP exponential `d_trace_stack = 2^{k+1} + 1` vs `O(1)` `d_sep_stack = 1`
       separation (`theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack`);
    6. Concrete operational `OpNet` Highway #3 `DetPolyRAM` (`O(u · poly(n + u, B))`) from polynomial
       `d_trace_stack` (`theorem_opNet_detPolyRAM_of_poly_dTraceStack`), with ZERO bound on raw `d_fwd`,
       `W_ext`, or `P_raw`;
    7. Pure-kernel certified witnesses for Pillar 1's hardest `S4b` queries (`Cpl_3way_L5R3_B3_N5@st1493,1258`,
       `Cpl_H7jK1_n5e1@st1063`, infinite parametric `Cpl_H7jK1_n{k}e1`) and huge-`d_fwd` `RC2_Dsh1(24)` /
       `expDfwdFSLP 24` (`d_fwd = 2^{24}` resolved in `28` RLE ops inside Lean's kernel!). -/
theorem track59c_rle_stack_topsign_and_s4b_master :
    ((∀ (S : F2SLPStore), WFF2SLP S → ∀ u < S.length,
      let res := lohreyReducedRope S u
      IsF2Reduced (reduceF2 (evalF2SLP S u)) ∧
      ropeFlatten res.1 res.2.1 = encF2Word (reduceF2 (evalF2SLP S u)) ∧
      (lohreyDecideTrivial S u = true ↔ reduceF2 (evalF2SLP S u) = [])) ∧
     (∀ (S : F2SLPStore), WFF2SLP S → ∀ u < S.length, ∀ v < S.length,
       lohreyDecideEq S u v = true ↔ F2Eq (evalF2SLP S u) (evalF2SLP S v)) ∧
     (∀ (S : F2SLPStore), lohreyCompWPCost S ≤ lohreyPolyCoeff * (S.length + 1) ^ lohreyPolyDeg)) ∧
    (∀ (x : RLEDyadic), x.WF →
      (rleCompareToOne x = 1 ↔ PosRat.one < evalRLEDyadic x) ∧
      (rleCompareToOne x = 0 ↔ evalRLEDyadic x = PosRat.one) ∧
      (rleCompareToOne x = -1 ↔ evalRLEDyadic x < PosRat.one) ∧
      (rleTopSign x = true ↔ PosRat.one < evalRLEDyadic x)) ∧
    (∀ (M : Nat) (x : RLEDyadic), x.WF →
      ((rleX0Pow M x).WF ∧ evalRLEDyadic (rleX0Pow M x) = (iterPosHomeo genx M).fwd (evalRLEDyadic x)) ∧
      ((rleX0InvPow M x).WF ∧ evalRLEDyadic (rleX0InvPow M x) = (iterPosHomeo genX M).fwd (evalRLEDyadic x)) ∧
      ((rleFcPow M x).WF ∧ evalRLEDyadic (rleFcPow M x) = (iterPosHomeo fcHomeo M).fwd (evalRLEDyadic x)) ∧
      ((rleFcInvPow M x).WF ∧ evalRLEDyadic (rleFcInvPow M x) = (iterPosHomeo fcHomeo.inv M).fwd (evalRLEDyadic x))) ∧
    (∀ (k : Nat),
      let S := expDfwdFSLP k
      let res := evalRLEPieceFSLP S (k + 3) rleOne
      S.length = k + 4 ∧ WFFSLP S ∧
      rleRawBitDepth res.pt = 2 ^ k ∧ rleStackDepth res.pt = 1 ∧
      res.maxTraceDepth ≤ 2 ∧ res.ops = k + 4 ∧ res.ramCost ≤ (k + 4) * 12 ∧
      posHomeoTopSign (evalFSLP S (k + 3)) = true) ∧
    (∀ (k : Nat),
      let p : PosHomeo := PosHomeo.comp (PosHomeo.comp genx (liftHomeo genX)) genx
      let uPow : PosHomeo := iterPosHomeo altPumpHomeo (2 ^ k)
      let gFull : PosHomeo := PosHomeo.comp (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp p uPow) uPow.inv) p.inv) genX
      let yMid : RLEDyadic := ⟨2, altFT (2 ^ k) ++ [(false, 1)]⟩
      (PosHomeo.comp p uPow).fwd PosRat.one = evalRLEDyadic yMid ∧
      rleStackDepth yMid = 2 ^ (k + 1) + 1 ∧
      gFull.fwd PosRat.one = evalRLEDyadic rleHalf ∧
      rleStackDepth rleHalf = 1) ∧
    (∀ (X : WireSem), X.aInf = -1 →
      ∀ (bridgeOf : Nat → WireSem → WireSem), (∀ k w, (bridgeOf k w).aInf = w.aInf - 1) →
      ∀ (B0 Cb db Cv dv B V : Nat) (ct : ClosedTerm) (sched : List (Nat × Nat)),
        B ≤ Cb * (ct.term.size + sched.length + 1) ^ db →
        V ≤ Cv * (ct.term.size + sched.length + 1) ^ dv →
        ∀ (h3_0 : H3OpNet), h3_0.slp.length ≤ B0 * (ct.term.size + 1) → h3_0.ramCost = 0 →
        ∀ (querySLP : Nat → Nat → Nat → List FSLPGate) (queryGate : Nat → Nat → Nat → Nat),
          (∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).maxTraceDepth ≤ B) →
          (∀ idx uid vid, (evalRLEPieceFSLP (querySLP idx uid vid) (queryGate idx uid vid) rleOne).ops ≤ V) →
          H3TraceCoupled bridgeOf
            (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
            0 (translateOpNet X ct) h3_0 sched →
          let n := ct.term.size
          let u := sched.length
          let rOp := runOpSched bridgeOf (translateOpNet X ct) sched
          let rH3 := runH3OpSched
            (fun idx uid vid => rleFSLPDirection (querySLP idx uid vid) (queryGate idx uid vid))
            0 h3_0 sched
          eraseOpNet rOp.1 = eraseH3OpNet rH3.1 ∧
          rOp.2 = rH3.2 ∧
          WFF2SLP rH3.1.slp ∧
          rH3.1.slp.length ≤ B0 * (n + 1) + 3 * u ∧
          rH3.1.ramCost ≤ (19 + lohreyPolyCoeff * (B0 + 4) ^ lohreyPolyDeg + Cv * (4 * Cb + 4)) *
                          (n + u + 1) ^ (max lohreyPolyDeg (dv + db) + 1)) ∧
    (rle_Cpl3way_1493.WF ∧ evalRLEDyadic rle_Cpl3way_1493 = PosRat.mkQ 7715 8192 (by decide) (by decide) ∧
      rleStackDepth rle_Cpl3way_1493 = 6 ∧ rleLead1Depth rle_Cpl3way_1493 = 5 ∧
      (∀ k, 2 ≤ k → rleLead1Depth (rle_CplH7_param k) = k ∧ rleStackDepth (rle_CplH7_param k) = 4) ∧
      (evalRLEPieceFSLP (expDfwdFSLP 24) 27 rleOne).ops = 28 ∧
      rleRawBitDepth (evalRLEPieceFSLP (expDfwdFSLP 24) 27 rleOne).pt = 16777216) := by
  refine ⟨theorem_lohrey_compWP_F2_in_P,
          theorem_rle_compareToOne_exact,
          fun M x hx => by
            have h := theorem_rle_ops_exact M x hx
            exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩,
          fun k => by
            have h := theorem_rle_topsign_poly_despite_exp_dfwd k
            dsimp only at h
            exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
                   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩,
          fun k => by
            have h := theorem_abstract_fslp_exp_dTraceStack_vs_O1_dSepStack k
            dsimp only at h
            exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
          fun X hX bridgeOf hBridge B0 Cb db Cv dv B V ct sched hB hV h3_0 hSlp hC0 qS qG hT hO hC => by
            have h := theorem_opNet_detPolyRAM_of_poly_dTraceStack X hX bridgeOf hBridge B0 Cb db Cv dv B V ct sched
                        hB hV h3_0 hSlp hC0 qS qG hT hO hC
            dsimp only at h
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
          ⟨theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b.1.1,
           theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b.1.2.1,
           theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b.1.2.2.2.1,
           theorem_witness_Cpl3way_st1493_and_CplN5_st1063_S4b.1.2.2.2.2.1,
           fun k hk =>
             let hk' := theorem_witness_CplH7_parametric_S4b_and_RC2_24.1 k hk
             ⟨hk'.2.2.1, hk'.2.2.2.1⟩,
           theorem_witness_evalRLEPiece_expDfwd24_kernel.2.2.2.1,
           theorem_witness_evalRLEPiece_expDfwd24_kernel.2.1⟩⟩

end S8S10.RLEStackTopSignAndS4bHunt
