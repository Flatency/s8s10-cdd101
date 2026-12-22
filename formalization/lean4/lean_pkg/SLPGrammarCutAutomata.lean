/-
  Track 46C — Standalone `Init`-Only Lean 4.24.0 Machine-Checked Proof:
  SLP / Grammar-Compressed Cut Stacks (`GramStack`), Block-RLE Exponential Separation,
  Order-Isomorphism Alphabet Reuse, & `cdd102/CRT` Single-Overlap Period-LCM Separation.

  Part 0: Constructive bit-length (`log2Bits`), exponential dominance (`pow2_beats_poly`),
          and coprimality `Nat.Coprime (2^d + 1) (2^(d+1) + 1)`.
  Part 1: Concrete timestamped stack semantics, order-isomorphism invariance (online
          alphabet compaction/reuse), `GramStack` (`empty`, `sym`, `cat`, `blockRep`),
          `theorem_block_rle_exp_beats_single_rle` (exact `L * k` runs vs `L + 1` grammar
          size and `L + log2Bits k` bit-length, plus `AltS1` 8-symbol block witness),
          safe lower-bound truncation `gramTrunc`, and `theorem_gram_cut_automaton_soundness`.
  Part 2: Exact `cdd102/CRT` two-periodic-array single-overlap separation:
          `theorem_crt_single_overlap_period_lcm` (minimal period `p * q` and `p * q`
          distinct windows), flat `FlatSLP` substring-complexity lower bound
          `p <= 4 * cost`, `theorem_crt_falsifies_44e_single_overlap_poly` (no uniform
          polynomial constant works at `d_ov = 1`), and `theorem_crt_product_macro_repair`
          (2D/CRT product-period macro keeping size `O(p + q)` and `O(d)` for `2^d + 1`).
-/

namespace S8S10.SLPGrammarCutAutomata

/-! ============================================================================
    PART 0: Constructive Bit-Length, Exponential Dominance & Coprimality
    ============================================================================ -/

/-- Exact binary bit-length (`log2Bits 0 = 1`, `log2Bits (2^k) = k + 1`). -/
def log2Bits : Nat → Nat
  | 0 => 1
  | n + 1 =>
      if n + 1 < 2 then 1
      else 1 + log2Bits ((n + 1) / 2)
termination_by n => n

theorem log2Bits_zero : log2Bits 0 = 1 := by simp [log2Bits]
theorem log2Bits_one : log2Bits 1 = 1 := by simp [log2Bits]

theorem log2Bits_ge_two (n : Nat) (h : 2 ≤ n) :
    log2Bits n = 1 + log2Bits (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
      conv => lhs; unfold log2Bits
      have hnot : ¬ (m + 1 < 2) := by omega
      simp [hnot]

theorem log2Bits_pow2 (k : Nat) : log2Bits (2 ^ k) = k + 1 := by
  induction k with
  | zero => exact log2Bits_one
  | succ m ih =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hge : 2 ≤ 2 ^ (m + 1) := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [log2Bits_ge_two _ hge]
      have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by
        rw [hpow]
        exact Nat.mul_div_right (2 ^ m) (by decide)
      rw [hdiv, ih]
      omega

theorem pow_pos_of_pos (n d : Nat) (hn : 0 < n) : 1 ≤ n ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul ih hn

theorem pow2_gt_linear (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

/-- Constructive exponential dominance: `2^k` eventually beats every polynomial `c * (k + 1)^d`. -/
theorem pow2_beats_poly (c d : Nat) : ∃ k : Nat, c * (k + 1) ^ d < 2 ^ k := by
  let s := c + d + 2
  let k := (d + 1) * (s + 2)
  refine ⟨k, ?_⟩
  have hpow_mul : 2 ^ k = (2 ^ (s + 2)) ^ (d + 1) := by
    change 2 ^ ((d + 1) * (s + 2)) = (2 ^ (s + 2)) ^ (d + 1)
    rw [Nat.mul_comm, Nat.pow_mul]
  have hbase : k + 1 < 2 ^ (s + 2) := by
    have hk_bound : k + 1 ≤ (s + 1) * (s + 2) := by
      have hd_le : d + 1 ≤ s := by omega
      have hmul : k ≤ s * (s + 2) := Nat.mul_le_mul_right (s + 2) hd_le
      have hstep : s * (s + 2) + 1 ≤ (s + 1) * (s + 2) := by
        rw [Nat.add_mul s 1 (s + 2), Nat.one_mul]
        omega
      exact Nat.le_trans (Nat.add_le_add_right hmul 1) hstep
    have hsq : (s + 1) * (s + 2) < 2 ^ (s + 2) := by
      clear hk_bound hpow_mul k
      suffices h : ∀ t : Nat, 2 ≤ t → (t + 1) * (t + 2) < 2 ^ (t + 2) from h s (by omega)
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
          by_cases hm : m < 2
          · have hm1 : m = 1 := by omega
            subst hm1
            decide
          · have ihm := ih (by omega)
            have hpow2 : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := by
              rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ]
            have hstep : (m + 1 + 1) * (m + 1 + 2) ≤ 2 * ((m + 1) * (m + 2)) := by
              have h1 : m + 1 + 2 ≤ 2 * (m + 1) := by omega
              have h2 := Nat.mul_le_mul_left (m + 2) h1
              have h3 : (m + 2) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 2)) := by
                rw [Nat.mul_left_comm, Nat.mul_comm (m + 2) (m + 1)]
              rw [h3] at h2
              simpa [Nat.add_assoc] using h2
            omega
    omega
  have hc_lt : c < 2 ^ (s + 2) := by
    have hlin : s + 2 < 2 ^ (s + 2) := pow2_gt_linear (s + 2)
    omega
  have hpow_le : (k + 1) ^ d ≤ (2 ^ (s + 2)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt hbase) d
  have hpos_d : 0 < (2 ^ (s + 2)) ^ d := by
    have h1 := pow_pos_of_pos (2 ^ (s + 2)) d (by have := Nat.one_le_two_pow (n := s + 2); omega)
    omega
  rw [hpow_mul, Nat.pow_succ]
  calc c * (k + 1) ^ d
      ≤ c * (2 ^ (s + 2)) ^ d := Nat.mul_le_mul_left c hpow_le
    _ < 2 ^ (s + 2) * (2 ^ (s + 2)) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpos_d
    _ = (2 ^ (s + 2)) ^ d * 2 ^ (s + 2) := Nat.mul_comm _ _

/-- `2^d + 1` and `2^(d + 1) + 1` are coprime for every `d : Nat`. -/
theorem coprime_pow2_succ (d : Nat) : Nat.Coprime (2 ^ d + 1) (2 ^ (d + 1) + 1) := by
  unfold Nat.Coprime
  let g := Nat.gcd (2 ^ d + 1) (2 ^ (d + 1) + 1)
  have hd1 : g ∣ (2 ^ d + 1) := Nat.gcd_dvd_left _ _
  have hd2 : g ∣ (2 ^ (d + 1) + 1) := Nat.gcd_dvd_right _ _
  rcases hd1 with ⟨a, ha⟩
  rcases hd2 with ⟨b, hb⟩
  have hrel : 2 * (2 ^ d + 1) = (2 ^ (d + 1) + 1) + 1 := by
    rw [Nat.pow_succ]
    omega
  have hdiff : g * (2 * a) = g * b + 1 := by
    calc g * (2 * a) = 2 * (g * a) := by rw [Nat.mul_left_comm]
      _ = 2 * (2 ^ d + 1) := by rw [← ha]
      _ = (2 ^ (d + 1) + 1) + 1 := hrel
      _ = g * b + 1 := by rw [← hb]
  have hgb : g * b < g * (2 * a) := by omega
  have hba : b < 2 * a := by
    by_cases hge : 2 * a ≤ b
    · have := Nat.mul_le_mul_left g hge; omega
    · omega
  have hsub : g * (2 * a - b) = 1 := by
    rw [Nat.mul_sub_left_distrib]
    omega
  cases hg : g with
  | zero => rw [hg, Nat.zero_mul] at hsub; omega
  | succ m =>
      cases m with
      | zero => exact hg
      | succ r =>
          cases hk : (2 * a - b) with
          | zero => rw [hk, Nat.mul_zero] at hsub; omega
          | succ t =>
              rw [hg, hk] at hsub
              simp only [Nat.mul_succ, Nat.add_mul] at hsub
              omega


/-! ============================================================================
    PART 1: Concrete Timestamped Stacks, Order-Iso Reuse, `GramStack`,
            Block-RLE Exponential Separation & Cut Automaton Soundness
    ============================================================================ -/

/-- Valid concrete timestamp stacks (top of stack at head):
    non-empty, ending in `0`, positive runs between `0`s are non-increasing. -/
inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} :
      ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} :
      k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

/-- Concrete stack strict order (smaller symbol = larger point; empty sentinel ∞ is smallest). -/
inductive StackLt : List Nat → List Nat → Prop where
  | nil_cons (a : Nat) (t : List Nat) : StackLt [] (a :: t)
  | head_gt {a b : Nat} {s t : List Nat} : b < a → StackLt (a :: s) (b :: t)
  | head_eq {a : Nat} {s t : List Nat} : StackLt s t → StackLt (a :: s) (a :: t)

def StackLe (s t : List Nat) : Prop := StackLt s t ∨ s = t

theorem StackLt.irrefl : ∀ s, ¬ StackLt s s
  | [], h => nomatch h
  | _ :: _, .head_gt hlt => Nat.lt_irrefl _ hlt
  | _ :: s, .head_eq hlt => StackLt.irrefl s hlt

theorem StackLt.trans : ∀ {x y z}, StackLt x y → StackLt y z → StackLt x z
  | [], _ :: _, _ :: _, .nil_cons _ _, _ => .nil_cons _ _
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_gt h2 => .head_gt (Nat.lt_trans h2 h1)
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_eq _ => .head_gt h1
  | _ :: _, _ :: _, _ :: _, .head_eq _, .head_gt h2 => .head_gt h2
  | _ :: _, _ :: _, _ :: _, .head_eq h1, .head_eq h2 => .head_eq (StackLt.trans h1 h2)

theorem StackLt.trichotomy : ∀ s t, StackLt s t ∨ s = t ∨ StackLt t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], b :: t => Or.inl (.nil_cons b t)
  | a :: s, [] => Or.inr (Or.inr (.nil_cons a s))
  | a :: s, b :: t => by
      by_cases hab : b < a
      · exact Or.inl (.head_gt hab)
      · by_cases hba : a < b
        · exact Or.inr (Or.inr (.head_gt hba))
        · have heq : a = b := by omega
          subst heq
          rcases StackLt.trichotomy s t with h1 | h2 | h3
          · exact Or.inl (.head_eq h1)
          · subst h2; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (.head_eq h3))

theorem StackLt.asymm {s t : List Nat} (h1 : StackLt s t) (h2 : StackLt t s) : False :=
  StackLt.irrefl s (StackLt.trans h1 h2)

theorem StackLe.refl (s : List Nat) : StackLe s s := Or.inr rfl

theorem StackLe.trans {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLe y z) : StackLe x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (StackLt.trans h1 h2)
    · exact Or.inl h1
  · exact h2

/-- Any prefix `p` is `≤ p ++ t` in the concrete stack order. -/
theorem stackLe_append_right : ∀ (p t : List Nat), StackLe p (p ++ t)
  | [], [] => Or.inr rfl
  | [], a :: t => Or.inl (.nil_cons a t)
  | a :: p, t => by
      rcases stackLe_append_right p t with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg (a :: ·) heq)

/-- Exact action of positive timestamp generator `X_i` (`i ≥ 1`) on concrete stacks. -/
def actPos (i : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => i :: [0]
  | 0 :: c :: rest =>
      if c < i then c :: rest
      else if c = i then i :: 0 :: rest
      else i :: 0 :: c :: rest
  | (h + 1) :: rest =>
      if i < h + 1 then (h + 1) :: rest
      else i :: (h + 1) :: rest

/-- Exact action of inverse timestamp generator `X_i⁻¹` (`i ≥ 1`) on concrete stacks. -/
def actNeg (i : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if i < h + 1 then (h + 1) :: rest
      else if h + 1 < i then 0 :: (h + 1) :: rest
      else
        match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 =>
            if i < c then 0 :: c :: rest2
            else 0 :: i :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

theorem actPos_valid {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actPos i s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  cases hv with
  | zero_end => exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .zero_end
      | @cons_zero u hvu => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .cons_zero hvu
      | @cons_pos_zero c u hvu =>
          simp only [actPos]
          split
          · exact .cons_pos_zero hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_zero hvu))
      | @cons_pos_pos c k u hkc hvu =>
          simp only [actPos]
          split
          · exact .cons_pos_pos hkc hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_pos hkc hvu))
  | @cons_pos_zero h u hvu =>
      simp only [actPos]
      split
      · exact .cons_pos_zero hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actPos]
      split
      · exact .cons_pos_pos hkh hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)

theorem actNeg_valid {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actNeg i s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  cases hv with
  | zero_end => exact .cons_zero .zero_end
  | @cons_zero t hvt => exact .cons_zero (.cons_zero hvt)
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte]; exact .cons_pos_zero hvu
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvu)
        · simp only [hih, hhi, ↓reduceIte]
          cases hvu with
          | zero_end => exact .zero_end
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]
                  exact .cons_zero (.cons_pos_zero .zero_end)
              | @cons_zero w hvw =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]
                  exact .cons_zero (.cons_pos_zero (.cons_zero hvw))
              | @cons_pos_zero c w hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_zero hvw))
              | @cons_pos_pos c k w hkc hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos hkc hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_pos hkc hvw))
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actNeg]
      split
      · exact .cons_pos_pos hkh hvu
      · split
        · exact .cons_zero (.cons_pos_pos hkh hvu)
        · exact hvu

theorem actPos_actNeg {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    actPos i (actNeg i s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | cons_zero _ => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          simp only [hih, ↓reduceIte]
          cases hvu with
          | zero_end => simp only [actPos]
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end => simp only [h0, ↓reduceIte, actPos, hnm]
              | cons_zero _ => simp only [h0, ↓reduceIte, actPos, hnm]
              | @cons_pos_zero c w _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
              | @cons_pos_pos c k w _ _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
  | @cons_pos_pos h k u hkh _ =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          have hnk : ¬ h + 1 < k + 1 := by omega
          simp only [hih, ↓reduceIte, actPos, hnk]

private theorem actPos_pos_lt_zero {i h : Nat} (hi : 0 < i) {u v : List Nat}
    (hvv : ValidStack v) :
    StackLt (actPos i ((h + 1) :: u)) (actPos i (0 :: v)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases hih : i < h + 1
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | @cons_pos_zero c w _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
    | @cons_pos_pos c k w _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | @cons_pos_zero c w _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
    | @cons_pos_pos c k w _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))

private theorem actPos_pos_lt_pos {i h1 h2 : Nat} {u1 u2 : List Nat}
    (hlt : StackLt ((h1 + 1) :: u1) ((h2 + 1) :: u2)) :
    StackLt (actPos i ((h1 + 1) :: u1)) (actPos i ((h2 + 1) :: u2)) := by
  simp only [actPos]
  by_cases h1i : i < h1 + 1
  · by_cases h2i : i < h2 + 1
    · simp only [h1i, h2i, ↓reduceIte]; exact hlt
    · simp only [h1i, h2i, ↓reduceIte]; exact .head_gt h1i
  · have h2i : ¬ i < h2 + 1 := by
      cases hlt with | head_gt hlt2 => omega | head_eq _ => exact h1i
    simp only [h1i, h2i, ↓reduceIte]
    exact .head_eq hlt

private theorem actPos_zero_pos_lt_zero_pos {i c1 c2 : Nat} {u1 u2 : List Nat}
    (_hvu1 : ValidStack ((c1 + 1) :: u1)) (hvu2 : ValidStack ((c2 + 1) :: u2))
    (huv : StackLt ((c1 + 1) :: u1) ((c2 + 1) :: u2)) :
    StackLt (actPos i (0 :: (c1 + 1) :: u1)) (actPos i (0 :: (c2 + 1) :: u2)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases h1 : c1 + 1 < i
  · have h2 : c2 + 1 < i := by
      cases huv with | head_gt hltc => omega | head_eq _ => exact h1
    simp only [h1, h2, ↓reduceIte]
    exact huv
  · by_cases h1e : c1 + 1 = i
    · by_cases h2 : c2 + 1 < i
      · simp only [h1e, hni, h2, ↓reduceIte]; exact .head_gt h2
      · have h2e : c2 + 1 = i := by
          cases huv with | head_gt hltc => omega | head_eq _ => exact h1e
        simp only [h1e, h2e, hni, ↓reduceIte]
        cases huv with
        | head_gt hltc => omega
        | head_eq hsub => exact .head_eq (.head_eq hsub)
    · by_cases h2 : c2 + 1 < i
      · simp only [h1, h1e, h2, ↓reduceIte]; exact .head_gt h2
      · by_cases h2e : c2 + 1 = i
        · simp only [h1, h1e, h2e, hni, ↓reduceIte]
          cases hvu2 with
          | cons_pos_zero _ => exact .head_eq (.head_eq (.head_gt (Nat.zero_lt_succ c1)))
          | @cons_pos_pos _ k2 _ hkc2 _ =>
              have hklt : k2 + 1 < c1 + 1 := by omega
              exact .head_eq (.head_eq (.head_gt hklt))
        · simp only [h1, h1e, h2, h2e, ↓reduceIte]
          exact .head_eq (.head_eq huv)

theorem actPos_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actPos i s) (actPos i t) := by
  cases hvs with
  | zero_end =>
      have hni : ¬ i < i := Nat.lt_irrefl i
      cases hvt with
      | zero_end => exact False.elim (StackLt.irrefl [0] hlt)
      | @cons_zero u hvu =>
          cases hvu with
          | zero_end => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | @cons_pos_zero c v _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons 0 _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (c + 1) _))
          | @cons_pos_pos c k v _ _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (k + 1) _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (c + 1) _))
      | cons_pos_zero _ => cases hlt with | head_gt h0 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h0 => omega
  | @cons_zero u hvu =>
      have hni : ¬ i < i := Nat.lt_irrefl i
      cases hvt with
      | zero_end =>
          cases hlt with
          | head_gt h0 => omega
          | head_eq hsub => cases hvu <;> exact nomatch hsub
      | @cons_zero v hvv =>
          have huv : StackLt u v := by
            cases hlt with
            | head_gt h0 => omega
            | head_eq hsub => exact hsub
          cases hvu with
          | zero_end =>
              cases hvv with
              | zero_end => exact False.elim (StackLt.irrefl [0] huv)
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h0 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h0 => omega
          | @cons_zero u2 hvu2 =>
              cases hvv with
              | zero_end =>
                  cases huv with
                  | head_gt h0 => omega
                  | head_eq hsub => cases hvu2 <;> exact nomatch hsub
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h0 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h0 => omega
          | @cons_pos_zero c1 u2 hvu2 =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 v2 hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hvu2) (.cons_pos_zero hvv2) huv
              | @cons_pos_pos c2 k2 v2 hk2c hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hvu2) (.cons_pos_pos hk2c hvv2) huv
          | @cons_pos_pos c1 k1 u2 hk1c hvu2 =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 v2 hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hk1c hvu2) (.cons_pos_zero hvv2) huv
              | @cons_pos_pos c2 k2 v2 hk2c hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hk1c hvu2) (.cons_pos_pos hk2c hvv2) huv
      | cons_pos_zero _ => cases hlt with | head_gt h0 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h0 => omega
  | @cons_pos_zero h1 u1 _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h1 + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h1))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt
  | @cons_pos_pos h1 k1 u1 _ _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h1 + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h1))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt

theorem actNeg_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actNeg i s) (actNeg i t) := by
  have hns := actNeg_valid hi hvs
  have hnt := actNeg_valid hi hvt
  rcases StackLt.trichotomy (actNeg i s) (actNeg i t) with h | heq | hrev
  · exact h
  · have h1 := congrArg (actPos i) heq
    rw [actPos_actNeg hi hvs, actPos_actNeg hi hvt] at h1
    subst h1
    exact False.elim (StackLt.irrefl s hlt)
  · have h1 := actPos_strict_mono hi hnt hns hrev
    rw [actPos_actNeg hi hvt, actPos_actNeg hi hvs] at h1
    exact False.elim (StackLt.asymm hlt h1)

/-- Signed timestamp alphabet letters. -/
inductive Letter where
  | pos (i : Nat)
  | neg (i : Nat)
  deriving DecidableEq, Repr

def ValidWord : List Letter → Prop
  | [] => True
  | .pos i :: w => 0 < i ∧ ValidWord w
  | .neg i :: w => 0 < i ∧ ValidWord w

def actLetter : Letter → List Nat → List Nat
  | .pos i, s => actPos i s
  | .neg i, s => actNeg i s

def evalWord : List Letter → List Nat → List Nat
  | [], s => s
  | a :: w, s => evalWord w (actLetter a s)

theorem actLetter_valid {a : Letter} {s : List Nat} (ha : ValidWord [a]) (hv : ValidStack s) :
    ValidStack (actLetter a s) := by
  cases a with
  | pos i => exact actPos_valid ha.1 hv
  | neg i => exact actNeg_valid ha.1 hv

theorem actLetter_mono {a : Letter} {s t : List Nat}
    (ha : ValidWord [a]) (hvs : ValidStack s) (hvt : ValidStack t) (hle : StackLe s t) :
    StackLe (actLetter a s) (actLetter a t) := by
  rcases hle with hlt | rfl
  · cases a with
    | pos i => exact Or.inl (actPos_strict_mono ha.1 hvs hvt hlt)
    | neg i => exact Or.inl (actNeg_strict_mono ha.1 hvs hvt hlt)
  · exact StackLe.refl _

theorem evalWord_valid : ∀ {w : List Letter} {s : List Nat},
    ValidWord w → ValidStack s → ValidStack (evalWord w s)
  | [], _, _, hv => hv
  | a :: w, s, hw, hv => by
      have ha : ValidWord [a] := by cases a <;> exact ⟨hw.1, trivial⟩
      have hw' : ValidWord w := by cases a <;> exact hw.2
      simp only [evalWord]
      exact evalWord_valid hw' (actLetter_valid ha hv)

-- Order-Isomorphism Invariance (Sound Online Alphabet Compaction / Reuse)

theorem orderIso_lt_iff {φ : Nat → Nat} (hmono : ∀ a b, a < b → φ a < φ b) (a b : Nat) :
    φ a < φ b ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · by_cases hba : b < a
      · have := hmono b a hba; omega
      · have heq : a = b := by omega
        subst heq; omega
  · exact hmono a b

theorem orderIso_eq_iff {φ : Nat → Nat} (hmono : ∀ a b, a < b → φ a < φ b) (a b : Nat) :
    φ a = φ b ↔ a = b := by
  constructor
  · intro h
    by_cases hab : a < b
    · have := hmono a b hab; omega
    · by_cases hba : b < a
      · have := hmono b a hba; omega
      · omega
  · intro h; subst h; rfl

private theorem stackLt_cons_cases {x y : Nat} {s t : List Nat} (h : StackLt (x :: s) (y :: t)) :
    y < x ∨ (x = y ∧ StackLt s t) := by
  cases h with
  | head_gt h1 => exact Or.inl h1
  | head_eq h2 => exact Or.inr ⟨rfl, h2⟩

private theorem stackLt_map_iff_aux {φ : Nat → Nat} (hmono : ∀ a b, a < b → φ a < φ b) :
    ∀ s t, StackLt (s.map φ) (t.map φ) ↔ StackLt s t
  | [], [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | [], _ :: _ => Iff.intro (fun _ => .nil_cons _ _) (fun _ => .nil_cons _ _)
  | _ :: _, [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | a :: s, b :: t => by
      constructor
      · intro h
        rcases stackLt_cons_cases h with h1 | ⟨heq, h2⟩
        · exact .head_gt ((orderIso_lt_iff hmono b a).mp h1)
        · have hab : a = b := (orderIso_eq_iff hmono a b).mp heq
          subst hab
          exact .head_eq ((stackLt_map_iff_aux hmono s t).mp h2)
      · intro h
        cases h with
        | head_gt hlt => exact .head_gt (hmono b a hlt)
        | head_eq hsub => exact .head_eq ((stackLt_map_iff_aux hmono s t).mpr hsub)

/-- **Order-Isomorphism Invariance (`[机证]`):**
    Any strictly monotone alphabet relabeling `φ` fixing `0` (such as online live-alphabet
    compaction) commutes identically with `actPos`, `actNeg`, and `StackLt`. -/
theorem theorem_order_iso_invariance {φ : Nat → Nat} (h0 : φ 0 = 0)
    (hmono : ∀ a b, a < b → φ a < φ b) :
    (∀ i s, actPos (φ i) (s.map φ) = (actPos i s).map φ) ∧
    (∀ i s, actNeg (φ i) (s.map φ) = (actNeg i s).map φ) ∧
    (∀ s t, StackLt (s.map φ) (t.map φ) ↔ StackLt s t) := by
  have hpos_of : ∀ h, ∃ m, φ (h + 1) = m + 1 := by
    intro h
    have hgt : 0 < φ (h + 1) := by rw [← h0]; exact hmono 0 (h + 1) (Nat.zero_lt_succ h)
    exact Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt)
  refine ⟨?_, ?_, stackLt_map_iff_aux hmono⟩
  · intro i s
    cases s with
    | nil => rfl
    | cons x rest =>
        cases x with
        | zero =>
            cases rest with
            | nil => simp [actPos, h0]
            | cons c tl =>
                simp only [List.map_cons, h0, actPos]
                by_cases hci : c < i
                · have hφ : φ c < φ i := hmono c i hci
                  simp [hci, hφ]
                · have hφn : ¬ φ c < φ i := fun h => hci ((orderIso_lt_iff hmono c i).mp h)
                  by_cases hce : c = i
                  · subst hce
                    simp [hci, hφn, h0]
                  · have hφne : φ c ≠ φ i := fun h => hce ((orderIso_eq_iff hmono c i).mp h)
                    simp [hci, hφn, hce, hφne, h0]
        | succ h =>
            obtain ⟨m, hm⟩ := hpos_of h
            simp only [List.map_cons, hm, actPos]
            by_cases hih : i < h + 1
            · have hφ : φ i < m + 1 := by rw [← hm]; exact hmono i (h + 1) hih
              simp [hih, hφ, hm]
            · have hφn : ¬ φ i < m + 1 := by
                rw [← hm]; exact fun hlt => hih ((orderIso_lt_iff hmono i (h + 1)).mp hlt)
              simp [hih, hφn, hm]
  · intro i s
    cases s with
    | nil => rfl
    | cons x rest =>
        cases x with
        | zero => simp [actNeg, h0]
        | succ h =>
            obtain ⟨m, hm⟩ := hpos_of h
            simp only [List.map_cons, hm, actNeg]
            by_cases h1 : i < h + 1
            · have hφ1 : φ i < m + 1 := by rw [← hm]; exact hmono i (h + 1) h1
              simp [h1, hφ1, hm]
            · have hφ1n : ¬ φ i < m + 1 := by
                rw [← hm]; exact fun hlt => h1 ((orderIso_lt_iff hmono i (h + 1)).mp hlt)
              by_cases h2 : h + 1 < i
              · have hφ2 : m + 1 < φ i := by rw [← hm]; exact hmono (h + 1) i h2
                simp [h1, hφ1n, h2, hφ2, hm, h0]
              · have hφ2n : ¬ m + 1 < φ i := by
                  rw [← hm]; exact fun hlt => h2 ((orderIso_lt_iff hmono (h + 1) i).mp hlt)
                simp only [h1, hφ1n, h2, hφ2n, ↓reduceIte]
                cases rest with
                | nil => rfl
                | cons y rest2 =>
                    cases y with
                    | zero =>
                        cases rest2 with
                        | nil => simp [h0]
                        | cons c tl =>
                            simp only [List.map_cons, h0]
                            by_cases hic : i < c
                            · have hφc : φ i < φ c := hmono i c hic
                              simp [hic, hφc, h0]
                            · have hφcn : ¬ φ i < φ c := fun h => hic ((orderIso_lt_iff hmono i c).mp h)
                              simp [hic, hφcn, h0]
                    | succ c =>
                        obtain ⟨k, hk⟩ := hpos_of c
                        simp [hk]

-- Single-Symbol RLE Baseline

def rleEncode : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest =>
      match rleEncode rest with
      | (b, n) :: tail => if a = b then (b, n + 1) :: tail else (a, 1) :: (b, n) :: tail
      | [] => [(a, 1)]

def runCount (s : List Nat) : Nat := (rleEncode s).length

/-- Adjacent-distinctness predicate: no two consecutive symbols are equal. -/
def AdjDistinct : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ AdjDistinct (b :: rest)

/-- Cyclic-distinctness predicate: adjacent-distinct AND first ≠ last (so repeating the block
    creates zero cross-boundary merges!). -/
def CyclicDistinct (blk : List Nat) : Prop :=
  AdjDistinct blk ∧ ∀ a b, blk.head? = some a → blk.getLast? = some b → a ≠ b

theorem rleEncode_head_sym (a : Nat) (rest : List Nat) :
    ∃ n tl, rleEncode (a :: rest) = (a, n) :: tl := by
  simp only [rleEncode]
  cases rleEncode rest with
  | nil => exact ⟨1, [], rfl⟩
  | cons hd tl =>
      rcases hd with ⟨b, m⟩
      by_cases hab : a = b
      · subst hab; exact ⟨m + 1, tl, by simp⟩
      · exact ⟨1, (b, m) :: tl, by simp [hab]⟩

theorem rleEncode_length_of_adjDistinct : ∀ {s : List Nat}, AdjDistinct s → runCount s = s.length
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, ⟨hab, hrest⟩ => by
      have ih := rleEncode_length_of_adjDistinct hrest
      rcases rleEncode_head_sym b rest with ⟨n, tl, hr⟩
      unfold runCount at ih ⊢
      have hstep : rleEncode (a :: b :: rest) =
          match rleEncode (b :: rest) with
          | (c, m) :: tail => if a = c then (c, m + 1) :: tail else (a, 1) :: (c, m) :: tail
          | [] => [(a, 1)] := rfl
      rw [hstep, hr]
      rw [hr] at ih
      simp only [hab, ↓reduceIte, List.length_cons] at ih ⊢
      omega

theorem adjDistinct_append {xs ys : List Nat}
    (hx : AdjDistinct xs) (hy : AdjDistinct ys)
    (hseam : ∀ a b, xs.getLast? = some a → ys.head? = some b → a ≠ b) :
    AdjDistinct (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x tl ih =>
      cases tl with
      | nil =>
          cases ys with
          | nil => trivial
          | cons y ytl =>
              exact ⟨hseam x y rfl rfl, hy⟩
      | cons x2 tl2 =>
          have ⟨hneq, htl⟩ := hx
          have hseam' : ∀ a b, (x2 :: tl2).getLast? = some a → ys.head? = some b → a ≠ b := by
            intro a b ha hb
            exact hseam a b (by simpa using ha) hb
          exact ⟨hneq, ih htl hseam'⟩

/-- Repeat a list `k` times. -/
def repeatList {α : Type} (blk : List α) : Nat → List α
  | 0 => []
  | k + 1 => blk ++ repeatList blk k

theorem repeatList_length {α : Type} (blk : List α) (k : Nat) :
    (repeatList blk k).length = blk.length * k := by
  induction k with
  | zero => simp [repeatList]
  | succ m ih =>
      simp only [repeatList, List.length_append, ih, Nat.mul_succ]
      omega

theorem repeatList_head? {α : Type} (blk : List α) (k : Nat) (hk : 0 < k) :
    (repeatList blk k).head? = blk.head? := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  cases blk with
  | nil =>
      simp only [repeatList, List.nil_append]
      induction m with
      | zero => rfl
      | succ j ih => simpa [repeatList] using ih
  | cons a tl => rfl

theorem adjDistinct_repeatList {blk : List Nat} (hc : CyclicDistinct blk) (k : Nat) :
    AdjDistinct (repeatList blk k) := by
  induction k with
  | zero => trivial
  | succ m ih =>
      simp only [repeatList]
      apply adjDistinct_append hc.1 ih
      intro a b ha hb
      cases m with
      | zero => simp [repeatList] at hb
      | succ j =>
          rw [repeatList_head? blk (j + 1) (Nat.succ_pos j)] at hb
          exact (hc.2 b a hb ha).symm

-- Part 1A: `GramStack` & Multi-Symbol Block-RLE Exponential Separation

/-- Grammar-compressed stack representation (`GramStack`):
    - `empty`: empty symbol sequence
    - `sym e`: single symbol `e`
    - `cat g1 g2`: concatenation `g1 ++ g2`
    - `blockRep blk k`: multi-symbol Block-RLE macro `blk^k`. -/
inductive GramStack where
  | empty : GramStack
  | sym (e : Nat) : GramStack
  | cat (g1 g2 : GramStack) : GramStack
  | blockRep (blk : List Nat) (k : Nat) : GramStack
  deriving Repr, DecidableEq

/-- Exact concrete stack expansion of a `GramStack`. -/
def GramStack.expand : GramStack → List Nat
  | .empty => []
  | .sym e => [e]
  | .cat g1 g2 => g1.expand ++ g2.expand
  | .blockRep blk k => repeatList blk k

/-- Structural grammar size (`blockRep blk k` costs `|blk| + 1`, independent of `k`!). -/
def GramStack.gramSize : GramStack → Nat
  | .empty => 0
  | .sym _ => 1
  | .cat g1 g2 => g1.gramSize + g2.gramSize + 1
  | .blockRep blk _ => blk.length + 1

/-- Bit-length size accounting for the binary representation of repetition count `k`. -/
def GramStack.bitSize : GramStack → Nat
  | .empty => 0
  | .sym _ => 1
  | .cat g1 g2 => g1.bitSize + g2.bitSize + 1
  | .blockRep blk k => blk.length + log2Bits k

/-- **THEOREM 1A (`theorem_block_rle_exp_beats_single_rle`, `[机证]`):**
    On ANY repeated `L`-symbol cyclically distinct block `(e_1, ..., e_L)^k` (such as
    `AltS1`'s 8-symbol descending timestamp block!):
      1. Single-symbol RLE suffers **`b_runs = L * k ≥ L * k = Ω(k)`** runs,
      2. `GramStack.blockRep blk k` has constant grammar size **`gramSize = L + 1 = O(1)`**,
      3. Its bit-length is **`bitSize = L + log2Bits k = O(L + log k)`** (exponentially smaller
         in `k` than single-symbol RLE!). -/
theorem theorem_block_rle_exp_beats_single_rle
    (blk : List Nat) (k : Nat) (hc : CyclicDistinct blk) :
    runCount (GramStack.blockRep blk k).expand = blk.length * k ∧
    blk.length * k ≤ runCount (GramStack.blockRep blk k).expand ∧
    (GramStack.blockRep blk k).gramSize = blk.length + 1 ∧
    (GramStack.blockRep blk k).bitSize = blk.length + log2Bits k := by
  have hadj : AdjDistinct (GramStack.blockRep blk k).expand := adjDistinct_repeatList hc k
  have hrc : runCount (GramStack.blockRep blk k).expand = blk.length * k := by
    rw [rleEncode_length_of_adjDistinct hadj]
    exact repeatList_length blk k
  exact ⟨hrc, Nat.le_of_eq hrc.symm, rfl, rfl⟩

/-- Concrete `AltS1` 8-symbol block from `45B` stack forensics:
    `[229, 228, 217, 209, 204, 175, 1, 0]`. -/
def altS1Block8 : List Nat := [229, 228, 217, 209, 204, 175, 1, 0]

theorem altS1Block8_cyclicDistinct : CyclicDistinct altS1Block8 := by
  refine ⟨?_, ?_⟩
  · unfold altS1Block8 AdjDistinct
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  · intro a b ha hb
    simp [altS1Block8] at ha hb
    omega

/-- Concrete `AltS1` separation corollary: repeating `altS1Block8` `k` times yields
    exact single-symbol RLE run count `8 * k`, while `GramStack` has constant `gramSize = 9`
    and `bitSize = 8 + log2Bits k` (and at `k = 2^m`, `runCount = 8 * 2^m` vs `bitSize = m + 9`). -/
theorem altS1_8sym_block_separation (k : Nat) :
    runCount (GramStack.blockRep altS1Block8 k).expand = 8 * k ∧
    (GramStack.blockRep altS1Block8 k).gramSize = 9 ∧
    (GramStack.blockRep altS1Block8 k).bitSize = 8 + log2Bits k := by
  have h := theorem_block_rle_exp_beats_single_rle altS1Block8 k altS1Block8_cyclicDistinct
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

-- Part 1B: Safe Lower-Bound Truncation `gramTrunc` & Cut Automaton Soundness

def listEndsZero : List Nat → Bool
  | [] => false
  | [a] => a == 0
  | _ :: rest => listEndsZero rest

theorem listEndsZero_iff : ∀ s : List Nat,
    listEndsZero s = true ↔ ∃ pref, s = pref ++ [0]
  | [] => by simp [listEndsZero]
  | [a] => by
      simp only [listEndsZero, beq_iff_eq]
      constructor
      · intro h; subst h; exact ⟨[], rfl⟩
      · rintro ⟨pref, hp⟩
        cases pref with
        | nil => simp at hp; exact hp
        | cons x tl => cases tl <;> simp at hp
  | a :: b :: rest => by
      simp only [listEndsZero]
      rw [listEndsZero_iff (b :: rest)]
      constructor
      · rintro ⟨pref, hp⟩; exact ⟨a :: pref, by simp [hp]⟩
      · rintro ⟨pref, hp⟩
        cases pref with
        | nil => simp at hp
        | cons x tl =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨tl, hp.2⟩

/-- Check in `O(height)` without expanding whether `g.expand` ends with `0`. -/
def gramEndsZero : GramStack → Bool
  | .empty => false
  | .sym e => e == 0
  | .cat g1 g2 => if gramEndsZero g2 then true else (g2.expand.isEmpty && gramEndsZero g1)
  | .blockRep blk k => (k != 0) && listEndsZero blk

theorem repeatList_endsZero {blk : List Nat} {k : Nat} (hk : 0 < k)
    (hz : ∃ pref, blk = pref ++ [0]) :
    ∃ pref, repeatList blk k = pref ++ [0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero =>
      rcases hz with ⟨pref, hp⟩
      exact ⟨pref, by simp [repeatList, hp]⟩
  | succ j ih =>
      rcases ih (Nat.succ_pos j) with ⟨pref, hp⟩
      refine ⟨blk ++ pref, ?_⟩
      change blk ++ repeatList blk (j + 1) = (blk ++ pref) ++ [0]
      rw [hp, List.append_assoc]

theorem gramEndsZero_sound : ∀ g : GramStack,
    gramEndsZero g = true → ∃ pref, g.expand = pref ++ [0]
  | .empty, h => by cases h
  | .sym e, h => by
      simp only [gramEndsZero, beq_iff_eq] at h
      subst h
      exact ⟨[], rfl⟩
  | .cat g1 g2, h => by
      simp only [gramEndsZero] at h
      cases hz2 : gramEndsZero g2 with
      | true =>
          rcases gramEndsZero_sound g2 hz2 with ⟨pref, hp⟩
          exact ⟨g1.expand ++ pref, by simp [GramStack.expand, hp, List.append_assoc]⟩
      | false =>
          rw [hz2] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          have he2 : g2.expand = [] := List.isEmpty_iff.mp h.1
          rcases gramEndsZero_sound g1 h.2 with ⟨pref, hp⟩
          exact ⟨pref, by simp [GramStack.expand, he2, hp]⟩
  | .blockRep blk k, h => by
      simp only [gramEndsZero, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hk : 0 < k := Nat.pos_of_ne_zero h.1
      have hz := (listEndsZero_iff blk).mp h.2
      exact repeatList_endsZero hk hz

/-- Key structural theorem: any prefix `p` ending in `0` of a `ValidStack (p ++ t)`
    is ITSELF a `ValidStack`! -/
theorem validStack_prefix_of_endsZero : ∀ {p t : List Nat},
    ValidStack (p ++ t) → (∃ pref, p = pref ++ [0]) → ValidStack p
  | [], _, _, ⟨pref, hp⟩ => by cases pref <;> simp at hp
  | [0], _, _, _ => .zero_end
  | [a + 1], _, _, ⟨pref, hp⟩ => by
      cases pref with
      | nil => simp at hp
      | cons x tl => cases tl <;> simp at hp
  | 0 :: b :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', b :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons x tl =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨tl, hp.2⟩
      cases hv with
      | cons_zero hvt => exact .cons_zero (validStack_prefix_of_endsZero hvt hsub)
  | (a + 1) :: 0 :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', 0 :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons x tl =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨tl, hp.2⟩
      cases hv with
      | cons_pos_zero hvt => exact .cons_pos_zero (validStack_prefix_of_endsZero hvt hsub)
  | (a + 1) :: (b + 1) :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', (b + 1) :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons x tl =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨tl, hp.2⟩
      cases hv with
      | cons_pos_pos hba hvt => exact .cons_pos_pos hba (validStack_prefix_of_endsZero hvt hsub)

theorem repeatList_add {α : Type} (blk : List α) (m n : Nat) :
    repeatList blk (m + n) = repeatList blk m ++ repeatList blk n := by
  induction m with
  | zero => simp [repeatList]
  | succ j ih => simp [repeatList, Nat.succ_add, ih, List.append_assoc]

/-- Concrete safe lower-bound truncation `gramTrunc (budget : Nat)` on `GramStack`:
    - When `cat g1 g2` exceeds `budget` and `g1` ends in `0`, drops `g2` and truncates `g1`;
    - When `blockRep blk k` exceeds `budget ≥ 1` repetitions and `blk` ends in `0`, caps at `budget`;
    - Always preserves `ValidStack` and satisfies `StackLe (gramTrunc budget g).expand g.expand`! -/
def gramTrunc (budget : Nat) : GramStack → GramStack
  | .empty => .empty
  | .sym e => .sym e
  | .blockRep blk k =>
      if 1 ≤ budget ∧ budget < k ∧ listEndsZero blk then
        .blockRep blk budget
      else
        .blockRep blk k
  | .cat g1 g2 =>
      if (GramStack.cat g1 g2).gramSize ≤ budget then
        .cat g1 g2
      else if gramEndsZero g1 then
        gramTrunc budget g1
      else
        .cat g1 g2

theorem gramTrunc_le (budget : Nat) (g : GramStack) :
    StackLe (gramTrunc budget g).expand g.expand := by
  induction g with
  | empty => exact StackLe.refl _
  | sym e => exact StackLe.refl _
  | blockRep blk k =>
      simp only [gramTrunc]
      split
      · rename_i hc
        have hsum : budget + (k - budget) = k := by omega
        simp only [GramStack.expand]
        rw [← hsum, repeatList_add]
        exact stackLe_append_right _ _
      · exact StackLe.refl _
  | cat g1 g2 ih1 _ =>
      simp only [gramTrunc]
      split
      · exact StackLe.refl _
      · split
        · exact StackLe.trans ih1 (stackLe_append_right g1.expand g2.expand)
        · exact StackLe.refl _

theorem gramTrunc_valid (budget : Nat) (g : GramStack) (hv : ValidStack g.expand) :
    ValidStack (gramTrunc budget g).expand := by
  induction g with
  | empty => exact hv
  | sym e => exact hv
  | blockRep blk k =>
      simp only [gramTrunc]
      split
      · rename_i hc
        have hsum : budget + (k - budget) = k := by omega
        simp only [GramStack.expand] at hv ⊢
        rw [← hsum, repeatList_add] at hv
        have hz : ∃ pref, repeatList blk budget = pref ++ [0] :=
          repeatList_endsZero hc.1 ((listEndsZero_iff blk).mp hc.2.2)
        exact validStack_prefix_of_endsZero hv hz
      · exact hv
  | cat g1 g2 ih1 _ =>
      simp only [gramTrunc]
      split
      · exact hv
      · split
        · rename_i hz1
          have hv1 : ValidStack g1.expand :=
            validStack_prefix_of_endsZero hv (gramEndsZero_sound g1 hz1)
          exact ih1 hv1
        · exact hv

/-- Encode a concrete list back into `GramStack` (preserving exact expansion). -/
def GramStack.ofList : List Nat → GramStack
  | [] => .empty
  | [a] => .sym a
  | a :: rest => .cat (.sym a) (GramStack.ofList rest)

theorem GramStack.expand_ofList : ∀ s : List Nat, (GramStack.ofList s).expand = s
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      simp only [GramStack.ofList, GramStack.expand]
      exact congrArg (a :: ·) (GramStack.expand_ofList (b :: rest))

/-- Specification of ANY sound one-sided grammar truncation operator `trunc`
    (instantiated concretely by `gramTrunc budget` as well as any Block-RLE / NT compressor). -/
def SoundGramTrunc (trunc : GramStack → GramStack) : Prop :=
  ∀ g : GramStack, ValidStack g.expand →
    ValidStack (trunc g).expand ∧ StackLe (trunc g).expand g.expand

theorem gramTrunc_is_sound (budget : Nat) : SoundGramTrunc (gramTrunc budget) :=
  fun g hv => ⟨gramTrunc_valid budget g hv, gramTrunc_le budget g⟩

/-- Grammar-compressed cut automaton step parameterized by any sound truncation `trunc`
    and any exact grammar-level atomic step `stepG` agreeing with `actLetter`. -/
def gramCutStep (stepG : Letter → GramStack → GramStack)
    (trunc : GramStack → GramStack) (g : GramStack) (a : Letter) : GramStack :=
  trunc (stepG a g)

def gramCutEval (stepG : Letter → GramStack → GramStack)
    (trunc : GramStack → GramStack) : List Letter → GramStack → GramStack
  | [], g => g
  | a :: w, g => gramCutEval stepG trunc w (gramCutStep stepG trunc g a)

/-- Acceptance condition (`≥ [0]`): top symbol of expanded grammar stack is `0`. -/
def gramCutAccepts (g : GramStack) : Bool :=
  match g.expand with
  | 0 :: _ => true
  | _ => false

/-- Default concrete grammar step (exact on `expand`). -/
def defaultStepG (a : Letter) (g : GramStack) : GramStack :=
  GramStack.ofList (actLetter a g.expand)

theorem defaultStepG_exact (a : Letter) (g : GramStack) :
    (defaultStepG a g).expand = actLetter a g.expand :=
  GramStack.expand_ofList _

private theorem stackLe_zero_of_valid_zero_head {rest : List Nat}
    (hv : ValidStack (0 :: rest)) : StackLe [0] (0 :: rest) := by
  cases hv with
  | zero_end => exact Or.inr rfl
  | cons_zero hvt =>
      cases hvt with
      | zero_end => exact Or.inl (.head_eq (.nil_cons 0 []))
      | cons_zero _ => exact Or.inl (.head_eq (.nil_cons 0 _))
      | cons_pos_zero _ => exact Or.inl (.head_eq (.nil_cons _ _))
      | cons_pos_pos _ _ => exact Or.inl (.head_eq (.nil_cons _ _))

/-- **THEOREM 1B (`theorem_gram_cut_automaton_soundness`, `[机证]`):**
    For EVERY exact grammar step `stepG` (with `(stepG a g).expand = actLetter a g.expand`),
    EVERY sound one-sided truncation `trunc` (including `gramTrunc budget`), and EVERY
    valid word `w : List Letter`:
      1. The grammar cut stack stays a valid concrete stack and a valid lower bound
         `expand (gramCutEval stepG trunc w (sym 0)) ≤ evalWord w [0]`;
      2. Whenever the grammar-compressed cut automaton accepts `w`, we unconditionally
         have **`[0] ≤ evalWord w [0]`** (`u(o) ≥ o`)! -/
theorem theorem_gram_cut_automaton_soundness
    (stepG : Letter → GramStack → GramStack)
    (hstep : ∀ a g, (stepG a g).expand = actLetter a g.expand)
    (trunc : GramStack → GramStack)
    (htrunc : SoundGramTrunc trunc)
    (w : List Letter) (hw : ValidWord w) :
    ValidStack (gramCutEval stepG trunc w (GramStack.sym 0)).expand ∧
    StackLe (gramCutEval stepG trunc w (GramStack.sym 0)).expand (evalWord w [0]) ∧
    (gramCutAccepts (gramCutEval stepG trunc w (GramStack.sym 0)) = true →
      StackLe [0] (evalWord w [0])) := by
  have hinv : ∀ (u : List Letter) (g : GramStack) (s : List Nat),
      ValidWord u → ValidStack g.expand → ValidStack s → StackLe g.expand s →
      ValidStack (gramCutEval stepG trunc u g).expand ∧
      StackLe (gramCutEval stepG trunc u g).expand (evalWord u s) := by
    intro u
    induction u with
    | nil =>
        intro g s _ hvg _ hle
        exact ⟨hvg, hle⟩
    | cons a rest ih =>
        intro g s hu hvg hvs hle
        have ha : ValidWord [a] := by cases a <;> exact ⟨hu.1, trivial⟩
        have hrest : ValidWord rest := by cases a <;> exact hu.2
        have hv_ag : ValidStack (stepG a g).expand := by
          rw [hstep a g]
          exact actLetter_valid ha hvg
        have htr := htrunc (stepG a g) hv_ag
        have hv_as : ValidStack (actLetter a s) := actLetter_valid ha hvs
        have hle_a : StackLe (stepG a g).expand (actLetter a s) := by
          rw [hstep a g]
          exact actLetter_mono ha hvg hvs hle
        exact ih (trunc (stepG a g)) (actLetter a s) hrest htr.1 hv_as (StackLe.trans htr.2 hle_a)
  have hbase := hinv w (GramStack.sym 0) [0] hw .zero_end .zero_end (StackLe.refl [0])
  refine ⟨hbase.1, hbase.2, ?_⟩
  intro hacc
  unfold gramCutAccepts at hacc
  cases hexp : (gramCutEval stepG trunc w (GramStack.sym 0)).expand with
  | nil => rw [hexp] at hacc; cases hacc
  | cons hd tl =>
      cases hd with
      | zero =>
          have hv0 : ValidStack (0 :: tl) := hexp ▸ hbase.1
          have hge0 : StackLe [0] (0 :: tl) := stackLe_zero_of_valid_zero_head hv0
          exact StackLe.trans hge0 (hexp ▸ hbase.2)
      | succ _ => rw [hexp] at hacc; cases hacc

/-- Concrete corollary specialized to `defaultStepG` and `gramTrunc budget`. -/
theorem theorem_concrete_gramTrunc_cut_sound (budget : Nat) (w : List Letter) (hw : ValidWord w) :
    gramCutAccepts (gramCutEval defaultStepG (gramTrunc budget) w (GramStack.sym 0)) = true →
    StackLe [0] (evalWord w [0]) :=
  (theorem_gram_cut_automaton_soundness defaultStepG defaultStepG_exact (gramTrunc budget)
    (gramTrunc_is_sound budget) w hw).2.2


/-! ============================================================================
    PART 2: Honest `cdd102/CRT` Single-Overlap Periodic-Array Separation (`[证伪]`+`[机证]`)
            & 2D / CRT Product-Period Macro Repair
    ============================================================================ -/

/-- Periodicity & minimal period of a sequence `f : Nat → α`. -/
def IsPeriodic {α : Type} (f : Nat → α) (T : Nat) : Prop :=
  0 < T ∧ ∀ i, f (i + T) = f i

def IsMinimalPeriod {α : Type} (f : Nat → α) (T : Nat) : Prop :=
  IsPeriodic f T ∧ ∀ T', IsPeriodic f T' → T ≤ T'

/-- Exact `cdd102/CRT` cell marker streams for periods `p` and `q`:
    `markA p i = 1` iff `p ∣ (i + 1)`, `markB q i = 1` iff `q ∣ (i + 1)`,
    and composed cell exponent `crtExp p q i = 2 + markA p i + 2 * markB q i ∈ {2, 3, 4, 5}`. -/
def markA (p i : Nat) : Nat := if (i + 1) % p == 0 then 1 else 0
def markB (q i : Nat) : Nat := if (i + 1) % q == 0 then 1 else 0
def crtExp (p q i : Nat) : Nat := 2 + markA p i + 2 * markB q i

theorem markA_mod_eq (p i : Nat) : markA p i = 1 ↔ (i + 1) % p = 0 := by
  unfold markA
  cases h : ((i + 1) % p == 0) with
  | true =>
      have hm : (i + 1) % p = 0 := beq_iff_eq.mp h
      simp [hm]
  | false =>
      have hm : (i + 1) % p ≠ 0 := by
        intro heq; rw [beq_iff_eq.mpr heq] at h; cases h
      simp [hm]

theorem markB_mod_eq (q i : Nat) : markB q i = 1 ↔ (i + 1) % q = 0 :=
  markA_mod_eq q i

/-- `crtExp p q i` uniquely decodes BOTH `markA p i` and `markB q i`! -/
theorem crtExp_inj_bits (p q i j : Nat) (h : crtExp p q i = crtExp p q j) :
    markA p i = markA p j ∧ markB q i = markB q j := by
  unfold crtExp at h
  have ha1 : markA p i ≤ 1 := by unfold markA; split <;> omega
  have ha2 : markA p j ≤ 1 := by unfold markA; split <;> omega
  have hb1 : markB q i ≤ 1 := by unfold markB; split <;> omega
  have hb2 : markB q j ≤ 1 := by unfold markB; split <;> omega
  omega

theorem markA_periodic {p : Nat} (hp : 0 < p) : IsPeriodic (markA p) p := by
  refine ⟨hp, fun i => ?_⟩
  unfold markA
  have hmod : (i + p + 1) % p = (i + 1) % p := by
    have heq : i + p + 1 = (i + 1) + p := by omega
    rw [heq, Nat.add_mod_right]
  rw [hmod]

theorem markA_minimal_period {p : Nat} (hp : 2 ≤ p) : IsMinimalPeriod (markA p) p := by
  refine ⟨markA_periodic (by omega), ?_⟩
  intro T ⟨hTpos, hTper⟩
  by_cases hlt : T < p
  · have h1 : markA p (p - 1) = 1 := by
      rw [markA_mod_eq]
      have heq : p - 1 + 1 = p := by omega
      rw [heq, Nat.mod_self]
    have h2 : markA p (p - 1 + T) = 1 := by rw [hTper (p - 1), h1]
    have hm := (markA_mod_eq p (p - 1 + T)).mp h2
    have heq : p - 1 + T + 1 = T + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hm
    omega
  · omega

theorem dvd_of_coprime_mul {p q d : Nat} (hcop : Nat.Coprime p q)
    (hp : p ∣ d) (hq : q ∣ d) : p * q ∣ d := by
  rcases hp with ⟨k, rfl⟩
  have hqk : q ∣ k := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm) hq
  rcases hqk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

/-- Length-`L` window of `crtExp p q` starting at cell `i`. -/
def crtWindow (p q L i : Nat) : List Nat :=
  (List.range L).map (fun j => crtExp p q (i + j))

theorem crtWindow_getElem {p q L i j : Nat} (hj : j < L)
    (h : crtWindow p q L i = crtWindow p q L i') :
    crtExp p q (i + j) = crtExp p q (i' + j) := by
  have hlen : j < (crtWindow p q L i).length := by simp [crtWindow, hj]
  have hlen' : j < (crtWindow p q L i').length := by simp [crtWindow, hj]
  have hget : (crtWindow p q L i)[j]'hlen = (crtWindow p q L i')[j]'hlen' := by
    simp [h]
  simpa [crtWindow] using hget

/-- **THEOREM 2A (`theorem_crt_single_overlap_period_lcm`, `[机证]`):**
    Composing two periodic sequences of coprime periods `p, q ≥ 2` yields:
      1. Exact minimal period `p` for `markA p` and `q` for `markB q`;
      2. Exact minimal period **`p * q`** for the single-overlap composition `crtExp p q`;
      3. Whenever `p ≤ q`, all **`p * q`** length-`q` windows `crtWindow p q q i` (`0 ≤ i < p * q`)
         are **pairwise distinct**! -/
theorem theorem_crt_single_overlap_period_lcm {p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    IsMinimalPeriod (markA p) p ∧
    IsMinimalPeriod (markB q) q ∧
    IsMinimalPeriod (crtExp p q) (p * q) ∧
    (p ≤ q → ∀ i1 i2, i1 < p * q → i2 < p * q →
      crtWindow p q q i1 = crtWindow p q q i2 → i1 = i2) := by
  have hper_pq : IsPeriodic (crtExp p q) (p * q) := by
    refine ⟨Nat.mul_pos (by omega) (by omega), fun i => ?_⟩
    unfold crtExp markA markB
    have hma : (i + p * q + 1) % p = (i + 1) % p := by
      have heq : i + p * q + 1 = (i + 1) + p * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    have hmb : (i + p * q + 1) % q = (i + 1) % q := by
      have heq : i + p * q + 1 = (i + 1) + p * q := by omega
      rw [heq, Nat.add_mul_mod_self_right]
    rw [hma, hmb]
  have hmin_pq : IsMinimalPeriod (crtExp p q) (p * q) := by
    refine ⟨hper_pq, ?_⟩
    intro T ⟨hTpos, hTper⟩
    have hA_eq : markA p (p - 1 + T) = markA p (p - 1) :=
      (crtExp_inj_bits p q (p - 1 + T) (p - 1) (hTper (p - 1))).1
    have hA1 : markA p (p - 1) = 1 := by
      rw [markA_mod_eq, show p - 1 + 1 = p by omega, Nat.mod_self]
    rw [hA1, markA_mod_eq] at hA_eq
    have hpT : p ∣ T := by
      have heq : p - 1 + T + 1 = T + p := by omega
      rw [heq, Nat.add_mod_right] at hA_eq
      exact Nat.dvd_of_mod_eq_zero hA_eq
    have hB_eq : markB q (q - 1 + T) = markB q (q - 1) :=
      (crtExp_inj_bits p q (q - 1 + T) (q - 1) (hTper (q - 1))).2
    have hB1 : markB q (q - 1) = 1 := by
      rw [markB_mod_eq, show q - 1 + 1 = q by omega, Nat.mod_self]
    rw [hB1, markB_mod_eq] at hB_eq
    have hqT : q ∣ T := by
      have heq : q - 1 + T + 1 = T + q := by omega
      rw [heq, Nat.add_mod_right] at hB_eq
      exact Nat.dvd_of_mod_eq_zero hB_eq
    exact Nat.le_of_dvd hTpos (dvd_of_coprime_mul hcop hpT hqT)
  refine ⟨markA_minimal_period hp, markA_minimal_period hq, hmin_pq, ?_⟩
  intro hpq i1 i2 hi1 hi2 hwin
  suffices hord : ∀ a b, a < b → b < p * q → crtWindow p q q a = crtWindow p q q b → False by
    by_cases h12 : i1 < i2
    · exact False.elim (hord i1 i2 h12 hi2 hwin)
    · by_cases h21 : i2 < i1
      · exact False.elim (hord i2 i1 h21 hi1 hwin.symm)
      · omega
  intro a b hab hbpq hwb
  -- Pick j_p < p <= q hitting markA = 1 at a + j_p
  let jp := p - 1 - (a % p)
  have hjp_lt_p : jp < p := by
    have := Nat.mod_lt a (by omega : 0 < p)
    omega
  have hjp_lt_q : jp < q := Nat.lt_of_lt_of_le hjp_lt_p hpq
  have hap : (a + jp + 1) % p = 0 := by
    have hmod : a % p < p := Nat.mod_lt a (by omega)
    have heq : a + jp + 1 = (a - a % p) + p := by
      have hle : a % p ≤ a := Nat.mod_le a p
      omega
    have hdiv : a - a % p = p * (a / p) := by
      have hdm := Nat.div_add_mod a p
      omega
    rw [heq, hdiv, Nat.mul_comm p (a / p)]
    have heq2 : a / p * p + p = (a / p + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq2, Nat.mul_mod_left]
  have hce_p := crtWindow_getElem hjp_lt_q hwb
  have hbp : (b + jp + 1) % p = 0 := by
    have ha1 := (markA_mod_eq p (a + jp)).mpr hap
    have hb1 : markA p (b + jp) = 1 := by rw [← (crtExp_inj_bits p q _ _ hce_p).1, ha1]
    exact (markA_mod_eq p (b + jp)).mp hb1
  have hp_dvd : p ∣ (b - a) := by
    have hd1 : p ∣ (a + jp + 1) := Nat.dvd_of_mod_eq_zero hap
    have hd2 : p ∣ (b + jp + 1) := Nat.dvd_of_mod_eq_zero hbp
    rcases hd1 with ⟨x, hx⟩
    rcases hd2 with ⟨y, hy⟩
    have hxy : x ≤ y := by
      by_cases hgt : y < x
      · have hle := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at hle
        omega
      · omega
    refine ⟨y - x, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  -- Pick j_q < q hitting markB = 1 at a + j_q
  let jq := q - 1 - (a % q)
  have hjq_lt_q : jq < q := by
    have := Nat.mod_lt a (by omega : 0 < q)
    omega
  have haq : (a + jq + 1) % q = 0 := by
    have hmod : a % q < q := Nat.mod_lt a (by omega)
    have heq : a + jq + 1 = (a - a % q) + q := by
      have hle : a % q ≤ a := Nat.mod_le a q
      omega
    have hdiv : a - a % q = q * (a / q) := by
      have hdm := Nat.div_add_mod a q
      omega
    rw [heq, hdiv, Nat.mul_comm q (a / q)]
    have heq2 : a / q * q + q = (a / q + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq2, Nat.mul_mod_left]
  have hce_q := crtWindow_getElem hjq_lt_q hwb
  have hbq : (b + jq + 1) % q = 0 := by
    have ha1 := (markB_mod_eq q (a + jq)).mpr haq
    have hb1 : markB q (b + jq) = 1 := by rw [← (crtExp_inj_bits p q _ _ hce_q).2, ha1]
    exact (markB_mod_eq q (b + jq)).mp hb1
  have hq_dvd : q ∣ (b - a) := by
    have hd1 : q ∣ (a + jq + 1) := Nat.dvd_of_mod_eq_zero haq
    have hd2 : q ∣ (b + jq + 1) := Nat.dvd_of_mod_eq_zero hbq
    rcases hd1 with ⟨x, hx⟩
    rcases hd2 with ⟨y, hy⟩
    have hxy : x ≤ y := by
      by_cases hgt : y < x
      · have hle := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at hle
        omega
      · omega
    refine ⟨y - x, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hpq_dvd : p * q ∣ (b - a) := dvd_of_coprime_mul hcop hp_dvd hq_dvd
  have hle := Nat.le_of_dvd (by omega) hpq_dvd
  omega

-- Flat `44E` `PieceSLP` Projected-Word Window Complexity Lower Bound (`[证伪]` + `[机证]`)

/-- Projected `[2, 5]`-jump grammar mirroring `44E`'s `PieceSLP` constructors and exact cost:
    - `empty` (`cost = 0`), `atom` (`cost = 1`, ≤ 1 char), `affProg` (`cost = 1`, ≤ 4 chars in `[2,5]`),
    - `cat a b` (`cost = a.cost + b.cost`), `shift a` (`cost = a.cost + 1`),
    - `conjDouble a` (`cost = a.cost + 1`, repeats `a` twice), `pow a r` (`cost = a.cost + 1`). -/
inductive FlatSLP where
  | empty : FlatSLP
  | atom (c : Nat) : FlatSLP
  | affProg (cs : List Nat) (hlen : cs.length ≤ 4) : FlatSLP
  | cat (a b : FlatSLP) : FlatSLP
  | shift (a : FlatSLP) : FlatSLP
  | conjDouble (a : FlatSLP) : FlatSLP
  | pow (a : FlatSLP) (r : Nat) : FlatSLP

def FlatSLP.expand : FlatSLP → List Nat
  | .empty => []
  | .atom c => [c]
  | .affProg cs _ => cs
  | .cat a b => a.expand ++ b.expand
  | .shift a => a.expand
  | .conjDouble a => a.expand ++ a.expand
  | .pow a r => repeatList a.expand r

def FlatSLP.cost : FlatSLP → Nat
  | .empty => 0
  | .atom _ => 1
  | .affProg _ _ => 1
  | .cat a b => a.cost + b.cost
  | .shift a => a.cost + 1
  | .conjDouble a => a.cost + 1
  | .pow a _ => a.cost + 1

theorem flatSLP_cost_zero_empty : ∀ g : FlatSLP, g.cost = 0 → g.expand = []
  | .empty, _ => rfl
  | .atom _, h => by simp [FlatSLP.cost] at h
  | .affProg _ _, h => by simp [FlatSLP.cost] at h
  | .shift _, h => by simp [FlatSLP.cost] at h
  | .conjDouble _, h => by simp [FlatSLP.cost] at h
  | .pow _ _, h => by simp [FlatSLP.cost] at h
  | .cat a b, h => by
      simp only [FlatSLP.cost] at h
      have ha : a.cost = 0 := by omega
      have hb : b.cost = 0 := by omega
      simp [FlatSLP.expand, flatSLP_cost_zero_empty a ha, flatSLP_cost_zero_empty b hb]

/-- Contiguous length-`k` window of `xs` starting at position `pos`. -/
def sliceAt (xs : List Nat) (pos k : Nat) : List Nat :=
  (xs.drop pos).take k

/-- All length-`k` windows crossing the seam of `u ++ v` (at most `k` windows!). -/
def seamWindows (u v : List Nat) (k : Nat) : List (List Nat) :=
  if u.isEmpty || v.isEmpty then []
  else (List.range k).map (fun r => sliceAt (u ++ v) (u.length - (r + 1)) k)

theorem seamWindows_length_le (u v : List Nat) (k : Nat) :
    (seamWindows u v k).length ≤ k := by
  unfold seamWindows
  split
  · simp
  · simp

/-- All length-`k` windows crossing at least one seam of `repeatList u r` (at most `k` windows!):
    each window is determined by its starting offset modulo `u.length` inside the first copy
    that it touches (`min u.length k` offsets, hence `≤ k`!). -/
def powSeamWindows (u : List Nat) (r k : Nat) : List (List Nat) :=
  if u.isEmpty || r < 2 then []
  else
    let full := repeatList u r
    if u.length < k then
      (List.range u.length).map (fun off => sliceAt full off k)
    else
      (List.range k).map (fun d => sliceAt full (u.length - (d + 1)) k)

theorem powSeamWindows_length_le (u : List Nat) (r k : Nat) :
    (powSeamWindows u r k).length ≤ k := by
  unfold powSeamWindows
  split
  · simp
  · split
    · rename_i hlt; simp; omega
    · simp

/-- Explicit list covering EVERY length-`k` contiguous window of `g.expand` (for `k ≥ 5`). -/
def winCover (g : FlatSLP) (k : Nat) : List (List Nat) :=
  match g with
  | .empty => []
  | .atom _ => []
  | .affProg _ _ => []
  | .shift a => winCover a k
  | .cat a b => winCover a k ++ winCover b k ++ seamWindows a.expand b.expand k
  | .conjDouble a => winCover a k ++ seamWindows a.expand a.expand k
  | .pow a r => winCover a k ++ powSeamWindows a.expand r k

/-- Exact `cdd102/CRT` window-count upper bound:
    `|(winCover g k)| ≤ k * (2 * g.cost - 1)` for every `FlatSLP` `g`! -/
theorem winCover_length_le (g : FlatSLP) (k : Nat) :
    (winCover g k).length ≤ k * (2 * g.cost - 1) := by
  induction g with
  | empty => simp [winCover]
  | atom _ => simp [winCover]
  | affProg _ _ => simp [winCover]
  | shift a ih =>
      simp only [winCover, FlatSLP.cost]
      have hle : 2 * a.cost - 1 ≤ 2 * (a.cost + 1) - 1 := by omega
      exact Nat.le_trans ih (Nat.mul_le_mul_left k hle)
  | conjDouble a ih =>
      simp only [winCover, FlatSLP.cost, List.length_append]
      by_cases h0 : a.cost = 0
      · have he : a.expand = [] := flatSLP_cost_zero_empty a h0
        have hs : (seamWindows a.expand a.expand k).length = 0 := by simp [seamWindows, he]
        rw [h0] at ih
        simp only [Nat.mul_zero, Nat.zero_sub] at ih
        rw [hs]
        omega
      · have hsm := seamWindows_length_le a.expand a.expand k
        have hstep : k * (2 * a.cost - 1) + k ≤ k * (2 * (a.cost + 1) - 1) := by
          have heq : k * (2 * (a.cost + 1) - 1) = k * (2 * a.cost - 1) + 2 * k := by
            have h1 : 2 * (a.cost + 1) - 1 = (2 * a.cost - 1) + 2 := by omega
            rw [h1, Nat.mul_add, Nat.mul_comm k 2]
          omega
        omega
  | pow a r ih =>
      simp only [winCover, FlatSLP.cost, List.length_append]
      by_cases h0 : a.cost = 0
      · have he : a.expand = [] := flatSLP_cost_zero_empty a h0
        have hs : (powSeamWindows a.expand r k).length = 0 := by simp [powSeamWindows, he]
        rw [h0] at ih
        simp only [Nat.mul_zero, Nat.zero_sub] at ih
        rw [hs]
        omega
      · have hsm := powSeamWindows_length_le a.expand r k
        have hstep : k * (2 * a.cost - 1) + k ≤ k * (2 * (a.cost + 1) - 1) := by
          have heq : k * (2 * (a.cost + 1) - 1) = k * (2 * a.cost - 1) + 2 * k := by
            have h1 : 2 * (a.cost + 1) - 1 = (2 * a.cost - 1) + 2 := by omega
            rw [h1, Nat.mul_add, Nat.mul_comm k 2]
          omega
        omega
  | cat a b iha ihb =>
      simp only [winCover, FlatSLP.cost, List.length_append]
      by_cases ha0 : a.cost = 0
      · have he : a.expand = [] := flatSLP_cost_zero_empty a ha0
        have hs : (seamWindows a.expand b.expand k).length = 0 := by simp [seamWindows, he]
        rw [ha0] at iha ⊢
        simp only [Nat.mul_zero, Nat.zero_sub, Nat.zero_add] at iha ⊢
        rw [hs]
        omega
      · by_cases hb0 : b.cost = 0
        · have he : b.expand = [] := flatSLP_cost_zero_empty b hb0
          have hs : (seamWindows a.expand b.expand k).length = 0 := by simp [seamWindows, he]
          rw [hb0] at ihb ⊢
          simp only [Nat.mul_zero, Nat.zero_sub, Nat.add_zero] at ihb ⊢
          rw [hs]
          omega
        · have hsm := seamWindows_length_le a.expand b.expand k
          have hstep : k * (2 * a.cost - 1) + k * (2 * b.cost - 1) + k =
              k * (2 * (a.cost + b.cost) - 1) := by
            have h1 : (2 * a.cost - 1) + (2 * b.cost - 1) + 1 = 2 * (a.cost + b.cost) - 1 := by omega
            rw [← h1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega

private theorem sliceAt_append_left {u v : List Nat} {pos k : Nat} (h : pos + k ≤ u.length) :
    sliceAt (u ++ v) pos k = sliceAt u pos k := by
  unfold sliceAt
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp; omega)]

private theorem sliceAt_append_right {u v : List Nat} {pos k : Nat} (h : u.length ≤ pos) :
    sliceAt (u ++ v) pos k = sliceAt v (pos - u.length) k := by
  unfold sliceAt
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem sliceAt_append_mem {u v : List Nat} {pos k : Nat}
    (hfit : pos + k ≤ (u ++ v).length) :
    (pos + k ≤ u.length ∧ sliceAt (u ++ v) pos k = sliceAt u pos k) ∨
    (u.length ≤ pos ∧ sliceAt (u ++ v) pos k = sliceAt v (pos - u.length) k) ∨
    sliceAt (u ++ v) pos k ∈ seamWindows u v k := by
  by_cases hl : pos + k ≤ u.length
  · exact Or.inl ⟨hl, sliceAt_append_left hl⟩
  · by_cases hr : u.length ≤ pos
    · exact Or.inr (Or.inl ⟨hr, sliceAt_append_right hr⟩)
    · right; right
      have hu_ne : u.isEmpty = false := by
        cases u with
        | nil => simp at hr
        | cons _ _ => rfl
      have hv_ne : v.isEmpty = false := by
        cases v with
        | nil => simp at hfit; omega
        | cons _ _ => rfl
      unfold seamWindows
      rw [hu_ne, hv_ne]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
      refine ⟨u.length - pos - 1, by omega, ?_⟩
      have heq : u.length - (u.length - pos - 1 + 1) = pos := by omega
      rw [heq]

private theorem repeatList_drop_mul {α : Type} (u : List α) (q m : Nat) :
    (repeatList u (q + m)).drop (q * u.length) = repeatList u m := by
  rw [repeatList_add, List.drop_append]
  have hl : (repeatList u q).length = q * u.length := by rw [repeatList_length, Nat.mul_comm]
  rw [hl, List.drop_eq_nil_of_le (by rw [hl]; exact Nat.le_refl _), List.nil_append, Nat.sub_self, List.drop_zero]

private theorem sliceAt_repeatList_shift (u : List Nat) (r pos k : Nat)
    (hfit : pos + k ≤ (repeatList u r).length) (hu : 0 < u.length) :
    sliceAt (repeatList u r) pos k = sliceAt (repeatList u r) (pos % u.length) k := by
  let q := pos / u.length
  let off := pos % u.length
  have hpos_eq : pos = q * u.length + off := by
    have hdm := Nat.div_add_mod pos u.length
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hq_le : q ≤ r := by
    rw [repeatList_length] at hfit
    have h1 : q * u.length ≤ r * u.length := by
      have : u.length * r = r * u.length := Nat.mul_comm _ _
      omega
    exact Nat.le_of_mul_le_mul_right h1 hu
  have hm : q + (r - q) = r := by omega
  have hlen_rem : off + k ≤ (repeatList u (r - q)).length := by
    rw [repeatList_length] at hfit ⊢
    have h1 : u.length * r = q * u.length + (r - q) * u.length := by
      rw [← Nat.add_mul, hm, Nat.mul_comm]
    have h2 : u.length * (r - q) = (r - q) * u.length := Nat.mul_comm _ _
    omega
  have hdrop1 : (repeatList u r).drop pos = (repeatList u (r - q)).drop off := by
    rw [hpos_eq, ← List.drop_drop]
    rw [show repeatList u r = repeatList u (q + (r - q)) by rw [hm]]
    rw [repeatList_drop_mul]
  have hdrop2 : ((repeatList u r).drop off).take k = ((repeatList u (r - q)).drop off).take k := by
    have hsplit : repeatList u r = repeatList u (r - q) ++ repeatList u q := by
      rw [← repeatList_add, show r - q + q = r by omega]
    rw [hsplit]
    exact sliceAt_append_left hlen_rem
  unfold sliceAt
  rw [hdrop1, hdrop2]

theorem sliceAt_mem_winCover {g : FlatSLP} {pos k : Nat} (hk : 5 ≤ k)
    (hfit : pos + k ≤ g.expand.length) :
    sliceAt g.expand pos k ∈ winCover g k := by
  induction g generalizing pos with
  | empty => simp [FlatSLP.expand] at hfit; omega
  | atom _ => simp [FlatSLP.expand] at hfit; omega
  | affProg cs hlen => simp [FlatSLP.expand] at hfit; omega
  | shift a ih => exact ih hfit
  | cat a b iha ihb =>
      simp only [FlatSLP.expand, winCover] at hfit ⊢
      rcases sliceAt_append_mem hfit with ⟨hl, heq⟩ | ⟨hr, heq⟩ | hsm
      · rw [heq]
        exact List.mem_append_left _ (List.mem_append_left _ (iha hl))
      · rw [heq]
        have hfitb : pos - a.expand.length + k ≤ b.expand.length := by
          simp only [List.length_append] at hfit; omega
        exact List.mem_append_left _ (List.mem_append_right _ (ihb hfitb))
      · exact List.mem_append_right _ hsm
  | conjDouble a ih =>
      simp only [FlatSLP.expand, winCover] at hfit ⊢
      rcases sliceAt_append_mem hfit with ⟨hl, heq⟩ | ⟨hr, heq⟩ | hsm
      · rw [heq]; exact List.mem_append_left _ (ih hl)
      · rw [heq]
        have hfit2 : pos - a.expand.length + k ≤ a.expand.length := by
          simp only [List.length_append] at hfit; omega
        exact List.mem_append_left _ (ih hfit2)
      · exact List.mem_append_right _ hsm
  | pow a r ih =>
      simp only [FlatSLP.expand, winCover] at hfit ⊢
      have hu_pos : 0 < a.expand.length := by
        rw [repeatList_length] at hfit
        cases hlen : a.expand.length with
        | zero => rw [hlen, Nat.zero_mul] at hfit; omega
        | succ m => exact Nat.succ_pos m
      have hu_ne : a.expand.isEmpty = false := by
        cases h : a.expand with
        | nil => rw [h] at hu_pos; simp at hu_pos
        | cons _ _ => rfl
      by_cases hr2 : r < 2
      · cases r with
        | zero => simp [repeatList] at hfit; omega
        | succ j =>
            cases j with
            | zero =>
                simp only [repeatList, List.append_nil] at hfit ⊢
                exact List.mem_append_left _ (ih hfit)
            | succ _ => omega
      · -- Shift `pos` to `off = pos % a.expand.length` inside the first copy!
        rw [sliceAt_repeatList_shift a.expand r pos k hfit hu_pos]
        let off := pos % a.expand.length
        have hoff_lt : off < a.expand.length := Nat.mod_lt pos hu_pos
        by_cases hinside : off + k ≤ a.expand.length
        · -- Fits strictly inside the first copy of `a.expand`!
          have hsplit : repeatList a.expand r = a.expand ++ repeatList a.expand (r - 1) := by
            cases r with
            | zero => omega
            | succ m => rfl
          rw [hsplit, sliceAt_append_left hinside]
          exact List.mem_append_left _ (ih hinside)
        · -- Crosses at least one seam -> in `powSeamWindows`!
          apply List.mem_append_right
          unfold powSeamWindows
          rw [hu_ne]
          have hnot_r : decide (r < 2) = false := decide_eq_false hr2
          simp only [Bool.false_or, hnot_r, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : a.expand.length < k
          · simp only [hlt, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨off, hoff_lt, rfl⟩
          · simp only [hlt, ↓reduceIte, List.mem_map, List.mem_range]
            refine ⟨a.expand.length - off - 1, by omega, ?_⟩
            have heq : a.expand.length - (a.expand.length - off - 1 + 1) = off := by omega
            rw [heq]

-- Constructive Pigeonhole (`List.Nodup` Subset Length Bound, zero Mathlib!)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
      have ha_mem : a ∈ ys := hsub a List.mem_cons_self
      have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hsub_erase : ∀ x ∈ xs, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => ha_not_xs (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset hnd_xs hsub_erase
      have herase_len : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem ha_mem]
        have hpos : 0 < ys.length := List.length_pos_of_mem ha_mem
        omega
      simp only [List.length_cons]
      omega

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hnd, hinj => by
      rw [List.map_cons, List.nodup_cons]
      have ha_not : a ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      refine ⟨?_, nodup_map_of_inj_on hnd_xs (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hfb⟩
      have hab : a = b := hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm
      exact ha_not (hab ▸ hb)

/-- Doubled `[2, 5]` jump sequence from `cdd102/CRT`: `r_0, r_0, r_1, r_1, ..., r_{2pq-1}, r_{2pq-1}`. -/
def crtDoubleSeq (p q : Nat) : List Nat :=
  (List.range (4 * p * q)).map (fun t => crtExp p q (t / 2))

theorem crtDoubleSeq_length (p q : Nat) : (crtDoubleSeq p q).length = 4 * p * q := by
  simp [crtDoubleSeq]

/-- Extract the length-`(2*q)` doubled window at cell `i` (`0 ≤ i < p * q`). -/
def crtDoubleWin (p q i : Nat) : List Nat :=
  sliceAt (crtDoubleSeq p q) (2 * i) (2 * q)

theorem crtDoubleWin_eq_map {p q i : Nat} (hp : 1 ≤ p) (hi : i < p * q) :
    crtDoubleWin p q i = (List.range (2 * q)).map (fun j => crtExp p q (i + j / 2)) := by
  unfold crtDoubleWin sliceAt crtDoubleSeq
  have h4pq : 4 * p * q = 4 * (p * q) := Nat.mul_assoc 4 p q
  have hqle : q ≤ p * q := by
    calc q = 1 * q := (Nat.one_mul q).symm
      _ ≤ p * q := Nat.mul_le_mul_right q hp
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < 2 * q := by simpa using hj2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    have hdiv : (2 * i + j) / 2 = i + j / 2 := by omega
    rw [hdiv]

theorem crtDoubleWin_inj {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q)
    (hcop : Nat.Coprime p q) {i1 i2 : Nat} (h1 : i1 < p * q) (h2 : i2 < p * q)
    (heq : crtDoubleWin p q i1 = crtDoubleWin p q i2) : i1 = i2 := by
  have hp1 : 1 ≤ p := by omega
  have hwin : crtWindow p q q i1 = crtWindow p q q i2 := by
    unfold crtWindow
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj : j < q := by simpa using hj1
      have h2j : 2 * j < (crtDoubleWin p q i1).length := by
        rw [crtDoubleWin_eq_map hp1 h1]; simp; omega
      have h2j' : 2 * j < (crtDoubleWin p q i2).length := by
        rw [crtDoubleWin_eq_map hp1 h2]; simp; omega
      have hget : (crtDoubleWin p q i1)[2 * j]'h2j = (crtDoubleWin p q i2)[2 * j]'h2j' := by
        simp [heq]
      simp only [crtDoubleWin_eq_map hp1 h1, crtDoubleWin_eq_map hp1 h2, List.getElem_map,
        List.getElem_range] at hget ⊢
      have hd : 2 * j / 2 = j := by omega
      rw [hd] at hget
      exact hget
  exact (theorem_crt_single_overlap_period_lcm hp hq hcop).2.2.2 hpq i1 i2 h1 h2 hwin

/-- **THEOREM 2B (`theorem_crt_flat_slp_lower_bound`, `[证伪]` + `[机证]`):**
    EVERY `FlatSLP` `g` expanding to `crtDoubleSeq p q` (`2 ≤ p ≤ q`, `5 ≤ 2*q`, `Nat.Coprime p q`)
    satisfies **`p ≤ 4 * g.cost`** (exact `cdd102/CRT` bound: `4 * S(B ∘ A) ≥ p = 2^d + 1`!). -/
theorem theorem_crt_flat_slp_lower_bound {p q : Nat} (hp : 2 ≤ p) (hq : 3 ≤ q) (hpq : p ≤ q)
    (hcop : Nat.Coprime p q) (g : FlatSLP) (hexp : g.expand = crtDoubleSeq p q) :
    p ≤ 4 * g.cost := by
  let ws := (List.range (p * q)).map (crtDoubleWin p q)
  have hnd : ws.Nodup :=
    nodup_map_of_inj_on List.nodup_range (fun x hx y hy hxy =>
      crtDoubleWin_inj hp (by omega) hpq hcop (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
  have hsub : ∀ w ∈ ws, w ∈ winCover g (2 * q) := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨i, hi, rfl⟩
    have hilt : i < p * q := List.mem_range.mp hi
    unfold crtDoubleWin
    rw [← hexp]
    apply sliceAt_mem_winCover (by omega : 5 ≤ 2 * q)
    rw [hexp, crtDoubleSeq_length]
    have h4pq : 4 * p * q = 4 * (p * q) := Nat.mul_assoc 4 p q
    have hqle : q ≤ p * q := by
      calc q = 1 * q := (Nat.one_mul q).symm
        _ ≤ p * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hpig : ws.length ≤ (winCover g (2 * q)).length := nodup_length_le_of_subset hnd hsub
  have hwlen : ws.length = p * q := by simp [ws]
  have hcov : (winCover g (2 * q)).length ≤ (2 * q) * (2 * g.cost - 1) :=
    winCover_length_le g (2 * q)
  have hprod : p * q ≤ (4 * g.cost) * q := by
    have h1 : (2 * q) * (2 * g.cost - 1) ≤ (4 * g.cost) * q := by
      have h2 : 2 * g.cost - 1 ≤ 2 * g.cost := Nat.sub_le _ _
      calc (2 * q) * (2 * g.cost - 1) ≤ (2 * q) * (2 * g.cost) := Nat.mul_le_mul_left _ h2
        _ = (4 * g.cost) * q := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_right hprod (by omega : 0 < q)

/-- Constructive `O(d)`-cost `FlatSLP` witness for each input periodic array (`A_d` or `B_d`)
    before the single overlapping composition (`d_ov = 1`). -/
def makePeriodicInputSLP (periodReps repeatOuter : Nat) (marker : Nat) : FlatSLP :=
  FlatSLP.pow (FlatSLP.cat (FlatSLP.pow (FlatSLP.atom 1) periodReps) (FlatSLP.atom marker)) repeatOuter

theorem makePeriodicInputSLP_cost (periodReps repeatOuter marker : Nat) :
    (makePeriodicInputSLP periodReps repeatOuter marker).cost = 4 := rfl

/-- **THEOREM 2C (`theorem_crt_falsifies_44e_single_overlap_poly`, `[证伪]` + `[机证]`):**
    Refutes `44E`'s naive multiplicative `ExecDAG` bound at `d_ov = 1`:
    For EVERY constant `c_ov : Nat`, there exists `d ≥ 2` (`p = 2^d + 1`, `q = 2^(d+1) + 1`)
    such that BOTH periodic input arrays have `FlatSLP` size `≤ 3 * d + 20` (`O(d)`), yet
    EVERY `FlatSLP` expanding to their single-overlap composition `crtDoubleSeq p q`
    violates `g.cost ≤ c_ov * (3 * d + 21) * (3 * d + 24)`! -/
theorem theorem_crt_falsifies_44e_single_overlap_poly (c_ov : Nat) :
    ∃ d : Nat, 2 ≤ d ∧
      (makePeriodicInputSLP (2 ^ d) (2 * (2 ^ (d + 1) + 1)) 2).cost ≤ 3 * d + 20 ∧
      (makePeriodicInputSLP (2 ^ (d + 1)) (2 * (2 ^ d + 1)) 3).cost ≤ 3 * d + 20 ∧
      ∀ g : FlatSLP, g.expand = crtDoubleSeq (2 ^ d + 1) (2 ^ (d + 1) + 1) →
        c_ov * (3 * d + 21) * (3 * d + 24) < g.cost := by
  -- Choose `d` via `pow2_beats_poly` so `4 * c_ov * (3*d+21)*(3*d+24) < 2^d + 1`!
  obtain ⟨k, hk⟩ := pow2_beats_poly (4 * (c_ov + 1) * 625) 2
  let d := k + 2
  have hd2 : 2 ≤ d := by omega
  refine ⟨d, hd2, by simp [makePeriodicInputSLP_cost], by simp [makePeriodicInputSLP_cost], ?_⟩
  intro g hexp
  have h2d_eq : 2 ^ d = 4 * 2 ^ k := by
    change 2 ^ (k + 2) = 4 * 2 ^ k
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  have hp2 : 2 ≤ 2 ^ d + 1 := by have := Nat.one_le_two_pow (n := k); omega
  have hq3 : 3 ≤ 2 ^ (d + 1) + 1 := by
    have := Nat.one_le_two_pow (n := k)
    rw [Nat.pow_succ]
    omega
  have hpq : 2 ^ d + 1 ≤ 2 ^ (d + 1) + 1 := by rw [Nat.pow_succ]; omega
  have hlb : 2 ^ d + 1 ≤ 4 * g.cost :=
    theorem_crt_flat_slp_lower_bound hp2 hq3 hpq (coprime_pow2_succ d) g hexp
  have hquad : (3 * d + 21) * (3 * d + 24) ≤ 2500 * (k + 1) ^ 2 := by
    have h1 : 3 * d + 21 ≤ 50 * (k + 1) := by omega
    have h2 : 3 * d + 24 ≤ 50 * (k + 1) := by omega
    have hm := Nat.mul_le_mul h1 h2
    have hre : 50 * (k + 1) * (50 * (k + 1)) = 2500 * (k + 1) ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      have h50 : 50 * 50 = 2500 := rfl
      rw [← h50]
      ac_rfl
    omega
  have hbound : 4 * (c_ov * (3 * d + 21) * (3 * d + 24)) < 2 ^ d + 1 := by
    have hm1 : 4 * (c_ov * (3 * d + 21) * (3 * d + 24)) ≤
        4 * (c_ov + 1) * (2500 * (k + 1) ^ 2) := by
      have hca : c_ov * (3 * d + 21) * (3 * d + 24) = c_ov * ((3 * d + 21) * (3 * d + 24)) :=
        Nat.mul_assoc _ _ _
      rw [hca]
      have hsub : c_ov * ((3 * d + 21) * (3 * d + 24)) ≤ (c_ov + 1) * (2500 * (k + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.le_succ c_ov) hquad
      have hmul4 := Nat.mul_le_mul_left 4 hsub
      simpa [Nat.mul_assoc] using hmul4
    have hm2 : 4 * (c_ov + 1) * (2500 * (k + 1) ^ 2) =
        4 * (4 * (c_ov + 1) * 625 * (k + 1) ^ 2) := by
      have h25 : 2500 = 4 * 625 := rfl
      rw [h25]
      ac_rfl
    omega
  omega

-- Part 2B: 2D / CRT Product-Period Macro Repair (`[机证]`)

/-- A 2D / CRT Product-Period Macro stores two periodic components independently
    (periods `p` and `q`), avoiding flat `p * q` expansion completely! -/
structure CRTMacro where
  p : Nat
  q : Nat
  perA : List Nat
  perB : List Nat
  hp_len : perA.length = p
  hq_len : perB.length = q
  hp_pos : 0 < p
  hq_pos : 0 < q

/-- Flat storage size of a `CRTMacro` is strictly additive: **`p + q = O(p + q)`**
    (and `O(log p + log q) = O(d)` when each period is stored as a `FlatSLP`!). -/
def CRTMacro.tableSize (m : CRTMacro) : Nat := m.p + m.q

/-- Exact `O(1)`-modular pointwise cell evaluator for `CRTMacro`: NO expansion needed! -/
def CRTMacro.evalCell (m : CRTMacro) (i : Nat) : Nat :=
  let a := m.perA[i % m.p]'(by rw [m.hp_len]; exact Nat.mod_lt i m.hp_pos)
  let b := m.perB[i % m.q]'(by rw [m.hq_len]; exact Nat.mod_lt i m.hq_pos)
  2 + a + 2 * b

def mkCdd102CRTMacro (p q : Nat) (hp : 0 < p) (hq : 0 < q) : CRTMacro :=
  { p := p
    q := q
    perA := (List.range p).map (markA p)
    perB := (List.range q).map (markB q)
    hp_len := by simp
    hq_len := by simp
    hp_pos := hp
    hq_pos := hq }

/-- **THEOREM 2D (`theorem_crt_product_macro_repair`, `[机证]`):**
    The 2D / CRT Product-Period Macro `mkCdd102CRTMacro p q` computes `crtExp p q i`
    **EXACTLY** at every cell `i : Nat` (`O(1)` modular evaluation, zero `p * q` expansion!),
    with additive table size **`p + q`** (and `O(1)` / `O(d)` compressed-period SLP size
    `4 + 4 + 1 = 9`), repairing `44E`'s `d_ov = 1` periodic-overlap blowup! -/
theorem theorem_crt_product_macro_repair (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    (mkCdd102CRTMacro p q hp hq).tableSize = p + q ∧
    ∀ i : Nat, (mkCdd102CRTMacro p q hp hq).evalCell i = crtExp p q i := by
  refine ⟨rfl, fun i => ?_⟩
  unfold mkCdd102CRTMacro CRTMacro.evalCell crtExp
  simp only [List.getElem_map, List.getElem_range]
  have ha : markA p (i % p) = markA p i := by
    unfold markA
    have hm : (i % p + 1) % p = (i + 1) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hm]
  have hb : markB q (i % q) = markB q i := by
    unfold markB
    have hm : (i % q + 1) % q = (i + 1) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hm]
  rw [ha, hb]

end S8S10.SLPGrammarCutAutomata
