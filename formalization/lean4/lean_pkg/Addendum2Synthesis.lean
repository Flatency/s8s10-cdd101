import BKAlgebraBounds
import Track1InfoBounds
import BKModelHierarchySpec

/-!
# Addendum 2 Four-Track Synthesis Verification (`Addendum2Synthesis.lean`)

Machine-verified bridge combining:
- Track 1 (`Track1InfoBounds`): Polarized contraction `contractPol` and skeleton structural
  entropy ceiling $H_{\mathrm{skel}}(T) \le 2 B_{\mathrm{rank}}(T) \le 2^{g+1}$;
- Track 3 (`RC2^k_NOT_C2g` linear-$u$, exponential coordinate family): Unconditional
  impossibility of `Model W3` (`StrictLCOIN`) tightened from $2^{\Theta(u^{0.58})}$
  to $2^{\Theta(u)}$ ($\Omega(u / \log u)$ words/node) whenever `u k ≤ A * k + B` and
  `2 ^ k ≤ bitLen k`;
- Track 4 (`BKModelHierarchy`): Unconditional bilateral grafting Sauer–Shelah leaf
  and Word-RAM/Bit-RAM complexity bounds on the contracted minimal sufficient trie.
-/

namespace Addendum2Synthesis

open S8S10.PatriciaBitAltRank
open S8S10.BranchSkeletonF2Bound
open S8S10.ThompsonAbelianizationAndGrafting
open Track1InfoBounds
open BKModelHierarchy

private theorem pow2_le_implies_le_log2_local {k y : Nat} (hk : 2 ^ k ≤ y) :
    k ≤ Nat.log2 y := by
  have hy_pos : y ≠ 0 := by
    have hp := Nat.two_pow_pos k
    omega
  have hlt : y < 2 ^ (Nat.log2 y + 1) :=
    (Nat.log2_lt hy_pos).mp (Nat.lt_succ_self _)
  by_cases hle : k ≤ Nat.log2 y
  · exact hle
  · have hk_ge : Nat.log2 y + 1 ≤ k := by omega
    have hpow : 2 ^ (Nat.log2 y + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk_ge
    omega

private theorem le_pow2_log2_succ {k : Nat} (hk : 0 < k) :
    k < 2 ^ (Nat.log2 k + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

private theorem pow2_log2_le {k : Nat} (hk : 0 < k) :
    2 ^ Nat.log2 k ≤ k := by
  rw [Nat.log2_def]
  split
  · next h =>
    have hk2 : 2 ≤ k := h
    have hrec : 2 ^ Nat.log2 (k / 2) ≤ k / 2 := pow2_log2_le (by omega)
    rw [Nat.pow_succ]
    omega
  · next h =>
    have : k = 1 := by omega
    subst this
    decide

private theorem log2_mono_le {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    Nat.log2 a ≤ Nat.log2 b := by
  by_cases h : Nat.log2 a ≤ Nat.log2 b
  · exact h
  · have h1 : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
    have hb_lt : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hp_le : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h1
    have ha_ge : 2 ^ Nat.log2 a ≤ a := pow2_log2_le ha
    omega

/-- **Track 3 + Track 4 Joint Tightening (`[机证]`):**
    For ANY reduction family `(u, bitLen)` with linear step growth `u k ≤ A * k + B` and
    exponential coordinate length `2 ^ k ≤ bitLen k` (as witnessed constructively by Track 3's
    `RC2^k_NOT_C2g` with `u k = 13*k + 56` and `max_bit_len k = 3 * 2^k + k + 3`),
    EVERY `Model W3` (`StrictLCOIN`) log-word budget `(C_w, c_w)` is unconditionally
    exceeded even by storing the binary header `Nat.log2 (bitLen k)` for all sufficiently
    large `k` (giving an $\Omega(u / \log u)$ words/node impossibility lower bound). -/
theorem strictLCOIN_fails_linearU_expBitLen (C_w c_w A B n : Nat) (u bitLen : Nat → Nat)
    (hu : ∀ k, u k ≤ A * k + B) (hb : ∀ k, 2 ^ k ≤ bitLen k) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ¬ StrictLCOIN_HeaderCapable C_w c_w n (u k) (bitLen k) := by
  let M := 2 + n + B + A
  let linA := C_w * c_w
  let linB := C_w * c_w * (Nat.log2 M + 3)
  rcases pow2_eventually_beats_linear linA linB with ⟨Q0, hQ0⟩
  refine ⟨2 ^ max Q0 1, fun k hk hcap => ?_⟩
  have hk_pos : 0 < k := by
    have hp := Nat.two_pow_pos (max Q0 1)
    omega
  have hq_ge : Q0 ≤ Nat.log2 k := by
    have hpow_ge : 2 ^ Q0 ≤ 2 ^ max Q0 1 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _)
    exact pow2_le_implies_le_log2_local (Nat.le_trans hpow_ge hk)
  have hk_ge_powq : 2 ^ Nat.log2 k ≤ k := pow2_log2_le hk_pos
  have hk_lt_powq1 : k < 2 ^ (Nat.log2 k + 1) := le_pow2_log2_succ hk_pos
  have hM_pos : 0 < M := by simp only [M]; omega
  have hlogM : M < 2 ^ (Nat.log2 M + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hubound : 2 + n + u k < 2 ^ (Nat.log2 M + 2 + Nat.log2 k) := by
    have huk : u k ≤ A * k + B := hu k
    have h1 : 2 + n + B ≤ (2 + n + B) * k := Nat.le_mul_of_pos_right _ hk_pos
    have h2 : 2 + n + u k ≤ M * k := by
      simp only [M]
      rw [Nat.add_mul]
      omega
    have h3 : M * k < 2 ^ (Nat.log2 M + 1) * 2 ^ (Nat.log2 k + 1) := by
      have hm_le : M * k < 2 ^ (Nat.log2 M + 1) * k :=
        Nat.mul_lt_mul_of_pos_right hlogM hk_pos
      have hk_le : 2 ^ (Nat.log2 M + 1) * k < 2 ^ (Nat.log2 M + 1) * 2 ^ (Nat.log2 k + 1) :=
        Nat.mul_lt_mul_of_pos_left hk_lt_powq1 (Nat.two_pow_pos _)
      exact Nat.lt_trans hm_le hk_le
    have hpow : 2 ^ (Nat.log2 M + 1) * 2 ^ (Nat.log2 k + 1) =
        2 ^ (Nat.log2 M + 2 + Nat.log2 k) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hlog_u : Nat.log2 (2 + n + u k) ≤ Nat.log2 M + 2 + Nat.log2 k :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr hubound)
  have hbudget : C_w * logWordWidth c_w n (u k) ≤ linA * Nat.log2 k + linB := by
    unfold logWordWidth
    have hstep1 : Nat.log2 (2 + n + u k) + 1 ≤ Nat.log2 k + (Nat.log2 M + 3) := by omega
    have hstep2 : c_w * (Nat.log2 (2 + n + u k) + 1) ≤ c_w * (Nat.log2 k + (Nat.log2 M + 3)) :=
      Nat.mul_le_mul_left c_w hstep1
    have hstep3 : C_w * (c_w * (Nat.log2 (2 + n + u k) + 1)) ≤
        C_w * (c_w * (Nat.log2 k + (Nat.log2 M + 3))) :=
      Nat.mul_le_mul_left C_w hstep2
    have heq : C_w * (c_w * (Nat.log2 k + (Nat.log2 M + 3))) = linA * Nat.log2 k + linB := by
      simp only [linA, linB]
      rw [Nat.mul_add, Nat.mul_add]
      ac_rfl
    omega
  have hbeat : linA * Nat.log2 k + linB < 2 ^ Nat.log2 k := hQ0 (Nat.log2 k) hq_ge
  have hlog_b : k ≤ Nat.log2 (bitLen k) := pow2_le_implies_le_log2_local (hb k)
  unfold StrictLCOIN_HeaderCapable at hcap
  omega

/-- Inline corollary for Track 3 `HYB(fml=∞)` exponential `slot` (`max_slot = 2^{k+1}+k+3`):
    no constant `StrictLCOIN` log-word budget can even store the uncompressed integer slot! -/
theorem strictLCOIN_inline_fails_linearU_expSlot (C_w c_w A B n : Nat) (u slot : Nat → Nat)
    (hu : ∀ k, u k ≤ A * k + B) (hs : ∀ k, 2 ^ k ≤ slot k) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ¬ StrictLCOIN_InlineCapable C_w c_w n (u k) (slot k) := by
  rcases strictLCOIN_fails_linearU_expBitLen C_w c_w A B n u slot hu hs with ⟨K, hK⟩
  refine ⟨K, fun k hk hinline => ?_⟩
  exact hK k hk (strictLCOIN_inline_implies_header C_w c_w n (u k) (slot k) hinline)

/-- **Track 1 + Track 4 Joint Polarized Cold-Trie Entropy & Capacity Theorem (`[机证]`):**
    Bottom-up contraction `contractPol et` preserves non-empty evaluation semantics (`Track 1`),
    never increases leaf count or branch rank (`Track 1`), obeys the universal skeleton entropy
    ceiling `H_skel ≤ 2 * branchRank ≤ 2^{g+1}`, AND whenever `contractPol et` has bilateral
    grafting depth `g` and trie depth `≤ D`, satisfies the Sauer–Shelah cold capacity ceiling
    `leafCount ≤ binomSum D (2 ^ g)`. -/
theorem polarized_contracted_cold_joint_bound (et : EvalPatTrie) {g D : Nat}
    (hb : BilateralDepth (contractPol et).toPatTrie g)
    (hd : (contractPol et).toPatTrie.trieDepth ≤ D) :
    (∀ input res, evalPatTrie et input = some res → evalPatTrie (contractPol et) input = some res) ∧
    (contractPol et).toPatTrie.leafCount ≤ et.toPatTrie.leafCount ∧
    (contractPol et).toPatTrie.branchRank ≤ et.toPatTrie.branchRank ∧
    skelEntropyPow (contractPol et).toPatTrie ≤
      2 * (contractPol et).toPatTrie.branchRank * 2 ^ (contractPol et).toPatTrie.trieDepth ∧
    skelEntropyPow (contractPol et).toPatTrie ≤
      2 ^ (g + 1) * 2 ^ (contractPol et).toPatTrie.trieDepth ∧
    2 ^ (contractPol et).toPatTrie.branchRank ≤ (contractPol et).toPatTrie.leafCount ∧
    (contractPol et).toPatTrie.leafCount ≤ binomSum D (2 ^ g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalPatTrie_contractPol_preserves et
  · exact contractPol_leafCount_le et
  · exact contractPol_branchRank_le et
  · exact theorem_skelEntropy_le_two_branchRank (contractPol et).toPatTrie
  · exact theorem_skelEntropy_bilateral_ceiling hb
  · exact (cold_trie_binom_ceiling hb hd).1
  · exact (cold_trie_binom_ceiling hb hd).2

end Addendum2Synthesis
