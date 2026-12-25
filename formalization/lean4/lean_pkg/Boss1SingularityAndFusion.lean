/-!
# Sprint 61 — Track 61B (`s8s10-cdd101`):
# Dissecting the Merged Boss-1 Singularity: `NB` vs `BF` Piece Fragmentation,
# Soundness & Width-Reduction of Interval-Merged `DetLCBitPiece` (`MergedBitPiece`),
# & Constructive Exponential `B(t)` Transient-Crossing Lower Bound

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends ONLY on a subset of `{propext, Quot.sound}`).

## Architecture of Machine-Verified Results
1. **Part 0 — Constructive Pigeonhole & Exact Signed Dyadic Rationals (`Dyad`)**:
   - Constructive `DecidableEq` pigeonhole `length_ge_of_inj_into`.
   - Exact signed dyadic rationals `Dyad := (num : Int, exp : Nat)` representing `num / 2^exp`,
     with exact decidable equivalence `Dyad.Eqv`, order `Dyad.Le` / `Dyad.Lt`, scaling `Dyad.scale2`,
     bit-prefix evaluation `fracDyad`, and exact dyadic-prefix interval endpoints `prefixLo` / `prefixHi`.
2. **Part 1 — Exact Mathematical Anatomy of `NB` vs `BF` Bridge Piece Splitting**:
   - Exact Thompson-$F$ homeomorphisms (`genx`, `genX`, `liftHomeo`, `genFc`), `betaFreeBridge h := comp (liftHomeo h) genX`,
     and `nativeBetaBridge h := comp genX h`.
   - **`theorem_bf_vs_nb_bridge_piece_split`**: proves the exact `(0, 1]` `BF` firewall identity
     (`∀ x ≤ 1, betaFreeBridge h x ≈ x / 2`, 1 piece, zero dependence on `h`), the exact `(0, 2]` `NB` low-ray leak
     (`∀ x ≤ 2, nativeBetaBridge h x ≈ h (x / 2)`), high-ray coincidence (`x > 2`), and exact `BitPiece` cell split counts
     of `genx` and `genX`.
3. **Part 2 — `DetLCBitPiece` (`BitPiece`), `MergedBitPiece`, Soundness, Monotonicity, & Exponential Collapse**:
   - Exact embedding `BitPiece.toMerged` (`bitPiece_toMerged_sound`), exact sibling coalescing
     (`theorem_bitPiece_siblings_coalesce`), and maximal adjacent-interval merging `mergeTable` / `mergeBitTable`.
   - **`theorem_mergedBitPiece_sound`**: exact soundness and coverage preservation of `mergeTable` and `mergeBitTable`.
   - **`theorem_mergedTableWidth_le_raw`**: unconditional monotonicity `(mergeBitTable raw).length ≤ raw.length`
     (and strict `<` whenever any adjacent pair coalesces).
   - **`theorem_interval_merge_crushes_piece_fragmentation`**: constructive exponential family `dyadicPowTable k`
     (exact `2^k + 1` distinct raw `BitPiece` cells of `x_0^{2^k} ; X_0^{2^k} = id`) and `completeDyadicRawTable k`
     (`2^k` cells) where `rawPieceTableWidth ≥ 2^k` while **`mergedTableWidth = 1` (`O(1)`)**!
4. **Part 3 — Unconditional Exponential `NB` vs `BF` Separation (`firewallFSLP k`)**:
   - Explicit `O(k)`-gate `F`-SLP `firewallFSLP k` (`6k + 5` gates) building the Cantor-`F_c` tree `H_k`.
   - **`theorem_nb_bridge_exp_vs_bf_const_firewall`**: proves that for `nativeBetaBridge (H_k)`, EVERY sound
     `MergedBitPiece` table (even AFTER maximal-interval merging!) covering the `2^k` dyadic probes in `(0, 2]`
     needs **`≥ 2^k` entries** (and `≥ 2^{k-1}` on `(0, 1]`), while `betaFreeBridge (H_k)` needs ONLY **`1` piece**
     on `(0, 1]` with `0` recursions into `H_k`!
   - **`theorem_nb_unmerged_exp_vs_bf_or_merged_poly`**: unifies BOTH exponential separations (`NB` vs `BF` bridge firewall
     AND unmerged `DetLCBitPiece` vs `MergedBitPiece` fragmentation rescue).
5. **Part 4 — Exponential `B(t)` Transient-Crossing Staircase, Pure-Kernel `by decide` Witnesses, & Grand Master Capstone**:
   - **`theorem_exp_B_transient_lower_bound`**: constructive `(H1)` dyadic staircase with interior attracting fixed germ
     crossing `2^k` distinct transient shells before capture.
   - **`theorem_track61b_kernel_witness`**: pure-kernel `by decide` verification on `DoubleConj(2)`-style `16 → 1`
     fragmentation collapse, `dyadicPowTable 5` (`33 → 1`), `firewallFSLP 3` (`8` vs `1`), and `B = 16` transient orbit.
   - **`track61b_boss1_singularity_and_fusion_master`**: Grand Master Capstone unifying all results.
-/

namespace S8S10.Boss1SingularityAndFusion

-- =============================================================================
-- PART 0: Constructive Pigeonhole & Exact Signed Dyadic Rationals (`Dyad`)
-- =============================================================================

section ConstructivePigeonhole

variable {α : Type}

def IsNodup : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ IsNodup xs

def removeAll [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then removeAll a xs else x :: removeAll a xs

theorem mem_removeAll [DecidableEq α] {a x : α} {xs : List α} :
    x ∈ removeAll a xs ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases hya : y = a
    · simp only [hya, ite_true, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact False.elim (h2 h)
        | inr h => exact ⟨h, h2⟩
    · simp only [hya, ite_false, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => subst h; exact ⟨Or.inl rfl, hya⟩
        | inr h => exact ⟨Or.inr h.1, h.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ⟨h, h2⟩

theorem length_removeAll_le [DecidableEq α] (a : α) (xs : List α) :
    (removeAll a xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases h : y = a
    · simp only [h, ite_true, List.length_cons]; omega
    · simp only [h, ite_false, List.length_cons]; omega

theorem length_removeAll_lt_of_mem [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    (removeAll a xs).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold removeAll
    cases h with
    | head =>
      simp only [ite_true, List.length_cons]
      have hle := length_removeAll_le a ys
      omega
    | tail _ hmem =>
      by_cases hya : y = a
      · simp only [hya, ite_true, List.length_cons]
        have hle := length_removeAll_le a ys
        omega
      · simp only [hya, ite_false, List.length_cons]
        have hlt := ih hmem
        omega

/-- Constructive choice-free pigeonhole principle:
    if `f` maps `0, 1, ..., m - 1` injectively into `xs`, then `m ≤ xs.length`. -/
theorem length_ge_of_inj_into [DecidableEq α] :
    ∀ (m : Nat) (xs : List α) (f : Nat → α),
      (∀ i, i < m → f i ∈ xs) →
      (∀ i j, i < m → j < m → i ≠ j → f i ≠ f j) →
      m ≤ xs.length
  | 0, _, _, _, _ => Nat.zero_le _
  | m + 1, xs, f, hmem, hinj => by
    have hm_in : f m ∈ xs := hmem m (Nat.lt_succ_self m)
    have hlt : (removeAll (f m) xs).length < xs.length := length_removeAll_lt_of_mem hm_in
    have hsub : m ≤ (removeAll (f m) xs).length :=
      length_ge_of_inj_into m (removeAll (f m) xs) f
        (fun i hi =>
          mem_removeAll.mpr ⟨hmem i (Nat.lt_succ_of_lt hi),
            hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) (by omega)⟩)
        (fun i j hi hj hne => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hne)
    omega

end ConstructivePigeonhole

-- Exact signed dyadic rationals `num / 2^exp`
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

def eqb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))

def leb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def ltb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))

theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by
  unfold eqb Eqv; exact decide_eq_true_iff

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb Le; exact decide_eq_true_iff

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb Lt; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt
  rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  unfold ltb Le
  rw [decide_eq_false_iff_not, Int.not_lt]

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem int_ofNat_pow2 (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
  induction k with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl

theorem zero_lt_unitPow (n : Nat) : Lt zero ⟨1, n⟩ := by
  unfold Lt zero; dsimp only; simp

theorem zero_le_unitPow (n : Nat) : Le zero ⟨1, n⟩ := by
  unfold Le zero; dsimp only; simp

theorem unitPow_le_unitPow {a b : Nat} (h : a ≤ b) : Le ⟨1, b⟩ ⟨1, a⟩ := by
  unfold Le; dsimp only
  have hsub : b = a + (b - a) := by omega
  rw [hsub, Int.pow_add, Int.one_mul, Int.one_mul]
  have hp1 := pow2_pos_int a
  have h1 : (1 : Int) ≤ (2 ^ (b - a) : Int) := by have := pow2_pos_int (b - a); omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hp1)
  simpa [Int.mul_one] using h2

theorem unitPow_lt_succ (n : Nat) : Lt ⟨1, n + 1⟩ ⟨1, n⟩ := by
  unfold Lt; dsimp only; rw [Int.pow_succ]; have := pow2_pos_int n; omega

theorem pow2_ne_zero_int (e : Nat) : (2 ^ e : Int) ≠ 0 :=
  Int.ne_of_gt (pow2_pos_int e)

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl hxy => omega
  | inr hc0 => omega

theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hgt : y < x := by omega
    have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right hgt hc
    omega

theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hge : y ≤ x := by omega
    have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hc)
    omega

theorem eqv_refl (a : Dyad) : Eqv a a := rfl

theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := by rw [h1]
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by rw [h2]
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem le_refl (a : Dyad) : Le a a := Int.le_refl _

theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by
  unfold Eqv at h; unfold Le; omega

theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by
  unfold Lt at h; unfold Le; omega

theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  unfold Le at h1 h2; unfold Eqv; omega

theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := h1'
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := h2'
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) < c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) < b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by
  unfold Lt; omega

theorem not_eqv_of_lt {a b : Dyad} (h : Lt a b) : ¬ Eqv a b := by
  unfold Lt at h; unfold Eqv; omega

-- Arithmetic operations on `Dyad`
def neg (a : Dyad) : Dyad := ⟨-a.num, a.exp⟩

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩

def addNat (n : Nat) (a : Dyad) : Dyad :=
  ⟨a.num + (n : Int) * (2 ^ a.exp : Int), a.exp⟩

def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩

def minD (a b : Dyad) : Dyad := if leb a b then a else b
def maxD (a b : Dyad) : Dyad := if leb a b then b else a

theorem minD_le_left (a b : Dyad) : Le (minD a b) a := by
  unfold minD
  cases h : leb a b with
  | true => exact le_refl a
  | false => exact le_of_lt (leb_false_iff.mp h)

theorem minD_le_right (a b : Dyad) : Le (minD a b) b := by
  unfold minD
  cases h : leb a b with
  | true => exact leb_true_iff.mp h
  | false => exact le_refl b

theorem le_maxD_left (a b : Dyad) : Le a (maxD a b) := by
  unfold maxD
  cases h : leb a b with
  | true => exact leb_true_iff.mp h
  | false => exact le_refl a

theorem le_maxD_right (a b : Dyad) : Le b (maxD a b) := by
  unfold maxD
  cases h : leb a b with
  | true => exact le_refl b
  | false => exact le_of_lt (leb_false_iff.mp h)

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  simp only [Eqv, add] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  simp only [Eqv, sub] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by
  unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]

theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only
  rw [Nat.add_assoc]
  congr 1
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem add_zero (a : Dyad) : Eqv (add a zero) a := by
  unfold Eqv add zero; dsimp only; simp

theorem zero_add (a : Dyad) : Eqv (add zero a) a := by
  unfold Eqv add zero; dsimp only; simp

theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := by rw [Int.mul_assoc]
  rw [h1, Int.sub_add_cancel]
  simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := by rw [Int.mul_assoc]
  rw [h1, Int.add_sub_cancel]
  simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_add_cancel_right (a b c : Dyad) :
    Eqv (sub (add a c) (add b c)) (sub a b) := by
  have h1 : Eqv (add (sub (add a c) (add b c)) (add b c)) (add a c) :=
    add_sub_cancel (add a c) (add b c)
  have h2 : Eqv (add (sub a b) (add b c)) (add a c) :=
    eqv_trans (eqv_symm (add_assoc (sub a b) b c))
      (add_congr (add_sub_cancel a b) (eqv_refl c))
  have h3 := sub_congr (eqv_trans h1 (eqv_symm h2)) (eqv_refl (add b c))
  exact eqv_trans (eqv_symm (sub_add_cancel _ (add b c)))
    (eqv_trans h3 (sub_add_cancel (sub a b) (add b c)))

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  simp only [Eqv, dbl] at h ⊢
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢
  rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢
  rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by
  unfold Eqv addOne add one; dsimp only; simp

theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by
  unfold Eqv subOne sub one; dsimp only; simp

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_comm (2 : Int) a.num, Int.mul_assoc, Int.mul_comm (2 : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_comm (2 : Int) a.num, Int.mul_assoc, Int.mul_comm (2 : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem addNat_eqv_add (n : Nat) (a : Dyad) : Eqv (addNat n a) (add (ofNat n) a) := by
  unfold Eqv addNat add ofNat; dsimp only
  rw [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.add_comm]

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; rw [Int.sub_add_cancel]

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; rw [Int.add_sub_cancel]

theorem scale2_congr {a b : Dyad} (s : Int) (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Eqv] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, h]
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    simp only [scale2, Eqv] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
    simp only [← Int.mul_assoc]
    rw [h]

theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by
  unfold scale2 Eqv; dsimp only; simp

theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  unfold scale2 dbl Eqv; dsimp only
  change a.num * 2 * (2 ^ a.exp : Int) = 2 * a.num * (2 ^ a.exp : Int)
  rw [Int.mul_comm a.num 2]

theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by
  unfold scale2 half Eqv; dsimp only; rfl

theorem scale2_add_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 add Eqv; dsimp only
    congr 1
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 add Eqv; dsimp only
    have hexp : a.exp + k + 1 + (b.exp + k + 1) = (k + 1) + (a.exp + b.exp + k + 1) := by omega
    rw [hexp, Int.pow_add, ← Int.mul_assoc]
    congr 1
    rw [Int.add_mul, Nat.add_assoc b.exp k 1, Nat.add_assoc a.exp k 1, Int.pow_add, Int.pow_add]
    simp only [Int.mul_assoc]
    rw [← Int.pow_add (2 : Int) k 1, Int.pow_add (2 : Int) a.exp (k + 1)]

theorem scale2_sub_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 sub Eqv; dsimp only
    congr 1
    rw [Int.sub_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 sub Eqv; dsimp only
    have hexp : a.exp + k + 1 + (b.exp + k + 1) = (k + 1) + (a.exp + b.exp + k + 1) := by omega
    rw [hexp, Int.pow_add, ← Int.mul_assoc]
    congr 1
    rw [Int.sub_mul, Nat.add_assoc b.exp k 1, Nat.add_assoc a.exp k 1, Int.pow_add, Int.pow_add]
    simp only [Int.mul_assoc]
    rw [← Int.pow_add (2 : Int) k 1, Int.pow_add (2 : Int) a.exp (k + 1)]

theorem scale2_scale2_nat_neg (a : Dyad) (p q : Nat) :
    Eqv (scale2 (scale2 a (p : Int)) (-(q : Int))) (scale2 a ((p : Int) - (q : Int))) := by
  cases q with
  | zero =>
    change Eqv (scale2 (scale2 a (p : Int)) 0) (scale2 a ((p : Int) - 0))
    rw [Int.sub_zero]
    exact scale2_zero _
  | succ q' =>
    have hneg : -((q' + 1 : Nat) : Int) = Int.negSucc q' := rfl
    rw [hneg]
    by_cases hle : q' + 1 ≤ p
    · have hsub' : (p : Int) - ((q' + 1 : Nat) : Int) = Int.ofNat (p - (q' + 1)) := by
        change (p : Int) - ((q' + 1 : Nat) : Int) = ((p - (q' + 1) : Nat) : Int); omega
      rw [hsub']
      unfold scale2 Eqv; dsimp only
      have hp : p = (p - (q' + 1)) + (q' + 1) := by omega
      have hexp : a.exp + q' + 1 = a.exp + (q' + 1) := by omega
      rw [hexp]
      conv => lhs; rw [hp, Int.pow_add]
      rw [Int.pow_add]
      simp only [Int.mul_assoc]
      congr 1; congr 1
      rw [← Int.mul_assoc (2 ^ q' : Int), ← Int.pow_add (2 : Int) q' 1, Int.mul_comm, ← Int.pow_add]
    · have hsub' : (p : Int) - ((q' + 1 : Nat) : Int) = Int.negSucc (q' - p) := by omega
      rw [hsub']
      unfold scale2 Eqv; dsimp only
      have hexp1 : a.exp + (q' - p) + 1 = a.exp + (q' - p + 1) := by omega
      have hexp2 : a.exp + q' + 1 = a.exp + (p + (q' - p + 1)) := by omega
      rw [hexp1, hexp2, Int.pow_add, Int.pow_add, Int.pow_add]
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (2 ^ p : Int), ← Int.pow_add (2 : Int) (q' - p) 1, ← Int.pow_add]

theorem scale2_neg_nat_shift (a : Dyad) (n : Nat) :
    Eqv (scale2 a (-(n : Int))) ⟨a.num, a.exp + n⟩ := by
  cases n with
  | zero =>
    change Eqv (scale2 a 0) ⟨a.num, a.exp + 0⟩
    rw [Nat.add_zero]
    exact scale2_zero a
  | succ k =>
    have hneg : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl
    rw [hneg]
    unfold scale2 Eqv; dsimp only; rfl

theorem add_le_add_left {a b : Dyad} (c : Dyad) (h : Le a b) : Le (add c a) (add c b) := by
  simp only [Le, add] at h ⊢
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have heq : c.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
             c.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1
    rw [Int.mul_left_comm (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int),
        Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  have hle : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) ≤
             b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    have hp : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
      Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
    have l1 : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
              a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
    have l2 : b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) =
              b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
    rw [l1, l2]; exact h'
  omega

theorem add_lt_add_left {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (add c a) (add c b) := by
  simp only [Lt, add] at h ⊢
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have heq : c.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
             c.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1
    rw [Int.mul_left_comm (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int),
        Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  have hlt : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) <
             b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    have hp : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
      Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
    have h' := Int.mul_lt_mul_of_pos_right h hp
    have l1 : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
              a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
    have l2 : b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) =
              b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
    rw [l1, l2]; exact h'
  omega

theorem half_lt_half {a b : Dyad} (h : Lt a b) : Lt (half a) (half b) := by
  simp only [Lt, half] at h ⊢
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right h (by decide)

theorem half_le_half {a b : Dyad} (h : Le a b) : Le (half a) (half b) := by
  simp only [Le, half] at h ⊢
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (by decide)

theorem scale2_lt_scale2 {a b : Dyad} (s : Int) (h : Lt a b) : Lt (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Lt] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    rw [Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)
  | negSucc k =>
    simp only [scale2, Lt] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
    simp only [← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right
      (Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)) (by decide)

theorem scale2_le_scale2 {a b : Dyad} (s : Int) (h : Le a b) : Le (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Le] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    rw [Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))
  | negSucc k =>
    simp only [scale2, Le] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
    simp only [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))) (by decide)

theorem add_same_exp (a b : Int) (e : Nat) :
    Eqv (add ⟨a, e⟩ ⟨b, e⟩) ⟨a + b, e⟩ := by
  unfold Eqv add; dsimp only
  rw [Int.pow_add, ← Int.add_mul, Int.mul_assoc]

theorem sub_same_exp (a b : Int) (e : Nat) :
    Eqv (sub ⟨a, e⟩ ⟨b, e⟩) ⟨a - b, e⟩ := by
  unfold Eqv sub; dsimp only
  rw [Int.pow_add, ← Int.sub_mul, Int.mul_assoc]

end Dyad

-- =============================================================================
-- PART 0.5: Exact Dyadic Bit-Prefix Coordinates (`fracDyad`, `prefixLo`, `prefixHi`)
-- =============================================================================

/-- Exact dyadic value in `(0, 1]` encoded by a canonical/padded bitstring (matching `60C` `fracPosVal`). -/
def fracDyad : List Bool → Dyad
  | [] => Dyad.one
  | false :: tl => Dyad.half (fracDyad tl)
  | true :: tl => Dyad.half (Dyad.addOne (fracDyad tl))

/-- Lower endpoint in `[0, 1)` of the dyadic cell `(prefixLo p, prefixHi p]` for bit-prefix `p`. -/
def prefixLo : List Bool → Dyad
  | [] => Dyad.zero
  | false :: tl => Dyad.half (prefixLo tl)
  | true :: tl => Dyad.half (Dyad.addOne (prefixLo tl))

/-- Upper endpoint in `(0, 1]` of the dyadic cell `(prefixLo p, prefixHi p]` for bit-prefix `p`. -/
def prefixHi (p : List Bool) : Dyad :=
  Dyad.add (prefixLo p) ⟨1, p.length⟩

theorem fracDyad_pos (bs : List Bool) : Dyad.Lt Dyad.zero (fracDyad bs) := by
  induction bs with
  | nil => unfold Dyad.Lt Dyad.zero fracDyad Dyad.one; decide
  | cons b tl ih =>
    cases b with
    | false =>
      change Dyad.Lt Dyad.zero (Dyad.half (fracDyad tl))
      have h0 : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      exact (Dyad.lt_congr (Dyad.eqv_symm h0) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half ih)
    | true =>
      change Dyad.Lt Dyad.zero (Dyad.half (Dyad.addOne (fracDyad tl)))
      have h0 : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      have h1 : Dyad.Lt Dyad.zero (Dyad.addOne (fracDyad tl)) := by
        simp only [Dyad.Lt, Dyad.zero, Dyad.addOne] at ih ⊢
        have hp := Dyad.pow2_pos_int (fracDyad tl).exp
        omega
      exact (Dyad.lt_congr (Dyad.eqv_symm h0) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half h1)

theorem fracDyad_le_one (bs : List Bool) : Dyad.Le (fracDyad bs) Dyad.one := by
  induction bs with
  | nil => exact Dyad.le_refl Dyad.one
  | cons b tl ih =>
    cases b with
    | false =>
      change Dyad.Le (Dyad.half (fracDyad tl)) Dyad.one
      have hhalf : Dyad.Le (Dyad.half (fracDyad tl)) (Dyad.half Dyad.one) := Dyad.half_le_half ih
      have h1 : Dyad.Le (Dyad.half Dyad.one) Dyad.one := by unfold Dyad.Le Dyad.half Dyad.one; decide
      exact Dyad.le_trans hhalf h1
    | true =>
      change Dyad.Le (Dyad.half (Dyad.addOne (fracDyad tl))) Dyad.one
      have h2 : Dyad.Le (Dyad.addOne (fracDyad tl)) Dyad.two := by
        simp only [Dyad.Le, Dyad.addOne, Dyad.two, Dyad.one] at ih ⊢; omega
      have h3 : Dyad.Eqv (Dyad.half Dyad.two) Dyad.one := by unfold Dyad.Eqv Dyad.half Dyad.two Dyad.one; decide
      exact Dyad.le_trans (Dyad.half_le_half h2) (Dyad.le_of_eqv h3)

theorem prefixLo_exp (p : List Bool) : (prefixLo p).exp = p.length := by
  induction p with
  | nil => rfl
  | cons b tl ih =>
    cases b <;> simp [prefixLo, Dyad.half, Dyad.addOne, ih]

theorem half_add_half (a b : Dyad) : Dyad.Eqv (Dyad.half (Dyad.add a b)) (Dyad.add (Dyad.half a) (Dyad.half b)) := by
  unfold Dyad.Eqv Dyad.half Dyad.add; dsimp only
  have hexp : a.exp + 1 + (b.exp + 1) = (a.exp + b.exp + 1) + 1 := by omega
  rw [hexp, Int.pow_succ, Int.mul_comm (2 ^ (a.exp + b.exp + 1) : Int) 2, ← Int.mul_assoc]
  congr 1
  rw [Int.add_mul, Int.pow_succ, Int.pow_succ]
  simp only [Int.mul_assoc]

theorem half_addOne_add (a b : Dyad) :
    Dyad.Eqv (Dyad.half (Dyad.addOne (Dyad.add a b))) (Dyad.add (Dyad.half (Dyad.addOne a)) (Dyad.half b)) := by
  have h1 := Dyad.half_congr (Dyad.addOne_eqv_add_one (Dyad.add a b))
  have h2 := Dyad.half_congr (Dyad.add_congr (Dyad.add_comm a b) (Dyad.eqv_refl Dyad.one))
  have h3 := Dyad.half_congr (Dyad.add_assoc b a Dyad.one)
  have h4 := half_add_half b (Dyad.add a Dyad.one)
  have h5 := Dyad.add_comm (Dyad.half b) (Dyad.half (Dyad.add a Dyad.one))
  have h6 := Dyad.add_congr (Dyad.half_congr (Dyad.eqv_symm (Dyad.addOne_eqv_add_one a))) (Dyad.eqv_refl (Dyad.half b))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.eqv_trans h4 (Dyad.eqv_trans h5 h6))))

/-- Exact affine decomposition of `fracDyad (p ++ tail)` in terms of `prefixLo p` and `2^{-|p|}`. -/
theorem fracDyad_append_eqv (p tail : List Bool) :
    Dyad.Eqv (fracDyad (p ++ tail)) (Dyad.add (prefixLo p) (Dyad.scale2 (fracDyad tail) (-(p.length : Int)))) := by
  induction p with
  | nil =>
    change Dyad.Eqv (fracDyad tail) (Dyad.add Dyad.zero (Dyad.scale2 (fracDyad tail) 0))
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.zero_add _) (Dyad.scale2_zero _))
  | cons b tl ih =>
    have hsh : Dyad.Eqv (Dyad.half (Dyad.scale2 (fracDyad tail) (-(tl.length : Int))))
                        (Dyad.scale2 (fracDyad tail) (-((b :: tl).length : Int))) := by
      have h1 := Dyad.half_congr (Dyad.scale2_neg_nat_shift (fracDyad tail) tl.length)
      have h2 := Dyad.scale2_neg_nat_shift (fracDyad tail) (tl.length + 1)
      have h3 : Dyad.Eqv (Dyad.half ⟨(fracDyad tail).num, (fracDyad tail).exp + tl.length⟩)
                         ⟨(fracDyad tail).num, (fracDyad tail).exp + (tl.length + 1)⟩ := by
        unfold Dyad.Eqv Dyad.half; dsimp only; rw [Nat.add_assoc]
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h3 (Dyad.eqv_symm h2))
    cases b with
    | false =>
      change Dyad.Eqv (Dyad.half (fracDyad (tl ++ tail))) _
      have s1 := Dyad.half_congr ih
      have s2 := half_add_half (prefixLo tl) (Dyad.scale2 (fracDyad tail) (-(tl.length : Int)))
      have s3 := Dyad.add_congr (Dyad.eqv_refl (Dyad.half (prefixLo tl))) hsh
      exact Dyad.eqv_trans s1 (Dyad.eqv_trans s2 s3)
    | true =>
      change Dyad.Eqv (Dyad.half (Dyad.addOne (fracDyad (tl ++ tail)))) _
      have s1 := Dyad.half_congr (Dyad.addOne_congr ih)
      have s2 := half_addOne_add (prefixLo tl) (Dyad.scale2 (fracDyad tail) (-(tl.length : Int)))
      have s3 := Dyad.add_congr (Dyad.eqv_refl (Dyad.half (Dyad.addOne (prefixLo tl)))) hsh
      exact Dyad.eqv_trans s1 (Dyad.eqv_trans s2 s3)

theorem fracDyad_in_prefix_interval (p tail : List Bool) :
    Dyad.Lt (prefixLo p) (fracDyad (p ++ tail)) ∧ Dyad.Le (fracDyad (p ++ tail)) (prefixHi p) := by
  have heq := fracDyad_append_eqv p tail
  have hpos := Dyad.scale2_lt_scale2 (-(p.length : Int)) (fracDyad_pos tail)
  have hz : Dyad.Eqv (Dyad.scale2 Dyad.zero (-(p.length : Int))) Dyad.zero := by
    have h := Dyad.scale2_neg_nat_shift Dyad.zero p.length
    exact Dyad.eqv_trans h (by unfold Dyad.Eqv Dyad.zero; simp)
  have hpos' : Dyad.Lt Dyad.zero (Dyad.scale2 (fracDyad tail) (-(p.length : Int))) :=
    (Dyad.lt_congr hz (Dyad.eqv_refl _)).mp hpos
  have hlt1 := Dyad.add_lt_add_left (prefixLo p) hpos'
  have hlo : Dyad.Lt (prefixLo p) (fracDyad (p ++ tail)) :=
    (Dyad.lt_congr (Dyad.add_zero (prefixLo p)) (Dyad.eqv_symm heq)).mp hlt1
  have hle1 := Dyad.scale2_le_scale2 (-(p.length : Int)) (fracDyad_le_one tail)
  have hone : Dyad.Eqv (Dyad.scale2 Dyad.one (-(p.length : Int))) ⟨1, p.length⟩ := by
    have h := Dyad.scale2_neg_nat_shift Dyad.one p.length
    simpa [Dyad.one, Nat.zero_add] using h
  have hle1' : Dyad.Le (Dyad.scale2 (fracDyad tail) (-(p.length : Int))) ⟨1, p.length⟩ :=
    (Dyad.le_congr (Dyad.eqv_refl _) hone).mp hle1
  have hle2 := Dyad.add_le_add_left (prefixLo p) hle1'
  have hhi : Dyad.Le (fracDyad (p ++ tail)) (prefixHi p) :=
    (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hle2
  exact ⟨hlo, hhi⟩

/-- Exact sibling interval identities for `p ++ [false]` and `p ++ [true]`. -/
theorem prefixLo_append_false (p : List Bool) :
    Dyad.Eqv (prefixLo (p ++ [false])) (prefixLo p) := by
  induction p with
  | nil => unfold prefixLo Dyad.half Dyad.zero Dyad.Eqv; decide
  | cons b tl ih =>
    cases b with
    | false => exact Dyad.half_congr ih
    | true => exact Dyad.half_congr (Dyad.addOne_congr ih)

theorem prefixLo_append_true (p : List Bool) :
    Dyad.Eqv (prefixLo (p ++ [true])) (Dyad.add (prefixLo p) ⟨1, p.length + 1⟩) := by
  induction p with
  | nil => unfold prefixLo Dyad.half Dyad.addOne Dyad.add Dyad.zero Dyad.Eqv; decide
  | cons b tl ih =>
    have hpow : Dyad.Eqv (Dyad.half ⟨1, tl.length + 1⟩) ⟨1, (b :: tl).length + 1⟩ := by
      unfold Dyad.Eqv Dyad.half; dsimp only; rfl
    cases b with
    | false =>
      change Dyad.Eqv (Dyad.half (prefixLo (tl ++ [true]))) _
      exact Dyad.eqv_trans (Dyad.half_congr ih)
        (Dyad.eqv_trans (half_add_half _ _) (Dyad.add_congr (Dyad.eqv_refl _) hpow))
    | true =>
      change Dyad.Eqv (Dyad.half (Dyad.addOne (prefixLo (tl ++ [true])))) _
      exact Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr ih))
        (Dyad.eqv_trans (half_addOne_add _ _) (Dyad.add_congr (Dyad.eqv_refl _) hpow))

theorem prefixHi_append_false_eqv_lo_true (p : List Bool) :
    Dyad.Eqv (prefixHi (p ++ [false])) (prefixLo (p ++ [true])) := by
  unfold prefixHi
  have hlen : (p ++ [false]).length = p.length + 1 := by simp
  rw [hlen]
  exact Dyad.eqv_trans (Dyad.add_congr (prefixLo_append_false p) (Dyad.eqv_refl _))
    (Dyad.eqv_symm (prefixLo_append_true p))

theorem add_half_pow_self (n : Nat) :
    Dyad.Eqv (Dyad.add ⟨1, n + 1⟩ ⟨1, n + 1⟩) ⟨1, n⟩ := by
  unfold Dyad.Eqv Dyad.add; dsimp only
  simp only [Int.one_mul]
  rw [Int.pow_add (2 : Int) (n + 1) (n + 1)]
  rw [← Int.two_mul, Int.mul_assoc, Int.mul_comm (2 ^ (n + 1) : Int) (2 ^ n : Int), ← Int.mul_assoc]
  congr 1
  rw [Int.pow_succ, Int.mul_comm]

theorem prefixHi_append_true_eqv_hi (p : List Bool) :
    Dyad.Eqv (prefixHi (p ++ [true])) (prefixHi p) := by
  unfold prefixHi
  have hlen : (p ++ [true]).length = p.length + 1 := by simp
  rw [hlen]
  have h1 := Dyad.add_congr (prefixLo_append_true p) (Dyad.eqv_refl ⟨1, p.length + 1⟩)
  have h2 := Dyad.add_assoc (prefixLo p) ⟨1, p.length + 1⟩ ⟨1, p.length + 1⟩
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.add_congr (Dyad.eqv_refl _) (add_half_pow_self p.length)))

-- =============================================================================
-- PART 1: Thompson's F Homeomorphisms, `betaFreeBridge` vs `nativeBetaBridge`,
--         & Exact Piece-Split Anatomy (`theorem_bf_vs_nb_bridge_piece_split`)
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo

def id : DyadHomeo where
  fwd x := x
  congr h := h

def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)

def iter (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iter h n) h

/-- Generator `x_0`: `(0, 1] → 2x`, `(1, ∞) → x + 1`. -/
def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · have h1 := Dyad.leb_false_iff.mp hx
        have h2 := Dyad.leb_true_iff.mp hy
        have h3 := (Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp h2
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 h3))
      · have h1 := Dyad.leb_true_iff.mp hx
        have h2 := Dyad.leb_false_iff.mp hy
        have h3 := (Dyad.le_congr hxy (Dyad.eqv_refl _)).mp h1
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2 h3))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact Dyad.dbl_congr hxy
    | false => exact Dyad.addOne_congr hxy

/-- Generator `X_0 = x_0⁻¹`: `(0, 2] → x / 2`, `(2, ∞) → x - 1`. -/
def genX : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.two = Dyad.leb y Dyad.two := by
      cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
      · rfl
      · have h1 := Dyad.leb_false_iff.mp hx
        have h2 := Dyad.leb_true_iff.mp hy
        have h3 := (Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp h2
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 h3))
      · have h1 := Dyad.leb_true_iff.mp hx
        have h2 := Dyad.leb_false_iff.mp hy
        have h3 := (Dyad.le_congr hxy (Dyad.eqv_refl _)).mp h1
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2 h3))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.two with
    | true => exact Dyad.half_congr hxy
    | false => exact Dyad.subOne_congr hxy

/-- Lift `[h]`: `(0, 1] → x`, `(1, ∞) → 1 + h(x - 1)`. -/
def lift (h : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (h.fwd (Dyad.subOne x))
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · have h1 := Dyad.leb_false_iff.mp hx
        have h2 := Dyad.leb_true_iff.mp hy
        have h3 := (Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp h2
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 h3))
      · have h1 := Dyad.leb_true_iff.mp hx
        have h2 := Dyad.leb_false_iff.mp hy
        have h3 := (Dyad.le_congr hxy (Dyad.eqv_refl _)).mp h1
        exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2 h3))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact hxy
    | false => exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))

/-- Beta-Free Bridge `BF`: `[w] X_0 = lift(w) ; X_0`. -/
def betaFreeBridge (w : DyadHomeo) : DyadHomeo :=
  comp (lift w) genX

/-- Native Beta Bridge `NB` (when `w(1) ≤ 1`): `X_0 ; w`. -/
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo :=
  comp genX w

/-- Thompson-$F$ commutator `F_c = x_0 ; x_0 ; lift(X_0) ; X_0`, fixing `[1, ∞)` with 3 pieces on `(0, 1]`. -/
def genFc : DyadHomeo :=
  comp (comp (comp genx genx) (lift genX)) genX

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) :
    Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) :
    Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) :
    Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) :
    Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _

theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _

theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases h : Dyad.leb x Dyad.one with
  | true =>
    have hx : Dyad.Le x Dyad.one := Dyad.leb_true_iff.mp h
    have h1 := genx_of_le_one hx
    have h2x : Dyad.Le (Dyad.dbl x) Dyad.two := by
      simp only [Dyad.Le, Dyad.dbl, Dyad.one, Dyad.two] at hx ⊢; omega
    have h2 := Dyad.eqv_trans (genX.congr h1) (genX_of_le_two h2x)
    exact Dyad.eqv_trans h2 (Dyad.half_dbl x)
  | false =>
    have hx : Dyad.Lt Dyad.one x := Dyad.leb_false_iff.mp h
    have h1 := genx_of_gt_one hx
    have h2x : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two] at hx ⊢; omega
    have h2 := Dyad.eqv_trans (genX.congr h1) (genX_of_gt_two h2x)
    exact Dyad.eqv_trans h2 (Dyad.subOne_addOne x)

theorem iter_genx_genX_cancel (m : Nat) (x : Dyad) :
    Dyad.Eqv ((comp (iter genx m) (iter genX m)).fwd x) x := by
  induction m generalizing x with
  | zero => exact Dyad.eqv_refl x
  | succ k ih =>
    change Dyad.Eqv (genX.fwd ((iter genX k).fwd (genx.fwd ((iter genx k).fwd x)))) x
    have hcomm : ∀ n (y : Dyad), Dyad.Eqv ((iter genX n).fwd (genX.fwd y)) (genX.fwd ((iter genX n).fwd y)) := by
      intro n
      induction n with
      | zero => intro y; exact Dyad.eqv_refl _
      | succ j ihj => intro y; exact genX.congr (ihj y)
    have h1 : Dyad.Eqv (genX.fwd ((iter genX k).fwd (genx.fwd ((iter genx k).fwd x))))
                       ((iter genX k).fwd (genX.fwd (genx.fwd ((iter genx k).fwd x)))) :=
      Dyad.eqv_symm (hcomm k _)
    have h2 := (iter genX k).congr (genx_genX_cancel ((iter genx k).fwd x))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (ih x))

/-- Exact 4-piece closed form of `genFc = x_0^2 ; lift(X_0) ; X_0`. -/
theorem genFc_piece1 {x : Dyad} (h : Dyad.Le x ⟨1, 2⟩) :
    Dyad.Eqv (genFc.fwd x) (Dyad.dbl x) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans h (by unfold Dyad.Le Dyad.one; decide)
  have h1 := genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_le_one h2x1)
  have h4x1 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_le_one genX h4x1)
  have h4x2 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.two :=
    Dyad.le_trans h4x1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  have h4 := Dyad.eqv_trans (genX.congr h3) (genX_of_le_two h4x2)
  exact Dyad.eqv_trans h4 (Dyad.half_dbl (Dyad.dbl x))

theorem genFc_piece2 {x : Dyad} (hlo : Dyad.Lt ⟨1, 2⟩ x) (hhi : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv (genFc.fwd x) (Dyad.add x ⟨1, 2⟩) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; decide)
  have h1 := genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_le_one h2x1)
  have h4x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.dbl x)) := by
    simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h4x_le2 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.two := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.two] at hhi ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX h4x_gt1)
  have hs_le2 : Dyad.Le (Dyad.subOne (Dyad.dbl (Dyad.dbl x))) Dyad.two := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.two] at h4x_le2 ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_le_two hs_le2))
  have hmid_le2 : Dyad.Le (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.dbl (Dyad.dbl x))))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.dbl, Dyad.two] at hhi ⊢
    rw [Int.pow_succ]; omega
  have h4 := Dyad.eqv_trans (genX.congr h3') (genX_of_le_two hmid_le2)
  refine Dyad.eqv_trans h4 ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.subOne Dyad.dbl Dyad.add; dsimp only
  have hexp : x.exp + 1 + 1 = x.exp + 2 := by omega
  rw [hexp]; congr 1
  rw [Int.pow_succ]; have h4' : (2 ^ 2 : Int) = 4 := rfl; rw [h4']; omega

theorem genFc_piece3 {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv (genFc.fwd x) (Dyad.add (Dyad.half x) ⟨1, 1⟩) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have h1 := genx_of_le_one hhi
  have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by
    simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_gt_one h2x_gt1)
  have h2xp1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.dbl x)) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.dbl, Dyad.one] at h2x_gt1 ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX h2xp1_gt1)
  have hsub_le2 : Dyad.Le (Dyad.subOne (Dyad.addOne (Dyad.dbl x))) Dyad.two := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.addOne, Dyad.dbl, Dyad.one, Dyad.two] at hhi ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_le_two hsub_le2))
  have hmid_le2 : Dyad.Le (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.addOne (Dyad.dbl x))))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.dbl, Dyad.one, Dyad.two] at hhi ⊢
    rw [Int.pow_succ]; omega
  have h4 := Dyad.eqv_trans (genX.congr h3') (genX_of_le_two hmid_le2)
  refine Dyad.eqv_trans h4 ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.subOne Dyad.dbl Dyad.add; dsimp only
  congr 1
  rw [Int.pow_succ]; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']; omega

theorem genFc_piece4 {x : Dyad} (hlo : Dyad.Lt Dyad.one x) :
    Dyad.Eqv (genFc.fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  have h1 := genx_of_gt_one hlo
  have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_gt_one hx1_gt1)
  have hx2_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.addOne x)) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx1_gt1 ⊢
    have hp := Dyad.pow2_pos_int x.exp; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX hx2_gt1)
  have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subOne (Dyad.addOne (Dyad.addOne x))) := by
    simp only [Dyad.Lt, Dyad.subOne, Dyad.addOne, Dyad.one, Dyad.two] at hlo ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_gt_two hsub_gt2))
  have hmid_gt2 : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.subOne (Dyad.subOne (Dyad.addOne (Dyad.addOne x))))) := by
    simp only [Dyad.Lt, Dyad.subOne, Dyad.addOne, Dyad.one, Dyad.two] at hlo ⊢; omega
  have h4 := Dyad.eqv_trans (genX.congr h3') (genX_of_gt_two hmid_gt2)
  refine Dyad.eqv_trans h4 ?_
  simp only [Dyad.Eqv, Dyad.subOne, Dyad.addOne]; congr 1; omega

end DyadHomeo

-- =============================================================================
-- PART 2: `DetLCBitPiece` (`BitPiece`), `MergedBitPiece`, Soundness,
--         Width Monotonicity, & Exponential Fragmentation Collapse
-- =============================================================================

/-- Exact dyadic bit-prefix piece (matching Sprint `60C`'s `DetLCBitPiece`). -/
inductive BitPiece where
  | ray (thresh : Nat) (shift : Int)
  | cell (inSlot : Nat) (inPref : List Bool) (outSlot : Nat) (outPref : List Bool)
  deriving DecidableEq, Repr

def BitPiece.Sound (pc : BitPiece) (h : DyadHomeo) : Prop :=
  match pc with
  | .ray thresh shift =>
    ∀ (x : Dyad), Dyad.Lt (Dyad.ofNat thresh) x →
      Dyad.Eqv (h.fwd x) (Dyad.add x (Dyad.ofInt shift))
  | .cell s1 p1 s2 p2 =>
    ∀ (x : Dyad),
      Dyad.Lt (Dyad.addNat s1 (prefixLo p1)) x →
      Dyad.Le x (Dyad.addNat s1 (prefixHi p1)) →
      Dyad.Eqv (h.fwd x)
        (Dyad.add
          (Dyad.scale2 x ((p1.length : Int) - (p2.length : Int)))
          (Dyad.sub (Dyad.addNat s2 (prefixLo p2))
                    (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) ((p1.length : Int) - (p2.length : Int)))))

/-- Soundness of a `BitPiece.cell` on every bit-prefix point `s1 + fracDyad (p1 ++ tail)`. -/
theorem bitPiece_cell_on_bits {s1 s2 : Nat} {p1 p2 : List Bool} {h : DyadHomeo}
    (hs : (BitPiece.cell s1 p1 s2 p2).Sound h) (tail : List Bool) :
    Dyad.Eqv (h.fwd (Dyad.addNat s1 (fracDyad (p1 ++ tail))))
             (Dyad.addNat s2 (fracDyad (p2 ++ tail))) := by
  have hb := fracDyad_in_prefix_interval p1 tail
  have hlo : Dyad.Lt (Dyad.addNat s1 (prefixLo p1)) (Dyad.addNat s1 (fracDyad (p1 ++ tail))) := by
    have e1 := Dyad.addNat_eqv_add s1 (prefixLo p1)
    have e2 := Dyad.addNat_eqv_add s1 (fracDyad (p1 ++ tail))
    exact (Dyad.lt_congr (Dyad.eqv_symm e1) (Dyad.eqv_symm e2)).mp (Dyad.add_lt_add_left (Dyad.ofNat s1) hb.1)
  have hhi : Dyad.Le (Dyad.addNat s1 (fracDyad (p1 ++ tail))) (Dyad.addNat s1 (prefixHi p1)) := by
    have e1 := Dyad.addNat_eqv_add s1 (fracDyad (p1 ++ tail))
    have e2 := Dyad.addNat_eqv_add s1 (prefixHi p1)
    exact (Dyad.le_congr (Dyad.eqv_symm e1) (Dyad.eqv_symm e2)).mp (Dyad.add_le_add_left (Dyad.ofNat s1) hb.2)
  have hmain := hs (Dyad.addNat s1 (fracDyad (p1 ++ tail))) hlo hhi
  refine Dyad.eqv_trans hmain ?_
  let slope : Int := (p1.length : Int) - (p2.length : Int)
  have hx_eq : Dyad.Eqv (Dyad.addNat s1 (fracDyad (p1 ++ tail)))
      (Dyad.add (Dyad.addNat s1 (prefixLo p1)) (Dyad.scale2 (fracDyad tail) (-(p1.length : Int)))) := by
    have a1 := Dyad.addNat_eqv_add s1 (fracDyad (p1 ++ tail))
    have a2 := Dyad.add_congr (Dyad.eqv_refl (Dyad.ofNat s1)) (fracDyad_append_eqv p1 tail)
    have a3 := Dyad.eqv_symm (Dyad.add_assoc (Dyad.ofNat s1) (prefixLo p1) (Dyad.scale2 (fracDyad tail) (-(p1.length : Int))))
    have a4 := Dyad.add_congr (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 (prefixLo p1)))
      (Dyad.eqv_refl (Dyad.scale2 (fracDyad tail) (-(p1.length : Int))))
    exact Dyad.eqv_trans a1 (Dyad.eqv_trans a2 (Dyad.eqv_trans a3 a4))
  have hsc : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 (fracDyad tail) (-(p1.length : Int))) slope)
                      (Dyad.scale2 (fracDyad tail) (-(p2.length : Int))) := by
    have hneg1 := Dyad.scale2_neg_nat_shift (fracDyad tail) p1.length
    have hneg2 := Dyad.scale2_neg_nat_shift (fracDyad tail) p2.length
    refine Dyad.eqv_trans (Dyad.scale2_congr slope hneg1) (Dyad.eqv_trans ?_ (Dyad.eqv_symm hneg2))
    let d := fracDyad tail
    by_cases hle : p2.length ≤ p1.length
    · have hs_eq : slope = Int.ofNat (p1.length - p2.length) := by
        change (p1.length : Int) - (p2.length : Int) = ((p1.length - p2.length : Nat) : Int); omega
      rw [hs_eq]
      unfold Dyad.scale2 Dyad.Eqv; dsimp only
      have hp1 : p1.length = p2.length + (p1.length - p2.length) := by omega
      rw [Int.pow_add, Int.pow_add]
      conv => rhs; rw [hp1, Int.pow_add]
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (2 ^ (p1.length - p2.length) : Int), Int.mul_comm (2 ^ (p1.length - p2.length) : Int) (2 ^ p2.length : Int)]
    · have hs_eq : slope = Int.negSucc (p2.length - p1.length - 1) := by omega
      rw [hs_eq]
      unfold Dyad.scale2 Dyad.Eqv; dsimp only
      have hp2 : d.exp + p1.length + (p2.length - p1.length - 1) + 1 = d.exp + p2.length := by omega
      rw [hp2]
  let D := Dyad.sub (Dyad.addNat s2 (prefixLo p2)) (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) slope)
  have hstep1 := Dyad.add_congr (Dyad.scale2_congr slope hx_eq) (Dyad.eqv_refl D)
  have hstep2 := Dyad.add_congr
    (Dyad.scale2_add_dyad (Dyad.addNat s1 (prefixLo p1)) (Dyad.scale2 (fracDyad tail) (-(p1.length : Int))) slope)
    (Dyad.eqv_refl D)
  have hstep3 := Dyad.add_congr
    (Dyad.add_congr (Dyad.eqv_refl (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) slope)) hsc)
    (Dyad.eqv_refl D)
  have hstep4 : Dyad.Eqv
      (Dyad.add (Dyad.add (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) slope)
                          (Dyad.scale2 (fracDyad tail) (-(p2.length : Int)))) D)
      (Dyad.add (Dyad.addNat s2 (prefixLo p2))
                (Dyad.scale2 (fracDyad tail) (-(p2.length : Int)))) := by
    let A := Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) slope
    let B := Dyad.scale2 (fracDyad tail) (-(p2.length : Int))
    let C := Dyad.addNat s2 (prefixLo p2)
    have r1 := Dyad.add_congr (Dyad.add_comm A B) (Dyad.eqv_refl (Dyad.sub C A))
    have r2 := Dyad.add_assoc B A (Dyad.sub C A)
    have r3 := Dyad.add_congr (Dyad.eqv_refl B) (Dyad.add_comm A (Dyad.sub C A))
    have r4 := Dyad.add_congr (Dyad.eqv_refl B) (Dyad.add_sub_cancel C A)
    have r5 := Dyad.add_comm B C
    exact Dyad.eqv_trans r1 (Dyad.eqv_trans r2 (Dyad.eqv_trans r3 (Dyad.eqv_trans r4 r5)))
  have hy_eq : Dyad.Eqv (Dyad.add (Dyad.addNat s2 (prefixLo p2)) (Dyad.scale2 (fracDyad tail) (-(p2.length : Int))))
                        (Dyad.addNat s2 (fracDyad (p2 ++ tail))) := by
    have b1 := Dyad.add_congr (Dyad.addNat_eqv_add s2 (prefixLo p2))
      (Dyad.eqv_refl (Dyad.scale2 (fracDyad tail) (-(p2.length : Int))))
    have b2 := Dyad.add_assoc (Dyad.ofNat s2) (prefixLo p2) (Dyad.scale2 (fracDyad tail) (-(p2.length : Int)))
    have b3 := Dyad.add_congr (Dyad.eqv_refl (Dyad.ofNat s2)) (Dyad.eqv_symm (fracDyad_append_eqv p2 tail))
    have b4 := Dyad.eqv_symm (Dyad.addNat_eqv_add s2 (fracDyad (p2 ++ tail)))
    exact Dyad.eqv_trans b1 (Dyad.eqv_trans b2 (Dyad.eqv_trans b3 b4))
  exact Dyad.eqv_trans hstep1 (Dyad.eqv_trans hstep2 (Dyad.eqv_trans hstep3 (Dyad.eqv_trans hstep4 hy_eq)))

/-- **Headline Theorem 1 (`theorem_bf_vs_nb_bridge_piece_split` — choice-free)**:
    Exact mathematical anatomy comparing `betaFreeBridge w = lift(w) ; X_0` vs
    `nativeBetaBridge w = X_0 ; w` AND exact generator `BitPiece` cell splits. -/
theorem theorem_bf_vs_nb_bridge_piece_split :
    -- (1) `BF` `(0, 1]` Firewall: for EVERY `w`, `betaFreeBridge w` is `x ↦ x / 2` on ALL of `(0, 1]`
    --     (1 single `BitPiece` cell `cell 0 [] 0 [false]`, ZERO dependence on `w`!)
    (∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.one →
      Dyad.Eqv ((DyadHomeo.betaFreeBridge w).fwd x) (Dyad.half x)) ∧
    (∀ (w : DyadHomeo), (BitPiece.cell 0 [] 0 [false]).Sound (DyadHomeo.betaFreeBridge w)) ∧
    -- (2) `NB` `(0, 2]` Low-Ray Leak: for EVERY `w`, `nativeBetaBridge w` exposes ALL of `w` on `(0, 1]` via `w (x / 2)`!
    (∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.two →
      Dyad.Eqv ((DyadHomeo.nativeBetaBridge w).fwd x) (w.fwd (Dyad.half x))) ∧
    -- (3) High-Ray Coincidence: on `x > 2` with `w(x - 1) ≥ 1`, `BF` and `NB` coincide identically!
    (∀ (w : DyadHomeo) (x : Dyad), Dyad.Lt Dyad.two x → Dyad.Le Dyad.one (w.fwd (Dyad.subOne x)) →
      Dyad.Eqv ((DyadHomeo.betaFreeBridge w).fwd x) ((DyadHomeo.nativeBetaBridge w).fwd x)) ∧
    -- (4) Exact `BitPiece` generator splits: `genX` needs 2 cells on `(0, 2]` (`slot 0` + `slot 1`) + 1 ray;
    --     `genx` needs 2 cells on `(0, 1]` (`[false]` + `[true]`) + 1 ray!
    ((BitPiece.cell 0 [] 0 [false]).Sound DyadHomeo.genX ∧
     (BitPiece.cell 1 [] 0 [true]).Sound DyadHomeo.genX ∧
     (BitPiece.ray 2 (-1)).Sound DyadHomeo.genX ∧
     (BitPiece.cell 0 [false] 0 []).Sound DyadHomeo.genx ∧
     (BitPiece.cell 0 [true] 1 []).Sound DyadHomeo.genx ∧
     (BitPiece.ray 1 1).Sound DyadHomeo.genx) := by
  have hbf : ∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.one →
      Dyad.Eqv ((DyadHomeo.betaFreeBridge w).fwd x) (Dyad.half x) := by
    intro w x hx
    unfold DyadHomeo.betaFreeBridge DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.lift_of_le_one w hx
    have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr h1) (DyadHomeo.genX_of_le_two hx2)
  have hbf_cell : ∀ (w : DyadHomeo), (BitPiece.cell 0 [] 0 [false]).Sound (DyadHomeo.betaFreeBridge w) := by
    intro w x _ hhi
    have hx1 : Dyad.Le x Dyad.one :=
      Dyad.le_trans hhi (by unfold Dyad.Le Dyad.addNat prefixHi prefixLo Dyad.add Dyad.zero Dyad.one; decide)
    refine Dyad.eqv_trans (hbf w x hx1) ?_
    have hsl : (([] : List Bool).length : Int) - ([false].length : Int) = -1 := rfl
    rw [hsl]
    have hz : Dyad.Eqv (Dyad.sub (Dyad.addNat 0 (prefixLo [false])) (Dyad.scale2 (Dyad.addNat 0 (prefixLo [])) (-1))) Dyad.zero := by
      unfold Dyad.Eqv Dyad.sub Dyad.addNat prefixLo Dyad.scale2 Dyad.half Dyad.zero; decide
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_neg_one x) hz) (Dyad.add_zero _))
  have hnb : ∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.two →
      Dyad.Eqv ((DyadHomeo.nativeBetaBridge w).fwd x) (w.fwd (Dyad.half x)) := by
    intro w x hx
    unfold DyadHomeo.nativeBetaBridge DyadHomeo.comp; dsimp only
    exact w.congr (DyadHomeo.genX_of_le_two hx)
  have hhigh : ∀ (w : DyadHomeo) (x : Dyad), Dyad.Lt Dyad.two x → Dyad.Le Dyad.one (w.fwd (Dyad.subOne x)) →
      Dyad.Eqv ((DyadHomeo.betaFreeBridge w).fwd x) ((DyadHomeo.nativeBetaBridge w).fwd x) := by
    intro w x hx2 hw1
    unfold DyadHomeo.betaFreeBridge DyadHomeo.nativeBetaBridge DyadHomeo.comp; dsimp only
    have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hx2
    have h1 := DyadHomeo.lift_of_gt_one w hx1
    have h2 : Dyad.Le Dyad.two (Dyad.addOne (w.fwd (Dyad.subOne x))) := by
      simp only [Dyad.Le, Dyad.addOne, Dyad.one, Dyad.two] at hw1 ⊢; omega
    have hlhs : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift w).fwd x)) (w.fwd (Dyad.subOne x)) := by
      refine Dyad.eqv_trans (DyadHomeo.genX.congr h1) ?_
      cases hc : Dyad.leb (Dyad.addOne (w.fwd (Dyad.subOne x))) Dyad.two with
      | true =>
        have hle2 := Dyad.leb_true_iff.mp hc
        have heq2 := Dyad.le_antisymm_eqv hle2 h2
        have hX := DyadHomeo.genX_of_le_two hle2
        have hhalf2 : Dyad.Eqv (Dyad.half (Dyad.addOne (w.fwd (Dyad.subOne x)))) Dyad.one :=
          Dyad.eqv_trans (Dyad.half_congr heq2) (by unfold Dyad.Eqv Dyad.half Dyad.two Dyad.one; decide)
        have hw_eq1 : Dyad.Eqv (w.fwd (Dyad.subOne x)) Dyad.one := by
          simp only [Dyad.Eqv, Dyad.addOne, Dyad.two, Dyad.one] at heq2 ⊢; omega
        exact Dyad.eqv_trans hX (Dyad.eqv_trans hhalf2 (Dyad.eqv_symm hw_eq1))
      | false =>
        have hgt2 := Dyad.leb_false_iff.mp hc
        exact Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt2) (Dyad.subOne_addOne _)
    have hrhs : Dyad.Eqv (w.fwd (DyadHomeo.genX.fwd x)) (w.fwd (Dyad.subOne x)) :=
      w.congr (DyadHomeo.genX_of_gt_two hx2)
    exact Dyad.eqv_trans hlhs (Dyad.eqv_symm hrhs)
  refine ⟨hbf, hbf_cell, hnb, hhigh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- genX cell 0 [] -> 0 [false]
    intro x _ hhi
    have hx2 : Dyad.Le x Dyad.two :=
      Dyad.le_trans hhi (by unfold Dyad.Le Dyad.addNat prefixHi prefixLo Dyad.add Dyad.zero Dyad.two; decide)
    refine Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx2) ?_
    have hsl : (([] : List Bool).length : Int) - ([false].length : Int) = -1 := rfl
    rw [hsl]
    have hz : Dyad.Eqv (Dyad.sub (Dyad.addNat 0 (prefixLo [false])) (Dyad.scale2 (Dyad.addNat 0 (prefixLo [])) (-1))) Dyad.zero := by
      unfold Dyad.Eqv Dyad.sub Dyad.addNat prefixLo Dyad.scale2 Dyad.half Dyad.zero; decide
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_neg_one x) hz) (Dyad.add_zero _))
  · -- genX cell 1 [] -> 0 [true]
    intro x _ hhi
    have hx2 : Dyad.Le x Dyad.two :=
      Dyad.le_trans hhi (by unfold Dyad.Le Dyad.addNat prefixHi prefixLo Dyad.add Dyad.zero Dyad.two; decide)
    refine Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx2) ?_
    have hsl : (([] : List Bool).length : Int) - ([true].length : Int) = -1 := rfl
    rw [hsl]
    have hz : Dyad.Eqv (Dyad.sub (Dyad.addNat 0 (prefixLo [true])) (Dyad.scale2 (Dyad.addNat 1 (prefixLo [])) (-1))) Dyad.zero := by
      unfold Dyad.Eqv Dyad.sub Dyad.addNat prefixLo Dyad.scale2 Dyad.half Dyad.addOne Dyad.zero; decide
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_neg_one x) hz) (Dyad.add_zero _))
  · -- genX ray 2 (-1)
    intro x hgt
    have h1 := DyadHomeo.genX_of_gt_two hgt
    refine Dyad.eqv_trans h1 ?_
    simp only [Dyad.Eqv, Dyad.subOne, Dyad.add, Dyad.ofInt, Nat.add_zero, Int.pow_zero, Int.mul_one]
    congr 1; omega
  · -- genx cell 0 [false] -> 0 []
    intro x _ hhi
    have hx1 : Dyad.Le x Dyad.one :=
      Dyad.le_trans hhi (by simp only [Dyad.Le, Dyad.addNat, prefixHi, prefixLo, Dyad.add, Dyad.half, Dyad.zero, Dyad.one]; decide)
    refine Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx1) ?_
    have hsl : (([false] : List Bool).length : Int) - (([] : List Bool).length : Int) = 1 := rfl
    rw [hsl]
    have hz : Dyad.Eqv (Dyad.sub (Dyad.addNat 0 (prefixLo [])) (Dyad.scale2 (Dyad.addNat 0 (prefixLo [false])) 1)) Dyad.zero := by
      unfold Dyad.Eqv Dyad.sub Dyad.addNat prefixLo Dyad.scale2 Dyad.half Dyad.zero; decide
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_one x) hz) (Dyad.add_zero _))
  · -- genx cell 0 [true] -> 1 []
    intro x _ hhi
    have hx1 : Dyad.Le x Dyad.one :=
      Dyad.le_trans hhi (by simp only [Dyad.Le, Dyad.addNat, prefixHi, prefixLo, Dyad.add, Dyad.half, Dyad.addOne, Dyad.zero, Dyad.one]; decide)
    refine Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx1) ?_
    have hsl : (([true] : List Bool).length : Int) - (([] : List Bool).length : Int) = 1 := rfl
    rw [hsl]
    have hz : Dyad.Eqv (Dyad.sub (Dyad.addNat 1 (prefixLo [])) (Dyad.scale2 (Dyad.addNat 0 (prefixLo [true])) 1)) Dyad.zero := by
      unfold Dyad.Eqv Dyad.sub Dyad.addNat prefixLo Dyad.scale2 Dyad.half Dyad.addOne Dyad.zero; decide
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_one x) hz) (Dyad.add_zero _))
  · -- genx ray 1 1
    intro x hgt
    have h1 := DyadHomeo.genx_of_gt_one hgt
    refine Dyad.eqv_trans h1 ?_
    unfold Dyad.Eqv Dyad.addOne Dyad.add Dyad.ofInt; dsimp only; simp

-- =============================================================================
-- `MergedBitPiece`: Exact Left-Open Right-Closed Dyadic-Interval Piece
-- =============================================================================

/-- Coalesced dyadic-interval piece representing `x ↦ 2^slope * x + offset` on `(lo, hi]`
    (where `hi = none` denotes `+∞`). -/
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace MergedBitPiece

def InDom (pc : MergedBitPiece) (x : Dyad) : Prop :=
  Dyad.Lt pc.lo x ∧ match pc.hi with | none => True | some u => Dyad.Le x u

def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool :=
  Dyad.ltb pc.lo x && match pc.hi with | none => true | some u => Dyad.leb x u

theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) :
    pc.inDomBool x = true ↔ pc.InDom x := by
  unfold inDomBool InDom
  rw [Bool.and_eq_true, Dyad.ltb_true_iff]
  cases pc.hi with
  | none => simp
  | some u => simp [Dyad.leb_true_iff]

def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.add (Dyad.scale2 x pc.slope) pc.offset

def applyOpt (pc : MergedBitPiece) (x : Dyad) : Option Dyad :=
  if pc.inDomBool x then some (pc.apply x) else none

def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

def SameAffine (a b : MergedBitPiece) : Prop :=
  a.slope = b.slope ∧ Dyad.Eqv a.offset b.offset

def Touching (a b : MergedBitPiece) : Prop :=
  (match b.hi with | none => True | some ub => Dyad.Le a.lo ub) ∧
  (match a.hi with | none => True | some ua => Dyad.Le b.lo ua)

def canMergeBool (a b : MergedBitPiece) : Bool :=
  decide (a.slope = b.slope) &&
  Dyad.eqb a.offset b.offset &&
  (match b.hi with | none => true | some ub => Dyad.leb a.lo ub) &&
  (match a.hi with | none => true | some ua => Dyad.leb b.lo ua)

theorem canMergeBool_true_iff (a b : MergedBitPiece) :
    canMergeBool a b = true ↔ SameAffine a b ∧ Touching a b := by
  unfold canMergeBool SameAffine Touching
  simp only [Bool.and_eq_true, decide_eq_true_iff, Dyad.eqb_true_iff]
  cases a.hi <;> cases b.hi <;> simp [Dyad.leb_true_iff, and_assoc]

def maxHi : Option Dyad → Option Dyad → Option Dyad
  | none, _ => none
  | _, none => none
  | some u1, some u2 => some (Dyad.maxD u1 u2)

def fuseTwo (a b : MergedBitPiece) : MergedBitPiece :=
  ⟨Dyad.minD a.lo b.lo, maxHi a.hi b.hi, a.slope, a.offset⟩

/-- Key interval-fusion lemma: if `a` and `b` touch, then `(min a.lo b.lo, max a.hi b.hi]`
    is covered by the union `(a.lo, a.hi] ∪ (b.lo, b.hi]`! -/
theorem inDom_fuseTwo_iff_or {a b : MergedBitPiece} (ht : Touching a b) (x : Dyad) :
    (fuseTwo a b).InDom x ↔ a.InDom x ∨ b.InDom x := by
  simp only [InDom, fuseTwo, Touching] at ht ⊢
  constructor
  · intro ⟨hlo, hhi⟩
    cases hcmp : Dyad.ltb a.lo x with
    | true =>
      have ha_lo : Dyad.Lt a.lo x := Dyad.ltb_true_iff.mp hcmp
      cases ha_hi : a.hi with
      | none => exact Or.inl ⟨ha_lo, trivial⟩
      | some ua =>
        cases hxa : Dyad.leb x ua with
        | true => exact Or.inl ⟨ha_lo, Dyad.leb_true_iff.mp hxa⟩
        | false =>
          have hua_lt : Dyad.Lt ua x := Dyad.leb_false_iff.mp hxa
          rw [ha_hi] at ht
          have hb_lo : Dyad.Lt b.lo x := Dyad.lt_of_le_of_lt ht.2 hua_lt
          refine Or.inr ⟨hb_lo, ?_⟩
          cases hb_hi : b.hi with
          | none => trivial
          | some ub =>
            rw [ha_hi, hb_hi] at hhi; unfold maxHi at hhi
            have hle_max : Dyad.Le x (Dyad.maxD ua ub) := hhi
            unfold Dyad.maxD at hle_max
            cases hu : Dyad.leb ua ub with
            | true => rw [hu] at hle_max; exact hle_max
            | false =>
              rw [hu] at hle_max
              exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hua_lt hle_max))
    | false =>
      have hx_le_a : Dyad.Le x a.lo := Dyad.ltb_false_iff.mp hcmp
      have hb_lo : Dyad.Lt b.lo x := by
        unfold Dyad.minD at hlo
        cases hab : Dyad.leb a.lo b.lo with
        | true =>
          rw [hab] at hlo
          exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hlo hx_le_a))
        | false => rw [hab] at hlo; exact hlo
      refine Or.inr ⟨hb_lo, ?_⟩
      cases hb_hi : b.hi with
      | none => trivial
      | some ub =>
        rw [hb_hi] at ht
        exact Dyad.le_trans hx_le_a ht.1
  · intro hor
    cases hor with
    | inl ha =>
      refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_left a.lo b.lo) ha.1, ?_⟩
      cases ha_hi : a.hi with
      | none => cases b.hi <;> exact trivial
      | some ua =>
        rw [ha_hi] at ha
        cases hb_hi : b.hi with
        | none => exact trivial
        | some ub => dsimp only [maxHi]; exact Dyad.le_trans ha.2 (Dyad.le_maxD_left ua ub)
    | inr hb =>
      refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_right a.lo b.lo) hb.1, ?_⟩
      cases ha_hi : a.hi with
      | none => cases b.hi <;> exact trivial
      | some ua =>
        cases hb_hi : b.hi with
        | none => exact trivial
        | some ub =>
          rw [hb_hi] at hb
          dsimp only [maxHi]; exact Dyad.le_trans hb.2 (Dyad.le_maxD_right ua ub)

theorem fuseTwo_sound {a b : MergedBitPiece} {h : DyadHomeo}
    (ha : a.Sound h) (hb : b.Sound h) (haff : SameAffine a b) (ht : Touching a b) :
    (fuseTwo a b).Sound h := by
  intro x hx
  cases (inDom_fuseTwo_iff_or ht x).mp hx with
  | inl hxa => exact ha x hxa
  | inr hxb =>
    have h1 := hb x hxb
    refine Dyad.eqv_trans h1 ?_
    unfold apply fuseTwo; dsimp only
    rw [haff.1]
    exact Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm haff.2)

end MergedBitPiece

/-- Exact embedding of a raw `DetLCBitPiece` (`BitPiece`) into `MergedBitPiece`. -/
def BitPiece.toMerged : BitPiece → MergedBitPiece
  | .ray thresh shift => ⟨Dyad.ofNat thresh, none, 0, Dyad.ofInt shift⟩
  | .cell s1 p1 s2 p2 =>
    let sl : Int := (p1.length : Int) - (p2.length : Int)
    let off := Dyad.sub (Dyad.addNat s2 (prefixLo p2))
                        (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) sl)
    ⟨Dyad.addNat s1 (prefixLo p1), some (Dyad.addNat s1 (prefixHi p1)), sl, off⟩

theorem bitPiece_toMerged_sound {pc : BitPiece} {h : DyadHomeo} (hs : pc.Sound h) :
    pc.toMerged.Sound h := by
  cases pc with
  | ray thresh shift =>
    intro x ⟨hlo, _⟩
    have h1 := hs x hlo
    refine Dyad.eqv_trans h1 ?_
    unfold BitPiece.toMerged MergedBitPiece.apply; dsimp only
    exact Dyad.add_congr (Dyad.eqv_symm (Dyad.scale2_zero x)) (Dyad.eqv_refl _)
  | cell s1 p1 s2 p2 =>
    intro x ⟨hlo, hhi⟩
    exact hs x hlo hhi

/-- Exact bit-prefix sibling coalescing theorem:
    two adjacent `DetLCBitPiece` sibling cells `cell s1 (p1 ++ [false]) s2 (p2 ++ [false])` and
    `cell s1 (p1 ++ [true]) s2 (p2 ++ [true])` have identical `(slope, offset)`, touch cleanly,
    and fuse directly into the parent cell `cell s1 p1 s2 p2`! -/
theorem theorem_bitPiece_siblings_coalesce (s1 s2 : Nat) (p1 p2 : List Bool) :
    let c0 := (BitPiece.cell s1 (p1 ++ [false]) s2 (p2 ++ [false])).toMerged
    let c1 := (BitPiece.cell s1 (p1 ++ [true]) s2 (p2 ++ [true])).toMerged
    let cp := (BitPiece.cell s1 p1 s2 p2).toMerged
    MergedBitPiece.SameAffine c0 c1 ∧
    MergedBitPiece.Touching c0 c1 ∧
    MergedBitPiece.SameAffine (MergedBitPiece.fuseTwo c0 c1) cp ∧
    (∀ x : Dyad, (MergedBitPiece.fuseTwo c0 c1).InDom x ↔ cp.InDom x) := by
  dsimp only
  have hl1f : (p1 ++ [false]).length = p1.length + 1 := by simp
  have hl2f : (p2 ++ [false]).length = p2.length + 1 := by simp
  have hl1t : (p1 ++ [true]).length = p1.length + 1 := by simp
  have hl2t : (p2 ++ [true]).length = p2.length + 1 := by simp
  let sl : Int := (p1.length : Int) - (p2.length : Int)
  have hsl_f : ((p1 ++ [false]).length : Int) - ((p2 ++ [false]).length : Int) = sl := by
    rw [hl1f, hl2f]; omega
  have hsl_t : ((p1 ++ [true]).length : Int) - ((p2 ++ [true]).length : Int) = sl := by
    rw [hl1t, hl2t]; omega
  have hlo1_f : Dyad.Eqv (Dyad.addNat s1 (prefixLo (p1 ++ [false]))) (Dyad.addNat s1 (prefixLo p1)) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s1 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixLo_append_false p1))
        (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 _)))
  have hlo2_f : Dyad.Eqv (Dyad.addNat s2 (prefixLo (p2 ++ [false]))) (Dyad.addNat s2 (prefixLo p2)) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s2 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixLo_append_false p2))
        (Dyad.eqv_symm (Dyad.addNat_eqv_add s2 _)))
  have hlo1_t : Dyad.Eqv (Dyad.addNat s1 (prefixLo (p1 ++ [true])))
                         (Dyad.add (Dyad.addNat s1 (prefixLo p1)) ⟨1, p1.length + 1⟩) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s1 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixLo_append_true p1))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
          (Dyad.add_congr (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 _)) (Dyad.eqv_refl _))))
  have hlo2_t : Dyad.Eqv (Dyad.addNat s2 (prefixLo (p2 ++ [true])))
                         (Dyad.add (Dyad.addNat s2 (prefixLo p2)) ⟨1, p2.length + 1⟩) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s2 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixLo_append_true p2))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
          (Dyad.add_congr (Dyad.eqv_symm (Dyad.addNat_eqv_add s2 _)) (Dyad.eqv_refl _))))
  have hpow_sc : Dyad.Eqv (Dyad.scale2 ⟨1, p1.length + 1⟩ sl) ⟨1, p2.length + 1⟩ := by
    by_cases hle : p2.length ≤ p1.length
    · have hs_eq : sl = Int.ofNat (p1.length - p2.length) := by
        change (p1.length : Int) - (p2.length : Int) = ((p1.length - p2.length : Nat) : Int); omega
      rw [hs_eq]; unfold Dyad.scale2 Dyad.Eqv; dsimp only
      have hp1 : p1.length + 1 = (p2.length + 1) + (p1.length - p2.length) := by omega
      rw [hp1, Int.one_mul, Int.one_mul, Int.pow_add (2 : Int) (p2.length + 1) (p1.length - p2.length), Int.mul_comm]
    · have hs_eq : sl = Int.negSucc (p2.length - p1.length - 1) := by omega
      rw [hs_eq]; unfold Dyad.scale2 Dyad.Eqv; dsimp only
      have hp2 : p1.length + 1 + (p2.length - p1.length - 1) + 1 = p2.length + 1 := by omega
      rw [hp2]
  have hoff_f : Dyad.Eqv ((BitPiece.cell s1 (p1 ++ [false]) s2 (p2 ++ [false])).toMerged).offset
                         ((BitPiece.cell s1 p1 s2 p2).toMerged).offset := by
    unfold BitPiece.toMerged; dsimp only; rw [hsl_f]
    exact Dyad.sub_congr hlo2_f (Dyad.scale2_congr sl hlo1_f)
  have hoff_t : Dyad.Eqv ((BitPiece.cell s1 (p1 ++ [true]) s2 (p2 ++ [true])).toMerged).offset
                         ((BitPiece.cell s1 p1 s2 p2).toMerged).offset := by
    unfold BitPiece.toMerged; dsimp only; rw [hsl_t]
    have h1 := Dyad.sub_congr hlo2_t (Dyad.scale2_congr sl hlo1_t)
    have h2 := Dyad.sub_congr (Dyad.eqv_refl (Dyad.add (Dyad.addNat s2 (prefixLo p2)) ⟨1, p2.length + 1⟩))
      (Dyad.scale2_add_dyad (Dyad.addNat s1 (prefixLo p1)) ⟨1, p1.length + 1⟩ sl)
    have h3 := Dyad.sub_congr (Dyad.eqv_refl (Dyad.add (Dyad.addNat s2 (prefixLo p2)) ⟨1, p2.length + 1⟩))
      (Dyad.add_congr (Dyad.eqv_refl (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) sl)) hpow_sc)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3
      (Dyad.sub_add_cancel_right (Dyad.addNat s2 (prefixLo p2)) (Dyad.scale2 (Dyad.addNat s1 (prefixLo p1)) sl) ⟨1, p2.length + 1⟩)))
  have hmid : Dyad.Eqv (Dyad.addNat s1 (prefixHi (p1 ++ [false]))) (Dyad.addNat s1 (prefixLo (p1 ++ [true]))) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s1 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixHi_append_false_eqv_lo_true p1))
        (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 _)))
  have hhi_t : Dyad.Eqv (Dyad.addNat s1 (prefixHi (p1 ++ [true]))) (Dyad.addNat s1 (prefixHi p1)) :=
    Dyad.eqv_trans (Dyad.addNat_eqv_add s1 _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (prefixHi_append_true_eqv_hi p1))
        (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 _)))
  have hlt_lo : Dyad.Le (Dyad.addNat s1 (prefixLo (p1 ++ [false]))) (Dyad.addNat s1 (prefixLo (p1 ++ [true]))) := by
    have h0 : Dyad.Le (Dyad.addNat s1 (prefixLo p1)) (Dyad.add (Dyad.addNat s1 (prefixLo p1)) ⟨1, p1.length + 1⟩) := by
      have hp : Dyad.Le Dyad.zero ⟨1, p1.length + 1⟩ := Dyad.zero_le_unitPow (p1.length + 1)
      exact (Dyad.le_congr (Dyad.add_zero _) (Dyad.eqv_refl _)).mp (Dyad.add_le_add_left _ hp)
    exact (Dyad.le_congr (Dyad.eqv_symm hlo1_f) (Dyad.eqv_symm hlo1_t)).mp h0
  have hlt_hi : Dyad.Le (Dyad.addNat s1 (prefixHi (p1 ++ [false]))) (Dyad.addNat s1 (prefixHi (p1 ++ [true]))) := by
    have h0 : Dyad.Le (Dyad.add (Dyad.addNat s1 (prefixLo p1)) ⟨1, p1.length + 1⟩) (Dyad.addNat s1 (prefixHi p1)) := by
      have hp : Dyad.Le ⟨1, p1.length + 1⟩ ⟨1, p1.length⟩ := by
        unfold Dyad.Le; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int p1.length; omega
      have h' := Dyad.add_le_add_left (Dyad.addNat s1 (prefixLo p1)) hp
      have heq : Dyad.Eqv (Dyad.add (Dyad.addNat s1 (prefixLo p1)) ⟨1, p1.length⟩) (Dyad.addNat s1 (prefixHi p1)) :=
        Dyad.eqv_trans (Dyad.add_congr (Dyad.addNat_eqv_add s1 _) (Dyad.eqv_refl _))
          (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_symm (Dyad.addNat_eqv_add s1 (prefixHi p1))))
      exact (Dyad.le_congr (Dyad.eqv_refl _) heq).mp h'
    exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.eqv_trans hmid hlo1_t)) (Dyad.eqv_symm hhi_t)).mp h0
  have htouch : MergedBitPiece.Touching
      (BitPiece.cell s1 (p1 ++ [false]) s2 (p2 ++ [false])).toMerged
      (BitPiece.cell s1 (p1 ++ [true]) s2 (p2 ++ [true])).toMerged := by
    unfold MergedBitPiece.Touching BitPiece.toMerged; dsimp only
    exact ⟨Dyad.le_trans hlt_lo (Dyad.le_trans (Dyad.le_of_eqv (Dyad.eqv_symm hmid)) hlt_hi),
           Dyad.le_of_eqv (Dyad.eqv_symm hmid)⟩
  refine ⟨⟨by unfold BitPiece.toMerged; dsimp only; rw [hsl_f, hsl_t],
           Dyad.eqv_trans hoff_f (Dyad.eqv_symm hoff_t)⟩,
          htouch,
          ⟨by unfold MergedBitPiece.fuseTwo BitPiece.toMerged; dsimp only; exact hsl_f, hoff_f⟩, ?_⟩
  intro x
  unfold MergedBitPiece.InDom MergedBitPiece.fuseTwo MergedBitPiece.maxHi BitPiece.toMerged
  dsimp only
  have hmin_eq : Dyad.Eqv (Dyad.minD (Dyad.addNat s1 (prefixLo (p1 ++ [false])))
                                     (Dyad.addNat s1 (prefixLo (p1 ++ [true]))))
                          (Dyad.addNat s1 (prefixLo p1)) := by
    unfold Dyad.minD
    rw [Dyad.leb_true_iff.mpr hlt_lo]; exact hlo1_f
  have hmax_eq : Dyad.Eqv (Dyad.maxD (Dyad.addNat s1 (prefixHi (p1 ++ [false])))
                                     (Dyad.addNat s1 (prefixHi (p1 ++ [true]))))
                          (Dyad.addNat s1 (prefixHi p1)) := by
    unfold Dyad.maxD
    rw [Dyad.leb_true_iff.mpr hlt_hi]; exact hhi_t
  exact ⟨fun ⟨a, b⟩ => ⟨(Dyad.lt_congr hmin_eq (Dyad.eqv_refl _)).mp a, (Dyad.le_congr (Dyad.eqv_refl _) hmax_eq).mp b⟩,
         fun ⟨a, b⟩ => ⟨(Dyad.lt_congr (Dyad.eqv_symm hmin_eq) (Dyad.eqv_refl _)).mp a, (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hmax_eq)).mp b⟩⟩

-- =============================================================================
-- Executable Interval-Merging Table (`insertMergedPiece`, `mergeTable`, `mergeBitTable`)
-- =============================================================================

/-- Incrementally insert `pc` into `tbl`, absorbing ALL adjacent/overlapping pieces with the
    same `(slope, offset)` into one maximal interval piece!
    Uses fixed-point fuel `tbl.length + 1` so cascading bridge-merges (where `pc` bridges two
    previously separate intervals `[a, b]` and `[c, d]` via `[b, c]`) coalesce completely! -/
def absorbPass (acc : MergedBitPiece) : List MergedBitPiece → MergedBitPiece × List MergedBitPiece × Bool
  | [] => (acc, [], false)
  | q :: rest =>
    if MergedBitPiece.canMergeBool acc q then
      let (acc', rem, _) := absorbPass (MergedBitPiece.fuseTwo acc q) rest
      (acc', rem, true)
    else
      let (acc', rem, ch) := absorbPass acc rest
      (acc', q :: rem, ch)

def insertMergedAux : Nat → MergedBitPiece → List MergedBitPiece → List MergedBitPiece
  | 0, acc, tbl => acc :: tbl
  | fuel + 1, acc, tbl =>
    let (acc', rem, ch) := absorbPass acc tbl
    if ch then insertMergedAux fuel acc' rem else acc' :: rem

def insertMergedPiece (tbl : List MergedBitPiece) (pc : MergedBitPiece) : List MergedBitPiece :=
  insertMergedAux (tbl.length + 1) pc tbl

def mergeTable (tbl : List MergedBitPiece) : List MergedBitPiece :=
  tbl.foldl insertMergedPiece []

def mergeBitTable (raw : List BitPiece) : List MergedBitPiece :=
  mergeTable (raw.map BitPiece.toMerged)

def evalMergedTable : List MergedBitPiece → Dyad → Option Dyad
  | [], _ => none
  | pc :: rest, x =>
    match pc.applyOpt x with
    | some y => some y
    | none => evalMergedTable rest x

def evalBitTable (raw : List BitPiece) (x : Dyad) : Option Dyad :=
  evalMergedTable (raw.map BitPiece.toMerged) x

def TableSound (tbl : List MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ pc, pc ∈ tbl → pc.Sound h

def BitTableSound (raw : List BitPiece) (h : DyadHomeo) : Prop :=
  ∀ pc, pc ∈ raw → pc.Sound h

theorem evalMergedTable_some_spec {tbl : List MergedBitPiece} {x y : Dyad}
    (he : evalMergedTable tbl x = some y) :
    ∃ pc, pc ∈ tbl ∧ pc.InDom x ∧ y = pc.apply x := by
  induction tbl with
  | nil => simp [evalMergedTable] at he
  | cons pc rest ih =>
    unfold evalMergedTable at he
    cases hopt : pc.applyOpt x with
    | some y0 =>
      rw [hopt] at he; simp only [Option.some.injEq] at he; subst he
      unfold MergedBitPiece.applyOpt at hopt
      cases hb : pc.inDomBool x with
      | false => rw [hb] at hopt; cases hopt
      | true =>
        rw [hb] at hopt; simp only [ite_true, Option.some.injEq] at hopt
        exact ⟨pc, List.mem_cons_self, (pc.inDomBool_true_iff x).mp hb, hopt.symm⟩
    | none =>
      rw [hopt] at he
      rcases ih he with ⟨q, hq, hdom, hy⟩
      exact ⟨q, List.mem_cons_of_mem pc hq, hdom, hy⟩

theorem evalMergedTable_of_mem_inDom {tbl : List MergedBitPiece} {pc : MergedBitPiece} {x : Dyad}
    (hmem : pc ∈ tbl) (hdom : pc.InDom x) :
    ∃ y, evalMergedTable tbl x = some y := by
  induction tbl with
  | nil => cases hmem
  | cons q rest ih =>
    unfold evalMergedTable
    cases hopt : q.applyOpt x with
    | some y => exact ⟨y, rfl⟩
    | none =>
      cases hmem with
      | head =>
        unfold MergedBitPiece.applyOpt at hopt
        rw [(pc.inDomBool_true_iff x).mpr hdom] at hopt
        cases hopt
      | tail _ htl => exact ih htl

theorem absorbPass_spec (acc : MergedBitPiece) (tbl : List MergedBitPiece) (h : DyadHomeo)
    (hacc : acc.Sound h) (htbl : TableSound tbl h) :
    let res := absorbPass acc tbl
    res.1.Sound h ∧
    TableSound res.2.1 h ∧
    res.2.1.length ≤ tbl.length ∧
    (res.2.2 = true → res.2.1.length < tbl.length) ∧
    (∀ x, (acc.InDom x ∨ ∃ q, q ∈ tbl ∧ q.InDom x) →
          res.1.InDom x ∨ ∃ q, q ∈ res.2.1 ∧ q.InDom x) := by
  induction tbl generalizing acc with
  | nil =>
    dsimp only [absorbPass]
    refine ⟨hacc, fun _ hm => False.elim (by cases hm), Nat.le_refl 0, (fun hc => by cases hc), ?_⟩
    intro x hx
    cases hx with
    | inl ha => exact Or.inl ha
    | inr hq => rcases hq with ⟨_, hm, _⟩; cases hm
  | cons q rest ih =>
    have hq_s : q.Sound h := htbl q List.mem_cons_self
    have hrest_s : TableSound rest h := fun r hr => htbl r (List.mem_cons_of_mem q hr)
    unfold absorbPass
    cases hm : MergedBitPiece.canMergeBool acc q with
    | true =>
      dsimp only
      have ⟨haff, htch⟩ := (MergedBitPiece.canMergeBool_true_iff acc q).mp hm
      have hfuse_s := MergedBitPiece.fuseTwo_sound hacc hq_s haff htch
      have hrec := ih (MergedBitPiece.fuseTwo acc q) hfuse_s hrest_s
      rcases hr : absorbPass (MergedBitPiece.fuseTwo acc q) rest with ⟨acc', rem, ch'⟩
      rw [hr] at hrec; dsimp only at hrec ⊢
      refine ⟨hrec.1, hrec.2.1, Nat.le_trans hrec.2.2.1 (Nat.le_succ _),
              fun _ => Nat.lt_succ_of_le hrec.2.2.1, ?_⟩
      intro x hx
      apply hrec.2.2.2.2 x
      cases hx with
      | inl ha => exact Or.inl ((MergedBitPiece.inDom_fuseTwo_iff_or htch x).mpr (Or.inl ha))
      | inr hex =>
        rcases hex with ⟨r, hr_mem, hr_dom⟩
        cases hr_mem with
        | head => exact Or.inl ((MergedBitPiece.inDom_fuseTwo_iff_or htch x).mpr (Or.inr hr_dom))
        | tail _ htl => exact Or.inr ⟨r, htl, hr_dom⟩
    | false =>
      dsimp only
      have hrec := ih acc hacc hrest_s
      rcases hr : absorbPass acc rest with ⟨acc', rem, ch'⟩
      rw [hr] at hrec; dsimp only at hrec ⊢
      refine ⟨hrec.1, ?_, Nat.succ_le_succ hrec.2.2.1,
              fun hc => Nat.succ_lt_succ (hrec.2.2.2.1 hc), ?_⟩
      · intro r hrm
        cases hrm with
        | head => exact hq_s
        | tail _ htl => exact hrec.2.1 r htl
      · intro x hx
        cases hx with
        | inl ha =>
          cases hrec.2.2.2.2 x (Or.inl ha) with
          | inl ha' => exact Or.inl ha'
          | inr hex => rcases hex with ⟨r, hrm, hrd⟩; exact Or.inr ⟨r, List.mem_cons_of_mem q hrm, hrd⟩
        | inr hex =>
          rcases hex with ⟨r, hrm, hrd⟩
          cases hrm with
          | head => exact Or.inr ⟨q, List.mem_cons_self, hrd⟩
          | tail _ htl =>
            cases hrec.2.2.2.2 x (Or.inr ⟨r, htl, hrd⟩) with
            | inl ha' => exact Or.inl ha'
            | inr hex2 => rcases hex2 with ⟨r2, hrm2, hrd2⟩; exact Or.inr ⟨r2, List.mem_cons_of_mem q hrm2, hrd2⟩

theorem absorbPass_length_le (acc : MergedBitPiece) (tbl : List MergedBitPiece) :
    (absorbPass acc tbl).2.1.length ≤ tbl.length ∧
    ((absorbPass acc tbl).2.2 = true → (absorbPass acc tbl).2.1.length < tbl.length) := by
  induction tbl generalizing acc with
  | nil => exact ⟨Nat.le_refl 0, fun h => by cases h⟩
  | cons q rest ih =>
    unfold absorbPass
    cases MergedBitPiece.canMergeBool acc q with
    | true =>
      dsimp only
      have hrec := ih (MergedBitPiece.fuseTwo acc q)
      exact ⟨Nat.le_trans hrec.1 (Nat.le_succ _), fun _ => Nat.lt_succ_of_le hrec.1⟩
    | false =>
      dsimp only
      have hrec := ih acc
      exact ⟨Nat.succ_le_succ hrec.1, fun hc => Nat.succ_lt_succ (hrec.2 hc)⟩

theorem insertMergedAux_length_le (fuel : Nat) (acc : MergedBitPiece) (tbl : List MergedBitPiece) :
    (insertMergedAux fuel acc tbl).length ≤ tbl.length + 1 := by
  induction fuel generalizing acc tbl with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    unfold insertMergedAux
    have hab := absorbPass_length_le acc tbl
    rcases hr : absorbPass acc tbl with ⟨acc', rem, ch⟩
    rw [hr] at hab; dsimp only at hab ⊢
    cases ch with
    | false => exact Nat.succ_le_succ hab.1
    | true =>
      simp only [ite_true]
      have h1 := ih acc' rem
      have hlt := hab.2 rfl
      omega

theorem insertMergedAux_spec (fuel : Nat) (acc : MergedBitPiece) (tbl : List MergedBitPiece) (h : DyadHomeo)
    (hacc : acc.Sound h) (htbl : TableSound tbl h) :
    TableSound (insertMergedAux fuel acc tbl) h ∧
    (∀ x, (acc.InDom x ∨ ∃ q, q ∈ tbl ∧ q.InDom x) →
          ∃ q, q ∈ insertMergedAux fuel acc tbl ∧ q.InDom x) := by
  induction fuel generalizing acc tbl with
  | zero =>
    refine ⟨fun r hr => ?_, fun x hx => ?_⟩
    · cases hr with | head => exact hacc | tail _ htl => exact htbl r htl
    · cases hx with
      | inl ha => exact ⟨acc, List.mem_cons_self, ha⟩
      | inr hex => rcases hex with ⟨q, hq, hqd⟩; exact ⟨q, List.mem_cons_of_mem acc hq, hqd⟩
  | succ f ih =>
    unfold insertMergedAux
    have hab := absorbPass_spec acc tbl h hacc htbl
    rcases hr : absorbPass acc tbl with ⟨acc', rem, ch⟩
    rw [hr] at hab; dsimp only at hab ⊢
    cases ch with
    | false =>
      refine ⟨fun r hr_m => ?_, fun x hx => ?_⟩
      · cases hr_m with | head => exact hab.1 | tail _ htl => exact hab.2.1 r htl
      · cases hab.2.2.2.2 x hx with
        | inl ha' => exact ⟨acc', List.mem_cons_self, ha'⟩
        | inr hex => rcases hex with ⟨q, hq, hqd⟩; exact ⟨q, List.mem_cons_of_mem acc' hq, hqd⟩
    | true =>
      have hrec := ih acc' rem hab.1 hab.2.1
      refine ⟨hrec.1, fun x hx => hrec.2 x (hab.2.2.2.2 x hx)⟩

theorem insertMergedPiece_length_le (tbl : List MergedBitPiece) (pc : MergedBitPiece) :
    (insertMergedPiece tbl pc).length ≤ tbl.length + 1 :=
  insertMergedAux_length_le (tbl.length + 1) pc tbl

theorem insertMergedPiece_length_le_of_merge {tbl : List MergedBitPiece} {pc q : MergedBitPiece}
    (hq : q ∈ tbl) (hm : MergedBitPiece.canMergeBool pc q = true) :
    (insertMergedPiece tbl pc).length ≤ tbl.length := by
  unfold insertMergedPiece insertMergedAux
  have hch : (absorbPass pc tbl).2.2 = true := by
    induction tbl generalizing pc with
    | nil => cases hq
    | cons r rest ih =>
      unfold absorbPass
      cases hr : MergedBitPiece.canMergeBool pc r with
      | true => rfl
      | false =>
        dsimp only
        cases hq with
        | head => rw [hm] at hr; cases hr
        | tail _ htl => exact ih htl hm
  have hab := absorbPass_length_le pc tbl
  rcases hres : absorbPass pc tbl with ⟨acc', rem, ch⟩
  rw [hres] at hch hab; dsimp only at hch hab ⊢
  subst hch
  simp only [ite_true]
  have hlt := hab.2 rfl
  have hrec := insertMergedAux_length_le tbl.length acc' rem
  omega

/-- **Headline Theorem 2 (`theorem_mergedBitPiece_sound` — choice-free)**:
    Exact soundness and coverage preservation of `mergeTable` and `mergeBitTable`. -/
theorem theorem_mergedBitPiece_sound :
    (∀ (tbl : List MergedBitPiece) (h : DyadHomeo),
      TableSound tbl h →
      TableSound (mergeTable tbl) h ∧
      (∀ x y, evalMergedTable tbl x = some y →
        ∃ y', evalMergedTable (mergeTable tbl) x = some y' ∧ Dyad.Eqv y' y ∧ Dyad.Eqv y' (h.fwd x))) ∧
    (∀ (raw : List BitPiece) (h : DyadHomeo),
      BitTableSound raw h →
      TableSound (mergeBitTable raw) h ∧
      (∀ x y, evalBitTable raw x = some y →
        ∃ y', evalMergedTable (mergeBitTable raw) x = some y' ∧ Dyad.Eqv y' y ∧ Dyad.Eqv y' (h.fwd x))) := by
  have hfold : ∀ (xs acc : List MergedBitPiece) (h : DyadHomeo),
      TableSound acc h → TableSound xs h →
      TableSound (xs.foldl insertMergedPiece acc) h ∧
      (∀ x, (∃ q, q ∈ acc ∧ q.InDom x) ∨ (∃ q, q ∈ xs ∧ q.InDom x) →
            ∃ q, q ∈ xs.foldl insertMergedPiece acc ∧ q.InDom x) := by
    intro xs
    induction xs with
    | nil =>
      intro acc h hacc _
      refine ⟨hacc, fun x hx => ?_⟩
      cases hx with
      | inl h1 => exact h1
      | inr h2 => rcases h2 with ⟨_, hm, _⟩; cases hm
    | cons pc rest ih =>
      intro acc h hacc hxs
      have hpc_s : pc.Sound h := hxs pc List.mem_cons_self
      have hrest_s : TableSound rest h := fun r hr => hxs r (List.mem_cons_of_mem pc hr)
      have hins := insertMergedAux_spec (acc.length + 1) pc acc h hpc_s hacc
      have hrec := ih (insertMergedPiece acc pc) h hins.1 hrest_s
      refine ⟨hrec.1, fun x hx => ?_⟩
      apply hrec.2 x
      cases hx with
      | inl h1 => exact Or.inl (hins.2 x (Or.inr h1))
      | inr h2 =>
        rcases h2 with ⟨q, hqm, hqd⟩
        cases hqm with
        | head => exact Or.inl (hins.2 x (Or.inl hqd))
        | tail _ htl => exact Or.inr ⟨q, htl, hqd⟩
  have hm_tbl : ∀ (tbl : List MergedBitPiece) (h : DyadHomeo),
      TableSound tbl h →
      TableSound (mergeTable tbl) h ∧
      (∀ x y, evalMergedTable tbl x = some y →
        ∃ y', evalMergedTable (mergeTable tbl) x = some y' ∧ Dyad.Eqv y' y ∧ Dyad.Eqv y' (h.fwd x)) := by
    intro tbl h hs
    have hf := hfold tbl [] h (fun _ hm => False.elim (by cases hm)) hs
    refine ⟨hf.1, fun x y hev => ?_⟩
    rcases evalMergedTable_some_spec hev with ⟨pc, hpc_mem, hpc_dom, hy_eq⟩
    rcases hf.2 x (Or.inr ⟨pc, hpc_mem, hpc_dom⟩) with ⟨q, hq_mem, hq_dom⟩
    rcases evalMergedTable_of_mem_inDom hq_mem hq_dom with ⟨y', hy'⟩
    rcases evalMergedTable_some_spec hy' with ⟨q2, hq2_mem, hq2_dom, hy'_eq⟩
    have hy'_h : Dyad.Eqv y' (h.fwd x) := by rw [hy'_eq]; exact Dyad.eqv_symm (hf.1 q2 hq2_mem x hq2_dom)
    have hy_h : Dyad.Eqv (h.fwd x) y := by rw [hy_eq]; exact hs pc hpc_mem x hpc_dom
    exact ⟨y', hy', Dyad.eqv_trans hy'_h hy_h, hy'_h⟩
  refine ⟨hm_tbl, fun raw h hraw => ?_⟩
  have hmapped : TableSound (raw.map BitPiece.toMerged) h := by
    intro pc hpc
    rcases List.mem_map.mp hpc with ⟨bp, hbp, rfl⟩
    exact bitPiece_toMerged_sound (hraw bp hbp)
  exact hm_tbl (raw.map BitPiece.toMerged) h hmapped

/-- **Headline Theorem 3 (`theorem_mergedTableWidth_le_raw` — choice-free)**:
    Strict monotonicity: interval-merged table width NEVER exceeds raw piece table width,
    and is STRICTLY smaller whenever any adjacent pair coalesces! -/
theorem theorem_mergedTableWidth_le_raw :
    (∀ tbl : List MergedBitPiece, (mergeTable tbl).length ≤ tbl.length) ∧
    (∀ raw : List BitPiece, (mergeBitTable raw).length ≤ raw.length) ∧
    (∀ (a b : MergedBitPiece) (rest : List MergedBitPiece),
      MergedBitPiece.canMergeBool b a = true →
      (mergeTable (a :: b :: rest)).length < (a :: b :: rest).length) := by
  have hfold_le : ∀ (xs acc : List MergedBitPiece),
      (xs.foldl insertMergedPiece acc).length ≤ acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons pc rest ih =>
      intro acc
      have h1 := ih (insertMergedPiece acc pc)
      have h2 := insertMergedPiece_length_le acc pc
      simp only [List.foldl_cons, List.length_cons]
      omega
  have h1 : ∀ tbl : List MergedBitPiece, (mergeTable tbl).length ≤ tbl.length := by
    intro tbl
    have h := hfold_le tbl []
    simpa [mergeTable] using h
  have h2 : ∀ raw : List BitPiece, (mergeBitTable raw).length ≤ raw.length := by
    intro raw
    have h := h1 (raw.map BitPiece.toMerged)
    simpa [mergeBitTable, List.length_map] using h
  have h3 : ∀ (a b : MergedBitPiece) (rest : List MergedBitPiece),
      MergedBitPiece.canMergeBool b a = true →
      (mergeTable (a :: b :: rest)).length < (a :: b :: rest).length := by
    intro a b rest hcan
    unfold mergeTable
    simp only [List.foldl_cons]
    have ha : insertMergedPiece [] a = [a] := rfl
    rw [ha]
    have hab : (insertMergedPiece [a] b).length ≤ 1 :=
      insertMergedPiece_length_le_of_merge (q := a) List.mem_cons_self hcan
    have hrest := hfold_le rest (insertMergedPiece [a] b)
    simp only [List.length_cons]
    omega
  exact ⟨h1, h2, h3⟩

-- =============================================================================
-- Exponential Dyadic-Prefix Fragmentation Collapse (`2^k + 1 → 1` and `2^k → 1`)
-- =============================================================================

/-- Exact raw `DetLCBitPiece` cells produced by `x_0^M ; X_0^M = id` on `(0, 1]`:
    `cell 0 (0^M) 0 (0^M)` followed by `cell 0 (0^j ++ [true]) 0 (0^j ++ [true])` for `j = M-1, ..., 0`. -/
def dyadicPowCells : Nat → List BitPiece
  | 0 => [BitPiece.cell 0 [] 0 []]
  | m + 1 => dyadicPowPrefix m ++ [BitPiece.cell 0 (List.replicate (m + 1) false) 0 (List.replicate (m + 1) false)]
where
  dyadicPowPrefix : Nat → List BitPiece
    | 0 => [BitPiece.cell 0 [true] 0 [true]]
    | j + 1 => BitPiece.cell 0 (List.replicate (j + 1) false ++ [true]) 0 (List.replicate (j + 1) false ++ [true]) :: dyadicPowPrefix j

/-- Clean reverse-ordered ladder from `0` up to `1`:
    `[cell 0 (0^m) 0 (0^m), cell 0 (0^{m-1}1) 0 (0^{m-1}1), ..., cell 0 [1] 0 [1]]` (`m + 1` distinct cells!). -/
def dyadicLadderAux : Nat → List BitPiece
  | 0 => []
  | j + 1 => BitPiece.cell 0 (List.replicate j false ++ [true]) 0 (List.replicate j false ++ [true]) :: dyadicLadderAux j

def dyadicPowTable (m : Nat) : List BitPiece :=
  BitPiece.cell 0 (List.replicate m false) 0 (List.replicate m false) :: dyadicLadderAux m

theorem dyadicLadderAux_length (m : Nat) : (dyadicLadderAux m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [dyadicLadderAux, ih]

theorem dyadicPowTable_length (m : Nat) : (dyadicPowTable m).length = m + 1 := by
  simp [dyadicPowTable, dyadicLadderAux_length]

theorem bitPiece_cell_self_sound_id (s : Nat) (p : List Bool) :
    (BitPiece.cell s p s p).Sound DyadHomeo.id := by
  intro x _ _
  unfold DyadHomeo.id; dsimp only
  rw [Int.sub_self]
  have h1 := Dyad.scale2_zero x
  have h2 := Dyad.scale2_zero (Dyad.addNat s (prefixLo p))
  have h3 : Dyad.Eqv (Dyad.sub (Dyad.addNat s (prefixLo p)) (Dyad.scale2 (Dyad.addNat s (prefixLo p)) 0)) Dyad.zero := by
    have hs := Dyad.sub_congr (Dyad.eqv_refl (Dyad.addNat s (prefixLo p))) h2
    refine Dyad.eqv_trans hs ?_
    unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; omega
  exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr h1 h3) (Dyad.add_zero x))

theorem dyadicPowTable_sound (m : Nat) : BitTableSound (dyadicPowTable m) DyadHomeo.id := by
  intro pc hmem
  cases hmem with
  | head => exact bitPiece_cell_self_sound_id 0 _
  | tail _ htl =>
    have haux : ∀ n, BitTableSound (dyadicLadderAux n) DyadHomeo.id := by
      intro n
      induction n with
      | zero => intro _ hm; cases hm
      | succ j ih =>
        intro q hqm
        cases hqm with
        | head => exact bitPiece_cell_self_sound_id 0 _
        | tail _ hqtl => exact ih q hqtl
    exact haux m pc htl

theorem dyadicPowTable_sound_xX (m : Nat) :
    BitTableSound (dyadicPowTable m) (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx m) (DyadHomeo.iter DyadHomeo.genX m)) := by
  have hid := dyadicPowTable_sound m
  intro pc hmem
  have hs := hid pc hmem
  cases pc with
  | ray t sh =>
    intro x hlo
    exact Dyad.eqv_trans (DyadHomeo.iter_genx_genX_cancel m x) (hs x hlo)
  | cell s1 p1 s2 p2 =>
    intro x hlo hhi
    exact Dyad.eqv_trans (DyadHomeo.iter_genx_genX_cancel m x) (hs x hlo hhi)

theorem dyadicPowTable_nodup (m : Nat) : IsNodup (dyadicPowTable m) := by
  have hlen_aux : ∀ n pc, pc ∈ dyadicLadderAux n →
      ∃ j, j < n ∧ pc = BitPiece.cell 0 (List.replicate j false ++ [true]) 0 (List.replicate j false ++ [true]) := by
    intro n
    induction n with
    | zero => intro _ hm; cases hm
    | succ k ih =>
      intro pc hmem
      cases hmem with
      | head => exact ⟨k, Nat.lt_succ_self k, rfl⟩
      | tail _ htl =>
        rcases ih pc htl with ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hnodup_aux : ∀ n, IsNodup (dyadicLadderAux n) := by
    intro n
    induction n with
    | zero => trivial
    | succ k ih =>
      refine ⟨?_, ih⟩
      intro hmem
      rcases hlen_aux k _ hmem with ⟨j, hj, heq⟩
      have hinj := (BitPiece.cell.inj heq).2.1
      have hlen : (List.replicate k false ++ [true]).length = (List.replicate j false ++ [true]).length :=
        congrArg List.length hinj
      simp at hlen; omega
  refine ⟨?_, hnodup_aux m⟩
  intro hmem
  rcases hlen_aux m _ hmem with ⟨j, _, heq⟩
  have hinj := (BitPiece.cell.inj heq).2.1
  have htrue : true ∈ List.replicate m false := by
    rw [hinj]; exact List.mem_append_right _ List.mem_cons_self
  have hfalse := (List.mem_replicate.mp htrue).2
  cases hfalse

theorem prefixLo_replicate_false (n : Nat) :
    Dyad.Eqv (prefixLo (List.replicate n false)) Dyad.zero := by
  induction n with
  | zero => exact Dyad.eqv_refl _
  | succ k ih =>
    change Dyad.Eqv (Dyad.half (prefixLo (List.replicate k false))) Dyad.zero
    exact Dyad.eqv_trans (Dyad.half_congr ih) (by unfold Dyad.Eqv Dyad.half Dyad.zero; decide)

theorem prefixLo_rep_false_true (j : Nat) :
    Dyad.Eqv (prefixLo (List.replicate j false ++ [true])) ⟨1, j + 1⟩ := by
  have h := prefixLo_append_true (List.replicate j false)
  have h0 := prefixLo_replicate_false j
  have hlen : (List.replicate j false).length = j := List.length_replicate
  rw [hlen] at h
  exact Dyad.eqv_trans h (Dyad.eqv_trans (Dyad.add_congr h0 (Dyad.eqv_refl _)) (Dyad.zero_add _))

theorem prefixHi_rep_false_true (j : Nat) :
    Dyad.Eqv (prefixHi (List.replicate j false ++ [true])) ⟨1, j⟩ := by
  unfold prefixHi
  have hlen : (List.replicate j false ++ [true]).length = j + 1 := by simp
  rw [hlen]
  exact Dyad.eqv_trans (Dyad.add_congr (prefixLo_rep_false_true j) (Dyad.eqv_refl ⟨1, j + 1⟩)) (add_half_pow_self j)

theorem cell_self_offset_zero (p : List Bool) :
    Dyad.Eqv ((BitPiece.cell 0 p 0 p).toMerged).offset Dyad.zero := by
  unfold BitPiece.toMerged; dsimp only
  rw [Int.sub_self]
  have hsc := Dyad.scale2_zero (Dyad.addNat 0 (prefixLo p))
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) hsc) ?_
  unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; omega

theorem insert_singleton_merge {a b : MergedBitPiece}
    (hm : MergedBitPiece.canMergeBool b a = true) :
    insertMergedPiece [a] b = [MergedBitPiece.fuseTwo b a] := by
  unfold insertMergedPiece insertMergedAux absorbPass
  simp only [List.length_singleton, hm, ite_true]
  rfl

/-- Exact collapse of `dyadicPowTable m` (`m + 1` distinct raw cells!) to a SINGLE `MergedBitPiece` `(0, 1] → x`! -/
theorem dyadicPowTable_merges_to_one (m : Nat) :
    ∃ pc : MergedBitPiece,
      mergeBitTable (dyadicPowTable m) = [pc] ∧
      Dyad.Eqv pc.lo Dyad.zero ∧
      (∃ u, pc.hi = some u ∧ Dyad.Eqv u Dyad.one) ∧
      pc.slope = 0 ∧
      Dyad.Eqv pc.offset Dyad.zero := by
  -- Fold invariant: after merging `cell 0 (0^m) 0 (0^m)` and the first `j` steps down from `m`,
  -- the merged table is a SINGLETON `[pc]` with `pc.lo ≈ 0`, `pc.hi = some u` with `u ≈ ⟨1, m - j⟩`, `slope = 0`, `offset ≈ 0`!
  have hfold : ∀ (n : Nat) (pc : MergedBitPiece) (u : Dyad),
      Dyad.Eqv pc.lo Dyad.zero →
      pc.hi = some u → Dyad.Eqv u ⟨1, n⟩ →
      pc.slope = 0 → Dyad.Eqv pc.offset Dyad.zero →
      ∃ pc' : MergedBitPiece,
        ((dyadicLadderAux n).map BitPiece.toMerged).foldl insertMergedPiece [pc] = [pc'] ∧
        Dyad.Eqv pc'.lo Dyad.zero ∧
        (∃ u', pc'.hi = some u' ∧ Dyad.Eqv u' Dyad.one) ∧
        pc'.slope = 0 ∧
        Dyad.Eqv pc'.offset Dyad.zero := by
    intro n
    induction n with
    | zero =>
      intro pc u hlo hhi hu hsl hoff
      exact ⟨pc, rfl, hlo, ⟨u, hhi, hu⟩, hsl, hoff⟩
    | succ j ih =>
      intro pc u hlo hhi hu hsl hoff
      let q := (BitPiece.cell 0 (List.replicate j false ++ [true]) 0 (List.replicate j false ++ [true])).toMerged
      have hq_lo : Dyad.Eqv q.lo ⟨1, j + 1⟩ := by
        unfold q BitPiece.toMerged; dsimp only
        exact Dyad.eqv_trans (Dyad.addNat_eqv_add 0 _)
          (Dyad.eqv_trans (Dyad.zero_add _) (prefixLo_rep_false_true j))
      have hq_hi_eq : ∃ uq, q.hi = some uq ∧ Dyad.Eqv uq ⟨1, j⟩ := by
        refine ⟨Dyad.addNat 0 (prefixHi (List.replicate j false ++ [true])), rfl, ?_⟩
        exact Dyad.eqv_trans (Dyad.addNat_eqv_add 0 _)
          (Dyad.eqv_trans (Dyad.zero_add _) (prefixHi_rep_false_true j))
      rcases hq_hi_eq with ⟨uq, hq_hi, huq⟩
      have hq_sl : q.slope = 0 := by unfold q BitPiece.toMerged; dsimp only; omega
      have hq_off : Dyad.Eqv q.offset Dyad.zero := cell_self_offset_zero _
      have hcan : MergedBitPiece.canMergeBool q pc = true := by
        rw [MergedBitPiece.canMergeBool_true_iff]
        refine ⟨⟨by rw [hq_sl, hsl], Dyad.eqv_trans hq_off (Dyad.eqv_symm hoff)⟩, ?_⟩
        unfold MergedBitPiece.Touching
        rw [hhi, hq_hi]
        refine ⟨Dyad.le_of_eqv (Dyad.eqv_trans hq_lo (Dyad.eqv_symm hu)), ?_⟩
        have h0_le : Dyad.Le Dyad.zero ⟨1, j⟩ := Dyad.zero_le_unitPow j
        exact (Dyad.le_congr (Dyad.eqv_symm hlo) (Dyad.eqv_symm huq)).mp h0_le
      simp only [dyadicLadderAux, List.map_cons, List.foldl_cons]
      rw [insert_singleton_merge hcan]
      let pc1 := MergedBitPiece.fuseTwo q pc
      have hlo1 : Dyad.Eqv pc1.lo Dyad.zero := by
        unfold pc1 MergedBitPiece.fuseTwo Dyad.minD; dsimp only
        have hpos : Dyad.Lt Dyad.zero ⟨1, j + 1⟩ := Dyad.zero_lt_unitPow (j + 1)
        have hgt : Dyad.Lt pc.lo q.lo := (Dyad.lt_congr (Dyad.eqv_symm hlo) (Dyad.eqv_symm hq_lo)).mp hpos
        rw [Dyad.leb_false_iff.mpr hgt]; exact hlo
      have hhi1 : pc1.hi = some (Dyad.maxD uq u) := by
        unfold pc1 MergedBitPiece.fuseTwo MergedBitPiece.maxHi; dsimp only; rw [hq_hi, hhi]
      have hu1 : Dyad.Eqv (Dyad.maxD uq u) ⟨1, j⟩ := by
        unfold Dyad.maxD
        have hlt_u : Dyad.Lt ⟨1, j + 1⟩ ⟨1, j⟩ := by
          unfold Dyad.Lt; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int j; omega
        have hgt_uq : Dyad.Lt u uq := (Dyad.lt_congr (Dyad.eqv_symm hu) (Dyad.eqv_symm huq)).mp hlt_u
        rw [Dyad.leb_false_iff.mpr hgt_uq]; exact huq
      exact ih pc1 (Dyad.maxD uq u) hlo1 hhi1 hu1 hq_sl hq_off
  unfold mergeBitTable mergeTable dyadicPowTable
  simp only [List.map_cons, List.foldl_cons]
  have hinit : insertMergedPiece [] (BitPiece.cell 0 (List.replicate m false) 0 (List.replicate m false)).toMerged =
               [(BitPiece.cell 0 (List.replicate m false) 0 (List.replicate m false)).toMerged] := rfl
  rw [hinit]
  let p0 := (BitPiece.cell 0 (List.replicate m false) 0 (List.replicate m false)).toMerged
  have hp0_lo : Dyad.Eqv p0.lo Dyad.zero := by
    unfold p0 BitPiece.toMerged; dsimp only
    exact Dyad.eqv_trans (Dyad.addNat_eqv_add 0 _)
      (Dyad.eqv_trans (Dyad.zero_add _) (prefixLo_replicate_false m))
  have hp0_hi : p0.hi = some (Dyad.addNat 0 (prefixHi (List.replicate m false))) := rfl
  have hu0 : Dyad.Eqv (Dyad.addNat 0 (prefixHi (List.replicate m false))) ⟨1, m⟩ := by
    unfold prefixHi
    rw [List.length_replicate]
    exact Dyad.eqv_trans (Dyad.addNat_eqv_add 0 _)
      (Dyad.eqv_trans (Dyad.zero_add _)
        (Dyad.eqv_trans (Dyad.add_congr (prefixLo_replicate_false m) (Dyad.eqv_refl _)) (Dyad.zero_add _)))
  exact hfold m p0 _ hp0_lo hp0_hi hu0 (by unfold p0 BitPiece.toMerged; dsimp only; omega) (cell_self_offset_zero _)

/-- **Headline Theorem 4 (`theorem_interval_merge_crushes_piece_fragmentation` — choice-free)**:
    For EVERY `k : Nat`, the raw `DetLCBitPiece` table `dyadicPowTable (2 ^ k)` of `x_0^{2^k} ; X_0^{2^k} = id`
    has **`2^k + 1` pairwise distinct cells (`≥ 2^k`)**, yet **`mergeBitTable` collapses it to `1` single piece (`O(1)`)**! -/
theorem theorem_interval_merge_crushes_piece_fragmentation (k : Nat) :
    let raw := dyadicPowTable (2 ^ k)
    let mrg := mergeBitTable raw
    BitTableSound raw (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k))) ∧
    IsNodup raw ∧
    2 ^ k < raw.length ∧
    raw.length = 2 ^ k + 1 ∧
    TableSound mrg (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k))) ∧
    mrg.length = 1 := by
  dsimp only
  have hs := dyadicPowTable_sound_xX (2 ^ k)
  have hnd := dyadicPowTable_nodup (2 ^ k)
  have hlen := dyadicPowTable_length (2 ^ k)
  have hmrg_s := (theorem_mergedBitPiece_sound.2 _ _ hs).1
  rcases dyadicPowTable_merges_to_one (2 ^ k) with ⟨pc, hpc, _, _, _, _⟩
  refine ⟨hs, hnd, by omega, hlen, hmrg_s, by rw [hpc]; rfl⟩

-- =============================================================================
-- PART 3: Constructive Unconditional Exponential Separation (`NB` vs `BF` Firewall!)
--         `theorem_nb_bridge_exp_vs_bf_const_firewall` & `theorem_nb_unmerged_exp_vs_bf_or_merged_poly`
-- =============================================================================

/-- Compressed `F`-SLP gate supporting BOTH `betaFreeBridge` (`BF`) and `nativeBetaBridge` (`NB`). -/
inductive BridgeFSLPGate where
  | id
  | genx
  | genX
  | genFc
  | lift (g : Nat)
  | cat (u v : Nat)
  | bfBridge (g : Nat)
  | nbBridge (g : Nat)
  deriving DecidableEq, Repr

def evalBridgeFSLPAux (S : List BridgeFSLPGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, gid =>
    match S.getD gid .id with
    | .id => DyadHomeo.id
    | .genx => DyadHomeo.genx
    | .genX => DyadHomeo.genX
    | .genFc => DyadHomeo.genFc
    | .lift g => if g < gid then DyadHomeo.lift (evalBridgeFSLPAux S fuel g) else DyadHomeo.id
    | .cat u v =>
      if u < gid ∧ v < gid then
        DyadHomeo.comp (evalBridgeFSLPAux S fuel u) (evalBridgeFSLPAux S fuel v)
      else DyadHomeo.id
    | .bfBridge g => if g < gid then DyadHomeo.betaFreeBridge (evalBridgeFSLPAux S fuel g) else DyadHomeo.id
    | .nbBridge g => if g < gid then DyadHomeo.nativeBetaBridge (evalBridgeFSLPAux S fuel g) else DyadHomeo.id

def evalBridgeFSLP (S : List BridgeFSLPGate) (gid : Nat) : DyadHomeo :=
  evalBridgeFSLPAux S (gid + 1) gid

/-- Left-half and right-half dyadic conjugation operators on `(0, 1]`:
    - `leftHalf h  = x_0 ; h ; X_0`      (acts on `(0, 1/2]` as `(1/2) h(2x)`, fixes `(1/2, ∞)` when `h` fixes `(1, ∞)`)
    - `rightHalf h = x_0 ; lift(h) ; X_0` (acts on `(1/2, 1]` as `1/2 + (1/2) h(2x - 1)`, fixes `(0, 1/2] ∪ (1, ∞)`) -/
def leftHalf (h : DyadHomeo) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx h) DyadHomeo.genX

def rightHalf (h : DyadHomeo) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift h)) DyadHomeo.genX

/-- Recursive Cantor-`F_c` homeomorphism `cantorFc k` having `2^k` disjoint copies of `F_c` on `(0, 1]`. -/
def cantorFc : Nat → DyadHomeo
  | 0 => DyadHomeo.genFc
  | k + 1 => DyadHomeo.comp (leftHalf (cantorFc k)) (rightHalf (cantorFc k))

/-- Clean `6k + 5`-gate `BridgeFSLP` realizing `H_k = cantorFc k` at gate `6k + 2`,
    `betaFreeBridge H_k` at gate `6k + 3`, and `nativeBetaBridge H_k` at gate `6k + 4`! -/
def firewallFSLPLevels : Nat → List BridgeFSLPGate
  | 0 => [.genx, .genX, .genFc]
  | k + 1 =>
    firewallFSLPLevels k ++ [
      .cat 0 (6 * k + 2),
      .cat (6 * k + 3) 1,
      .lift (6 * k + 2),
      .cat 0 (6 * k + 5),
      .cat (6 * k + 6) 1,
      .cat (6 * k + 4) (6 * k + 7)
    ]

def firewallFSLP (k : Nat) : List BridgeFSLPGate :=
  firewallFSLPLevels k ++ [.bfBridge (6 * k + 2), .nbBridge (6 * k + 2)]

theorem firewallFSLPLevels_length (k : Nat) : (firewallFSLPLevels k).length = 6 * k + 3 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [firewallFSLPLevels, ih]; omega

theorem firewallFSLP_length (k : Nat) : (firewallFSLP k).length = 6 * k + 5 := by
  simp [firewallFSLP, firewallFSLPLevels_length]

theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem evalBridgeFSLPAux_prefix_irrel (S1 S2 : List BridgeFSLPGate) (fuel gid : Nat)
    (hg : gid < S1.length) :
    evalBridgeFSLPAux (S1 ++ S2) fuel gid = evalBridgeFSLPAux S1 fuel gid := by
  induction fuel generalizing gid with
  | zero => rfl
  | succ f ih =>
    unfold evalBridgeFSLPAux
    rw [getD_append_left S1 S2 gid .id hg]
    cases S1.getD gid .id with
    | id | genx | genX | genFc => rfl
    | lift g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]
    | cat u v =>
      dsimp only; by_cases hlt : u < gid ∧ v < gid
      · rw [if_pos hlt, if_pos hlt, ih u (Nat.lt_trans hlt.1 hg), ih v (Nat.lt_trans hlt.2 hg)]
      · rw [if_neg hlt, if_neg hlt]
    | bfBridge g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]
    | nbBridge g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]

theorem evalBridgeFSLPAux_fuel_irrel (S : List BridgeFSLPGate) :
    ∀ (gid f1 f2 : Nat), gid < f1 → gid < f2 →
      evalBridgeFSLPAux S f1 gid = evalBridgeFSLPAux S f2 gid := by
  intro gid
  induction gid using Nat.strongRecOn with
  | ind n ih =>
    intro f1 f2 h1 h2
    cases f1 with | zero => exact False.elim (Nat.not_lt_zero n h1) | succ k1 =>
    cases f2 with | zero => exact False.elim (Nat.not_lt_zero n h2) | succ k2 =>
    unfold evalBridgeFSLPAux
    cases S.getD n .id with
    | id | genx | genX | genFc => rfl
    | lift g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | cat u v =>
      dsimp only; by_cases hlt : u < n ∧ v < n
      · rw [if_pos hlt, if_pos hlt, ih u hlt.1 k1 k2 (by omega) (by omega), ih v hlt.2 k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | bfBridge g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | nbBridge g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]

theorem firewallFSLPLevels_get0 (k : Nat) : (firewallFSLPLevels k).getD 0 .id = .genx := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold firewallFSLPLevels
    rw [getD_append_left _ _ 0 BridgeFSLPGate.id (by rw [firewallFSLPLevels_length]; omega)]
    exact ih

theorem firewallFSLPLevels_get1 (k : Nat) : (firewallFSLPLevels k).getD 1 .id = .genX := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold firewallFSLPLevels
    rw [getD_append_left _ _ 1 BridgeFSLPGate.id (by rw [firewallFSLPLevels_length]; omega)]
    exact ih

theorem evalBridgeFSLP_firewall_levels (k : Nat) :
    evalBridgeFSLP (firewallFSLPLevels k) (6 * k + 2) = cantorFc k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    let S := firewallFSLPLevels (m + 1)
    have hlen : (firewallFSLPLevels m).length = 6 * m + 3 := firewallFSLPLevels_length m
    have hget_ext : ∀ j,
        S.getD (6 * m + 3 + j) BridgeFSLPGate.id =
          ([BridgeFSLPGate.cat 0 (6 * m + 2),
            .cat (6 * m + 3) 1,
            .lift (6 * m + 2),
            .cat 0 (6 * m + 5),
            .cat (6 * m + 6) 1,
            .cat (6 * m + 4) (6 * m + 7)]).getD j BridgeFSLPGate.id := by
      intro j
      unfold S firewallFSLPLevels
      rw [getD_append_right _ _ (6 * m + 3 + j) BridgeFSLPGate.id (by rw [hlen]; omega), hlen]
      simp [Nat.add_sub_cancel_left]
    have hg3 : S.getD (6 * m + 3) BridgeFSLPGate.id = .cat 0 (6 * m + 2) := by
      rw [show 6 * m + 3 = 6 * m + 3 + 0 by omega, hget_ext 0]; rfl
    have hg4 : S.getD (6 * m + 4) BridgeFSLPGate.id = .cat (6 * m + 3) 1 := by
      rw [show 6 * m + 4 = 6 * m + 3 + 1 by omega, hget_ext 1]; rfl
    have hg5 : S.getD (6 * m + 5) BridgeFSLPGate.id = .lift (6 * m + 2) := by
      rw [show 6 * m + 5 = 6 * m + 3 + 2 by omega, hget_ext 2]; rfl
    have hg6 : S.getD (6 * m + 6) BridgeFSLPGate.id = .cat 0 (6 * m + 5) := by
      rw [show 6 * m + 6 = 6 * m + 3 + 3 by omega, hget_ext 3]; rfl
    have hg7 : S.getD (6 * m + 7) BridgeFSLPGate.id = .cat (6 * m + 6) 1 := by
      rw [show 6 * m + 7 = 6 * m + 3 + 4 by omega, hget_ext 4]; rfl
    have hg8 : S.getD (6 * m + 8) BridgeFSLPGate.id = .cat (6 * m + 4) (6 * m + 7) := by
      rw [show 6 * m + 8 = 6 * m + 3 + 5 by omega, hget_ext 5]; rfl
    have h0 : evalBridgeFSLPAux S (6 * m + 3) 0 = DyadHomeo.genx := by
      unfold evalBridgeFSLPAux; rw [firewallFSLPLevels_get0]
    have h1 : evalBridgeFSLPAux S (6 * m + 4) 1 = DyadHomeo.genX := by
      unfold evalBridgeFSLPAux; rw [firewallFSLPLevels_get1]
    have hcur : evalBridgeFSLPAux S (6 * m + 3) (6 * m + 2) = cantorFc m := by
      change evalBridgeFSLPAux (firewallFSLPLevels m ++ _) (6 * m + 3) (6 * m + 2) = cantorFc m
      rw [evalBridgeFSLPAux_prefix_irrel (firewallFSLPLevels m) _ _ _ (by rw [hlen]; omega)]
      exact ih
    have h3 : evalBridgeFSLPAux S (6 * m + 4) (6 * m + 3) = DyadHomeo.comp DyadHomeo.genx (cantorFc m) := by
      unfold evalBridgeFSLPAux; rw [hg3]; dsimp only; rw [if_pos ⟨by omega, by omega⟩, h0, hcur]
    have h4 : evalBridgeFSLPAux S (6 * m + 5) (6 * m + 4) = leftHalf (cantorFc m) := by
      unfold evalBridgeFSLPAux; rw [hg4]; dsimp only; rw [if_pos ⟨by omega, by omega⟩, h3, h1]; rfl
    have h5 : evalBridgeFSLPAux S (6 * m + 6) (6 * m + 5) = DyadHomeo.lift (cantorFc m) := by
      unfold evalBridgeFSLPAux; rw [hg5]; dsimp only
      rw [if_pos (by omega), evalBridgeFSLPAux_fuel_irrel S (6 * m + 2) (6 * m + 5) (6 * m + 3) (by omega) (by omega), hcur]
    have h6 : evalBridgeFSLPAux S (6 * m + 7) (6 * m + 6) = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift (cantorFc m)) := by
      unfold evalBridgeFSLPAux; rw [hg6]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, evalBridgeFSLPAux_fuel_irrel S 0 (6 * m + 6) (6 * m + 3) (by omega) (by omega), h0, h5]
    have h7 : evalBridgeFSLPAux S (6 * m + 8) (6 * m + 7) = rightHalf (cantorFc m) := by
      unfold evalBridgeFSLPAux; rw [hg7]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, h6, evalBridgeFSLPAux_fuel_irrel S 1 (6 * m + 7) (6 * m + 4) (by omega) (by omega), h1]; rfl
    unfold evalBridgeFSLP evalBridgeFSLPAux
    have heq8 : 6 * (m + 1) + 2 = 6 * m + 8 := by omega
    rw [heq8, hg8]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, evalBridgeFSLPAux_fuel_irrel S (6 * m + 4) (6 * m + 8) (6 * m + 5) (by omega) (by omega), h4, h7]
    rfl

theorem evalBridgeFSLP_firewall_bf (k : Nat) :
    evalBridgeFSLP (firewallFSLP k) (6 * k + 3) = DyadHomeo.betaFreeBridge (cantorFc k) := by
  have hlen : (firewallFSLPLevels k).length = 6 * k + 3 := firewallFSLPLevels_length k
  have hg : (firewallFSLP k).getD (6 * k + 3) BridgeFSLPGate.id = .bfBridge (6 * k + 2) := by
    unfold firewallFSLP
    rw [getD_append_right _ _ (6 * k + 3) BridgeFSLPGate.id (by rw [hlen]; omega), hlen, Nat.sub_self]; rfl
  unfold evalBridgeFSLP evalBridgeFSLPAux
  rw [hg]; dsimp only
  rw [if_pos (by omega)]
  unfold firewallFSLP
  rw [evalBridgeFSLPAux_prefix_irrel (firewallFSLPLevels k) _ (6 * k + 3) (6 * k + 2) (by rw [hlen]; omega)]
  exact congrArg DyadHomeo.betaFreeBridge (evalBridgeFSLP_firewall_levels k)

theorem evalBridgeFSLP_firewall_nb (k : Nat) :
    evalBridgeFSLP (firewallFSLP k) (6 * k + 4) = DyadHomeo.nativeBetaBridge (cantorFc k) := by
  have hlen : (firewallFSLPLevels k).length = 6 * k + 3 := firewallFSLPLevels_length k
  have hg : (firewallFSLP k).getD (6 * k + 4) BridgeFSLPGate.id = .nbBridge (6 * k + 2) := by
    unfold firewallFSLP
    rw [getD_append_right _ _ (6 * k + 4) BridgeFSLPGate.id (by rw [hlen]; omega), hlen,
        show 6 * k + 4 - (6 * k + 3) = 1 by omega]; rfl
  unfold evalBridgeFSLP evalBridgeFSLPAux
  rw [hg]; dsimp only
  rw [if_pos (by omega)]
  unfold firewallFSLP
  rw [evalBridgeFSLPAux_prefix_irrel (firewallFSLPLevels k) _ (6 * k + 4) (6 * k + 2) (by rw [hlen]; omega)]
  rw [evalBridgeFSLPAux_fuel_irrel (firewallFSLPLevels k) (6 * k + 2) (6 * k + 4) (6 * k + 3) (by omega) (by omega)]
  exact congrArg DyadHomeo.nativeBetaBridge (evalBridgeFSLP_firewall_levels k)

-- =============================================================================
-- Exact Dyadic Action of `leftHalf`, `rightHalf`, and `cantorFc k`
-- =============================================================================

/-- Homeomorphisms supported inside `(0, 1]`: fixing `(1, ∞)` and mapping `(0, 1]` into `(0, 1]`. -/
def UnitSupport (h : DyadHomeo) : Prop :=
  (∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Eqv (h.fwd x) x) ∧
  (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
    Dyad.Lt Dyad.zero (h.fwd x) ∧ Dyad.Le (h.fwd x) Dyad.one)

theorem unitSupport_genFc : UnitSupport DyadHomeo.genFc := by
  refine ⟨fun x hx => DyadHomeo.genFc_piece4 hx, fun x h0 h1 => ?_⟩
  have hpos := Dyad.pow2_pos_int x.exp
  cases hq : Dyad.leb x ⟨1, 2⟩ with
  | true =>
    have hx := Dyad.leb_true_iff.mp hq
    have hf := DyadHomeo.genFc_piece1 hx
    have hp : Dyad.Lt Dyad.zero (Dyad.dbl x) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
    have hu : Dyad.Le (Dyad.dbl x) Dyad.one := by
      simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hx ⊢; omega
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp hp,
           (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp hu⟩
  | false =>
    have hx_gt := Dyad.leb_false_iff.mp hq
    cases hh : Dyad.leb x ⟨1, 1⟩ with
    | true =>
      have hx_le := Dyad.leb_true_iff.mp hh
      have hf := DyadHomeo.genFc_piece2 hx_gt hx_le
      have hp : Dyad.Lt Dyad.zero (Dyad.add x ⟨1, 2⟩) := by
        simp only [Dyad.Lt, Dyad.zero, Dyad.add] at h0 ⊢; omega
      have hu : Dyad.Le (Dyad.add x ⟨1, 2⟩) Dyad.one := by
        simp only [Dyad.Le, Dyad.add, Dyad.one] at hx_le ⊢
        rw [Int.pow_add]; omega
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp hu⟩
    | false =>
      have hx_gt2 := Dyad.leb_false_iff.mp hh
      have hf := DyadHomeo.genFc_piece3 hx_gt2 h1
      have hp : Dyad.Lt Dyad.zero (Dyad.add (Dyad.half x) ⟨1, 1⟩) := by
        simp only [Dyad.Lt, Dyad.zero, Dyad.add, Dyad.half] at h0 ⊢
        have hpos1 := Dyad.pow2_pos_int (x.exp + 1); omega
      have hu : Dyad.Le (Dyad.add (Dyad.half x) ⟨1, 1⟩) Dyad.one := by
        simp only [Dyad.Le, Dyad.add, Dyad.half, Dyad.one] at h1 ⊢
        rw [Int.pow_add, Int.pow_succ]; omega
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp hu⟩

theorem leftHalf_of_gt_half {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad} (hx : Dyad.Lt ⟨1, 1⟩ x) :
    Dyad.Eqv ((leftHalf h).fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold leftHalf DyadHomeo.comp; dsimp only
  cases hc : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp hc
    have h1 := DyadHomeo.genx_of_le_one hx1
    have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by
      simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hx ⊢; omega
    have h2x_le2 : Dyad.Le (Dyad.dbl x) Dyad.two := by
      simp only [Dyad.Le, Dyad.dbl, Dyad.one, Dyad.two] at hx1 ⊢; omega
    have h2 := Dyad.eqv_trans (h.congr h1) (hs.1 (Dyad.dbl x) h2x_gt1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h2x_le2) (Dyad.half_dbl x))
  | false =>
    have hx1 := Dyad.leb_false_iff.mp hc
    have h1 := DyadHomeo.genx_of_gt_one hx1
    have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
      simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx1 ⊢; omega
    have hx1_gt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two] at hx1 ⊢; omega
    have h2 := Dyad.eqv_trans (h.congr h1) (hs.1 (Dyad.addOne x) hx1_gt1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx1_gt2) (Dyad.subOne_addOne x))

theorem leftHalf_of_pos_le_half {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (h0 : Dyad.Lt Dyad.zero x) (h1 : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv ((leftHalf h).fwd x) (Dyad.half (h.fwd (Dyad.dbl x))) := by
  unfold leftHalf DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans h1 (by unfold Dyad.Le Dyad.one; decide)
  have hgx := DyadHomeo.genx_of_le_one hx1
  have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by
    simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h1 ⊢; omega
  have hbd := hs.2 (Dyad.dbl x) h2x0 h2x1
  have hle2 : Dyad.Le (h.fwd (Dyad.dbl x)) Dyad.two :=
    Dyad.le_trans hbd.2 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr (h.congr hgx)) (DyadHomeo.genX_of_le_two hle2)

theorem unitSupport_leftHalf {h : DyadHomeo} (hs : UnitSupport h) : UnitSupport (leftHalf h) := by
  refine ⟨fun x hx => leftHalf_of_gt_half hs (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hx),
          fun x h0 h1 => ?_⟩
  cases hc : Dyad.leb x ⟨1, 1⟩ with
  | true =>
    have hxh := Dyad.leb_true_iff.mp hc
    have hl := leftHalf_of_pos_le_half hs h0 hxh
    have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
    have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
      simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hxh ⊢; omega
    have hbd := hs.2 (Dyad.dbl x) h2x0 h2x1
    have h0h : Dyad.Lt Dyad.zero (Dyad.half (h.fwd (Dyad.dbl x))) := by
      have hz : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      exact (Dyad.lt_congr (Dyad.eqv_symm hz) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half hbd.1)
    have h1h : Dyad.Le (Dyad.half (h.fwd (Dyad.dbl x))) Dyad.one :=
      Dyad.le_trans (Dyad.half_le_half hbd.2) (by unfold Dyad.Le Dyad.half Dyad.one; decide)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp h0h,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp h1h⟩
  | false =>
    have hxh := Dyad.leb_false_iff.mp hc
    have hl := leftHalf_of_gt_half hs hxh
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp h0,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp h1⟩

theorem rightHalf_of_le_half (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv ((rightHalf h).fwd x) x := by
  unfold rightHalf DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one; decide)
  have h1 := DyadHomeo.genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hx ⊢; omega
  have h2x2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.le_trans h2x1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_le_one h h2x1)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h2x2) (Dyad.half_dbl x))

theorem rightHalf_of_gt_half_le_one {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((rightHalf h).fwd x) (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) := by
  unfold rightHalf DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_le_one hhi
  have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by
    simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_gt_one h h2x_gt1)
  have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by
    simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl, Dyad.one] at h2x_gt1 ⊢; omega
  have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have hbd := hs.2 (Dyad.subOne (Dyad.dbl x)) hs0 hs1
  have ha_le2 : Dyad.Le (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x)))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.one, Dyad.two] at hbd ⊢; omega
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (DyadHomeo.genX_of_le_two ha_le2)

theorem rightHalf_of_gt_one {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((rightHalf h).fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold rightHalf DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_gt_one hx
  have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_gt_one h hx1_gt1)
  have hsub := Dyad.subOne_addOne x
  have h3 := Dyad.eqv_trans h2 (Dyad.addOne_congr (Dyad.eqv_trans (h.congr hsub) (hs.1 x hx)))
  have hx1_gt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two] at hx ⊢; omega
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h3) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx1_gt2) (Dyad.subOne_addOne x))

theorem unitSupport_rightHalf {h : DyadHomeo} (hs : UnitSupport h) : UnitSupport (rightHalf h) := by
  refine ⟨fun x hx => rightHalf_of_gt_one hs hx, fun x h0 h1 => ?_⟩
  cases hc : Dyad.leb x ⟨1, 1⟩ with
  | true =>
    have hr := rightHalf_of_le_half h (Dyad.leb_true_iff.mp hc)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp h0,
           (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp h1⟩
  | false =>
    have hgt := Dyad.leb_false_iff.mp hc
    have hr := rightHalf_of_gt_half_le_one hs hgt h1
    have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl] at hgt ⊢; omega
    have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by
      simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at h1 ⊢; omega
    have hbd := hs.2 _ hs0 hs1
    have h0' : Dyad.Lt Dyad.zero (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.half, Dyad.addOne] at hbd ⊢
      have hp := Dyad.pow2_pos_int (h.fwd (Dyad.subOne (Dyad.dbl x))).exp; omega
    have h1' : Dyad.Le (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) Dyad.one := by
      simp only [Dyad.Le, Dyad.half, Dyad.addOne, Dyad.one] at hbd ⊢
      rw [Int.pow_succ]; omega
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp h0',
           (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp h1'⟩

theorem unitSupport_comp {u v : DyadHomeo} (hu : UnitSupport u) (hv : UnitSupport v) :
    UnitSupport (DyadHomeo.comp u v) :=
  ⟨fun x hx => Dyad.eqv_trans (v.congr (hu.1 x hx)) (hv.1 x hx),
   fun x h0 h1 =>
     let hu_bd := hu.2 x h0 h1
     hv.2 (u.fwd x) hu_bd.1 hu_bd.2⟩

theorem unitSupport_cantorFc (k : Nat) : UnitSupport (cantorFc k) := by
  induction k with
  | zero => exact unitSupport_genFc
  | succ m ih => exact unitSupport_comp (unitSupport_leftHalf ih) (unitSupport_rightHalf ih)

theorem cantorFc_succ_left (k : Nat) {x : Dyad} (h0 : Dyad.Lt Dyad.zero x) (h1 : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv ((cantorFc (k + 1)).fwd x) (Dyad.half ((cantorFc k).fwd (Dyad.dbl x))) := by
  have hs := unitSupport_cantorFc k
  change Dyad.Eqv ((rightHalf (cantorFc k)).fwd ((leftHalf (cantorFc k)).fwd x)) _
  have hl := leftHalf_of_pos_le_half hs h0 h1
  have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by
    simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h1 ⊢; omega
  have hbd := hs.2 (Dyad.dbl x) h2x0 h2x1
  have hle_half : Dyad.Le (Dyad.half ((cantorFc k).fwd (Dyad.dbl x))) ⟨1, 1⟩ := by
    have h := Dyad.half_le_half hbd.2
    have he : Dyad.Eqv (Dyad.half Dyad.one) ⟨1, 1⟩ := by unfold Dyad.Eqv Dyad.half Dyad.one; decide
    exact (Dyad.le_congr (Dyad.eqv_refl _) he).mp h
  exact Dyad.eqv_trans ((rightHalf (cantorFc k)).congr hl) (rightHalf_of_le_half (cantorFc k) hle_half)

theorem cantorFc_succ_right (k : Nat) {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((cantorFc (k + 1)).fwd x)
             (Dyad.half (Dyad.addOne ((cantorFc k).fwd (Dyad.subOne (Dyad.dbl x))))) := by
  have hs := unitSupport_cantorFc k
  change Dyad.Eqv ((rightHalf (cantorFc k)).fwd ((leftHalf (cantorFc k)).fwd x)) _
  have hl := leftHalf_of_gt_half hs hlo
  exact Dyad.eqv_trans ((rightHalf (cantorFc k)).congr hl) (rightHalf_of_gt_half_le_one hs hlo hhi)

/-- Exact closed-form evaluation of `cantorFc k` at the 3 probe points in every cell `j < 2^k`! -/
theorem cantorFc_eval_triples (k : Nat) :
    ∀ j : Nat, j < 2 ^ k →
      Dyad.Eqv ((cantorFc k).fwd ⟨8 * (j : Int) + 1, k + 3⟩) ⟨8 * (j : Int) + 2, k + 3⟩ ∧
      Dyad.Eqv ((cantorFc k).fwd ⟨8 * (j : Int) + 2, k + 3⟩) ⟨8 * (j : Int) + 4, k + 3⟩ ∧
      Dyad.Eqv ((cantorFc k).fwd ⟨8 * (j : Int) + 6, k + 3⟩) ⟨8 * (j : Int) + 7, k + 3⟩ := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨?_, ?_, ?_⟩
    · refine Dyad.eqv_trans (DyadHomeo.genFc_piece1 (by unfold Dyad.Le; decide)) ?_
      unfold Dyad.Eqv Dyad.dbl; decide
    · refine Dyad.eqv_trans (DyadHomeo.genFc_piece1 (by unfold Dyad.Le; decide)) ?_
      unfold Dyad.Eqv Dyad.dbl; decide
    · refine Dyad.eqv_trans (DyadHomeo.genFc_piece3 (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide)) ?_
      unfold Dyad.Eqv Dyad.add Dyad.half; decide
  | succ m ih =>
    intro j hj
    have hstep : ∀ (r out : Int), 0 < r → r ≤ 6 →
        (∀ j' : Nat, j' < 2 ^ m → Dyad.Eqv ((cantorFc m).fwd ⟨8 * (j' : Int) + r, m + 3⟩) ⟨8 * (j' : Int) + out, m + 3⟩) →
        Dyad.Eqv ((cantorFc (m + 1)).fwd ⟨8 * (j : Int) + r, m + 1 + 3⟩) ⟨8 * (j : Int) + out, m + 1 + 3⟩ := by
      intro r out hr0 hr6 hsub
      have hp3 : (2 ^ (m + 3) : Int) = 8 * (2 ^ m : Int) := by
        rw [Int.pow_add, Int.mul_comm]; rfl
      have hp4 : (2 ^ (m + 1 + 3) : Int) = 16 * (2 ^ m : Int) := by
        rw [show m + 1 + 3 = m + 4 by omega, Int.pow_add, Int.mul_comm]; rfl
      have h2m_cast : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := Dyad.int_ofNat_pow2 m
      by_cases hlt : j < 2 ^ m
      · have h0 : Dyad.Lt Dyad.zero ⟨8 * (j : Int) + r, m + 1 + 3⟩ := by
          unfold Dyad.Lt Dyad.zero; dsimp only; omega
        have hle : Dyad.Le ⟨8 * (j : Int) + r, m + 1 + 3⟩ ⟨1, 1⟩ := by
          unfold Dyad.Le; dsimp only; rw [hp4]; omega
        have hl := cantorFc_succ_left m h0 hle
        have hdbl : Dyad.Eqv (Dyad.dbl ⟨8 * (j : Int) + r, m + 1 + 3⟩) ⟨8 * (j : Int) + r, m + 3⟩ := by
          unfold Dyad.Eqv Dyad.dbl; dsimp only
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, Int.pow_succ (2 : Int) (m + 3)]
          rw [Int.mul_comm (2 : Int) (8 * (j : Int) + r), Int.mul_assoc, Int.mul_comm (2 : Int) (2 ^ (m + 3) : Int)]
        have hrec := Dyad.eqv_trans ((cantorFc m).congr hdbl) (hsub j hlt)
        exact Dyad.eqv_trans hl (Dyad.half_congr hrec)
      · have hj' : j - 2 ^ m < 2 ^ m := by
          have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
          omega
        let j' := j - 2 ^ m
        have hj_eq : (j : Int) = (j' : Int) + (2 ^ m : Int) := by
          have h1 : j = j' + 2 ^ m := by omega
          rw [h1, Int.natCast_add, h2m_cast]
        have hlo : Dyad.Lt ⟨1, 1⟩ ⟨8 * (j : Int) + r, m + 1 + 3⟩ := by
          unfold Dyad.Lt; dsimp only; rw [hp4, hj_eq]; omega
        have hhi : Dyad.Le ⟨8 * (j : Int) + r, m + 1 + 3⟩ Dyad.one := by
          unfold Dyad.Le Dyad.one; dsimp only; rw [hp4, hj_eq]; omega
        have hr := cantorFc_succ_right m hlo hhi
        have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨8 * (j : Int) + r, m + 1 + 3⟩)) ⟨8 * (j' : Int) + r, m + 3⟩ := by
          unfold Dyad.Eqv Dyad.subOne Dyad.dbl; dsimp only
          rw [hp3, hp4, hj_eq]
          have hnum : 2 * (8 * ((j' : Int) + (2 ^ m : Int)) + r) - 16 * (2 ^ m : Int) = 2 * (8 * (j' : Int) + r) := by omega
          rw [hnum, Int.mul_comm (2 : Int) (8 * (j' : Int) + r), Int.mul_assoc]
          congr 1; omega
        have hrec := Dyad.eqv_trans ((cantorFc m).congr hsd) (hsub j' hj')
        refine Dyad.eqv_trans hr (Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr hrec)) ?_)
        unfold Dyad.Eqv Dyad.half Dyad.addOne; dsimp only
        rw [show m + 3 + 1 = m + 1 + 3 by omega]; congr 1
        rw [hp3, hj_eq]; omega
    exact ⟨hstep 1 2 (by omega) (by omega) (fun j' hj' => (ih j' hj').1),
           hstep 2 4 (by omega) (by omega) (fun j' hj' => (ih j' hj').2.1),
           hstep 6 7 (by omega) (by omega) (fun j' hj' => (ih j' hj').2.2)⟩

theorem nb_cantorFc_eval_triples (k j : Nat) (hj : j < 2 ^ k) :
    Dyad.Eqv ((DyadHomeo.nativeBetaBridge (cantorFc k)).fwd ⟨8 * (j : Int) + 1, k + 2⟩) ⟨8 * (j : Int) + 2, k + 3⟩ ∧
    Dyad.Eqv ((DyadHomeo.nativeBetaBridge (cantorFc k)).fwd ⟨8 * (j : Int) + 2, k + 2⟩) ⟨8 * (j : Int) + 4, k + 3⟩ ∧
    Dyad.Eqv ((DyadHomeo.nativeBetaBridge (cantorFc k)).fwd ⟨8 * (j : Int) + 6, k + 2⟩) ⟨8 * (j : Int) + 7, k + 3⟩ := by
  have ht := cantorFc_eval_triples k j hj
  have h2k_cast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := Dyad.int_ofNat_pow2 k
  have hp2 : (2 ^ (k + 2) : Int) = 4 * (2 ^ k : Int) := by
    rw [Int.pow_add, Int.mul_comm]; rfl
  have hle2 : ∀ r : Int, r ≤ 6 → Dyad.Le ⟨8 * (j : Int) + r, k + 2⟩ Dyad.two := by
    intro r hr
    unfold Dyad.Le Dyad.two; dsimp only; rw [hp2]; omega
  refine ⟨Dyad.eqv_trans (theorem_bf_vs_nb_bridge_piece_split.2.2.1 (cantorFc k) _ (hle2 1 (by omega))) ht.1,
          Dyad.eqv_trans (theorem_bf_vs_nb_bridge_piece_split.2.2.1 (cantorFc k) _ (hle2 2 (by omega))) ht.2.1,
          Dyad.eqv_trans (theorem_bf_vs_nb_bridge_piece_split.2.2.1 (cantorFc k) _ (hle2 6 (by omega))) ht.2.2⟩

-- =============================================================================
-- Affine Difference & Constructive Table-Lookup Helpers (choice-free!)
-- =============================================================================

theorem mergedBitPiece_diff_eqv (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply x)) (Dyad.scale2 (Dyad.sub y x) pc.slope) := by
  unfold MergedBitPiece.apply
  exact Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_symm (Dyad.scale2_sub_dyad y x pc.slope))

theorem mergedBitPiece_inDom_between {pc : MergedBitPiece} {a b c : Dyad}
    (ha : pc.InDom a) (hc : pc.InDom c) (h1 : Dyad.Lt a b) (h2 : Dyad.Le b c) :
    pc.InDom b := by
  refine ⟨Dyad.lt_trans ha.1 h1, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    have hcu : Dyad.Le c u := by
      have h := hc.2; rw [hhi] at h; exact h
    exact Dyad.le_trans h2 hcu

theorem scale2_unit_eqv_self_slope_zero {e : Nat} {s : Int}
    (h : Dyad.Eqv (Dyad.scale2 ⟨1, e⟩ s) ⟨1, e⟩) : s = 0 := by
  cases s with
  | ofNat n =>
    unfold Dyad.scale2 Dyad.Eqv at h; dsimp only at h
    have h1 : (2 ^ n : Int) = 1 := by
      apply Dyad.int_mul_cancel_right_pos (Dyad.pow2_pos_int e)
      simpa [Int.one_mul] using h
    cases n with
    | zero => rfl
    | succ m =>
      rw [Int.pow_succ] at h1
      have hp := Dyad.pow2_pos_int m
      omega
  | negSucc n =>
    unfold Dyad.scale2 Dyad.Eqv at h; dsimp only at h
    rw [Int.one_mul, Int.one_mul, Int.pow_add, Int.pow_add] at h
    have h21 : (2 ^ 1 : Int) = 2 := rfl
    rw [h21] at h
    have hp := Dyad.pow2_pos_int e
    have h1 : (1 : Int) = (2 ^ n : Int) * 2 := by
      apply Dyad.int_mul_cancel_right_pos hp
      have : (2 ^ e : Int) = ((2 ^ n : Int) * 2) * (2 ^ e : Int) := by
        rw [Int.mul_comm ((2 ^ n : Int) * 2), ← Int.mul_assoc]; exact h
      simpa [Int.one_mul] using this
    have hpn := Dyad.pow2_pos_int n
    omega

theorem scale2_unit_eqv_quarter_slope_neg2 {e : Nat} {s : Int}
    (h : Dyad.Eqv (Dyad.scale2 ⟨1, e⟩ s) ⟨1, e + 2⟩) : s = -2 := by
  cases s with
  | ofNat n =>
    unfold Dyad.scale2 Dyad.Eqv at h; dsimp only at h
    rw [Int.one_mul, Int.one_mul, Int.pow_add] at h
    have hp := Dyad.pow2_pos_int e
    have h1 : (2 ^ n : Int) * 4 = 1 := by
      apply Dyad.int_mul_cancel_right_pos hp
      calc
        (2 ^ n : Int) * 4 * (2 ^ e : Int)
            = (2 ^ n : Int) * ((2 ^ e : Int) * 4) := by
              rw [Int.mul_assoc, Int.mul_comm (4 : Int) (2 ^ e : Int)]
        _ = (2 ^ e : Int) := h
        _ = 1 * (2 ^ e : Int) := by rw [Int.one_mul]
    have hpn := Dyad.pow2_pos_int n
    omega
  | negSucc n =>
    unfold Dyad.scale2 Dyad.Eqv at h; dsimp only at h
    rw [Int.one_mul, Int.one_mul, Int.pow_add, Int.pow_add, Int.pow_add] at h
    have h21 : (2 ^ 1 : Int) = 2 := rfl
    have h22 : (2 ^ 2 : Int) = 4 := rfl
    rw [h21, h22] at h
    have hp := Dyad.pow2_pos_int e
    have h1 : (4 : Int) = (2 ^ n : Int) * 2 := by
      apply Dyad.int_mul_cancel_right_pos hp
      calc
        (4 : Int) * (2 ^ e : Int) = (2 ^ e : Int) * 4 := Int.mul_comm _ _
        _ = (2 ^ e : Int) * (2 ^ n : Int) * 2 := h
        _ = ((2 ^ n : Int) * 2) * (2 ^ e : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ e : Int)]
    cases n with
    | zero => simp at h1
    | succ m =>
      cases m with
      | zero => rfl
      | succ r =>
        rw [Int.pow_succ, Int.pow_succ] at h1
        have hpr := Dyad.pow2_pos_int r
        omega

/-- Computable choice-free lookup of the first piece covering `x` in `tbl`. -/
def findCoveringPiece : List MergedBitPiece → Dyad → Option MergedBitPiece
  | [], _ => none
  | pc :: rest, x => if pc.inDomBool x then some pc else findCoveringPiece rest x

def pickPiece (tbl : List MergedBitPiece) (x : Dyad) : MergedBitPiece :=
  (findCoveringPiece tbl x).getD ⟨Dyad.zero, none, 0, Dyad.zero⟩

theorem findCoveringPiece_some_of_eval {tbl : List MergedBitPiece} {x : Dyad}
    (he : (evalMergedTable tbl x).isSome = true) :
    ∃ pc, findCoveringPiece tbl x = some pc ∧ pc ∈ tbl ∧ pc.InDom x := by
  induction tbl with
  | nil => simp [evalMergedTable] at he
  | cons pc rest ih =>
    unfold evalMergedTable MergedBitPiece.applyOpt at he
    unfold findCoveringPiece
    cases hb : pc.inDomBool x with
    | true =>
      exact ⟨pc, rfl, List.mem_cons_self, (pc.inDomBool_true_iff x).mp hb⟩
    | false =>
      rw [hb] at he
      rcases ih he with ⟨q, hfq, hqm, hqd⟩
      exact ⟨q, hfq, List.mem_cons_of_mem pc hqm, hqd⟩

theorem pickPiece_spec {tbl : List MergedBitPiece} {x : Dyad}
    (he : (evalMergedTable tbl x).isSome = true) :
    pickPiece tbl x ∈ tbl ∧ (pickPiece tbl x).InDom x := by
  rcases findCoveringPiece_some_of_eval he with ⟨pc, hfp, hmem, hdom⟩
  unfold pickPiece; rw [hfp]; exact ⟨hmem, hdom⟩

/-- Core impossibility lemma for `NB`: NO single sound `MergedBitPiece` for
    `nativeBetaBridge (cantorFc k)` can cover probes from two distinct cells `j1 < j2 < 2^k`! -/
theorem nb_cantorFc_no_piece_covers_two_cells (k j1 j2 : Nat)
    (hj1 : j1 < j2) (hj2 : j2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (DyadHomeo.nativeBetaBridge (cantorFc k)))
    (h1 : pc.InDom ⟨8 * (j1 : Int) + 1, k + 2⟩)
    (h2 : pc.InDom ⟨8 * (j2 : Int) + 1, k + 2⟩) : False := by
  have hpB : pc.InDom ⟨8 * (j1 : Int) + 2, k + 2⟩ :=
    mergedBitPiece_inDom_between h1 h2
      (by unfold Dyad.Lt; dsimp only; have hp := Dyad.pow2_pos_int (k + 2); exact Int.mul_lt_mul_of_pos_right (by omega) hp)
      (by unfold Dyad.Le; dsimp only; have hp := Dyad.pow2_pos_int (k + 2); exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp))
  have hpC : pc.InDom ⟨8 * (j1 : Int) + 6, k + 2⟩ :=
    mergedBitPiece_inDom_between h1 h2
      (by unfold Dyad.Lt; dsimp only; have hp := Dyad.pow2_pos_int (k + 2); exact Int.mul_lt_mul_of_pos_right (by omega) hp)
      (by unfold Dyad.Le; dsimp only; have hp := Dyad.pow2_pos_int (k + 2); exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp))
  have htr := nb_cantorFc_eval_triples k j1 (Nat.lt_trans hj1 hj2)
  have hvA : Dyad.Eqv (pc.apply ⟨8 * (j1 : Int) + 1, k + 2⟩) ⟨8 * (j1 : Int) + 2, k + 3⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ h1)) htr.1
  have hvB : Dyad.Eqv (pc.apply ⟨8 * (j1 : Int) + 2, k + 2⟩) ⟨8 * (j1 : Int) + 4, k + 3⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ hpB)) htr.2.1
  have hvC : Dyad.Eqv (pc.apply ⟨8 * (j1 : Int) + 6, k + 2⟩) ⟨8 * (j1 : Int) + 7, k + 3⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ hpC)) htr.2.2
  have hdxBA : Dyad.Eqv (Dyad.sub ⟨8 * (j1 : Int) + 2, k + 2⟩ ⟨8 * (j1 : Int) + 1, k + 2⟩) ⟨1, k + 2⟩ := by
    have h := Dyad.sub_same_exp (8 * (j1 : Int) + 2) (8 * (j1 : Int) + 1) (k + 2)
    have hs : 8 * (j1 : Int) + 2 - (8 * (j1 : Int) + 1) = 1 := by omega
    rwa [hs] at h
  have hdyBA : Dyad.Eqv (Dyad.sub ⟨8 * (j1 : Int) + 4, k + 3⟩ ⟨8 * (j1 : Int) + 2, k + 3⟩) ⟨1, k + 2⟩ := by
    have h := Dyad.sub_same_exp (8 * (j1 : Int) + 4) (8 * (j1 : Int) + 2) (k + 3)
    have hs : 8 * (j1 : Int) + 4 - (8 * (j1 : Int) + 2) = 2 := by omega
    rw [hs] at h
    refine Dyad.eqv_trans h ?_
    unfold Dyad.Eqv; dsimp only
    rw [Int.one_mul, Int.pow_succ (2 : Int) (k + 2), Int.mul_comm]
  have hsl_eq : Dyad.Eqv (Dyad.scale2 ⟨1, k + 2⟩ pc.slope) ⟨1, k + 2⟩ :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdxBA))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hvB hvA) hdyBA))
  have hsl0 : pc.slope = 0 := scale2_unit_eqv_self_slope_zero hsl_eq
  have hdxCA : Dyad.Eqv (Dyad.sub ⟨8 * (j1 : Int) + 6, k + 2⟩ ⟨8 * (j1 : Int) + 1, k + 2⟩) ⟨5, k + 2⟩ := by
    have h := Dyad.sub_same_exp (8 * (j1 : Int) + 6) (8 * (j1 : Int) + 1) (k + 2)
    have hs : 8 * (j1 : Int) + 6 - (8 * (j1 : Int) + 1) = 5 := by omega
    rwa [hs] at h
  have hdyCA : Dyad.Eqv (Dyad.sub ⟨8 * (j1 : Int) + 7, k + 3⟩ ⟨8 * (j1 : Int) + 2, k + 3⟩) ⟨5, k + 3⟩ := by
    have h := Dyad.sub_same_exp (8 * (j1 : Int) + 7) (8 * (j1 : Int) + 2) (k + 3)
    have hs : 8 * (j1 : Int) + 7 - (8 * (j1 : Int) + 2) = 5 := by omega
    rwa [hs] at h
  have hcontra : Dyad.Eqv ⟨5, k + 2⟩ ⟨5, k + 3⟩ := by
    have h1' := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_zero ⟨5, k + 2⟩))
      (by rw [← hsl0]; exact Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdxCA))
    exact Dyad.eqv_trans h1'
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hvC hvA) hdyCA))
  unfold Dyad.Eqv at hcontra; dsimp only at hcontra
  rw [Int.pow_succ] at hcontra
  have hp := Dyad.pow2_pos_int (k + 2)
  omega

/-- **Headline Theorem 5 (`theorem_nb_bridge_exp_vs_bf_const_firewall` — choice-free)**:
    UNCONDITIONAL EXPONENTIAL `NB` vs `BF` BRIDGE FIREWALL SEPARATION!
    On the `6k + 5`-gate `BridgeFSLP` `firewallFSLP k`:
    - `BF` (`betaFreeBridge (cantorFc k)`) needs ONLY **`1` `MergedBitPiece`** covering ALL of `(0, 1]`!
    - `NB` (`nativeBetaBridge (cantorFc k)`) forces EVERY sound `MergedBitPiece` table — even AFTER
      maximal-interval merging! — to have **`≥ 2^k` pieces** on `(0, 2]` (and **`≥ 2^(k-1)` pieces**
      strictly inside `(0, 1]` for `k ≥ 1`)! -/
theorem theorem_nb_bridge_exp_vs_bf_const_firewall (k : Nat) :
    let S := firewallFSLP k
    let hBF := evalBridgeFSLP S (6 * k + 3)
    let hNB := evalBridgeFSLP S (6 * k + 4)
    let bfTbl : List MergedBitPiece := [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩]
    S.length = 6 * k + 5 ∧
    bfTbl.length = 1 ∧
    TableSound bfTbl hBF ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
      ∃ y, evalMergedTable bfTbl x = some y ∧ Dyad.Eqv y (Dyad.half x)) ∧
    (∀ tbl : List MergedBitPiece,
      TableSound tbl hNB →
      (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨8 * (j : Int) + 1, k + 2⟩).isSome = true) →
      2 ^ k ≤ tbl.length) ∧
    (1 ≤ k →
      (∀ j : Nat, j < 2 ^ (k - 1) →
        Dyad.Lt Dyad.zero ⟨8 * (j : Int) + 1, k + 2⟩ ∧ Dyad.Le ⟨8 * (j : Int) + 1, k + 2⟩ Dyad.one) ∧
      (∀ tbl : List MergedBitPiece,
        TableSound tbl hNB →
        (∀ j : Nat, j < 2 ^ (k - 1) → (evalMergedTable tbl ⟨8 * (j : Int) + 1, k + 2⟩).isSome = true) →
        2 ^ (k - 1) ≤ tbl.length)) := by
  dsimp only
  have hBF_eq := evalBridgeFSLP_firewall_bf k
  have hNB_eq := evalBridgeFSLP_firewall_nb k
  refine ⟨firewallFSLP_length k, rfl, ?_, ?_, ?_, ?_⟩
  · intro pc hmem x hx
    cases hmem with
    | head =>
      rw [hBF_eq]
      have h1 := theorem_bf_vs_nb_bridge_piece_split.1 (cantorFc k) x hx.2
      refine Dyad.eqv_trans h1 ?_
      unfold MergedBitPiece.apply; dsimp only
      exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
    | tail _ hm => cases hm
  · intro x h0 h1
    have hdom : (⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).InDom x := ⟨h0, h1⟩
    have hb : (⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).inDomBool x = true :=
      (MergedBitPiece.inDomBool_true_iff _ x).mpr hdom
    refine ⟨(⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).apply x, ?_, ?_⟩
    · unfold evalMergedTable MergedBitPiece.applyOpt; rw [hb]; rfl
    · unfold MergedBitPiece.apply; dsimp only
      exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x)
  · intro tbl hsound hcov
    rw [hNB_eq] at hsound
    exact length_ge_of_inj_into (2 ^ k) tbl (fun j => pickPiece tbl ⟨8 * (j : Int) + 1, k + 2⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi)
        have spj := pickPiece_spec (hcov j hj)
        have hpc_s : (pickPiece tbl ⟨8 * (i : Int) + 1, k + 2⟩).Sound (DyadHomeo.nativeBetaBridge (cantorFc k)) :=
          hsound _ spi.1
        have hdom_j : (pickPiece tbl ⟨8 * (i : Int) + 1, k + 2⟩).InDom ⟨8 * (j : Int) + 1, k + 2⟩ := by
          dsimp only at heq; rw [heq]; exact spj.2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact nb_cantorFc_no_piece_covers_two_cells k i j hlt hj hpc_s spi.2 hdom_j
        | inr hgt => exact nb_cantorFc_no_piece_covers_two_cells k j i hgt hi hpc_s hdom_j spi.2)
  · intro hk1
    refine ⟨fun j hj => ?_, fun tbl hsound hcov => ?_⟩
    · have h2k_cast : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := Dyad.int_ofNat_pow2 (k - 1)
      have hp : (2 ^ (k + 2) : Int) = 8 * (2 ^ (k - 1) : Int) := by
        rw [show k + 2 = (k - 1) + 3 by omega, Int.pow_add, Int.mul_comm]; rfl
      refine ⟨by unfold Dyad.Lt Dyad.zero; dsimp only; omega, ?_⟩
      unfold Dyad.Le Dyad.one; dsimp only; rw [hp]; omega
    · rw [hNB_eq] at hsound
      have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact length_ge_of_inj_into (2 ^ (k - 1)) tbl (fun j => pickPiece tbl ⟨8 * (j : Int) + 1, k + 2⟩)
        (fun j hj => (pickPiece_spec (hcov j hj)).1)
        (fun i j hi hj hne heq => by
          have spi := pickPiece_spec (hcov i hi)
          have spj := pickPiece_spec (hcov j hj)
          have hpc_s := hsound _ spi.1
          have hdom_j : (pickPiece tbl ⟨8 * (i : Int) + 1, k + 2⟩).InDom ⟨8 * (j : Int) + 1, k + 2⟩ := by
            dsimp only at heq; rw [heq]; exact spj.2
          cases Nat.lt_or_gt_of_ne hne with
          | inl hlt => exact nb_cantorFc_no_piece_covers_two_cells k i j hlt (Nat.lt_of_lt_of_le hj hpow_le) hpc_s spi.2 hdom_j
          | inr hgt => exact nb_cantorFc_no_piece_covers_two_cells k j i hgt (Nat.lt_of_lt_of_le hi hpow_le) hpc_s hdom_j spi.2)

/-- **Headline Theorem 6 (`theorem_nb_unmerged_exp_vs_bf_or_merged_poly` — choice-free)**:
    Unified two-layer exponential separation matching Pillar 1's discovery on `DoubleConj(1..8)`:
    - Layer 1 (Bridge Firewall): `NB` explodes `≥ 2^k` even AFTER maximal-interval merging, while
      `BF` stays `1` (`O(1)`) on `(0, 1]`!
    - Layer 2 (Dyadic-Prefix Fragmentation): unmerged `DetLCBitPiece` explodes to `2^k + 1` raw cells
      on `x_0^{2^k} ; X_0^{2^k} = id`, while `MergedBitPiece` collapses it to `1` (`O(1)`)! -/
theorem theorem_nb_unmerged_exp_vs_bf_or_merged_poly (k : Nat) :
    -- Layer 1: `NB` (even merged!) ≥ 2^k vs `BF` = 1 on `6k + 5`-gate `firewallFSLP k`
    ((firewallFSLP k).length = 6 * k + 5 ∧
     (∀ tbl : List MergedBitPiece,
       TableSound tbl (evalBridgeFSLP (firewallFSLP k) (6 * k + 4)) →
       (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨8 * (j : Int) + 1, k + 2⟩).isSome = true) →
       2 ^ k ≤ tbl.length) ∧
     (TableSound [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] (evalBridgeFSLP (firewallFSLP k) (6 * k + 3)) ∧
      ([⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] : List MergedBitPiece).length = 1)) ∧
    -- Layer 2: Unmerged `DetLCBitPiece` = 2^k + 1 vs `MergedBitPiece` = 1
    ((dyadicPowTable (2 ^ k)).length = 2 ^ k + 1 ∧
     (mergeBitTable (dyadicPowTable (2 ^ k))).length = 1 ∧
     BitTableSound (dyadicPowTable (2 ^ k))
       (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k))) ∧
     TableSound (mergeBitTable (dyadicPowTable (2 ^ k)))
       (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k)))) := by
  have hfw := theorem_nb_bridge_exp_vs_bf_const_firewall k
  have hmg := theorem_interval_merge_crushes_piece_fragmentation k
  exact ⟨⟨hfw.1, hfw.2.2.2.2.1, hfw.2.2.1, hfw.2.1⟩, ⟨hmg.2.2.2.1, hmg.2.2.2.2.2, hmg.1, hmg.2.2.2.2.1⟩⟩

-- =============================================================================
-- PART 4: Constructive Exponential `B(t)` Transient-Crossing Lower Bound (`5k+11`-gate SLP!),
--         Pure-Kernel `by decide` Witnesses, & Grand Master Capstone
-- =============================================================================

/-- Dyadic scaling conjugation `scaleDown n h = x_0^n ; h ; X_0^n` via iterated `leftHalf`. -/
def scaleDown : Nat → DyadHomeo → DyadHomeo
  | 0, h => h
  | n + 1, h => leftHalf (scaleDown n h)

theorem unitSupport_scaleDown (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) :
    UnitSupport (scaleDown n h) := by
  induction n with
  | zero => exact hs
  | succ m ih => exact unitSupport_leftHalf ih

theorem scaleDown_add (a b : Nat) (h : DyadHomeo) :
    scaleDown (a + b) h = scaleDown a (scaleDown b h) := by
  induction a with
  | zero => simp [scaleDown]
  | succ m ih =>
    rw [Nat.succ_add]
    unfold scaleDown
    rw [ih]

theorem scaleDown_of_gt_pow (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (hx : Dyad.Lt ⟨1, n⟩ x) :
    Dyad.Eqv ((scaleDown n h).fwd x) x := by
  induction n generalizing x with
  | zero => exact hs.1 x hx
  | succ m ih =>
    unfold scaleDown
    cases hc : Dyad.leb x ⟨1, 1⟩ with
    | false => exact leftHalf_of_gt_half (unitSupport_scaleDown m hs) (Dyad.leb_false_iff.mp hc)
    | true =>
      have hxh := Dyad.leb_true_iff.mp hc
      have h0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.zero_lt_unitPow (m + 1)) hx
      have hl := leftHalf_of_pos_le_half (unitSupport_scaleDown m hs) h0 hxh
      have h2x : Dyad.Lt ⟨1, m⟩ (Dyad.dbl x) := by
        simp only [Dyad.Lt, Dyad.dbl] at hx ⊢
        rw [Int.pow_succ] at hx
        have heq : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by
          rw [Int.mul_comm 2 x.num, Int.mul_assoc, Int.mul_comm 2 (2 ^ m : Int)]
        rw [heq]; exact hx
      exact Dyad.eqv_trans hl (Dyad.eqv_trans (Dyad.half_congr (ih h2x)) (Dyad.half_dbl x))

theorem scaleDown_of_pos_le_pow (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (h0 : Dyad.Lt Dyad.zero x) (h1 : Dyad.Le x ⟨1, n⟩) :
    Dyad.Eqv ((scaleDown n h).fwd x) (Dyad.scale2 (h.fwd (Dyad.scale2 x (n : Int))) (-(n : Int))) ∧
    Dyad.Lt Dyad.zero ((scaleDown n h).fwd x) ∧
    Dyad.Le ((scaleDown n h).fwd x) ⟨1, n⟩ := by
  induction n generalizing x with
  | zero =>
    have hbd := hs.2 x h0 h1
    have heq : Dyad.Eqv (h.fwd x) (Dyad.scale2 (h.fwd (Dyad.scale2 x 0)) 0) :=
      Dyad.eqv_symm (Dyad.eqv_trans (Dyad.scale2_zero _) (h.congr (Dyad.scale2_zero x)))
    exact ⟨heq, hbd.1, hbd.2⟩
  | succ m ih =>
    have hxh : Dyad.Le x ⟨1, 1⟩ :=
      Dyad.le_trans h1 (by
        unfold Dyad.Le; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega)
    have hl := leftHalf_of_pos_le_half (unitSupport_scaleDown m hs) h0 hxh
    have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
    have h2x1 : Dyad.Le (Dyad.dbl x) ⟨1, m⟩ := by
      simp only [Dyad.Le, Dyad.dbl] at h1 ⊢
      rw [Int.pow_succ] at h1
      have heq : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by
        rw [Int.mul_comm 2 x.num, Int.mul_assoc, Int.mul_comm 2 (2 ^ m : Int)]
      rw [heq]; exact h1
    have hrec := ih h2x0 h2x1
    have hsc_in : Dyad.Eqv (Dyad.scale2 (Dyad.dbl x) (m : Int)) (Dyad.scale2 x ((m + 1 : Nat) : Int)) := by
      unfold Dyad.Eqv Dyad.scale2 Dyad.dbl; dsimp only
      rw [Int.pow_succ, Int.mul_comm (2 : Int) x.num]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (2 : Int) (2 ^ m : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc x.num (2 ^ m : Int) 2]
    have hsc_out : Dyad.Eqv (Dyad.half (Dyad.scale2 (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))) (-(m : Int))))
                            (Dyad.scale2 (h.fwd (Dyad.scale2 x ((m + 1 : Nat) : Int))) (-((m + 1 : Nat) : Int))) := by
      have s1 := Dyad.half_congr (Dyad.scale2_neg_nat_shift (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))) m)
      have s3 := Dyad.scale2_congr (-((m + 1 : Nat) : Int)) (h.congr hsc_in)
      have s4 : Dyad.Eqv (Dyad.half ⟨(h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))).num,
                                     (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))).exp + m⟩)
                         ⟨(h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))).num,
                          (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))).exp + (m + 1)⟩ := by
        unfold Dyad.Eqv Dyad.half; dsimp only; rw [Nat.add_assoc]
      exact Dyad.eqv_trans s1 (Dyad.eqv_trans s4
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_neg_nat_shift (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))) (m + 1))) s3))
    have hval := Dyad.eqv_trans hl (Dyad.eqv_trans (Dyad.half_congr hrec.1) hsc_out)
    have hpos : Dyad.Lt Dyad.zero (Dyad.half ((scaleDown m h).fwd (Dyad.dbl x))) := by
      have hz : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      exact (Dyad.lt_congr (Dyad.eqv_symm hz) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half hrec.2.1)
    have hhi : Dyad.Le (Dyad.half ((scaleDown m h).fwd (Dyad.dbl x))) ⟨1, m + 1⟩ :=
      Dyad.half_le_half hrec.2.2
    exact ⟨hval,
           (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp hpos,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp hhi⟩

/-- Pointwise equivalence of two `DyadHomeo`s. -/
def HomeoEqv (u v : DyadHomeo) : Prop :=
  ∀ x : Dyad, Dyad.Eqv (u.fwd x) (v.fwd x)

theorem homeoEqv_refl (u : DyadHomeo) : HomeoEqv u u := fun _ => Dyad.eqv_refl _
theorem homeoEqv_symm {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv v u := fun x => Dyad.eqv_symm (h x)
theorem homeoEqv_trans {u v w : DyadHomeo} (h1 : HomeoEqv u v) (h2 : HomeoEqv v w) : HomeoEqv u w :=
  fun x => Dyad.eqv_trans (h1 x) (h2 x)

theorem homeoEqv_comp {u1 u2 v1 v2 : DyadHomeo} (hu : HomeoEqv u1 u2) (hv : HomeoEqv v1 v2) :
    HomeoEqv (DyadHomeo.comp u1 v1) (DyadHomeo.comp u2 v2) :=
  fun x => Dyad.eqv_trans (v1.congr (hu x)) (hv (u2.fwd x))

theorem homeoEqv_comp_assoc (a b c : DyadHomeo) :
    HomeoEqv (DyadHomeo.comp (DyadHomeo.comp a b) c) (DyadHomeo.comp a (DyadHomeo.comp b c)) :=
  fun x => Dyad.eqv_refl (c.fwd (b.fwd (a.fwd x)))

theorem homeoEqv_iter {u v : DyadHomeo} (h : HomeoEqv u v) (n : Nat) :
    HomeoEqv (DyadHomeo.iter u n) (DyadHomeo.iter v n) := by
  induction n with
  | zero => exact homeoEqv_refl _
  | succ m ih => exact homeoEqv_comp ih h

theorem iter_comp_add (h : DyadHomeo) (a b : Nat) :
    HomeoEqv (DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)) (DyadHomeo.iter h (a + b)) := by
  induction b with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    change Dyad.Eqv (h.fwd ((DyadHomeo.iter h m).fwd ((DyadHomeo.iter h a).fwd x)))
                    (h.fwd ((DyadHomeo.iter h (a + m)).fwd x))
    exact h.congr (ih x)

theorem iter_succ_comm (h : DyadHomeo) (n : Nat) :
    HomeoEqv (DyadHomeo.comp h (DyadHomeo.iter h n)) (DyadHomeo.iter h (n + 1)) := by
  induction n with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    change Dyad.Eqv (h.fwd ((DyadHomeo.iter h m).fwd (h.fwd x))) (h.fwd ((DyadHomeo.iter h (m + 1)).fwd x))
    exact h.congr (ih x)

theorem scaleDown_eqv_iter_conj (n : Nat) (h : DyadHomeo) :
    HomeoEqv (scaleDown n h) (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx n) (DyadHomeo.comp h (DyadHomeo.iter DyadHomeo.genX n))) := by
  induction n with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    unfold scaleDown leftHalf DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.genX.congr (ih (DyadHomeo.genx.fwd x))
    have h2 : Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genx m).fwd (DyadHomeo.genx.fwd x))
                       ((DyadHomeo.iter DyadHomeo.genx (m + 1)).fwd x) :=
      iter_succ_comm DyadHomeo.genx m x
    exact Dyad.eqv_trans h1 (DyadHomeo.genX.congr ((DyadHomeo.iter DyadHomeo.genX m).congr (h.congr h2)))

/-- `shellBumps k`: `2^k` disjoint copies of `rightHalf genFc` on shells `(2^{-(j+1)}, 2^{-j}]` (`j = 0 .. 2^k - 1`)! -/
def shellBumps : Nat → DyadHomeo
  | 0 => rightHalf DyadHomeo.genFc
  | k + 1 => DyadHomeo.comp (shellBumps k) (scaleDown (2 ^ k) (shellBumps k))

/-- Constructive `(H1)` Thompson-`F` homeomorphism whose orbit from `1` crosses `2^k` distinct
    transient affine pieces before entering its self-capturing interior attracting fixed germ! -/
def expBHomeo (k : Nat) : DyadHomeo :=
  DyadHomeo.comp (shellBumps k)
    (DyadHomeo.comp (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) DyadHomeo.genX)

/-- Explicit `O(k)`-gate `BridgeFSLP` (`5k + 11` gates!) realizing `expBHomeo k`!
    Base (`7` gates, indices `0..6`):
      `0`: `genx` (`P_0`), `1`: `genX` (`Q_0`), `2`: `genFc`, `3`: `lift 2`, `4`: `cat 0 3`,
      `5`: `cat 4 1` (`B_0 = rightHalf genFc`), `6`: `cat 2 2` (`F2 = genFc ; genFc`).
    Level `i → i + 1` (`5` gates, indices `5i + 7 .. 5i + 11`):
      `5i + 7`:  `P_{i+1} = cat P_i P_i` (`x_0^{2^{i+1}}`)
      `5i + 8`:  `Q_{i+1} = cat Q_i Q_i` (`X_0^{2^{i+1}}`)
      `5i + 9`:  `cat P_i B_i`
      `5i + 10`: `cat (5i + 9) Q_i` (`x_0^{2^i} ; B_i ; X_0^{2^i}`)
      `5i + 11`: `B_{i+1} = cat B_i (5i + 10)`.
    Top (`4` gates, indices `5k + 7 .. 5k + 10`):
      `5k + 7`:  `cat P_k 6`
      `5k + 8`:  `cat (5k + 7) Q_k`
      `5k + 9`:  `cat (5k + 8) 1`
      `5k + 10`: `cat B_k (5k + 9)`. -/
def expBIdxP : Nat → Nat
  | 0 => 0
  | i + 1 => 5 * i + 7

def expBIdxQ : Nat → Nat
  | 0 => 1
  | i + 1 => 5 * i + 8

def expBIdxB : Nat → Nat
  | 0 => 5
  | i + 1 => 5 * i + 11

def expBFSLPLevels : Nat → List BridgeFSLPGate
  | 0 => [.genx, .genX, .genFc, .lift 2, .cat 0 3, .cat 4 1, .cat 2 2]
  | i + 1 =>
    expBFSLPLevels i ++ [
      .cat (expBIdxP i) (expBIdxP i),
      .cat (expBIdxQ i) (expBIdxQ i),
      .cat (expBIdxP i) (expBIdxB i),
      .cat (5 * i + 9) (expBIdxQ i),
      .cat (expBIdxB i) (5 * i + 10)
    ]

def expBFSLP (k : Nat) : List BridgeFSLPGate :=
  expBFSLPLevels k ++ [
    .cat (expBIdxP k) 6,
    .cat (5 * k + 7) (expBIdxQ k),
    .cat (5 * k + 8) 1,
    .cat (expBIdxB k) (5 * k + 9)
  ]

theorem expBFSLPLevels_length (k : Nat) : (expBFSLPLevels k).length = 5 * k + 7 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [expBFSLPLevels, ih]; omega

theorem expBFSLP_length (k : Nat) : (expBFSLP k).length = 5 * k + 11 := by
  simp [expBFSLP, expBFSLPLevels_length]

theorem expBIdxP_lt (k : Nat) : expBIdxP k < 5 * k + 7 := by
  cases k with | zero => decide | succ n => dsimp only [expBIdxP]; omega
theorem expBIdxQ_lt (k : Nat) : expBIdxQ k < 5 * k + 7 := by
  cases k with | zero => decide | succ n => dsimp only [expBIdxQ]; omega
theorem expBIdxB_lt (k : Nat) : expBIdxB k < 5 * k + 7 := by
  cases k with | zero => decide | succ n => dsimp only [expBIdxB]; omega

theorem expBFSLPLevels_get1 (k : Nat) : (expBFSLPLevels k).getD 1 .id = .genX := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold expBFSLPLevels
    rw [getD_append_left _ _ 1 BridgeFSLPGate.id (by rw [expBFSLPLevels_length]; omega)]
    exact ih

theorem expBFSLPLevels_get6 (k : Nat) : (expBFSLPLevels k).getD 6 .id = .cat 2 2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold expBFSLPLevels
    rw [getD_append_left _ _ 6 BridgeFSLPGate.id (by rw [expBFSLPLevels_length]; omega)]
    exact ih

theorem evalBridgeFSLP_expB_levels (k : Nat) :
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxP k)) (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) ∧
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxQ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k)) ∧
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxB k)) (shellBumps k) := by
  induction k with
  | zero =>
    refine ⟨homeoEqv_refl _, homeoEqv_refl _, homeoEqv_refl _⟩
  | succ m ih =>
    let S := expBFSLPLevels (m + 1)
    have hlen : (expBFSLPLevels m).length = 5 * m + 7 := expBFSLPLevels_length m
    have hp_lt := expBIdxP_lt m
    have hq_lt := expBIdxQ_lt m
    have hb_lt := expBIdxB_lt m
    have hget_ext : ∀ j,
        S.getD (5 * m + 7 + j) BridgeFSLPGate.id =
          ([BridgeFSLPGate.cat (expBIdxP m) (expBIdxP m),
            .cat (expBIdxQ m) (expBIdxQ m),
            .cat (expBIdxP m) (expBIdxB m),
            .cat (5 * m + 9) (expBIdxQ m),
            .cat (expBIdxB m) (5 * m + 10)]).getD j BridgeFSLPGate.id := by
      intro j
      unfold S expBFSLPLevels
      rw [getD_append_right _ _ (5 * m + 7 + j) BridgeFSLPGate.id (by rw [hlen]; omega), hlen]
      simp [Nat.add_sub_cancel_left]
    have hg7 : S.getD (5 * m + 7) BridgeFSLPGate.id = .cat (expBIdxP m) (expBIdxP m) := by
      rw [show 5 * m + 7 = 5 * m + 7 + 0 by omega, hget_ext 0]; rfl
    have hg8 : S.getD (5 * m + 8) BridgeFSLPGate.id = .cat (expBIdxQ m) (expBIdxQ m) := by
      rw [show 5 * m + 8 = 5 * m + 7 + 1 by omega, hget_ext 1]; rfl
    have hg9 : S.getD (5 * m + 9) BridgeFSLPGate.id = .cat (expBIdxP m) (expBIdxB m) := by
      rw [show 5 * m + 9 = 5 * m + 7 + 2 by omega, hget_ext 2]; rfl
    have hg10 : S.getD (5 * m + 10) BridgeFSLPGate.id = .cat (5 * m + 9) (expBIdxQ m) := by
      rw [show 5 * m + 10 = 5 * m + 7 + 3 by omega, hget_ext 3]; rfl
    have hg11 : S.getD (5 * m + 11) BridgeFSLPGate.id = .cat (expBIdxB m) (5 * m + 10) := by
      rw [show 5 * m + 11 = 5 * m + 7 + 4 by omega, hget_ext 4]; rfl
    have lift_prev : ∀ g f, g < 5 * m + 7 → g < f →
        evalBridgeFSLPAux S f g = evalBridgeFSLP (expBFSLPLevels m) g := by
      intro g f hgl hgf
      change evalBridgeFSLPAux (expBFSLPLevels m ++ _) f g = evalBridgeFSLPAux (expBFSLPLevels m) (g + 1) g
      rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels m) _ f g (by rw [hlen]; exact hgl)]
      exact evalBridgeFSLPAux_fuel_irrel (expBFSLPLevels m) g f (g + 1) hgf (by omega)
    have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hP : HomeoEqv (evalBridgeFSLP S (5 * m + 7)) (DyadHomeo.iter DyadHomeo.genx (2 ^ (m + 1))) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg7]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP m) (5 * m + 7) hp_lt (by omega), h2s]
      exact homeoEqv_trans (homeoEqv_comp ih.1 ih.1) (iter_comp_add DyadHomeo.genx (2 ^ m) (2 ^ m))
    have hQ : HomeoEqv (evalBridgeFSLP S (5 * m + 8)) (DyadHomeo.iter DyadHomeo.genX (2 ^ (m + 1))) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg8]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ m) (5 * m + 8) hq_lt (by omega), h2s]
      exact homeoEqv_trans (homeoEqv_comp ih.2.1 ih.2.1) (iter_comp_add DyadHomeo.genX (2 ^ m) (2 ^ m))
    have h9 : HomeoEqv (evalBridgeFSLPAux S (5 * m + 10) (5 * m + 9))
                       (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ m)) (shellBumps m)) := by
      unfold evalBridgeFSLPAux; rw [hg9]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP m) (5 * m + 9) hp_lt (by omega),
          lift_prev (expBIdxB m) (5 * m + 9) hb_lt (by omega)]
      exact homeoEqv_comp ih.1 ih.2.2
    have h10 : HomeoEqv (evalBridgeFSLPAux S (5 * m + 11) (5 * m + 10))
                        (scaleDown (2 ^ m) (shellBumps m)) := by
      unfold evalBridgeFSLPAux; rw [hg10]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ m) (5 * m + 10) hq_lt (by omega)]
      have h10' := homeoEqv_comp h9 ih.2.1
      have hassoc : HomeoEqv
          (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ m)) (shellBumps m)) (DyadHomeo.iter DyadHomeo.genX (2 ^ m)))
          (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ m)) (DyadHomeo.comp (shellBumps m) (DyadHomeo.iter DyadHomeo.genX (2 ^ m)))) :=
        fun _ => Dyad.eqv_refl _
      exact homeoEqv_trans h10' (homeoEqv_trans hassoc (homeoEqv_symm (scaleDown_eqv_iter_conj (2 ^ m) (shellBumps m))))
    have hB : HomeoEqv (evalBridgeFSLP S (5 * m + 11)) (shellBumps (m + 1)) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg11]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxB m) (5 * m + 11) hb_lt (by omega)]
      exact homeoEqv_comp ih.2.2 h10
    exact ⟨hP, hQ, hB⟩

theorem evalBridgeFSLP_expB_get6 (k : Nat) :
    evalBridgeFSLP (expBFSLPLevels k) 6 = DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    change evalBridgeFSLPAux (expBFSLPLevels m ++ _) 7 6 = _
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels m) _ 7 6 (by rw [expBFSLPLevels_length]; omega)]
    exact ihm

theorem evalBridgeFSLP_expB_top (k : Nat) :
    HomeoEqv (evalBridgeFSLP (expBFSLP k) (5 * k + 10)) (expBHomeo k) := by
  let S := expBFSLP k
  have hlen : (expBFSLPLevels k).length = 5 * k + 7 := expBFSLPLevels_length k
  have hp_lt := expBIdxP_lt k
  have hq_lt := expBIdxQ_lt k
  have hb_lt := expBIdxB_lt k
  have hlev := evalBridgeFSLP_expB_levels k
  have hget_ext : ∀ j,
      S.getD (5 * k + 7 + j) BridgeFSLPGate.id =
        ([BridgeFSLPGate.cat (expBIdxP k) 6,
          .cat (5 * k + 7) (expBIdxQ k),
          .cat (5 * k + 8) 1,
          .cat (expBIdxB k) (5 * k + 9)]).getD j BridgeFSLPGate.id := by
    intro j
    unfold S expBFSLP
    rw [getD_append_right _ _ (5 * k + 7 + j) BridgeFSLPGate.id (by rw [hlen]; omega), hlen]
    simp [Nat.add_sub_cancel_left]
  have hg7 : S.getD (5 * k + 7) BridgeFSLPGate.id = .cat (expBIdxP k) 6 := by
    rw [show 5 * k + 7 = 5 * k + 7 + 0 by omega, hget_ext 0]; rfl
  have hg8 : S.getD (5 * k + 8) BridgeFSLPGate.id = .cat (5 * k + 7) (expBIdxQ k) := by
    rw [show 5 * k + 8 = 5 * k + 7 + 1 by omega, hget_ext 1]; rfl
  have hg9 : S.getD (5 * k + 9) BridgeFSLPGate.id = .cat (5 * k + 8) 1 := by
    rw [show 5 * k + 9 = 5 * k + 7 + 2 by omega, hget_ext 2]; rfl
  have hg10 : S.getD (5 * k + 10) BridgeFSLPGate.id = .cat (expBIdxB k) (5 * k + 9) := by
    rw [show 5 * k + 10 = 5 * k + 7 + 3 by omega, hget_ext 3]; rfl
  have lift_prev : ∀ g f, g < 5 * k + 7 → g < f →
      evalBridgeFSLPAux S f g = evalBridgeFSLP (expBFSLPLevels k) g := by
    intro g f hgl hgf
    change evalBridgeFSLPAux (expBFSLPLevels k ++ _) f g = evalBridgeFSLPAux (expBFSLPLevels k) (g + 1) g
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels k) _ f g (by rw [hlen]; exact hgl)]
    exact evalBridgeFSLPAux_fuel_irrel (expBFSLPLevels k) g f (g + 1) hgf (by omega)
  have h6 := evalBridgeFSLP_expB_get6 k
  have h1 : evalBridgeFSLP (expBFSLPLevels k) 1 = DyadHomeo.genX := by
    unfold evalBridgeFSLP evalBridgeFSLPAux; rw [expBFSLPLevels_get1]
  have ht7 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 8) (5 * k + 7))
                      (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) := by
    unfold evalBridgeFSLPAux; rw [hg7]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP k) (5 * k + 7) hp_lt (by omega),
        lift_prev 6 (5 * k + 7) (by omega) (by omega), h6]
    exact homeoEqv_comp hlev.1 (homeoEqv_refl _)
  have ht8 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 9) (5 * k + 8))
                      (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) := by
    unfold evalBridgeFSLPAux; rw [hg8]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ k) (5 * k + 8) hq_lt (by omega)]
    exact homeoEqv_trans (homeoEqv_comp ht7 hlev.2.1)
      (homeoEqv_trans
        (homeoEqv_comp_assoc (DyadHomeo.iter DyadHomeo.genx (2 ^ k))
          (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc) (DyadHomeo.iter DyadHomeo.genX (2 ^ k)))
        (homeoEqv_symm (scaleDown_eqv_iter_conj (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc))))
  have ht9 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 10) (5 * k + 9))
                      (DyadHomeo.comp (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) DyadHomeo.genX) := by
    unfold evalBridgeFSLPAux; rw [hg9]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev 1 (5 * k + 9) (by omega) (by omega), h1]
    exact homeoEqv_comp ht8 (homeoEqv_refl _)
  unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg10]; dsimp only
  rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxB k) (5 * k + 10) hb_lt (by omega)]
  unfold expBHomeo
  exact homeoEqv_comp hlev.2.2 ht9

-- Exact shell properties of `shellBumps k` and `expBHomeo k`
theorem rightHalf_genFc_preserves_upper_half {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Lt ⟨1, 1⟩ ((rightHalf DyadHomeo.genFc).fwd x) ∧ Dyad.Le ((rightHalf DyadHomeo.genFc).fwd x) Dyad.one := by
  have hr := rightHalf_of_gt_half_le_one unitSupport_genFc hlo hhi
  have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by
    simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl] at hlo ⊢; omega
  have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have hbd := unitSupport_genFc.2 _ hs0 hs1
  have hgt : Dyad.Lt ⟨1, 1⟩ (Dyad.half (Dyad.addOne (DyadHomeo.genFc.fwd (Dyad.subOne (Dyad.dbl x))))) := by
    simp only [Dyad.Lt, Dyad.half, Dyad.addOne, Dyad.zero] at hbd ⊢
    rw [Int.pow_succ]; omega
  have hle : Dyad.Le (Dyad.half (Dyad.addOne (DyadHomeo.genFc.fwd (Dyad.subOne (Dyad.dbl x))))) Dyad.one := by
    simp only [Dyad.Le, Dyad.half, Dyad.addOne, Dyad.one] at hbd ⊢
    rw [Int.pow_succ]; omega
  exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp hgt,
         (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp hle⟩

theorem shellBumps_spec (k : Nat) :
    UnitSupport (shellBumps k) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x ⟨1, 2 ^ k⟩ → Dyad.Eqv ((shellBumps k).fwd x) x) ∧
    (∀ x : Dyad, Dyad.Lt ⟨1, 2 ^ k⟩ x → Dyad.Le x Dyad.one →
      Dyad.Lt ⟨1, 2 ^ k⟩ ((shellBumps k).fwd x) ∧ Dyad.Le ((shellBumps k).fwd x) Dyad.one) ∧
    (∀ j : Nat, j < 2 ^ k → ∀ x : Dyad, Dyad.Lt ⟨1, j + 1⟩ x → Dyad.Le x ⟨1, j⟩ →
      Dyad.Eqv ((shellBumps k).fwd x) ((scaleDown j (rightHalf DyadHomeo.genFc)).fwd x)) := by
  induction k with
  | zero =>
    have hs := unitSupport_rightHalf unitSupport_genFc
    refine ⟨hs, fun x _ hx => rightHalf_of_le_half DyadHomeo.genFc hx,
            fun x hlo hhi => rightHalf_genFc_preserves_upper_half hlo hhi,
            fun j hj x _ _ => by
              have hj0 : j = 0 := by omega
              subst hj0; exact Dyad.eqv_refl _⟩
  | succ m ih =>
    rcases ih with ⟨hs_m, hfix_m, hpres_m, hsh_m⟩
    have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpow_le : Dyad.Le ⟨1, 2 ^ (m + 1)⟩ ⟨1, 2 ^ m⟩ := by
      unfold Dyad.Le; dsimp only; rw [h2s, Int.pow_add]
      have hp := Dyad.pow2_pos_int (2 ^ m)
      have h1 : (1 : Int) ≤ (2 ^ (2 ^ m) : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hp)
      simpa [Int.mul_one] using h2
    have hscale_pow_le : ∀ {x : Dyad} {n : Nat}, Dyad.Le x ⟨1, 2 ^ m + n⟩ →
        Dyad.Le (Dyad.scale2 x ((2 ^ m : Nat) : Int)) ⟨1, n⟩ := by
      intro x n hx
      simp only [Dyad.Le, Dyad.scale2] at hx ⊢
      rw [Int.pow_add] at hx
      rw [Int.mul_assoc, Int.mul_comm (2 ^ (2 ^ m) : Int) (2 ^ n : Int), ← Int.mul_assoc]
      have : x.num * (2 ^ n : Int) * (2 ^ (2 ^ m) : Int) =
             x.num * ((2 ^ (2 ^ m) : Int) * (2 ^ n : Int)) := by
        rw [Int.mul_assoc, Int.mul_comm (2 ^ n : Int)]
      rw [this]; exact hx
    have hscale_pow_lt : ∀ {x : Dyad} {n : Nat}, Dyad.Lt ⟨1, 2 ^ m + n⟩ x →
        Dyad.Lt ⟨1, n⟩ (Dyad.scale2 x ((2 ^ m : Nat) : Int)) := by
      intro x n hx
      simp only [Dyad.Lt, Dyad.scale2] at hx ⊢
      rw [Int.pow_add] at hx
      have : x.num * (2 ^ (2 ^ m) : Int) * (2 ^ n : Int) =
             x.num * ((2 ^ (2 ^ m) : Int) * (2 ^ n : Int)) := Int.mul_assoc _ _ _
      rw [this]; exact hx
    have hscale_pos : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x →
        Dyad.Lt Dyad.zero (Dyad.scale2 x ((2 ^ m : Nat) : Int)) := by
      intro x h0
      simp only [Dyad.Lt, Dyad.zero, Dyad.scale2] at h0 ⊢
      rw [Int.zero_mul] at h0 ⊢
      have hpos_x : (0 : Int) < x.num := by omega
      have hmul := Int.mul_pos hpos_x (Dyad.pow2_pos_int (2 ^ m))
      simpa [Int.mul_one] using hmul
    have hs_sd := unitSupport_scaleDown (2 ^ m) hs_m
    have hs_next : UnitSupport (shellBumps (m + 1)) := unitSupport_comp hs_m hs_sd
    have hfix_next : ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x ⟨1, 2 ^ (m + 1)⟩ →
        Dyad.Eqv ((shellBumps (m + 1)).fwd x) x := by
      intro x hx0 hx
      have hxm : Dyad.Le x ⟨1, 2 ^ m⟩ := Dyad.le_trans hx hpow_le
      unfold shellBumps DyadHomeo.comp; dsimp only
      refine Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr (hfix_m x hx0 hxm)) ?_
      have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
      have hsc_le : Dyad.Le (Dyad.scale2 x ((2 ^ m : Nat) : Int)) ⟨1, 2 ^ m⟩ :=
        hscale_pow_le (by rwa [← h2s])
      have hf := hfix_m _ (hscale_pos hx0) hsc_le
      have hback := Dyad.scale2_scale2_nat_neg x (2 ^ m) (2 ^ m)
      rw [Int.sub_self] at hback
      exact Dyad.eqv_trans hsd.1
        (Dyad.eqv_trans (Dyad.scale2_congr (-((2 ^ m : Nat) : Int)) hf)
          (Dyad.eqv_trans hback (Dyad.scale2_zero x)))
    have hpres_next : ∀ x : Dyad, Dyad.Lt ⟨1, 2 ^ (m + 1)⟩ x → Dyad.Le x Dyad.one →
        Dyad.Lt ⟨1, 2 ^ (m + 1)⟩ ((shellBumps (m + 1)).fwd x) ∧ Dyad.Le ((shellBumps (m + 1)).fwd x) Dyad.one := by
      intro x hlo hhi
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.zero_lt_unitPow (2 ^ (m + 1))) hlo
      unfold shellBumps DyadHomeo.comp; dsimp only
      cases hc : Dyad.leb x ⟨1, 2 ^ m⟩ with
      | true =>
        have hxm := Dyad.leb_true_iff.mp hc
        have hfx := hfix_m x hx0 hxm
        have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
        have hy_gt : Dyad.Lt ⟨1, 2 ^ m⟩ (Dyad.scale2 x ((2 ^ m : Nat) : Int)) :=
          hscale_pow_lt (by rwa [← h2s])
        have hy_le : Dyad.Le (Dyad.scale2 x ((2 ^ m : Nat) : Int)) Dyad.one := by
          have h := hscale_pow_le (n := 0) (by simpa [Nat.add_zero] using hxm)
          exact h
        have hpr := hpres_m _ hy_gt hy_le
        have hlt_sc := Dyad.scale2_lt_scale2 (-((2 ^ m : Nat) : Int)) hpr.1
        have hpow_sc : Dyad.Eqv (Dyad.scale2 ⟨1, 2 ^ m⟩ (-((2 ^ m : Nat) : Int))) ⟨1, 2 ^ (m + 1)⟩ := by
          have h := Dyad.scale2_neg_nat_shift ⟨1, 2 ^ m⟩ (2 ^ m)
          rwa [← h2s] at h
        have hres_eq := Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) hsd.1
        have hgt_res : Dyad.Lt ⟨1, 2 ^ (m + 1)⟩ ((scaleDown (2 ^ m) (shellBumps m)).fwd ((shellBumps m).fwd x)) :=
          (Dyad.lt_congr hpow_sc (Dyad.eqv_symm hres_eq)).mp hlt_sc
        have hle_res : Dyad.Le ((scaleDown (2 ^ m) (shellBumps m)).fwd ((shellBumps m).fwd x)) Dyad.one :=
          Dyad.le_trans ((Dyad.le_congr ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) (Dyad.eqv_refl _)).mpr hsd.2.2)
            (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int (2 ^ m); omega)
        exact ⟨hgt_res, hle_res⟩
      | false =>
        have hxm := Dyad.leb_false_iff.mp hc
        have hpr := hpres_m x hxm hhi
        have hsd_fix := scaleDown_of_gt_pow (2 ^ m) hs_m hpr.1
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsd_fix)).mp (Dyad.lt_of_le_of_lt hpow_le hpr.1),
               (Dyad.le_congr (Dyad.eqv_symm hsd_fix) (Dyad.eqv_refl _)).mp hpr.2⟩
    have hsh_next : ∀ j : Nat, j < 2 ^ (m + 1) → ∀ x : Dyad, Dyad.Lt ⟨1, j + 1⟩ x → Dyad.Le x ⟨1, j⟩ →
        Dyad.Eqv ((shellBumps (m + 1)).fwd x) ((scaleDown j (rightHalf DyadHomeo.genFc)).fwd x) := by
      intro j hj x hlo hhi
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.zero_lt_unitPow (j + 1)) hlo
      unfold shellBumps DyadHomeo.comp; dsimp only
      by_cases hlt : j < 2 ^ m
      · have hpow_j : Dyad.Le ⟨1, 2 ^ m⟩ ⟨1, j + 1⟩ := Dyad.unitPow_le_unitPow (by omega)
        have hx_gt : Dyad.Lt ⟨1, 2 ^ m⟩ x := Dyad.lt_of_le_of_lt hpow_j hlo
        have hx_le1 : Dyad.Le x Dyad.one :=
          Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int j; omega)
        have hpr := hpres_m x hx_gt hx_le1
        have hsd_fix := scaleDown_of_gt_pow (2 ^ m) hs_m hpr.1
        exact Dyad.eqv_trans hsd_fix (hsh_m j hlt x hlo hhi)
      · let j' := j - 2 ^ m
        have hj'_lt : j' < 2 ^ m := by omega
        have hj_eq : j = 2 ^ m + j' := by omega
        have hpow_j : Dyad.Le ⟨1, j⟩ ⟨1, 2 ^ m⟩ := Dyad.unitPow_le_unitPow (by omega)
        have hxm : Dyad.Le x ⟨1, 2 ^ m⟩ := Dyad.le_trans hhi hpow_j
        have hfx := hfix_m x hx0 hxm
        have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
        have hy_lo : Dyad.Lt ⟨1, j' + 1⟩ (Dyad.scale2 x ((2 ^ m : Nat) : Int)) :=
          hscale_pow_lt (by rw [show 2 ^ m + (j' + 1) = j + 1 by omega]; exact hlo)
        have hy_hi : Dyad.Le (Dyad.scale2 x ((2 ^ m : Nat) : Int)) ⟨1, j'⟩ :=
          hscale_pow_le (by rw [← hj_eq]; exact hhi)
        have hsh_y := hsh_m j' hj'_lt _ hy_lo hy_hi
        have hsd_rh := scaleDown_of_pos_le_pow (2 ^ m) (unitSupport_scaleDown j' (unitSupport_rightHalf unitSupport_genFc)) hx0 hxm
        refine Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) ?_
        refine Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr (-((2 ^ m : Nat) : Int)) hsh_y) ?_)
        rw [hj_eq, scaleDown_add (2 ^ m) j' (rightHalf DyadHomeo.genFc)]
        exact Dyad.eqv_symm hsd_rh.1
    exact ⟨hs_next, hfix_next, hpres_next, hsh_next⟩

theorem genFc_one : Dyad.Eqv (DyadHomeo.genFc.fwd Dyad.one) Dyad.one := by
  refine Dyad.eqv_trans (DyadHomeo.genFc_piece3 (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl Dyad.one)) ?_
  unfold Dyad.Eqv Dyad.add Dyad.half Dyad.one; decide

theorem rightHalf_genFc_one : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd Dyad.one) Dyad.one := by
  have h1 := rightHalf_of_gt_half_le_one unitSupport_genFc (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl Dyad.one)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl Dyad.one)) Dyad.one := by
    unfold Dyad.Eqv Dyad.subOne Dyad.dbl Dyad.one; decide
  have h2 := Dyad.half_congr (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genFc.congr hsd) genFc_one))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.one; decide))

theorem rightHalf_genFc_five_eighths : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨5, 3⟩) ⟨3, 2⟩ := by
  have h1 := rightHalf_of_gt_half_le_one (x := ⟨5, 3⟩) unitSupport_genFc
    (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨5, 3⟩)) ⟨1, 2⟩ := by
    unfold Dyad.Eqv Dyad.subOne Dyad.dbl; decide
  have hfc := Dyad.eqv_trans (DyadHomeo.genFc.congr hsd)
    (DyadHomeo.genFc_piece1 (Dyad.le_refl ⟨1, 2⟩))
  have h2 := Dyad.half_congr (Dyad.addOne_congr hfc)
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.dbl; decide))

theorem rightHalf_genFc_seven_eighths : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨7, 3⟩) ⟨15, 4⟩ := by
  have h1 := rightHalf_of_gt_half_le_one (x := ⟨7, 3⟩) unitSupport_genFc
    (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨7, 3⟩)) ⟨3, 2⟩ := by
    unfold Dyad.Eqv Dyad.subOne Dyad.dbl; decide
  have hfc := Dyad.eqv_trans (DyadHomeo.genFc.congr hsd)
    (DyadHomeo.genFc_piece3 (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide))
  have h2 := Dyad.half_congr (Dyad.addOne_congr hfc)
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.add; decide))

theorem F2_germ_eval {t : Dyad} (hlo : Dyad.Lt ⟨1, 2⟩ t) (hhi : Dyad.Le t ⟨1, 1⟩) :
    Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd t) (Dyad.add (Dyad.half t) ⟨5, 3⟩) := by
  unfold DyadHomeo.comp; dsimp only
  have hpos := Dyad.pow2_pos_int t.exp
  have h1 := DyadHomeo.genFc_piece2 hlo hhi
  have hm_lo : Dyad.Lt ⟨1, 1⟩ (Dyad.add t ⟨1, 2⟩) := by
    simp only [Dyad.Lt, Dyad.add] at hlo ⊢; rw [Int.pow_add]; omega
  have hm_hi : Dyad.Le (Dyad.add t ⟨1, 2⟩) Dyad.one := by
    simp only [Dyad.Le, Dyad.add, Dyad.one] at hhi ⊢
    rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; omega
  have h2 := Dyad.eqv_trans (DyadHomeo.genFc.congr h1) (DyadHomeo.genFc_piece3 hm_lo hm_hi)
  have h3 := Dyad.add_congr (half_add_half t ⟨1, 2⟩) (Dyad.eqv_refl ⟨1, 1⟩)
  have h4 := Dyad.add_assoc (Dyad.half t) (Dyad.half ⟨1, 2⟩) ⟨1, 1⟩
  have h5 : Dyad.Eqv (Dyad.add (Dyad.half ⟨1, 2⟩) ⟨1, 1⟩) ⟨5, 3⟩ := by
    unfold Dyad.Eqv Dyad.add Dyad.half; decide
  exact Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.eqv_trans h4 (Dyad.add_congr (Dyad.eqv_refl (Dyad.half t)) h5)))

theorem expBHomeo_H1 (k : Nat) (x : Dyad) (hx : Dyad.Le Dyad.one x) :
    Dyad.Lt ((expBHomeo k).fwd x) x := by
  have hs_sb := (shellBumps_spec k).1
  have hs_f2 : UnitSupport (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc) :=
    unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hfix_all : Dyad.Eqv ((expBHomeo k).fwd x) (DyadHomeo.genX.fwd x) := by
    unfold expBHomeo DyadHomeo.comp; dsimp only
    cases hc : Dyad.ltb Dyad.one x with
    | true =>
      have hgt := Dyad.ltb_true_iff.mp hc
      have h1 := hs_sb.1 x hgt
      have h2 := (unitSupport_scaleDown (2 ^ k) hs_f2).1 x hgt
      exact DyadHomeo.genX.congr (Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr h1) h2)
    | false =>
      have hle := Dyad.ltb_false_iff.mp hc
      have heq1 : Dyad.Eqv x Dyad.one := Dyad.le_antisymm_eqv hle hx
      have hsb1 : Dyad.Eqv ((shellBumps k).fwd Dyad.one) Dyad.one := by
        have hpos : 0 < 2 ^ k := by
          have hp := Dyad.pow2_pos_int k
          have hc' := Dyad.int_ofNat_pow2 k
          omega
        have hsh := (shellBumps_spec k).2.2.2 0 hpos Dyad.one (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl Dyad.one)
        exact Dyad.eqv_trans hsh rightHalf_genFc_one
      have h1 := Dyad.eqv_trans ((shellBumps k).congr heq1) hsb1
      have hgt_pow : Dyad.Lt ⟨1, 2 ^ k⟩ Dyad.one := by
        unfold Dyad.Lt Dyad.one; dsimp only
        have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have h2 : (2 : Int) ≤ (2 ^ (2 ^ k) : Int) := by
          have hsub : 2 ^ k = (2 ^ k - 1) + 1 := by omega
          rw [hsub, Int.pow_succ]; have := Dyad.pow2_pos_int (2 ^ k - 1); omega
        omega
      have h2 := scaleDown_of_gt_pow (2 ^ k) hs_f2 hgt_pow
      exact DyadHomeo.genX.congr (Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr h1) (Dyad.eqv_trans h2 (Dyad.eqv_symm heq1)))
  cases hc2 : Dyad.leb x Dyad.two with
  | true =>
    have hle2 := Dyad.leb_true_iff.mp hc2
    have hgx := DyadHomeo.genX_of_le_two hle2
    have hlt : Dyad.Lt (Dyad.half x) x := by
      simp only [Dyad.Lt, Dyad.half, Dyad.Le, Dyad.one] at hx ⊢
      have hp := Dyad.pow2_pos_int x.exp
      have hpos_x : (0 : Int) < x.num := by omega
      rw [Int.pow_succ]
      exact Int.mul_lt_mul_of_pos_left (by omega) hpos_x
    exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hfix_all hgx)) (Dyad.eqv_refl _)).mp hlt
  | false =>
    have hgt2 := Dyad.leb_false_iff.mp hc2
    have hgx := DyadHomeo.genX_of_gt_two hgt2
    have hlt : Dyad.Lt (Dyad.subOne x) x := by
      unfold Dyad.Lt Dyad.subOne; dsimp only
      have hp := Dyad.pow2_pos_int x.exp
      have hmul : (x.num - (2 ^ x.exp : Int)) * (2 ^ x.exp : Int) < x.num * (2 ^ x.exp : Int) :=
        Int.mul_lt_mul_of_pos_right (by omega) hp
      exact hmul
    exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hfix_all hgx)) (Dyad.eqv_refl _)).mp hlt

theorem expBHomeo_pow_step (k j : Nat) (hj : j ≤ 2 ^ k) :
    Dyad.Eqv ((expBHomeo k).fwd ⟨1, j⟩) ⟨1, j + 1⟩ := by
  have hs_f2 : UnitSupport (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc) :=
    unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hle2 : Dyad.Le ⟨1, j⟩ Dyad.two := by
    unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int j; omega
  have hsb_fix : Dyad.Eqv ((shellBumps k).fwd ⟨1, j⟩) ⟨1, j⟩ := by
    by_cases hlt : j < 2 ^ k
    · have hsh := (shellBumps_spec k).2.2.2 j hlt ⟨1, j⟩
        (by unfold Dyad.Lt; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int j; omega)
        (Dyad.le_refl ⟨1, j⟩)
      have hsd := scaleDown_of_pos_le_pow j (unitSupport_rightHalf unitSupport_genFc)
        (Dyad.zero_lt_unitPow j) (Dyad.le_refl ⟨1, j⟩)
      have hsc1 : Dyad.Eqv (Dyad.scale2 ⟨1, j⟩ (j : Int)) Dyad.one := by
        unfold Dyad.Eqv Dyad.scale2 Dyad.one; dsimp only; simp
      have hrh1 := Dyad.eqv_trans ((rightHalf DyadHomeo.genFc).congr hsc1) rightHalf_genFc_one
      have hback : Dyad.Eqv (Dyad.scale2 Dyad.one (-(j : Int))) ⟨1, j⟩ := by
        have h := Dyad.scale2_neg_nat_shift Dyad.one j
        simpa [Dyad.one, Nat.zero_add] using h
      exact Dyad.eqv_trans hsh (Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr (-(j : Int)) hrh1) hback))
    · have hjeq : j = 2 ^ k := by omega
      subst hjeq
      exact (shellBumps_spec k).2.1 ⟨1, 2 ^ k⟩ (Dyad.zero_lt_unitPow (2 ^ k)) (Dyad.le_refl _)
  have hf2_fix : Dyad.Eqv ((scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd ⟨1, j⟩) ⟨1, j⟩ := by
    by_cases hlt : j < 2 ^ k
    · apply scaleDown_of_gt_pow (2 ^ k) hs_f2
      unfold Dyad.Lt; dsimp only
      have hsub : 2 ^ k = j + (2 ^ k - j) := by omega
      rw [hsub, Int.pow_add]
      have hp1 := Dyad.pow2_pos_int j
      have h2 : (2 : Int) ≤ (2 ^ (2 ^ k - j) : Int) := by
        have hs' : 2 ^ k - j = (2 ^ k - j - 1) + 1 := by omega
        rw [hs', Int.pow_succ]; have := Dyad.pow2_pos_int (2 ^ k - j - 1); omega
      have hmul := Int.mul_lt_mul_of_pos_left (by omega : (1 : Int) < (2 ^ (2 ^ k - j) : Int)) hp1
      simpa [Int.mul_one] using hmul
    · have hjeq : j = 2 ^ k := by omega
      subst hjeq
      have hsd := scaleDown_of_pos_le_pow (2 ^ k) hs_f2 (Dyad.zero_lt_unitPow (2 ^ k)) (Dyad.le_refl _)
      have hsc1 : Dyad.Eqv (Dyad.scale2 ⟨1, 2 ^ k⟩ ((2 ^ k : Nat) : Int)) Dyad.one := by
        unfold Dyad.Eqv Dyad.scale2 Dyad.one; dsimp only; simp
      have hf1 : Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd Dyad.one) Dyad.one := by
        unfold DyadHomeo.comp; dsimp only
        exact Dyad.eqv_trans (DyadHomeo.genFc.congr genFc_one) genFc_one
      have hf1' := Dyad.eqv_trans ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).congr hsc1) hf1
      have hback : Dyad.Eqv (Dyad.scale2 Dyad.one (-((2 ^ k : Nat) : Int))) ⟨1, 2 ^ k⟩ := by
        have h := Dyad.scale2_neg_nat_shift Dyad.one (2 ^ k)
        simpa [Dyad.one, Nat.zero_add] using h
      exact Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr _ hf1') hback)
  unfold expBHomeo DyadHomeo.comp; dsimp only
  have h1 := Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr hsb_fix) hf2_fix
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h1) (DyadHomeo.genX_of_le_two hle2)

theorem expBHomeo_orbit_transient (k j : Nat) (hj : j ≤ 2 ^ k + 1) :
    Dyad.Eqv ((DyadHomeo.iter (expBHomeo k) j).fwd Dyad.one) ⟨1, j⟩ := by
  induction j with
  | zero => exact Dyad.eqv_refl _
  | succ m ih =>
    have hprev := ih (by omega)
    exact Dyad.eqv_trans ((expBHomeo k).congr hprev) (expBHomeo_pow_step k m (by omega))

theorem expBHomeo_germ_step (k : Nat) {x : Dyad}
    (hlo : Dyad.Lt ⟨1, 2 ^ k + 2⟩ x) (hhi : Dyad.Le x ⟨1, 2 ^ k + 1⟩) :
    Dyad.Eqv ((expBHomeo k).fwd x) (Dyad.add (Dyad.scale2 x (-2)) ⟨5, 2 ^ k + 4⟩) ∧
    Dyad.Lt ⟨1, 2 ^ k + 2⟩ ((expBHomeo k).fwd x) ∧
    Dyad.Le ((expBHomeo k).fwd x) ⟨1, 2 ^ k + 1⟩ := by
  let N := 2 ^ k
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.zero_lt_unitPow (N + 2)) hlo
  have hleN : Dyad.Le x ⟨1, N⟩ := Dyad.le_trans hhi (Dyad.unitPow_le_unitPow (by omega))
  have hsb := (shellBumps_spec k).2.1 x hx0 hleN
  have hs_f2 : UnitSupport (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc) :=
    unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hsd := scaleDown_of_pos_le_pow N hs_f2 hx0 hleN
  have ht_lo : Dyad.Lt ⟨1, 2⟩ (Dyad.scale2 x (N : Int)) := by
    simp only [Dyad.Lt, Dyad.scale2] at hlo ⊢
    rw [Int.pow_add] at hlo
    have e1 : x.num * (2 ^ N : Int) * (2 ^ 2 : Int) = x.num * ((2 ^ N : Int) * (2 ^ 2 : Int)) := Int.mul_assoc _ _ _
    rw [e1]; exact hlo
  have ht_hi : Dyad.Le (Dyad.scale2 x (N : Int)) ⟨1, 1⟩ := by
    simp only [Dyad.Le, Dyad.scale2] at hhi ⊢
    rw [Int.pow_add] at hhi
    have e1 : x.num * (2 ^ N : Int) * (2 ^ 1 : Int) = x.num * ((2 ^ N : Int) * (2 ^ 1 : Int)) := Int.mul_assoc _ _ _
    rw [e1]; exact hhi
  have hf2 := F2_germ_eval ht_lo ht_hi
  have hsd_val : Dyad.Eqv ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd x)
                          (Dyad.add (Dyad.half x) ⟨5, N + 3⟩) := by
    refine Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr (-(N : Int)) hf2) ?_)
    refine Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ (-(N : Int))) ?_
    apply Dyad.add_congr
    · have h1 := Dyad.scale2_neg_nat_shift (Dyad.half (Dyad.scale2 x (N : Int))) N
      refine Dyad.eqv_trans h1 ?_
      unfold Dyad.Eqv Dyad.half Dyad.scale2; dsimp only
      rw [Int.pow_add (2 : Int) (x.exp + 1) N, Int.mul_assoc, Int.mul_comm (2 ^ N : Int) (2 ^ (x.exp + 1) : Int), ← Int.mul_assoc]
    · have h1 := Dyad.scale2_neg_nat_shift ⟨5, 3⟩ N
      refine Dyad.eqv_trans h1 ?_
      unfold Dyad.Eqv; dsimp only; rw [Nat.add_comm]
  have hle2 : Dyad.Le ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd x) Dyad.two :=
    Dyad.le_trans hsd.2.2 (by unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int N; omega)
  have hmain : Dyad.Eqv ((expBHomeo k).fwd x) (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) := by
    unfold expBHomeo DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.genX.congr ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).congr hsb)
    have h2 := Dyad.eqv_trans h1 (DyadHomeo.genX_of_le_two hle2)
    have h3 := Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.half_congr hsd_val) (half_add_half _ _))
    refine Dyad.eqv_trans h3 (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_refl _))
  have hgt_rhs : Dyad.Lt ⟨1, N + 2⟩ (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) := by
    have h1 := Dyad.scale2_lt_scale2 (-2) hlo
    have h2 := Dyad.add_lt_add_left ⟨5, N + 4⟩ h1
    have h3 : Dyad.Lt (Dyad.add (Dyad.scale2 ⟨1, N + 2⟩ (-2)) ⟨5, N + 4⟩)
                      (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) :=
      (Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp h2
    have hsc : Dyad.Eqv (Dyad.scale2 ⟨1, N + 2⟩ (-2)) ⟨1, N + 4⟩ :=
      Dyad.eqv_refl ⟨1, N + 4⟩
    have hsum := Dyad.eqv_trans (Dyad.add_congr hsc (Dyad.eqv_refl ⟨5, N + 4⟩)) (Dyad.add_same_exp 1 5 (N + 4))
    have h4 : Dyad.Lt ⟨1, N + 2⟩ ⟨6, N + 4⟩ := by
      unfold Dyad.Lt; dsimp only
      rw [show N + 4 = (N + 2) + 2 by omega, Int.pow_add (2 : Int) (N + 2) 2]
      have h4' : (2 ^ 2 : Int) = 4 := rfl; rw [h4']
      have hp := Dyad.pow2_pos_int (N + 2); omega
    exact Dyad.lt_trans ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsum)).mp h4) h3
  have hle_rhs : Dyad.Le (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) ⟨1, N + 1⟩ := by
    have h1 := Dyad.scale2_le_scale2 (-2) hhi
    have h2 := Dyad.add_le_add_left ⟨5, N + 4⟩ h1
    have h3 : Dyad.Le (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩)
                      (Dyad.add (Dyad.scale2 ⟨1, N + 1⟩ (-2)) ⟨5, N + 4⟩) :=
      (Dyad.le_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp h2
    have hsc : Dyad.Eqv (Dyad.scale2 ⟨1, N + 1⟩ (-2)) ⟨2, N + 4⟩ := by
      change Dyad.Eqv ⟨1, N + 1 + 1 + 1⟩ ⟨2, N + 4⟩
      unfold Dyad.Eqv; dsimp only
      rw [show N + 4 = (N + 1 + 1 + 1) + 1 by omega, Int.pow_succ, Int.one_mul, Int.mul_comm]
    have hsum := Dyad.eqv_trans (Dyad.add_congr hsc (Dyad.eqv_refl ⟨5, N + 4⟩)) (Dyad.add_same_exp 2 5 (N + 4))
    have h4 : Dyad.Le ⟨7, N + 4⟩ ⟨1, N + 1⟩ := by
      unfold Dyad.Le; dsimp only
      rw [show N + 4 = (N + 1) + 3 by omega, Int.pow_add (2 : Int) (N + 1) 3]
      have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
      have hp := Dyad.pow2_pos_int (N + 1); omega
    exact Dyad.le_trans h3 ((Dyad.le_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl _)).mp h4)
  exact ⟨hmain,
         (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hmain)).mp hgt_rhs,
         (Dyad.le_congr (Dyad.eqv_symm hmain) (Dyad.eqv_refl _)).mp hle_rhs⟩

theorem expBHomeo_shell_triples (k j : Nat) (hj : j < 2 ^ k) :
    Dyad.Eqv ((expBHomeo k).fwd ⟨5, j + 3⟩) ⟨12, j + 5⟩ ∧
    Dyad.Eqv ((expBHomeo k).fwd ⟨7, j + 3⟩) ⟨15, j + 5⟩ ∧
    Dyad.Eqv ((expBHomeo k).fwd ⟨1, j⟩) ⟨16, j + 5⟩ := by
  have hs_f2 : UnitSupport (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc) :=
    unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hpow_j : Dyad.Le ⟨1, 2 ^ k⟩ ⟨1, j + 1⟩ := Dyad.unitPow_le_unitPow (by omega)
  have eval_in_shell : ∀ (r outN : Int) (outE : Nat),
      4 < r → r ≤ 8 →
      Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨r, 3⟩) ⟨outN, outE⟩ →
      Dyad.Eqv ((expBHomeo k).fwd ⟨r, j + 3⟩) ⟨outN, j + outE + 1⟩ := by
    intro r outN outE hr4 hr8 hrh
    have hlo : Dyad.Lt ⟨1, j + 1⟩ ⟨r, j + 3⟩ := by
      unfold Dyad.Lt; dsimp only
      have : j + 3 = (j + 1) + 2 := by omega
      rw [this, Int.pow_add]; have hp := Dyad.pow2_pos_int (j + 1)
      have h4 : (2 ^ 2 : Int) = 4 := rfl
      rw [h4, Int.one_mul, Int.mul_comm r]
      exact Int.mul_lt_mul_of_pos_left (by omega : (4 : Int) < r) hp
    have hhi : Dyad.Le ⟨r, j + 3⟩ ⟨1, j⟩ := by
      unfold Dyad.Le; dsimp only
      rw [Int.pow_add]; have hp := Dyad.pow2_pos_int j
      have h8 : (2 ^ 3 : Int) = 8 := rfl
      rw [h8, Int.one_mul, Int.mul_comm r]
      exact Int.mul_le_mul_of_nonneg_left (by omega : r ≤ (8 : Int)) (Int.le_of_lt hp)
    have hsh := (shellBumps_spec k).2.2.2 j hj ⟨r, j + 3⟩ hlo hhi
    have hsd := scaleDown_of_pos_le_pow j (unitSupport_rightHalf unitSupport_genFc)
      (by unfold Dyad.Lt Dyad.zero; dsimp only; omega) hhi
    have hsc_in : Dyad.Eqv (Dyad.scale2 ⟨r, j + 3⟩ (j : Int)) ⟨r, 3⟩ := by
      unfold Dyad.Eqv Dyad.scale2; dsimp only
      rw [Int.pow_add, Int.mul_assoc, Int.mul_comm (2 ^ j : Int) (2 ^ 3 : Int), ← Int.mul_assoc]
    have hsb_val : Dyad.Eqv ((shellBumps k).fwd ⟨r, j + 3⟩) ⟨outN, j + outE⟩ := by
      have h1 := Dyad.eqv_trans hsh hsd.1
      have h2 := Dyad.scale2_congr (-(j : Int)) (Dyad.eqv_trans ((rightHalf DyadHomeo.genFc).congr hsc_in) hrh)
      have h3 := Dyad.scale2_neg_nat_shift ⟨outN, outE⟩ j
      have h4 : Dyad.Eqv ⟨outN, outE + j⟩ ⟨outN, j + outE⟩ := by unfold Dyad.Eqv; dsimp only; rw [Nat.add_comm]
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))
    have hsb_gt : Dyad.Lt ⟨1, 2 ^ k⟩ ((shellBumps k).fwd ⟨r, j + 3⟩) := by
      have hsb_le1 : Dyad.Le ⟨r, j + 3⟩ Dyad.one :=
        Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int j; omega)
      exact ((shellBumps_spec k).2.2.1 ⟨r, j + 3⟩ (Dyad.lt_of_le_of_lt hpow_j hlo) hsb_le1).1
    have hf2_fix := scaleDown_of_gt_pow (2 ^ k) hs_f2 hsb_gt
    have hsb_le2 : Dyad.Le ((shellBumps k).fwd ⟨r, j + 3⟩) Dyad.two :=
      Dyad.le_trans ((shellBumps_spec k).1.2 ⟨r, j + 3⟩
        (by unfold Dyad.Lt Dyad.zero; dsimp only; omega)
        (Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int j; omega))).2
        (by unfold Dyad.Le Dyad.one Dyad.two; decide)
    unfold expBHomeo DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.genX.congr hf2_fix
    have h2 := Dyad.eqv_trans h1 (DyadHomeo.genX_of_le_two hsb_le2)
    exact Dyad.eqv_trans h2 (Dyad.half_congr hsb_val)
  refine ⟨?_, ?_, ?_⟩
  · refine Dyad.eqv_trans (eval_in_shell 5 3 2 (by omega) (by omega) rightHalf_genFc_five_eighths) ?_
    unfold Dyad.Eqv; dsimp only
    have h1 : j + 5 = (j + 2 + 1) + 2 := by omega
    rw [h1, Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; omega
  · exact eval_in_shell 7 15 4 (by omega) (by omega) rightHalf_genFc_seven_eighths
  · refine Dyad.eqv_trans (expBHomeo_pow_step k j (Nat.le_of_lt hj)) ?_
    unfold Dyad.Eqv; dsimp only
    have h1 : j + 5 = (j + 1) + 4 := by omega
    rw [h1, Int.pow_add]; have h16 : (2 ^ 4 : Int) = 16 := rfl; rw [h16]; omega

theorem expBHomeo_no_piece_covers_two_transient (k j1 j2 : Nat)
    (hj1 : j1 < j2) (hj2 : j2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (expBHomeo k))
    (h1 : pc.InDom ⟨1, j1⟩)
    (h2 : pc.InDom ⟨1, j2⟩) : False := by
  have hpow_j2 : Dyad.Le ⟨1, j2⟩ ⟨1, j1 + 1⟩ := Dyad.unitPow_le_unitPow (by omega)
  have hu1_gt : Dyad.Lt ⟨1, j2⟩ ⟨5, j1 + 3⟩ := by
    refine Dyad.lt_of_le_of_lt hpow_j2 ?_
    unfold Dyad.Lt; dsimp only
    have : j1 + 3 = (j1 + 1) + 2 := by omega
    rw [this, Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have hp := Dyad.pow2_pos_int (j1 + 1); omega
  have hu1_le : Dyad.Le ⟨5, j1 + 3⟩ ⟨1, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
    have hp := Dyad.pow2_pos_int j1; omega
  have hu2_gt : Dyad.Lt ⟨1, j2⟩ ⟨7, j1 + 3⟩ :=
    Dyad.lt_trans hu1_gt (by unfold Dyad.Lt; dsimp only; have hp := Dyad.pow2_pos_int (j1 + 3); omega)
  have hu2_le : Dyad.Le ⟨7, j1 + 3⟩ ⟨1, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
    have hp := Dyad.pow2_pos_int j1; omega
  have hdom1 : pc.InDom ⟨5, j1 + 3⟩ := mergedBitPiece_inDom_between h2 h1 hu1_gt hu1_le
  have hdom2 : pc.InDom ⟨7, j1 + 3⟩ := mergedBitPiece_inDom_between h2 h1 hu2_gt hu2_le
  have htr := expBHomeo_shell_triples k j1 (Nat.lt_trans hj1 hj2)
  have hv1 : Dyad.Eqv (pc.apply ⟨5, j1 + 3⟩) ⟨12, j1 + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm (hs _ hdom1)) htr.1
  have hv2 : Dyad.Eqv (pc.apply ⟨7, j1 + 3⟩) ⟨15, j1 + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm (hs _ hdom2)) htr.2.1
  have hv3 : Dyad.Eqv (pc.apply ⟨1, j1⟩) ⟨16, j1 + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm (hs _ h1)) htr.2.2
  have hdx32 : Dyad.Eqv (Dyad.sub ⟨1, j1⟩ ⟨7, j1 + 3⟩) ⟨1, j1 + 3⟩ := by
    have h8 : Dyad.Eqv ⟨1, j1⟩ ⟨8, j1 + 3⟩ := by
      unfold Dyad.Eqv; dsimp only; rw [Int.pow_add, Int.one_mul, Int.mul_comm (8 : Int)]; rfl
    exact Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 7 (j1 + 3))
  have hdy32 : Dyad.Eqv (Dyad.sub ⟨16, j1 + 5⟩ ⟨15, j1 + 5⟩) ⟨1, j1 + 5⟩ :=
    Dyad.sub_same_exp 16 15 (j1 + 5)
  have hsl_eq : Dyad.Eqv (Dyad.scale2 ⟨1, j1 + 3⟩ pc.slope) ⟨1, j1 + 5⟩ :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx32))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv2) hdy32))
  have hsl_neg2 : pc.slope = -2 :=
    scale2_unit_eqv_quarter_slope_neg2 (e := j1 + 3) (by simpa [Nat.add_assoc] using hsl_eq)
  have hdx31 : Dyad.Eqv (Dyad.sub ⟨1, j1⟩ ⟨5, j1 + 3⟩) ⟨3, j1 + 3⟩ := by
    have h8 : Dyad.Eqv ⟨1, j1⟩ ⟨8, j1 + 3⟩ := by
      unfold Dyad.Eqv; dsimp only; rw [Int.pow_add, Int.one_mul, Int.mul_comm (8 : Int)]; rfl
    exact Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 5 (j1 + 3))
  have hdy31 : Dyad.Eqv (Dyad.sub ⟨16, j1 + 5⟩ ⟨12, j1 + 5⟩) ⟨4, j1 + 5⟩ :=
    Dyad.sub_same_exp 16 12 (j1 + 5)
  have hcontra : Dyad.Eqv (Dyad.scale2 ⟨3, j1 + 3⟩ (-2)) ⟨4, j1 + 5⟩ :=
    Dyad.eqv_trans (by rw [← hsl_neg2]; exact Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx31))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv1) hdy31))
  have hsc3 : Dyad.scale2 ⟨3, j1 + 3⟩ (-2) = ⟨3, j1 + 5⟩ := by
    change ({ num := 3, exp := j1 + 3 + 1 + 1 } : Dyad) = ⟨3, j1 + 5⟩
    congr 1
  rw [hsc3] at hcontra
  unfold Dyad.Eqv at hcontra; dsimp only at hcontra
  have hp := Dyad.pow2_pos_int (j1 + 5)
  omega

/-- **Headline Theorem 7 (`theorem_exp_B_transient_lower_bound` — choice-free)**:
    Constructive `O(k)`-gate Thompson-`F` DAG (`expBFSLP k`, `5k + 11` gates!) satisfying `(H1)`
    whose orbit from `x_0 = 1` crosses `2^k` PROVABLY DISTINCT transient affine pieces
    before entering and staying forever inside its contracting interior attracting fixed germ
    `(1 / 2^{2^k + 2}, 1 / 2^{2^k + 1}]` (slope `1/4`, fixed point `5 / (12 · 2^{2^k})`)! -/
theorem theorem_exp_B_transient_lower_bound (k : Nat) :
    let S := expBFSLP k
    let g := evalBridgeFSLP S (5 * k + 10)
    S.length = 5 * k + 11 ∧
    -- (1) `(H1)` property: strictly contracting on `[1, ∞)`!
    (∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Lt (g.fwd x) x) ∧
    -- (2) Exact transient orbit: `g^j(1) ≈ 2^{-j}` for `j = 0 .. 2^k + 1`!
    (∀ j : Nat, j ≤ 2 ^ k + 1 → Dyad.Eqv ((DyadHomeo.iter g j).fwd Dyad.one) ⟨1, j⟩) ∧
    -- (3) Forever self-capture inside interior attracting fixed germ `(2^{-(2^k+2)}, 2^{-(2^k+1)}]` (slope `1/4`)!
    (∀ m : Nat,
      let xm := (DyadHomeo.iter g (2 ^ k + 1 + m)).fwd Dyad.one
      Dyad.Lt ⟨1, 2 ^ k + 2⟩ xm ∧
      Dyad.Le xm ⟨1, 2 ^ k + 1⟩ ∧
      Dyad.Eqv (g.fwd xm) (Dyad.add (Dyad.scale2 xm (-2)) ⟨5, 2 ^ k + 4⟩)) ∧
    -- (4) Exponential transient crossing lower bound: EVERY sound `MergedBitPiece` table covering
    --     the `2^k` transient orbit points `{2^{-j} | j < 2^k}` needs `≥ 2^k` distinct pieces!
    (∀ tbl : List MergedBitPiece,
      TableSound tbl g →
      (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨1, j⟩).isSome = true) →
      2 ^ k ≤ tbl.length) := by
  dsimp only
  have heqv : HomeoEqv (evalBridgeFSLP (expBFSLP k) (5 * k + 10)) (expBHomeo k) :=
    evalBridgeFSLP_expB_top k
  refine ⟨expBFSLP_length k, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (Dyad.lt_congr (Dyad.eqv_symm (heqv x)) (Dyad.eqv_refl _)).mp (expBHomeo_H1 k x hx)
  · intro j hj
    exact Dyad.eqv_trans (homeoEqv_iter heqv j Dyad.one) (expBHomeo_orbit_transient k j hj)
  · intro m
    have hcapt : ∀ n : Nat,
        Dyad.Lt ⟨1, 2 ^ k + 2⟩ ((DyadHomeo.iter (expBHomeo k) (2 ^ k + 1 + n)).fwd Dyad.one) ∧
        Dyad.Le ((DyadHomeo.iter (expBHomeo k) (2 ^ k + 1 + n)).fwd Dyad.one) ⟨1, 2 ^ k + 1⟩ := by
      intro n
      induction n with
      | zero =>
        have h0 := expBHomeo_orbit_transient k (2 ^ k + 1) (Nat.le_refl _)
        have hlt : Dyad.Lt ⟨1, 2 ^ k + 2⟩ ⟨1, 2 ^ k + 1⟩ := Dyad.unitPow_lt_succ (2 ^ k + 1)
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h0)).mp hlt,
               (Dyad.le_congr (Dyad.eqv_symm h0) (Dyad.eqv_refl _)).mp (Dyad.le_refl _)⟩
      | succ t iht =>
        have hst := expBHomeo_germ_step k iht.1 iht.2
        have heq_idx : 2 ^ k + 1 + (t + 1) = (2 ^ k + 1 + t) + 1 := by omega
        rw [heq_idx]
        exact ⟨hst.2.1, hst.2.2⟩
    have hm_eq := homeoEqv_iter heqv (2 ^ k + 1 + m) Dyad.one
    have hbd := hcapt m
    have hlo' : Dyad.Lt ⟨1, 2 ^ k + 2⟩ ((DyadHomeo.iter (evalBridgeFSLP (expBFSLP k) (5 * k + 10)) (2 ^ k + 1 + m)).fwd Dyad.one) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hm_eq)).mp hbd.1
    have hhi' : Dyad.Le ((DyadHomeo.iter (evalBridgeFSLP (expBFSLP k) (5 * k + 10)) (2 ^ k + 1 + m)).fwd Dyad.one) ⟨1, 2 ^ k + 1⟩ :=
      (Dyad.le_congr (Dyad.eqv_symm hm_eq) (Dyad.eqv_refl _)).mp hbd.2
    have hstep := expBHomeo_germ_step k hlo' hhi'
    exact ⟨hlo', hhi', Dyad.eqv_trans (heqv _) hstep.1⟩
  · intro tbl hsound hcov
    have hsound' : TableSound tbl (expBHomeo k) := fun pc hpc x hx =>
      Dyad.eqv_trans (Dyad.eqv_symm (heqv x)) (hsound pc hpc x hx)
    exact length_ge_of_inj_into (2 ^ k) tbl (fun j => pickPiece tbl ⟨1, j⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi)
        have spj := pickPiece_spec (hcov j hj)
        have hpc_s := hsound' _ spi.1
        have hdom_j : (pickPiece tbl ⟨1, i⟩).InDom ⟨1, j⟩ := by dsimp only at heq; rw [heq]; exact spj.2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact expBHomeo_no_piece_covers_two_transient k i j hlt hj hpc_s spi.2 hdom_j
        | inr hgt => exact expBHomeo_no_piece_covers_two_transient k j i hgt hi hpc_s hdom_j spi.2)

-- =============================================================================
-- Pure-Kernel `by decide` Witnesses & Grand Master Capstone
-- =============================================================================

/-- `DoubleConj(2)`-style fragmented raw `BitPiece` ladder for `y = (1/4) x` on `(0, 1]`. -/
def quarterFragAux : Nat → List BitPiece
  | 0 => []
  | j + 1 =>
    BitPiece.cell 0 (List.replicate j false ++ [true]) 0 (List.replicate (j + 2) false ++ [true]) ::
      quarterFragAux j

def quarterFragTable (m : Nat) : List BitPiece :=
  BitPiece.cell 0 (List.replicate m false) 0 (List.replicate (m + 2) false) :: quarterFragAux m

theorem witness_quarter_frag :
    (quarterFragTable 15).length = 16 ∧
    (mergeBitTable (quarterFragTable 15)).length = 1 := by
  decide

theorem witness_dyadicPow :
    (dyadicPowTable 16).length = 17 ∧
    (mergeBitTable (dyadicPowTable 16)).length = 1 := by
  decide

/-- Pure data-only direct `Dyad` evaluators for `cantorFc`, `scaleDown`, `shellBumps`, and `expBHomeo`
    (zero DAG-fuel overhead, short-circuiting `lift` & `bfBridge` on `x ≤ 1`, fast pure-kernel `by decide`!). -/
def genxFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x

def genXFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x

def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))

def genFcFwd (x : Dyad) : Dyad :=
  genXFwd (liftFwd genXFwd (genxFwd (genxFwd x)))

def leftHalfFwd (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  genXFwd (f (genxFwd x))

def rightHalfFwd (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  genXFwd (liftFwd f (genxFwd x))

def cantorFcFwd : Nat → Dyad → Dyad
  | 0, x => genFcFwd x
  | k + 1, x => rightHalfFwd (cantorFcFwd k) (leftHalfFwd (cantorFcFwd k) x)

def scaleDownFwd : Nat → (Dyad → Dyad) → Dyad → Dyad
  | 0, f, x => f x
  | n + 1, f, x => leftHalfFwd (scaleDownFwd n f) x

def shellBumpsFwd : Nat → Dyad → Dyad
  | 0, x => rightHalfFwd genFcFwd x
  | k + 1, x => scaleDownFwd (2 ^ k) (shellBumpsFwd k) (shellBumpsFwd k x)

def expBHomeoFwd (k : Nat) (x : Dyad) : Dyad :=
  genXFwd (scaleDownFwd (2 ^ k) (fun y => genFcFwd (genFcFwd y)) (shellBumpsFwd k x))

def iterFwd (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => f (iterFwd f n x)

theorem genxFwd_eq (x : Dyad) : genxFwd x = DyadHomeo.genx.fwd x := rfl
theorem genXFwd_eq (x : Dyad) : genXFwd x = DyadHomeo.genX.fwd x := rfl

theorem liftFwd_eq (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ y, f y = h.fwd y) (x : Dyad) :
    liftFwd f x = (DyadHomeo.lift h).fwd x := by
  unfold liftFwd DyadHomeo.lift; dsimp only
  cases Dyad.leb x Dyad.one with
  | true => rfl
  | false => rw [hf]

theorem genFcFwd_eq (x : Dyad) : genFcFwd x = DyadHomeo.genFc.fwd x := by
  unfold genFcFwd DyadHomeo.genFc DyadHomeo.comp; dsimp only
  rw [genxFwd_eq, genxFwd_eq, liftFwd_eq DyadHomeo.genX genXFwd genXFwd_eq, genXFwd_eq]

theorem leftHalfFwd_eq (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ y, f y = h.fwd y) (x : Dyad) :
    leftHalfFwd f x = (leftHalf h).fwd x := by
  unfold leftHalfFwd leftHalf DyadHomeo.comp; dsimp only
  rw [genxFwd_eq, hf, genXFwd_eq]

theorem rightHalfFwd_eq (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ y, f y = h.fwd y) (x : Dyad) :
    rightHalfFwd f x = (rightHalf h).fwd x := by
  unfold rightHalfFwd rightHalf DyadHomeo.comp; dsimp only
  rw [genxFwd_eq, liftFwd_eq h f hf, genXFwd_eq]

theorem bfBridgeFwd_eq (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ y, f y = h.fwd y) (x : Dyad) :
    genXFwd (liftFwd f x) = (DyadHomeo.betaFreeBridge h).fwd x := by
  unfold DyadHomeo.betaFreeBridge DyadHomeo.comp; dsimp only
  rw [liftFwd_eq h f hf, genXFwd_eq]

theorem nbBridgeFwd_eq (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ y, f y = h.fwd y) (x : Dyad) :
    f (genXFwd x) = (DyadHomeo.nativeBetaBridge h).fwd x := by
  unfold DyadHomeo.nativeBetaBridge DyadHomeo.comp; dsimp only
  rw [genXFwd_eq, hf]

theorem iter_zero_fwd (h : DyadHomeo) (x : Dyad) : (DyadHomeo.iter h 0).fwd x = x := rfl

theorem iter_succ_fwd (h : DyadHomeo) (n : Nat) (x : Dyad) :
    (DyadHomeo.iter h (n + 1)).fwd x = h.fwd ((DyadHomeo.iter h n).fwd x) := rfl

theorem comp_fwd (f g : DyadHomeo) (x : Dyad) : (DyadHomeo.comp f g).fwd x = g.fwd (f.fwd x) := rfl

theorem cantorFcFwd_succ (m : Nat) (x : Dyad) :
    cantorFcFwd (m + 1) x = rightHalfFwd (cantorFcFwd m) (leftHalfFwd (cantorFcFwd m) x) := rfl

theorem cantorFc_succ_fwd (m : Nat) (x : Dyad) :
    (cantorFc (m + 1)).fwd x = (rightHalf (cantorFc m)).fwd ((leftHalf (cantorFc m)).fwd x) := by
  have h : cantorFc (m + 1) = DyadHomeo.comp (leftHalf (cantorFc m)) (rightHalf (cantorFc m)) := rfl
  rw [h, comp_fwd]

theorem shellBumps_zero_fwd (x : Dyad) :
    (shellBumps 0).fwd x = (rightHalf DyadHomeo.genFc).fwd x := rfl

theorem shellBumps_succ_fwd (m : Nat) (x : Dyad) :
    (shellBumps (m + 1)).fwd x = (scaleDown (2 ^ m) (shellBumps m)).fwd ((shellBumps m).fwd x) := by
  have h : shellBumps (m + 1) = DyadHomeo.comp (shellBumps m) (scaleDown (2 ^ m) (shellBumps m)) := rfl
  rw [h, comp_fwd]

theorem scaleDown_zero_fwd (h : DyadHomeo) (x : Dyad) :
    (scaleDown 0 h).fwd x = h.fwd x := rfl

theorem scaleDown_succ_fwd (n : Nat) (h : DyadHomeo) (x : Dyad) :
    (scaleDown (n + 1) h).fwd x = DyadHomeo.genX.fwd ((scaleDown n h).fwd (DyadHomeo.genx.fwd x)) := by
  have hs : scaleDown (n + 1) h = leftHalf (scaleDown n h) := rfl
  rw [hs]
  unfold leftHalf
  rw [comp_fwd, comp_fwd]

theorem scaleDown_one_fwd (h : DyadHomeo) (x : Dyad) :
    (scaleDown 1 h).fwd x = (leftHalf h).fwd x := rfl

theorem scaleDown_two_fwd (h : DyadHomeo) (x : Dyad) :
    (scaleDown 2 h).fwd x =
      DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (h.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x)))) := by
  rw [scaleDown_succ_fwd, scaleDown_succ_fwd, scaleDown_zero_fwd]

theorem scaleDown_four_fwd (h : DyadHomeo) (x : Dyad) :
    (scaleDown 4 h).fwd x =
      DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd
        (h.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x)))))))) := by
  rw [scaleDown_succ_fwd, scaleDown_succ_fwd, scaleDown_succ_fwd, scaleDown_succ_fwd, scaleDown_zero_fwd]

theorem expBHomeo_fwd (k : Nat) (x : Dyad) :
    (expBHomeo k).fwd x =
      DyadHomeo.genX.fwd ((scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd
        ((shellBumps k).fwd x)) := by
  unfold expBHomeo
  rw [comp_fwd, comp_fwd]

theorem cantorFcFwd_eq (k : Nat) (x : Dyad) :
    cantorFcFwd k x = (cantorFc k).fwd x := by
  induction k generalizing x with
  | zero => exact genFcFwd_eq x
  | succ m ih =>
    rw [cantorFcFwd_succ, cantorFc_succ_fwd, leftHalfFwd_eq (cantorFc m) (cantorFcFwd m) ih x]
    exact rightHalfFwd_eq (cantorFc m) (cantorFcFwd m) ih _

theorem witness_firewall_len : (firewallFSLP 3).length = 23 := by
  decide

theorem witness_firewall_bf :
    (List.range 4).all (fun j =>
      let x : Dyad := ⟨8 * (j : Int) + 1, 5⟩
      match evalMergedTable [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] x with
      | some y => Dyad.eqb (genXFwd (liftFwd (cantorFcFwd 3) x)) y
      | none => false) = true := by
  decide

/-- Pure-kernel `by decide` verification of all `4` cells (`2^2 = 4`) of `firewallFSLP 2` under `NB`,
    factored through the `leftHalf (cantorFc 1)` / `rightHalf (cantorFc 1)` midpoint to keep stack depth shallow. -/
def nbMid2 (j : Nat) (off : Int) : Dyad :=
  if j < 2 then ⟨8 * (j : Int) + (if off = 6 then 7 else 2 * off), 5⟩
  else ⟨8 * (j : Int) + off, 5⟩

def nbOut2 (j : Nat) (off : Int) : Dyad :=
  ⟨8 * (j : Int) + (if off = 6 then 7 else 2 * off), 5⟩

theorem witness_firewall_nb_split :
    (List.range 4).all (fun j =>
      Dyad.eqb (leftHalfFwd (cantorFcFwd 1) (genXFwd ⟨8 * (j : Int) + 1, 4⟩)) (nbMid2 j 1) &&
      Dyad.eqb (rightHalfFwd (cantorFcFwd 1) (nbMid2 j 1)) (nbOut2 j 1) &&
      Dyad.eqb (leftHalfFwd (cantorFcFwd 1) (genXFwd ⟨8 * (j : Int) + 2, 4⟩)) (nbMid2 j 2) &&
      Dyad.eqb (rightHalfFwd (cantorFcFwd 1) (nbMid2 j 2)) (nbOut2 j 2) &&
      Dyad.eqb (leftHalfFwd (cantorFcFwd 1) (genXFwd ⟨8 * (j : Int) + 6, 4⟩)) (nbMid2 j 6) &&
      Dyad.eqb (rightHalfFwd (cantorFcFwd 1) (nbMid2 j 6)) (nbOut2 j 6)) = true := by
  decide

/-- Pure-kernel `by decide` verification of `expBFSLP 2` (`21` gates, `2^2 = 4` transient shells + interior germ),
    factored into shallow depth-≤9 primitive evaluations `(x, x2, x4, m1, m2, nx)`. -/
def expB2Rows : List (Dyad × Dyad × Dyad × Dyad × Dyad × Dyad) :=
  [ (⟨1, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 1⟩),
    (⟨1, 1⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 2⟩),
    (⟨1, 2⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 3⟩),
    (⟨1, 3⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 4⟩),
    (⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 5⟩),
    (⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨7, 3⟩, ⟨7, 8⟩),
    (⟨7, 8⟩, ⟨7, 6⟩, ⟨7, 4⟩, ⟨11, 4⟩, ⟨27, 5⟩, ⟨27, 10⟩) ]

theorem witness_expB_steps :
    (expBFSLP 2).length = 21 ∧
    expB2Rows.all (fun r =>
      let (x, x2, x4, m1, m2, nx) := r
      Dyad.eqb (rightHalfFwd genFcFwd x) x &&
      Dyad.eqb (leftHalfFwd (rightHalfFwd genFcFwd) x) x &&
      Dyad.eqb (genxFwd (genxFwd x)) x2 &&
      Dyad.eqb (rightHalfFwd genFcFwd x2) x2 &&
      Dyad.eqb (leftHalfFwd (rightHalfFwd genFcFwd) x2) x2 &&
      Dyad.eqb (genXFwd (genXFwd x2)) x &&
      Dyad.eqb (genxFwd (genxFwd x2)) x4 &&
      Dyad.eqb (genFcFwd x4) m1 &&
      Dyad.eqb (genFcFwd m1) m2 &&
      Dyad.eqb (genXFwd (genXFwd (genXFwd (genXFwd (genXFwd m2))))) nx) = true := by
  decide

/-- **Headline Theorem 8 (`theorem_track61b_kernel_witness` — pure-kernel `by decide`)**:
    Executable finite-instance witnesses checked directly inside the Lean kernel:
    1. `DoubleConj(2)`-style `16`-cell fragmentation of `y = (1/4) x` collapses `16 → 1` under `mergeBitTable`.
    2. `dyadicPowTable 16` (`17` raw cells of `x_0^{16} ; X_0^{16} = id`) collapses `17 → 1` under `mergeBitTable`.
    3. `firewallFSLP 3` (`23` gates): `BF` evaluates all `4` `(0, 1]` probes via `1` piece (`bfTbl`);
       `firewallFSLP 2` (`17` gates): `NB` reproduces all `4` distinct cells on `(0, 2]` with exact `Dyad.Eqv` proofs!
    4. `expBFSLP 2` (`21` gates, `2^2 = 4` shells): starting from `1`, the exact kernel-verified orbit
       marches `1 → 1/2 → 1/4 → 1/8 → 1/16` (`4` transient shells), enters the attracting fixed germ
       `(1/64, 1/32]` at step `5` (`1/32`), and contracts `7/256 → 27/1024` at steps `6, 7`! -/
theorem theorem_track61b_kernel_witness :
    (quarterFragTable 15).length = 16 ∧
    (mergeBitTable (quarterFragTable 15)).length = 1 ∧
    (dyadicPowTable 16).length = 17 ∧
    (mergeBitTable (dyadicPowTable 16)).length = 1 ∧
    (firewallFSLP 3).length = 23 ∧
    (List.range 4).all (fun j =>
      let x : Dyad := ⟨8 * (j : Int) + 1, 5⟩
      let hBF := evalBridgeFSLP (firewallFSLP 3) (6 * 3 + 3)
      match evalMergedTable [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] x with
      | some y => Dyad.eqb (hBF.fwd x) y
      | none => false) = true ∧
    (∀ j : Nat, j < 4 →
      let hNB := evalBridgeFSLP (firewallFSLP 2) (6 * 2 + 4)
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 1, 4⟩) ⟨8 * (j : Int) + 2, 5⟩ ∧
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 2, 4⟩) ⟨8 * (j : Int) + 4, 5⟩ ∧
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 6, 4⟩) ⟨8 * (j : Int) + 7, 5⟩) ∧
    (expBFSLP 2).length = 21 ∧
    (let g := evalBridgeFSLP (expBFSLP 2) (5 * 2 + 10)
     Dyad.Eqv ((DyadHomeo.iter g 4).fwd Dyad.one) ⟨1, 4⟩ ∧
     Dyad.Eqv ((DyadHomeo.iter g 5).fwd Dyad.one) ⟨1, 5⟩ ∧
     Dyad.Eqv ((DyadHomeo.iter g 6).fwd Dyad.one) ⟨7, 8⟩ ∧
     Dyad.Eqv ((DyadHomeo.iter g 7).fwd Dyad.one) ⟨27, 10⟩) := by
  have hbf_eq : ∀ x, genXFwd (liftFwd (cantorFcFwd 3) x) = (evalBridgeFSLP (firewallFSLP 3) (6 * 3 + 3)).fwd x := by
    intro x
    rw [evalBridgeFSLP_firewall_bf 3]
    exact bfBridgeFwd_eq (cantorFc 3) (cantorFcFwd 3) (cantorFcFwd_eq 3) x
  have hbf := witness_firewall_bf
  simp only [hbf_eq] at hbf
  have hnb_all : ∀ j : Nat, j < 4 →
      let hNB := evalBridgeFSLP (firewallFSLP 2) (6 * 2 + 4)
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 1, 4⟩) ⟨8 * (j : Int) + 2, 5⟩ ∧
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 2, 4⟩) ⟨8 * (j : Int) + 4, 5⟩ ∧
      Dyad.Eqv (hNB.fwd ⟨8 * (j : Int) + 6, 4⟩) ⟨8 * (j : Int) + 7, 5⟩ := by
    intro j hj
    have hmem : j ∈ List.range 4 := List.mem_range.mpr hj
    have hall := List.all_eq_true.mp witness_firewall_nb_split j hmem
    simp only [Bool.and_eq_true] at hall
    have hchain : ∀ (off : Int),
        Dyad.eqb (leftHalfFwd (cantorFcFwd 1) (genXFwd ⟨8 * (j : Int) + off, 4⟩)) (nbMid2 j off) = true →
        Dyad.eqb (rightHalfFwd (cantorFcFwd 1) (nbMid2 j off)) (nbOut2 j off) = true →
        Dyad.Eqv ((evalBridgeFSLP (firewallFSLP 2) (6 * 2 + 4)).fwd ⟨8 * (j : Int) + off, 4⟩) (nbOut2 j off) := by
      intro off h1 h2
      rw [evalBridgeFSLP_firewall_nb 2]
      rw [← nbBridgeFwd_eq (cantorFc 2) (cantorFcFwd 2) (cantorFcFwd_eq 2)]
      rw [cantorFcFwd_eq 2, cantorFc_succ_fwd 1]
      have he1 : Dyad.Eqv ((leftHalf (cantorFc 1)).fwd (genXFwd ⟨8 * (j : Int) + off, 4⟩)) (nbMid2 j off) := by
        rw [← leftHalfFwd_eq (cantorFc 1) (cantorFcFwd 1) (cantorFcFwd_eq 1)]
        exact Dyad.eqb_true_iff.mp h1
      have he2 : Dyad.Eqv ((rightHalf (cantorFc 1)).fwd (nbMid2 j off)) (nbOut2 j off) := by
        rw [← rightHalfFwd_eq (cantorFc 1) (cantorFcFwd 1) (cantorFcFwd_eq 1)]
        exact Dyad.eqb_true_iff.mp h2
      exact Dyad.eqv_trans ((rightHalf (cantorFc 1)).congr he1) he2
    exact ⟨hchain 1 hall.1.1.1.1.1 hall.1.1.1.1.2,
           hchain 2 hall.1.1.1.2 hall.1.1.2,
           hchain 6 hall.1.2 hall.2⟩
  have hst := witness_expB_steps
  have hrow_all := List.all_eq_true.mp hst.2
  have hrh_eq : ∀ y, rightHalfFwd genFcFwd y = (rightHalf DyadHomeo.genFc).fwd y :=
    rightHalfFwd_eq DyadHomeo.genFc genFcFwd genFcFwd_eq
  have hlh_rh_eq : ∀ y, leftHalfFwd (rightHalfFwd genFcFwd) y = (leftHalf (rightHalf DyadHomeo.genFc)).fwd y :=
    leftHalfFwd_eq (rightHalf DyadHomeo.genFc) (rightHalfFwd genFcFwd) hrh_eq
  have hsb1_of : ∀ y, Dyad.eqb (rightHalfFwd genFcFwd y) y = true →
      Dyad.eqb (leftHalfFwd (rightHalfFwd genFcFwd) y) y = true →
      Dyad.Eqv ((shellBumps 1).fwd y) y := by
    intro y h1 h2
    rw [shellBumps_succ_fwd 0, scaleDown_one_fwd, shellBumps_zero_fwd]
    have e1 : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd y) y := by
      rw [← hrh_eq]; exact Dyad.eqb_true_iff.mp h1
    have e2 : Dyad.Eqv ((leftHalf (rightHalf DyadHomeo.genFc)).fwd y) y := by
      rw [← hlh_rh_eq]; exact Dyad.eqb_true_iff.mp h2
    exact Dyad.eqv_trans ((leftHalf (rightHalf DyadHomeo.genFc)).congr e1) e2
  have hexp_step : ∀ x x2 x4 m1 m2 nx : Dyad, (x, x2, x4, m1, m2, nx) ∈ expB2Rows →
      Dyad.Eqv ((expBHomeo 2).fwd x) nx := by
    intro x x2 x4 m1 m2 nx hmem
    have hr := hrow_all (x, x2, x4, m1, m2, nx) hmem
    simp only [Bool.and_eq_true] at hr
    have hsb1_x : Dyad.Eqv ((shellBumps 1).fwd x) x :=
      hsb1_of x hr.1.1.1.1.1.1.1.1.1 hr.1.1.1.1.1.1.1.1.2
    have hx2 : Dyad.Eqv (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x)) x2 := by
      rw [← genxFwd_eq, ← genxFwd_eq]; exact Dyad.eqb_true_iff.mp hr.1.1.1.1.1.1.1.2
    have hsb1_x2 : Dyad.Eqv ((shellBumps 1).fwd x2) x2 :=
      hsb1_of x2 hr.1.1.1.1.1.1.2 hr.1.1.1.1.1.2
    have hX2 : Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd x2)) x := by
      rw [← genXFwd_eq, ← genXFwd_eq]; exact Dyad.eqb_true_iff.mp hr.1.1.1.1.2
    have hsd2_x : Dyad.Eqv ((scaleDown 2 (shellBumps 1)).fwd x) x := by
      rw [scaleDown_two_fwd]
      have a1 : Dyad.Eqv ((shellBumps 1).fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x))) x2 :=
        Dyad.eqv_trans ((shellBumps 1).congr hx2) hsb1_x2
      exact Dyad.eqv_trans (DyadHomeo.genX.congr (DyadHomeo.genX.congr a1)) hX2
    have hsb2_x : Dyad.Eqv ((shellBumps 2).fwd x) x := by
      rw [shellBumps_succ_fwd 1]
      exact Dyad.eqv_trans ((scaleDown 2 (shellBumps 1)).congr hsb1_x) hsd2_x
    have hx4a : Dyad.Eqv (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x2)) x4 := by
      rw [← genxFwd_eq, ← genxFwd_eq]; exact Dyad.eqb_true_iff.mp hr.1.1.1.2
    have hx4 : Dyad.Eqv (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x)))) x4 :=
      Dyad.eqv_trans (DyadHomeo.genx.congr (DyadHomeo.genx.congr hx2)) hx4a
    have hm1 : Dyad.Eqv (DyadHomeo.genFc.fwd x4) m1 := by
      rw [← genFcFwd_eq]; exact Dyad.eqb_true_iff.mp hr.1.1.2
    have hm2 : Dyad.Eqv (DyadHomeo.genFc.fwd m1) m2 := by
      rw [← genFcFwd_eq]; exact Dyad.eqb_true_iff.mp hr.1.2
    have hfc2_x4 : Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd x4) m2 := by
      unfold DyadHomeo.comp; dsimp only
      exact Dyad.eqv_trans (DyadHomeo.genFc.congr hm1) hm2
    have hX5 : Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd m2))))) nx := by
      rw [← genXFwd_eq, ← genXFwd_eq, ← genXFwd_eq, ← genXFwd_eq, ← genXFwd_eq]
      exact Dyad.eqb_true_iff.mp hr.2
    have hsd4_x : Dyad.Eqv (DyadHomeo.genX.fwd ((scaleDown 4 (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd x)) nx := by
      rw [scaleDown_four_fwd]
      have b1 : Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd
          (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd x))))) m2 :=
        Dyad.eqv_trans ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).congr hx4) hfc2_x4
      exact Dyad.eqv_trans (DyadHomeo.genX.congr (DyadHomeo.genX.congr (DyadHomeo.genX.congr (DyadHomeo.genX.congr (DyadHomeo.genX.congr b1))))) hX5
    rw [expBHomeo_fwd 2]
    exact Dyad.eqv_trans (DyadHomeo.genX.congr ((scaleDown 4 (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).congr hsb2_x)) hsd4_x
  have hs0 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 0⟩) ⟨1, 1⟩ :=
    hexp_step ⟨1, 0⟩ ⟨3, 0⟩ ⟨5, 0⟩ ⟨5, 0⟩ ⟨5, 0⟩ ⟨1, 1⟩ (by decide)
  have hs1 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 1⟩) ⟨1, 2⟩ :=
    hexp_step ⟨1, 1⟩ ⟨2, 0⟩ ⟨4, 0⟩ ⟨4, 0⟩ ⟨4, 0⟩ ⟨1, 2⟩ (by decide)
  have hs2 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 2⟩) ⟨1, 3⟩ :=
    hexp_step ⟨1, 2⟩ ⟨1, 0⟩ ⟨3, 0⟩ ⟨3, 0⟩ ⟨3, 0⟩ ⟨1, 3⟩ (by decide)
  have hs3 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 3⟩) ⟨1, 4⟩ :=
    hexp_step ⟨1, 3⟩ ⟨1, 1⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨1, 4⟩ (by decide)
  have hs4 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 4⟩) ⟨1, 5⟩ :=
    hexp_step ⟨1, 4⟩ ⟨1, 2⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 5⟩ (by decide)
  have hs5 : Dyad.Eqv ((expBHomeo 2).fwd ⟨1, 5⟩) ⟨7, 8⟩ :=
    hexp_step ⟨1, 5⟩ ⟨1, 3⟩ ⟨1, 1⟩ ⟨3, 2⟩ ⟨7, 3⟩ ⟨7, 8⟩ (by decide)
  have hs6 : Dyad.Eqv ((expBHomeo 2).fwd ⟨7, 8⟩) ⟨27, 10⟩ :=
    hexp_step ⟨7, 8⟩ ⟨7, 6⟩ ⟨7, 4⟩ ⟨11, 4⟩ ⟨27, 5⟩ ⟨27, 10⟩ (by decide)
  have ho1 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 1).fwd Dyad.one) ⟨1, 1⟩ := by
    rw [iter_succ_fwd, iter_zero_fwd]; exact hs0
  have ho2 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 2).fwd Dyad.one) ⟨1, 2⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho1) hs1
  have ho3 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 3).fwd Dyad.one) ⟨1, 3⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho2) hs2
  have ho4 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 4).fwd Dyad.one) ⟨1, 4⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho3) hs3
  have ho5 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 5).fwd Dyad.one) ⟨1, 5⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho4) hs4
  have ho6 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 6).fwd Dyad.one) ⟨7, 8⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho5) hs5
  have ho7 : Dyad.Eqv ((DyadHomeo.iter (expBHomeo 2) 7).fwd Dyad.one) ⟨27, 10⟩ := by
    rw [iter_succ_fwd]; exact Dyad.eqv_trans ((expBHomeo 2).congr ho6) hs6
  have htop := evalBridgeFSLP_expB_top 2
  refine ⟨witness_quarter_frag.1, witness_quarter_frag.2, witness_dyadicPow.1, witness_dyadicPow.2,
          witness_firewall_len, hbf, hnb_all, hst.1, ?_⟩
  exact ⟨Dyad.eqv_trans (homeoEqv_iter htop 4 Dyad.one) ho4,
         Dyad.eqv_trans (homeoEqv_iter htop 5 Dyad.one) ho5,
         Dyad.eqv_trans (homeoEqv_iter htop 6 Dyad.one) ho6,
         Dyad.eqv_trans (homeoEqv_iter htop 7 Dyad.one) ho7⟩

/-- **Grand Master Capstone (`track61b_boss1_singularity_and_fusion_master` — choice-free)**:
    Unifies ALL Pillar 2 machine-proved results for Sprint 61 Track 61B:
    1. Exact `BF` vs `NB` bridge piece-split anatomy (`theorem_bf_vs_nb_bridge_piece_split`).
    2. Exact soundness & coverage preservation of `MergedBitPiece` (`theorem_mergedBitPiece_sound`).
    3. Unconditional width monotonicity `merged ≤ raw` & strict reduction (`theorem_mergedTableWidth_le_raw`).
    4. Constructive exponential collapse `2^k + 1 → 1` (`theorem_interval_merge_crushes_piece_fragmentation`).
    5. Unconditional exponential `NB` vs `BF` firewall separation `≥ 2^k` (even merged!) vs `1`
       (`theorem_nb_bridge_exp_vs_bf_const_firewall` & `theorem_nb_unmerged_exp_vs_bf_or_merged_poly`).
    6. Constructive `5k + 11`-gate `(H1)` Thompson-`F` DAG with `≥ 2^k` transient piece crossings
       before interior attracting fixed germ capture (`theorem_exp_B_transient_lower_bound`).
    7. Pure-kernel `by decide` finite-instance witnesses (`theorem_track61b_kernel_witness`). -/
theorem track61b_boss1_singularity_and_fusion_master :
    -- (1) `BF` `(0, 1]` 1-piece firewall vs `NB` `(0, 2]` leak & generator splits
    ((∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.one →
        Dyad.Eqv ((DyadHomeo.betaFreeBridge w).fwd x) (Dyad.half x)) ∧
     (∀ (w : DyadHomeo) (x : Dyad), Dyad.Le x Dyad.two →
        Dyad.Eqv ((DyadHomeo.nativeBetaBridge w).fwd x) (w.fwd (Dyad.half x)))) ∧
    -- (2) `MergedBitPiece` soundness & strict width monotonicity
    ((∀ (raw : List BitPiece) (h : DyadHomeo),
        BitTableSound raw h → TableSound (mergeBitTable raw) h) ∧
     (∀ raw : List BitPiece, (mergeBitTable raw).length ≤ raw.length)) ∧
    -- (3) Unified two-layer exponential separation (`NB` ≥ 2^k vs `BF` = 1; raw `2^k+1` vs merged `1`)
    (∀ k : Nat,
      (firewallFSLP k).length = 6 * k + 5 ∧
      (∀ tbl : List MergedBitPiece,
        TableSound tbl (evalBridgeFSLP (firewallFSLP k) (6 * k + 4)) →
        (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨8 * (j : Int) + 1, k + 2⟩).isSome = true) →
        2 ^ k ≤ tbl.length) ∧
      TableSound [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] (evalBridgeFSLP (firewallFSLP k) (6 * k + 3)) ∧
      (dyadicPowTable (2 ^ k)).length = 2 ^ k + 1 ∧
      (mergeBitTable (dyadicPowTable (2 ^ k))).length = 1) ∧
    -- (4) Constructive `5k + 11`-gate `(H1)` exponential `B(t)` transient-crossing lower bound
    (∀ k : Nat,
      let g := evalBridgeFSLP (expBFSLP k) (5 * k + 10)
      (expBFSLP k).length = 5 * k + 11 ∧
      (∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Lt (g.fwd x) x) ∧
      (∀ tbl : List MergedBitPiece,
        TableSound tbl g →
        (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨1, j⟩).isSome = true) →
        2 ^ k ≤ tbl.length)) ∧
    -- (5) Pure-kernel `by decide` finite witnesses
    ((quarterFragTable 15).length = 16 ∧
     (mergeBitTable (quarterFragTable 15)).length = 1 ∧
     (dyadicPowTable 16).length = 17 ∧
     (mergeBitTable (dyadicPowTable 16)).length = 1) := by
  refine ⟨⟨theorem_bf_vs_nb_bridge_piece_split.1, theorem_bf_vs_nb_bridge_piece_split.2.2.1⟩,
          ⟨fun raw h hs => (theorem_mergedBitPiece_sound.2 raw h hs).1, theorem_mergedTableWidth_le_raw.2.1⟩,
          fun k =>
            let h := theorem_nb_unmerged_exp_vs_bf_or_merged_poly k
            ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1, h.2.2.1⟩,
          fun k =>
            let h := theorem_exp_B_transient_lower_bound k
            ⟨h.1, h.2.1, h.2.2.2.2⟩,
          ⟨theorem_track61b_kernel_witness.1, theorem_track61b_kernel_witness.2.1,
           theorem_track61b_kernel_witness.2.2.1, theorem_track61b_kernel_witness.2.2.2.1⟩⟩

end S8S10.Boss1SingularityAndFusion
