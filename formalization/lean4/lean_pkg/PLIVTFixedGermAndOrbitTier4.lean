/-!
# Sprint 60 — Track 60B (`s8s10-cdd101`):
# Cross-Track Unification `(H1) ∧ Expansion ⇒ Guaranteed Interior Contracting Fixed Germ`
# (Constructive PL-IVT in Thompson's F) & Strict 4-Tier Non-Self-Similar OrbitJump Boundary

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends ONLY on a subset of `{propext, Quot.sound}`).

## Architecture of Machine-Verified Results
1. **Part 0 — Constructive Pigeonhole, Exact Signed Dyadics (`Dyad`), Exact Rationals (`RatQ`), & `CompDAG`**:
   - Constructive `DecidableEq` pigeonhole `length_ge_of_inj_into`.
   - Exact canonical signed dyadic rationals `Dyad := (num : Int, exp : Nat)` and exact rationals
     `RatQ := (num : Int, den : Nat, hden : 0 < den)` for non-dyadic fixed points `p_* = (2^d * c) / (2^d - 1)`
     and geometric convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`.
   - `CompDAG` (`.empty`, `.leaf`, `.shift`, `.cat`, `.comp`), exact lazy point evaluator `evalNode`,
     and local affine-piece records `AffPieceRec`.
2. **Part 1 — Unconditional Constructive Piecewise-Linear IVT & Attracting Fixed-Germ Theorem in Thompson's F**:
   - `PAHomeo` (continuous piecewise-dyadic-affine maps on `[0, ∞)` with slopes `2^s`, `s : Int`).
   - `paIVTFindGerm`: computable finder returning a contracting affine piece `[lo, hi] ⊆ [a, b]` (`slope ≤ -1`).
   - **`theorem_pa_ivt_interior_attracting_fixed_germ`**: for EVERY `g : PAHomeo` with `g.WF` and ANY
     `0 ≤ a < b` with `a < g(a)` and `g(b) ≤ b`, constructively yields `fg : SelfCapturingFixedGerm g.eval`
     on `[lo, hi] ⊆ [a, b]` with `fg.slope ≤ -1` (`2^s ≤ 1/2`), exact rational fixed point `p_* ∈ (lo, hi]`,
     forever capture, and geometric convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`.
   - **`theorem_pa_ivt_dual_downward_fixed_germ`**: dual downward crossing (`a ≤ g(a) ∧ g(b) < b`).
   - **`theorem_H1_and_expand_forces_interior_fixed_germ`** & **`theorem_H1_and_a0_pos_forces_interior_fixed_germ`**:
     direct cross-track unification proving `(H1) (RightmostLeId g) ∧ (∃ x0 > 0, g(x0) > x0)` (and in particular
     `(H1) ∧ g(0) = 0 ∧ a_0 ≥ 1`) mathematically FORCES a strictly interior attracting `SelfCapturingFixedGerm`
     with `0 < lo < p_* < r` (`p_* ∈ (0, 1)` when `r ≤ 1`).
   - **`theorem_commutator_bump_forces_interior_fixed_germ`**: corollary for `a_0 = 0, a_∞ = 0` commutators.
3. **Part 2 — PL-IVT Powered `RangeTable_DAG + FixedGermJump` `DetPolyRAM`**:
   - **`theorem_bounded_crossing_H1_compdag_detPolyRAM`**: automatically extracts the PL-IVT fixed germ from
     `(H1)` + expansion on each iterated `CompDAG` node and proves 100% exactness, `W_ext ≤ B + 2`, and
     `DetPolyRAM` cost `≤ u * ((B + 1) * (2 * B + 2) + 1)` independent of exponential iteration counts `2^s`.
4. **Part 3 — Strict 4-Tier OrbitJump Obstruction (`Naive ⊊ Additive ⊊ Multiplicative ⊊ Non-Self-Similar CompDAG`)**:
   - Constructive Thue-Morse aperiodicity `theorem_thueMorse_aperiodic` (`∀ r ≥ 1, ∃ m ≤ r, tm m ≠ tm (m + r)`).
   - `nonSelfSimilarStaircase k` (`5 * k + 14` nodes): exact orbit `19 * 2^{2^k} - 2`, defeats Tier 1 `Naive`
     (`≥ 2^k`), refutes EVERY Tier 2 `Additive` period (`∀ p > 0, g_0(17) + p < g_0(17 + p)`), refutes EVERY
     Tier 3 `Multiplicative` scaling (`∀ r ≥ 1, g_0(2^r * 17) < 2^r * g_0(17)`), AND exhibits aperiodic
     Thue-Morse shell slopes (`4` vs `1`) for all `1 ≤ r < 2^{k-1}` (**`theorem_nonSelfSimilar_staircase_beats_all_3_orbitjump_tiers`**).
5. **Part 4 — Parametric & Pure-Kernel Closed-UTLC Witnesses & Grand Master Capstone**:
   - Parametric `Cpl_H7jK1_n{k}e1` (`∀ k ≥ 4`) fixed germ `p_*(k) = (2^k - 1)^2 / (2^{2k} - 2)`,
     parametric `utEqExp_H2(k)` (`∀ k ≥ 3`) full `PAHomeo` PL-IVT instantiation, pure-kernel witnesses
     (`utEqExp_H2(3)`, `utE_pr6` (`B = 3`), `H2_3 ∘ L^2(H2_3)` (`B = 4`), `Cpl_3way@st1258/1931`,
     `nonSelfSimilarStaircase 3`), and **`track60b_pl_ivt_fixed_germ_and_orbit_tier4_master`**.
-/

namespace S8S10.PLIVTFixedGermAndOrbitTier4

-- =============================================================================
-- PART 0: Constructive Pigeonhole, Exact Signed Dyadics (`Dyad`),
--         Exact Rationals (`RatQ`), & `CompDAG`
-- =============================================================================

section ConstructiveCore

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

theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs ys : List α}, IsNodup xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys ⟨hnot, hnd⟩ hsub
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ removeAll a ys := by
      intro x hx
      refine mem_removeAll.mpr ⟨hsub x (List.mem_cons_of_mem a hx), ?_⟩
      intro hxa; subst hxa; exact hnot hx
    have h1 := ih hnd hsub'
    have h2 := length_removeAll_lt_of_mem ha
    simp only [List.length_cons]
    omega

def buildWitnessList (f : Nat → α) : Nat → List α
  | 0 => []
  | k + 1 => f k :: buildWitnessList f k

theorem length_buildWitnessList (f : Nat → α) (k : Nat) :
    (buildWitnessList f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildWitnessList, ih]

theorem mem_buildWitnessList {f : Nat → α} {k : Nat} {y : α} :
    y ∈ buildWitnessList f k ↔ ∃ i < k, f i = y := by
  induction k with
  | zero => simp [buildWitnessList]
  | succ k ih =>
    simp only [buildWitnessList, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨k, Nat.lt_succ_self k, h.symm⟩
      | inr h => rcases h with ⟨i, hi, heq⟩; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
    · intro ⟨i, hi, heq⟩
      by_cases hik : i = k
      · subst hik; exact Or.inl heq.symm
      · exact Or.inr ⟨i, by omega, heq⟩

theorem isNodup_buildWitnessList {f : Nat → α} {k : Nat}
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j) :
    IsNodup (buildWitnessList f k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    unfold buildWitnessList IsNodup
    refine ⟨?_, ih (fun i j hi hj => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))⟩
    intro hmem
    rcases mem_buildWitnessList.mp hmem with ⟨i, hi, heq⟩
    have := hinj i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) heq
    omega

/-- Constructive Pigeonhole Lower Bound (100% choice-free). -/
theorem length_ge_of_inj_into [DecidableEq α] {xs : List α} (k : Nat) (f : Nat → α)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (hmem : ∀ i, i < k → f i ∈ xs) :
    k ≤ xs.length := by
  have hnd := isNodup_buildWitnessList hinj
  have hsub : ∀ y ∈ buildWitnessList f k, y ∈ xs := by
    intro y hy
    rcases mem_buildWitnessList.mp hy with ⟨i, hi, rfl⟩
    exact hmem i hi
  have hle := nodup_length_le_of_subset hnd hsub
  rw [length_buildWitnessList] at hle
  exact hle

/-- `n`-fold iteration `g^n(x)`. -/
def iter (g : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => g (iter g n x)

theorem iter_add (g : α → α) (m n : Nat) (x : α) :
    iter g (m + n) x = iter g m (iter g n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; simp only [iter, ih]

theorem iter_succ_comm (g : α → α) (n : Nat) (x : α) :
    iter g (n + 1) x = iter g n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold iter; rw [ih]

end ConstructiveCore


section ExactDyad

/-- Exact signed dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

def pow2Int (n : Nat) : Int := ((2 ^ n : Nat) : Int)

theorem pow2Int_pos (n : Nat) : (0 : Int) < pow2Int n := by
  unfold pow2Int
  have h : 0 < 2 ^ n := Nat.pow_pos (by omega)
  omega

theorem pow2Int_add (a b : Nat) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int; rw [Nat.pow_add, Int.natCast_mul]

theorem pow2Int_succ (n : Nat) : pow2Int (n + 1) = 2 * pow2Int n := by
  unfold pow2Int; rw [Nat.pow_succ, Int.natCast_mul]; omega

theorem pow2Int_zero : pow2Int 0 = 1 := rfl

theorem pow2Int_mono {a b : Nat} (h : a ≤ b) : pow2Int a ≤ pow2Int b := by
  unfold pow2Int
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  omega

def Dyad.norm (num : Int) : Nat → Dyad
  | 0 => ⟨num, 0⟩
  | e + 1 =>
    if num = 0 then ⟨0, 0⟩
    else if num % 2 = 0 then Dyad.norm (num / 2) e
    else ⟨num, e + 1⟩

def Dyad.IsCanon (d : Dyad) : Prop :=
  (d.num = 0 ∧ d.exp = 0) ∨ (d.num ≠ 0 ∧ (d.exp = 0 ∨ d.num % 2 ≠ 0))

def Dyad.valEq (a b : Dyad) : Prop :=
  a.num * pow2Int b.exp = b.num * pow2Int a.exp

theorem Dyad.norm_valEq (num : Int) (e : Nat) :
    (Dyad.norm num e).valEq ⟨num, e⟩ := by
  induction e generalizing num with
  | zero => rfl
  | succ e ih =>
    unfold Dyad.norm
    by_cases h0 : num = 0
    · subst h0; simp [Dyad.valEq, pow2Int]
    · simp only [h0, ite_false]
      by_cases hev : num % 2 = 0
      · simp only [hev, ite_true]
        have hih := ih (num / 2)
        unfold Dyad.valEq at hih ⊢
        rw [pow2Int_succ]
        have hdiv : 2 * (num / 2) = num := by omega
        calc (Dyad.norm (num / 2) e).num * (2 * pow2Int e)
            = 2 * ((Dyad.norm (num / 2) e).num * pow2Int e) := by ac_rfl
          _ = 2 * ((num / 2) * pow2Int (Dyad.norm (num / 2) e).exp) := by rw [hih]
          _ = (2 * (num / 2)) * pow2Int (Dyad.norm (num / 2) e).exp := by rw [Int.mul_assoc]
          _ = num * pow2Int (Dyad.norm (num / 2) e).exp := by rw [hdiv]
      · simp only [hev, ite_false]; rfl

theorem Dyad.norm_isCanon (num : Int) (e : Nat) : (Dyad.norm num e).IsCanon := by
  induction e generalizing num with
  | zero =>
    unfold Dyad.norm Dyad.IsCanon
    by_cases h0 : num = 0
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr ⟨h0, Or.inl rfl⟩
  | succ e ih =>
    unfold Dyad.norm
    by_cases h0 : num = 0
    · simp only [h0, ite_true]; exact Or.inl ⟨rfl, rfl⟩
    · simp only [h0, ite_false]
      by_cases hev : num % 2 = 0
      · simp only [hev, ite_true]; exact ih (num / 2)
      · simp only [hev, ite_false]; exact Or.inr ⟨h0, Or.inr hev⟩

theorem Dyad.eq_of_isCanon_valEq {a b : Dyad}
    (ha : a.IsCanon) (hb : b.IsCanon) (heq : a.valEq b) : a = b := by
  unfold Dyad.valEq at heq
  have hpa := pow2Int_pos a.exp
  have hpb := pow2Int_pos b.exp
  rcases a with ⟨an, ae⟩; rcases b with ⟨bn, be⟩
  dsimp only at heq hpa hpb
  rcases ha with ⟨rfl, rfl⟩ | ⟨han0, hae⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨hbn0, _⟩
    · rfl
    · simp only [Int.zero_mul] at heq
      have hmul0 : bn * pow2Int 0 = 0 := heq.symm
      rw [pow2Int_zero, Int.mul_one] at hmul0
      exact False.elim (hbn0 hmul0)
  · rcases hb with ⟨rfl, rfl⟩ | ⟨hbn0, hbe⟩
    · simp only [Int.zero_mul, pow2Int_zero, Int.mul_one] at heq
      exact False.elim (han0 heq)
    · have hexp : ae = be := by
        by_cases hlt : ae < be
        · have hsub : be = ae + (be - ae - 1) + 1 := by omega
          have hbe0 : be ≠ 0 := by omega
          have hodd : bn % 2 ≠ 0 := by
            rcases hbe with h | h
            · exact False.elim (hbe0 h)
            · exact h
          rw [hsub, pow2Int_succ, pow2Int_add] at heq
          have hc : an * (2 * pow2Int (be - ae - 1)) = bn := by
            have h1 : (an * (2 * pow2Int (be - ae - 1))) * pow2Int ae = bn * pow2Int ae := by
              calc (an * (2 * pow2Int (be - ae - 1))) * pow2Int ae
                  = an * (2 * (pow2Int ae * pow2Int (be - ae - 1))) := by ac_rfl
                _ = bn * pow2Int ae := heq
            exact Int.eq_of_mul_eq_mul_right (by omega) h1
          have hmod : bn % 2 = 0 := by
            rw [← hc]
            have : an * (2 * pow2Int (be - ae - 1)) = 2 * (an * pow2Int (be - ae - 1)) := by
              rw [Int.mul_left_comm]
            rw [this]; omega
          exact False.elim (hodd hmod)
        · by_cases hgt : be < ae
          · have hsub : ae = be + (ae - be - 1) + 1 := by omega
            have hae0 : ae ≠ 0 := by omega
            have hodd : an % 2 ≠ 0 := by
              rcases hae with h | h
              · exact False.elim (hae0 h)
              · exact h
            rw [hsub, pow2Int_succ, pow2Int_add] at heq
            have hc : bn * (2 * pow2Int (ae - be - 1)) = an := by
              have h1 : (bn * (2 * pow2Int (ae - be - 1))) * pow2Int be = an * pow2Int be := by
                calc (bn * (2 * pow2Int (ae - be - 1))) * pow2Int be
                    = bn * (2 * (pow2Int be * pow2Int (ae - be - 1))) := by ac_rfl
                  _ = an * pow2Int be := heq.symm
              exact Int.eq_of_mul_eq_mul_right (by omega) h1
            have hmod : an % 2 = 0 := by
              rw [← hc]
              have : bn * (2 * pow2Int (ae - be - 1)) = 2 * (bn * pow2Int (ae - be - 1)) := by
                rw [Int.mul_left_comm]
              rw [this]; omega
            exact False.elim (hodd hmod)
          · omega
      subst hexp
      have hnum : an = bn := Int.eq_of_mul_eq_mul_right (by omega) heq
      subst hnum; rfl

def Dyad.ofInt (n : Int) : Dyad := ⟨n, 0⟩
def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩

theorem Dyad.ofInt_isCanon (n : Int) : (Dyad.ofInt n).IsCanon := by
  unfold Dyad.ofInt Dyad.IsCanon; dsimp only
  by_cases h : n = 0
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, Or.inl rfl⟩

def Dyad.add (a b : Dyad) : Dyad :=
  Dyad.norm (a.num * pow2Int b.exp + b.num * pow2Int a.exp) (a.exp + b.exp)

def Dyad.neg (a : Dyad) : Dyad :=
  Dyad.norm (-a.num) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  a.add b.neg

def Dyad.scalePow2 (a : Dyad) (s : Int) : Dyad :=
  if s ≥ 0 then
    Dyad.norm (a.num * pow2Int s.toNat) a.exp
  else
    Dyad.norm a.num (a.exp + (-s).toNat)

def Dyad.mid (a b : Dyad) : Dyad :=
  (a.add b).scalePow2 (-1)

def Dyad.lt (a b : Dyad) : Prop :=
  a.num * pow2Int b.exp < b.num * pow2Int a.exp

def Dyad.le (a b : Dyad) : Prop :=
  a.num * pow2Int b.exp ≤ b.num * pow2Int a.exp

def Dyad.ltBool (a b : Dyad) : Bool :=
  decide (a.num * pow2Int b.exp < b.num * pow2Int a.exp)

def Dyad.leBool (a b : Dyad) : Bool :=
  decide (a.num * pow2Int b.exp ≤ b.num * pow2Int a.exp)

instance (a b : Dyad) : Decidable (Dyad.lt a b) :=
  inferInstanceAs (Decidable (a.num * pow2Int b.exp < b.num * pow2Int a.exp))

instance (a b : Dyad) : Decidable (Dyad.le a b) :=
  inferInstanceAs (Decidable (a.num * pow2Int b.exp ≤ b.num * pow2Int a.exp))

instance (a b : Dyad) : Decidable (Dyad.valEq a b) :=
  inferInstanceAs (Decidable (a.num * pow2Int b.exp = b.num * pow2Int a.exp))

theorem Dyad.leBool_eq_true (a b : Dyad) : a.leBool b = true ↔ Dyad.le a b := by
  simp [Dyad.leBool, Dyad.le]

theorem Dyad.ltBool_eq_true (a b : Dyad) : a.ltBool b = true ↔ Dyad.lt a b := by
  simp [Dyad.ltBool, Dyad.lt]

theorem Dyad.valEq_refl (a : Dyad) : a.valEq a := rfl
theorem Dyad.valEq_symm {a b : Dyad} (h : a.valEq b) : b.valEq a := h.symm

theorem Dyad.valEq_trans {a b c : Dyad} (h1 : a.valEq b) (h2 : b.valEq c) : a.valEq c := by
  unfold Dyad.valEq at h1 h2 ⊢
  have hpb := pow2Int_pos b.exp
  have hm : (a.num * pow2Int c.exp) * pow2Int b.exp = (c.num * pow2Int a.exp) * pow2Int b.exp := by
    calc (a.num * pow2Int c.exp) * pow2Int b.exp
        = (a.num * pow2Int b.exp) * pow2Int c.exp := by rw [Int.mul_right_comm]
      _ = (b.num * pow2Int a.exp) * pow2Int c.exp := by rw [h1]
      _ = (b.num * pow2Int c.exp) * pow2Int a.exp := by rw [Int.mul_right_comm]
      _ = (c.num * pow2Int b.exp) * pow2Int a.exp := by rw [h2]
      _ = (c.num * pow2Int a.exp) * pow2Int b.exp := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hm

theorem Dyad.le_refl (a : Dyad) : Dyad.le a a := Int.le_refl _

theorem Dyad.le_of_lt {a b : Dyad} (h : Dyad.lt a b) : Dyad.le a b := by
  unfold Dyad.lt at h; unfold Dyad.le; omega

theorem Dyad.lt_of_not_le {a b : Dyad} (h : ¬ Dyad.le a b) : Dyad.lt b a := by
  unfold Dyad.le at h; unfold Dyad.lt; omega

theorem Dyad.le_of_not_lt {a b : Dyad} (h : ¬ Dyad.lt a b) : Dyad.le b a := by
  unfold Dyad.lt at h; unfold Dyad.le; omega

theorem Dyad.lt_irrefl (a : Dyad) : ¬ Dyad.lt a a := by
  unfold Dyad.lt; omega

theorem Dyad.lt_trans {a b c : Dyad} (h1 : Dyad.lt a b) (h2 : Dyad.lt b c) : Dyad.lt a c := by
  unfold Dyad.lt at h1 h2 ⊢
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp; have hpc := pow2Int_pos c.exp
  have h1' := Int.mul_lt_mul_of_pos_right h1 hpc
  have h2' := Int.mul_lt_mul_of_pos_right h2 hpa
  have hcomb : (a.num * pow2Int c.exp) * pow2Int b.exp < (c.num * pow2Int a.exp) * pow2Int b.exp := by
    have ha1 : (a.num * pow2Int c.exp) * pow2Int b.exp = (a.num * pow2Int b.exp) * pow2Int c.exp := Int.mul_right_comm ..
    have hb1 : (b.num * pow2Int a.exp) * pow2Int c.exp = (b.num * pow2Int c.exp) * pow2Int a.exp := Int.mul_right_comm ..
    have hc1 : (c.num * pow2Int b.exp) * pow2Int a.exp = (c.num * pow2Int a.exp) * pow2Int b.exp := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem Dyad.le_trans {a b c : Dyad} (h1 : Dyad.le a b) (h2 : Dyad.le b c) : Dyad.le a c := by
  unfold Dyad.le at h1 h2 ⊢
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp; have hpc := pow2Int_pos c.exp
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ pow2Int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ pow2Int a.exp)
  have hcomb : (a.num * pow2Int c.exp) * pow2Int b.exp ≤ (c.num * pow2Int a.exp) * pow2Int b.exp := by
    have ha1 : (a.num * pow2Int c.exp) * pow2Int b.exp = (a.num * pow2Int b.exp) * pow2Int c.exp := Int.mul_right_comm ..
    have hb1 : (b.num * pow2Int a.exp) * pow2Int c.exp = (b.num * pow2Int c.exp) * pow2Int a.exp := Int.mul_right_comm ..
    have hc1 : (c.num * pow2Int b.exp) * pow2Int a.exp = (c.num * pow2Int a.exp) * pow2Int b.exp := Int.mul_right_comm ..
    omega
  exact Int.le_of_mul_le_mul_right hcomb hpb

theorem Dyad.lt_of_lt_of_le {a b c : Dyad} (h1 : Dyad.lt a b) (h2 : Dyad.le b c) : Dyad.lt a c := by
  unfold Dyad.lt at h1 ⊢; unfold Dyad.le at h2
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp; have hpc := pow2Int_pos c.exp
  have h1' := Int.mul_lt_mul_of_pos_right h1 hpc
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ pow2Int a.exp)
  have hcomb : (a.num * pow2Int c.exp) * pow2Int b.exp < (c.num * pow2Int a.exp) * pow2Int b.exp := by
    have ha1 : (a.num * pow2Int c.exp) * pow2Int b.exp = (a.num * pow2Int b.exp) * pow2Int c.exp := Int.mul_right_comm ..
    have hb1 : (b.num * pow2Int a.exp) * pow2Int c.exp = (b.num * pow2Int c.exp) * pow2Int a.exp := Int.mul_right_comm ..
    have hc1 : (c.num * pow2Int b.exp) * pow2Int a.exp = (c.num * pow2Int a.exp) * pow2Int b.exp := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem Dyad.lt_of_le_of_lt {a b c : Dyad} (h1 : Dyad.le a b) (h2 : Dyad.lt b c) : Dyad.lt a c := by
  unfold Dyad.le at h1; unfold Dyad.lt at h2 ⊢
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp; have hpc := pow2Int_pos c.exp
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ pow2Int c.exp)
  have h2' := Int.mul_lt_mul_of_pos_right h2 hpa
  have hcomb : (a.num * pow2Int c.exp) * pow2Int b.exp < (c.num * pow2Int a.exp) * pow2Int b.exp := by
    have ha1 : (a.num * pow2Int c.exp) * pow2Int b.exp = (a.num * pow2Int b.exp) * pow2Int c.exp := Int.mul_right_comm ..
    have hb1 : (b.num * pow2Int a.exp) * pow2Int c.exp = (b.num * pow2Int c.exp) * pow2Int a.exp := Int.mul_right_comm ..
    have hc1 : (c.num * pow2Int b.exp) * pow2Int a.exp = (c.num * pow2Int a.exp) * pow2Int b.exp := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem Dyad.valEq_congr_le {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    Dyad.le a b ↔ Dyad.le a' b' := by
  have aux : ∀ x x' y y' : Dyad, x.valEq x' → y.valEq y' → Dyad.le x y → Dyad.le x' y' := by
    intro x x' y y' hx hy hle
    unfold Dyad.valEq at hx hy; unfold Dyad.le at hle ⊢
    have hpx := pow2Int_pos x.exp; have hpy := pow2Int_pos y.exp
    have hpx' := pow2Int_pos x'.exp; have hpy' := pow2Int_pos y'.exp
    have hmul : (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) ≤
                (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) := by
      have h1 : (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) =
                (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by
        calc (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp)
            = (x'.num * pow2Int x.exp) * (pow2Int y'.exp * pow2Int y.exp) := by ac_rfl
          _ = (x.num * pow2Int x'.exp) * (pow2Int y'.exp * pow2Int y.exp) := by rw [← hx]
          _ = (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by ac_rfl
      have h2 : (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) =
                (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by
        calc (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp)
            = (y'.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int x.exp) := by ac_rfl
          _ = (y.num * pow2Int y'.exp) * (pow2Int x'.exp * pow2Int x.exp) := by rw [← hy]
          _ = (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) (by omega))
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hpx hpy)
  exact ⟨aux a a' b b' ha hb, aux a' a b' b ha.symm hb.symm⟩

theorem Dyad.valEq_congr_lt {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    Dyad.lt a b ↔ Dyad.lt a' b' := by
  have aux : ∀ x x' y y' : Dyad, x.valEq x' → y.valEq y' → Dyad.lt x y → Dyad.lt x' y' := by
    intro x x' y y' hx hy hlt
    unfold Dyad.valEq at hx hy; unfold Dyad.lt at hlt ⊢
    have hpx := pow2Int_pos x.exp; have hpy := pow2Int_pos y.exp
    have hpx' := pow2Int_pos x'.exp; have hpy' := pow2Int_pos y'.exp
    have hmul : (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) <
                (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) := by
      have h1 : (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) =
                (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by
        calc (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp)
            = (x'.num * pow2Int x.exp) * (pow2Int y'.exp * pow2Int y.exp) := by ac_rfl
          _ = (x.num * pow2Int x'.exp) * (pow2Int y'.exp * pow2Int y.exp) := by rw [← hx]
          _ = (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by ac_rfl
      have h2 : (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) =
                (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by
        calc (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp)
            = (y'.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int x.exp) := by ac_rfl
          _ = (y.num * pow2Int y'.exp) * (pow2Int x'.exp * pow2Int x.exp) := by rw [← hy]
          _ = (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hpx' hpy')
    exact Int.lt_of_mul_lt_mul_right hmul (by have := Int.mul_pos hpx hpy; omega)
  exact ⟨aux a a' b b' ha hb, aux a' a b' b ha.symm hb.symm⟩

theorem Dyad.add_isCanon (a b : Dyad) : (a.add b).IsCanon := Dyad.norm_isCanon ..
theorem Dyad.neg_isCanon (a : Dyad) : a.neg.IsCanon := Dyad.norm_isCanon ..
theorem Dyad.sub_isCanon (a b : Dyad) : (a.sub b).IsCanon := Dyad.norm_isCanon ..

theorem Dyad.scalePow2_isCanon (a : Dyad) (s : Int) : (a.scalePow2 s).IsCanon := by
  unfold Dyad.scalePow2; split <;> exact Dyad.norm_isCanon ..

theorem Dyad.add_valEq_raw (a b : Dyad) :
    (a.add b).valEq ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ :=
  Dyad.norm_valEq ..

theorem Dyad.neg_valEq_raw (a : Dyad) : a.neg.valEq ⟨-a.num, a.exp⟩ :=
  Dyad.norm_valEq ..

theorem Dyad.add_valEq_congr {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    (a.add b).valEq (a'.add b') := by
  refine Dyad.valEq_trans (Dyad.add_valEq_raw a b) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.add_valEq_raw a' b')))
  unfold Dyad.valEq at ha hb ⊢; dsimp only
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  congr 1
  · calc a.num * pow2Int b.exp * (pow2Int a'.exp * pow2Int b'.exp)
        = (a.num * pow2Int a'.exp) * (pow2Int b.exp * pow2Int b'.exp) := by ac_rfl
      _ = (a'.num * pow2Int a.exp) * (pow2Int b.exp * pow2Int b'.exp) := by rw [ha]
      _ = a'.num * pow2Int b'.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl
  · calc b.num * pow2Int a.exp * (pow2Int a'.exp * pow2Int b'.exp)
        = (b.num * pow2Int b'.exp) * (pow2Int a.exp * pow2Int a'.exp) := by ac_rfl
      _ = (b'.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int a'.exp) := by rw [hb]
      _ = b'.num * pow2Int a'.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl

theorem Dyad.sub_valEq_raw (a b : Dyad) :
    (a.sub b).valEq ⟨a.num * pow2Int b.exp - b.num * pow2Int a.exp, a.exp + b.exp⟩ := by
  unfold Dyad.sub
  have h1 := Dyad.add_valEq_congr (Dyad.valEq_refl a) (Dyad.neg_valEq_raw b)
  have h2 := Dyad.add_valEq_raw a ⟨-b.num, b.exp⟩
  refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 ?_)
  unfold Dyad.valEq; dsimp only; rw [Int.neg_mul, ← Int.sub_eq_add_neg]

theorem Dyad.scalePow2_valEq_pos (a : Dyad) (e : Nat) :
    (a.scalePow2 (e : Int)).valEq ⟨a.num * pow2Int e, a.exp⟩ := by
  unfold Dyad.scalePow2
  have hge : (e : Int) ≥ 0 := by omega
  rw [if_pos hge, Int.toNat_natCast]
  exact Dyad.norm_valEq ..

theorem Dyad.scalePow2_valEq_neg (a : Dyad) (e : Nat) :
    (a.scalePow2 (-(e : Int))).valEq ⟨a.num, a.exp + e⟩ := by
  unfold Dyad.scalePow2
  cases e with
  | zero =>
    simp only [Int.ofNat_zero, Int.neg_zero, ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero,
               pow2Int_zero, Int.mul_one, Nat.add_zero]
    exact Dyad.norm_valEq ..
  | succ e' =>
    have hlt : ¬ (-(e' + 1 : Nat) : Int) ≥ 0 := by omega
    rw [if_neg hlt]
    have htn : (-(-(e' + 1 : Nat) : Int)).toNat = e' + 1 := by omega
    rw [htn]; exact Dyad.norm_valEq ..

theorem Dyad.scalePow2_valEq_congr {a b : Dyad} (h : a.valEq b) (s : Int) :
    (a.scalePow2 s).valEq (b.scalePow2 s) := by
  by_cases hs : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_pos a e)
      (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_pos b e)))
    unfold Dyad.valEq at h ⊢; dsimp only
    calc a.num * pow2Int e * pow2Int b.exp
        = (a.num * pow2Int b.exp) * pow2Int e := by ac_rfl
      _ = (b.num * pow2Int a.exp) * pow2Int e := by rw [h]
      _ = b.num * pow2Int e * pow2Int a.exp := by ac_rfl
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_neg a e)
      (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_neg b e)))
    unfold Dyad.valEq at h ⊢; dsimp only
    rw [pow2Int_add, pow2Int_add]
    calc a.num * (pow2Int b.exp * pow2Int e)
        = (a.num * pow2Int b.exp) * pow2Int e := by ac_rfl
      _ = (b.num * pow2Int a.exp) * pow2Int e := by rw [h]
      _ = b.num * (pow2Int a.exp * pow2Int e) := by ac_rfl

theorem Dyad.scalePow2_eq_of_valEq {a b : Dyad} (h : a.valEq b) (s : Int) :
    a.scalePow2 s = b.scalePow2 s :=
  Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.scalePow2_isCanon ..) (Dyad.scalePow2_valEq_congr h s)

theorem Dyad.add_eq_of_valEq {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    a.add b = a'.add b' :=
  Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) (Dyad.add_valEq_congr ha hb)

theorem Dyad.scalePow2_zero_eq {a : Dyad} (ha : a.IsCanon) : a.scalePow2 0 = a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) ha ?_
  have h := Dyad.scalePow2_valEq_pos a 0
  rw [pow2Int_zero, Int.mul_one] at h; exact h

theorem Dyad.add_zero (a : Dyad) (ha : a.IsCanon) : a.add Dyad.zero = a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) ha ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw a Dyad.zero) ?_
  unfold Dyad.valEq Dyad.zero; dsimp only
  rw [pow2Int_zero, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]

theorem Dyad.zero_add (a : Dyad) (ha : a.IsCanon) : Dyad.zero.add a = a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) ha ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw Dyad.zero a) ?_
  unfold Dyad.valEq Dyad.zero; dsimp only
  rw [pow2Int_zero, Int.mul_one, Int.zero_mul, Int.zero_add, Nat.zero_add]

theorem Dyad.add_comm (a b : Dyad) : a.add b = b.add a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw a b) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.add_valEq_raw b a)))
  unfold Dyad.valEq; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]

theorem Dyad.add_assoc (a b c : Dyad) : (a.add b).add c = a.add (b.add c) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
  have hL := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.add_valEq_raw a b) (Dyad.valEq_refl c))
    (Dyad.add_valEq_raw ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ c)
  have hR := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.valEq_refl a) (Dyad.add_valEq_raw b c))
    (Dyad.add_valEq_raw a ⟨b.num * pow2Int c.exp + c.num * pow2Int b.exp, b.exp + c.exp⟩)
  refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
  unfold Dyad.valEq; dsimp only
  rw [Nat.add_assoc a.exp b.exp c.exp]
  congr 1
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  have e1 : a.num * pow2Int b.exp * pow2Int c.exp = a.num * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e2 : b.num * pow2Int a.exp * pow2Int c.exp = b.num * pow2Int c.exp * pow2Int a.exp := by ac_rfl
  have e3 : c.num * (pow2Int a.exp * pow2Int b.exp) = c.num * pow2Int b.exp * pow2Int a.exp := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem Dyad.scalePow2_add (a : Dyad) (s1 s2 : Int) :
    (a.scalePow2 s1).scalePow2 s2 = a.scalePow2 (s1 + s2) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.scalePow2_isCanon ..) ?_
  by_cases h1 : s1 ≥ 0 <;> by_cases h2 : s2 ≥ 0
  · obtain ⟨e1, rfl⟩ : ∃ e1 : Nat, s1 = (e1 : Int) := ⟨s1.toNat, by omega⟩
    obtain ⟨e2, rfl⟩ : ∃ e2 : Nat, s2 = (e2 : Int) := ⟨s2.toNat, by omega⟩
    have ha := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_pos a e1) (e2 : Int)
    have hb := Dyad.scalePow2_valEq_pos ⟨a.num * pow2Int e1, a.exp⟩ e2
    have hc : ((e1 : Int) + (e2 : Int)) = ((e1 + e2 : Nat) : Int) := by omega
    rw [hc]
    refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_pos a (e1 + e2))))
    unfold Dyad.valEq; dsimp only; rw [pow2Int_add]; ac_rfl
  · obtain ⟨e1, rfl⟩ : ∃ e1 : Nat, s1 = (e1 : Int) := ⟨s1.toNat, by omega⟩
    obtain ⟨e2, rfl⟩ : ∃ e2 : Nat, s2 = -(e2 : Int) := ⟨(-s2).toNat, by omega⟩
    have ha := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_pos a e1) (-(e2 : Int))
    have hb := Dyad.scalePow2_valEq_neg ⟨a.num * pow2Int e1, a.exp⟩ e2
    by_cases hge : e1 ≥ e2
    · have hc : (e1 : Int) + -(e2 : Int) = ((e1 - e2 : Nat) : Int) := by omega
      rw [hc]
      refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_pos a (e1 - e2))))
      unfold Dyad.valEq; dsimp only
      have hp : pow2Int e1 = pow2Int (e1 - e2) * pow2Int e2 := by
        rw [← pow2Int_add, show (e1 - e2) + e2 = e1 by omega]
      rw [pow2Int_add, hp]; ac_rfl
    · have hc : (e1 : Int) + -(e2 : Int) = -((e2 - e1 : Nat) : Int) := by omega
      rw [hc]
      refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_neg a (e2 - e1))))
      unfold Dyad.valEq; dsimp only
      have hp : pow2Int e2 = pow2Int e1 * pow2Int (e2 - e1) := by
        rw [← pow2Int_add, show e1 + (e2 - e1) = e2 by omega]
      rw [pow2Int_add, pow2Int_add, hp]; ac_rfl
  · obtain ⟨e1, rfl⟩ : ∃ e1 : Nat, s1 = -(e1 : Int) := ⟨(-s1).toNat, by omega⟩
    obtain ⟨e2, rfl⟩ : ∃ e2 : Nat, s2 = (e2 : Int) := ⟨s2.toNat, by omega⟩
    have ha := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_neg a e1) (e2 : Int)
    have hb := Dyad.scalePow2_valEq_pos ⟨a.num, a.exp + e1⟩ e2
    by_cases hge : e2 ≥ e1
    · have hc : -(e1 : Int) + (e2 : Int) = ((e2 - e1 : Nat) : Int) := by omega
      rw [hc]
      refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_pos a (e2 - e1))))
      unfold Dyad.valEq; dsimp only
      have hp : pow2Int e2 = pow2Int (e2 - e1) * pow2Int e1 := by
        rw [← pow2Int_add, show (e2 - e1) + e1 = e2 by omega]
      rw [pow2Int_add, hp]; ac_rfl
    · have hc : -(e1 : Int) + (e2 : Int) = -((e1 - e2 : Nat) : Int) := by omega
      rw [hc]
      refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_neg a (e1 - e2))))
      unfold Dyad.valEq; dsimp only
      have hp : pow2Int e1 = pow2Int e2 * pow2Int (e1 - e2) := by
        rw [← pow2Int_add, show e2 + (e1 - e2) = e1 by omega]
      rw [pow2Int_add, pow2Int_add, hp]; ac_rfl
  · obtain ⟨e1, rfl⟩ : ∃ e1 : Nat, s1 = -(e1 : Int) := ⟨(-s1).toNat, by omega⟩
    obtain ⟨e2, rfl⟩ : ∃ e2 : Nat, s2 = -(e2 : Int) := ⟨(-s2).toNat, by omega⟩
    have ha := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_neg a e1) (-(e2 : Int))
    have hb := Dyad.scalePow2_valEq_neg ⟨a.num, a.exp + e1⟩ e2
    have hc : -(e1 : Int) + -(e2 : Int) = -((e1 + e2 : Nat) : Int) := by omega
    rw [hc]
    refine Dyad.valEq_trans (Dyad.valEq_trans ha hb) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.scalePow2_valEq_neg a (e1 + e2))))
    unfold Dyad.valEq; dsimp only; rw [Nat.add_assoc]

theorem Dyad.add_scalePow2 (a b : Dyad) (s : Int) :
    (a.add b).scalePow2 s = (a.scalePow2 s).add (b.scalePow2 s) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.add_isCanon ..) ?_
  by_cases hs : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    have hL := Dyad.valEq_trans (Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw a b) (e : Int))
      (Dyad.scalePow2_valEq_pos ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ e)
    have hR := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos a e) (Dyad.scalePow2_valEq_pos b e))
      (Dyad.add_valEq_raw ⟨a.num * pow2Int e, a.exp⟩ ⟨b.num * pow2Int e, b.exp⟩)
    refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
    unfold Dyad.valEq; dsimp only; rw [Int.add_mul]
    have e1 : a.num * pow2Int b.exp * pow2Int e = a.num * pow2Int e * pow2Int b.exp := by ac_rfl
    have e2 : b.num * pow2Int a.exp * pow2Int e = b.num * pow2Int e * pow2Int a.exp := by ac_rfl
    rw [e1, e2]
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    have hL := Dyad.valEq_trans (Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw a b) (-(e : Int)))
      (Dyad.scalePow2_valEq_neg ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ e)
    have hR := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg a e) (Dyad.scalePow2_valEq_neg b e))
      (Dyad.add_valEq_raw ⟨a.num, a.exp + e⟩ ⟨b.num, b.exp + e⟩)
    refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
    unfold Dyad.valEq; dsimp only
    repeat rw [pow2Int_add]
    rw [Int.add_mul, Int.add_mul]
    have e1 : a.num * pow2Int b.exp * (pow2Int a.exp * pow2Int e * (pow2Int b.exp * pow2Int e)) =
              a.num * (pow2Int b.exp * pow2Int e) * (pow2Int a.exp * pow2Int b.exp * pow2Int e) := by ac_rfl
    have e2 : b.num * pow2Int a.exp * (pow2Int a.exp * pow2Int e * (pow2Int b.exp * pow2Int e)) =
              b.num * (pow2Int a.exp * pow2Int e) * (pow2Int a.exp * pow2Int b.exp * pow2Int e) := by ac_rfl
    rw [e1, e2]

theorem Dyad.le_scalePow2_of_le {a b : Dyad} (h : Dyad.le a b) (s : Int) :
    Dyad.le (a.scalePow2 s) (b.scalePow2 s) := by
  by_cases hs : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_pos a e) (Dyad.scalePow2_valEq_pos b e)).mpr ?_
    unfold Dyad.le at h ⊢; dsimp only
    have hp := pow2Int_pos e
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ pow2Int e)
    have e1 : a.num * pow2Int b.exp * pow2Int e = a.num * pow2Int e * pow2Int b.exp := by ac_rfl
    have e2 : b.num * pow2Int a.exp * pow2Int e = b.num * pow2Int e * pow2Int a.exp := by ac_rfl
    rw [e1, e2] at h1; exact h1
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_neg a e) (Dyad.scalePow2_valEq_neg b e)).mpr ?_
    unfold Dyad.le at h ⊢; dsimp only
    rw [pow2Int_add, pow2Int_add]
    have hp := pow2Int_pos e
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ pow2Int e)
    have e1 : a.num * pow2Int b.exp * pow2Int e = a.num * (pow2Int b.exp * pow2Int e) := by ac_rfl
    have e2 : b.num * pow2Int a.exp * pow2Int e = b.num * (pow2Int a.exp * pow2Int e) := by ac_rfl
    rw [e1, e2] at h1; exact h1

theorem Dyad.add_le_add {a b c d : Dyad} (hab : Dyad.le a b) (hcd : Dyad.le c d) :
    Dyad.le (a.add c) (b.add d) := by
  refine (Dyad.valEq_congr_le (Dyad.add_valEq_raw a c) (Dyad.add_valEq_raw b d)).mpr ?_
  unfold Dyad.le at hab hcd ⊢; dsimp only
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp
  have hpc := pow2Int_pos c.exp; have hpd := pow2Int_pos d.exp
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (by omega : 0 ≤ pow2Int c.exp) (by omega : 0 ≤ pow2Int d.exp))
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (by omega : 0 ≤ pow2Int a.exp) (by omega : 0 ≤ pow2Int b.exp))
  have e1 : a.num * pow2Int b.exp * (pow2Int c.exp * pow2Int d.exp) = a.num * pow2Int c.exp * (pow2Int b.exp * pow2Int d.exp) := by ac_rfl
  have e2 : b.num * pow2Int a.exp * (pow2Int c.exp * pow2Int d.exp) = b.num * pow2Int d.exp * (pow2Int a.exp * pow2Int c.exp) := by ac_rfl
  have e3 : c.num * pow2Int d.exp * (pow2Int a.exp * pow2Int b.exp) = c.num * pow2Int a.exp * (pow2Int b.exp * pow2Int d.exp) := by ac_rfl
  have e4 : d.num * pow2Int c.exp * (pow2Int a.exp * pow2Int b.exp) = d.num * pow2Int b.exp * (pow2Int a.exp * pow2Int c.exp) := by ac_rfl
  rw [e1, e2] at h1; rw [e3, e4] at h2
  exact Int.add_le_add h1 h2

theorem Dyad.lt_mid_lt {a b : Dyad} (h : Dyad.lt a b) :
    Dyad.lt a (Dyad.mid a b) ∧ Dyad.lt (Dyad.mid a b) b := by
  have hm := Dyad.valEq_trans (Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw a b) (-1))
    (Dyad.scalePow2_valEq_neg ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ 1)
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp
  unfold Dyad.lt at h
  constructor
  · refine (Dyad.valEq_congr_lt (Dyad.valEq_refl a) hm).mpr ?_
    unfold Dyad.lt; dsimp only
    rw [pow2Int_add, pow2Int_add]
    have hp1 : pow2Int 1 = 2 := rfl
    rw [hp1, Int.add_mul]
    have hmul := Int.mul_lt_mul_of_pos_right h hpa
    have e1 : a.num * (pow2Int a.exp * pow2Int b.exp * 2) = 2 * (a.num * pow2Int b.exp * pow2Int a.exp) := by ac_rfl
    have e2 : a.num * pow2Int b.exp * pow2Int a.exp + b.num * pow2Int a.exp * pow2Int a.exp =
              a.num * pow2Int b.exp * pow2Int a.exp + b.num * pow2Int a.exp * pow2Int a.exp := rfl
    rw [e1]; omega
  · refine (Dyad.valEq_congr_lt hm (Dyad.valEq_refl b)).mpr ?_
    unfold Dyad.lt; dsimp only
    rw [pow2Int_add, pow2Int_add]
    have hp1 : pow2Int 1 = 2 := rfl
    rw [hp1, Int.add_mul]
    have hmul := Int.mul_lt_mul_of_pos_right h hpb
    have e1 : b.num * (pow2Int a.exp * pow2Int b.exp * 2) = 2 * (b.num * pow2Int a.exp * pow2Int b.exp) := by ac_rfl
    rw [e1]; omega

def dyadMax (a b : Dyad) : Dyad := if a.leBool b then b else a

theorem dyadMax_left_le (a b : Dyad) : Dyad.le a (dyadMax a b) := by
  unfold dyadMax
  by_cases h : a.leBool b = true
  · simp only [h, ite_true]; exact (Dyad.leBool_eq_true a b).mp h
  · rw [if_neg h]; exact Dyad.le_refl a

theorem dyadMax_right_le (a b : Dyad) : Dyad.le b (dyadMax a b) := by
  unfold dyadMax
  by_cases h : a.leBool b = true
  · simp only [h, ite_true]; exact Dyad.le_refl b
  · rw [if_neg h]
    have hn : ¬ Dyad.le a b := fun hle => h ((Dyad.leBool_eq_true a b).mpr hle)
    exact Dyad.le_of_lt (Dyad.lt_of_not_le hn)

theorem dyadMax_lt {a b c : Dyad} (ha : Dyad.lt a c) (hb : Dyad.lt b c) : Dyad.lt (dyadMax a b) c := by
  unfold dyadMax
  by_cases h : a.leBool b = true
  · simp only [h, ite_true]; exact hb
  · rw [if_neg h]; exact ha

theorem Dyad.scalePow2_zero_val (s : Int) : Dyad.zero.scalePow2 s = Dyad.zero := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Or.inl ⟨rfl, rfl⟩) ?_
  by_cases hs : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_pos ..) ?_; unfold Dyad.valEq Dyad.zero; simp
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_neg ..) ?_; unfold Dyad.valEq Dyad.zero; simp

theorem Dyad.ofInt_add_ofInt (a b : Int) :
    (Dyad.ofInt a).add (Dyad.ofInt b) = Dyad.ofInt (a + b) := by
  unfold Dyad.ofInt Dyad.add Dyad.norm; simp only [pow2Int_zero, Int.mul_one]

theorem Dyad.ofInt_sub_ofInt (a b : Int) :
    (Dyad.ofInt a).sub (Dyad.ofInt b) = Dyad.ofInt (a - b) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.ofInt_isCanon _) ?_
  refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
  unfold Dyad.valEq Dyad.ofInt pow2Int; dsimp only; omega

theorem Dyad.ofInt_scalePow2_nat (a : Int) (k : Nat) :
    (Dyad.ofInt a).scalePow2 (k : Int) = Dyad.ofInt (a * pow2Int k) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.ofInt_isCanon _) ?_
  refine Dyad.valEq_trans (Dyad.scalePow2_valEq_pos ..) ?_
  rfl

theorem Dyad.ofInt_leBool_ofInt (a b : Int) :
    (Dyad.ofInt a).leBool (Dyad.ofInt b) = decide (a ≤ b) := by
  unfold Dyad.leBool Dyad.ofInt pow2Int; dsimp only
  by_cases h : a ≤ b
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

/-- Key slope-forcing lemma for PL-IVT:
    if `a < b` and `2^s * a + c > a` and `2^s * b + c ≤ b` (or `≥` and `<`),
    then `s` MUST be strictly negative (`s ≤ -1`, i.e., `2^s ≤ 1/2`)! -/
theorem slope_neg_of_crossing {a b c : Dyad} {s : Int}
    (hab : Dyad.lt a b)
    (h_left : Dyad.le a ((a.scalePow2 s).add c))
    (h_right : Dyad.le ((b.scalePow2 s).add c) b)
    (h_strict : Dyad.lt a ((a.scalePow2 s).add c) ∨ Dyad.lt ((b.scalePow2 s).add c) b) :
    s ≤ -1 := by
  by_cases hs : s ≥ 0
  · exfalso
    obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp
    have hpc := pow2Int_pos c.exp; have hpe := pow2Int_pos e
    have he1 : 1 ≤ pow2Int e := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := e) (by omega); omega
    have ha_raw := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos a e) (Dyad.valEq_refl c))
      (Dyad.add_valEq_raw ⟨a.num * pow2Int e, a.exp⟩ c)
    have hb_raw := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos b e) (Dyad.valEq_refl c))
      (Dyad.add_valEq_raw ⟨b.num * pow2Int e, b.exp⟩ c)
    -- Rewrite h_left and h_right into integer inequalities on common denominator
    have hL : a.num * pow2Int c.exp ≤ a.num * pow2Int e * pow2Int c.exp + c.num * pow2Int a.exp := by
      have h1 := (Dyad.valEq_congr_le (Dyad.valEq_refl a) ha_raw).mp h_left
      unfold Dyad.le at h1; dsimp only at h1; rw [pow2Int_add] at h1
      have h2 : (a.num * pow2Int c.exp) * pow2Int a.exp ≤
                (a.num * pow2Int e * pow2Int c.exp + c.num * pow2Int a.exp) * pow2Int a.exp := by
        have ea : (a.num * pow2Int c.exp) * pow2Int a.exp = a.num * (pow2Int a.exp * pow2Int c.exp) := by ac_rfl
        rw [ea]; exact h1
      exact Int.le_of_mul_le_mul_right h2 hpa
    have hR : b.num * pow2Int e * pow2Int c.exp + c.num * pow2Int b.exp ≤ b.num * pow2Int c.exp := by
      have h1 := (Dyad.valEq_congr_le hb_raw (Dyad.valEq_refl b)).mp h_right
      unfold Dyad.le at h1; dsimp only at h1; rw [pow2Int_add] at h1
      have h2 : (b.num * pow2Int e * pow2Int c.exp + c.num * pow2Int b.exp) * pow2Int b.exp ≤
                (b.num * pow2Int c.exp) * pow2Int b.exp := by
        have eb : (b.num * pow2Int c.exp) * pow2Int b.exp = b.num * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
        rw [eb]; exact h1
      exact Int.le_of_mul_le_mul_right h2 hpb
    -- Eliminate c.num by multiplying hL by pow2Int b.exp and hR by pow2Int a.exp!
    have hDiff_nonneg : 0 ≤ (b.num * pow2Int a.exp - a.num * pow2Int b.exp) * (pow2Int e - 1) * pow2Int c.exp := by
      unfold Dyad.lt at hab
      have hba : 0 ≤ b.num * pow2Int a.exp - a.num * pow2Int b.exp := by omega
      exact Int.mul_nonneg (Int.mul_nonneg hba (by omega)) (by omega)
    -- Strict inequality: (a.num * 2^b - b.num * 2^a) * (1 - 2^e) * 2^c > 0? No, sum of hL*2^b + hR*2^a gives strict!
    cases h_strict with
    | inl hLs =>
      have hL' : a.num * pow2Int c.exp < a.num * pow2Int e * pow2Int c.exp + c.num * pow2Int a.exp := by
        have h1 := (Dyad.valEq_congr_lt (Dyad.valEq_refl a) ha_raw).mp hLs
        unfold Dyad.lt at h1; dsimp only at h1; rw [pow2Int_add] at h1
        have h2 : (a.num * pow2Int c.exp) * pow2Int a.exp <
                  (a.num * pow2Int e * pow2Int c.exp + c.num * pow2Int a.exp) * pow2Int a.exp := by
          have ea : (a.num * pow2Int c.exp) * pow2Int a.exp = a.num * (pow2Int a.exp * pow2Int c.exp) := by ac_rfl
          rw [ea]; exact h1
        exact Int.lt_of_mul_lt_mul_right h2 (by omega)
      have hm1 := Int.mul_lt_mul_of_pos_right hL' hpb
      have hm2 := Int.mul_le_mul_of_nonneg_right hR (by omega : 0 ≤ pow2Int a.exp)
      rw [Int.add_mul] at hm1 hm2
      have ec : c.num * pow2Int a.exp * pow2Int b.exp = c.num * pow2Int b.exp * pow2Int a.exp := by ac_rfl
      have hexp : (b.num * pow2Int a.exp - a.num * pow2Int b.exp) * (pow2Int e - 1) * pow2Int c.exp =
                  (b.num * pow2Int e * pow2Int c.exp * pow2Int a.exp - b.num * pow2Int c.exp * pow2Int a.exp) +
                  (a.num * pow2Int c.exp * pow2Int b.exp - a.num * pow2Int e * pow2Int c.exp * pow2Int b.exp) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have t1 : b.num * pow2Int a.exp * pow2Int e * pow2Int c.exp = b.num * pow2Int e * pow2Int c.exp * pow2Int a.exp := by ac_rfl
        have t2 : b.num * pow2Int a.exp * pow2Int c.exp = b.num * pow2Int c.exp * pow2Int a.exp := by ac_rfl
        have t3 : a.num * pow2Int b.exp * pow2Int e * pow2Int c.exp = a.num * pow2Int e * pow2Int c.exp * pow2Int b.exp := by ac_rfl
        have t4 : a.num * pow2Int b.exp * pow2Int c.exp = a.num * pow2Int c.exp * pow2Int b.exp := by ac_rfl
        omega
      omega
    | inr hRs =>
      have hR' : b.num * pow2Int e * pow2Int c.exp + c.num * pow2Int b.exp < b.num * pow2Int c.exp := by
        have h1 := (Dyad.valEq_congr_lt hb_raw (Dyad.valEq_refl b)).mp hRs
        unfold Dyad.lt at h1; dsimp only at h1; rw [pow2Int_add] at h1
        have h2 : (b.num * pow2Int e * pow2Int c.exp + c.num * pow2Int b.exp) * pow2Int b.exp <
                  (b.num * pow2Int c.exp) * pow2Int b.exp := by
          have eb : (b.num * pow2Int c.exp) * pow2Int b.exp = b.num * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
          rw [eb]; exact h1
        exact Int.lt_of_mul_lt_mul_right h2 (by omega)
      have hm1 := Int.mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ pow2Int b.exp)
      have hm2 := Int.mul_lt_mul_of_pos_right hR' hpa
      rw [Int.add_mul] at hm1 hm2
      have ec : c.num * pow2Int a.exp * pow2Int b.exp = c.num * pow2Int b.exp * pow2Int a.exp := by ac_rfl
      have hexp : (b.num * pow2Int a.exp - a.num * pow2Int b.exp) * (pow2Int e - 1) * pow2Int c.exp =
                  (b.num * pow2Int e * pow2Int c.exp * pow2Int a.exp - b.num * pow2Int c.exp * pow2Int a.exp) +
                  (a.num * pow2Int c.exp * pow2Int b.exp - a.num * pow2Int e * pow2Int c.exp * pow2Int b.exp) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have t1 : b.num * pow2Int a.exp * pow2Int e * pow2Int c.exp = b.num * pow2Int e * pow2Int c.exp * pow2Int a.exp := by ac_rfl
        have t2 : b.num * pow2Int a.exp * pow2Int c.exp = b.num * pow2Int c.exp * pow2Int a.exp := by ac_rfl
        have t3 : a.num * pow2Int b.exp * pow2Int e * pow2Int c.exp = a.num * pow2Int e * pow2Int c.exp * pow2Int b.exp := by ac_rfl
        have t4 : a.num * pow2Int b.exp * pow2Int c.exp = a.num * pow2Int c.exp * pow2Int b.exp := by ac_rfl
        omega
      omega
  · omega

end ExactDyad


-- =============================================================================
-- Exact Rationals (`RatQ`) for Non-Dyadic Attracting Fixed Points `p_*`
-- and Exact Geometric Convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`
-- =============================================================================

section ExactRatQ

structure RatQ where
  num : Int
  den : Nat
  hden : 0 < den
  deriving DecidableEq, Repr

def RatQ.ofDyad (d : Dyad) : RatQ :=
  ⟨d.num, 2 ^ d.exp, Nat.pow_pos (by omega)⟩

def RatQ.valEq (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def RatQ.lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def RatQ.le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (RatQ.valEq a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : RatQ) : Decidable (RatQ.lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance (a b : RatQ) : Decidable (RatQ.le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.abs (a : RatQ) : RatQ :=
  ⟨if 0 ≤ a.num then a.num else -a.num, a.den, a.hden⟩

def RatQ.scalePow2 (a : RatQ) (s : Int) : RatQ :=
  if s ≥ 0 then
    ⟨a.num * pow2Int s.toNat, a.den, a.hden⟩
  else
    ⟨a.num, a.den * 2 ^ (-s).toNat, Nat.mul_pos a.hden (Nat.pow_pos (by omega))⟩

def RatQ.affEval (slope : Int) (offset : Dyad) (q : RatQ) : RatQ :=
  (q.scalePow2 slope).add (RatQ.ofDyad offset)

theorem RatQ.valEq_refl (a : RatQ) : a.valEq a := rfl
theorem RatQ.valEq_symm {a b : RatQ} (h : a.valEq b) : b.valEq a := h.symm

theorem RatQ.valEq_trans {a b c : RatQ} (h1 : a.valEq b) (h2 : b.valEq c) : a.valEq c := by
  unfold RatQ.valEq at h1 h2 ⊢
  have hdb : (0 : Int) < (b.den : Int) := by have := b.hden; omega
  have hm : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hm

theorem RatQ.ofDyad_valEq_iff (a b : Dyad) :
    (RatQ.ofDyad a).valEq (RatQ.ofDyad b) ↔ a.valEq b := Iff.rfl

theorem RatQ.ofDyad_lt_iff (a b : Dyad) :
    RatQ.lt (RatQ.ofDyad a) (RatQ.ofDyad b) ↔ Dyad.lt a b := Iff.rfl

theorem RatQ.ofDyad_le_iff (a b : Dyad) :
    RatQ.le (RatQ.ofDyad a) (RatQ.ofDyad b) ↔ Dyad.le a b := Iff.rfl

theorem RatQ.lt_trans {a b c : RatQ} (h1 : RatQ.lt a b) (h2 : RatQ.lt b c) : RatQ.lt a c := by
  unfold RatQ.lt at h1 h2 ⊢
  have hda : (0 : Int) < a.den := by have := a.hden; omega
  have hdb : (0 : Int) < b.den := by have := b.hden; omega
  have hdc : (0 : Int) < c.den := by have := c.hden; omega
  have h1' := Int.mul_lt_mul_of_pos_right h1 hdc
  have h2' := Int.mul_lt_mul_of_pos_right h2 hda
  have hcomb : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have ha1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm ..
    have hb1 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm ..
    have hc1 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem RatQ.lt_of_le_of_lt {a b c : RatQ} (h1 : RatQ.le a b) (h2 : RatQ.lt b c) : RatQ.lt a c := by
  unfold RatQ.le at h1; unfold RatQ.lt at h2 ⊢
  have hda : (0 : Int) < a.den := by have := a.hden; omega
  have hdb : (0 : Int) < b.den := by have := b.hden; omega
  have hdc : (0 : Int) < c.den := by have := c.hden; omega
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ c.den)
  have h2' := Int.mul_lt_mul_of_pos_right h2 hda
  have hcomb : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have ha1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm ..
    have hb1 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm ..
    have hc1 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem RatQ.lt_of_lt_of_le {a b c : RatQ} (h1 : RatQ.lt a b) (h2 : RatQ.le b c) : RatQ.lt a c := by
  unfold RatQ.lt at h1 ⊢; unfold RatQ.le at h2
  have hda : (0 : Int) < a.den := by have := a.hden; omega
  have hdb : (0 : Int) < b.den := by have := b.hden; omega
  have hdc : (0 : Int) < c.den := by have := c.hden; omega
  have h1' := Int.mul_lt_mul_of_pos_right h1 hdc
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ a.den)
  have hcomb : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have ha1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm ..
    have hb1 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm ..
    have hc1 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm ..
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (by omega)

theorem RatQ.valEq_congr_le {a a' b b' : RatQ} (ha : a.valEq a') (hb : b.valEq b') :
    RatQ.le a b ↔ RatQ.le a' b' := by
  have aux : ∀ x x' y y' : RatQ, x.valEq x' → y.valEq y' → RatQ.le x y → RatQ.le x' y' := by
    intro x x' y y' hx hy hle
    unfold RatQ.valEq at hx hy; unfold RatQ.le at hle ⊢
    have hdx : (0 : Int) < x.den := by have := x.hden; omega
    have hdy : (0 : Int) < y.den := by have := y.hden; omega
    have hdx' : (0 : Int) < x'.den := by have := x'.hden; omega
    have hdy' : (0 : Int) < y'.den := by have := y'.hden; omega
    have hmul : (x'.num * y'.den) * ((x.den : Int) * y.den) ≤
                (y'.num * x'.den) * ((x.den : Int) * y.den) := by
      have h1 : (x'.num * y'.den) * ((x.den : Int) * y.den) =
                (x.num * y.den) * ((x'.den : Int) * y'.den) := by
        calc (x'.num * y'.den) * ((x.den : Int) * y.den)
            = (x'.num * x.den) * ((y'.den : Int) * y.den) := by ac_rfl
          _ = (x.num * x'.den) * ((y'.den : Int) * y.den) := by rw [← hx]
          _ = (x.num * y.den) * ((x'.den : Int) * y'.den) := by ac_rfl
      have h2 : (y'.num * x'.den) * ((x.den : Int) * y.den) =
                (y.num * x.den) * ((x'.den : Int) * y'.den) := by
        calc (y'.num * x'.den) * ((x.den : Int) * y.den)
            = (y'.num * y.den) * ((x'.den : Int) * x.den) := by ac_rfl
          _ = (y.num * y'.den) * ((x'.den : Int) * x.den) := by rw [← hy]
          _ = (y.num * x.den) * ((x'.den : Int) * y'.den) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) (by omega))
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hdx hdy)
  exact ⟨aux a a' b b' ha hb, aux a' a b' b ha.symm hb.symm⟩

theorem RatQ.abs_valEq_congr {a b : RatQ} (h : a.valEq b) : a.abs.valEq b.abs := by
  unfold RatQ.valEq at h ⊢; unfold RatQ.abs; dsimp only
  have hda : (0 : Int) < a.den := by have := a.hden; omega
  have hdb : (0 : Int) < b.den := by have := b.hden; omega
  by_cases ha : 0 ≤ a.num <;> by_cases hb : 0 ≤ b.num
  · simp only [ha, hb, ite_true]; exact h
  · exfalso
    have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by omega)
    have h2 : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hda
    omega
  · exfalso
    have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hdb
    have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by omega)
    omega
  · simp only [ha, hb, ite_false, Int.neg_mul]; rw [h]

theorem RatQ.abs_scalePow2_neg (a : RatQ) (e : Nat) :
    (a.scalePow2 (-(e : Int))).abs.valEq (a.abs.scalePow2 (-(e : Int))) := by
  cases e with
  | zero =>
    unfold RatQ.scalePow2 RatQ.abs RatQ.valEq
    simp only [Int.ofNat_zero, Int.neg_zero, ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero,
               pow2Int_zero, Int.mul_one]
  | succ e' =>
    unfold RatQ.scalePow2
    have hlt : ¬ (-(e' + 1 : Nat) : Int) ≥ 0 := by omega
    rw [if_neg hlt, if_neg hlt]
    rfl

theorem RatQ.abs_scalePow2_neg_mono (a : RatQ) {e1 e2 : Nat} (hle : e2 ≤ e1) :
    RatQ.le (a.abs.scalePow2 (-(e1 : Int))) (a.abs.scalePow2 (-(e2 : Int))) := by
  have hnum : 0 ≤ a.abs.num := by unfold RatQ.abs; dsimp only; split <;> omega
  have hscale : ∀ e : Nat, (a.abs.scalePow2 (-(e : Int))).valEq
      ⟨a.abs.num, a.abs.den * 2 ^ e, Nat.mul_pos a.abs.hden (Nat.pow_pos (by omega))⟩ := by
    intro e
    cases e with
    | zero =>
      unfold RatQ.scalePow2 RatQ.valEq; dsimp only
      simp only [Int.ofNat_zero, Int.neg_zero, ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero,
                 pow2Int_zero, Int.mul_one, Nat.pow_zero, Nat.mul_one]
    | succ e' =>
      unfold RatQ.scalePow2 RatQ.valEq
      have hlt : ¬ (-(e' + 1 : Nat) : Int) ≥ 0 := by omega
      rw [if_neg hlt]; dsimp only
      have htn : (-(-(e' + 1 : Nat) : Int)).toNat = e' + 1 := by omega
      rw [htn]
  refine (RatQ.valEq_congr_le (hscale e1) (hscale e2)).mpr ?_
  unfold RatQ.le; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  have hpN : 2 ^ e2 ≤ 2 ^ e1 := Nat.pow_le_pow_right (by omega) hle
  have hp : ((2 ^ e2 : Nat) : Int) ≤ ((2 ^ e1 : Nat) : Int) := by omega
  have hd : (0 : Int) ≤ (a.abs.den : Int) := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hp hd
  exact Int.mul_le_mul_of_nonneg_left h1 hnum

/-- Exact rational fixed point `p_* = (2^d * offset) / (2^d - 1)` for any contracting slope `slope < 0`
    (where `d = (-slope).toNat ≥ 1`). -/
def fixedPtRatQ (slope : Int) (offset : Dyad) (hneg : slope < 0) : RatQ :=
  let d := (-slope).toNat
  have hd : 1 ≤ d := by omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  ⟨offset.num * pow2Int d, (2 ^ d - 1) * 2 ^ offset.exp,
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩

theorem fixedPtRatQ_is_fixed (slope : Int) (offset : Dyad) (hneg : slope < 0) :
    (RatQ.affEval slope offset (fixedPtRatQ slope offset hneg)).valEq (fixedPtRatQ slope offset hneg) := by
  let d := (-slope).toNat
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
  unfold RatQ.affEval RatQ.add RatQ.scalePow2 RatQ.ofDyad fixedPtRatQ RatQ.valEq
  have hnge : ¬ slope ≥ 0 := by omega
  rw [if_neg hnge]
  dsimp only
  have hcast : ((2 ^ d - 1 : Nat) : Int) = pow2Int d - 1 := by
    unfold pow2Int; omega
  repeat rw [Int.natCast_mul]
  rw [hcast]
  have hp : ((2 ^ d : Nat) : Int) = pow2Int d := rfl
  have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
  rw [hp, hpo]
  have hf : offset.num * pow2Int d * pow2Int offset.exp +
            offset.num * ((pow2Int d - 1) * pow2Int offset.exp * pow2Int d) =
            offset.num * pow2Int d * pow2Int offset.exp * pow2Int d := by
    calc offset.num * pow2Int d * pow2Int offset.exp +
         offset.num * ((pow2Int d - 1) * pow2Int offset.exp * pow2Int d)
        = offset.num * pow2Int d * pow2Int offset.exp * 1 +
          offset.num * pow2Int d * pow2Int offset.exp * (pow2Int d - 1) := by
            rw [Int.mul_one]; congr 1; ac_rfl
      _ = offset.num * pow2Int d * pow2Int offset.exp * (1 + (pow2Int d - 1)) := by rw [← Int.mul_add]
      _ = offset.num * pow2Int d * pow2Int offset.exp * pow2Int d := by
            rw [show 1 + (pow2Int d - 1) = pow2Int d by omega]
  rw [hf]; ac_rfl

/-- Exact rational equivalence between `Dyad` affine evaluation and `RatQ.affEval`. -/
theorem RatQ.ofDyad_affEval_valEq (slope : Int) (offset x : Dyad) :
    (RatQ.ofDyad ((x.scalePow2 slope).add offset)).valEq
      (RatQ.affEval slope offset (RatQ.ofDyad x)) := by
  have h1 := Dyad.add_valEq_raw (x.scalePow2 slope) offset
  refine RatQ.valEq_trans ((RatQ.ofDyad_valEq_iff ..).mpr h1) ?_
  by_cases hs : slope ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, slope = (e : Int) := ⟨slope.toNat, by omega⟩
    have hsc := Dyad.scalePow2_valEq_pos x e
    unfold RatQ.affEval RatQ.add RatQ.scalePow2 RatQ.ofDyad RatQ.valEq
    rw [if_pos hs, Int.toNat_natCast]
    dsimp only; rw [Int.natCast_mul]
    have hpxs : ((2 ^ (x.scalePow2 (e : Int)).exp : Nat) : Int) = pow2Int (x.scalePow2 (e : Int)).exp := rfl
    have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
    have hpx : ((2 ^ x.exp : Nat) : Int) = pow2Int x.exp := rfl
    have hadd : ((2 ^ ((x.scalePow2 (e : Int)).exp + offset.exp) : Nat) : Int) =
                pow2Int (x.scalePow2 (e : Int)).exp * pow2Int offset.exp := by
      change pow2Int _ = _; exact pow2Int_add ..
    rw [hadd, hpx, hpo, Int.add_mul, Int.add_mul]
    unfold Dyad.valEq at hsc; dsimp only at hsc
    congr 1
    · calc (x.scalePow2 (e : Int)).num * pow2Int offset.exp * (pow2Int x.exp * pow2Int offset.exp)
          = ((x.scalePow2 (e : Int)).num * pow2Int x.exp) * (pow2Int offset.exp * pow2Int offset.exp) := by ac_rfl
        _ = (x.num * pow2Int e * pow2Int (x.scalePow2 (e : Int)).exp) * (pow2Int offset.exp * pow2Int offset.exp) := by rw [hsc]
        _ = x.num * pow2Int e * pow2Int offset.exp * (pow2Int (x.scalePow2 (e : Int)).exp * pow2Int offset.exp) := by ac_rfl
    · ac_rfl
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, slope = -(e : Int) := ⟨(-slope).toNat, by omega⟩
    have hsc := Dyad.scalePow2_valEq_neg x e
    unfold RatQ.affEval RatQ.add RatQ.scalePow2 RatQ.ofDyad RatQ.valEq
    rw [if_neg hs]; dsimp only
    have htn : (-(-(e : Int))).toNat = e := by omega
    rw [htn]
    repeat rw [Int.natCast_mul]
    have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
    have hpx : ((2 ^ x.exp : Nat) : Int) = pow2Int x.exp := rfl
    have hpe : ((2 ^ e : Nat) : Int) = pow2Int e := rfl
    have hadd : ((2 ^ ((x.scalePow2 (-(e : Int))).exp + offset.exp) : Nat) : Int) =
                pow2Int (x.scalePow2 (-(e : Int))).exp * pow2Int offset.exp := by
      change pow2Int _ = _; exact pow2Int_add ..
    rw [hadd, hpx, hpo, hpe, Int.add_mul, Int.add_mul]
    unfold Dyad.valEq at hsc; dsimp only at hsc; rw [pow2Int_add] at hsc
    congr 1
    · calc (x.scalePow2 (-(e : Int))).num * pow2Int offset.exp * (pow2Int x.exp * pow2Int e * pow2Int offset.exp)
          = ((x.scalePow2 (-(e : Int))).num * (pow2Int x.exp * pow2Int e)) * (pow2Int offset.exp * pow2Int offset.exp) := by ac_rfl
        _ = (x.num * pow2Int (x.scalePow2 (-(e : Int))).exp) * (pow2Int offset.exp * pow2Int offset.exp) := by rw [hsc]
        _ = x.num * pow2Int offset.exp * (pow2Int (x.scalePow2 (-(e : Int))).exp * pow2Int offset.exp) := by ac_rfl
    · ac_rfl

/-- Exact single-step contraction around `p_* = fixedPtRatQ slope offset hneg`:
    `(affEval slope offset q - p_*) = 2^slope * (q - p_*)`! -/
theorem RatQ.affEval_sub_fixedPt (slope : Int) (offset : Dyad) (hneg : slope < 0) (q : RatQ) :
    ((RatQ.affEval slope offset q).sub (fixedPtRatQ slope offset hneg)).valEq
      ((q.sub (fixedPtRatQ slope offset hneg)).scalePow2 slope) := by
  let p := fixedPtRatQ slope offset hneg
  have hfp := fixedPtRatQ_is_fixed slope offset hneg
  have hsub_add : ∀ u v c : RatQ, ((u.add c).sub (v.add c)).valEq (u.sub v) := by
    intro u v c
    unfold RatQ.add RatQ.sub RatQ.valEq; dsimp only
    repeat rw [Int.natCast_mul]
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : u.num * (c.den : Int) * ((v.den : Int) * c.den) * ((u.den : Int) * v.den) =
              u.num * (v.den : Int) * ((u.den : Int) * c.den * ((v.den : Int) * c.den)) := by ac_rfl
    have e2 : c.num * (u.den : Int) * ((v.den : Int) * c.den) * ((u.den : Int) * v.den) =
              c.num * (v.den : Int) * ((u.den : Int) * c.den) * ((u.den : Int) * v.den) := by ac_rfl
    have e3 : v.num * (c.den : Int) * ((u.den : Int) * c.den) * ((u.den : Int) * v.den) =
              v.num * (u.den : Int) * ((u.den : Int) * c.den * ((v.den : Int) * c.den)) := by ac_rfl
    omega
  have hsub_congr : ∀ a a' b b' : RatQ, a.valEq a' → b.valEq b' → (a.sub b).valEq (a'.sub b') := by
    intro a a' b b' ha hb
    unfold RatQ.valEq at ha hb ⊢; unfold RatQ.sub; dsimp only
    repeat rw [Int.natCast_mul]
    rw [Int.sub_mul, Int.sub_mul]
    congr 1
    · calc a.num * (b.den : Int) * ((a'.den : Int) * b'.den)
          = (a.num * a'.den) * ((b.den : Int) * b'.den) := by ac_rfl
        _ = (a'.num * a.den) * ((b.den : Int) * b'.den) := by rw [ha]
        _ = a'.num * (b'.den : Int) * ((a.den : Int) * b.den) := by ac_rfl
    · calc b.num * (a.den : Int) * ((a'.den : Int) * b'.den)
          = (b.num * b'.den) * ((a.den : Int) * a'.den) := by ac_rfl
        _ = (b'.num * b.den) * ((a.den : Int) * a'.den) := by rw [hb]
        _ = b'.num * (a'.den : Int) * ((a.den : Int) * b.den) := by ac_rfl
  have hsc_sub : ((q.scalePow2 slope).sub (p.scalePow2 slope)).valEq ((q.sub p).scalePow2 slope) := by
    unfold RatQ.sub RatQ.scalePow2 RatQ.valEq
    have hnge : ¬ slope ≥ 0 := by omega
    rw [if_neg hnge, if_neg hnge, if_neg hnge]; dsimp only
    repeat rw [Int.natCast_mul]
    rw [Int.sub_mul, Int.sub_mul]
    congr 1 <;> ac_rfl
  have hstep1 := hsub_congr (RatQ.affEval slope offset q) (RatQ.affEval slope offset q) p (RatQ.affEval slope offset p)
    (RatQ.valEq_refl _) (RatQ.valEq_symm hfp)
  have hstep2 := hsub_add (q.scalePow2 slope) (p.scalePow2 slope) (RatQ.ofDyad offset)
  exact RatQ.valEq_trans hstep1 (RatQ.valEq_trans hstep2 hsc_sub)

theorem RatQ.scalePow2_neg_add (q : RatQ) (e1 e2 : Nat) :
    ((q.scalePow2 (-(e1 : Int))).scalePow2 (-(e2 : Int))).valEq
      (q.scalePow2 (-((e1 + e2 : Nat) : Int))) := by
  have hraw : ∀ (r : RatQ) (e : Nat), (r.scalePow2 (-(e : Int))).valEq
      ⟨r.num, r.den * 2 ^ e, Nat.mul_pos r.hden (Nat.pow_pos (by omega))⟩ := by
    intro r e
    cases e with
    | zero =>
      unfold RatQ.scalePow2 RatQ.valEq; dsimp only
      simp only [Int.ofNat_zero, Int.neg_zero, ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero,
                 pow2Int_zero, Int.mul_one, Nat.pow_zero, Nat.mul_one]
    | succ e' =>
      unfold RatQ.scalePow2 RatQ.valEq
      have hlt : ¬ (-(e' + 1 : Nat) : Int) ≥ 0 := by omega
      rw [if_neg hlt]; dsimp only
      have htn : (-(-(e' + 1 : Nat) : Int)).toNat = e' + 1 := by omega
      rw [htn]
  have hcongr : ∀ {a b : RatQ} (e : Nat), a.valEq b → (a.scalePow2 (-(e : Int))).valEq (b.scalePow2 (-(e : Int))) := by
    intro a b e hab
    refine RatQ.valEq_trans (hraw a e) (RatQ.valEq_trans ?_ (RatQ.valEq_symm (hraw b e)))
    unfold RatQ.valEq at hab ⊢; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul]
    calc a.num * ((b.den : Int) * (2 ^ e : Nat))
        = (a.num * (b.den : Int)) * (2 ^ e : Nat) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (2 ^ e : Nat) := by rw [hab]
      _ = b.num * ((a.den : Int) * (2 ^ e : Nat)) := by ac_rfl
  refine RatQ.valEq_trans (hcongr e2 (hraw q e1)) (RatQ.valEq_trans (hraw _ e2) (RatQ.valEq_trans ?_ (RatQ.valEq_symm (hraw q (e1 + e2)))))
  unfold RatQ.valEq; dsimp only
  rw [Nat.pow_add, Nat.mul_assoc]

theorem fixedPtRatQ_bounds {lo hi offset : Dyad} {slope : Int} (hneg : slope < 0)
    (hlo_le : Dyad.le lo ((lo.scalePow2 slope).add offset))
    (hhi_le : Dyad.le ((hi.scalePow2 slope).add offset) hi) :
    RatQ.le (RatQ.ofDyad lo) (fixedPtRatQ slope offset hneg) ∧
    RatQ.le (fixedPtRatQ slope offset hneg) (RatQ.ofDyad hi) := by
  let d := (-slope).toNat
  have hds : slope = -(d : Int) := by omega
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hcast : ((2 ^ d - 1 : Nat) : Int) = pow2Int d - 1 := by unfold pow2Int; omega
  constructor
  · have hsc_lo : (lo.scalePow2 slope).valEq ⟨lo.num, lo.exp + d⟩ := by
      rw [hds]; exact Dyad.scalePow2_valEq_neg lo d
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc_lo (Dyad.valEq_refl offset))
      (Dyad.add_valEq_raw ⟨lo.num, lo.exp + d⟩ offset)
    have h1 := (Dyad.valEq_congr_le (Dyad.valEq_refl lo) hraw).mp hlo_le
    unfold Dyad.le at h1; dsimp only at h1
    repeat rw [pow2Int_add] at h1
    have hplo := pow2Int_pos lo.exp
    have h2 : lo.num * (pow2Int d - 1) * pow2Int offset.exp * pow2Int lo.exp ≤
              offset.num * pow2Int d * pow2Int lo.exp * pow2Int lo.exp := by
      have e1 : lo.num * (pow2Int lo.exp * pow2Int d * pow2Int offset.exp) =
                lo.num * pow2Int d * pow2Int offset.exp * pow2Int lo.exp := by ac_rfl
      have e2 : (lo.num * pow2Int offset.exp + offset.num * (pow2Int lo.exp * pow2Int d)) * pow2Int lo.exp =
                lo.num * pow2Int offset.exp * pow2Int lo.exp + offset.num * pow2Int d * pow2Int lo.exp * pow2Int lo.exp := by
        rw [Int.add_mul]; congr 1; ac_rfl
      rw [e1, e2] at h1
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]; omega
    have h3 := Int.le_of_mul_le_mul_right h2 hplo
    unfold RatQ.le RatQ.ofDyad fixedPtRatQ; dsimp only
    rw [Int.natCast_mul, hcast]
    have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
    have hpl : ((2 ^ lo.exp : Nat) : Int) = pow2Int lo.exp := rfl
    rw [hpo, hpl]
    have eL : lo.num * ((pow2Int d - 1) * pow2Int offset.exp) = lo.num * (pow2Int d - 1) * pow2Int offset.exp := by ac_rfl
    rw [eL]; exact h3
  · have hsc_hi : (hi.scalePow2 slope).valEq ⟨hi.num, hi.exp + d⟩ := by
      rw [hds]; exact Dyad.scalePow2_valEq_neg hi d
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc_hi (Dyad.valEq_refl offset))
      (Dyad.add_valEq_raw ⟨hi.num, hi.exp + d⟩ offset)
    have h1 := (Dyad.valEq_congr_le hraw (Dyad.valEq_refl hi)).mp hhi_le
    unfold Dyad.le at h1; dsimp only at h1
    repeat rw [pow2Int_add] at h1
    have hphi := pow2Int_pos hi.exp
    have h2 : offset.num * pow2Int d * pow2Int hi.exp * pow2Int hi.exp ≤
              hi.num * (pow2Int d - 1) * pow2Int offset.exp * pow2Int hi.exp := by
      have e1 : hi.num * (pow2Int hi.exp * pow2Int d * pow2Int offset.exp) =
                hi.num * pow2Int d * pow2Int offset.exp * pow2Int hi.exp := by ac_rfl
      have e2 : (hi.num * pow2Int offset.exp + offset.num * (pow2Int hi.exp * pow2Int d)) * pow2Int hi.exp =
                hi.num * pow2Int offset.exp * pow2Int hi.exp + offset.num * pow2Int d * pow2Int hi.exp * pow2Int hi.exp := by
        rw [Int.add_mul]; congr 1; ac_rfl
      rw [e1, e2] at h1
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]; omega
    have h3 := Int.le_of_mul_le_mul_right h2 hphi
    unfold RatQ.le RatQ.ofDyad fixedPtRatQ; dsimp only
    rw [Int.natCast_mul, hcast]
    have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
    have hph : ((2 ^ hi.exp : Nat) : Int) = pow2Int hi.exp := rfl
    rw [hpo, hph]
    have eR : hi.num * ((pow2Int d - 1) * pow2Int offset.exp) = hi.num * (pow2Int d - 1) * pow2Int offset.exp := by ac_rfl
    rw [eR]; exact h3

theorem fixedPtRatQ_gt_lo {lo offset : Dyad} {slope : Int} (hneg : slope < 0)
    (hlo_lt : Dyad.lt lo ((lo.scalePow2 slope).add offset)) :
    RatQ.lt (RatQ.ofDyad lo) (fixedPtRatQ slope offset hneg) := by
  let d := (-slope).toNat
  have hds : slope = -(d : Int) := by omega
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hcast : ((2 ^ d - 1 : Nat) : Int) = pow2Int d - 1 := by unfold pow2Int; omega
  have hsc_lo : (lo.scalePow2 slope).valEq ⟨lo.num, lo.exp + d⟩ := by
    rw [hds]; exact Dyad.scalePow2_valEq_neg lo d
  have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc_lo (Dyad.valEq_refl offset))
    (Dyad.add_valEq_raw ⟨lo.num, lo.exp + d⟩ offset)
  have h1 := (Dyad.valEq_congr_lt (Dyad.valEq_refl lo) hraw).mp hlo_lt
  unfold Dyad.lt at h1; dsimp only at h1
  repeat rw [pow2Int_add] at h1
  have hplo := pow2Int_pos lo.exp
  have h2 : lo.num * (pow2Int d - 1) * pow2Int offset.exp * pow2Int lo.exp <
            offset.num * pow2Int d * pow2Int lo.exp * pow2Int lo.exp := by
    have e1 : lo.num * (pow2Int lo.exp * pow2Int d * pow2Int offset.exp) =
              lo.num * pow2Int d * pow2Int offset.exp * pow2Int lo.exp := by ac_rfl
    have e2 : (lo.num * pow2Int offset.exp + offset.num * (pow2Int lo.exp * pow2Int d)) * pow2Int lo.exp =
              lo.num * pow2Int offset.exp * pow2Int lo.exp + offset.num * pow2Int d * pow2Int lo.exp * pow2Int lo.exp := by
      rw [Int.add_mul]; congr 1; ac_rfl
    rw [e1, e2] at h1
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]; omega
  have h3 := Int.lt_of_mul_lt_mul_right h2 (by omega)
  unfold RatQ.lt RatQ.ofDyad fixedPtRatQ; dsimp only
  rw [Int.natCast_mul, hcast]
  have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
  have hpl : ((2 ^ lo.exp : Nat) : Int) = pow2Int lo.exp := rfl
  rw [hpo, hpl]
  have eL : lo.num * ((pow2Int d - 1) * pow2Int offset.exp) = lo.num * (pow2Int d - 1) * pow2Int offset.exp := by ac_rfl
  rw [eL]; exact h3

theorem fixedPtRatQ_lt_hi {hi offset : Dyad} {slope : Int} (hneg : slope < 0)
    (hhi_lt : Dyad.lt ((hi.scalePow2 slope).add offset) hi) :
    RatQ.lt (fixedPtRatQ slope offset hneg) (RatQ.ofDyad hi) := by
  let d := (-slope).toNat
  have hds : slope = -(d : Int) := by omega
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hcast : ((2 ^ d - 1 : Nat) : Int) = pow2Int d - 1 := by unfold pow2Int; omega
  have hsc_hi : (hi.scalePow2 slope).valEq ⟨hi.num, hi.exp + d⟩ := by
    rw [hds]; exact Dyad.scalePow2_valEq_neg hi d
  have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc_hi (Dyad.valEq_refl offset))
    (Dyad.add_valEq_raw ⟨hi.num, hi.exp + d⟩ offset)
  have h1 := (Dyad.valEq_congr_lt hraw (Dyad.valEq_refl hi)).mp hhi_lt
  unfold Dyad.lt at h1; dsimp only at h1
  repeat rw [pow2Int_add] at h1
  have hphi := pow2Int_pos hi.exp
  have h2 : offset.num * pow2Int d * pow2Int hi.exp * pow2Int hi.exp <
            hi.num * (pow2Int d - 1) * pow2Int offset.exp * pow2Int hi.exp := by
    have e1 : hi.num * (pow2Int hi.exp * pow2Int d * pow2Int offset.exp) =
              hi.num * pow2Int d * pow2Int offset.exp * pow2Int hi.exp := by ac_rfl
    have e2 : (hi.num * pow2Int offset.exp + offset.num * (pow2Int hi.exp * pow2Int d)) * pow2Int hi.exp =
              hi.num * pow2Int offset.exp * pow2Int hi.exp + offset.num * pow2Int d * pow2Int hi.exp * pow2Int hi.exp := by
      rw [Int.add_mul]; congr 1; ac_rfl
    rw [e1, e2] at h1
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]; omega
  have h3 := Int.lt_of_mul_lt_mul_right h2 (by omega)
  unfold RatQ.lt RatQ.ofDyad fixedPtRatQ; dsimp only
  rw [Int.natCast_mul, hcast]
  have hpo : ((2 ^ offset.exp : Nat) : Int) = pow2Int offset.exp := rfl
  have hph : ((2 ^ hi.exp : Nat) : Int) = pow2Int hi.exp := rfl
  rw [hpo, hph]
  have eR : hi.num * ((pow2Int d - 1) * pow2Int offset.exp) = hi.num * (pow2Int d - 1) * pow2Int offset.exp := by ac_rfl
  rw [eR]; exact h3

end ExactRatQ


section AffPieceAndFixedGerm

/-- Local affine-piece record `[lo, hi] -> (x ↦ 2^slope * x + offset)`. -/
structure AffPieceRec where
  lo : Dyad
  hi : Option Dyad
  slope : Int
  offset : Dyad
  deriving DecidableEq, Repr

def AffPieceRec.eval (r : AffPieceRec) (x : Dyad) : Dyad :=
  (x.scalePow2 r.slope).add r.offset

def AffPieceRec.containsBool (r : AffPieceRec) (x : Dyad) : Bool :=
  r.lo.leBool x &&
  match r.hi with
  | none => true
  | some hiVal => x.leBool hiVal

def AffPieceRec.contains (r : AffPieceRec) (x : Dyad) : Prop :=
  Dyad.le r.lo x ∧
  match r.hi with
  | none => True
  | some hiVal => Dyad.le x hiVal

theorem AffPieceRec.containsBool_eq_true (r : AffPieceRec) (x : Dyad) :
    r.containsBool x = true ↔ r.contains x := by
  unfold AffPieceRec.containsBool AffPieceRec.contains
  cases r.hi with
  | none => simp [Dyad.leBool_eq_true]
  | some hv => simp [Dyad.leBool_eq_true]

def AffPieceRec.IsSoundFor (r : AffPieceRec) (f : Dyad → Dyad) : Prop :=
  ∀ t : Dyad, r.contains t → (f t).valEq (r.eval t)

def IntervalTableSoundFor (tbl : List AffPieceRec) (f : Dyad → Dyad) : Prop :=
  ∀ r ∈ tbl, r.IsSoundFor f

theorem affPiece_diff_valEq (r : AffPieceRec) {u v gu gv : Dyad}
    (hu : gu.valEq (r.eval u)) (hv : gv.valEq (r.eval v)) :
    (gv.sub gu).valEq ((v.sub u).scalePow2 r.slope) := by
  unfold AffPieceRec.eval at hu hv
  have hu' := Dyad.valEq_trans hu (Dyad.add_valEq_raw (u.scalePow2 r.slope) r.offset)
  have hv' := Dyad.valEq_trans hv (Dyad.add_valEq_raw (v.scalePow2 r.slope) r.offset)
  have hsub_s : ((v.scalePow2 r.slope).sub (u.scalePow2 r.slope)).valEq ((v.sub u).scalePow2 r.slope) := by
    by_cases hs : r.slope ≥ 0
    · obtain ⟨e, he⟩ : ∃ e : Nat, r.slope = (e : Int) := ⟨r.slope.toNat, by omega⟩
      rw [he]
      have hvs := Dyad.scalePow2_valEq_pos v e
      have hus := Dyad.scalePow2_valEq_pos u e
      have h1 := Dyad.sub_valEq_raw (v.scalePow2 (e : Int)) (u.scalePow2 (e : Int))
      have h2 := Dyad.scalePow2_valEq_congr (Dyad.sub_valEq_raw v u) (e : Int)
      have h3 := Dyad.scalePow2_valEq_pos ⟨v.num * pow2Int u.exp - u.num * pow2Int v.exp, v.exp + u.exp⟩ e
      refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.valEq_trans h2 h3)))
      let sv := v.scalePow2 (e : Int); let su := u.scalePow2 (e : Int)
      unfold Dyad.valEq at hvs hus ⊢; dsimp only at hvs hus ⊢
      rw [pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      congr 1
      · calc sv.num * pow2Int su.exp * (pow2Int v.exp * pow2Int u.exp)
            = (sv.num * pow2Int v.exp) * (pow2Int u.exp * pow2Int su.exp) := by ac_rfl
          _ = (v.num * pow2Int e * pow2Int sv.exp) * (pow2Int u.exp * pow2Int su.exp) := by rw [hvs]
          _ = v.num * pow2Int u.exp * pow2Int e * (pow2Int sv.exp * pow2Int su.exp) := by ac_rfl
      · calc su.num * pow2Int sv.exp * (pow2Int v.exp * pow2Int u.exp)
            = (su.num * pow2Int u.exp) * (pow2Int v.exp * pow2Int sv.exp) := by ac_rfl
          _ = (u.num * pow2Int e * pow2Int su.exp) * (pow2Int v.exp * pow2Int sv.exp) := by rw [hus]
          _ = u.num * pow2Int v.exp * pow2Int e * (pow2Int sv.exp * pow2Int su.exp) := by ac_rfl
    · obtain ⟨e, he⟩ : ∃ e : Nat, r.slope = -(e : Int) := ⟨(-r.slope).toNat, by omega⟩
      rw [he]
      have hvs := Dyad.scalePow2_valEq_neg v e
      have hus := Dyad.scalePow2_valEq_neg u e
      have h1 := Dyad.sub_valEq_raw (v.scalePow2 (-(e : Int))) (u.scalePow2 (-(e : Int)))
      have h2 := Dyad.scalePow2_valEq_congr (Dyad.sub_valEq_raw v u) (-(e : Int))
      have h3 := Dyad.scalePow2_valEq_neg ⟨v.num * pow2Int u.exp - u.num * pow2Int v.exp, v.exp + u.exp⟩ e
      refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.valEq_trans h2 h3)))
      let sv := v.scalePow2 (-(e : Int)); let su := u.scalePow2 (-(e : Int))
      unfold Dyad.valEq at hvs hus ⊢; dsimp only at hvs hus ⊢
      rw [pow2Int_add] at hvs hus
      rw [pow2Int_add, pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul]
      congr 1
      · calc sv.num * pow2Int su.exp * (pow2Int v.exp * pow2Int u.exp * pow2Int e)
            = (sv.num * (pow2Int v.exp * pow2Int e)) * (pow2Int u.exp * pow2Int su.exp) := by ac_rfl
          _ = (v.num * pow2Int sv.exp) * (pow2Int u.exp * pow2Int su.exp) := by rw [hvs]
          _ = v.num * pow2Int u.exp * (pow2Int sv.exp * pow2Int su.exp) := by ac_rfl
      · calc su.num * pow2Int sv.exp * (pow2Int v.exp * pow2Int u.exp * pow2Int e)
            = (su.num * (pow2Int u.exp * pow2Int e)) * (pow2Int v.exp * pow2Int sv.exp) := by ac_rfl
          _ = (u.num * pow2Int su.exp) * (pow2Int v.exp * pow2Int sv.exp) := by rw [hus]
          _ = u.num * pow2Int v.exp * (pow2Int sv.exp * pow2Int su.exp) := by ac_rfl
  have hcancel_off : (gv.sub gu).valEq ((v.scalePow2 r.slope).sub (u.scalePow2 r.slope)) := by
    have hs1 := Dyad.sub_valEq_raw gv gu
    have hs2 := Dyad.sub_valEq_raw (v.scalePow2 r.slope) (u.scalePow2 r.slope)
    refine Dyad.valEq_trans hs1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm hs2))
    let sv := v.scalePow2 r.slope; let su := u.scalePow2 r.slope
    unfold Dyad.valEq at hu' hv' ⊢; dsimp only at hu' hv' ⊢
    rw [pow2Int_add] at hu' hv'
    rw [pow2Int_add, pow2Int_add]
    have hpo := pow2Int_pos r.offset.exp
    have hmul : (gv.num * pow2Int gu.exp - gu.num * pow2Int gv.exp) * (pow2Int sv.exp * pow2Int su.exp) * pow2Int r.offset.exp =
                (sv.num * pow2Int su.exp - su.num * pow2Int sv.exp) * (pow2Int gv.exp * pow2Int gu.exp) * pow2Int r.offset.exp := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have hv1 : gv.num * pow2Int gu.exp * (pow2Int sv.exp * pow2Int su.exp) * pow2Int r.offset.exp =
                 (sv.num * pow2Int r.offset.exp + r.offset.num * pow2Int sv.exp) * pow2Int gv.exp *
                   pow2Int gu.exp * pow2Int su.exp := by
        calc gv.num * pow2Int gu.exp * (pow2Int sv.exp * pow2Int su.exp) * pow2Int r.offset.exp
            = (gv.num * (pow2Int sv.exp * pow2Int r.offset.exp)) * pow2Int gu.exp * pow2Int su.exp := by ac_rfl
          _ = (sv.num * pow2Int r.offset.exp + r.offset.num * pow2Int sv.exp) * pow2Int gv.exp *
                pow2Int gu.exp * pow2Int su.exp := by rw [hv']
      have hu1 : gu.num * pow2Int gv.exp * (pow2Int sv.exp * pow2Int su.exp) * pow2Int r.offset.exp =
                 (su.num * pow2Int r.offset.exp + r.offset.num * pow2Int su.exp) * pow2Int gu.exp *
                   pow2Int gv.exp * pow2Int sv.exp := by
        calc gu.num * pow2Int gv.exp * (pow2Int sv.exp * pow2Int su.exp) * pow2Int r.offset.exp
            = (gu.num * (pow2Int su.exp * pow2Int r.offset.exp)) * pow2Int gv.exp * pow2Int sv.exp := by ac_rfl
          _ = (su.num * pow2Int r.offset.exp + r.offset.num * pow2Int su.exp) * pow2Int gu.exp *
                pow2Int gv.exp * pow2Int sv.exp := by rw [hu']
      rw [hv1, hu1, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have hoff_eq : r.offset.num * pow2Int sv.exp * pow2Int gv.exp * pow2Int gu.exp * pow2Int su.exp =
                     r.offset.num * pow2Int su.exp * pow2Int gu.exp * pow2Int gv.exp * pow2Int sv.exp := by ac_rfl
      have h1eq : sv.num * pow2Int r.offset.exp * pow2Int gv.exp * pow2Int gu.exp * pow2Int su.exp =
                  sv.num * pow2Int su.exp * (pow2Int gv.exp * pow2Int gu.exp) * pow2Int r.offset.exp := by ac_rfl
      have h2eq : su.num * pow2Int r.offset.exp * pow2Int gu.exp * pow2Int gv.exp * pow2Int sv.exp =
                  su.num * pow2Int sv.exp * (pow2Int gv.exp * pow2Int gu.exp) * pow2Int r.offset.exp := by ac_rfl
      omega
    exact Int.eq_of_mul_eq_mul_right (by omega) hmul
  exact Dyad.valEq_trans hcancel_off hsub_s

def affRecSelfStep (r : AffPieceRec) : AffPieceRec → AffPieceRec
  | acc =>
    { lo := r.lo
      hi := r.hi
      slope := acc.slope + r.slope
      offset := (acc.offset.scalePow2 r.slope).add r.offset }

def affRecPow (r : AffPieceRec) : Nat → AffPieceRec
  | 0 => { lo := r.lo, hi := r.hi, slope := 0, offset := Dyad.zero }
  | n + 1 => affRecSelfStep r (affRecPow r n)

theorem affRecPow_eval_eq_iter (r : AffPieceRec) (n : Nat) (x : Dyad) (hx : x.IsCanon) :
    (affRecPow r n).eval x = iter r.eval n x := by
  induction n with
  | zero =>
    unfold affRecPow AffPieceRec.eval iter; dsimp only
    rw [Dyad.scalePow2_zero_eq hx, Dyad.add_zero x hx]
  | succ n ih =>
    unfold affRecPow affRecSelfStep iter; dsimp only
    rw [← ih]
    unfold AffPieceRec.eval; dsimp only
    rw [Dyad.add_scalePow2, Dyad.scalePow2_add, Dyad.add_assoc]

/-- **Self-Capturing Contracting Fixed Germ** (handles BOTH dyadic and non-dyadic interior fixed points!). -/
structure SelfCapturingFixedGerm (g : Dyad → Dyad) where
  lo : Dyad
  hi : Dyad
  slope : Int
  offset : Dyad
  hslope_neg : slope < 0
  hlo_le_hi : Dyad.le lo hi
  hmap_lo : Dyad.le lo ((AffPieceRec.mk lo (some hi) slope offset).eval lo)
  hmap_hi : Dyad.le ((AffPieceRec.mk lo (some hi) slope offset).eval hi) hi
  hagree : ∀ t : Dyad, Dyad.le lo t → Dyad.le t hi →
    g t = (AffPieceRec.mk lo (some hi) slope offset).eval t

def SelfCapturingFixedGerm.toPiece {g : Dyad → Dyad} (fg : SelfCapturingFixedGerm g) : AffPieceRec :=
  ⟨fg.lo, some fg.hi, fg.slope, fg.offset⟩

def SelfCapturingFixedGerm.fixedPt {g : Dyad → Dyad} (fg : SelfCapturingFixedGerm g) : RatQ :=
  fixedPtRatQ fg.slope fg.offset fg.hslope_neg

theorem SelfCapturingFixedGerm.capture_forever {g : Dyad → Dyad} (fg : SelfCapturingFixedGerm g)
    (x : Dyad) (hx : x.IsCanon) (hlo : Dyad.le fg.lo x) (hhi : Dyad.le x fg.hi) (N : Nat) :
    Dyad.le fg.lo (iter g N x) ∧ Dyad.le (iter g N x) fg.hi ∧
    iter g N x = (affRecPow fg.toPiece N).eval x := by
  have hmono : ∀ a b : Dyad, Dyad.le a b → Dyad.le (fg.toPiece.eval a) (fg.toPiece.eval b) := by
    intro a b hab
    unfold AffPieceRec.eval
    exact Dyad.add_le_add (Dyad.le_scalePow2_of_le hab fg.toPiece.slope) (Dyad.le_refl _)
  have hind : ∀ n : Nat, Dyad.le fg.lo (iter g n x) ∧ Dyad.le (iter g n x) fg.hi ∧
                         iter g n x = iter fg.toPiece.eval n x := by
    intro n
    induction n with
    | zero => exact ⟨hlo, hhi, rfl⟩
    | succ n ih =>
      rcases ih with ⟨ha, hb, heq⟩
      have hstep : iter g (n + 1) x = fg.toPiece.eval (iter g n x) := by
        simp only [iter]; exact fg.hagree (iter g n x) ha hb
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; exact Dyad.le_trans fg.hmap_lo (hmono fg.lo (iter g n x) ha)
      · rw [hstep]; exact Dyad.le_trans (hmono (iter g n x) fg.hi hb) fg.hmap_hi
      · rw [hstep, heq]; rfl
  rcases hind N with ⟨ha, hb, heq⟩
  rw [← affRecPow_eval_eq_iter fg.toPiece N x hx] at heq
  exact ⟨ha, hb, heq⟩

/-- **Exact Geometric Convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`** inside ANY `SelfCapturingFixedGerm`! -/
theorem SelfCapturingFixedGerm.geometric_convergence {g : Dyad → Dyad} (fg : SelfCapturingFixedGerm g)
    (x : Dyad) (hx : x.IsCanon) (hlo : Dyad.le fg.lo x) (hhi : Dyad.le x fg.hi) (n : Nat) :
    let d := (-fg.slope).toNat
    ((RatQ.ofDyad (iter g n x)).sub fg.fixedPt).valEq
      (((RatQ.ofDyad x).sub fg.fixedPt).scalePow2 (-((n * d : Nat) : Int))) ∧
    RatQ.le ((RatQ.ofDyad (iter g n x)).sub fg.fixedPt).abs
      (((RatQ.ofDyad x).sub fg.fixedPt).abs.scalePow2 (-(n : Int))) := by
  let d := (-fg.slope).toNat
  have hds : fg.slope = -(d : Int) := by have := fg.hslope_neg; omega
  have hd1 : 1 ≤ d := by have := fg.hslope_neg; omega
  have hsub_congr : ∀ a a' b : RatQ, a.valEq a' → (a.sub b).valEq (a'.sub b) := by
    intro a a' b ha
    unfold RatQ.valEq at ha ⊢; unfold RatQ.sub; dsimp only
    repeat rw [Int.natCast_mul]
    rw [Int.sub_mul, Int.sub_mul]
    congr 1
    · calc a.num * (b.den : Int) * ((a'.den : Int) * b.den)
          = (a.num * a'.den) * ((b.den : Int) * b.den) := by ac_rfl
        _ = (a'.num * a.den) * ((b.den : Int) * b.den) := by rw [ha]
        _ = a'.num * (b.den : Int) * ((a.den : Int) * b.den) := by ac_rfl
    · ac_rfl
  have hsc_congr : ∀ a b : RatQ, a.valEq b → (a.scalePow2 fg.slope).valEq (b.scalePow2 fg.slope) := by
    intro a b hab
    unfold RatQ.valEq at hab ⊢; unfold RatQ.scalePow2
    have hnge : ¬ fg.slope ≥ 0 := by have := fg.hslope_neg; omega
    rw [if_neg hnge, if_neg hnge]; dsimp only
    repeat rw [Int.natCast_mul]
    calc a.num * ((b.den : Int) * (2 ^ (-fg.slope).toNat : Nat))
        = (a.num * (b.den : Int)) * (2 ^ (-fg.slope).toNat : Nat) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (2 ^ (-fg.slope).toNat : Nat) := by rw [hab]
      _ = b.num * ((a.den : Int) * (2 ^ (-fg.slope).toNat : Nat)) := by ac_rfl
  have hexact : ∀ m : Nat,
      ((RatQ.ofDyad (iter g m x)).sub fg.fixedPt).valEq
        (((RatQ.ofDyad x).sub fg.fixedPt).scalePow2 (-((m * d : Nat) : Int))) := by
    intro m
    induction m with
    | zero =>
      simp only [iter, Nat.zero_mul, Int.ofNat_zero, Int.neg_zero]
      unfold RatQ.scalePow2 RatQ.valEq
      simp only [ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero, pow2Int_zero, Int.mul_one]
    | succ m ih =>
      have hcap := fg.capture_forever x hx hlo hhi m
      have hstep : iter g (m + 1) x = ((iter g m x).scalePow2 fg.slope).add fg.offset := by
        simp only [iter]; exact fg.hagree (iter g m x) hcap.1 hcap.2.1
      rw [hstep]
      have h1 := hsub_congr _ _ fg.fixedPt (RatQ.ofDyad_affEval_valEq fg.slope fg.offset (iter g m x))
      have h2 := RatQ.affEval_sub_fixedPt fg.slope fg.offset fg.hslope_neg (RatQ.ofDyad (iter g m x))
      have h3 := hsc_congr _ _ ih
      have h4 : ((((RatQ.ofDyad x).sub fg.fixedPt).scalePow2 (-((m * d : Nat) : Int))).scalePow2 fg.slope).valEq
                (((RatQ.ofDyad x).sub fg.fixedPt).scalePow2 (-(((m + 1) * d : Nat) : Int))) := by
        rw [hds, Nat.succ_mul]
        exact RatQ.scalePow2_neg_add ((RatQ.ofDyad x).sub fg.fixedPt) (m * d) d
      exact RatQ.valEq_trans h1 (RatQ.valEq_trans h2 (RatQ.valEq_trans h3 h4))
  have hm := hexact n
  refine ⟨hm, ?_⟩
  have habs1 := RatQ.abs_valEq_congr hm
  have habs2 := RatQ.abs_scalePow2_neg ((RatQ.ofDyad x).sub fg.fixedPt) (n * d)
  have hmono := RatQ.abs_scalePow2_neg_mono ((RatQ.ofDyad x).sub fg.fixedPt) (e1 := n * d) (e2 := n) (by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * d := Nat.mul_le_mul_left n hd1)
  exact (RatQ.valEq_congr_le (RatQ.valEq_trans habs1 habs2) (RatQ.valEq_refl _)).mpr hmono

end AffPieceAndFixedGerm


-- =============================================================================
-- PART 1: UNCONDITIONAL CONSTRUCTIVE PIECEWISE-LINEAR IVT & ATTRACTING
--         FIXED-GERM THEOREM IN THOMPSON'S F (`PAHomeo`)
--         Unifying `59D` `(H1)` (`RightmostLeId`) & `59B` `FixedGermCapture`
-- =============================================================================

section ConstructivePLIVT

/-- One bounded dyadic-affine segment `[lo, hi] -> (x ↦ 2^slope * x + offset)`. -/
structure PASeg where
  lo : Dyad
  hi : Dyad
  slope : Int
  offset : Dyad
  deriving DecidableEq, Repr

def PASeg.eval (s : PASeg) (x : Dyad) : Dyad :=
  (x.scalePow2 s.slope).add s.offset

def PASeg.toAffPieceRec (s : PASeg) : AffPieceRec :=
  ⟨s.lo, some s.hi, s.slope, s.offset⟩

/-- Continuous piecewise-dyadic-affine map on `[0, ∞)` (representing any element of Thompson's F
    on `[0, ∞)` or `[0, 1]`): finite list of contiguous bounded segments `segs` plus tail ray `[tailLo, ∞)`. -/
structure PAHomeo where
  segs : List PASeg
  tailLo : Dyad
  tailSlope : Int
  tailOffset : Dyad
  deriving DecidableEq, Repr

def evalSegChain (segs : List PASeg) (tailLo : Dyad) (tSlope : Int) (tOffset : Dyad) (x : Dyad) : Dyad :=
  match segs with
  | [] => (x.scalePow2 tSlope).add tOffset
  | s :: rest =>
    if x.leBool s.hi then s.eval x
    else evalSegChain rest tailLo tSlope tOffset x

def PAHomeo.eval (g : PAHomeo) (x : Dyad) : Dyad :=
  evalSegChain g.segs g.tailLo g.tailSlope g.tailOffset x

/-- Contiguous, strictly ordered, continuous piecewise-dyadic-affine segment chain well-formedness. -/
def SegChainWF : Dyad → List PASeg → Dyad → Int → Dyad → Prop
  | curLo, [], tailLo, _, _ => curLo = tailLo
  | curLo, s :: rest, tailLo, tSlope, tOffset =>
    s.lo = curLo ∧ Dyad.lt s.lo s.hi ∧
    (match rest with
     | [] => s.hi = tailLo ∧ (s.eval s.hi).valEq ((tailLo.scalePow2 tSlope).add tOffset)
     | s' :: _ => s.hi = s'.lo ∧ (s.eval s.hi).valEq (s'.eval s'.lo)) ∧
    SegChainWF s.hi rest tailLo tSlope tOffset

def PAHomeo.WF (g : PAHomeo) : Prop :=
  SegChainWF Dyad.zero g.segs g.tailLo g.tailSlope g.tailOffset

theorem evalSegChain_tail {segs : List PASeg} {curLo tailLo : Dyad} {tSlope : Int} {tOffset : Dyad}
    (hwf : SegChainWF curLo segs tailLo tSlope tOffset)
    {x : Dyad} (hx : Dyad.le tailLo x) :
    evalSegChain segs tailLo tSlope tOffset x = (x.scalePow2 tSlope).add tOffset := by
  induction segs generalizing curLo x with
  | nil => rfl
  | cons s rest ih =>
    rcases hwf with ⟨hlo, hlt, hcont, hrest⟩
    unfold evalSegChain
    have hhi_le_tail : Dyad.le s.hi tailLo := by
      have aux : ∀ (L : List PASeg) (c : Dyad), SegChainWF c L tailLo tSlope tOffset → Dyad.le c tailLo := by
        intro L
        induction L with
        | nil => intro c h; subst h; exact Dyad.le_refl _
        | cons u us ihu =>
          intro c ⟨hu_lo, hu_lt, _, hu_rest⟩
          rw [← hu_lo]
          exact Dyad.le_trans (Dyad.le_of_lt hu_lt) (ihu u.hi hu_rest)
      exact aux rest s.hi hrest
    by_cases hle : x.leBool s.hi = true
    · simp only [hle, ite_true]
      have hx_le : Dyad.le x s.hi := (Dyad.leBool_eq_true x s.hi).mp hle
      have hx_eq_hi : x.valEq s.hi := by
        have h1 : Dyad.le s.hi x := Dyad.le_trans hhi_le_tail hx
        unfold Dyad.le at hx_le h1; unfold Dyad.valEq; omega
      have hhi_eq_tail : s.hi.valEq tailLo := by
        have h1 : Dyad.le tailLo s.hi := Dyad.le_trans hx hx_le
        unfold Dyad.le at hhi_le_tail h1; unfold Dyad.valEq; omega
      have h_s_eq_next : (s.eval s.hi) = evalSegChain rest tailLo tSlope tOffset s.hi := by
        cases rest with
        | nil =>
          rcases hcont with ⟨hht, hveq⟩
          unfold PASeg.eval at hveq ⊢; unfold evalSegChain
          refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
          rw [hht] at hveq ⊢; exact hveq
        | cons s' rest' =>
          rcases hcont with ⟨hhs', hveq⟩
          unfold evalSegChain
          have hle' : s.hi.leBool s'.hi = true := by
            rw [Dyad.leBool_eq_true, hhs']
            exact Dyad.le_of_lt hrest.2.1
          simp only [hle', ite_true]
          refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
          rw [hhs'] at hveq ⊢; exact hveq
      have hstep1 : s.eval x = s.eval s.hi := by
        unfold PASeg.eval; exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr hx_eq_hi s.slope) (Dyad.valEq_refl _)
      have hstep2 : evalSegChain rest tailLo tSlope tOffset s.hi = (s.hi.scalePow2 tSlope).add tOffset :=
        ih hrest (Dyad.le_trans hx hx_le)
      have hstep3 : (s.hi.scalePow2 tSlope).add tOffset = (x.scalePow2 tSlope).add tOffset :=
        Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr hx_eq_hi.symm tSlope) (Dyad.valEq_refl _)
      rw [hstep1, h_s_eq_next, hstep2, hstep3]
    · rw [if_neg hle]
      exact ih hrest hx

/-- Exact continuity at the left boundary of the tail of a `SegChainWF`:
    `s.eval s.hi = evalSegChain rest tailLo tSlope tOffset s.hi`. -/
theorem evalSegChain_boundary_eq {s : PASeg} {rest : List PASeg} {curLo tailLo : Dyad}
    {tSlope : Int} {tOffset : Dyad}
    (hwf : SegChainWF curLo (s :: rest) tailLo tSlope tOffset) :
    s.eval s.hi = evalSegChain rest tailLo tSlope tOffset s.hi := by
  rcases hwf with ⟨_, _, hcont, hrest⟩
  cases rest with
  | nil =>
    rcases hcont with ⟨hht, hveq⟩
    unfold PASeg.eval at hveq ⊢; unfold evalSegChain
    rw [hht] at hveq ⊢
    exact Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) hveq
  | cons s' rest' =>
    rcases hcont with ⟨hhs', hveq⟩
    unfold evalSegChain
    have hle' : s.hi.leBool s'.hi = true := by
      rw [Dyad.leBool_eq_true, hhs']; exact Dyad.le_of_lt hrest.2.1
    simp only [hle', ite_true]
    rw [hhs'] at hveq ⊢
    exact Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) hveq

/-- **Computable PL-IVT Crossing-Segment Finder (`findCrossingSegChain`)**:
    Given `segs`, `tail`, and `[a, b]` with `a < b`, `a ≤ g(a)`, `g(b) ≤ b`, and (`a < g(a) ∨ g(b) < b`),
    constructively returns the FIRST crossing affine piece `[lo, hi] ⊆ [a, b]` with `slope ≤ -1`! -/
def findCrossingSegChain (segs : List PASeg) (tailLo : Dyad) (tSlope : Int) (tOffset : Dyad)
    (a b : Dyad) : AffPieceRec :=
  match segs with
  | [] => ⟨a, some b, tSlope, tOffset⟩
  | s :: rest =>
    if a.ltBool s.hi then
      if b.leBool s.hi then
        ⟨a, some b, s.slope, s.offset⟩
      else if (s.eval s.hi).leBool s.hi && (a.ltBool (s.eval a) || (s.eval s.hi).ltBool s.hi) then
        ⟨a, some s.hi, s.slope, s.offset⟩
      else
        findCrossingSegChain rest tailLo tSlope tOffset s.hi b
    else
      findCrossingSegChain rest tailLo tSlope tOffset a b

def paIVTFindGerm (g : PAHomeo) (a b : Dyad) : AffPieceRec :=
  findCrossingSegChain g.segs g.tailLo g.tailSlope g.tailOffset a b

/-- **Core Constructive PL-IVT Lemma on `SegChainWF`** (100% choice-free!):
    Works uniformly for BOTH upward crossings (`g(a) > a ∧ g(b) ≤ b`) AND downward crossings (`g(a) ≥ a ∧ g(b) < b`)! -/
theorem findCrossingSegChain_spec
    (segs : List PASeg) (curLo tailLo : Dyad) (tSlope : Int) (tOffset : Dyad)
    (hwf : SegChainWF curLo segs tailLo tSlope tOffset)
    (a b : Dyad) (hcur : Dyad.le curLo a) (hab : Dyad.lt a b)
    (hga_ge : Dyad.le a (evalSegChain segs tailLo tSlope tOffset a))
    (hgb_le : Dyad.le (evalSegChain segs tailLo tSlope tOffset b) b)
    (hstrict : Dyad.lt a (evalSegChain segs tailLo tSlope tOffset a) ∨
               Dyad.lt (evalSegChain segs tailLo tSlope tOffset b) b) :
    let r := findCrossingSegChain segs tailLo tSlope tOffset a b
    ∃ hi : Dyad,
      r.hi = some hi ∧
      Dyad.le a r.lo ∧ Dyad.lt r.lo hi ∧ Dyad.le hi b ∧
      r.slope ≤ -1 ∧
      Dyad.le r.lo (r.eval r.lo) ∧
      Dyad.le (r.eval hi) hi ∧
      (Dyad.lt a (evalSegChain segs tailLo tSlope tOffset a) → Dyad.lt r.lo (r.eval r.lo)) ∧
      (Dyad.lt (evalSegChain segs tailLo tSlope tOffset b) b →
        Dyad.lt hi b ∨ Dyad.lt (r.eval hi) hi) ∧
      (∀ t : Dyad, Dyad.le r.lo t → Dyad.le t hi →
        evalSegChain segs tailLo tSlope tOffset t = r.eval t) := by
  induction segs generalizing curLo a with
  | nil =>
    unfold evalSegChain at hga_ge hgb_le hstrict ⊢; unfold findCrossingSegChain
    refine ⟨b, rfl, Dyad.le_refl a, hab, Dyad.le_refl b, ?_, hga_ge, hgb_le,
      fun h => h, fun h => Or.inr h, fun _ _ _ => rfl⟩
    exact slope_neg_of_crossing hab hga_ge hgb_le hstrict
  | cons s rest ih =>
    have hbd := evalSegChain_boundary_eq hwf
    rcases hwf with ⟨hlo_eq, hseg_lt, hcont, hrest⟩
    unfold findCrossingSegChain
    by_cases ha_lt : a.ltBool s.hi = true
    · simp only [ha_lt, ite_true]
      have ha_ltP : Dyad.lt a s.hi := (Dyad.ltBool_eq_true a s.hi).mp ha_lt
      have ha_leB : a.leBool s.hi = true := (Dyad.leBool_eq_true a s.hi).mpr (Dyad.le_of_lt ha_ltP)
      have hev_a : evalSegChain (s :: rest) tailLo tSlope tOffset a = s.eval a := by
        unfold evalSegChain; simp only [ha_leB, ite_true]
      rw [hev_a] at hga_ge hstrict
      by_cases hb_le : b.leBool s.hi = true
      · simp only [hb_le, ite_true]
        have hb_leP : Dyad.le b s.hi := (Dyad.leBool_eq_true b s.hi).mp hb_le
        have hev_b : evalSegChain (s :: rest) tailLo tSlope tOffset b = s.eval b := by
          unfold evalSegChain; simp only [hb_le, ite_true]
        rw [hev_b] at hgb_le hstrict
        refine ⟨b, rfl, Dyad.le_refl a, hab, Dyad.le_refl b, ?_, hga_ge, hgb_le, ?_, ?_, ?_⟩
        · exact slope_neg_of_crossing hab hga_ge hgb_le hstrict
        · intro hlt; rw [hev_a] at hlt; exact hlt
        · intro hlt; rw [hev_b] at hlt; exact Or.inr hlt
        · intro t _ htb
          unfold evalSegChain
          have ht_le : t.leBool s.hi = true := (Dyad.leBool_eq_true t s.hi).mpr (Dyad.le_trans htb hb_leP)
          simp only [ht_le, ite_true]; rfl
      · rw [if_neg hb_le]
        have hhi_lt_b : Dyad.lt s.hi b :=
          Dyad.lt_of_not_le (fun h => hb_le ((Dyad.leBool_eq_true b s.hi).mpr h))
        have hev_b : evalSegChain (s :: rest) tailLo tSlope tOffset b = evalSegChain rest tailLo tSlope tOffset b := by
          conv => lhs; unfold evalSegChain
          rw [if_neg hb_le]
        rw [hev_b] at hgb_le hstrict
        by_cases hcond : ((s.eval s.hi).leBool s.hi && (a.ltBool (s.eval a) || (s.eval s.hi).ltBool s.hi)) = true
        · simp only [hcond, ite_true]
          have hpair := Bool.and_eq_true_iff.mp hcond
          have hmidP : Dyad.le (s.eval s.hi) s.hi := (Dyad.leBool_eq_true ..).mp hpair.1
          have hstr_seg : Dyad.lt a (s.eval a) ∨ Dyad.lt (s.eval s.hi) s.hi := by
            rcases Bool.or_eq_true_iff.mp hpair.2 with h1 | h2
            · exact Or.inl ((Dyad.ltBool_eq_true ..).mp h1)
            · exact Or.inr ((Dyad.ltBool_eq_true ..).mp h2)
          refine ⟨s.hi, rfl, Dyad.le_refl a, ha_ltP, Dyad.le_of_lt hhi_lt_b, ?_, hga_ge, hmidP, ?_, ?_, ?_⟩
          · exact slope_neg_of_crossing ha_ltP hga_ge hmidP hstr_seg
          · intro hlt; rw [hev_a] at hlt; exact hlt
          · intro _; exact Or.inl hhi_lt_b
          · intro t _ hthi
            unfold evalSegChain
            have ht_le : t.leBool s.hi = true := (Dyad.leBool_eq_true t s.hi).mpr hthi
            simp only [ht_le, ite_true]; rfl
        · rw [if_neg hcond]
          -- Either `s.hi < s.eval s.hi`, OR (`s.eval s.hi = s.hi` AND `s.eval a = a` AND `eval_b < b`)!
          have hmid_ge : Dyad.le s.hi (evalSegChain rest tailLo tSlope tOffset s.hi) := by
            rw [← hbd]
            by_cases hm : (s.eval s.hi).leBool s.hi = true
            · have hmP := (Dyad.leBool_eq_true ..).mp hm
              have hnot_or : ¬ ((a.ltBool (s.eval a) || (s.eval s.hi).ltBool s.hi) = true) := by
                intro hor; exact hcond (Bool.and_eq_true_iff.mpr ⟨hm, hor⟩)
              have hnot_lt_hi : ¬ Dyad.lt (s.eval s.hi) s.hi := fun h =>
                hnot_or (Bool.or_eq_true_iff.mpr (Or.inr ((Dyad.ltBool_eq_true ..).mpr h)))
              exact Dyad.le_of_not_lt hnot_lt_hi
            · exact Dyad.le_of_lt (Dyad.lt_of_not_le (fun h => hm ((Dyad.leBool_eq_true ..).mpr h)))
          have hstrict_rest :
              Dyad.lt s.hi (evalSegChain rest tailLo tSlope tOffset s.hi) ∨
              Dyad.lt (evalSegChain rest tailLo tSlope tOffset b) b := by
            by_cases hm : (s.eval s.hi).leBool s.hi = true
            · have hnot_or : ¬ ((a.ltBool (s.eval a) || (s.eval s.hi).ltBool s.hi) = true) := by
                intro hor; exact hcond (Bool.and_eq_true_iff.mpr ⟨hm, hor⟩)
              have hnot_lt_a : ¬ Dyad.lt a (s.eval a) := fun h =>
                hnot_or (Bool.or_eq_true_iff.mpr (Or.inl ((Dyad.ltBool_eq_true ..).mpr h)))
              cases hstrict with
              | inl h => exact False.elim (hnot_lt_a h)
              | inr h => exact Or.inr h
            · left; rw [← hbd]
              exact Dyad.lt_of_not_le (fun h => hm ((Dyad.leBool_eq_true ..).mpr h))
          have hrec := ih s.hi hrest s.hi (Dyad.le_refl s.hi) hhi_lt_b hmid_ge hgb_le hstrict_rest
          rcases hrec with ⟨hi, hhi_eq, hlo_ge, hlo_lt, hhi_le, hsl, hm_lo, hm_hi, hst_l, hst_r, hagr⟩
          refine ⟨hi, hhi_eq, Dyad.le_trans (Dyad.le_of_lt ha_ltP) hlo_ge, hlo_lt, hhi_le,
            hsl, hm_lo, hm_hi, ?_, ?_, ?_⟩
          · intro ha_str
            rw [hev_a] at ha_str
            have hnot_le : ¬ ((s.eval s.hi).leBool s.hi = true) := fun hm =>
              hcond (Bool.and_eq_true_iff.mpr ⟨hm, Bool.or_eq_true_iff.mpr (Or.inl ((Dyad.ltBool_eq_true ..).mpr ha_str))⟩)
            have hhi_lt_ev : Dyad.lt s.hi (evalSegChain rest tailLo tSlope tOffset s.hi) := by
              rw [← hbd]; exact Dyad.lt_of_not_le (fun h => hnot_le ((Dyad.leBool_eq_true ..).mpr h))
            exact hst_l hhi_lt_ev
          · intro hb_str; rw [hev_b] at hb_str; exact hst_r hb_str
          · intro t hlo_t ht_hi
            have hhi_le_t : Dyad.le s.hi t := Dyad.le_trans hlo_ge hlo_t
            by_cases hteq : t.leBool s.hi = true
            · unfold evalSegChain; simp only [hteq, ite_true]
              have ht_le : Dyad.le t s.hi := (Dyad.leBool_eq_true t s.hi).mp hteq
              have ht_veq : t.valEq s.hi := by unfold Dyad.le at hhi_le_t ht_le; unfold Dyad.valEq; omega
              have hs_eq : s.eval t = s.eval s.hi := by
                unfold PASeg.eval
                exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr ht_veq s.slope) (Dyad.valEq_refl _)
              rw [hs_eq, hbd]
              have hr_eq : (findCrossingSegChain rest tailLo tSlope tOffset s.hi b).eval s.hi =
                           (findCrossingSegChain rest tailLo tSlope tOffset s.hi b).eval t := by
                unfold AffPieceRec.eval
                exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr ht_veq.symm _) (Dyad.valEq_refl _)
              rw [← hr_eq]
              exact hagr s.hi ((Dyad.valEq_congr_le (Dyad.valEq_refl _) ht_veq).mp hlo_t)
                ((Dyad.valEq_congr_le ht_veq (Dyad.valEq_refl _)).mp ht_hi)
            · unfold evalSegChain; rw [if_neg hteq]
              exact hagr t hlo_t ht_hi
    · rw [if_neg ha_lt]
      have hhi_le_a : Dyad.le s.hi a :=
        Dyad.le_of_not_lt (fun h => ha_lt ((Dyad.ltBool_eq_true a s.hi).mpr h))
      have hev_a : evalSegChain (s :: rest) tailLo tSlope tOffset a = evalSegChain rest tailLo tSlope tOffset a := by
        conv => lhs; unfold evalSegChain
        by_cases ha_le : a.leBool s.hi = true
        · simp only [ha_le, ite_true]
          have ha_leP := (Dyad.leBool_eq_true a s.hi).mp ha_le
          have ha_veq : a.valEq s.hi := by unfold Dyad.le at hhi_le_a ha_leP; unfold Dyad.valEq; omega
          have hs_eq : s.eval a = s.eval s.hi := by
            unfold PASeg.eval
            exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr ha_veq s.slope) (Dyad.valEq_refl _)
          have hrest_eq : evalSegChain rest tailLo tSlope tOffset s.hi = evalSegChain rest tailLo tSlope tOffset a := by
            have aux_veq : ∀ (L : List PASeg) (x y : Dyad), x.valEq y →
                evalSegChain L tailLo tSlope tOffset x = evalSegChain L tailLo tSlope tOffset y := by
              intro L
              induction L with
              | nil =>
                intro x y hxy; unfold evalSegChain
                exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr hxy tSlope) (Dyad.valEq_refl _)
              | cons u us ihu =>
                intro x y hxy; unfold evalSegChain
                have hiff : x.leBool u.hi = y.leBool u.hi := by
                  by_cases hx : x.leBool u.hi = true
                  · have hy : y.leBool u.hi = true := (Dyad.leBool_eq_true ..).mpr
                      ((Dyad.valEq_congr_le hxy (Dyad.valEq_refl _)).mp ((Dyad.leBool_eq_true ..).mp hx))
                    rw [hx, hy]
                  · have hy : y.leBool u.hi = false := by
                      cases h : y.leBool u.hi
                      · rfl
                      · exfalso; exact hx ((Dyad.leBool_eq_true ..).mpr
                          ((Dyad.valEq_congr_le hxy.symm (Dyad.valEq_refl _)).mp ((Dyad.leBool_eq_true ..).mp h)))
                    have hx' : x.leBool u.hi = false := by cases h : x.leBool u.hi <;> simp_all
                    rw [hx', hy]
                rw [hiff]
                by_cases hy : y.leBool u.hi = true
                · simp only [hy, ite_true]; unfold PASeg.eval
                  exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr hxy u.slope) (Dyad.valEq_refl _)
                · rw [if_neg hy, if_neg hy]; exact ihu x y hxy
            exact aux_veq rest s.hi a ha_veq.symm
          rw [hs_eq, hbd, hrest_eq]
        · rw [if_neg ha_le]
      have hb_not_le : b.leBool s.hi ≠ true := by
        intro hb
        have hlt := Dyad.lt_of_le_of_lt hhi_le_a hab
        exact Dyad.lt_irrefl s.hi (Dyad.lt_of_lt_of_le hlt ((Dyad.leBool_eq_true ..).mp hb))
      have hev_b : evalSegChain (s :: rest) tailLo tSlope tOffset b = evalSegChain rest tailLo tSlope tOffset b := by
        conv => lhs; unfold evalSegChain
        rw [if_neg hb_not_le]
      rw [hev_a] at hga_ge hstrict; rw [hev_b] at hgb_le hstrict
      have hrec := ih s.hi hrest a hhi_le_a hab hga_ge hgb_le hstrict
      rcases hrec with ⟨hi, hhi_eq, hlo_ge, hlo_lt, hhi_le, hsl, hm_lo, hm_hi, hst_l, hst_r, hagr⟩
      refine ⟨hi, hhi_eq, hlo_ge, hlo_lt, hhi_le, hsl, hm_lo, hm_hi,
        fun h => hst_l (by rwa [← hev_a]), fun h => hst_r (by rwa [← hev_b]), ?_⟩
      intro t hlo_t ht_hi
      have hhi_le_t : Dyad.le s.hi t := Dyad.le_trans hhi_le_a (Dyad.le_trans hlo_ge hlo_t)
      by_cases hteq : t.leBool s.hi = true
      · unfold evalSegChain; simp only [hteq, ite_true]
        have ht_le := (Dyad.leBool_eq_true t s.hi).mp hteq
        have ht_veq : t.valEq s.hi := by unfold Dyad.le at hhi_le_t ht_le; unfold Dyad.valEq; omega
        have hs_eq : s.eval t = s.eval s.hi := by
          unfold PASeg.eval
          exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr ht_veq s.slope) (Dyad.valEq_refl _)
        rw [hs_eq, hbd]
        have hr_eq : (findCrossingSegChain rest tailLo tSlope tOffset a b).eval s.hi =
                     (findCrossingSegChain rest tailLo tSlope tOffset a b).eval t := by
          unfold AffPieceRec.eval
          exact Dyad.add_eq_of_valEq (Dyad.scalePow2_valEq_congr ht_veq.symm _) (Dyad.valEq_refl _)
        rw [← hr_eq]
        exact hagr s.hi ((Dyad.valEq_congr_le (Dyad.valEq_refl _) ht_veq).mp hlo_t)
          ((Dyad.valEq_congr_le ht_veq (Dyad.valEq_refl _)).mp ht_hi)
      · unfold evalSegChain; rw [if_neg hteq]
        exact hagr t hlo_t ht_hi

/-- Constructive `SelfCapturingFixedGerm` extractor directly from `paIVTFindGerm`! -/
def paIVTConstructGerm (g : PAHomeo) (hwf : g.WF) (a b : Dyad)
    (h0a : Dyad.le Dyad.zero a) (hab : Dyad.lt a b)
    (hga : Dyad.le a (g.eval a)) (hgb : Dyad.le (g.eval b) b)
    (hstr : Dyad.lt a (g.eval a) ∨ Dyad.lt (g.eval b) b) :
    SelfCapturingFixedGerm g.eval :=
  let r := paIVTFindGerm g a b
  have hsp := findCrossingSegChain_spec g.segs Dyad.zero g.tailLo g.tailSlope g.tailOffset
    hwf a b h0a hab hga hgb hstr
  let hi : Dyad := match r.hi with | some h => h | none => b
  have hhi_eq : r.hi = some hi := by
    rcases hsp with ⟨h0, hh0, _⟩
    dsimp only [hi, r, paIVTFindGerm] at hh0 ⊢
    rw [hh0]
  have hrest :
      Dyad.le a r.lo ∧ Dyad.lt r.lo hi ∧ Dyad.le hi b ∧
      r.slope ≤ -1 ∧ Dyad.le r.lo (r.eval r.lo) ∧ Dyad.le (r.eval hi) hi ∧
      (∀ t : Dyad, Dyad.le r.lo t → Dyad.le t hi → g.eval t = r.eval t) := by
    rcases hsp with ⟨h0, hh0, h1, h2, h3, h4, h5, h6, _, _, h7⟩
    have heq : h0 = hi := by
      have : some h0 = some hi := hh0.symm.trans hhi_eq
      injection this
    subst heq
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  { lo := r.lo
    hi := hi
    slope := r.slope
    offset := r.offset
    hslope_neg := by have := hrest.2.2.2.1; omega
    hlo_le_hi := Dyad.le_of_lt hrest.2.1
    hmap_lo := hrest.2.2.2.2.1
    hmap_hi := hrest.2.2.2.2.2.1
    hagree := hrest.2.2.2.2.2.2 }

/-- **HEADLINE THEOREM 1 (`theorem_pa_ivt_interior_attracting_fixed_germ`)**
    (Unconditional Constructive Piecewise-Linear IVT & Attracting Fixed-Germ Theorem in Thompson's F;
     100% choice-free!):
    For EVERY continuous piecewise-dyadic-affine `g : PAHomeo` (`g.WF`) and ANY `0 ≤ a < b` with
    `g(a) > a` and `g(b) ≤ b`, there CONSTRUCTIVELY EXISTS a `SelfCapturingFixedGerm g.eval` (`fg`)
    and exact rational fixed point `p_* : RatQ` such that:
    1. `[fg.lo, fg.hi] ⊆ [a, b]` with `fg.lo < fg.hi`;
    2. **Strictly contracting slope**: `fg.slope ≤ -1` (i.e., `2^{fg.slope} ≤ 1/2`);
    3. **Exact rational attracting fixed point `p_* ∈ (fg.lo, fg.hi]`**:
       `fg.lo < p_* ≤ fg.hi` and `(RatQ.affEval fg.slope fg.offset p_*).valEq p_*`;
    4. **Forever capture & geometric convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`**
       for EVERY canonical `x ∈ [fg.lo, fg.hi]` and EVERY `n : Nat`! -/
theorem theorem_pa_ivt_interior_attracting_fixed_germ (g : PAHomeo) (hwf : g.WF)
    (a b : Dyad) (h0a : Dyad.le Dyad.zero a) (hab : Dyad.lt a b)
    (hga : Dyad.lt a (g.eval a)) (hgb : Dyad.le (g.eval b) b) :
    let fg := paIVTConstructGerm g hwf a b h0a hab (Dyad.le_of_lt hga) hgb (Or.inl hga)
    let pStar := fg.fixedPt
    Dyad.le a fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.le fg.hi b ∧
    fg.slope ≤ -1 ∧
    RatQ.lt (RatQ.ofDyad fg.lo) pStar ∧ RatQ.le pStar (RatQ.ofDyad fg.hi) ∧
    (RatQ.affEval fg.slope fg.offset pStar).valEq pStar ∧
    (∀ (x : Dyad) (n : Nat), x.IsCanon → Dyad.le fg.lo x → Dyad.le x fg.hi →
      Dyad.le fg.lo (iter g.eval n x) ∧ Dyad.le (iter g.eval n x) fg.hi ∧
      iter g.eval n x = (affRecPow fg.toPiece n).eval x ∧
      RatQ.le ((RatQ.ofDyad (iter g.eval n x)).sub pStar).abs
        (((RatQ.ofDyad x).sub pStar).abs.scalePow2 (-(n : Int)))) := by
  have hsp := findCrossingSegChain_spec g.segs Dyad.zero g.tailLo g.tailSlope g.tailOffset
    hwf a b h0a hab (Dyad.le_of_lt hga) hgb (Or.inl hga)
  rcases hsp with ⟨hi0, hhi0, ha_lo, hlo_hi, hhi_b, hsl, hmlo, hmhi, hlo_str, _, _⟩
  let fg := paIVTConstructGerm g hwf a b h0a hab (Dyad.le_of_lt hga) hgb (Or.inl hga)
  have hfg_hi : fg.hi = hi0 := by
    dsimp only [fg, paIVTConstructGerm, paIVTFindGerm]; rw [hhi0]
  have hlo_lt_ev : Dyad.lt fg.lo ((fg.lo.scalePow2 fg.slope).add fg.offset) := hlo_str hga
  have hbounds := fixedPtRatQ_bounds fg.hslope_neg fg.hmap_lo fg.hmap_hi
  refine ⟨ha_lo, by rw [hfg_hi]; exact hlo_hi, by rw [hfg_hi]; exact hhi_b, hsl,
    fixedPtRatQ_gt_lo fg.hslope_neg hlo_lt_ev, hbounds.2,
    fixedPtRatQ_is_fixed fg.slope fg.offset fg.hslope_neg, ?_⟩
  intro x n hx hlo hhi
  have hcap := fg.capture_forever x hx hlo hhi n
  have hgeo := fg.geometric_convergence x hx hlo hhi n
  exact ⟨hcap.1, hcap.2.1, hcap.2.2, hgeo.2⟩

/-- **Dual Downward PL-IVT (`theorem_pa_ivt_dual_downward_fixed_germ`)**:
    When `0 ≤ a < b`, `g(a) ≥ a`, and `g(b) < b`, constructively yields `fg : SelfCapturingFixedGerm g.eval`
    on `[lo, hi] ⊆ [a, b]` with `fg.slope ≤ -1`, `p_* ∈ [lo, hi]` (`p_* < b`), and geometric convergence! -/
theorem theorem_pa_ivt_dual_downward_fixed_germ (g : PAHomeo) (hwf : g.WF)
    (a b : Dyad) (h0a : Dyad.le Dyad.zero a) (hab : Dyad.lt a b)
    (hga : Dyad.le a (g.eval a)) (hgb : Dyad.lt (g.eval b) b) :
    let fg := paIVTConstructGerm g hwf a b h0a hab hga (Dyad.le_of_lt hgb) (Or.inr hgb)
    let pStar := fg.fixedPt
    Dyad.le a fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.le fg.hi b ∧
    fg.slope ≤ -1 ∧
    RatQ.le (RatQ.ofDyad fg.lo) pStar ∧ RatQ.lt pStar (RatQ.ofDyad b) ∧
    (RatQ.affEval fg.slope fg.offset pStar).valEq pStar := by
  have hsp := findCrossingSegChain_spec g.segs Dyad.zero g.tailLo g.tailSlope g.tailOffset
    hwf a b h0a hab hga (Dyad.le_of_lt hgb) (Or.inr hgb)
  rcases hsp with ⟨hi0, hhi0, ha_lo, hlo_hi, hhi_b, hsl, _, _, _, hhi_str, _⟩
  let fg := paIVTConstructGerm g hwf a b h0a hab hga (Dyad.le_of_lt hgb) (Or.inr hgb)
  have hfg_hi : fg.hi = hi0 := by
    dsimp only [fg, paIVTConstructGerm, paIVTFindGerm]; rw [hhi0]
  have hbounds := fixedPtRatQ_bounds fg.hslope_neg fg.hmap_lo fg.hmap_hi
  have hp_lt_b : RatQ.lt fg.fixedPt (RatQ.ofDyad b) := by
    rcases hhi_str hgb with hlt_b | hlt_ev
    · exact RatQ.lt_of_le_of_lt hbounds.2 ((RatQ.ofDyad_lt_iff ..).mpr (by rw [hfg_hi]; exact hlt_b))
    · have hp_lt_hi : RatQ.lt fg.fixedPt (RatQ.ofDyad fg.hi) :=
        fixedPtRatQ_lt_hi fg.hslope_neg (by rw [hfg_hi]; exact hlt_ev)
      exact RatQ.lt_of_lt_of_le hp_lt_hi ((RatQ.ofDyad_le_iff ..).mpr (by rw [hfg_hi]; exact hhi_b))
  exact ⟨ha_lo, by rw [hfg_hi]; exact hlo_hi, by rw [hfg_hi]; exact hhi_b, hsl,
    hbounds.1, hp_lt_b, fixedPtRatQ_is_fixed fg.slope fg.offset fg.hslope_neg⟩

-- -----------------------------------------------------------------------------
-- 1.2  CROSS-TRACK UNIFICATION WITH SPRINT 59D `(H1)` (`RightmostLeId`)
-- -----------------------------------------------------------------------------

/-- Exact `PAHomeo` counterpart of Sprint 59D's `RightmostLt g id r`:
    `g` fixes `[r, ∞)` pointwise (up to exact dyadic equality `valEq`) AND lies strictly below `id`
    on `(a, r)` for some `a < r`. -/
def RightmostLtId (g : PAHomeo) (r : Dyad) : Prop :=
  (∀ t : Dyad, Dyad.le r t → (g.eval t).valEq t) ∧
  ∃ a : Dyad, Dyad.lt a r ∧ ∀ t : Dyad, Dyad.lt a t → Dyad.lt t r → Dyad.lt (g.eval t) t

/-- Exact `PAHomeo` counterpart of Sprint 59D's Conjecture `(H1)` (`RightmostLe g id`). -/
def RightmostLeId (g : PAHomeo) : Prop :=
  (∀ t : Dyad, Dyad.le Dyad.zero t → (g.eval t).valEq t) ∨
  ∃ r : Dyad, Dyad.lt Dyad.zero r ∧ RightmostLtId g r

/-- **HEADLINE THEOREM 2 (`theorem_H1_and_expand_forces_interior_fixed_germ`)**
    (CROSS-TRACK UNIFICATION OF TRACK 59D `(H1)` AND TRACK 59B `FixedGermCapture`, 100% choice-free!):
    For EVERY continuous piecewise-dyadic-affine `g : PAHomeo` (`g.WF`),
    IF `g` obeys Conjecture `(H1)` (`RightmostLeId g`) AND has ANY expanding point `x0 > 0` (`g(x0) > x0`),
    THEN there CONSTRUCTIVELY EXISTS a **strictly interior** `SelfCapturingFixedGerm g.eval` (`fg`)
    with exact rational fixed point `p_* = fg.fixedPt` satisfying:
    - `0 < x0 ≤ fg.lo < p_* ≤ fg.hi < r` (strictly interior, NEVER `0` and NEVER `r`!),
    - `fg.slope ≤ -1` (contraction factor `≤ 1/2`),
    - Exact forever capture and geometric convergence `|g^n(x) - p_*| ≤ 2^{-n} * |x - p_*|`! -/
theorem theorem_H1_and_expand_forces_interior_fixed_germ (g : PAHomeo) (hwf : g.WF)
    (hH1 : RightmostLeId g)
    (x0 : Dyad) (hx0_pos : Dyad.lt Dyad.zero x0) (hexp : Dyad.lt x0 (g.eval x0)) :
    ∃ (r : Dyad) (fg : SelfCapturingFixedGerm g.eval),
      RightmostLtId g r ∧
      Dyad.le x0 fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.lt fg.hi r ∧
      fg.slope ≤ -1 ∧
      RatQ.lt (RatQ.ofDyad Dyad.zero) fg.fixedPt ∧
      RatQ.lt (RatQ.ofDyad fg.lo) fg.fixedPt ∧
      RatQ.le fg.fixedPt (RatQ.ofDyad fg.hi) ∧
      RatQ.lt fg.fixedPt (RatQ.ofDyad r) ∧
      (RatQ.affEval fg.slope fg.offset fg.fixedPt).valEq fg.fixedPt ∧
      (∀ (x : Dyad) (n : Nat), x.IsCanon → Dyad.le fg.lo x → Dyad.le x fg.hi →
        Dyad.le fg.lo (iter g.eval n x) ∧ Dyad.le (iter g.eval n x) fg.hi ∧
        iter g.eval n x = (affRecPow fg.toPiece n).eval x ∧
        RatQ.le ((RatQ.ofDyad (iter g.eval n x)).sub fg.fixedPt).abs
          (((RatQ.ofDyad x).sub fg.fixedPt).abs.scalePow2 (-(n : Int)))) := by
  rcases hH1 with hid | ⟨r, hr_pos, hr_lt⟩
  · exfalso
    have heq := hid x0 (Dyad.le_of_lt hx0_pos)
    exact Dyad.lt_irrefl x0 ((Dyad.valEq_congr_lt (Dyad.valEq_refl x0) heq).mp hexp)
  · rcases hr_lt with ⟨hfix, a, har, hbelow⟩
    have hx0_lt_r : Dyad.lt x0 r := by
      by_cases hle : Dyad.le r x0
      · exfalso
        exact Dyad.lt_irrefl x0 ((Dyad.valEq_congr_lt (Dyad.valEq_refl x0) (hfix x0 hle)).mp hexp)
      · exact Dyad.lt_of_not_le hle
    let m := dyadMax x0 a
    have hm_lt_r : Dyad.lt m r := dyadMax_lt hx0_lt_r har
    let b' := Dyad.mid m r
    have hmid := Dyad.lt_mid_lt hm_lt_r
    have hx0_lt_b' : Dyad.lt x0 b' := Dyad.lt_of_le_of_lt (dyadMax_left_le x0 a) hmid.1
    have ha_lt_b' : Dyad.lt a b' := Dyad.lt_of_le_of_lt (dyadMax_right_le x0 a) hmid.1
    have hb'_lt_r : Dyad.lt b' r := hmid.2
    have hgb' : Dyad.lt (g.eval b') b' := hbelow b' ha_lt_b' hb'_lt_r
    have hivt := theorem_pa_ivt_interior_attracting_fixed_germ g hwf x0 b'
      (Dyad.le_of_lt hx0_pos) hx0_lt_b' hexp (Dyad.le_of_lt hgb')
    let fg := paIVTConstructGerm g hwf x0 b' (Dyad.le_of_lt hx0_pos) hx0_lt_b'
      (Dyad.le_of_lt hexp) (Dyad.le_of_lt hgb') (Or.inl hexp)
    refine ⟨r, fg, ⟨hfix, a, har, hbelow⟩, hivt.1, hivt.2.1, Dyad.lt_of_le_of_lt hivt.2.2.1 hb'_lt_r,
      hivt.2.2.2.1, ?_, hivt.2.2.2.2.1, hivt.2.2.2.2.2.1, ?_, hivt.2.2.2.2.2.2.1, hivt.2.2.2.2.2.2.2⟩
    · exact RatQ.lt_trans ((RatQ.ofDyad_lt_iff ..).mpr (Dyad.lt_of_lt_of_le hx0_pos hivt.1)) hivt.2.2.2.2.1
    · exact RatQ.lt_of_le_of_lt hivt.2.2.2.2.2.1 ((RatQ.ofDyad_lt_iff ..).mpr (Dyad.lt_of_le_of_lt hivt.2.2.1 hb'_lt_r))

/-- **Origin-Expansion Corollary (`theorem_H1_and_a0_pos_forces_interior_fixed_germ`)**:
    Whenever `g : PAHomeo` (`g.WF`) satisfies `g(0) = 0`, origin slope `a_0 ≥ 1` (`2^{a_0} ≥ 2`),
    AND Conjecture `(H1)` (`RightmostLeId g`), `g` AUTOMATICALLY has an expanding point `x0 > 0`
    and therefore MUST possess a strictly interior contracting `SelfCapturingFixedGerm` (`0 < p_* < r`)! -/
theorem theorem_H1_and_a0_pos_forces_interior_fixed_germ (g : PAHomeo) (hwf : g.WF)
    (hH1 : RightmostLeId g)
    (s0 : PASeg) (rest : List PASeg) (hsegs : g.segs = s0 :: rest)
    (h0_fix : s0.offset.valEq Dyad.zero) (ha0 : 1 ≤ s0.slope) :
    ∃ (r : Dyad) (fg : SelfCapturingFixedGerm g.eval),
      RightmostLtId g r ∧
      Dyad.lt Dyad.zero fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.lt fg.hi r ∧
      fg.slope ≤ -1 ∧
      RatQ.lt (RatQ.ofDyad Dyad.zero) fg.fixedPt ∧
      RatQ.lt fg.fixedPt (RatQ.ofDyad r) ∧
      (RatQ.affEval fg.slope fg.offset fg.fixedPt).valEq fg.fixedPt := by
  have hwf' := hwf
  unfold PAHomeo.WF at hwf'
  rw [hsegs] at hwf'
  rcases hwf' with ⟨hs0_lo, hs0_lt, _, _⟩
  have hhi_pos : Dyad.lt Dyad.zero s0.hi := by rw [← hs0_lo]; exact hs0_lt
  have hev_hi : g.eval s0.hi = s0.eval s0.hi := by
    unfold PAHomeo.eval; rw [hsegs]; unfold evalSegChain
    have hle : s0.hi.leBool s0.hi = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_refl _)
    simp only [hle, ite_true]
  have hexp : Dyad.lt s0.hi (g.eval s0.hi) := by
    rw [hev_hi]; unfold PASeg.eval
    obtain ⟨e, he⟩ : ∃ e : Nat, s0.slope = (e : Int) := ⟨s0.slope.toNat, by omega⟩
    have he1 : 1 ≤ e := by omega
    have hsc : (s0.hi.scalePow2 s0.slope).valEq ⟨s0.hi.num * pow2Int e, s0.hi.exp⟩ := by
      rw [he]; exact Dyad.scalePow2_valEq_pos s0.hi e
    have hadd := Dyad.add_valEq_congr hsc h0_fix
    have hadd0 := Dyad.valEq_trans hadd (Dyad.add_valEq_raw ⟨s0.hi.num * pow2Int e, s0.hi.exp⟩ Dyad.zero)
    refine (Dyad.valEq_congr_lt (Dyad.valEq_refl s0.hi) hadd0).mpr ?_
    unfold Dyad.lt at hhi_pos ⊢; unfold Dyad.zero at hhi_pos ⊢; dsimp only at hhi_pos ⊢
    rw [pow2Int_zero, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]
    rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hhi_pos
    have h2e : 2 ≤ pow2Int e := by
      unfold pow2Int
      have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he1
      omega
    have hmul : s0.hi.num * 1 < s0.hi.num * pow2Int e := Int.mul_lt_mul_of_pos_left (by omega) hhi_pos
    rw [Int.mul_one] at hmul
    exact Int.mul_lt_mul_of_pos_right hmul (pow2Int_pos s0.hi.exp)
  rcases theorem_H1_and_expand_forces_interior_fixed_germ g hwf hH1 s0.hi hhi_pos hexp with
    ⟨r, fg, hrl, hle_lo, hlo_hi, hhi_r, hsl, hp_pos, _, _, hp_r, hp_fix, _⟩
  exact ⟨r, fg, hrl, Dyad.lt_of_lt_of_le hhi_pos hle_lo, hlo_hi, hhi_r, hsl, hp_pos, hp_r, hp_fix⟩

/-- **Commutator-Bump Corollary (`theorem_commutator_bump_forces_interior_fixed_germ`)**:
    For ANY commutator `g : PAHomeo` (`g.WF`, `tailSlope = 0`, `tailOffset = 0` — i.e., `a_∞ = 0`
    identity tail on `[tailLo, ∞)`, including `Cpl_H7jK1_n{k}e1` & `Cpl_3way` with `a_0 = 0`!),
    EVERY point `x0 > 0` with `g(x0) > x0` forces an interior contracting `SelfCapturingFixedGerm`
    on `[lo, hi] ⊆ [x0, tailLo]` with `slope ≤ -1`, `p_* ∈ (lo, hi]`, and geometric convergence `≤ 2^{-n}`! -/
theorem theorem_commutator_bump_forces_interior_fixed_germ (g : PAHomeo) (hwf : g.WF)
    (htSlope : g.tailSlope = 0) (htOff : g.tailOffset = Dyad.zero)
    (x0 : Dyad) (hx0_pos : Dyad.lt Dyad.zero x0) (hexp : Dyad.lt x0 (g.eval x0)) :
    ∃ fg : SelfCapturingFixedGerm g.eval,
      Dyad.le x0 fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.le fg.hi g.tailLo ∧
      fg.slope ≤ -1 ∧
      RatQ.lt (RatQ.ofDyad Dyad.zero) fg.fixedPt ∧
      RatQ.lt (RatQ.ofDyad fg.lo) fg.fixedPt ∧
      RatQ.le fg.fixedPt (RatQ.ofDyad fg.hi) ∧
      (RatQ.affEval fg.slope fg.offset fg.fixedPt).valEq fg.fixedPt := by
  have hfix_tail : ∀ t : Dyad, Dyad.le g.tailLo t → (g.eval t).valEq t := by
    intro t ht
    unfold PAHomeo.eval
    rw [evalSegChain_tail hwf ht, htSlope, htOff]
    have h1 := Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos t 0) (Dyad.valEq_refl Dyad.zero)
    have h2 := Dyad.add_valEq_raw ⟨t.num * pow2Int 0, t.exp⟩ Dyad.zero
    refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 ?_)
    unfold Dyad.valEq Dyad.zero; dsimp only
    rw [pow2Int_zero, Int.mul_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]
  have hx0_lt_tail : Dyad.lt x0 g.tailLo := by
    by_cases hle : Dyad.le g.tailLo x0
    · exfalso
      have h1 := (Dyad.valEq_congr_lt (Dyad.valEq_refl x0) (hfix_tail x0 hle)).mp hexp
      exact Dyad.lt_irrefl x0 h1
    · exact Dyad.lt_of_not_le hle
  have hgtail : Dyad.le (g.eval g.tailLo) g.tailLo :=
    (Dyad.valEq_congr_le (hfix_tail g.tailLo (Dyad.le_refl _)) (Dyad.valEq_refl _)).mpr (Dyad.le_refl _)
  have hivt := theorem_pa_ivt_interior_attracting_fixed_germ g hwf x0 g.tailLo
    (Dyad.le_of_lt hx0_pos) hx0_lt_tail hexp hgtail
  let fg := paIVTConstructGerm g hwf x0 g.tailLo (Dyad.le_of_lt hx0_pos) hx0_lt_tail
    (Dyad.le_of_lt hexp) hgtail (Or.inl hexp)
  exact ⟨fg, hivt.1, hivt.2.1, hivt.2.2.1, hivt.2.2.2.1,
    RatQ.lt_trans ((RatQ.ofDyad_lt_iff ..).mpr (Dyad.lt_of_lt_of_le hx0_pos hivt.1)) hivt.2.2.2.2.1,
    hivt.2.2.2.2.1, hivt.2.2.2.2.2.1, hivt.2.2.2.2.2.2.1⟩

end ConstructivePLIVT


-- =============================================================================
-- PART 2: PL-IVT Powered `RangeTable_DAG + FixedGermJump` `DetPolyRAM`
--         (`theorem_bounded_crossing_H1_compdag_detPolyRAM`)
-- =============================================================================

section PLIVTDetPolyRAM

abbrev IntervalNodeCache := List AffPieceRec

def irtLookup (tbl : IntervalNodeCache) (x : Dyad) : Option AffPieceRec :=
  match tbl with
  | [] => none
  | r :: rest => if r.containsBool x then some r else irtLookup rest x

def irtLookupSteps (tbl : IntervalNodeCache) (x : Dyad) : Nat :=
  match tbl with
  | [] => 1
  | r :: rest => if r.containsBool x then 1 else 1 + irtLookupSteps rest x

theorem irtLookup_some_of_exists (L : List AffPieceRec) (x : Dyad)
    (h : ∃ r ∈ L, r.contains x) :
    ∃ r, irtLookup L x = some r ∧ r ∈ L ∧ r.contains x := by
  induction L with
  | nil => rcases h with ⟨_, hm, _⟩; cases hm
  | cons hd tl ih =>
    unfold irtLookup
    by_cases hc : hd.containsBool x = true
    · simp only [hc, ite_true]
      exact ⟨hd, rfl, List.mem_cons_self .., (AffPieceRec.containsBool_eq_true hd x).mp hc⟩
    · rw [if_neg hc]
      have htl : ∃ r ∈ tl, r.contains x := by
        rcases h with ⟨r, hrm, hrc⟩
        cases List.mem_cons.mp hrm with
        | inl heq => subst heq; exact False.elim (hc ((AffPieceRec.containsBool_eq_true r x).mpr hrc))
        | inr hrest => exact ⟨r, hrest, hrc⟩
      rcases ih htl with ⟨r, hl, hrm, hrc⟩
      exact ⟨r, hl, List.mem_cons_of_mem hd hrm, hrc⟩

theorem irtLookupSteps_le_length_succ (tbl : List AffPieceRec) (x : Dyad) :
    irtLookupSteps tbl x ≤ tbl.length + 1 := by
  induction tbl with
  | nil => exact Nat.le_refl 1
  | cons hd tl ih =>
    unfold irtLookupSteps
    by_cases hc : hd.containsBool x = true
    · simp only [hc, ite_true, List.length_cons]; omega
    · rw [if_neg hc]; simp only [List.length_cons]; omega

structure HasBoundedBumpsBeforeFixedGerm (g : Dyad → Dyad) (Dom : Dyad → Prop) (B : Nat) where
  prePieces : List AffPieceRec
  hlen_le : prePieces.length ≤ B
  hpre_sound : ∀ r ∈ prePieces, ∀ t : Dyad, r.contains t → g t = r.eval t
  fg : SelfCapturingFixedGerm g
  hcapture : ∀ x : Dyad, x.IsCanon → Dom x →
    ∃ t : Nat, t ≤ B ∧
      (∀ m : Nat, m < t → ∃ r ∈ prePieces, r.contains (iter g m x)) ∧
      Dyad.le fg.lo (iter g t x) ∧ Dyad.le (iter g t x) fg.hi

structure FGIterNodeSpec (B : Nat) where
  g : Dyad → Dyad
  Dom : Dyad → Prop
  cert : HasBoundedBumpsBeforeFixedGerm g Dom B
  iterCount : Nat

structure FGNodeCache where
  preTbl : List AffPieceRec
  germCached : Bool
  jumpCached : Option AffPieceRec
  deriving DecidableEq, Repr

def FGNodeCache.empty : FGNodeCache := ⟨[], false, none⟩

def FGNodeCache.width (c : FGNodeCache) : Nat :=
  c.preTbl.length + (if c.germCached then 1 else 0) + (if c.jumpCached.isSome then 1 else 0)

def FGNodeCache.insertUnique (c : FGNodeCache) (r : AffPieceRec) : FGNodeCache :=
  if r ∈ c.preTbl then c else { c with preTbl := r :: c.preTbl }

def evalFGIterFuel {B : Nat} (spec : FGIterNodeSpec B) :
    Nat → FGNodeCache → Dyad → Nat → Dyad × FGNodeCache × Nat
  | _, C, x, 0 => (x, C, 1)
  | 0, C, x, _ => (x, C, 1)
  | fuel + 1, C, x, rem =>
    if spec.cert.fg.toPiece.containsBool x then
      let jRec := affRecPow spec.cert.fg.toPiece rem
      let C' : FGNodeCache := { C with germCached := true, jumpCached := some jRec }
      (jRec.eval x, C', 1)
    else
      let lOps := irtLookupSteps C.preTbl x
      match irtLookup C.preTbl x with
      | some r =>
        let (y, C', ops) := evalFGIterFuel spec fuel C (r.eval x) (rem - 1)
        (y, C', lOps + ops)
      | none =>
        let mOps := irtLookupSteps spec.cert.prePieces x
        match irtLookup spec.cert.prePieces x with
        | some r =>
          let C1 := C.insertUnique r
          let (y, C2, ops) := evalFGIterFuel spec fuel C1 (r.eval x) (rem - 1)
          (y, C2, lOps + mOps + ops)
        | none => (x, C, lOps + mOps)

theorem evalFGIterFuel_sound_width_poly {B : Nat} (spec : FGIterNodeSpec B) :
    ∀ (t : Nat) (fuel : Nat) (C : FGNodeCache) (x : Dyad) (rem : Nat),
      t ≤ fuel →
      x.IsCanon →
      IsNodup C.preTbl →
      (∀ r ∈ C.preTbl, r ∈ spec.cert.prePieces) →
      (∀ m : Nat, m < t → ∃ r ∈ spec.cert.prePieces, r.contains (iter spec.g m x)) →
      Dyad.le spec.cert.fg.lo (iter spec.g t x) →
      Dyad.le (iter spec.g t x) spec.cert.fg.hi →
      let res := evalFGIterFuel spec (fuel + 1) C x rem
      res.1 = iter spec.g rem x ∧
      IsNodup res.2.1.preTbl ∧
      (∀ r ∈ res.2.1.preTbl, r ∈ spec.cert.prePieces) ∧
      res.2.1.width ≤ B + 2 ∧
      res.2.2 ≤ (t + 1) * (2 * B + 2) + 1 := by
  intro t
  induction t with
  | zero =>
    intro fuel C x rem _ hx hnd hsub _ hlo hhi
    cases rem with
    | zero =>
      unfold evalFGIterFuel; dsimp only [iter]
      have hw : C.width ≤ B + 2 := by
        unfold FGNodeCache.width
        have hlen := nodup_length_le_of_subset hnd hsub
        have hb := spec.cert.hlen_le
        cases C.germCached <;> cases C.jumpCached <;> simp <;> omega
      exact ⟨rfl, hnd, hsub, hw, by omega⟩
    | succ rem' =>
      unfold evalFGIterFuel
      have hct : spec.cert.fg.toPiece.containsBool x = true :=
        (AffPieceRec.containsBool_eq_true _ x).mpr ⟨hlo, hhi⟩
      simp only [hct, ite_true]
      have hcap := spec.cert.fg.capture_forever x hx hlo hhi (rem' + 1)
      have hw : (FGNodeCache.mk C.preTbl true (some (affRecPow spec.cert.fg.toPiece (rem' + 1)))).width ≤ B + 2 := by
        unfold FGNodeCache.width; simp only [ite_true, Option.isSome_some]
        have hlen := nodup_length_le_of_subset hnd hsub
        have hb := spec.cert.hlen_le; omega
      exact ⟨hcap.2.2.symm, hnd, hsub, hw, by omega⟩
  | succ t ih =>
    intro fuel C x rem htfuel hx hnd hsub hpre hlo hhi
    cases rem with
    | zero =>
      unfold evalFGIterFuel; dsimp only [iter]
      have hw : C.width ≤ B + 2 := by
        unfold FGNodeCache.width
        have hlen := nodup_length_le_of_subset hnd hsub
        have hb := spec.cert.hlen_le
        cases C.germCached <;> cases C.jumpCached <;> simp <;> omega
      exact ⟨rfl, hnd, hsub, hw, by omega⟩
    | succ rem' =>
      simp only [evalFGIterFuel]
      by_cases hct : spec.cert.fg.toPiece.containsBool x = true
      · simp only [hct, ite_true]
        have hctP := (AffPieceRec.containsBool_eq_true _ x).mp hct
        have hcap := spec.cert.fg.capture_forever x hx hctP.1 hctP.2 (rem' + 1)
        have hw : (FGNodeCache.mk C.preTbl true (some (affRecPow spec.cert.fg.toPiece (rem' + 1)))).width ≤ B + 2 := by
          unfold FGNodeCache.width; simp only [ite_true, Option.isSome_some]
          have hlen := nodup_length_le_of_subset hnd hsub
          have hb := spec.cert.hlen_le; omega
        exact ⟨hcap.2.2.symm, hnd, hsub, hw, by omega⟩
      · rw [if_neg hct]
        have hClen : C.preTbl.length ≤ B := Nat.le_trans (nodup_length_le_of_subset hnd hsub) spec.cert.hlen_le
        have hlOps : irtLookupSteps C.preTbl x ≤ B + 1 :=
          Nat.le_trans (irtLookupSteps_le_length_succ C.preTbl x) (by omega)
        have hmOps : irtLookupSteps spec.cert.prePieces x ≤ B + 1 :=
          Nat.le_trans (irtLookupSteps_le_length_succ spec.cert.prePieces x) (by have := spec.cert.hlen_le; omega)
        cases fuel with
        | zero => exact False.elim (by omega)
        | succ fuel' =>
          have hshift_pre : ∀ m : Nat, m < t → ∃ r ∈ spec.cert.prePieces, r.contains (iter spec.g m (spec.g x)) := by
            intro m hm; rw [← iter_succ_comm]; exact hpre (m + 1) (by omega)
          have hshift_lo : Dyad.le spec.cert.fg.lo (iter spec.g t (spec.g x)) := by
            rw [← iter_succ_comm]; exact hlo
          have hshift_hi : Dyad.le (iter spec.g t (spec.g x)) spec.cert.fg.hi := by
            rw [← iter_succ_comm]; exact hhi
          have hrem_sub : rem' + 1 - 1 = rem' := by omega
          cases hlu : irtLookup C.preTbl x with
          | some r =>
            dsimp only
            have hr_in : r ∈ C.preTbl ∧ r.contains x := by
              have hlem : ∀ (L : List AffPieceRec), irtLookup L x = some r → r ∈ L ∧ r.contains x := by
                intro L; induction L with
                | nil => intro h; cases h
                | cons hd tl iht =>
                  unfold irtLookup; by_cases hc : hd.containsBool x = true
                  · simp only [hc, ite_true]; intro heq; injection heq with hr; subst hr
                    exact ⟨List.mem_cons_self .., (AffPieceRec.containsBool_eq_true _ _).mp hc⟩
                  · rw [if_neg hc]; intro h; rcases iht h with ⟨hm, hct'⟩
                    exact ⟨List.mem_cons_of_mem hd hm, hct'⟩
              exact hlem C.preTbl hlu
            have hgx : r.eval x = spec.g x := (spec.cert.hpre_sound r (hsub r hr_in.1) x hr_in.2).symm
            have hgx_canon : (spec.g x).IsCanon := by rw [← hgx]; unfold AffPieceRec.eval; exact Dyad.add_isCanon ..
            rw [hgx, hrem_sub]
            have hrec := ih fuel' C (spec.g x) rem' (by omega) hgx_canon hnd hsub hshift_pre hshift_lo hshift_hi
            rcases hrec with ⟨hv, hnd', hsub', hw', hops'⟩
            refine ⟨?_, hnd', hsub', hw', ?_⟩
            · rw [hv, ← iter_succ_comm]
            · have hsum := Nat.add_le_add hlOps hops'
              rw [Nat.succ_mul (t + 1)]
              exact Nat.le_trans hsum (by omega)
          | none =>
            dsimp only
            rcases irtLookup_some_of_exists spec.cert.prePieces x (hpre 0 (Nat.zero_lt_succ t)) with ⟨r, hlr, hrm, hrc⟩
            rw [hlr]; dsimp only
            have hgx : r.eval x = spec.g x := (spec.cert.hpre_sound r hrm x hrc).symm
            have hgx_canon : (spec.g x).IsCanon := by rw [← hgx]; unfold AffPieceRec.eval; exact Dyad.add_isCanon ..
            have hnd1 : IsNodup (C.insertUnique r).preTbl := by
              unfold FGNodeCache.insertUnique
              by_cases hm : r ∈ C.preTbl
              · simp only [hm, ite_true]; exact hnd
              · simp only [hm, ite_false]; exact ⟨hm, hnd⟩
            have hsub1 : ∀ r' ∈ (C.insertUnique r).preTbl, r' ∈ spec.cert.prePieces := by
              intro r' hr'
              unfold FGNodeCache.insertUnique at hr'
              by_cases hm : r ∈ C.preTbl
              · simp only [hm, ite_true] at hr'; exact hsub r' hr'
              · simp only [hm, ite_false] at hr'
                cases List.mem_cons.mp hr' with
                | inl heq => subst heq; exact hrm
                | inr hrest => exact hsub r' hrest
            rw [hgx, hrem_sub]
            have hrec := ih fuel' (C.insertUnique r) (spec.g x) rem' (by omega) hgx_canon hnd1 hsub1 hshift_pre hshift_lo hshift_hi
            rcases hrec with ⟨hv, hnd', hsub', hw', hops'⟩
            refine ⟨?_, hnd', hsub', hw', ?_⟩
            · rw [hv, ← iter_succ_comm]
            · have hsum := Nat.add_le_add (Nat.add_le_add hlOps hmOps) hops'
              rw [Nat.succ_mul (t + 1)]
              exact Nat.le_trans hsum (by omega)

abbrev FGTraceCache := List FGNodeCache

def fgCacheGet (cs : FGTraceCache) (idx : Nat) : FGNodeCache :=
  match cs[idx]? with
  | some c => c
  | none => FGNodeCache.empty

def fgCacheSet : FGTraceCache → Nat → FGNodeCache → FGTraceCache
  | [], _, _ => []
  | _ :: rest, 0, c => c :: rest
  | hd :: rest, n + 1, c => hd :: fgCacheSet rest n c

theorem fgCacheSet_length (cs : FGTraceCache) (idx : Nat) (c : FGNodeCache) :
    (fgCacheSet cs idx c).length = cs.length := by
  induction cs generalizing idx with
  | nil => rfl
  | cons _ _ ih => cases idx with | zero => rfl | succ idx' => simp [fgCacheSet, ih]

theorem fgCacheSet_getElem_self (cs : FGTraceCache) (idx : Nat) (c : FGNodeCache) (h : idx < cs.length) :
    (fgCacheSet cs idx c)[idx]'(by rw [fgCacheSet_length]; exact h) = c := by
  induction cs generalizing idx with
  | nil => simp at h
  | cons _ _ ih => cases idx with | zero => rfl | succ idx' => exact ih idx' (by simp at h; omega)

theorem fgCacheSet_getElem_ne (cs : FGTraceCache) (idx j : Nat) (c : FGNodeCache)
    (hj : j < cs.length) (hne : j ≠ idx) :
    (fgCacheSet cs idx c)[j]'(by rw [fgCacheSet_length]; exact hj) = cs[j]'hj := by
  induction cs generalizing idx j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases idx with
    | zero => cases j with | zero => exact False.elim (hne rfl) | succ _ => rfl
    | succ idx' => cases j with | zero => rfl | succ j' => exact ih idx' j' (by simp at hj; omega) (by omega)

def fgTraceMaxWidth : FGTraceCache → Nat
  | [] => 0
  | c :: rest => max c.width (fgTraceMaxWidth rest)

theorem fgTraceMaxWidth_le_of_all {cs : FGTraceCache} {W : Nat}
    (hall : ∀ i (hi : i < cs.length), (cs[i]'hi).width ≤ W) :
    fgTraceMaxWidth cs ≤ W := by
  induction cs with
  | nil => exact Nat.zero_le W
  | cons hd tl ih =>
    unfold fgTraceMaxWidth
    have h0 : hd.width ≤ W := hall 0 (Nat.zero_lt_succ _)
    have ht := ih (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
    omega

def runFGCompDAGTrace {B : Nat} (nodes : List (FGIterNodeSpec B))
    (cs : FGTraceCache) : List (Nat × Dyad) → List Dyad × FGTraceCache × Nat
  | [] => ([], cs, 0)
  | (idx, x) :: qs =>
    match nodes[idx]? with
    | none =>
      let (ys, cs', ops) := runFGCompDAGTrace nodes cs qs
      (x :: ys, cs', ops + 1)
    | some spec =>
      let c := fgCacheGet cs idx
      let (y, c', qOps) := evalFGIterFuel spec (B + 1) c x spec.iterCount
      let cs1 := fgCacheSet cs idx c'
      let (ys, cs2, restOps) := runFGCompDAGTrace nodes cs1 qs
      (y :: ys, cs2, qOps + restOps)

def semFGCompDAGTrace {B : Nat} (nodes : List (FGIterNodeSpec B)) : List (Nat × Dyad) → List Dyad
  | [] => []
  | (idx, x) :: qs =>
    match nodes[idx]? with
    | none => x :: semFGCompDAGTrace nodes qs
    | some spec => iter spec.g spec.iterCount x :: semFGCompDAGTrace nodes qs

theorem theorem_bounded_bump_compdag_detPolyRAM {B : Nat}
    (nodes : List (FGIterNodeSpec B)) (queries : List (Nat × Dyad))
    (hvalid : ∀ q ∈ queries,
      match nodes[q.1]? with
      | none => True
      | some spec => q.2.IsCanon ∧ spec.Dom q.2) :
    let initCache := List.replicate nodes.length FGNodeCache.empty
    let res := runFGCompDAGTrace nodes initCache queries
    res.1 = semFGCompDAGTrace nodes queries ∧
    fgTraceMaxWidth res.2.1 ≤ B + 2 ∧
    res.2.2 ≤ queries.length * ((B + 1) * (2 * B + 2) + 1) := by
  have hgen : ∀ (qs : List (Nat × Dyad)) (cs : FGTraceCache),
      cs.length = nodes.length →
      (∀ i (hi : i < nodes.length) (hci : i < cs.length),
        IsNodup (cs[i]'hci).preTbl ∧
        (∀ r ∈ (cs[i]'hci).preTbl, r ∈ (nodes[i]'hi).cert.prePieces) ∧
        (cs[i]'hci).width ≤ B + 2) →
      (∀ q ∈ qs, match nodes[q.1]? with | none => True | some spec => q.2.IsCanon ∧ spec.Dom q.2) →
      let res := runFGCompDAGTrace nodes cs qs
      res.1 = semFGCompDAGTrace nodes qs ∧
      res.2.1.length = nodes.length ∧
      (∀ i (hi : i < nodes.length) (hci : i < res.2.1.length), (res.2.1[i]'hci).width ≤ B + 2) ∧
      res.2.2 ≤ qs.length * ((B + 1) * (2 * B + 2) + 1) := by
    intro qs
    induction qs with
    | nil =>
      intro cs hlen hinv _
      refine ⟨rfl, hlen, fun i hi hci => (hinv i hi hci).2.2, Nat.zero_le _⟩
    | cons q rest ih =>
      intro cs hlen hinv hq
      rcases q with ⟨idx, x⟩
      have hq0 := hq (idx, x) (List.mem_cons_self ..)
      have hqr : ∀ q' ∈ rest, match nodes[q'.1]? with | none => True | some spec => q'.2.IsCanon ∧ spec.Dom q'.2 :=
        fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')
      unfold runFGCompDAGTrace semFGCompDAGTrace
      by_cases hidx : idx < nodes.length
      · rw [List.getElem?_eq_getElem hidx] at hq0 ⊢
        dsimp only at hq0 ⊢
        rcases hq0 with ⟨hxC, hxDom⟩
        let spec := nodes[idx]'hidx
        have hics : idx < cs.length := by omega
        have hget : fgCacheGet cs idx = cs[idx]'hics := by
          unfold fgCacheGet; rw [List.getElem?_eq_getElem hics]
        rw [hget]
        rcases hinv idx hidx hics with ⟨hnd_i, hsub_i, _⟩
        rcases spec.cert.hcapture x hxC hxDom with ⟨t, htB, hpre, hlo, hhi⟩
        have hev := evalFGIterFuel_sound_width_poly spec t B (cs[idx]'hics) x spec.iterCount
          htB hxC hnd_i hsub_i hpre hlo hhi
        generalize hres1 : evalFGIterFuel spec (B + 1) (cs[idx]'hics) x spec.iterCount = r1 at hev ⊢
        rcases hev with ⟨hval1, hnd1, hsub1, hw1, hops1⟩
        have hlen1 : (fgCacheSet cs idx r1.2.1).length = nodes.length := by
          rw [fgCacheSet_length]; exact hlen
        have hinv1 : ∀ i (hi : i < nodes.length) (hci : i < (fgCacheSet cs idx r1.2.1).length),
            IsNodup ((fgCacheSet cs idx r1.2.1)[i]'hci).preTbl ∧
            (∀ r ∈ ((fgCacheSet cs idx r1.2.1)[i]'hci).preTbl, r ∈ (nodes[i]'hi).cert.prePieces) ∧
            ((fgCacheSet cs idx r1.2.1)[i]'hci).width ≤ B + 2 := by
          intro i hi hci
          by_cases hieq : i = idx
          · subst hieq
            rw [fgCacheSet_getElem_self cs i r1.2.1 hics]
            exact ⟨hnd1, hsub1, hw1⟩
          · rw [fgCacheSet_getElem_ne cs idx i r1.2.1 (by omega) hieq]
            exact hinv i hi (by omega)
        have hrec := ih (fgCacheSet cs idx r1.2.1) hlen1 hinv1 hqr
        rcases hrec with ⟨hrest_v, hrest_len, hrest_w, hrest_ops⟩
        refine ⟨?_, hrest_len, hrest_w, ?_⟩
        · dsimp only; rw [hval1, hrest_v]
        · dsimp only [List.length_cons] at hrest_ops ⊢
          have ht_le : (t + 1) * (2 * B + 2) + 1 ≤ (B + 1) * (2 * B + 2) + 1 := by
            have := Nat.mul_le_mul_right (2 * B + 2) (show t + 1 ≤ B + 1 by omega); omega
          have h1 : r1.2.2 ≤ (B + 1) * (2 * B + 2) + 1 := Nat.le_trans hops1 ht_le
          rw [Nat.succ_mul, Nat.add_comm (rest.length * ((B + 1) * (2 * B + 2) + 1))]
          exact Nat.add_le_add h1 hrest_ops
      · rw [List.getElem?_eq_none (by omega)]
        dsimp only
        have hrec := ih cs hlen hinv hqr
        rcases hrec with ⟨hrest_v, hrest_len, hrest_w, hrest_ops⟩
        refine ⟨by rw [hrest_v], hrest_len, hrest_w, ?_⟩
        dsimp only [List.length_cons] at hrest_ops ⊢
        rw [Nat.succ_mul]
        exact Nat.add_le_add hrest_ops (Nat.succ_le_succ (Nat.zero_le _))
  have hmain := hgen queries (List.replicate nodes.length FGNodeCache.empty)
    (List.length_replicate)
    (fun i _hi hci => by
      have heq : (List.replicate nodes.length FGNodeCache.empty)[i]'hci = FGNodeCache.empty := by simp
      rw [heq]
      refine ⟨trivial, ?_, ?_⟩
      · intro _ h; cases h
      · unfold FGNodeCache.empty FGNodeCache.width
        simp only [List.length_nil, Bool.false_eq_true, ite_false, Option.isSome_none]; omega)
    hvalid
  rcases hmain with ⟨hv, hlen, hw, hops⟩
  refine ⟨hv, ?_, hops⟩
  refine fgTraceMaxWidth_le_of_all (fun i hi => hw i (by omega) hi)

/-- **PL-IVT Powered `(H1)` Iterated `CompDAG` Node Specification**:
    Caller supplies ONLY a continuous `PAHomeo` `g` obeying `(H1)` (`RightmostLtId g r` with witness `a < r`)
    and an expansion point `x0 > 0` (`g(x0) > x0`) plus `≤ B` transient segments crossing into the
    AUTOMATICALLY PL-IVT-EXTRACTED `SelfCapturingFixedGerm`! -/
structure H1ExpandingIterNodeSpec (B : Nat) where
  g : PAHomeo
  hwf : g.WF
  r : Dyad
  hr_pos : Dyad.lt Dyad.zero r
  a_below : Dyad
  ha_lt_r : Dyad.lt a_below r
  hfix_ge : ∀ t : Dyad, Dyad.le r t → (g.eval t).valEq t
  hbelow : ∀ t : Dyad, Dyad.lt a_below t → Dyad.lt t r → Dyad.lt (g.eval t) t
  x0 : Dyad
  hx0_pos : Dyad.lt Dyad.zero x0
  hexp : Dyad.lt x0 (g.eval x0)
  Dom : Dyad → Prop
  prePieces : List AffPieceRec
  hlen_le : prePieces.length ≤ B
  hpre_sound : ∀ rec ∈ prePieces, ∀ t : Dyad, rec.contains t → g.eval t = rec.eval t
  iterCount : Nat
  hcross : ∀ x : Dyad, x.IsCanon → Dom x →
    let b' := Dyad.mid (dyadMax x0 a_below) r
    let fgRec := paIVTFindGerm g x0 b'
    ∃ t : Nat, t ≤ B ∧
      (∀ m : Nat, m < t → ∃ rec ∈ prePieces, rec.contains (iter g.eval m x)) ∧
      fgRec.contains (iter g.eval t x)

/-- Automatically extract `SelfCapturingFixedGerm` via PL-IVT from `(H1)` + expansion! -/
def H1ExpandingIterNodeSpec.extractPLIVTGerm {B : Nat} (s : H1ExpandingIterNodeSpec B) :
    SelfCapturingFixedGerm s.g.eval :=
  have hx0_lt_r : Dyad.lt s.x0 s.r := by
    by_cases hle : Dyad.le s.r s.x0
    · exfalso
      exact Dyad.lt_irrefl s.x0 ((Dyad.valEq_congr_lt (Dyad.valEq_refl s.x0) (s.hfix_ge s.x0 hle)).mp s.hexp)
    · exact Dyad.lt_of_not_le hle
  have hm_lt_r : Dyad.lt (dyadMax s.x0 s.a_below) s.r := dyadMax_lt hx0_lt_r s.ha_lt_r
  have hmid := Dyad.lt_mid_lt hm_lt_r
  have hx0_lt_b' : Dyad.lt s.x0 (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    Dyad.lt_of_le_of_lt (dyadMax_left_le s.x0 s.a_below) hmid.1
  have ha_lt_b' : Dyad.lt s.a_below (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    Dyad.lt_of_le_of_lt (dyadMax_right_le s.x0 s.a_below) hmid.1
  have hgb' : Dyad.lt (s.g.eval (Dyad.mid (dyadMax s.x0 s.a_below) s.r)) (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    s.hbelow _ ha_lt_b' hmid.2
  paIVTConstructGerm s.g s.hwf s.x0 (Dyad.mid (dyadMax s.x0 s.a_below) s.r)
    (Dyad.le_of_lt s.hx0_pos) hx0_lt_b' (Dyad.le_of_lt s.hexp) (Dyad.le_of_lt hgb') (Or.inl s.hexp)

def H1ExpandingIterNodeSpec.toFGIterNodeSpec {B : Nat} (s : H1ExpandingIterNodeSpec B) : FGIterNodeSpec B :=
  let fg := s.extractPLIVTGerm
  let b' := Dyad.mid (dyadMax s.x0 s.a_below) s.r
  have hfg_piece : fg.toPiece = paIVTFindGerm s.g s.x0 b' := by
    have hx0_lt_r : Dyad.lt s.x0 s.r := by
      by_cases hle : Dyad.le s.r s.x0
      · exfalso
        exact Dyad.lt_irrefl s.x0 ((Dyad.valEq_congr_lt (Dyad.valEq_refl s.x0) (s.hfix_ge s.x0 hle)).mp s.hexp)
      · exact Dyad.lt_of_not_le hle
    have hm_lt_r : Dyad.lt (dyadMax s.x0 s.a_below) s.r := dyadMax_lt hx0_lt_r s.ha_lt_r
    have hmid := Dyad.lt_mid_lt hm_lt_r
    have hx0_lt_b' : Dyad.lt s.x0 b' := Dyad.lt_of_le_of_lt (dyadMax_left_le s.x0 s.a_below) hmid.1
    have ha_lt_b' : Dyad.lt s.a_below b' := Dyad.lt_of_le_of_lt (dyadMax_right_le s.x0 s.a_below) hmid.1
    have hgb' : Dyad.lt (s.g.eval b') b' := s.hbelow b' ha_lt_b' hmid.2
    have hsp := findCrossingSegChain_spec s.g.segs Dyad.zero s.g.tailLo s.g.tailSlope s.g.tailOffset
      s.hwf s.x0 b' (Dyad.le_of_lt s.hx0_pos) hx0_lt_b' (Dyad.le_of_lt s.hexp) (Dyad.le_of_lt hgb') (Or.inl s.hexp)
    rcases hsp with ⟨hi0, hhi0, _⟩
    unfold SelfCapturingFixedGerm.toPiece
    dsimp only [fg, H1ExpandingIterNodeSpec.extractPLIVTGerm, paIVTConstructGerm, paIVTFindGerm, b']
    rw [hhi0]
    cases hr : findCrossingSegChain s.g.segs s.g.tailLo s.g.tailSlope s.g.tailOffset s.x0
      (Dyad.mid (dyadMax s.x0 s.a_below) s.r) with
    | mk rlo rhi rsl roff =>
      rw [hr] at hhi0; dsimp only at hhi0; rw [hhi0]
  { g := s.g.eval
    Dom := s.Dom
    iterCount := s.iterCount
    cert :=
      { prePieces := s.prePieces
        hlen_le := s.hlen_le
        hpre_sound := s.hpre_sound
        fg := fg
        hcapture := by
          intro x hx hdom
          rcases s.hcross x hx hdom with ⟨t, htB, hpre, hct⟩
          rw [← hfg_piece] at hct
          exact ⟨t, htB, hpre, hct.1, hct.2⟩ } }

/-- **HEADLINE THEOREM 3 (`theorem_bounded_crossing_H1_compdag_detPolyRAM`)**
    (Unconditional PL-IVT + `FixedGermJump` `DetPolyRAM`, 100% choice-free!):
    For EVERY `u`-query trace over `(H1)`-obeying expanding `PAHomeo` iterated `CompDAG` nodes
    with `≤ B` segments before their PL-IVT attracting fixed germ:
    - PL-IVT AUTOMATICALLY constructs the strictly interior `SelfCapturingFixedGerm` (`0 < p_* < r`, `slope ≤ -1`),
    - `RangeTable_DAG + FixedGermJump` achieves **100% semantic exactness** (even for exponential `iterCount = 2^s`!),
    - **`W_ext ≤ B + 2`** unconditionally, AND
    - **`DetPolyRAM` cost `≤ u * ((B + 1) * (2 * B + 2) + 1)`** (completely independent of `2^s`!)! -/
theorem theorem_bounded_crossing_H1_compdag_detPolyRAM {B : Nat}
    (nodes : List (H1ExpandingIterNodeSpec B)) (queries : List (Nat × Dyad))
    (hvalid : ∀ q ∈ queries,
      match nodes[q.1]? with
      | none => True
      | some spec => q.2.IsCanon ∧ spec.Dom q.2) :
    let fgNodes := nodes.map H1ExpandingIterNodeSpec.toFGIterNodeSpec
    let initCache := List.replicate fgNodes.length FGNodeCache.empty
    let res := runFGCompDAGTrace fgNodes initCache queries
    res.1 = semFGCompDAGTrace fgNodes queries ∧
    fgTraceMaxWidth res.2.1 ≤ B + 2 ∧
    res.2.2 ≤ queries.length * ((B + 1) * (2 * B + 2) + 1) ∧
    (∀ s ∈ nodes,
      s.extractPLIVTGerm.slope ≤ -1 ∧
      RatQ.lt (RatQ.ofDyad Dyad.zero) s.extractPLIVTGerm.fixedPt ∧
      RatQ.lt s.extractPLIVTGerm.fixedPt (RatQ.ofDyad s.r)) := by
  let fgNodes := nodes.map H1ExpandingIterNodeSpec.toFGIterNodeSpec
  have hv' : ∀ q ∈ queries,
      match fgNodes[q.1]? with
      | none => True
      | some spec => q.2.IsCanon ∧ spec.Dom q.2 := by
    intro q hq
    have h0 := hvalid q hq
    dsimp only [fgNodes]
    rw [List.getElem?_map]
    cases hget : nodes[q.1]? with
    | none => simp
    | some sp =>
      rw [hget] at h0; exact h0
  have hmain := theorem_bounded_bump_compdag_detPolyRAM fgNodes queries hv'
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  intro s _
  have hx0_lt_r : Dyad.lt s.x0 s.r := by
    by_cases hle : Dyad.le s.r s.x0
    · exfalso
      exact Dyad.lt_irrefl s.x0 ((Dyad.valEq_congr_lt (Dyad.valEq_refl s.x0) (s.hfix_ge s.x0 hle)).mp s.hexp)
    · exact Dyad.lt_of_not_le hle
  have hm_lt_r : Dyad.lt (dyadMax s.x0 s.a_below) s.r := dyadMax_lt hx0_lt_r s.ha_lt_r
  have hmid := Dyad.lt_mid_lt hm_lt_r
  have hx0_lt_b' : Dyad.lt s.x0 (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    Dyad.lt_of_le_of_lt (dyadMax_left_le s.x0 s.a_below) hmid.1
  have ha_lt_b' : Dyad.lt s.a_below (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    Dyad.lt_of_le_of_lt (dyadMax_right_le s.x0 s.a_below) hmid.1
  have hgb' : Dyad.lt (s.g.eval (Dyad.mid (dyadMax s.x0 s.a_below) s.r)) (Dyad.mid (dyadMax s.x0 s.a_below) s.r) :=
    s.hbelow _ ha_lt_b' hmid.2
  have hivt := theorem_pa_ivt_interior_attracting_fixed_germ s.g s.hwf s.x0
    (Dyad.mid (dyadMax s.x0 s.a_below) s.r) (Dyad.le_of_lt s.hx0_pos) hx0_lt_b' s.hexp (Dyad.le_of_lt hgb')
  refine ⟨hivt.2.2.2.1, ?_, ?_⟩
  · exact RatQ.lt_trans ((RatQ.ofDyad_lt_iff ..).mpr (Dyad.lt_of_lt_of_le s.hx0_pos hivt.1)) hivt.2.2.2.2.1
  · exact RatQ.lt_of_le_of_lt hivt.2.2.2.2.2.1 ((RatQ.ofDyad_lt_iff ..).mpr (Dyad.lt_of_le_of_lt hivt.2.2.1 hmid.2))

end PLIVTDetPolyRAM


-- =============================================================================
-- PART 3: Strict 4-Tier OrbitJump Obstruction
--         (`Naive ⊊ Additive ⊊ Multiplicative ⊊ Non-Self-Similar CompDAG`)
--         Constructive Thue-Morse Shifted-Origin `nonSelfSimilarStaircase k`
-- =============================================================================

section Tier4NonSelfSimilarCompDAG

-- -----------------------------------------------------------------------------
-- 3.1  `CompDAG` Core & Additional `Dyad` Algebra Helpers
-- -----------------------------------------------------------------------------

inductive CompDagRule where
  | empty
  | leaf (dx : Dyad) (slope : Int)
  | shift (child : Nat) (da db : Int) (childSpan : Option (Dyad × Dyad))
  | cat (left right : Nat) (leftSpan : Option (Dyad × Dyad))
  | comp (f g : Nat)
  deriving DecidableEq, Repr

def CompDagRule.idxWF (idx : Nat) : CompDagRule → Prop
  | .empty | .leaf _ _ => True
  | .shift c _ _ _ => c < idx
  | .cat l r _ => l < idx ∧ r < idx
  | .comp f g => f < idx ∧ g < idx

def CompDagIdxWF (rules : List CompDagRule) : Prop :=
  ∀ i (hi : i < rules.length), (rules[i]'hi).idxWF i

structure CompDAG where
  rules : List CompDagRule
  root : Nat
  hroot : root < rules.length
  wfIdx : CompDagIdxWF rules

def CompDAG.size (D : CompDAG) : Nat := D.rules.length

def evalCompDagFuel (rules : List CompDagRule) : Nat → Nat → Dyad → Dyad × Nat
  | 0, _, x => (x, 1)
  | fuel + 1, idx, x =>
    match rules[idx]? with
    | none => (x, 1)
    | some .empty => (x, 1)
    | some (.leaf dx s) =>
      if x.leBool dx then (x.scalePow2 s, 1)
      else ((dx.scalePow2 s).add (x.sub dx), 1)
    | some (.shift c da db cSpan) =>
      match cSpan with
      | none => (x, 1)
      | some (w, h) =>
        let ws := w.scalePow2 da
        if x.leBool ws then
          let r := evalCompDagFuel rules fuel c (x.scalePow2 (-da))
          (r.1.scalePow2 (da + db), r.2 + 1)
        else
          ((h.scalePow2 (da + db)).add (x.sub ws), 1)
    | some (.cat l r lSpan) =>
      match lSpan with
      | none =>
        let rr := evalCompDagFuel rules fuel r x
        (rr.1, rr.2 + 1)
      | some (w, h) =>
        if x.leBool w then
          let rl := evalCompDagFuel rules fuel l x
          (rl.1, rl.2 + 1)
        else
          let rr := evalCompDagFuel rules fuel r (x.sub w)
          (h.add rr.1, rr.2 + 1)
    | some (.comp f g) =>
      let rg := evalCompDagFuel rules fuel g x
      let rf := evalCompDagFuel rules fuel f rg.1
      (rf.1, rg.2 + rf.2 + 1)

def evalNode (rules : List CompDagRule) (idx : Nat) (x : Dyad) : Dyad :=
  (evalCompDagFuel rules (idx + 1) idx x).1

theorem evalCompDagFuel_stable {rules : List CompDagRule} (hwf : CompDagIdxWF rules) :
    ∀ (f1 f2 idx : Nat) (x : Dyad), idx < f1 → idx < f2 →
      evalCompDagFuel rules f1 idx x = evalCompDagFuel rules f2 idx x := by
  intro f1 f2 idx
  induction idx using Nat.strongRecOn generalizing f1 f2 with
  | ind idx ih =>
    intro x h1 h2
    cases f1 with
    | zero => exact False.elim (by omega)
    | succ f1' =>
      cases f2 with
      | zero => exact False.elim (by omega)
      | succ f2' =>
        unfold evalCompDagFuel
        by_cases hi : idx < rules.length
        · rw [List.getElem?_eq_getElem hi]
          have hrwf := hwf idx hi
          cases hr : rules[idx]'hi with
          | empty | leaf _ _ => rfl
          | shift c da db cSpan =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            cases cSpan with
            | none => rfl
            | some wh =>
              rcases wh with ⟨w, h⟩; dsimp only
              by_cases hle : x.leBool (w.scalePow2 da) = true
              · simp only [hle, ite_true]
                rw [ih c hrwf f1' f2' (x.scalePow2 (-da)) (by omega) (by omega)]
              · rw [if_neg hle, if_neg hle]
          | cat l r lSpan =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            cases lSpan with
            | none =>
              dsimp only
              rw [ih r hrwf.2 f1' f2' x (by omega) (by omega)]
            | some wh =>
              rcases wh with ⟨w, h⟩; dsimp only
              by_cases hle : x.leBool w = true
              · simp only [hle, ite_true]
                rw [ih l hrwf.1 f1' f2' x (by omega) (by omega)]
              · rw [if_neg hle, if_neg hle]
                rw [ih r hrwf.2 f1' f2' (x.sub w) (by omega) (by omega)]
          | comp f g =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            dsimp only
            rw [ih g hrwf.2 f1' f2' x (by omega) (by omega)]
            rw [ih f hrwf.1 f1' f2' (evalCompDagFuel rules f2' g x).1 (by omega) (by omega)]
        · rw [List.getElem?_eq_none (by omega)]

theorem evalNode_leaf {rules : List CompDagRule} {idx : Nat} {dx : Dyad} {s : Int}
    (h : rules[idx]? = some (.leaf dx s)) (x : Dyad) :
    evalNode rules idx x =
      if x.leBool dx then x.scalePow2 s else (dx.scalePow2 s).add (x.sub dx) := by
  unfold evalNode evalCompDagFuel; rw [h]; dsimp only
  split <;> rfl

theorem evalNode_shift {rules : List CompDagRule} (hwf : CompDagIdxWF rules)
    {idx c : Nat} {da db : Int} {w h : Dyad}
    (hr : rules[idx]? = some (.shift c da db (some (w, h)))) (hc : c < idx) (x : Dyad) :
    evalNode rules idx x =
      if x.leBool (w.scalePow2 da) then
        (evalNode rules c (x.scalePow2 (-da))).scalePow2 (da + db)
      else
        (h.scalePow2 (da + db)).add (x.sub (w.scalePow2 da)) := by
  unfold evalNode
  conv => lhs; unfold evalCompDagFuel
  rw [hr]; dsimp only
  by_cases hle : x.leBool (w.scalePow2 da) = true
  · simp only [hle, ite_true]
    rw [evalCompDagFuel_stable hwf idx (c + 1) c (x.scalePow2 (-da)) hc (Nat.lt_succ_self c)]
  · rw [if_neg hle, if_neg hle]

theorem evalNode_cat {rules : List CompDagRule} (hwf : CompDagIdxWF rules)
    {idx l r : Nat} {w h : Dyad}
    (hr : rules[idx]? = some (.cat l r (some (w, h)))) (hl : l < idx) (hr_lt : r < idx) (x : Dyad) :
    evalNode rules idx x =
      if x.leBool w then evalNode rules l x
      else h.add (evalNode rules r (x.sub w)) := by
  unfold evalNode
  conv => lhs; unfold evalCompDagFuel
  rw [hr]; dsimp only
  by_cases hle : x.leBool w = true
  · simp only [hle, ite_true]
    rw [evalCompDagFuel_stable hwf idx (l + 1) l x hl (Nat.lt_succ_self l)]
  · rw [if_neg hle, if_neg hle]
    rw [evalCompDagFuel_stable hwf idx (r + 1) r (x.sub w) hr_lt (Nat.lt_succ_self r)]

theorem evalNode_comp {rules : List CompDagRule} (hwf : CompDagIdxWF rules)
    {idx f g : Nat} (hr : rules[idx]? = some (.comp f g)) (hf : f < idx) (hg : g < idx) (x : Dyad) :
    evalNode rules idx x = evalNode rules f (evalNode rules g x) := by
  unfold evalNode
  conv => lhs; unfold evalCompDagFuel
  rw [hr]; dsimp only
  rw [evalCompDagFuel_stable hwf idx (g + 1) g x hg (Nat.lt_succ_self g)]
  rw [evalCompDagFuel_stable hwf idx (f + 1) f _ hf (Nat.lt_succ_self f)]

-- Clean `Dyad` helper lemmas for slope `≥ 1` and shift arithmetic
theorem Dyad.le_iff_sub_nonneg (a b : Dyad) :
    Dyad.le a b ↔ Dyad.le Dyad.zero (b.sub a) := by
  rw [Dyad.valEq_congr_le (Dyad.valEq_refl Dyad.zero) (Dyad.sub_valEq_raw b a)]
  unfold Dyad.le Dyad.zero; dsimp only
  rw [pow2Int_zero, Int.zero_mul, Int.mul_one]
  constructor <;> (intro h; omega)

theorem Dyad.sub_le_sub_iff_add_le_add (a b c d : Dyad) :
    Dyad.le (b.sub a) (d.sub c) ↔ Dyad.le (b.add c) (d.add a) := by
  have h1 := Dyad.valEq_congr_le (Dyad.sub_valEq_raw b a) (Dyad.sub_valEq_raw d c)
  have h2 := Dyad.valEq_congr_le (Dyad.add_valEq_raw b c) (Dyad.add_valEq_raw d a)
  rw [h1, h2]; unfold Dyad.le; dsimp only
  repeat rw [pow2Int_add]
  rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
  have e1 : b.num * pow2Int a.exp * (pow2Int d.exp * pow2Int c.exp) = b.num * pow2Int c.exp * (pow2Int d.exp * pow2Int a.exp) := by ac_rfl
  have e2 : a.num * pow2Int b.exp * (pow2Int d.exp * pow2Int c.exp) = a.num * pow2Int d.exp * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e3 : d.num * pow2Int c.exp * (pow2Int b.exp * pow2Int a.exp) = d.num * pow2Int a.exp * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e4 : c.num * pow2Int d.exp * (pow2Int b.exp * pow2Int a.exp) = c.num * pow2Int b.exp * (pow2Int d.exp * pow2Int a.exp) := by ac_rfl
  constructor <;> (intro h; omega)

theorem Dyad.sub_le_sub_of_scalePow2_nonneg {a b : Dyad} {s : Int} (hab : Dyad.le a b) (hs : 0 ≤ s) :
    Dyad.le (b.sub a) ((b.scalePow2 s).sub (a.scalePow2 s)) := by
  obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
  have hL := Dyad.sub_valEq_raw b a
  have hR := Dyad.valEq_trans
    (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos b e) (Dyad.valEq_trans (Dyad.neg_valEq_raw _) (by
      have hneg := Dyad.scalePow2_valEq_pos a e
      unfold Dyad.valEq at hneg ⊢; dsimp only at hneg ⊢; rw [Int.neg_mul, Int.neg_mul, hneg])))
    (Dyad.add_valEq_raw ⟨b.num * pow2Int e, b.exp⟩ ⟨-(a.num * pow2Int e), a.exp⟩)
  refine (Dyad.valEq_congr_le hL hR).mpr ?_
  unfold Dyad.le at hab ⊢; dsimp only
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  have h1 : b.num * pow2Int e * pow2Int a.exp - a.num * pow2Int e * pow2Int b.exp =
            (b.num * pow2Int a.exp - a.num * pow2Int b.exp) * pow2Int e := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  rw [h1]
  have hpe : 1 ≤ pow2Int e := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := e) (by omega); omega
  have hba : 0 ≤ b.num * pow2Int a.exp - a.num * pow2Int b.exp := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hpe hba
  rw [Int.mul_one] at hm
  exact Int.mul_le_mul_of_nonneg_right hm (by have := pow2Int_pos (b.exp + a.exp); omega)

theorem Dyad.sub_add_cancel_valEq (a b : Dyad) : (a.add (b.sub a)).valEq b := by
  have h1 := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.valEq_refl a) (Dyad.sub_valEq_raw b a))
    (Dyad.add_valEq_raw a ⟨b.num * pow2Int a.exp - a.num * pow2Int b.exp, b.exp + a.exp⟩)
  refine Dyad.valEq_trans h1 ?_
  unfold Dyad.valEq; dsimp only
  repeat rw [pow2Int_add]
  rw [Int.sub_mul, Int.add_mul, Int.sub_mul]
  have e1 : a.num * (pow2Int b.exp * pow2Int a.exp) * pow2Int b.exp =
            a.num * pow2Int b.exp * pow2Int a.exp * pow2Int b.exp := by ac_rfl
  have e2 : b.num * pow2Int a.exp * pow2Int a.exp * pow2Int b.exp =
            b.num * (pow2Int a.exp * (pow2Int b.exp * pow2Int a.exp)) := by ac_rfl
  omega

theorem Dyad.add_sub_add_valEq (A u v : Dyad) : ((A.add u).sub (A.add v)).valEq (u.sub v) := by
  have hs := Dyad.sub_valEq_raw (A.add u) (A.add v)
  have hu := Dyad.add_valEq_raw A u
  have hv := Dyad.add_valEq_raw A v
  have huv := Dyad.sub_valEq_raw u v
  refine Dyad.valEq_trans hs (Dyad.valEq_trans ?_ (Dyad.valEq_symm huv))
  unfold Dyad.valEq at hu hv ⊢; dsimp only at hu hv ⊢
  rw [pow2Int_add] at hu hv; rw [pow2Int_add, pow2Int_add]
  have hpa := pow2Int_pos A.exp
  have hm : ((A.add u).num * pow2Int (A.add v).exp - (A.add v).num * pow2Int (A.add u).exp) *
            (pow2Int u.exp * pow2Int v.exp) * pow2Int A.exp =
            (u.num * pow2Int v.exp - v.num * pow2Int u.exp) *
            (pow2Int (A.add u).exp * pow2Int (A.add v).exp) * pow2Int A.exp := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have hL1 : (A.add u).num * pow2Int (A.add v).exp * (pow2Int u.exp * pow2Int v.exp) * pow2Int A.exp =
               (A.num * pow2Int u.exp + u.num * pow2Int A.exp) * pow2Int (A.add u).exp *
                 pow2Int (A.add v).exp * pow2Int v.exp := by
      calc (A.add u).num * pow2Int (A.add v).exp * (pow2Int u.exp * pow2Int v.exp) * pow2Int A.exp
          = ((A.add u).num * (pow2Int A.exp * pow2Int u.exp)) * pow2Int (A.add v).exp * pow2Int v.exp := by ac_rfl
        _ = (A.num * pow2Int u.exp + u.num * pow2Int A.exp) * pow2Int (A.add u).exp *
              pow2Int (A.add v).exp * pow2Int v.exp := by rw [hu]
    have hL2 : (A.add v).num * pow2Int (A.add u).exp * (pow2Int u.exp * pow2Int v.exp) * pow2Int A.exp =
               (A.num * pow2Int v.exp + v.num * pow2Int A.exp) * pow2Int (A.add v).exp *
                 pow2Int (A.add u).exp * pow2Int u.exp := by
      calc (A.add v).num * pow2Int (A.add u).exp * (pow2Int u.exp * pow2Int v.exp) * pow2Int A.exp
          = ((A.add v).num * (pow2Int A.exp * pow2Int v.exp)) * pow2Int (A.add u).exp * pow2Int u.exp := by ac_rfl
        _ = (A.num * pow2Int v.exp + v.num * pow2Int A.exp) * pow2Int (A.add v).exp *
              pow2Int (A.add u).exp * pow2Int u.exp := by rw [hv]
    rw [hL1, hL2, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have eA : A.num * pow2Int u.exp * pow2Int (A.add u).exp * pow2Int (A.add v).exp * pow2Int v.exp =
              A.num * pow2Int v.exp * pow2Int (A.add v).exp * pow2Int (A.add u).exp * pow2Int u.exp := by ac_rfl
    have eU : u.num * pow2Int A.exp * pow2Int (A.add u).exp * pow2Int (A.add v).exp * pow2Int v.exp =
              u.num * pow2Int v.exp * (pow2Int (A.add u).exp * pow2Int (A.add v).exp) * pow2Int A.exp := by ac_rfl
    have eV : v.num * pow2Int A.exp * pow2Int (A.add v).exp * pow2Int (A.add u).exp * pow2Int u.exp =
              v.num * pow2Int u.exp * (pow2Int (A.add u).exp * pow2Int (A.add v).exp) * pow2Int A.exp := by ac_rfl
    omega
  exact Int.eq_of_mul_eq_mul_right (by omega) hm

theorem Dyad.sub_sub_sub_valEq (y x w : Dyad) : ((y.sub w).sub (x.sub w)).valEq (y.sub x) := by
  have hs := Dyad.sub_valEq_raw (y.sub w) (x.sub w)
  have h4 := Dyad.sub_valEq_raw y w; have h5 := Dyad.sub_valEq_raw x w; have h6 := Dyad.sub_valEq_raw y x
  refine Dyad.valEq_trans hs (Dyad.valEq_trans ?_ (Dyad.valEq_symm h6))
  unfold Dyad.valEq at h4 h5 ⊢; dsimp only at h4 h5 ⊢
  rw [pow2Int_add] at h4 h5; rw [pow2Int_add, pow2Int_add]
  have hpw := pow2Int_pos w.exp
  have hm : ((y.sub w).num * pow2Int (x.sub w).exp - (x.sub w).num * pow2Int (y.sub w).exp) *
            (pow2Int y.exp * pow2Int x.exp) * pow2Int w.exp =
            (y.num * pow2Int x.exp - x.num * pow2Int y.exp) *
            (pow2Int (y.sub w).exp * pow2Int (x.sub w).exp) * pow2Int w.exp := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have hL1 : (y.sub w).num * pow2Int (x.sub w).exp * (pow2Int y.exp * pow2Int x.exp) * pow2Int w.exp =
               (y.num * pow2Int w.exp - w.num * pow2Int y.exp) * pow2Int (y.sub w).exp *
                 pow2Int (x.sub w).exp * pow2Int x.exp := by
      calc (y.sub w).num * pow2Int (x.sub w).exp * (pow2Int y.exp * pow2Int x.exp) * pow2Int w.exp
          = ((y.sub w).num * (pow2Int y.exp * pow2Int w.exp)) * pow2Int (x.sub w).exp * pow2Int x.exp := by ac_rfl
        _ = (y.num * pow2Int w.exp - w.num * pow2Int y.exp) * pow2Int (y.sub w).exp *
              pow2Int (x.sub w).exp * pow2Int x.exp := by rw [h4]
    have hL2 : (x.sub w).num * pow2Int (y.sub w).exp * (pow2Int y.exp * pow2Int x.exp) * pow2Int w.exp =
               (x.num * pow2Int w.exp - w.num * pow2Int x.exp) * pow2Int (x.sub w).exp *
                 pow2Int (y.sub w).exp * pow2Int y.exp := by
      calc (x.sub w).num * pow2Int (y.sub w).exp * (pow2Int y.exp * pow2Int x.exp) * pow2Int w.exp
          = ((x.sub w).num * (pow2Int x.exp * pow2Int w.exp)) * pow2Int (y.sub w).exp * pow2Int y.exp := by ac_rfl
        _ = (x.num * pow2Int w.exp - w.num * pow2Int x.exp) * pow2Int (x.sub w).exp *
              pow2Int (y.sub w).exp * pow2Int y.exp := by rw [h5]
    rw [hL1, hL2, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have eW : w.num * pow2Int y.exp * pow2Int (y.sub w).exp * pow2Int (x.sub w).exp * pow2Int x.exp =
              w.num * pow2Int x.exp * pow2Int (x.sub w).exp * pow2Int (y.sub w).exp * pow2Int y.exp := by ac_rfl
    have eY : y.num * pow2Int w.exp * pow2Int (y.sub w).exp * pow2Int (x.sub w).exp * pow2Int x.exp =
              y.num * pow2Int x.exp * (pow2Int (y.sub w).exp * pow2Int (x.sub w).exp) * pow2Int w.exp := by ac_rfl
    have eX : x.num * pow2Int w.exp * pow2Int (x.sub w).exp * pow2Int (y.sub w).exp * pow2Int y.exp =
              x.num * pow2Int y.exp * (pow2Int (y.sub w).exp * pow2Int (x.sub w).exp) * pow2Int w.exp := by ac_rfl
    omega
  exact Int.eq_of_mul_eq_mul_right (by omega) hm

theorem Dyad.sub_add_sub_valEq (a b c : Dyad) : ((c.sub b).add (b.sub a)).valEq (c.sub a) := by
  have h1 := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.sub_valEq_raw c b) (Dyad.sub_valEq_raw b a))
    (Dyad.add_valEq_raw ⟨c.num * pow2Int b.exp - b.num * pow2Int c.exp, c.exp + b.exp⟩
                        ⟨b.num * pow2Int a.exp - a.num * pow2Int b.exp, b.exp + a.exp⟩)
  refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.sub_valEq_raw c a)))
  unfold Dyad.valEq; dsimp only
  repeat rw [pow2Int_add]
  rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have eB : b.num * pow2Int c.exp * (pow2Int b.exp * pow2Int a.exp) * (pow2Int c.exp * pow2Int a.exp) =
            b.num * pow2Int a.exp * (pow2Int c.exp * pow2Int b.exp) * (pow2Int c.exp * pow2Int a.exp) := by ac_rfl
  have eC : c.num * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp) * (pow2Int c.exp * pow2Int a.exp) =
            c.num * pow2Int a.exp * (pow2Int c.exp * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp)) := by ac_rfl
  have eA : a.num * pow2Int b.exp * (pow2Int c.exp * pow2Int b.exp) * (pow2Int c.exp * pow2Int a.exp) =
            a.num * pow2Int c.exp * (pow2Int c.exp * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp)) := by ac_rfl
  omega

theorem Dyad.sub_scalePow2_valEq (a b : Dyad) (s : Int) :
    ((b.sub a).scalePow2 s).valEq ((b.scalePow2 s).sub (a.scalePow2 s)) := by
  by_cases hs : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    have h1 := Dyad.scalePow2_valEq_congr (Dyad.sub_valEq_raw b a) (e : Int)
    have h2 := Dyad.scalePow2_valEq_pos ⟨b.num * pow2Int a.exp - a.num * pow2Int b.exp, b.exp + a.exp⟩ e
    have h3 := Dyad.sub_valEq_raw (b.scalePow2 (e : Int)) (a.scalePow2 (e : Int))
    have hb := Dyad.scalePow2_valEq_pos b e; have ha := Dyad.scalePow2_valEq_pos a e
    refine Dyad.valEq_trans (Dyad.valEq_trans h1 h2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm h3))
    let sb := b.scalePow2 (e : Int); let sa := a.scalePow2 (e : Int)
    unfold Dyad.valEq at ha hb ⊢; dsimp only at ha hb ⊢
    rw [pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    congr 1
    · calc b.num * pow2Int a.exp * pow2Int e * (pow2Int sb.exp * pow2Int sa.exp)
          = (b.num * pow2Int e * pow2Int sb.exp) * (pow2Int a.exp * pow2Int sa.exp) := by ac_rfl
        _ = (sb.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int sa.exp) := by rw [← hb]
        _ = sb.num * pow2Int sa.exp * (pow2Int b.exp * pow2Int a.exp) := by ac_rfl
    · calc a.num * pow2Int b.exp * pow2Int e * (pow2Int sb.exp * pow2Int sa.exp)
          = (a.num * pow2Int e * pow2Int sa.exp) * (pow2Int b.exp * pow2Int sb.exp) := by ac_rfl
        _ = (sa.num * pow2Int a.exp) * (pow2Int b.exp * pow2Int sb.exp) := by rw [← ha]
        _ = sa.num * pow2Int sb.exp * (pow2Int b.exp * pow2Int a.exp) := by ac_rfl
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    have h1 := Dyad.scalePow2_valEq_congr (Dyad.sub_valEq_raw b a) (-(e : Int))
    have h2 := Dyad.scalePow2_valEq_neg ⟨b.num * pow2Int a.exp - a.num * pow2Int b.exp, b.exp + a.exp⟩ e
    have h3 := Dyad.sub_valEq_raw (b.scalePow2 (-(e : Int))) (a.scalePow2 (-(e : Int)))
    have hb := Dyad.scalePow2_valEq_neg b e; have ha := Dyad.scalePow2_valEq_neg a e
    refine Dyad.valEq_trans (Dyad.valEq_trans h1 h2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm h3))
    let sb := b.scalePow2 (-(e : Int)); let sa := a.scalePow2 (-(e : Int))
    unfold Dyad.valEq at ha hb ⊢; dsimp only at ha hb ⊢
    rw [pow2Int_add] at ha hb; rw [pow2Int_add, pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul]
    congr 1
    · calc b.num * pow2Int a.exp * (pow2Int sb.exp * pow2Int sa.exp)
          = (b.num * pow2Int sb.exp) * (pow2Int a.exp * pow2Int sa.exp) := by ac_rfl
        _ = (sb.num * (pow2Int b.exp * pow2Int e)) * (pow2Int a.exp * pow2Int sa.exp) := by rw [← hb]
        _ = sb.num * pow2Int sa.exp * (pow2Int b.exp * pow2Int a.exp * pow2Int e) := by ac_rfl
    · calc a.num * pow2Int b.exp * (pow2Int sb.exp * pow2Int sa.exp)
          = (a.num * pow2Int sa.exp) * (pow2Int b.exp * pow2Int sb.exp) := by ac_rfl
        _ = (sa.num * (pow2Int a.exp * pow2Int e)) * (pow2Int b.exp * pow2Int sb.exp) := by rw [← ha]
        _ = sa.num * pow2Int sb.exp * (pow2Int b.exp * pow2Int a.exp * pow2Int e) := by ac_rfl

-- -----------------------------------------------------------------------------
-- 3.2  Constructive Thue-Morse Sequence & 12-Line Aperiodicity Theorem
-- -----------------------------------------------------------------------------

def thueMorseFuel : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, n =>
    if n = 0 then false
    else xor (decide (n % 2 = 1)) (thueMorseFuel f (n / 2))

theorem thueMorseFuel_stable : ∀ f1 f2 n : Nat, n ≤ f1 → n ≤ f2 →
    thueMorseFuel f1 n = thueMorseFuel f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases f2 with
    | zero => rfl
    | succ f2' => rfl
  | succ f1' ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ f2' =>
      unfold thueMorseFuel
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [if_neg hn0, if_neg hn0]
        rw [ih f2' (n / 2) (by omega) (by omega)]

def thueMorse (n : Nat) : Bool := thueMorseFuel n n

theorem thueMorse_zero : thueMorse 0 = false := rfl

theorem thueMorse_one : thueMorse 1 = true := rfl

theorem thueMorse_two : thueMorse 2 = true := rfl

theorem thueMorse_two_mul (n : Nat) : thueMorse (2 * n) = thueMorse n := by
  cases n with
  | zero => rfl
  | succ n' =>
    unfold thueMorse
    have hf : thueMorseFuel (2 * (n' + 1)) (2 * (n' + 1)) =
              thueMorseFuel ((2 * n' + 1) + 1) (2 * (n' + 1)) := by
      congr 1
    rw [hf]
    unfold thueMorseFuel
    have hne : 2 * (n' + 1) ≠ 0 := by omega
    have hmod : ¬ (2 * (n' + 1) % 2 = 1) := by omega
    have hdiv : 2 * (n' + 1) / 2 = n' + 1 := by omega
    rw [if_neg hne, decide_eq_false hmod, hdiv]
    rw [Bool.false_xor]
    exact thueMorseFuel_stable (2 * n' + 1) (n' + 1) (n' + 1) (by omega) (by omega)

theorem thueMorse_two_mul_add_one (n : Nat) : thueMorse (2 * n + 1) = !(thueMorse n) := by
  unfold thueMorse
  conv => lhs; unfold thueMorseFuel
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hne, decide_eq_true hmod, hdiv]
  rw [thueMorseFuel_stable (2 * n) n n (by omega) (by omega)]
  cases thueMorseFuel n n <;> rfl

theorem thueMorse_pow2_add (k : Nat) :
    ∀ m : Nat, m < 2 ^ k → thueMorse (2 ^ k + m) = !(thueMorse m) := by
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0; decide
  | succ k ih =>
    intro m hm
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hev : m % 2 = 0
    · have hmq : m = 2 * (m / 2) := by omega
      have hlt : m / 2 < 2 ^ k := by omega
      have h1 : 2 ^ (k + 1) + m = 2 * (2 ^ k + m / 2) := by rw [hpow]; omega
      rw [h1, thueMorse_two_mul, ih (m / 2) hlt]
      conv => rhs; rw [hmq, thueMorse_two_mul]
    · have hmq : m = 2 * (m / 2) + 1 := by omega
      have hlt : m / 2 < 2 ^ k := by omega
      have h1 : 2 ^ (k + 1) + m = 2 * (2 ^ k + m / 2) + 1 := by rw [hpow]; omega
      rw [h1, thueMorse_two_mul_add_one, ih (m / 2) hlt]
      conv => rhs; rw [hmq, thueMorse_two_mul_add_one]

/-- **Constructive Thue-Morse Aperiodicity (`theorem_thueMorse_aperiodic`)** (100% choice-free!):
    For EVERY period `r ≥ 1`, there constructively exists `m ≤ r` with `thueMorse m ≠ thueMorse (m + r)`! -/
theorem theorem_thueMorse_aperiodic (r : Nat) (hr : 1 ≤ r) :
    ∃ m : Nat, m ≤ r ∧ thueMorse m ≠ thueMorse (m + r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hev : r % 2 = 0
    · have hr' : 1 ≤ r / 2 := by omega
      have hlt : r / 2 < r := by omega
      rcases ih (r / 2) hlt hr' with ⟨m', hm'_le, hne⟩
      refine ⟨2 * m', by omega, ?_⟩
      have hsum : 2 * m' + r = 2 * (m' + r / 2) := by omega
      rw [hsum, thueMorse_two_mul, thueMorse_two_mul]
      exact hne
    · by_cases htm : thueMorse r = true
      · refine ⟨0, by omega, ?_⟩
        rw [Nat.zero_add, thueMorse_zero, htm]; decide
      · have htmF : thueMorse r = false := by cases h : thueMorse r <;> simp_all
        by_cases hm4 : r % 4 = 1
        · let v := r / 4
          have hr_eq : r = 4 * v + 1 := by omega
          have htm_v : thueMorse v = true := by
            have h1 : thueMorse (4 * v + 1) = !(thueMorse v) := by
              rw [show 4 * v + 1 = 2 * (2 * v) + 1 by omega, thueMorse_two_mul_add_one, thueMorse_two_mul]
            rw [← hr_eq, htmF] at h1
            cases hv : thueMorse v <;> rw [hv] at h1 <;> cases h1 <;> rfl
          refine ⟨1, by omega, ?_⟩
          have h1 : 1 + r = 2 * (2 * v + 1) := by omega
          rw [h1, thueMorse_two_mul, thueMorse_two_mul_add_one, htm_v, thueMorse_one]
          decide
        · let v := r / 4
          have hr_eq : r = 4 * v + 3 := by omega
          have hadd1 : thueMorse (1 + r) = thueMorse (v + 1) := by
            have h1 : 1 + r = 2 * (2 * (v + 1)) := by omega
            rw [h1, thueMorse_two_mul, thueMorse_two_mul]
          have hadd2 : thueMorse (2 + r) = !(thueMorse (v + 1)) := by
            have h1 : 2 + r = 2 * (2 * (v + 1)) + 1 := by omega
            rw [h1, thueMorse_two_mul_add_one, thueMorse_two_mul]
          cases hv : thueMorse (v + 1) with
          | false =>
            refine ⟨1, by omega, ?_⟩
            rw [thueMorse_one, hadd1, hv]; decide
          | true =>
            refine ⟨2, by omega, ?_⟩
            rw [thueMorse_two, hadd2, hv]; decide

-- -----------------------------------------------------------------------------
-- 3.3  Tier-4 `nonSelfSimilarStaircase k` (`5 * k + 14` nodes)
-- -----------------------------------------------------------------------------

def nssSpan (i : Nat) : Dyad × Dyad :=
  (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1)), Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1)))

def nssBaseRules : List CompDagRule :=
  [ .leaf (Dyad.ofInt 1) 2,                                      -- 0: head_0 [0,1] -> slope 4
    .leaf (Dyad.ofInt 15) 1,                                     -- 1: head_1 [0,15] -> slope 2
    .cat 0 1 (some (Dyad.ofInt 1, Dyad.ofInt 4)),                -- 2: head (span (16, 34))
    .leaf (Dyad.ofInt 4) 1,                                      -- 3: cA0 (span (4, 8))
    .leaf (Dyad.ofInt 4) 2,                                      -- 4: cA1 (span (4, 16))
    .leaf (Dyad.ofInt 8) 0,                                      -- 5: cA2 (span (8, 8))
    .cat 4 5 (some (Dyad.ofInt 4, Dyad.ofInt 16)),               -- 6: cA12 (span (12, 24))
    .cat 3 6 (some (Dyad.ofInt 4, Dyad.ofInt 8)),                -- 7: A_0 = C_A (span (16, 32))
    .leaf (Dyad.ofInt 4) 1,                                      -- 8: cB0 (span (4, 8))
    .leaf (Dyad.ofInt 8) 0,                                      -- 9: cB1 (span (8, 8))
    .leaf (Dyad.ofInt 4) 2,                                      -- 10: cB2 (span (4, 16))
    .cat 9 10 (some (Dyad.ofInt 8, Dyad.ofInt 8)),               -- 11: cB12 (span (12, 24))
    .cat 8 11 (some (Dyad.ofInt 4, Dyad.ofInt 8)) ]              -- 12: B_0 = C_B (span (16, 32))

def nssIdxA : Nat → Nat
  | 0 => 7
  | i + 1 => 14 + 4 * i

def nssIdxB : Nat → Nat
  | 0 => 12
  | i + 1 => 16 + 4 * i

def nssTrainRules : Nat → List CompDagRule
  | 0 => []
  | i + 1 =>
    nssTrainRules i ++
      [ .shift (nssIdxB i) (pow2Int i) 0 (some (nssSpan i)),
        .cat (nssIdxA i) (13 + 4 * i) (some (nssSpan i)),
        .shift (nssIdxA i) (pow2Int i) 0 (some (nssSpan i)),
        .cat (nssIdxB i) (15 + 4 * i) (some (nssSpan i)) ]

def nssSqRules (base : Nat) : Nat → List CompDagRule
  | 0 => []
  | j + 1 => nssSqRules base j ++ [.comp (base + j) (base + j)]

def nssStaircaseRules (k : Nat) : List CompDagRule :=
  nssBaseRules ++ nssTrainRules k ++
    [.cat 2 (nssIdxA k) (some (Dyad.ofInt 16, Dyad.ofInt 34))] ++
    nssSqRules (13 + 4 * k) k

theorem nssTrainRules_length (k : Nat) : (nssTrainRules k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold nssTrainRules; rw [List.length_append, ih]; simp; omega

theorem nssSqRules_length (base k : Nat) : (nssSqRules base k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold nssSqRules; rw [List.length_append, ih]; simp

theorem nssStaircaseRules_length (k : Nat) : (nssStaircaseRules k).length = 5 * k + 14 := by
  unfold nssStaircaseRules
  repeat rw [List.length_append]
  rw [nssTrainRules_length, nssSqRules_length]
  change 13 + 4 * k + 1 + k = 5 * k + 14
  omega

theorem nssBaseRules_length : nssBaseRules.length = 13 := rfl

theorem nssIdxA_lt (i : Nat) : nssIdxA i < 13 + 4 * i := by
  cases i with
  | zero => decide
  | succ i' => dsimp only [nssIdxA]; omega

theorem nssIdxB_lt (i : Nat) : nssIdxB i < 13 + 4 * i := by
  cases i with
  | zero => decide
  | succ i' => dsimp only [nssIdxB]; omega

theorem getElem?_nssTrainRules_eq (k i : Nat) (hi : i < k) :
    (nssTrainRules k)[4 * i]? = some (.shift (nssIdxB i) (pow2Int i) 0 (some (nssSpan i))) ∧
    (nssTrainRules k)[4 * i + 1]? = some (.cat (nssIdxA i) (13 + 4 * i) (some (nssSpan i))) ∧
    (nssTrainRules k)[4 * i + 2]? = some (.shift (nssIdxA i) (pow2Int i) 0 (some (nssSpan i))) ∧
    (nssTrainRules k)[4 * i + 3]? = some (.cat (nssIdxB i) (15 + 4 * i) (some (nssSpan i))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold nssTrainRules
    by_cases hlt : i < k
    · have hlen := nssTrainRules_length k
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ih hlt
    · have heq : i = k := by omega
      subst heq
      have hlen := nssTrainRules_length i
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have h0 : 4 * i - (nssTrainRules i).length = 0 := by omega
      have h1 : 4 * i + 1 - (nssTrainRules i).length = 1 := by omega
      have h2 : 4 * i + 2 - (nssTrainRules i).length = 2 := by omega
      have h3 : 4 * i + 3 - (nssTrainRules i).length = 3 := by omega
      rw [h0, h1, h2, h3]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem getElem?_nssSqRules_eq (base k j : Nat) (hj : j < k) :
    (nssSqRules base k)[j]? = some (.comp (base + j) (base + j)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold nssSqRules
    by_cases hlt : j < k
    · rw [List.getElem?_append_left (by rw [nssSqRules_length]; exact hlt)]
      exact ih hlt
    · have heq : j = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [nssSqRules_length]; exact Nat.le_refl _)]
      have h0 : j - (nssSqRules base j).length = 0 := by rw [nssSqRules_length]; omega
      rw [h0]; rfl

theorem nssRules_base (k idx : Nat) (h : idx < 13) :
    (nssStaircaseRules k)[idx]? = nssBaseRules[idx]? := by
  unfold nssStaircaseRules
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton, nssBaseRules_length, nssTrainRules_length]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, nssBaseRules_length, nssTrainRules_length]; omega)]
  rw [List.getElem?_append_left (by rw [nssBaseRules_length]; exact h)]

theorem nssRules_train (k i : Nat) (hi : i < k) :
    (nssStaircaseRules k)[13 + 4 * i]? = some (.shift (nssIdxB i) (pow2Int i) 0 (some (nssSpan i))) ∧
    (nssStaircaseRules k)[14 + 4 * i]? = some (.cat (nssIdxA i) (13 + 4 * i) (some (nssSpan i))) ∧
    (nssStaircaseRules k)[15 + 4 * i]? = some (.shift (nssIdxA i) (pow2Int i) 0 (some (nssSpan i))) ∧
    (nssStaircaseRules k)[16 + 4 * i]? = some (.cat (nssIdxB i) (15 + 4 * i) (some (nssSpan i))) := by
  have ht := getElem?_nssTrainRules_eq k i hi
  have hlen := nssTrainRules_length k
  have step : ∀ off : Nat, off < 4 →
      (nssStaircaseRules k)[13 + 4 * i + off]? = (nssTrainRules k)[4 * i + off]? := by
    intro off hoff
    unfold nssStaircaseRules
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton, nssBaseRules_length, hlen]; omega)]
    rw [List.getElem?_append_left (by simp only [List.length_append, nssBaseRules_length, hlen]; omega)]
    rw [List.getElem?_append_right (by rw [nssBaseRules_length]; omega)]
    have hsub : 13 + 4 * i + off - nssBaseRules.length = 4 * i + off := by rw [nssBaseRules_length]; omega
    rw [hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := step 0 (by omega); simp only [Nat.add_zero] at h; rw [h]; exact ht.1
  · have h := step 1 (by omega); rw [show 14 + 4 * i = 13 + 4 * i + 1 by omega, h]; exact ht.2.1
  · have h := step 2 (by omega); rw [show 15 + 4 * i = 13 + 4 * i + 2 by omega, h]; exact ht.2.2.1
  · have h := step 3 (by omega); rw [show 16 + 4 * i = 13 + 4 * i + 3 by omega, h]; exact ht.2.2.2

theorem nssRules_g0 (k : Nat) :
    (nssStaircaseRules k)[13 + 4 * k]? = some (.cat 2 (nssIdxA k) (some (Dyad.ofInt 16, Dyad.ofInt 34))) := by
  unfold nssStaircaseRules
  have hlen := nssTrainRules_length k
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_singleton, nssBaseRules_length, hlen]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append, nssBaseRules_length, hlen]; omega)]
  have h0 : 13 + 4 * k - (nssBaseRules ++ nssTrainRules k).length = 0 := by
    simp only [List.length_append, nssBaseRules_length, hlen]; omega
  rw [h0]; rfl

theorem nssRules_sq (k j : Nat) (hj : j < k) :
    (nssStaircaseRules k)[14 + 4 * k + j]? = some (.comp (13 + 4 * k + j) (13 + 4 * k + j)) := by
  unfold nssStaircaseRules
  have hlen := nssTrainRules_length k
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton, nssBaseRules_length, hlen]; omega)]
  have hsub : 14 + 4 * k + j - (nssBaseRules ++ nssTrainRules k ++ [CompDagRule.cat 2 (nssIdxA k) (some (Dyad.ofInt 16, Dyad.ofInt 34))]).length = j := by
    simp only [List.length_append, List.length_singleton, nssBaseRules_length, hlen]; omega
  rw [hsub]
  exact getElem?_nssSqRules_eq (13 + 4 * k) k j hj

theorem nssStaircaseRules_wf (k : Nat) : CompDagIdxWF (nssStaircaseRules k) := by
  intro idx hidx
  have hlen := nssStaircaseRules_length k
  have hsome : (nssStaircaseRules k)[idx]? = some ((nssStaircaseRules k)[idx]'hidx) :=
    List.getElem?_eq_getElem hidx
  by_cases h0 : idx < 13
  · have hb := nssRules_base k idx h0
    rw [hsome, List.getElem?_eq_getElem (by rw [nssBaseRules_length]; exact h0)] at hb
    injection hb with hrule
    rw [hrule]
    have hbase : ∀ m : Nat, (hm : m < nssBaseRules.length) → CompDagRule.idxWF m (nssBaseRules[m]'hm) := by
      intro m hm
      match m, hm with
      | 0, _ => trivial
      | 1, _ => trivial
      | 2, _ => exact ⟨by omega, by omega⟩
      | 3, _ => trivial
      | 4, _ => trivial
      | 5, _ => trivial
      | 6, _ => exact ⟨by omega, by omega⟩
      | 7, _ => exact ⟨by omega, by omega⟩
      | 8, _ => trivial
      | 9, _ => trivial
      | 10, _ => trivial
      | 11, _ => exact ⟨by omega, by omega⟩
      | 12, _ => exact ⟨by omega, by omega⟩
      | _ + 13, hm => exact False.elim (by rw [nssBaseRules_length] at hm; omega)
    exact hbase idx (by rw [nssBaseRules_length]; exact h0)
  · by_cases h1 : idx < 13 + 4 * k
    · let i := (idx - 13) / 4
      have hi : i < k := by omega
      have ht := nssRules_train k i hi
      match hr : (idx - 13) % 4 with
      | 0 =>
        have hix : idx = 13 + 4 * i := by omega
        have heq := ht.1; rw [← hix, hsome] at heq; injection heq with hrule; rw [hrule]
        have := nssIdxB_lt i; unfold CompDagRule.idxWF; omega
      | 1 =>
        have hix : idx = 14 + 4 * i := by omega
        have heq := ht.2.1; rw [← hix, hsome] at heq; injection heq with hrule; rw [hrule]
        have := nssIdxA_lt i; unfold CompDagRule.idxWF; exact ⟨by omega, by omega⟩
      | 2 =>
        have hix : idx = 15 + 4 * i := by omega
        have heq := ht.2.2.1; rw [← hix, hsome] at heq; injection heq with hrule; rw [hrule]
        have := nssIdxA_lt i; unfold CompDagRule.idxWF; omega
      | 3 =>
        have hix : idx = 16 + 4 * i := by omega
        have heq := ht.2.2.2; rw [← hix, hsome] at heq; injection heq with hrule; rw [hrule]
        have := nssIdxB_lt i; unfold CompDagRule.idxWF; exact ⟨by omega, by omega⟩
      | _ + 4 => exact False.elim (by omega)
    · by_cases h2 : idx = 13 + 4 * k
      · have hg := nssRules_g0 k; rw [← h2, hsome] at hg; injection hg with hrule; rw [hrule]
        have := nssIdxA_lt k; unfold CompDagRule.idxWF; exact ⟨by omega, by omega⟩
      · let j := idx - (14 + 4 * k)
        have hj : j < k := by omega
        have hix : idx = 14 + 4 * k + j := by omega
        have hsq := nssRules_sq k j hj; rw [← hix, hsome] at hsq; injection hsq with hrule; rw [hrule]
        unfold CompDagRule.idxWF; exact ⟨by omega, by omega⟩

/-- **Tier-4 Non-Self-Similar `CompDAG` (`nonSelfSimilarStaircase k`)** (`5 * k + 14` nodes). -/
def nonSelfSimilarStaircase (k : Nat) : CompDAG where
  rules := nssStaircaseRules k
  root := 13 + 5 * k
  hroot := by rw [nssStaircaseRules_length]; omega
  wfIdx := nssStaircaseRules_wf k

-- -----------------------------------------------------------------------------
-- 3.4  Exact Base Cells `C_A`, `C_B`, `head`, & Thue-Morse Shell Formula
-- -----------------------------------------------------------------------------

theorem evalNode_nss_head (k : Nat) (x : Dyad) :
    evalNode (nssStaircaseRules k) 2 x =
      if x.leBool (Dyad.ofInt 1) then x.scalePow2 2
      else if (x.sub (Dyad.ofInt 1)).leBool (Dyad.ofInt 15) then
        (Dyad.ofInt 4).add ((x.sub (Dyad.ofInt 1)).scalePow2 1)
      else (Dyad.ofInt 4).add (((Dyad.ofInt 15).scalePow2 1).add ((x.sub (Dyad.ofInt 1)).sub (Dyad.ofInt 15))) := by
  have hwf := nssStaircaseRules_wf k
  rw [evalNode_cat hwf (nssRules_base k 2 (by omega)) (by omega) (by omega)]
  rw [evalNode_leaf (nssRules_base k 0 (by omega)), evalNode_leaf (nssRules_base k 1 (by omega))]
  by_cases h1 : x.leBool (Dyad.ofInt 1) = true
  · rw [if_pos h1, if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (x.sub (Dyad.ofInt 1)).leBool (Dyad.ofInt 15) = true
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

theorem evalNode_nss_head_16 (k : Nat) :
    evalNode (nssStaircaseRules k) 2 (Dyad.ofInt 16) = Dyad.ofInt 34 := by
  rw [evalNode_nss_head]; decide

theorem evalNode_nss_A0 (k : Nat) (x : Dyad) :
    evalNode (nssStaircaseRules k) 7 x =
      if x.leBool (Dyad.ofInt 4) then x.scalePow2 1
      else if (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 4) then
        (Dyad.ofInt 8).add ((x.sub (Dyad.ofInt 4)).scalePow2 2)
      else if ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) then
        (Dyad.ofInt 8).add ((Dyad.ofInt 16).add (((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).scalePow2 0))
      else
        (Dyad.ofInt 8).add ((Dyad.ofInt 16).add (((Dyad.ofInt 8).scalePow2 0).add
          (((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)))) := by
  have hwf := nssStaircaseRules_wf k
  rw [evalNode_cat hwf (nssRules_base k 7 (by omega)) (by omega) (by omega)]
  rw [evalNode_leaf (nssRules_base k 3 (by omega))]
  rw [evalNode_cat hwf (nssRules_base k 6 (by omega)) (by omega) (by omega)]
  rw [evalNode_leaf (nssRules_base k 4 (by omega)), evalNode_leaf (nssRules_base k 5 (by omega))]
  by_cases h1 : x.leBool (Dyad.ofInt 4) = true
  · rw [if_pos h1, if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 4) = true
    · rw [if_pos h2, if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) = true
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]

theorem evalNode_nss_B0 (k : Nat) (x : Dyad) :
    evalNode (nssStaircaseRules k) 12 x =
      if x.leBool (Dyad.ofInt 4) then x.scalePow2 1
      else if (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) then
        (Dyad.ofInt 8).add ((x.sub (Dyad.ofInt 4)).scalePow2 0)
      else if ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).leBool (Dyad.ofInt 4) then
        (Dyad.ofInt 8).add ((Dyad.ofInt 8).add (((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).scalePow2 2))
      else
        (Dyad.ofInt 8).add ((Dyad.ofInt 8).add (((Dyad.ofInt 4).scalePow2 2).add
          (((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).sub (Dyad.ofInt 4)))) := by
  have hwf := nssStaircaseRules_wf k
  rw [evalNode_cat hwf (nssRules_base k 12 (by omega)) (by omega) (by omega)]
  rw [evalNode_leaf (nssRules_base k 8 (by omega))]
  rw [evalNode_cat hwf (nssRules_base k 11 (by omega)) (by omega) (by omega)]
  rw [evalNode_leaf (nssRules_base k 9 (by omega)), evalNode_leaf (nssRules_base k 10 (by omega))]
  by_cases h1 : x.leBool (Dyad.ofInt 4) = true
  · rw [if_pos h1, if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) = true
    · rw [if_pos h2, if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).leBool (Dyad.ofInt 4) = true
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]

/-- Exact Thue-Morse shell evaluation for BOTH `A_i` and `B_i` (`∀ i ≤ k`, `m < 2^i`, `0 < x ≤ 16`)! -/
theorem evalNode_nssAB_shell (k : Nat) :
    ∀ i : Nat, i ≤ k →
      ∀ (m : Nat) (x : Dyad), m < 2 ^ i → Dyad.lt Dyad.zero x → Dyad.le x (Dyad.ofInt 16) →
        let arg := (Dyad.ofInt (16 * (pow2Int m - 1))).add (x.scalePow2 (m : Int))
        let baseY := Dyad.ofInt (32 * (pow2Int m - 1))
        evalNode (nssStaircaseRules k) (nssIdxA i) arg =
          baseY.add ((if thueMorse m then evalNode (nssStaircaseRules k) 12 x
                      else evalNode (nssStaircaseRules k) 7 x).scalePow2 (m : Int)) ∧
        evalNode (nssStaircaseRules k) (nssIdxB i) arg =
          baseY.add ((if thueMorse m then evalNode (nssStaircaseRules k) 7 x
                      else evalNode (nssStaircaseRules k) 12 x).scalePow2 (m : Int)) := by
  intro i
  induction i with
  | zero =>
    intro _ m x hm _ _
    have hm0 : m = 0 := by omega
    subst hm0
    have h0 : (16 * (pow2Int 0 - 1) : Int) = 0 := by rw [pow2Int_zero]; omega
    have h0b : (32 * (pow2Int 0 - 1) : Int) = 0 := by rw [pow2Int_zero]; omega
    dsimp only [nssIdxA, nssIdxB]
    rw [h0, h0b, thueMorse_zero]
    simp only [Bool.false_eq_true, ite_false]
    have harg_veq : ((Dyad.ofInt 0).add (x.scalePow2 0)).valEq x := by
      refine Dyad.valEq_trans (Dyad.add_valEq_raw _ _) ?_
      have hsc := Dyad.scalePow2_valEq_pos x 0
      simp only [Int.ofNat_zero] at hsc
      unfold Dyad.valEq at hsc ⊢; unfold Dyad.ofInt; dsimp only at hsc ⊢
      rw [pow2Int_zero, Int.mul_one] at hsc
      rw [pow2Int_zero, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.zero_add]
      exact hsc
    have hA_canon : (evalNode (nssStaircaseRules k) 7 x).IsCanon := by
      rw [evalNode_nss_A0]
      split
      · exact Dyad.scalePow2_isCanon ..
      · split
        · exact Dyad.add_isCanon ..
        · split <;> exact Dyad.add_isCanon ..
    have hB_canon : (evalNode (nssStaircaseRules k) 12 x).IsCanon := by
      rw [evalNode_nss_B0]
      split
      · exact Dyad.scalePow2_isCanon ..
      · split
        · exact Dyad.add_isCanon ..
        · split <;> exact Dyad.add_isCanon ..
    have harg_eq_A : evalNode (nssStaircaseRules k) 7 ((Dyad.ofInt 0).add (x.scalePow2 0)) =
                     evalNode (nssStaircaseRules k) 7 x := by
      rw [evalNode_nss_A0, evalNode_nss_A0]
      have hiff1 : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4) = x.leBool (Dyad.ofInt 4) := by
        by_cases hx : x.leBool (Dyad.ofInt 4) = true
        · rw [hx, (Dyad.leBool_eq_true ..).mpr ((Dyad.valEq_congr_le harg_veq (Dyad.valEq_refl _)).mpr ((Dyad.leBool_eq_true ..).mp hx))]
        · have hxF : x.leBool (Dyad.ofInt 4) = false := by cases h : x.leBool (Dyad.ofInt 4) <;> simp_all
          have haF : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4) = false := by
            cases h : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4)
            · rfl
            · exfalso; exact hx ((Dyad.leBool_eq_true ..).mpr ((Dyad.valEq_congr_le harg_veq (Dyad.valEq_refl _)).mp ((Dyad.leBool_eq_true ..).mp h)))
          rw [haF, hxF]
      have hsub1 : (((Dyad.ofInt 0).add (x.scalePow2 0)).sub (Dyad.ofInt 4)).valEq (x.sub (Dyad.ofInt 4)) := by
        unfold Dyad.sub; exact Dyad.add_valEq_congr harg_veq (Dyad.valEq_refl _)
      have hsub1_eq : ((Dyad.ofInt 0).add (x.scalePow2 0)).sub (Dyad.ofInt 4) = x.sub (Dyad.ofInt 4) :=
        Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.sub_isCanon ..) hsub1
      rw [hiff1, hsub1_eq]
      by_cases h : x.leBool (Dyad.ofInt 4) = true
      · rw [if_pos h, if_pos h]; exact Dyad.scalePow2_eq_of_valEq harg_veq 1
      · rw [if_neg h, if_neg h]
    have harg_eq_B : evalNode (nssStaircaseRules k) 12 ((Dyad.ofInt 0).add (x.scalePow2 0)) =
                     evalNode (nssStaircaseRules k) 12 x := by
      rw [evalNode_nss_B0, evalNode_nss_B0]
      have hiff1 : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4) = x.leBool (Dyad.ofInt 4) := by
        by_cases hx : x.leBool (Dyad.ofInt 4) = true
        · rw [hx, (Dyad.leBool_eq_true ..).mpr ((Dyad.valEq_congr_le harg_veq (Dyad.valEq_refl _)).mpr ((Dyad.leBool_eq_true ..).mp hx))]
        · have hxF : x.leBool (Dyad.ofInt 4) = false := by cases h : x.leBool (Dyad.ofInt 4) <;> simp_all
          have haF : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4) = false := by
            cases h : ((Dyad.ofInt 0).add (x.scalePow2 0)).leBool (Dyad.ofInt 4)
            · rfl
            · exfalso; exact hx ((Dyad.leBool_eq_true ..).mpr ((Dyad.valEq_congr_le harg_veq (Dyad.valEq_refl _)).mp ((Dyad.leBool_eq_true ..).mp h)))
          rw [haF, hxF]
      have hsub1 : (((Dyad.ofInt 0).add (x.scalePow2 0)).sub (Dyad.ofInt 4)).valEq (x.sub (Dyad.ofInt 4)) := by
        unfold Dyad.sub; exact Dyad.add_valEq_congr harg_veq (Dyad.valEq_refl _)
      have hsub1_eq : ((Dyad.ofInt 0).add (x.scalePow2 0)).sub (Dyad.ofInt 4) = x.sub (Dyad.ofInt 4) :=
        Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.sub_isCanon ..) hsub1
      rw [hiff1, hsub1_eq]
      by_cases h : x.leBool (Dyad.ofInt 4) = true
      · rw [if_pos h, if_pos h]; exact Dyad.scalePow2_eq_of_valEq harg_veq 1
      · rw [if_neg h, if_neg h]
    simp only [Int.ofNat_zero]
    constructor
    · rw [harg_eq_A, Dyad.scalePow2_zero_eq hA_canon, show Dyad.ofInt 0 = Dyad.zero from rfl, Dyad.zero_add _ hA_canon]
    · rw [harg_eq_B, Dyad.scalePow2_zero_eq hB_canon, show Dyad.ofInt 0 = Dyad.zero from rfl, Dyad.zero_add _ hB_canon]
  | succ i ih =>
    intro hi_le m x hm hx0 hx16
    have hwf := nssStaircaseRules_wf k
    have ht := nssRules_train k i (by omega)
    have hA_lt := nssIdxA_lt i
    have hB_lt := nssIdxB_lt i
    let arg := (Dyad.ofInt (16 * (pow2Int m - 1))).add (x.scalePow2 (m : Int))
    let w_i := Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))
    let h_i := Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))
    have hcatA : evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) arg =
        if arg.leBool w_i then evalNode (nssStaircaseRules k) (nssIdxA i) arg
        else h_i.add (evalNode (nssStaircaseRules k) (13 + 4 * i) (arg.sub w_i)) :=
      evalNode_cat hwf ht.2.1 (by omega) (by omega) arg
    have hcatB : evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) arg =
        if arg.leBool w_i then evalNode (nssStaircaseRules k) (nssIdxB i) arg
        else h_i.add (evalNode (nssStaircaseRules k) (15 + 4 * i) (arg.sub w_i)) :=
      evalNode_cat hwf ht.2.2.2 (by omega) (by omega) arg
    by_cases hmlt : m < 2 ^ i
    · -- Left half: `arg ≤ w_i`!
      have harg_le_w : Dyad.le arg w_i := by
        have h1 : Dyad.le (x.scalePow2 (m : Int)) ((Dyad.ofInt 16).scalePow2 (m : Int)) :=
          Dyad.le_scalePow2_of_le hx16 (m : Int)
        have h2 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt (16 * (pow2Int m - 1)))) h1
        rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt] at h2
        refine Dyad.le_trans h2 ?_
        dsimp only [w_i]; unfold Dyad.le Dyad.ofInt; dsimp only
        have hm1 : pow2Int (m + 1) ≤ pow2Int (2 ^ i) := pow2Int_mono (by omega)
        rw [pow2Int_succ] at hm1
        rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      have hleB : arg.leBool w_i = true := (Dyad.leBool_eq_true ..).mpr harg_le_w
      dsimp only
      change evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) arg = _ ∧
             evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) arg = _
      rw [hcatA, hcatB, if_pos hleB, if_pos hleB]
      exact ih (by omega) m x hmlt hx0 hx16
    · -- Right half: `2^i ≤ m < 2^{i+1}`, write `m = 2^i + m'` (`m' < 2^i`), `tm(m) = !tm(m')`!
      let m' := m - 2 ^ i
      have hm_eq : m = 2 ^ i + m' := by omega
      have hm'_lt : m' < 2 ^ i := by
        have : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
        omega
      have hw_lt_arg : Dyad.lt w_i arg := by
        have hpos : Dyad.lt Dyad.zero (x.scalePow2 (m : Int)) := by
          refine (Dyad.valEq_congr_lt (Dyad.valEq_refl Dyad.zero) (Dyad.scalePow2_valEq_pos x m)).mpr ?_
          unfold Dyad.lt at hx0 ⊢; unfold Dyad.zero at hx0 ⊢; dsimp only at hx0 ⊢
          rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hx0 ⊢
          exact Int.mul_pos hx0 (pow2Int_pos m)
        have hle_base : Dyad.le w_i (Dyad.ofInt (16 * (pow2Int m - 1))) := by
          dsimp only [w_i]; unfold Dyad.le Dyad.ofInt; dsimp only
          have := pow2Int_mono (show 2 ^ i ≤ m by omega)
          rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
        have hadd_lt : Dyad.lt (Dyad.ofInt (16 * (pow2Int m - 1))) arg := by
          have hr := Dyad.add_valEq_raw (Dyad.ofInt (16 * (pow2Int m - 1))) (x.scalePow2 (m : Int))
          refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) hr).mpr ?_
          unfold Dyad.lt at hpos ⊢; unfold Dyad.zero at hpos; unfold Dyad.ofInt; dsimp only at hpos ⊢
          rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hpos
          rw [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
        exact Dyad.lt_of_le_of_lt hle_base hadd_lt
      have hnot_le : arg.leBool w_i ≠ true := fun h =>
        Dyad.lt_irrefl w_i (Dyad.lt_of_lt_of_le hw_lt_arg ((Dyad.leBool_eq_true ..).mp h))
      -- Compute `arg - w_i = 2^{2^i} * arg'` where `arg' = 16*(2^{m'} - 1) + x * 2^{m'}`!
      let arg' := (Dyad.ofInt (16 * (pow2Int m' - 1))).add (x.scalePow2 (m' : Int))
      have hsub_eq : arg.sub w_i = arg'.scalePow2 (pow2Int i) := by
        refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.scalePow2_isCanon ..) ?_
        have hpow_m : pow2Int m = pow2Int (2 ^ i) * pow2Int m' := by rw [hm_eq, pow2Int_add]
        have hsc_x : (x.scalePow2 (m : Int)) = (x.scalePow2 (m' : Int)).scalePow2 (pow2Int i) := by
          rw [Dyad.scalePow2_add]
          have he : (m' : Int) + pow2Int i = (m : Int) := by unfold pow2Int; omega
          rw [he]
        have hrhs : arg'.scalePow2 (pow2Int i) =
            (Dyad.ofInt (16 * (pow2Int m' - 1) * pow2Int (2 ^ i))).add (x.scalePow2 (m : Int)) := by
          dsimp only [arg']
          rw [Dyad.add_scalePow2, ← hsc_x]
          change ((Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int)).add _ = _
          rw [Dyad.ofInt_scalePow2_nat]
        rw [hrhs]
        have hsplit : (Dyad.ofInt (16 * (pow2Int m - 1))).sub w_i =
                      Dyad.ofInt (16 * (pow2Int m' - 1) * pow2Int (2 ^ i)) := by
          dsimp only [w_i]; rw [Dyad.ofInt_sub_ofInt]
          congr 1; rw [hpow_m, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul]
          have e1 : 16 * (pow2Int (2 ^ i) * pow2Int m') = 16 * pow2Int m' * pow2Int (2 ^ i) := by ac_rfl
          omega
        have hassoc : (arg.sub w_i).valEq (((Dyad.ofInt (16 * (pow2Int m - 1))).sub w_i).add (x.scalePow2 (m : Int))) := by
          dsimp only [arg]
          unfold Dyad.sub
          rw [Dyad.add_comm (Dyad.ofInt (16 * (pow2Int m - 1))) (x.scalePow2 (m : Int)), Dyad.add_assoc,
              Dyad.add_comm (x.scalePow2 (m : Int))]
          exact Dyad.valEq_refl _
        rw [hsplit] at hassoc; exact hassoc
      have harg'_le_wi : Dyad.le arg' w_i := by
        have h1 : Dyad.le (x.scalePow2 (m' : Int)) ((Dyad.ofInt 16).scalePow2 (m' : Int)) :=
          Dyad.le_scalePow2_of_le hx16 (m' : Int)
        have h2 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt (16 * (pow2Int m' - 1)))) h1
        rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt] at h2
        refine Dyad.le_trans h2 ?_
        dsimp only [w_i]; unfold Dyad.le Dyad.ofInt; dsimp only
        have hm1 : pow2Int (m' + 1) ≤ pow2Int (2 ^ i) := pow2Int_mono (by omega)
        rw [pow2Int_succ] at hm1
        rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      have hsub_le_ws : (arg.sub w_i).leBool (w_i.scalePow2 (pow2Int i)) = true := by
        rw [Dyad.leBool_eq_true, hsub_eq]
        exact Dyad.le_scalePow2_of_le harg'_le_wi (pow2Int i)
      have harg'_canon : arg'.IsCanon := Dyad.add_isCanon ..
      have hunscale : (arg.sub w_i).scalePow2 (-pow2Int i) = arg' := by
        rw [hsub_eq, Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq harg'_canon]
      have htm_flip : thueMorse m = !(thueMorse m') := by
        rw [hm_eq]; exact thueMorse_pow2_add i m' hm'_lt
      have hih := ih (by omega) m' x hm'_lt hx0 hx16
      have hshA := evalNode_shift hwf ht.1 (by omega) (arg.sub w_i)
      have hshB := evalNode_shift hwf ht.2.2.1 (by omega) (arg.sub w_i)
      have hpow_m : pow2Int m = pow2Int (2 ^ i) * pow2Int m' := by rw [hm_eq, pow2Int_add]
      have hsum_y : h_i.add ((Dyad.ofInt (32 * (pow2Int m' - 1))).scalePow2 (pow2Int i)) =
                    Dyad.ofInt (32 * (pow2Int m - 1)) := by
        dsimp only [h_i]
        change (Dyad.ofInt _).add ((Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int)) = _
        rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]
        congr 1; rw [hpow_m, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul]
        have e1 : 32 * (pow2Int (2 ^ i) * pow2Int m') = 32 * pow2Int m' * pow2Int (2 ^ i) := by ac_rfl
        omega
      have hexp_m : (m' : Int) + pow2Int i = (m : Int) := by unfold pow2Int; omega
      dsimp only
      change evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) arg = _ ∧
             evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) arg = _
      constructor
      · rw [hcatA, if_neg hnot_le, hshA, if_pos hsub_le_ws, hunscale, hih.2, Int.add_zero]
        rw [Dyad.add_scalePow2, Dyad.scalePow2_add, hexp_m, ← Dyad.add_assoc, hsum_y, htm_flip]
        cases thueMorse m' <;> rfl
      · rw [hcatB, if_neg hnot_le, hshB, if_pos hsub_le_ws, hunscale, hih.1, Int.add_zero]
        rw [Dyad.add_scalePow2, Dyad.scalePow2_add, hexp_m, ← Dyad.add_assoc, hsum_y, htm_flip]
        cases thueMorse m' <;> rfl

/-- Exact shell formula for `g_0 = cat(head(16, 34), A_k)` on shell `m` (`0 ≤ m < 2^k`, `0 < x ≤ 16`)! -/
theorem evalNode_nssG0_shell (k : Nat) {m : Nat} (hm : m < 2 ^ k)
    {x : Dyad} (hx0 : Dyad.lt Dyad.zero x) (hx16 : Dyad.le x (Dyad.ofInt 16)) :
    let y := ((Dyad.ofInt 16).add x).scalePow2 (m : Int)
    evalNode (nssStaircaseRules k) (13 + 4 * k) y =
      (Dyad.ofInt (32 * pow2Int m + 2)).add
        ((if thueMorse m then evalNode (nssStaircaseRules k) 12 x
          else evalNode (nssStaircaseRules k) 7 x).scalePow2 (m : Int)) := by
  have hwf := nssStaircaseRules_wf k
  have hg0 := nssRules_g0 k
  have hA_lt := nssIdxA_lt k
  let y := ((Dyad.ofInt 16).add x).scalePow2 (m : Int)
  have h16_lt_y : Dyad.lt (Dyad.ofInt 16) y := by
    have h16_lt : Dyad.lt (Dyad.ofInt 16) ((Dyad.ofInt 16).add x) := by
      refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.add_valEq_raw _ x)).mpr ?_
      unfold Dyad.lt at hx0 ⊢; unfold Dyad.zero at hx0; unfold Dyad.ofInt; dsimp only at hx0 ⊢
      rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hx0
      rw [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hsc_ge : Dyad.le ((Dyad.ofInt 16).add x) y := by
      dsimp only [y]
      refine (Dyad.valEq_congr_le (Dyad.valEq_refl _) (Dyad.scalePow2_valEq_pos _ m)).mpr ?_
      unfold Dyad.le; dsimp only
      have hpos : Dyad.lt Dyad.zero ((Dyad.ofInt 16).add x) :=
        Dyad.lt_trans (by decide) h16_lt
      unfold Dyad.lt Dyad.zero at hpos; dsimp only at hpos
      rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hpos
      have hm1 : 1 ≤ pow2Int m := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := m) (by omega); omega
      have hmul := Int.mul_le_mul_of_nonneg_left hm1 (by omega : 0 ≤ ((Dyad.ofInt 16).add x).num)
      rw [Int.mul_one] at hmul
      exact Int.mul_le_mul_of_nonneg_right hmul (by have := pow2Int_pos ((Dyad.ofInt 16).add x).exp; omega)
    exact Dyad.lt_of_lt_of_le h16_lt hsc_ge
  have hnot_le : y.leBool (Dyad.ofInt 16) ≠ true := fun h =>
    Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le h16_lt_y ((Dyad.leBool_eq_true ..).mp h))
  dsimp only
  change evalNode (nssStaircaseRules k) (13 + 4 * k) y = _
  rw [evalNode_cat hwf hg0 (by omega) (by omega), if_neg hnot_le]
  have hsub_eq : y.sub (Dyad.ofInt 16) = (Dyad.ofInt (16 * (pow2Int m - 1))).add (x.scalePow2 (m : Int)) := by
    dsimp only [y]
    rw [Dyad.add_scalePow2, Dyad.ofInt_scalePow2_nat]
    unfold Dyad.sub
    rw [Dyad.add_comm (Dyad.ofInt (16 * pow2Int m)) (x.scalePow2 (m : Int)), Dyad.add_assoc,
        Dyad.add_comm (x.scalePow2 (m : Int))]
    have h1 : (Dyad.ofInt (16 * pow2Int m)).add (Dyad.ofInt 16).neg = Dyad.ofInt (16 * (pow2Int m - 1)) := by
      change (Dyad.ofInt (16 * pow2Int m)).sub (Dyad.ofInt 16) = _
      rw [Dyad.ofInt_sub_ofInt]; congr 1; omega
    rw [h1]
  rw [hsub_eq]
  have hsh := (evalNode_nssAB_shell k k (Nat.le_refl k) m x hm hx0 hx16).1
  rw [hsh, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]
  have heq32 : (34 + 32 * (pow2Int m - 1) : Int) = 32 * pow2Int m + 2 := by omega
  rw [heq32]

/-- Exact evaluation of `g_0` past the end of `A_k` (`x > 16 * 2^{2^k}`): `g_0(x) = x + 16 * 2^{2^k} + 2`! -/
theorem evalNode_nssAB_past_end (k : Nat) :
    ∀ i : Nat, i ≤ k →
      ∀ x : Dyad, Dyad.lt (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) x →
        evalNode (nssStaircaseRules k) (nssIdxA i) x =
          (Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).add (x.sub (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1)))) ∧
        evalNode (nssStaircaseRules k) (nssIdxB i) x =
          (Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).add (x.sub (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1)))) := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    have h16 : (16 * (pow2Int (2 ^ 0) - 1) : Int) = 16 := by rfl
    have h32 : (32 * (pow2Int (2 ^ 0) - 1) : Int) = 32 := by rfl
    rw [h16] at hx ⊢; rw [h32]
    dsimp only [nssIdxA, nssIdxB]
    have hnot4 : x.leBool (Dyad.ofInt 4) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_trans (by decide : Dyad.lt (Dyad.ofInt 4) (Dyad.ofInt 16))
        (Dyad.lt_of_lt_of_le hx ((Dyad.leBool_eq_true ..).mp h)))
    have hsub4_gt12 : Dyad.lt (Dyad.ofInt 12) (x.sub (Dyad.ofInt 4)) := by
      refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.sub_valEq_raw x (Dyad.ofInt 4))).mpr ?_
      unfold Dyad.lt at hx ⊢; unfold Dyad.ofInt at hx ⊢; dsimp only at hx ⊢
      rw [pow2Int_zero, Int.mul_one] at hx
      rw [Nat.add_zero, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hnot_s4_4 : (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 4) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_trans (by decide : Dyad.lt (Dyad.ofInt 4) (Dyad.ofInt 12))
        (Dyad.lt_of_lt_of_le hsub4_gt12 ((Dyad.leBool_eq_true ..).mp h)))
    have hnot_s4_8 : (x.sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_trans (by decide : Dyad.lt (Dyad.ofInt 8) (Dyad.ofInt 12))
        (Dyad.lt_of_lt_of_le hsub4_gt12 ((Dyad.leBool_eq_true ..).mp h)))
    have hsub8_gt8 : Dyad.lt (Dyad.ofInt 8) ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)) := by
      have hs8 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).valEq (x.sub (Dyad.ofInt 8)) := by
        unfold Dyad.sub; rw [Dyad.add_assoc]
        have hnn : (Dyad.ofInt 4).neg.add (Dyad.ofInt 4).neg = (Dyad.ofInt 8).neg := by decide
        rw [hnn]; exact Dyad.valEq_refl _
      refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.valEq_trans hs8 (Dyad.sub_valEq_raw x (Dyad.ofInt 8)))).mpr ?_
      unfold Dyad.lt at hx ⊢; unfold Dyad.ofInt at hx ⊢; dsimp only at hx ⊢
      rw [pow2Int_zero, Int.mul_one] at hx
      rw [Nat.add_zero, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hnot_s8_8 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 4)).leBool (Dyad.ofInt 8) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hsub8_gt8 ((Dyad.leBool_eq_true ..).mp h))
    have hsub12_gt4 : Dyad.lt (Dyad.ofInt 4) ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)) := by
      have hs12 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).valEq (x.sub (Dyad.ofInt 12)) := by
        unfold Dyad.sub; rw [Dyad.add_assoc]
        have hnn : (Dyad.ofInt 4).neg.add (Dyad.ofInt 8).neg = (Dyad.ofInt 12).neg := by decide
        rw [hnn]; exact Dyad.valEq_refl _
      refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.valEq_trans hs12 (Dyad.sub_valEq_raw x (Dyad.ofInt 12)))).mpr ?_
      unfold Dyad.lt at hx ⊢; unfold Dyad.ofInt at hx ⊢; dsimp only at hx ⊢
      rw [pow2Int_zero, Int.mul_one] at hx
      rw [Nat.add_zero, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hnot_s12_4 : ((x.sub (Dyad.ofInt 4)).sub (Dyad.ofInt 8)).leBool (Dyad.ofInt 4) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hsub12_gt4 ((Dyad.leBool_eq_true ..).mp h))
    constructor
    · rw [evalNode_nss_A0, if_neg hnot4, if_neg hnot_s4_4, if_neg hnot_s8_8]
      rw [show (Dyad.ofInt 8).scalePow2 0 = Dyad.ofInt 8 by decide]
      rw [← Dyad.add_assoc, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt, Dyad.ofInt_add_ofInt]
      have h32eq : (8 + 16 + 8 : Int) = 32 := rfl
      rw [h32eq]; congr 1
      unfold Dyad.sub; rw [Dyad.add_assoc, Dyad.add_assoc]
      have h16n : (Dyad.ofInt 4).neg.add ((Dyad.ofInt 4).neg.add (Dyad.ofInt 8).neg) = (Dyad.ofInt 16).neg := by decide
      rw [h16n]
    · rw [evalNode_nss_B0, if_neg hnot4, if_neg hnot_s4_8, if_neg hnot_s12_4]
      rw [show (Dyad.ofInt 4).scalePow2 2 = Dyad.ofInt 16 by decide]
      rw [← Dyad.add_assoc, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt, Dyad.ofInt_add_ofInt]
      have h32eq : (8 + 8 + 16 : Int) = 32 := rfl
      rw [h32eq]; congr 1
      unfold Dyad.sub; rw [Dyad.add_assoc, Dyad.add_assoc]
      have h16n : (Dyad.ofInt 4).neg.add ((Dyad.ofInt 8).neg.add (Dyad.ofInt 4).neg) = (Dyad.ofInt 16).neg := by decide
      rw [h16n]
  | succ i ih =>
    intro hi_le x hx
    have hwf := nssStaircaseRules_wf k
    have ht := nssRules_train k i (by omega)
    have hA_lt := nssIdxA_lt i
    have hB_lt := nssIdxB_lt i
    let w_i := Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))
    let h_i := Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))
    have hpow2 : pow2Int (2 ^ (i + 1)) = pow2Int (2 ^ i) * pow2Int (2 ^ i) := by
      rw [← pow2Int_add, Nat.pow_succ]; congr 1; omega
    have hws_eq : w_i.scalePow2 (pow2Int i) =
                  Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i))) := by
      dsimp only [w_i]
      change (Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int) = _
      rw [Dyad.ofInt_scalePow2_nat]; congr 1; rw [hpow2]
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have e1 : 16 * (pow2Int (2 ^ i) * pow2Int (2 ^ i)) = 16 * pow2Int (2 ^ i) * pow2Int (2 ^ i) := by ac_rfl
      omega
    have hhs_eq : h_i.scalePow2 (pow2Int i + 0) =
                  Dyad.ofInt (32 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i))) := by
      rw [Int.add_zero]; dsimp only [h_i]
      change (Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int) = _
      rw [Dyad.ofInt_scalePow2_nat]; congr 1; rw [hpow2]
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have e1 : 32 * (pow2Int (2 ^ i) * pow2Int (2 ^ i)) = 32 * pow2Int (2 ^ i) * pow2Int (2 ^ i) := by ac_rfl
      omega
    have hwi_lt_x : Dyad.lt w_i x := by
      have hle : Dyad.le w_i (Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - 1))) := by
        dsimp only [w_i]; unfold Dyad.le Dyad.ofInt; dsimp only
        have hmono : pow2Int (2 ^ i) ≤ pow2Int (2 ^ (i + 1)) :=
          pow2Int_mono (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
        rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      exact Dyad.lt_of_le_of_lt hle hx
    have hnot_wi : x.leBool w_i ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hwi_lt_x ((Dyad.leBool_eq_true ..).mp h))
    have hws_lt_sub : Dyad.lt (w_i.scalePow2 (pow2Int i)) (x.sub w_i) := by
      rw [hws_eq]
      refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.sub_valEq_raw x w_i)).mpr ?_
      dsimp only [w_i]; unfold Dyad.lt at hx ⊢; unfold Dyad.ofInt at hx ⊢; dsimp only at hx ⊢
      simp only [Nat.add_zero, pow2Int_zero, Int.mul_one] at hx ⊢
      have h1 : (16 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i)) + 16 * (pow2Int (2 ^ i) - 1)) * pow2Int x.exp =
                16 * (pow2Int (2 ^ (i + 1)) - 1) * pow2Int x.exp := by congr 1; omega
      rw [Int.add_mul] at h1; omega
    have hnot_ws : (x.sub w_i).leBool (w_i.scalePow2 (pow2Int i)) ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hws_lt_sub ((Dyad.leBool_eq_true ..).mp h))
    have hcomb : h_i.add ((h_i.scalePow2 (pow2Int i + 0)).add ((x.sub w_i).sub (w_i.scalePow2 (pow2Int i)))) =
                 (Dyad.ofInt (32 * (pow2Int (2 ^ (i + 1)) - 1))).add
                   (x.sub (Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - 1)))) := by
      rw [hhs_eq, hws_eq, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]
      have hh : 32 * (pow2Int (2 ^ i) - 1) + 32 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i)) =
                32 * (pow2Int (2 ^ (i + 1)) - 1) := by omega
      rw [hh]; congr 1
      unfold Dyad.sub; rw [Dyad.add_assoc]
      have hn : w_i.neg.add (Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i)))).neg =
                (Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - 1))).neg := by
        dsimp only [w_i]
        refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.neg_isCanon ..) ?_
        have h1 := Dyad.add_valEq_congr (Dyad.neg_valEq_raw (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))))
          (Dyad.neg_valEq_raw (Dyad.ofInt (16 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i)))))
        have h2 := Dyad.add_valEq_raw ⟨-(16 * (pow2Int (2 ^ i) - 1)), 0⟩
          ⟨-(16 * (pow2Int (2 ^ (i + 1)) - pow2Int (2 ^ i))), 0⟩
        refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 (Dyad.valEq_symm (Dyad.valEq_trans (Dyad.neg_valEq_raw _) ?_)))
        unfold Dyad.valEq Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      rw [hn]
    dsimp only [nssIdxA, nssIdxB]
    constructor
    · rw [evalNode_cat hwf ht.2.1 (by omega) (by omega), if_neg hnot_wi,
          evalNode_shift hwf ht.1 (by omega), if_neg hnot_ws, hcomb]
    · rw [evalNode_cat hwf ht.2.2.2 (by omega) (by omega), if_neg hnot_wi,
          evalNode_shift hwf ht.2.2.1 (by omega), if_neg hnot_ws, hcomb]

theorem evalNode_nssG0_past_end (k : Nat) (x : Dyad)
    (hx : Dyad.lt (Dyad.ofInt (16 * pow2Int (2 ^ k))) x) :
    evalNode (nssStaircaseRules k) (13 + 4 * k) x =
      (Dyad.ofInt (32 * pow2Int (2 ^ k) + 2)).add (x.sub (Dyad.ofInt (16 * pow2Int (2 ^ k)))) := by
  have hwf := nssStaircaseRules_wf k
  have hA_lt := nssIdxA_lt k
  have h16_lt_x : Dyad.lt (Dyad.ofInt 16) x := by
    have hle : Dyad.le (Dyad.ofInt 16) (Dyad.ofInt (16 * pow2Int (2 ^ k))) := by
      unfold Dyad.le Dyad.ofInt; dsimp only
      have hp : 1 ≤ pow2Int (2 ^ k) := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := 2 ^ k) (by omega); omega
      rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    exact Dyad.lt_of_le_of_lt hle hx
  have hnot16 : x.leBool (Dyad.ofInt 16) ≠ true := fun h =>
    Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le h16_lt_x ((Dyad.leBool_eq_true ..).mp h))
  rw [evalNode_cat hwf (nssRules_g0 k) (by omega) (by omega), if_neg hnot16]
  have hsub_gt : Dyad.lt (Dyad.ofInt (16 * (pow2Int (2 ^ k) - 1))) (x.sub (Dyad.ofInt 16)) := by
    refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) (Dyad.sub_valEq_raw x (Dyad.ofInt 16))).mpr ?_
    unfold Dyad.lt at hx ⊢; unfold Dyad.ofInt at hx ⊢; dsimp only at hx ⊢
    rw [pow2Int_zero, Int.mul_one] at hx
    rw [Nat.add_zero, pow2Int_zero, Int.mul_one, Int.mul_one]
    have he : (16 * (pow2Int (2 ^ k) - 1) + 16) * pow2Int x.exp = 16 * pow2Int (2 ^ k) * pow2Int x.exp := by
      congr 1; omega
    rw [Int.add_mul] at he; omega
  rw [(evalNode_nssAB_past_end k k (Nat.le_refl k) (x.sub (Dyad.ofInt 16)) hsub_gt).1]
  rw [← Dyad.add_assoc, Dyad.ofInt_add_ofInt]
  have h32 : (34 + 32 * (pow2Int (2 ^ k) - 1) : Int) = 32 * pow2Int (2 ^ k) + 2 := by omega
  rw [h32]; congr 1
  unfold Dyad.sub; rw [Dyad.add_assoc]
  have hn : (Dyad.ofInt 16).neg.add (Dyad.ofInt (16 * (pow2Int (2 ^ k) - 1))).neg =
            (Dyad.ofInt (16 * pow2Int (2 ^ k))).neg := by
    refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.neg_isCanon ..) ?_
    have h1 := Dyad.add_valEq_congr (Dyad.neg_valEq_raw (Dyad.ofInt 16))
      (Dyad.neg_valEq_raw (Dyad.ofInt (16 * (pow2Int (2 ^ k) - 1))))
    have h2 := Dyad.add_valEq_raw ⟨-16, 0⟩ ⟨-(16 * (pow2Int (2 ^ k) - 1)), 0⟩
    refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 (Dyad.valEq_symm (Dyad.valEq_trans (Dyad.neg_valEq_raw _) ?_)))
    unfold Dyad.valEq Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
  rw [hn]

-- -----------------------------------------------------------------------------
-- 3.5  Exact Closed-Form Orbit `x_m = 19 * 2^m - 2` & Tier 1-3 + 3.5 Proofs!
-- -----------------------------------------------------------------------------

def nssOrbitPt (m : Nat) : Dyad := Dyad.ofInt (19 * pow2Int m - 2)

theorem evalNode_nssG0_at_orbitPt (k : Nat) {m : Nat} (hm : m < 2 ^ k) :
    evalNode (nssStaircaseRules k) (13 + 4 * k) (nssOrbitPt m) = nssOrbitPt (m + 1) := by
  let x : Dyad := ⟨3 * pow2Int m - 2, m⟩
  have hpm := pow2Int_pos m
  have hpm1 : 1 ≤ pow2Int m := by omega
  have hx0 : Dyad.lt Dyad.zero x := by
    unfold Dyad.lt Dyad.zero x; dsimp only; rw [pow2Int_zero, Int.zero_mul, Int.mul_one]; omega
  have hx4 : Dyad.le x (Dyad.ofInt 4) := by
    unfold Dyad.le Dyad.ofInt x; dsimp only; rw [pow2Int_zero, Int.mul_one]; omega
  have hx16 : Dyad.le x (Dyad.ofInt 16) := Dyad.le_trans hx4 (by decide)
  have hy_eq : ((Dyad.ofInt 16).add x).scalePow2 (m : Int) = nssOrbitPt m := by
    refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.ofInt_isCanon _) ?_
    have h1 := Dyad.valEq_trans (Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw (Dyad.ofInt 16) x) (m : Int))
      (Dyad.scalePow2_valEq_pos ⟨16 * pow2Int m + (3 * pow2Int m - 2) * pow2Int 0, 0 + m⟩ m)
    refine Dyad.valEq_trans h1 ?_
    unfold Dyad.valEq nssOrbitPt Dyad.ofInt; dsimp only
    rw [pow2Int_zero, Nat.zero_add, Int.mul_one, Int.mul_one]
    have hnum : (16 * pow2Int m + (3 * pow2Int m - 2)) = 19 * pow2Int m - 2 := by omega
    rw [hnum]
  rw [← hy_eq, evalNode_nssG0_shell k hm hx0 hx16]
  have hx4B : x.leBool (Dyad.ofInt 4) = true := (Dyad.leBool_eq_true ..).mpr hx4
  have hA : evalNode (nssStaircaseRules k) 7 x = x.scalePow2 1 := by
    rw [evalNode_nss_A0, if_pos hx4B]
  have hB : evalNode (nssStaircaseRules k) 12 x = x.scalePow2 1 := by
    rw [evalNode_nss_B0, if_pos hx4B]
  have hif : (if thueMorse m then evalNode (nssStaircaseRules k) 12 x
              else evalNode (nssStaircaseRules k) 7 x) = x.scalePow2 1 := by
    cases thueMorse m <;> simp [hA, hB]
  rw [hif, Dyad.scalePow2_add]
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.ofInt_isCanon _) ?_
  have h1m : (1 : Int) + (m : Int) = ((m + 1 : Nat) : Int) := by omega
  rw [h1m]
  have hsc := Dyad.scalePow2_valEq_pos x (m + 1)
  have hadd := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.valEq_refl _) hsc)
    (Dyad.add_valEq_raw (Dyad.ofInt (32 * pow2Int m + 2)) ⟨x.num * pow2Int (m + 1), x.exp⟩)
  refine Dyad.valEq_trans hadd ?_
  unfold Dyad.valEq nssOrbitPt Dyad.ofInt x; dsimp only
  rw [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.mul_one, pow2Int_succ]
  rw [Int.sub_mul, Int.add_mul]
  have e0 : 32 * pow2Int m * pow2Int m = 32 * (pow2Int m * pow2Int m) := by ac_rfl
  have e1 : 3 * pow2Int m * (2 * pow2Int m) = 6 * (pow2Int m * pow2Int m) := by ac_rfl
  have e2 : 2 * (2 * pow2Int m) = 4 * pow2Int m := by omega
  have e3 : (19 * (2 * pow2Int m) - 2) * pow2Int m = 38 * (pow2Int m * pow2Int m) - 2 * pow2Int m := by
    rw [Int.sub_mul]; congr 1; ac_rfl
  rw [e0, e1, e2, e3]; omega

theorem nssStaircase_orbit_closed_form (k : Nat) :
    (∀ m : Nat, m ≤ 2 ^ k →
      iter (evalNode (nssStaircaseRules k) (13 + 4 * k)) m (Dyad.ofInt 17) = nssOrbitPt m) ∧
    (∀ j : Nat, j ≤ k →
      evalNode (nssStaircaseRules k) (13 + 4 * k + j) (Dyad.ofInt 17) =
        iter (evalNode (nssStaircaseRules k) (13 + 4 * k)) (2 ^ j) (Dyad.ofInt 17)) := by
  have h1 : ∀ m : Nat, m ≤ 2 ^ k →
      iter (evalNode (nssStaircaseRules k) (13 + 4 * k)) m (Dyad.ofInt 17) = nssOrbitPt m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      unfold iter; rw [ih (by omega)]
      exact evalNode_nssG0_at_orbitPt k (by omega)
  have h2 : ∀ j : Nat, j ≤ k → ∀ x : Dyad,
      evalNode (nssStaircaseRules k) (13 + 4 * k + j) x =
        iter (evalNode (nssStaircaseRules k) (13 + 4 * k)) (2 ^ j) x := by
    intro j
    induction j with
    | zero => intro _ x; simp [iter]
    | succ j ih =>
      intro hj x
      have hwf := nssStaircaseRules_wf k
      have hsq := nssRules_sq k j (by omega)
      have hix : 13 + 4 * k + (j + 1) = 14 + 4 * k + j := by omega
      rw [hix, evalNode_comp hwf hsq (by omega) (by omega)]
      rw [ih (by omega) x, ih (by omega) _, ← iter_add]
      congr 1; rw [Nat.pow_succ]; omega
  exact ⟨h1, fun j hj => h2 j hj (Dyad.ofInt 17)⟩

/-- Exact evaluation of `g_0` at `16*2^m`, `20*2^m`, `24*2^m` inside shell `m < 2^k`! -/
theorem evalNode_nssG0_shell_pts (k : Nat) {m : Nat} (hm : m < 2 ^ k) :
    evalNode (nssStaircaseRules k) (13 + 4 * k) (Dyad.ofInt (20 * pow2Int m)) =
      Dyad.ofInt (40 * pow2Int m + 2) ∧
    evalNode (nssStaircaseRules k) (13 + 4 * k) (Dyad.ofInt (24 * pow2Int m)) =
      Dyad.ofInt ((if thueMorse m then 44 else 56) * pow2Int m + 2) ∧
    evalNode (nssStaircaseRules k) (13 + 4 * k) (Dyad.ofInt (17 * pow2Int m)) =
      Dyad.ofInt (34 * pow2Int m + 2) := by
  have h20 : ((Dyad.ofInt 16).add (Dyad.ofInt 4)).scalePow2 (m : Int) = Dyad.ofInt (20 * pow2Int m) := by
    rw [Dyad.ofInt_add_ofInt, Dyad.ofInt_scalePow2_nat]; rfl
  have h24 : ((Dyad.ofInt 16).add (Dyad.ofInt 8)).scalePow2 (m : Int) = Dyad.ofInt (24 * pow2Int m) := by
    rw [Dyad.ofInt_add_ofInt, Dyad.ofInt_scalePow2_nat]; rfl
  have h17 : ((Dyad.ofInt 16).add (Dyad.ofInt 1)).scalePow2 (m : Int) = Dyad.ofInt (17 * pow2Int m) := by
    rw [Dyad.ofInt_add_ofInt, Dyad.ofInt_scalePow2_nat]; rfl
  have hA4 : evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 4) = Dyad.ofInt 8 := by rw [evalNode_nss_A0]; decide
  have hB4 : evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 4) = Dyad.ofInt 8 := by rw [evalNode_nss_B0]; decide
  have hA8 : evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 8) = Dyad.ofInt 24 := by rw [evalNode_nss_A0]; decide
  have hB8 : evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 8) = Dyad.ofInt 12 := by rw [evalNode_nss_B0]; decide
  have hA1 : evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 1) = Dyad.ofInt 2 := by rw [evalNode_nss_A0]; decide
  have hB1 : evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 1) = Dyad.ofInt 2 := by rw [evalNode_nss_B0]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [← h20, evalNode_nssG0_shell k hm (by decide) (by decide)]
    have hif : (if thueMorse m then evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 4)
                else evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 4)) = Dyad.ofInt 8 := by
      cases thueMorse m <;> simp [hA4, hB4]
    rw [hif, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]; congr 1; omega
  · rw [← h24, evalNode_nssG0_shell k hm (by decide) (by decide)]
    cases htm : thueMorse m
    · simp only [Bool.false_eq_true, ite_false, hA8, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]
      congr 1; omega
    · simp only [ite_true, hB8, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]
      congr 1; omega
  · rw [← h17, evalNode_nssG0_shell k hm (by decide) (by decide)]
    have hif : (if thueMorse m then evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 1)
                else evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 1)) = Dyad.ofInt 2 := by
      cases thueMorse m <;> simp [hA1, hB1]
    rw [hif, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]; congr 1; omega

/-- **Tier 1 (`Naive RangeTable_DAG`) Separation Lemma**:
    NO single sound affine piece `r` of `g_0` can cover TWO distinct orbit points `nssOrbitPt i` and `nssOrbitPt j`! -/
theorem nssStaircase_no_piece_covers_two_orbit_pts (k : Nat) {r : AffPieceRec}
    (hsound : r.IsSoundFor (evalNode (nssStaircaseRules k) (13 + 4 * k)))
    {i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (hci : r.contains (nssOrbitPt i)) (hcj : r.contains (nssOrbitPt j)) :
    i = j := by
  have hlt_contra : ∀ a b : Nat, a < b → b < 2 ^ k →
      r.contains (nssOrbitPt a) → r.contains (nssOrbitPt b) → False := by
    intro a b hab hb hca hcb
    have hpa := pow2Int_pos a
    have hpb_ge : 2 * pow2Int a ≤ pow2Int b := by
      have := pow2Int_mono (show a + 1 ≤ b by omega); rw [pow2Int_succ] at this; exact this
    -- `nssOrbitPt a = 19*2^a - 2 < 20*2^a < 24*2^a < 38*2^a - 2 ≤ 19*2^b - 2 = nssOrbitPt b`!
    let u := Dyad.ofInt (20 * pow2Int a)
    let v := Dyad.ofInt (24 * pow2Int a)
    have hcu : r.contains u := by
      refine ⟨Dyad.le_trans hca.1 ?_, ?_⟩
      · unfold Dyad.le nssOrbitPt u Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      · cases hrhi : r.hi with
        | none => trivial
        | some hiVal =>
          have hcb_hi : Dyad.le (nssOrbitPt b) hiVal := by
            have := hcb.2; rw [hrhi] at this; exact this
          refine Dyad.le_trans ?_ hcb_hi
          unfold Dyad.le nssOrbitPt u Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hcv : r.contains v := by
      refine ⟨Dyad.le_trans hca.1 ?_, ?_⟩
      · unfold Dyad.le nssOrbitPt v Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      · cases hrhi : r.hi with
        | none => trivial
        | some hiVal =>
          have hcb_hi : Dyad.le (nssOrbitPt b) hiVal := by
            have := hcb.2; rw [hrhi] at this; exact this
          refine Dyad.le_trans ?_ hcb_hi
          unfold Dyad.le nssOrbitPt v Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have ha_lt : a < 2 ^ k := by omega
    have hga := evalNode_nssG0_at_orbitPt k ha_lt
    have hpts := evalNode_nssG0_shell_pts k ha_lt
    -- Slope on `[nssOrbitPt a, u]` is `2` (`r.slope = 1`)!
    have hdiff1 := affPiece_diff_valEq r (hsound (nssOrbitPt a) hca) (hsound u hcu)
    rw [hga, hpts.1] at hdiff1
    have hsub_u : u.sub (nssOrbitPt a) = Dyad.ofInt (pow2Int a + 2) := by
      dsimp only [u, nssOrbitPt]; rw [Dyad.ofInt_sub_ofInt]; congr 1; omega
    have hsub_gu : (Dyad.ofInt (40 * pow2Int a + 2)).sub (nssOrbitPt (a + 1)) = Dyad.ofInt (2 * (pow2Int a + 2)) := by
      dsimp only [nssOrbitPt]; rw [Dyad.ofInt_sub_ofInt, pow2Int_succ]; congr 1; omega
    rw [hsub_u, hsub_gu] at hdiff1
    -- Slope on `[u, v]` is `4` (if `tm a = false`) or `1` (if `tm a = true`), NEVER `2`!
    have hdiff2 := affPiece_diff_valEq r (hsound u hcu) (hsound v hcv)
    rw [hpts.1, hpts.2.1] at hdiff2
    have hsub_vu : v.sub u = Dyad.ofInt (4 * pow2Int a) := by
      dsimp only [u, v]; rw [Dyad.ofInt_sub_ofInt]; congr 1; omega
    have hsub_gvu : (Dyad.ofInt ((if thueMorse a then 44 else 56) * pow2Int a + 2)).sub (Dyad.ofInt (40 * pow2Int a + 2)) =
                    Dyad.ofInt ((if thueMorse a then 4 else 16) * pow2Int a) := by
      rw [Dyad.ofInt_sub_ofInt]; congr 1; cases thueMorse a <;> simp <;> omega
    rw [hsub_vu, hsub_gvu] at hdiff2
    -- Prove `r.slope = 1` from `hdiff1`, then contradict `hdiff2`!
    have hr1 : r.slope = 1 := by
      by_cases hs : r.slope ≥ 0
      · obtain ⟨e, he⟩ : ∃ e : Nat, r.slope = (e : Int) := ⟨r.slope.toNat, by omega⟩
        rw [he] at hdiff1
        have hsc := Dyad.scalePow2_valEq_pos (Dyad.ofInt (pow2Int a + 2)) e
        have htr := Dyad.valEq_trans hdiff1 hsc
        unfold Dyad.valEq Dyad.ofInt at htr; dsimp only at htr
        rw [pow2Int_zero, Int.mul_one, Int.mul_one] at htr
        have hpe2 : pow2Int e = 2 := by
          have h2 : (pow2Int a + 2) * 2 = (pow2Int a + 2) * pow2Int e := by omega
          exact (Int.eq_of_mul_eq_mul_left (by omega) h2).symm
        cases e with
        | zero => unfold pow2Int at hpe2; omega
        | succ e' =>
          cases e' with
          | zero => omega
          | succ e'' =>
            have hge4 : (4 : Int) ≤ 2 := by
              rw [← hpe2]; unfold pow2Int
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ e'' + 1 + 1 by omega)
              omega
            omega
      · obtain ⟨e, he⟩ : ∃ e : Nat, r.slope = -(e : Int) := ⟨(-r.slope).toNat, by omega⟩
        rw [he] at hdiff1
        have hsc := Dyad.scalePow2_valEq_neg (Dyad.ofInt (pow2Int a + 2)) e
        have htr := Dyad.valEq_trans hdiff1 hsc
        unfold Dyad.valEq Dyad.ofInt at htr; dsimp only at htr
        rw [Nat.zero_add, pow2Int_zero, Int.mul_one] at htr
        have hpe : 1 ≤ pow2Int e := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := e) (by omega); omega
        have hgt : 2 * (pow2Int a + 2) * 1 ≤ 2 * (pow2Int a + 2) * pow2Int e :=
          Int.mul_le_mul_of_nonneg_left hpe (by omega)
        omega
    rw [hr1] at hdiff2
    have hsc2 := Dyad.scalePow2_valEq_pos (Dyad.ofInt (4 * pow2Int a)) 1
    have htr2 := Dyad.valEq_trans hdiff2 hsc2
    unfold Dyad.valEq Dyad.ofInt at htr2; dsimp only at htr2
    have hp1 : pow2Int 1 = 2 := rfl
    rw [pow2Int_zero, hp1, Int.mul_one, Int.mul_one] at htr2
    cases htm : thueMorse a <;> rw [htm] at htr2 <;> simp at htr2 <;> omega
  by_cases heq : i = j
  · exact heq
  · by_cases hlt : i < j
    · exact False.elim (hlt_contra i j hlt hj hci hcj)
    · exact False.elim (hlt_contra j i (by omega) hi hcj hci)

-- -----------------------------------------------------------------------------
-- 3.6  Global 1-Lipschitz Slope `≥ 1` (`nssG0_slope_ge_one`) &
--      Tier 2 (`Additive PeriodicOrbitJump`) Unconditional Refutation
-- -----------------------------------------------------------------------------

/-- Generic 1-Lipschitz (`y - x ≤ f(y) - f(x)`) preservation for `leaf` (`s ≥ 0`), `cat`, and `shift` (`db = 0`). -/
theorem leaf_slope_ge_one (dx : Dyad) (s : Int) (hs : 0 ≤ s) :
    ∀ x y : Dyad, Dyad.le x y →
      Dyad.le (y.sub x)
        ((if y.leBool dx then y.scalePow2 s else (dx.scalePow2 s).add (y.sub dx)).sub
         (if x.leBool dx then x.scalePow2 s else (dx.scalePow2 s).add (x.sub dx))) := by
  intro x y hxy
  by_cases hy : y.leBool dx = true
  · have hx : x.leBool dx = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_trans hxy ((Dyad.leBool_eq_true ..).mp hy))
    simp only [hy, hx, ite_true]
    exact Dyad.sub_le_sub_of_scalePow2_nonneg hxy hs
  · rw [if_neg hy]
    by_cases hx : x.leBool dx = true
    · simp only [hx, ite_true]
      have hx_le : Dyad.le x dx := (Dyad.leBool_eq_true ..).mp hx
      have hdx_lt_y : Dyad.lt dx y := Dyad.lt_of_not_le (fun h => hy ((Dyad.leBool_eq_true ..).mpr h))
      have h1 : Dyad.le (dx.sub x) ((dx.scalePow2 s).sub (x.scalePow2 s)) :=
        Dyad.sub_le_sub_of_scalePow2_nonneg hx_le hs
      have h2 := Dyad.add_le_add (Dyad.le_refl (y.sub dx)) h1
      have hL := Dyad.sub_add_sub_valEq x dx y
      have hR : ((y.sub dx).add ((dx.scalePow2 s).sub (x.scalePow2 s))).valEq
                (((dx.scalePow2 s).add (y.sub dx)).sub (x.scalePow2 s)) := by
        unfold Dyad.sub
        rw [Dyad.add_comm (y.add dx.neg) _, Dyad.add_assoc, Dyad.add_comm (x.scalePow2 s).neg _, ← Dyad.add_assoc]
        exact Dyad.valEq_refl _
      exact (Dyad.valEq_congr_le hL hR).mp h2
    · rw [if_neg hx]
      have h1 := Dyad.add_sub_add_valEq (dx.scalePow2 s) (y.sub dx) (x.sub dx)
      have h2 := Dyad.sub_sub_sub_valEq y x dx
      exact (Dyad.valEq_congr_le (Dyad.valEq_refl _) (Dyad.valEq_trans h1 h2)).mpr (Dyad.le_refl _)

theorem cat_slope_ge_one {f g : Dyad → Dyad} {w h : Dyad}
    (hf : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((f y).sub (f x)))
    (hg : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((g y).sub (g x)))
    (hfw : (f w).valEq h) (hg0 : (g Dyad.zero).valEq Dyad.zero) :
    ∀ x y : Dyad, Dyad.le x y →
      Dyad.le (y.sub x)
        ((if y.leBool w then f y else h.add (g (y.sub w))).sub
         (if x.leBool w then f x else h.add (g (x.sub w)))) := by
  intro x y hxy
  by_cases hy : y.leBool w = true
  · have hx : x.leBool w = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_trans hxy ((Dyad.leBool_eq_true ..).mp hy))
    simp only [hy, hx, ite_true]; exact hf x y hxy
  · rw [if_neg hy]
    by_cases hx : x.leBool w = true
    · simp only [hx, ite_true]
      have hxw : Dyad.le x w := (Dyad.leBool_eq_true ..).mp hx
      have hwy : Dyad.le w y := Dyad.le_of_lt (Dyad.lt_of_not_le (fun h' => hy ((Dyad.leBool_eq_true ..).mpr h')))
      have h1 : Dyad.le (w.sub x) ((f w).sub (f x)) := hf x w hxw
      have h0sub : Dyad.le Dyad.zero (y.sub w) := (Dyad.le_iff_sub_nonneg w y).mp hwy
      have h2 : Dyad.le ((y.sub w).sub Dyad.zero) ((g (y.sub w)).sub (g Dyad.zero)) := hg Dyad.zero (y.sub w) h0sub
      have h2' : Dyad.le (y.sub w) (g (y.sub w)) := by
        have hz1 : ((y.sub w).sub Dyad.zero).valEq (y.sub w) := by
          unfold Dyad.sub; rw [show Dyad.zero.neg = Dyad.zero by decide, Dyad.add_zero _ (Dyad.add_isCanon ..)]
          exact Dyad.valEq_refl _
        have hz2 : ((g (y.sub w)).sub (g Dyad.zero)).valEq (g (y.sub w)) := by
          refine Dyad.valEq_trans (Dyad.sub_valEq_raw _ _) ?_
          have hg0' : (g Dyad.zero).num = 0 := by
            unfold Dyad.valEq at hg0
            change (g Dyad.zero).num * pow2Int 0 = 0 * pow2Int (g Dyad.zero).exp at hg0
            rw [pow2Int_zero, Int.mul_one, Int.zero_mul] at hg0; exact hg0
          unfold Dyad.valEq; dsimp only
          rw [hg0', Int.zero_mul, Int.sub_zero, pow2Int_add]; ac_rfl
        exact (Dyad.valEq_congr_le hz1 hz2).mp h2
      have h1' : Dyad.le (w.sub x) (h.sub (f x)) := by
        refine (Dyad.valEq_congr_le (Dyad.valEq_refl _) ?_).mp h1
        unfold Dyad.sub; exact Dyad.add_valEq_congr hfw (Dyad.valEq_refl _)
      have hsum := Dyad.add_le_add h2' h1'
      have hL := Dyad.sub_add_sub_valEq x w y
      have hR : ((g (y.sub w)).add (h.sub (f x))).valEq ((h.add (g (y.sub w))).sub (f x)) := by
        unfold Dyad.sub
        rw [Dyad.add_comm (g (y.add w.neg)) _, Dyad.add_assoc, Dyad.add_comm (f x).neg _, ← Dyad.add_assoc]
        exact Dyad.valEq_refl _
      exact (Dyad.valEq_congr_le hL hR).mp hsum
    · rw [if_neg hx]
      have h1 := Dyad.add_sub_add_valEq h (g (y.sub w)) (g (x.sub w))
      have hsub_le : Dyad.le (x.sub w) (y.sub w) := by
        have := Dyad.sub_sub_sub_valEq y x w
        exact (Dyad.le_iff_sub_nonneg ..).mpr ((Dyad.valEq_congr_le (Dyad.valEq_refl _) this).mpr
          ((Dyad.le_iff_sub_nonneg x y).mp hxy))
      have hg_le := hg (x.sub w) (y.sub w) hsub_le
      exact (Dyad.valEq_congr_le (Dyad.sub_sub_sub_valEq y x w) (Dyad.valEq_symm h1)).mp hg_le

theorem shift0_slope_ge_one {f : Dyad → Dyad} {w h : Dyad} (da : Int)
    (hwc : w.IsCanon)
    (hf : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((f y).sub (f x)))
    (hfw : (f w).valEq h) :
    ∀ x y : Dyad, Dyad.le x y →
      Dyad.le (y.sub x)
        ((if y.leBool (w.scalePow2 da) then (f (y.scalePow2 (-da))).scalePow2 (da + 0)
          else (h.scalePow2 (da + 0)).add (y.sub (w.scalePow2 da))).sub
         (if x.leBool (w.scalePow2 da) then (f (x.scalePow2 (-da))).scalePow2 (da + 0)
          else (h.scalePow2 (da + 0)).add (x.sub (w.scalePow2 da)))) := by
  intro x y hxy
  rw [Int.add_zero]
  have hsc_inv : ∀ z : Dyad, ((z.scalePow2 (-da)).scalePow2 da).valEq z := by
    intro z; rw [Dyad.scalePow2_add, Int.add_left_neg]
    have h0 := Dyad.scalePow2_valEq_pos z 0
    rw [pow2Int_zero, Int.mul_one] at h0; exact h0
  have hstep : ∀ u v : Dyad, Dyad.le u v →
      Dyad.le (v.sub u) (((f (v.scalePow2 (-da))).scalePow2 da).sub ((f (u.scalePow2 (-da))).scalePow2 da)) := by
    intro u v huv
    have h1 := hf (u.scalePow2 (-da)) (v.scalePow2 (-da)) (Dyad.le_scalePow2_of_le huv (-da))
    have h2 := Dyad.le_scalePow2_of_le h1 da
    have hL : (((v.scalePow2 (-da)).sub (u.scalePow2 (-da))).scalePow2 da).valEq (v.sub u) := by
      refine Dyad.valEq_trans (Dyad.sub_scalePow2_valEq ..) ?_
      unfold Dyad.sub
      refine Dyad.add_valEq_congr (hsc_inv v) ?_
      have hn1 := Dyad.neg_valEq_raw ((u.scalePow2 (-da)).scalePow2 da)
      have hn2 := Dyad.neg_valEq_raw u
      refine Dyad.valEq_trans hn1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm hn2))
      have hu := hsc_inv u
      unfold Dyad.valEq at hu ⊢; dsimp only at hu ⊢; rw [Int.neg_mul, Int.neg_mul, hu]
    have hR := Dyad.sub_scalePow2_valEq (f (u.scalePow2 (-da))) (f (v.scalePow2 (-da))) da
    exact (Dyad.valEq_congr_le hL hR).mp h2
  by_cases hy : y.leBool (w.scalePow2 da) = true
  · have hx : x.leBool (w.scalePow2 da) = true :=
      (Dyad.leBool_eq_true ..).mpr (Dyad.le_trans hxy ((Dyad.leBool_eq_true ..).mp hy))
    simp only [hy, hx, ite_true]; exact hstep x y hxy
  · rw [if_neg hy]
    by_cases hx : x.leBool (w.scalePow2 da) = true
    · simp only [hx, ite_true]
      have hxw : Dyad.le x (w.scalePow2 da) := (Dyad.leBool_eq_true ..).mp hx
      have h1 := hstep x (w.scalePow2 da) hxw
      have hww : (w.scalePow2 da).scalePow2 (-da) = w := by
        rw [Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq hwc]
      rw [hww] at h1
      have h1' : Dyad.le ((w.scalePow2 da).sub x) ((h.scalePow2 da).sub ((f (x.scalePow2 (-da))).scalePow2 da)) := by
        refine (Dyad.valEq_congr_le (Dyad.valEq_refl _) ?_).mp h1
        unfold Dyad.sub
        exact Dyad.add_valEq_congr (Dyad.scalePow2_valEq_congr hfw da) (Dyad.valEq_refl _)
      have hsum := Dyad.add_le_add (Dyad.le_refl (y.sub (w.scalePow2 da))) h1'
      have hL := Dyad.sub_add_sub_valEq x (w.scalePow2 da) y
      have hR : ((y.sub (w.scalePow2 da)).add ((h.scalePow2 da).sub ((f (x.scalePow2 (-da))).scalePow2 da))).valEq
                (((h.scalePow2 da).add (y.sub (w.scalePow2 da))).sub ((f (x.scalePow2 (-da))).scalePow2 da)) := by
        unfold Dyad.sub
        rw [Dyad.add_comm (y.add (w.scalePow2 da).neg) _, Dyad.add_assoc,
            Dyad.add_comm ((f (x.scalePow2 (-da))).scalePow2 da).neg _, ← Dyad.add_assoc]
        exact Dyad.valEq_refl _
      exact (Dyad.valEq_congr_le hL hR).mp hsum
    · rw [if_neg hx]
      have h1 := Dyad.add_sub_add_valEq (h.scalePow2 da) (y.sub (w.scalePow2 da)) (x.sub (w.scalePow2 da))
      have h2 := Dyad.sub_sub_sub_valEq y x (w.scalePow2 da)
      exact (Dyad.valEq_congr_le (Dyad.valEq_refl _) (Dyad.valEq_trans h1 h2)).mpr (Dyad.le_refl _)

theorem evalNode_nssAB_zero_and_end_and_lip (k : Nat) :
    ∀ i : Nat, i ≤ k →
      evalNode (nssStaircaseRules k) (nssIdxA i) Dyad.zero = Dyad.zero ∧
      evalNode (nssStaircaseRules k) (nssIdxB i) Dyad.zero = Dyad.zero ∧
      evalNode (nssStaircaseRules k) (nssIdxA i) (nssSpan i).1 = (nssSpan i).2 ∧
      evalNode (nssStaircaseRules k) (nssIdxB i) (nssSpan i).1 = (nssSpan i).2 ∧
      (∀ x y : Dyad, Dyad.le x y →
        Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) (nssIdxA i) y).sub
                           (evalNode (nssStaircaseRules k) (nssIdxA i) x))) ∧
      (∀ x y : Dyad, Dyad.le x y →
        Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) (nssIdxB i) y).sub
                           (evalNode (nssStaircaseRules k) (nssIdxB i) x))) := by
  have hwf := nssStaircaseRules_wf k
  intro i
  induction i with
  | zero =>
    intro _
    have hA0_0 : evalNode (nssStaircaseRules k) 7 Dyad.zero = Dyad.zero := by rw [evalNode_nss_A0]; decide
    have hB0_0 : evalNode (nssStaircaseRules k) 12 Dyad.zero = Dyad.zero := by rw [evalNode_nss_B0]; decide
    have hA0_16 : evalNode (nssStaircaseRules k) 7 (Dyad.ofInt 16) = Dyad.ofInt 32 := by rw [evalNode_nss_A0]; decide
    have hB0_16 : evalNode (nssStaircaseRules k) 12 (Dyad.ofInt 16) = Dyad.ofInt 32 := by rw [evalNode_nss_B0]; decide
    have hL3 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 3 y).sub (evalNode (nssStaircaseRules k) 3 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 3 (by omega)), evalNode_leaf (nssRules_base k 3 (by omega))]
      exact leaf_slope_ge_one _ 1 (by omega) x y hxy
    have hL4 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 4 y).sub (evalNode (nssStaircaseRules k) 4 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 4 (by omega)), evalNode_leaf (nssRules_base k 4 (by omega))]
      exact leaf_slope_ge_one _ 2 (by omega) x y hxy
    have hL5 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 5 y).sub (evalNode (nssStaircaseRules k) 5 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 5 (by omega)), evalNode_leaf (nssRules_base k 5 (by omega))]
      exact leaf_slope_ge_one _ 0 (by omega) x y hxy
    have hL6 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 6 y).sub (evalNode (nssStaircaseRules k) 6 x)) := by
      intro x y hxy
      rw [evalNode_cat hwf (nssRules_base k 6 (by omega)) (by omega) (by omega),
          evalNode_cat hwf (nssRules_base k 6 (by omega)) (by omega) (by omega)]
      exact cat_slope_ge_one hL4 hL5 (by rw [evalNode_leaf (nssRules_base k 4 (by omega))]; decide)
        (by rw [evalNode_leaf (nssRules_base k 5 (by omega))]; decide) x y hxy
    have hL7 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 7 y).sub (evalNode (nssStaircaseRules k) 7 x)) := by
      intro x y hxy
      rw [evalNode_cat hwf (nssRules_base k 7 (by omega)) (by omega) (by omega),
          evalNode_cat hwf (nssRules_base k 7 (by omega)) (by omega) (by omega)]
      refine cat_slope_ge_one hL3 hL6 (by rw [evalNode_leaf (nssRules_base k 3 (by omega))]; decide) ?_ x y hxy
      rw [evalNode_cat hwf (nssRules_base k 6 (by omega)) (by omega) (by omega),
          evalNode_leaf (nssRules_base k 4 (by omega)), if_pos (by decide), if_pos (by decide)]; decide
    have hL8 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 8 y).sub (evalNode (nssStaircaseRules k) 8 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 8 (by omega)), evalNode_leaf (nssRules_base k 8 (by omega))]
      exact leaf_slope_ge_one _ 1 (by omega) x y hxy
    have hL9 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 9 y).sub (evalNode (nssStaircaseRules k) 9 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 9 (by omega)), evalNode_leaf (nssRules_base k 9 (by omega))]
      exact leaf_slope_ge_one _ 0 (by omega) x y hxy
    have hL10 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 10 y).sub (evalNode (nssStaircaseRules k) 10 x)) := by
      intro x y hxy; rw [evalNode_leaf (nssRules_base k 10 (by omega)), evalNode_leaf (nssRules_base k 10 (by omega))]
      exact leaf_slope_ge_one _ 2 (by omega) x y hxy
    have hL11 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 11 y).sub (evalNode (nssStaircaseRules k) 11 x)) := by
      intro x y hxy
      rw [evalNode_cat hwf (nssRules_base k 11 (by omega)) (by omega) (by omega),
          evalNode_cat hwf (nssRules_base k 11 (by omega)) (by omega) (by omega)]
      exact cat_slope_ge_one hL9 hL10 (by rw [evalNode_leaf (nssRules_base k 9 (by omega))]; decide)
        (by rw [evalNode_leaf (nssRules_base k 10 (by omega))]; decide) x y hxy
    have hL12 : ∀ x y, Dyad.le x y → Dyad.le (y.sub x) ((evalNode (nssStaircaseRules k) 12 y).sub (evalNode (nssStaircaseRules k) 12 x)) := by
      intro x y hxy
      rw [evalNode_cat hwf (nssRules_base k 12 (by omega)) (by omega) (by omega),
          evalNode_cat hwf (nssRules_base k 12 (by omega)) (by omega) (by omega)]
      refine cat_slope_ge_one hL8 hL11 (by rw [evalNode_leaf (nssRules_base k 8 (by omega))]; decide) ?_ x y hxy
      rw [evalNode_cat hwf (nssRules_base k 11 (by omega)) (by omega) (by omega),
          evalNode_leaf (nssRules_base k 9 (by omega)), if_pos (by decide), if_pos (by decide)]; decide
    exact ⟨hA0_0, hB0_0, hA0_16, hB0_16, hL7, hL12⟩
  | succ i ih =>
    intro hi_le
    rcases ih (by omega) with ⟨hA0, hB0, hAend, hBend, hAlip, hBlip⟩
    have ht := nssRules_train k i (by omega)
    have hA_lt := nssIdxA_lt i
    have hB_lt := nssIdxB_lt i
    have h0_le_wi : Dyad.zero.leBool (nssSpan i).1 = true := by
      rw [Dyad.leBool_eq_true]; unfold nssSpan Dyad.le Dyad.zero Dyad.ofInt; dsimp only
      have hp : 1 ≤ pow2Int (2 ^ i) := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := 2 ^ i) (by omega); omega
      rw [pow2Int_zero, Int.zero_mul, Int.mul_one]; omega
    have h0_le_ws : Dyad.zero.leBool ((nssSpan i).1.scalePow2 (pow2Int i)) = true := by
      rw [Dyad.leBool_eq_true]
      have hle := Dyad.le_scalePow2_of_le ((Dyad.leBool_eq_true ..).mp h0_le_wi) (pow2Int i)
      rwa [Dyad.scalePow2_zero_val] at hle
    have hshB_0 : evalNode (nssStaircaseRules k) (13 + 4 * i) Dyad.zero = Dyad.zero := by
      have hws' : Dyad.zero.leBool ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)) = true := h0_le_ws
      rw [evalNode_shift hwf ht.1 (by omega), if_pos hws', Dyad.scalePow2_zero_val, hB0, Dyad.scalePow2_zero_val]
    have hshA_0 : evalNode (nssStaircaseRules k) (15 + 4 * i) Dyad.zero = Dyad.zero := by
      have hws' : Dyad.zero.leBool ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)) = true := h0_le_ws
      rw [evalNode_shift hwf ht.2.2.1 (by omega), if_pos hws', Dyad.scalePow2_zero_val, hA0, Dyad.scalePow2_zero_val]
    have hA1_0 : evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) Dyad.zero = Dyad.zero := by
      dsimp only [nssIdxA]
      have hwi' : Dyad.zero.leBool (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) = true := h0_le_wi
      rw [evalNode_cat hwf ht.2.1 (by omega) (by omega), if_pos hwi', hA0]
    have hB1_0 : evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) Dyad.zero = Dyad.zero := by
      dsimp only [nssIdxB]
      have hwi' : Dyad.zero.leBool (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) = true := h0_le_wi
      rw [evalNode_cat hwf ht.2.2.2 (by omega) (by omega), if_pos hwi', hB0]
    -- Endpoints at `nssSpan (i + 1)`
    have hpow2 : pow2Int (2 ^ (i + 1)) = pow2Int (2 ^ i) * pow2Int (2 ^ i) := by
      rw [← pow2Int_add, Nat.pow_succ]; congr 1; omega
    have hlt_wi : Dyad.lt (nssSpan i).1 (nssSpan (i + 1)).1 := by
      unfold nssSpan Dyad.lt Dyad.ofInt; dsimp only
      have hp1 : 2 ≤ pow2Int (2 ^ i) := by
        unfold pow2Int; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ 2 ^ i from Nat.pow_pos (by omega)); omega
      have hgt : pow2Int (2 ^ i) < pow2Int (2 ^ (i + 1)) := by
        rw [hpow2]; have := Int.mul_lt_mul_of_pos_left (by omega : 1 < pow2Int (2 ^ i)) (by omega : 0 < pow2Int (2 ^ i))
        rw [Int.mul_one] at this; exact this
      rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have hnot_wi : (nssSpan (i + 1)).1.leBool (nssSpan i).1 ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hlt_wi ((Dyad.leBool_eq_true ..).mp h))
    have hsub_wi : (nssSpan (i + 1)).1.sub (nssSpan i).1 = (nssSpan i).1.scalePow2 (pow2Int i) := by
      unfold nssSpan; dsimp only
      change (Dyad.ofInt _).sub (Dyad.ofInt _) = (Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int)
      rw [Dyad.ofInt_sub_ofInt, Dyad.ofInt_scalePow2_nat]; congr 1; rw [hpow2]
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have e1 : 16 * (pow2Int (2 ^ i) * pow2Int (2 ^ i)) = 16 * pow2Int (2 ^ i) * pow2Int (2 ^ i) := by ac_rfl
      omega
    have hws_self : ((nssSpan i).1.scalePow2 (pow2Int i)).leBool ((nssSpan i).1.scalePow2 (pow2Int i)) = true :=
      (Dyad.leBool_eq_true ..).mpr (Dyad.le_refl _)
    have hwi_canon : (nssSpan i).1.IsCanon := Dyad.ofInt_isCanon _
    have hunsc_wi : ((nssSpan i).1.scalePow2 (pow2Int i)).scalePow2 (-pow2Int i) = (nssSpan i).1 := by
      rw [Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq hwi_canon]
    have hsum_hi : (nssSpan i).2.add ((nssSpan i).2.scalePow2 (pow2Int i + 0)) = (nssSpan (i + 1)).2 := by
      rw [Int.add_zero]; unfold nssSpan; dsimp only
      change (Dyad.ofInt _).add ((Dyad.ofInt _).scalePow2 ((2 ^ i : Nat) : Int)) = _
      rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]; congr 1; rw [hpow2]
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have e1 : 32 * (pow2Int (2 ^ i) * pow2Int (2 ^ i)) = 32 * pow2Int (2 ^ i) * pow2Int (2 ^ i) := by ac_rfl
      omega
    have hA1_end : evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) (nssSpan (i + 1)).1 = (nssSpan (i + 1)).2 := by
      dsimp only [nssIdxA]
      have hnot' : (nssSpan (i + 1)).1.leBool (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) ≠ true := hnot_wi
      have hsub' : (nssSpan (i + 1)).1.sub (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) =
                   (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i) := hsub_wi
      have hws' : ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)).leBool
                    ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)) = true := hws_self
      have hunsc' : ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)).scalePow2 (-pow2Int i) =
                    Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1)) := hunsc_wi
      have hBend' : evalNode (nssStaircaseRules k) (nssIdxB i) (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) =
                    Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1)) := hBend
      have hsum' : (Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).add
                    ((Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i + 0)) =
                    (nssSpan (i + 1)).2 := hsum_hi
      rw [evalNode_cat hwf ht.2.1 (by omega) (by omega), if_neg hnot', hsub',
          evalNode_shift hwf ht.1 (by omega), if_pos hws', hunsc', hBend', hsum']
    have hB1_end : evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) (nssSpan (i + 1)).1 = (nssSpan (i + 1)).2 := by
      dsimp only [nssIdxB]
      have hnot' : (nssSpan (i + 1)).1.leBool (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) ≠ true := hnot_wi
      have hsub' : (nssSpan (i + 1)).1.sub (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) =
                   (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i) := hsub_wi
      have hws' : ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)).leBool
                    ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)) = true := hws_self
      have hunsc' : ((Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i)).scalePow2 (-pow2Int i) =
                    Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1)) := hunsc_wi
      have hAend' : evalNode (nssStaircaseRules k) (nssIdxA i) (Dyad.ofInt (16 * (pow2Int (2 ^ i) - 1))) =
                    Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1)) := hAend
      have hsum' : (Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).add
                    ((Dyad.ofInt (32 * (pow2Int (2 ^ i) - 1))).scalePow2 (pow2Int i + 0)) =
                    (nssSpan (i + 1)).2 := hsum_hi
      rw [evalNode_cat hwf ht.2.2.2 (by omega) (by omega), if_neg hnot', hsub',
          evalNode_shift hwf ht.2.2.1 (by omega), if_pos hws', hunsc', hAend', hsum']
    have hshB_lip : ∀ x y, Dyad.le x y → Dyad.le (y.sub x)
        ((evalNode (nssStaircaseRules k) (13 + 4 * i) y).sub (evalNode (nssStaircaseRules k) (13 + 4 * i) x)) := by
      intro x y hxy
      rw [evalNode_shift hwf ht.1 (by omega), evalNode_shift hwf ht.1 (by omega)]
      exact shift0_slope_ge_one (pow2Int i) hwi_canon hBlip (by rw [hBend]; exact Dyad.valEq_refl _) x y hxy
    have hshA_lip : ∀ x y, Dyad.le x y → Dyad.le (y.sub x)
        ((evalNode (nssStaircaseRules k) (15 + 4 * i) y).sub (evalNode (nssStaircaseRules k) (15 + 4 * i) x)) := by
      intro x y hxy
      rw [evalNode_shift hwf ht.2.2.1 (by omega), evalNode_shift hwf ht.2.2.1 (by omega)]
      exact shift0_slope_ge_one (pow2Int i) hwi_canon hAlip (by rw [hAend]; exact Dyad.valEq_refl _) x y hxy
    have hA1_lip : ∀ x y, Dyad.le x y → Dyad.le (y.sub x)
        ((evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) y).sub (evalNode (nssStaircaseRules k) (nssIdxA (i + 1)) x)) := by
      intro x y hxy
      dsimp only [nssIdxA]
      rw [evalNode_cat hwf ht.2.1 (by omega) (by omega), evalNode_cat hwf ht.2.1 (by omega) (by omega)]
      exact cat_slope_ge_one hAlip hshB_lip
        (by change (evalNode (nssStaircaseRules k) (nssIdxA i) (nssSpan i).1).valEq (nssSpan i).2
            rw [hAend]; exact Dyad.valEq_refl _)
        (by rw [hshB_0]; exact Dyad.valEq_refl _) x y hxy
    have hB1_lip : ∀ x y, Dyad.le x y → Dyad.le (y.sub x)
        ((evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) y).sub (evalNode (nssStaircaseRules k) (nssIdxB (i + 1)) x)) := by
      intro x y hxy
      dsimp only [nssIdxB]
      rw [evalNode_cat hwf ht.2.2.2 (by omega) (by omega), evalNode_cat hwf ht.2.2.2 (by omega) (by omega)]
      exact cat_slope_ge_one hBlip hshA_lip
        (by change (evalNode (nssStaircaseRules k) (nssIdxB i) (nssSpan i).1).valEq (nssSpan i).2
            rw [hBend]; exact Dyad.valEq_refl _)
        (by rw [hshA_0]; exact Dyad.valEq_refl _) x y hxy
    exact ⟨hA1_0, hB1_0, hA1_end, hB1_end, hA1_lip, hB1_lip⟩

/-- Global 1-Lipschitz slope `≥ 1` on `g_0` of `nonSelfSimilarStaircase k`! -/
theorem nssG0_slope_ge_one (k : Nat) (x y : Dyad) (hxy : Dyad.le x y) :
    Dyad.le (y.sub x)
      ((evalNode (nssStaircaseRules k) (13 + 4 * k) y).sub
       (evalNode (nssStaircaseRules k) (13 + 4 * k) x)) := by
  have hwf := nssStaircaseRules_wf k
  have hA_lt := nssIdxA_lt k
  have hL0 : ∀ u v, Dyad.le u v → Dyad.le (v.sub u) ((evalNode (nssStaircaseRules k) 0 v).sub (evalNode (nssStaircaseRules k) 0 u)) := by
    intro u v huv; rw [evalNode_leaf (nssRules_base k 0 (by omega)), evalNode_leaf (nssRules_base k 0 (by omega))]
    exact leaf_slope_ge_one _ 2 (by omega) u v huv
  have hL1 : ∀ u v, Dyad.le u v → Dyad.le (v.sub u) ((evalNode (nssStaircaseRules k) 1 v).sub (evalNode (nssStaircaseRules k) 1 u)) := by
    intro u v huv; rw [evalNode_leaf (nssRules_base k 1 (by omega)), evalNode_leaf (nssRules_base k 1 (by omega))]
    exact leaf_slope_ge_one _ 1 (by omega) u v huv
  have hL2 : ∀ u v, Dyad.le u v → Dyad.le (v.sub u) ((evalNode (nssStaircaseRules k) 2 v).sub (evalNode (nssStaircaseRules k) 2 u)) := by
    intro u v huv
    rw [evalNode_cat hwf (nssRules_base k 2 (by omega)) (by omega) (by omega),
        evalNode_cat hwf (nssRules_base k 2 (by omega)) (by omega) (by omega)]
    exact cat_slope_ge_one hL0 hL1 (by rw [evalNode_leaf (nssRules_base k 0 (by omega))]; decide)
      (by rw [evalNode_leaf (nssRules_base k 1 (by omega))]; decide) u v huv
  have hAk := evalNode_nssAB_zero_and_end_and_lip k k (Nat.le_refl k)
  rw [evalNode_cat hwf (nssRules_g0 k) (by omega) (by omega),
      evalNode_cat hwf (nssRules_g0 k) (by omega) (by omega)]
  exact cat_slope_ge_one hL2 hAk.2.2.2.2.1 (by rw [evalNode_nss_head_16]; exact Dyad.valEq_refl _)
    (by rw [hAk.1]; exact Dyad.valEq_refl _) x y hxy

/-- **Tier 2 (`Additive PeriodicOrbitJump`) Unconditional Refutation**:
    For EVERY `p : Dyad` with `0 < p`, `g_0(17) + p < g_0(17 + p)` (strictly!),
    so EVERY additive-periodic rule `g_0(x + p) = g_0(x) + p` FAILS on `nonSelfSimilarStaircase k`! -/
theorem nssStaircase_no_additive_period (k : Nat) (p : Dyad) (hp : Dyad.lt Dyad.zero p) :
    let g0 := evalNode (nssStaircaseRules k) (13 + 4 * k)
    Dyad.lt ((g0 (Dyad.ofInt 17)).add p) (g0 ((Dyad.ofInt 17).add p)) ∧
    ¬ (g0 ((Dyad.ofInt 17).add p)).valEq ((g0 (Dyad.ofInt 17)).add p) := by
  let g0 := evalNode (nssStaircaseRules k) (13 + 4 * k)
  have hg17 : g0 (Dyad.ofInt 17) = Dyad.ofInt 36 := by
    have h := evalNode_nssG0_at_orbitPt k (m := 0) (Nat.pow_pos (by omega))
    exact h
  have h20 : g0 (Dyad.ofInt 20) = Dyad.ofInt 42 := by
    have h := (evalNode_nssG0_shell_pts k (m := 0) (Nat.pow_pos (by omega))).1
    exact h
  have hlt : Dyad.lt ((g0 (Dyad.ofInt 17)).add p) (g0 ((Dyad.ofInt 17).add p)) := by
    by_cases hp3 : Dyad.le p (Dyad.ofInt 3)
    · -- `17 + p = 16 + (1 + p)` with `0 < 1 + p ≤ 4`, so `g0(17 + p) = 34 + 2*(1 + p) = 36 + 2p > 36 + p`!
      let x := (Dyad.ofInt 1).add p
      have hx0 : Dyad.lt Dyad.zero x := by
        have h1 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt 1)) (Dyad.le_of_lt hp)
        rw [show (Dyad.ofInt 1).add Dyad.zero = Dyad.ofInt 1 by decide] at h1
        exact Dyad.lt_of_lt_of_le (by decide) h1
      have hx4 : Dyad.le x (Dyad.ofInt 4) := by
        have h1 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt 1)) hp3
        rw [Dyad.ofInt_add_ofInt] at h1; exact h1
      have harg : ((Dyad.ofInt 16).add x).scalePow2 (0 : Nat) = (Dyad.ofInt 17).add p := by
        simp only [Int.ofNat_zero]
        rw [Dyad.scalePow2_zero_eq (Dyad.add_isCanon ..), ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]; rfl
      have hsh := evalNode_nssG0_shell k (m := 0) (Nat.pow_pos (by omega)) hx0 (Dyad.le_trans hx4 (by decide))
      rw [harg, thueMorse_zero] at hsh
      simp only [Bool.false_eq_true, ite_false, Int.ofNat_zero] at hsh
      have hA : evalNode (nssStaircaseRules k) 7 x = x.scalePow2 1 := by
        rw [evalNode_nss_A0, if_pos ((Dyad.leBool_eq_true ..).mpr hx4)]
      rw [hA, Dyad.scalePow2_zero_eq (Dyad.scalePow2_isCanon ..)] at hsh
      change g0 ((Dyad.ofInt 17).add p) = (Dyad.ofInt 34).add (x.scalePow2 1) at hsh
      rw [hg17, hsh]
      -- Show `(36 + p) < (34 + 2*(1 + p)) = (36 + 2p)`!
      dsimp only [x]
      rw [Dyad.add_scalePow2, show (Dyad.ofInt 1).scalePow2 1 = Dyad.ofInt 2 by decide, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]
      have h36 : (34 + 2 : Int) = 36 := rfl
      rw [h36]
      have hp_lt_2p : Dyad.lt p (p.scalePow2 1) := by
        refine (Dyad.valEq_congr_lt (Dyad.valEq_refl p) (Dyad.scalePow2_valEq_pos p 1)).mpr ?_
        unfold Dyad.lt at hp ⊢; unfold Dyad.zero at hp; dsimp only at hp ⊢
        rw [pow2Int_zero, Int.zero_mul, Int.mul_one] at hp
        have hp1 : pow2Int 1 = 2 := rfl
        rw [hp1]
        have h1 : p.num * 1 < p.num * 2 := Int.mul_lt_mul_of_pos_left (by omega) hp
        rw [Int.mul_one] at h1
        exact Int.mul_lt_mul_of_pos_right h1 (pow2Int_pos p.exp)
      have hadd_lt : ∀ A u v : Dyad, Dyad.lt u v → Dyad.lt (A.add u) (A.add v) := by
        intro A u v huv
        refine (Dyad.valEq_congr_lt (Dyad.add_valEq_raw A u) (Dyad.add_valEq_raw A v)).mpr ?_
        unfold Dyad.lt at huv ⊢; dsimp only
        rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
        have hpa := pow2Int_pos A.exp
        have eA : A.num * pow2Int u.exp * (pow2Int A.exp * pow2Int v.exp) =
                  A.num * pow2Int v.exp * (pow2Int A.exp * pow2Int u.exp) := by ac_rfl
        have eU : u.num * pow2Int A.exp * (pow2Int A.exp * pow2Int v.exp) =
                  (u.num * pow2Int v.exp) * (pow2Int A.exp * pow2Int A.exp) := by ac_rfl
        have eV : v.num * pow2Int A.exp * (pow2Int A.exp * pow2Int u.exp) =
                  (v.num * pow2Int u.exp) * (pow2Int A.exp * pow2Int A.exp) := by ac_rfl
        rw [eA, eU, eV]
        have hm := Int.mul_lt_mul_of_pos_right huv (Int.mul_pos hpa hpa)
        omega
      exact hadd_lt (Dyad.ofInt 36) p (p.scalePow2 1) hp_lt_2p
    · -- `p > 3`, so `20 < 17 + p`, and by global slope `≥ 1`: `g0(17 + p) ≥ 42 + (p - 3) = 39 + p > 36 + p`!
      have h3_lt_p : Dyad.lt (Dyad.ofInt 3) p := Dyad.lt_of_not_le hp3
      have h20_le : Dyad.le (Dyad.ofInt 20) ((Dyad.ofInt 17).add p) := by
        have h1 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt 17)) (Dyad.le_of_lt h3_lt_p)
        rw [Dyad.ofInt_add_ofInt] at h1; exact h1
      have hlip := nssG0_slope_ge_one k (Dyad.ofInt 20) ((Dyad.ofInt 17).add p) h20_le
      change Dyad.le (((Dyad.ofInt 17).add p).sub (Dyad.ofInt 20))
                     ((g0 ((Dyad.ofInt 17).add p)).sub (g0 (Dyad.ofInt 20))) at hlip
      rw [h20] at hlip
      have hsub_ge := (Dyad.sub_le_sub_iff_add_le_add ..).mp hlip
      have hL : (((Dyad.ofInt 17).add p).add (Dyad.ofInt 42)).valEq ((Dyad.ofInt 59).add p) := by
        rw [Dyad.add_comm ((Dyad.ofInt 17).add p) _, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]; rfl
      have hR : ((g0 ((Dyad.ofInt 17).add p)).add (Dyad.ofInt 20)).valEq
                ((g0 ((Dyad.ofInt 17).add p)).add (Dyad.ofInt 20)) := Dyad.valEq_refl _
      have h59 := (Dyad.valEq_congr_le hL hR).mp hsub_ge
      have h56 : Dyad.lt (((Dyad.ofInt 36).add p).add (Dyad.ofInt 20)) ((Dyad.ofInt 59).add p) := by
        rw [Dyad.add_comm ((Dyad.ofInt 36).add p) _, ← Dyad.add_assoc, Dyad.ofInt_add_ofInt]
        refine (Dyad.valEq_congr_lt (Dyad.add_valEq_raw _ p) (Dyad.add_valEq_raw _ p)).mpr ?_
        unfold Dyad.lt Dyad.ofInt; dsimp only
        rw [Nat.zero_add, pow2Int_zero, Int.mul_one]
        have hpp := pow2Int_pos p.exp
        have h1 : 56 * pow2Int p.exp < 59 * pow2Int p.exp := Int.mul_lt_mul_of_pos_right (by omega) hpp
        exact Int.mul_lt_mul_of_pos_right (by omega) hpp
      have hlt_plus20 := Dyad.lt_of_lt_of_le h56 h59
      rw [hg17]
      -- Cancel `+ 20` on both sides
      have hcancel : ∀ a b c : Dyad, Dyad.lt (a.add c) (b.add c) → Dyad.lt a b := by
        intro a b c hab
        have h1 := (Dyad.valEq_congr_lt (Dyad.add_valEq_raw a c) (Dyad.add_valEq_raw b c)).mp hab
        unfold Dyad.lt at h1 ⊢; dsimp only at h1
        rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul] at h1
        have hpc := pow2Int_pos c.exp
        have eC : c.num * pow2Int a.exp * (pow2Int b.exp * pow2Int c.exp) =
                  c.num * pow2Int b.exp * (pow2Int a.exp * pow2Int c.exp) := by ac_rfl
        have eA : a.num * pow2Int c.exp * (pow2Int b.exp * pow2Int c.exp) =
                  (a.num * pow2Int b.exp) * (pow2Int c.exp * pow2Int c.exp) := by ac_rfl
        have eB : b.num * pow2Int c.exp * (pow2Int a.exp * pow2Int c.exp) =
                  (b.num * pow2Int a.exp) * (pow2Int c.exp * pow2Int c.exp) := by ac_rfl
        rw [eC, eA, eB] at h1
        have hmul : (a.num * pow2Int b.exp) * (pow2Int c.exp * pow2Int c.exp) <
                    (b.num * pow2Int a.exp) * (pow2Int c.exp * pow2Int c.exp) := by omega
        exact Int.lt_of_mul_lt_mul_right hmul (by have := Int.mul_pos hpc hpc; omega)
      exact hcancel _ _ (Dyad.ofInt 20) hlt_plus20
  refine ⟨hlt, fun heq => Dyad.lt_irrefl _ ((Dyad.valEq_congr_lt (Dyad.valEq_refl _) heq).mp hlt)⟩

/-- **Tier 3 (`Multiplicative ScaleOrbitJump`) Unconditional Refutation**:
    For EVERY `r : Nat` with `1 ≤ r` (all `k : Nat`, NO upper bound on `r`!):
      `g_0(2^r * 17) < 2^r * g_0(17)` (strictly!), AND `∀ r : Int, ¬ g_0(17) = 2^r * 17`!
    Thus EVERY multiplicative scaling rule `g_0(2^r * x) = 2^r * g_0(x)` (`r ≥ 1`) FAILS! -/
theorem nssStaircase_no_multiplicative_scale (k : Nat) :
    let g0 := evalNode (nssStaircaseRules k) (13 + 4 * k)
    (∀ r : Nat, 1 ≤ r →
      Dyad.lt (g0 ((Dyad.ofInt 17).scalePow2 (r : Int))) ((g0 (Dyad.ofInt 17)).scalePow2 (r : Int)) ∧
      ¬ (g0 ((Dyad.ofInt 17).scalePow2 (r : Int))).valEq ((g0 (Dyad.ofInt 17)).scalePow2 (r : Int))) ∧
    (∀ r : Int, ¬ (g0 (Dyad.ofInt 17)).valEq ((Dyad.ofInt 17).scalePow2 r)) := by
  let g0 := evalNode (nssStaircaseRules k) (13 + 4 * k)
  have hg17 : g0 (Dyad.ofInt 17) = Dyad.ofInt 36 :=
    evalNode_nssG0_at_orbitPt k (m := 0) (Nat.pow_pos (by omega))
  constructor
  · intro r hr
    have hpr : 2 ≤ pow2Int r := by
      unfold pow2Int; have := Nat.pow_le_pow_right (by omega : 0 < 2) hr; omega
    have hlt : Dyad.lt (g0 ((Dyad.ofInt 17).scalePow2 (r : Int))) ((g0 (Dyad.ofInt 17)).scalePow2 (r : Int)) := by
      rw [hg17, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_scalePow2_nat]
      by_cases hrl : r < 2 ^ k
      · have hv := (evalNode_nssG0_shell_pts k hrl).2.2
        change g0 (Dyad.ofInt (17 * pow2Int r)) = Dyad.ofInt (34 * pow2Int r + 2) at hv
        rw [hv]
        unfold Dyad.lt Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
      · have hge : pow2Int (2 ^ k) ≤ pow2Int r := pow2Int_mono (by omega)
        have hgt : Dyad.lt (Dyad.ofInt (16 * pow2Int (2 ^ k))) (Dyad.ofInt (17 * pow2Int r)) := by
          unfold Dyad.lt Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
        have hpast := evalNode_nssG0_past_end k (Dyad.ofInt (17 * pow2Int r)) hgt
        change g0 (Dyad.ofInt (17 * pow2Int r)) = _ at hpast
        rw [hpast, Dyad.ofInt_sub_ofInt, Dyad.ofInt_add_ofInt]
        unfold Dyad.lt Dyad.ofInt; dsimp only; rw [pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    exact ⟨hlt, fun heq => Dyad.lt_irrefl _ ((Dyad.valEq_congr_lt heq (Dyad.valEq_refl _)).mp hlt)⟩
  · intro r heq
    change (g0 (Dyad.ofInt 17)).valEq ((Dyad.ofInt 17).scalePow2 r) at heq
    rw [hg17] at heq
    by_cases hs : r ≥ 0
    · obtain ⟨e, rfl⟩ : ∃ e : Nat, r = (e : Int) := ⟨r.toNat, by omega⟩
      have htr := Dyad.valEq_trans heq (Dyad.scalePow2_valEq_pos (Dyad.ofInt 17) e)
      unfold Dyad.valEq Dyad.ofInt at htr; dsimp only at htr
      rw [pow2Int_zero, Int.mul_one, Int.mul_one] at htr
      omega
    · obtain ⟨e, rfl⟩ : ∃ e : Nat, r = -(e : Int) := ⟨(-r).toNat, by omega⟩
      have htr := Dyad.valEq_trans heq (Dyad.scalePow2_valEq_neg (Dyad.ofInt 17) e)
      unfold Dyad.valEq Dyad.ofInt at htr; dsimp only at htr
      rw [Nat.zero_add, pow2Int_zero, Int.mul_one] at htr
      have hpe : 1 ≤ pow2Int e := by unfold pow2Int; have := Nat.pow_pos (a := 2) (n := e) (by omega); omega
      omega

/-- **Bonus Tier 3.5 (`Thue-Morse Aperiodic Shells`)**:
    For EVERY `r ≥ 1` with `2 * r < 2 ^ k`, there constructively exists `m` (`m + r < 2^k`)
    such that the middle-quarter slope of shell `m` (`[20*2^m, 24*2^m]`) is STRICTLY DIFFERENT
    from that of shell `m + r` (`[20*2^{m+r}, 24*2^{m+r}]`) — `4` vs `1` — refuting even
    arbitrary affine-conjugate shell periodicity! -/
theorem nssStaircase_aperiodic_shells (k r : Nat) (hr : 1 ≤ r) (h2r : 2 * r < 2 ^ k) :
    let g0 := evalNode (nssStaircaseRules k) (13 + 4 * k)
    ∃ m : Nat, m + r < 2 ^ k ∧
      ¬ ((g0 (Dyad.ofInt (24 * pow2Int (m + r)))).sub (g0 (Dyad.ofInt (20 * pow2Int (m + r))))).valEq
        (((g0 (Dyad.ofInt (24 * pow2Int m))).sub (g0 (Dyad.ofInt (20 * pow2Int m)))).scalePow2 (r : Int)) := by
  rcases theorem_thueMorse_aperiodic r hr with ⟨m, hm_le, hne⟩
  have hmr_lt : m + r < 2 ^ k := by omega
  have hm_lt : m < 2 ^ k := by omega
  refine ⟨m, hmr_lt, ?_⟩
  have hpm := evalNode_nssG0_shell_pts k hm_lt
  have hpmr := evalNode_nssG0_shell_pts k hmr_lt
  change ¬ _
  rw [hpm.1, hpm.2.1, hpmr.1, hpmr.2.1, Dyad.ofInt_sub_ofInt, Dyad.ofInt_sub_ofInt, Dyad.ofInt_scalePow2_nat]
  intro heq
  unfold Dyad.valEq Dyad.ofInt at heq; dsimp only at heq
  rw [pow2Int_zero, Int.mul_one, Int.mul_one, pow2Int_add] at heq
  have hpm_pos := pow2Int_pos m
  have hpr_pos := pow2Int_pos r
  have hpmr_pos : 0 < pow2Int m * pow2Int r := Int.mul_pos hpm_pos hpr_pos
  cases h1 : thueMorse m <;> cases h2 : thueMorse (m + r)
  · exact hne (by rw [h1, h2])
  · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ite_false, ite_true] at heq
    have : 4 * (pow2Int m * pow2Int r) = 16 * (pow2Int m * pow2Int r) := by
      have e1 : (44 * (pow2Int m * pow2Int r) + 2 - (40 * (pow2Int m * pow2Int r) + 2)) = 4 * (pow2Int m * pow2Int r) := by omega
      have e2 : (56 * pow2Int m + 2 - (40 * pow2Int m + 2)) * pow2Int r = 16 * (pow2Int m * pow2Int r) := by
        have : 56 * pow2Int m + 2 - (40 * pow2Int m + 2) = 16 * pow2Int m := by omega
        rw [this]; ac_rfl
      rw [e1, e2] at heq; exact heq
    omega
  · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ite_false, ite_true] at heq
    have : 16 * (pow2Int m * pow2Int r) = 4 * (pow2Int m * pow2Int r) := by
      have e1 : (56 * (pow2Int m * pow2Int r) + 2 - (40 * (pow2Int m * pow2Int r) + 2)) = 16 * (pow2Int m * pow2Int r) := by omega
      have e2 : (44 * pow2Int m + 2 - (40 * pow2Int m + 2)) * pow2Int r = 4 * (pow2Int m * pow2Int r) := by
        have : 44 * pow2Int m + 2 - (40 * pow2Int m + 2) = 4 * pow2Int m := by omega
        rw [this]; ac_rfl
      rw [e1, e2] at heq; exact heq
    omega
  · exact hne (by rw [h1, h2])

/-- **HEADLINE THEOREM 4 (`theorem_nonSelfSimilar_staircase_beats_all_3_orbitjump_tiers`)**
    (Strict 4-Tier OrbitJump Obstruction: `Naive ⊊ Additive ⊊ Multiplicative ⊊ Non-Self-Similar CompDAG`,
     100% choice-free!):
    For EVERY `k : Nat`, the `O(k)`-node `CompDAG` `D := nonSelfSimilarStaircase k` satisfies ALL SIX:
    1. **Linear `CompDAG` Size**: `D.size = 5 * k + 14`;
    2. **Exact Single-Query Output**: `evalNode D.rules D.root 17 = 19 * 2^{2^k} - 2`;
    3. **Tier 1 (`Naive RangeTable_DAG`) Exponential Lower Bound**: EVERY sound affine-piece table `tbl`
       for `g_0` covering the `2^k` visited orbit points satisfies **`2^k ≤ tbl.length`**;
    4. **Tier 2 (`Additive PeriodicOrbitJump`) Unconditional Impossibility**: EVERY positive period `p > 0`
       strictly fails (`g_0(17) + p < g_0(17 + p)`);
    5. **Tier 3 (`Multiplicative ScaleOrbitJump`) Unconditional Impossibility**: EVERY scaling factor `r ≥ 1`
       strictly fails (`g_0(2^r * 17) < 2^r * g_0(17)`), AND `∀ r : Int, g_0(17) ≠ 2^r * 17`;
    6. **Bonus Tier 3.5 (`Thue-Morse Aperiodic Shells`)**: for EVERY `1 ≤ r` with `2 * r < 2^k`, there
       constructively exists `m < 2^k - r` whose middle-quarter shell slope (`4` vs `1`) disagrees with shell `m + r`! -/
theorem theorem_nonSelfSimilar_staircase_beats_all_3_orbitjump_tiers (k : Nat) :
    let D := nonSelfSimilarStaircase k
    let g0 := evalNode D.rules (13 + 4 * k)
    D.size = 5 * k + 14 ∧
    evalNode D.rules D.root (Dyad.ofInt 17) = Dyad.ofInt (19 * pow2Int (2 ^ k) - 2) ∧
    (∀ (tbl : List AffPieceRec),
      IntervalTableSoundFor tbl g0 →
      (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (nssOrbitPt m)) →
      2 ^ k ≤ tbl.length) ∧
    (∀ p : Dyad, Dyad.lt Dyad.zero p →
      ¬ (g0 ((Dyad.ofInt 17).add p)).valEq ((g0 (Dyad.ofInt 17)).add p)) ∧
    (∀ r : Nat, 1 ≤ r →
      ¬ (g0 ((Dyad.ofInt 17).scalePow2 (r : Int))).valEq ((g0 (Dyad.ofInt 17)).scalePow2 (r : Int))) ∧
    (∀ r : Int, ¬ (g0 (Dyad.ofInt 17)).valEq ((Dyad.ofInt 17).scalePow2 r)) ∧
    (∀ r : Nat, 1 ≤ r → 2 * r < 2 ^ k →
      ∃ m : Nat, m + r < 2 ^ k ∧
        ¬ ((g0 (Dyad.ofInt (24 * pow2Int (m + r)))).sub (g0 (Dyad.ofInt (20 * pow2Int (m + r))))).valEq
          (((g0 (Dyad.ofInt (24 * pow2Int m))).sub (g0 (Dyad.ofInt (20 * pow2Int m)))).scalePow2 (r : Int))) := by
  dsimp only [nonSelfSimilarStaircase, CompDAG.size]
  have hroot : evalNode (nssStaircaseRules k) (13 + 5 * k) (Dyad.ofInt 17) =
               Dyad.ofInt (19 * pow2Int (2 ^ k) - 2) := by
    rw [show 13 + 5 * k = 13 + 4 * k + k by omega,
        (nssStaircase_orbit_closed_form k).2 k (Nat.le_refl k),
        (nssStaircase_orbit_closed_form k).1 (2 ^ k) (Nat.le_refl _)]
    rfl
  refine ⟨nssStaircaseRules_length k, hroot, ?_, ?_, ?_, ?_, ?_⟩
  · intro tbl hsound hcov
    let pickRec (m : Nat) : AffPieceRec :=
      match irtLookup tbl (nssOrbitPt m) with
      | some r => r
      | none => ⟨Dyad.zero, none, 0, Dyad.zero⟩
    refine length_ge_of_inj_into (2 ^ k) pickRec ?_ ?_
    · intro i j hi hj heq
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, hri_c⟩
      rcases irtLookup_some_of_exists tbl _ (hcov j hj) with ⟨rj, hlj, hrj_m, hrj_c⟩
      have heq' : ri = rj := by dsimp only [pickRec] at heq; rw [hli, hlj] at heq; exact heq
      subst heq'
      exact nssStaircase_no_piece_covers_two_orbit_pts k (hsound ri hri_m) hi hj hri_c hrj_c
    · intro i hi
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, _⟩
      dsimp only [pickRec]; rw [hli]; exact hri_m
  · intro p hp; exact (nssStaircase_no_additive_period k p hp).2
  · intro r hr; exact ((nssStaircase_no_multiplicative_scale k).1 r hr).2
  · exact (nssStaircase_no_multiplicative_scale k).2
  · intro r hr h2r; exact nssStaircase_aperiodic_shells k r hr h2r

end Tier4NonSelfSimilarCompDAG


-- =============================================================================
-- PART 4: Parametric Closed-UTLC Witness Theorems, Pure-Kernel Witnesses,
--         & Grand Master Capstone (`track60b_pl_ivt_fixed_germ_and_orbit_tier4_master`)
-- =============================================================================

section Track60BWitnessesAndCapstone

-- -----------------------------------------------------------------------------
-- 4.0  Computable `PAHomeo.wfBool` Verifier (Zero-Cost Kernel WF Proofs)
-- -----------------------------------------------------------------------------

def Dyad.valEqBool (a b : Dyad) : Bool :=
  decide (a.num * pow2Int b.exp = b.num * pow2Int a.exp)

theorem Dyad.valEqBool_eq_true (a b : Dyad) : a.valEqBool b = true ↔ a.valEq b := by
  unfold Dyad.valEqBool Dyad.valEq
  exact ⟨of_decide_eq_true, decide_eq_true⟩

def segChainWFBool : Dyad → List PASeg → Dyad → Int → Dyad → Bool
  | curLo, [], tailLo, _, _ => decide (curLo = tailLo)
  | curLo, s :: rest, tailLo, tSlope, tOffset =>
    decide (s.lo = curLo) && s.lo.ltBool s.hi &&
    (match rest with
     | [] => decide (s.hi = tailLo) && (s.eval s.hi).valEqBool ((tailLo.scalePow2 tSlope).add tOffset)
     | s' :: _ => decide (s.hi = s'.lo) && (s.eval s.hi).valEqBool (s'.eval s'.lo)) &&
    segChainWFBool s.hi rest tailLo tSlope tOffset

theorem segChainWF_of_wfBool : ∀ (segs : List PASeg) (curLo tailLo : Dyad) (tSlope : Int) (tOffset : Dyad),
    segChainWFBool curLo segs tailLo tSlope tOffset = true →
    SegChainWF curLo segs tailLo tSlope tOffset := by
  intro segs
  induction segs with
  | nil =>
    intro curLo tailLo tSlope tOffset h
    unfold segChainWFBool at h; unfold SegChainWF
    exact of_decide_eq_true h
  | cons s rest ih =>
    intro curLo tailLo tSlope tOffset h
    unfold segChainWFBool at h; unfold SegChainWF
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hlo, hlt⟩, hcont⟩, hrest⟩
    refine ⟨of_decide_eq_true hlo, (Dyad.ltBool_eq_true ..).mp hlt, ?_, ih s.hi tailLo tSlope tOffset hrest⟩
    cases rest with
    | nil =>
      simp only [Bool.and_eq_true] at hcont
      exact ⟨of_decide_eq_true hcont.1, (Dyad.valEqBool_eq_true ..).mp hcont.2⟩
    | cons s' rest' =>
      simp only [Bool.and_eq_true] at hcont
      exact ⟨of_decide_eq_true hcont.1, (Dyad.valEqBool_eq_true ..).mp hcont.2⟩

def PAHomeo.wfBool (g : PAHomeo) : Bool :=
  segChainWFBool Dyad.zero g.segs g.tailLo g.tailSlope g.tailOffset

theorem PAHomeo.wf_of_wfBool {g : PAHomeo} (h : g.wfBool = true) : g.WF :=
  segChainWF_of_wfBool g.segs Dyad.zero g.tailLo g.tailSlope g.tailOffset h

-- -----------------------------------------------------------------------------
-- 4.1  Parametric Closed-UTLC Infinite Family #1:
--      Track 59C's `Cpl_H7jK1_n{k}e1` (`∀ k ≥ 2`, `ab = (0,0)` `S4b` Commutator!)
--      Germ: `[1/2, 1] -> 2^{-(2k-1)} * x + (2^k - 1)^2 / 2^{2k}`,
--      Exact Attracting Fixed Point: `p_*(k) = (2^k - 1)^2 / (2^{2k} - 2)`!
-- -----------------------------------------------------------------------------

def cplH7jK1GermPiece (k : Nat) : AffPieceRec :=
  { lo := ⟨1, 1⟩
    hi := Dyad.ofInt 1
    slope := -((2 * k - 1 : Nat) : Int)
    offset := ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 * k⟩ }

theorem theorem_cplH7jK1_parametric_fixed_germ (k : Nat) (hk : 2 ≤ k)
    (g : Dyad → Dyad)
    (hagree : ∀ t : Dyad, Dyad.le ⟨1, 1⟩ t → Dyad.le t (Dyad.ofInt 1) →
      g t = (cplH7jK1GermPiece k).eval t) :
    let d := 2 * k - 1
    let pStar : RatQ :=
      ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 ^ (2 * k) - 2, by
        have h4 : 4 ≤ 2 ^ (2 * k) := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega⟩
    ∃ fg : SelfCapturingFixedGerm g,
      fg.lo = ⟨1, 1⟩ ∧
      fg.hi = Dyad.ofInt 1 ∧
      fg.slope = -(d : Int) ∧
      fg.slope ≤ -3 ∧
      (g (Dyad.ofInt 1)).valEq ⟨pow2Int (2 * k) - 2 * pow2Int k + 3, 2 * k⟩ ∧
      fg.fixedPt.valEq pStar ∧
      RatQ.lt (RatQ.ofDyad ⟨1, 1⟩) fg.fixedPt ∧
      RatQ.lt fg.fixedPt (RatQ.ofDyad (Dyad.ofInt 1)) ∧
      (∀ n : Nat,
        Dyad.le ⟨1, 1⟩ (iter g n (Dyad.ofInt 1)) ∧
        Dyad.le (iter g n (Dyad.ofInt 1)) (Dyad.ofInt 1) ∧
        RatQ.le ((RatQ.ofDyad (iter g n (Dyad.ofInt 1))).sub fg.fixedPt).abs
          (((RatQ.ofDyad (Dyad.ofInt 1)).sub fg.fixedPt).abs.scalePow2 (-(n : Int)))) := by
  let d := 2 * k - 1
  have hd3 : 3 ≤ d := by omega
  have h2k_eq : 2 * k = d + 1 := by omega
  have hpow2k_d : pow2Int (2 * k) = 2 * pow2Int d := by
    rw [h2k_eq, pow2Int_succ]
  have hpow2k_sq : pow2Int (2 * k) = pow2Int k * pow2Int k := by
    rw [show 2 * k = k + k by omega, pow2Int_add]
  have hpk4 : 4 ≤ pow2Int k := by
    unfold pow2Int
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hsq_exp : (pow2Int k - 1) * (pow2Int k - 1) = pow2Int (2 * k) - 2 * pow2Int k + 1 := by
    rw [hpow2k_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have hge4k : 4 * pow2Int k ≤ pow2Int (2 * k) := by
    rw [hpow2k_sq]
    exact Int.mul_le_mul_of_nonneg_right hpk4 (by omega)
  have hlo_lt : Dyad.lt ⟨1, 1⟩ ((cplH7jK1GermPiece k).eval ⟨1, 1⟩) := by
    unfold cplH7jK1GermPiece AffPieceRec.eval; dsimp only
    have hsc := Dyad.scalePow2_valEq_neg ⟨1, 1⟩ d
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1, 1 + d⟩ ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 * k⟩)
    refine (Dyad.valEq_congr_lt (Dyad.valEq_refl _) hraw).mpr ?_
    unfold Dyad.lt; dsimp only
    have h1d : 1 + d = 2 * k := by omega
    rw [h1d, pow2Int_add, hsq_exp]
    have hp1 : pow2Int 1 = 2 := rfl
    rw [hp1, Int.one_mul, Int.one_mul]
    have hp2k := pow2Int_pos (2 * k)
    have hL : pow2Int (2 * k) * pow2Int (2 * k) <
              (2 * pow2Int (2 * k) - 4 * pow2Int k + 4) * pow2Int (2 * k) :=
      Int.mul_lt_mul_of_pos_right (by omega) hp2k
    have hR : (pow2Int (2 * k) + (pow2Int (2 * k) - 2 * pow2Int k + 1) * pow2Int (2 * k)) * 2 =
              (2 * pow2Int (2 * k) - 4 * pow2Int k + 4) * pow2Int (2 * k) := by
      rw [Int.add_mul, Int.mul_comm (pow2Int (2 * k)) 2]
      have hsub : (pow2Int (2 * k) - 2 * pow2Int k + 1) * pow2Int (2 * k) * 2 =
                  (2 * pow2Int (2 * k) - 4 * pow2Int k + 2) * pow2Int (2 * k) := by
        rw [Int.mul_assoc, Int.mul_comm (pow2Int (2 * k)) 2, ← Int.mul_assoc]
        congr 1; omega
      rw [hsub, ← Int.add_mul]; congr 1; omega
    rw [hR]; exact hL
  have hg1_val : ((cplH7jK1GermPiece k).eval (Dyad.ofInt 1)).valEq
                 ⟨pow2Int (2 * k) - 2 * pow2Int k + 3, 2 * k⟩ := by
    unfold cplH7jK1GermPiece AffPieceRec.eval Dyad.ofInt; dsimp only
    have hsc := Dyad.scalePow2_valEq_neg ⟨1, 0⟩ d
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr hsc (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1, 0 + d⟩ ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 * k⟩)
    refine Dyad.valEq_trans hraw ?_
    unfold Dyad.valEq; dsimp only
    rw [Nat.zero_add, pow2Int_add, Int.one_mul, hsq_exp, hpow2k_d]
    have hnum : 2 * pow2Int d + (2 * pow2Int d - 2 * pow2Int k + 1) * pow2Int d =
                (2 * pow2Int d - 2 * pow2Int k + 3) * pow2Int d := by
      have : 2 * pow2Int d = 2 * pow2Int d := rfl
      rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]; omega
    rw [hnum, Int.mul_assoc, Int.mul_comm (pow2Int d) (2 * pow2Int d), ← Int.mul_assoc]
  have hhi_lt : Dyad.lt ((cplH7jK1GermPiece k).eval (Dyad.ofInt 1)) (Dyad.ofInt 1) := by
    refine (Dyad.valEq_congr_lt hg1_val (Dyad.valEq_refl _)).mpr ?_
    unfold Dyad.lt Dyad.ofInt; dsimp only
    rw [pow2Int_zero, Int.mul_one, Int.one_mul]; omega
  let fg : SelfCapturingFixedGerm g :=
    { lo := ⟨1, 1⟩
      hi := Dyad.ofInt 1
      slope := -(d : Int)
      offset := ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 * k⟩
      hslope_neg := by omega
      hlo_le_hi := by decide
      hmap_lo := Dyad.le_of_lt hlo_lt
      hmap_hi := Dyad.le_of_lt hhi_lt
      hagree := hagree }
  have hfp_eq : fg.fixedPt.valEq
      ⟨(pow2Int k - 1) * (pow2Int k - 1), 2 ^ (2 * k) - 2, by
        have h4 : 4 ≤ 2 ^ (2 * k) := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega⟩ := by
    unfold SelfCapturingFixedGerm.fixedPt fixedPtRatQ RatQ.valEq; dsimp only [fg]
    have htn : (-(-(d : Int))).toNat = d := by omega
    rw [htn]
    have hd2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have h2k_nat : 2 ^ (2 * k) = 2 * 2 ^ d := by rw [h2k_eq, Nat.pow_succ]; omega
    have hcast1 : ((2 ^ (2 * k) - 2 : Nat) : Int) = 2 * ((2 ^ d - 1 : Nat) : Int) := by omega
    have hcast2 : ((2 ^ (2 * k) : Nat) : Int) = 2 * pow2Int d := by unfold pow2Int; omega
    rw [Int.natCast_mul, hcast1, hcast2]
    ac_rfl
  refine ⟨fg, rfl, rfl, rfl, by dsimp only [fg]; omega, ?_, hfp_eq,
    fixedPtRatQ_gt_lo fg.hslope_neg hlo_lt, fixedPtRatQ_lt_hi fg.hslope_neg hhi_lt, ?_⟩
  · rw [hagree (Dyad.ofInt 1) (by decide) (Dyad.le_refl _)]; exact hg1_val
  · intro n
    have hcap := fg.capture_forever (Dyad.ofInt 1) (Dyad.ofInt_isCanon 1) (by dsimp only [fg]; decide) (Dyad.le_refl _) n
    have hgeo := fg.geometric_convergence (Dyad.ofInt 1) (Dyad.ofInt_isCanon 1) (by dsimp only [fg]; decide) (Dyad.le_refl _) n
    exact ⟨hcap.1, hcap.2.1, hgeo.2⟩

-- -----------------------------------------------------------------------------
-- 4.2  Parametric Closed-UTLC Infinite Family #2:
--      Sprint 58D/59D `(H2)` Equal-Wire Expanding `utEqExp_H2(k)` (`∀ k ≥ 3`)
--      Exact 6-piece `PAHomeo` obeying `(H1)` + `a_0 = k - 2 ≥ 1`,
--      PL-IVT-forced interior fixed germ `[1/2^{k+1}, 1/4] -> (1/4)x + 1/16`, `p_* = 1/12`!
-- -----------------------------------------------------------------------------

def utEqExpH2PA (k : Nat) : PAHomeo :=
  { segs :=
      [ ⟨Dyad.zero, ⟨1, k + 2⟩, ((k - 2 : Nat) : Int), Dyad.zero⟩,
        ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩,
        ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩,
        ⟨⟨1, 2⟩, ⟨3, 3⟩, 0, ⟨-1, 3⟩⟩,
        ⟨⟨3, 3⟩, ⟨1, 1⟩, 1, ⟨-1, 1⟩⟩ ]
    tailLo := ⟨1, 1⟩
    tailSlope := 0
    tailOffset := Dyad.zero }

theorem utEqExpH2PA_wf (k : Nat) (hk : 3 ≤ k) : (utEqExpH2PA k).WF := by
  unfold PAHomeo.WF utEqExpH2PA SegChainWF; dsimp only
  have hlt0 : Dyad.lt Dyad.zero ⟨1, k + 2⟩ := by
    unfold Dyad.lt Dyad.zero; dsimp only; rw [pow2Int_zero, Int.zero_mul, Int.one_mul]; omega
  have hlt1 : Dyad.lt ⟨1, k + 2⟩ ⟨1, k + 1⟩ := by
    unfold Dyad.lt; dsimp only; rw [pow2Int_succ (k + 1), Int.one_mul, Int.one_mul]
    have := pow2Int_pos (k + 1); omega
  have hlt2 : Dyad.lt ⟨1, k + 1⟩ ⟨1, 2⟩ := by
    unfold Dyad.lt; dsimp only; rw [Int.one_mul, Int.one_mul]
    have h4 : pow2Int 2 = 4 := rfl
    have hge8 : 8 ≤ pow2Int (k + 1) := by
      unfold pow2Int
      have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have hc01 : (PASeg.eval ⟨Dyad.zero, ⟨1, k + 2⟩, ((k - 2 : Nat) : Int), Dyad.zero⟩ ⟨1, k + 2⟩).valEq
              (PASeg.eval ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩ ⟨1, k + 2⟩) := by
    unfold PASeg.eval
    have hL := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos ⟨1, k + 2⟩ (k - 2)) (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1 * pow2Int (k - 2), k + 2⟩ Dyad.zero)
    have hR := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg ⟨1, k + 2⟩ 1) (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1, (k + 2) + 1⟩ ⟨pow2Int (k - 1) - 1, k + 3⟩)
    refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
    unfold Dyad.valEq Dyad.zero; dsimp only
    rw [pow2Int_zero, Nat.add_zero, Int.zero_mul, Int.add_zero, Int.one_mul, Int.one_mul, Int.mul_one]
    have hkm1 : pow2Int (k - 1) = 2 * pow2Int (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow2Int_succ]
    have hpk3 : pow2Int (k + 3) = 2 * pow2Int (k + 2) := by rw [pow2Int_succ]
    rw [show k + 2 + 1 = k + 3 by omega, pow2Int_add]
    have hnum : pow2Int (k + 3) + (pow2Int (k - 1) - 1) * pow2Int (k + 3) =
                pow2Int (k - 1) * pow2Int (k + 3) := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [hnum, hkm1, hpk3]; ac_rfl
  have hc12 : (PASeg.eval ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩ ⟨1, k + 1⟩).valEq
              (PASeg.eval ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩ ⟨1, k + 1⟩) := by
    unfold PASeg.eval
    have hL := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg ⟨1, k + 1⟩ 1) (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1, (k + 1) + 1⟩ ⟨pow2Int (k - 1) - 1, k + 3⟩)
    have hR := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg ⟨1, k + 1⟩ 2) (Dyad.valEq_refl _))
      (Dyad.add_valEq_raw ⟨1, (k + 1) + 2⟩ ⟨1, 4⟩)
    refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
    unfold Dyad.valEq; dsimp only
    rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, Int.one_mul, Int.one_mul]
    have hpk3 : pow2Int (k + 3) = 2 * pow2Int (k + 2) := by rw [pow2Int_succ (k + 2)]
    have hpk3_16 : pow2Int (k + 3) = 16 * pow2Int (k - 1) := by
      rw [show k + 3 = 4 + (k - 1) by omega, pow2Int_add]; rfl
    have h4 : pow2Int 4 = 16 := rfl
    have hLnum : pow2Int (k + 3) + (pow2Int (k - 1) - 1) * pow2Int (k + 2) =
                 (pow2Int (k - 1) + 1) * pow2Int (k + 2) := by
      rw [hpk3, Int.sub_mul, Int.add_mul, Int.one_mul]; omega
    have hRnum : 16 + pow2Int (k + 3) = 16 * (pow2Int (k - 1) + 1) := by
      rw [hpk3_16]; omega
    rw [h4, hLnum, hRnum, pow2Int_add (k + 3) 4, pow2Int_add (k + 2) (k + 3), h4]; ac_rfl
  exact ⟨rfl, hlt0, ⟨rfl, hc01⟩,
    ⟨rfl, hlt1, ⟨rfl, hc12⟩,
      ⟨rfl, hlt2, ⟨rfl, by dsimp only [PASeg.eval]; decide⟩,
        ⟨rfl, by decide, ⟨rfl, by decide⟩,
          ⟨rfl, by decide, ⟨rfl, by decide⟩, rfl⟩⟩⟩⟩⟩

theorem utEqExpH2PA_H1 (k : Nat) (hk : 3 ≤ k) : RightmostLeId (utEqExpH2PA k) := by
  have hwf := utEqExpH2PA_wf k hk
  right
  refine ⟨⟨1, 1⟩, by decide, ?_, ⟨3, 3⟩, by decide, ?_⟩
  · intro t ht
    unfold PAHomeo.eval
    rw [evalSegChain_tail hwf ht]
    dsimp only [utEqExpH2PA]
    have h1 := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos t 0) (Dyad.valEq_refl Dyad.zero))
      (Dyad.add_valEq_raw ⟨t.num * pow2Int 0, t.exp⟩ Dyad.zero)
    refine Dyad.valEq_trans h1 ?_
    unfold Dyad.valEq Dyad.zero; dsimp only
    rw [pow2Int_zero, Int.mul_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]
  · intro t hgt hlt
    have hgt_14 : Dyad.lt ⟨1, 2⟩ t := Dyad.lt_trans (by decide) hgt
    have hgt_kp1 : Dyad.lt ⟨1, k + 1⟩ t := by
      have h1 : Dyad.lt ⟨1, k + 1⟩ ⟨1, 2⟩ := by
        unfold Dyad.lt; dsimp only; rw [Int.one_mul, Int.one_mul]
        have hge8 : 8 ≤ pow2Int (k + 1) := by
          unfold pow2Int; have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
        have h4 : pow2Int 2 = 4 := rfl; omega
      exact Dyad.lt_trans h1 hgt_14
    have hgt_kp2 : Dyad.lt ⟨1, k + 2⟩ t := by
      have h1 : Dyad.lt ⟨1, k + 2⟩ ⟨1, k + 1⟩ := by
        unfold Dyad.lt; dsimp only; rw [pow2Int_succ (k + 1), Int.one_mul, Int.one_mul]; have := pow2Int_pos (k + 1); omega
      exact Dyad.lt_trans h1 hgt_kp1
    have hnot0 : t.leBool ⟨1, k + 2⟩ ≠ true := fun h => Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt_kp2 ((Dyad.leBool_eq_true ..).mp h))
    have hnot1 : t.leBool ⟨1, k + 1⟩ ≠ true := fun h => Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt_kp1 ((Dyad.leBool_eq_true ..).mp h))
    have hnot2 : t.leBool ⟨1, 2⟩ ≠ true := fun h => Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt_14 ((Dyad.leBool_eq_true ..).mp h))
    have hnot3 : t.leBool ⟨3, 3⟩ ≠ true := fun h => Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt ((Dyad.leBool_eq_true ..).mp h))
    have hle4 : t.leBool ⟨1, 1⟩ = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_of_lt hlt)
    have hev : (utEqExpH2PA k).eval t = (t.scalePow2 1).add ⟨-1, 1⟩ := by
      unfold PAHomeo.eval utEqExpH2PA; dsimp only
      unfold evalSegChain; rw [if_neg hnot0]
      unfold evalSegChain; rw [if_neg hnot1]
      unfold evalSegChain; rw [if_neg hnot2]
      unfold evalSegChain; rw [if_neg hnot3]
      unfold evalSegChain; rw [if_pos hle4]; rfl
    rw [hev]
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos t 1) (Dyad.valEq_refl ⟨-1, 1⟩))
      (Dyad.add_valEq_raw ⟨t.num * pow2Int 1, t.exp⟩ ⟨-1, 1⟩)
    refine (Dyad.valEq_congr_lt hraw (Dyad.valEq_refl t)).mpr ?_
    unfold Dyad.lt at hlt ⊢; dsimp only at hlt ⊢
    have hp1 : pow2Int 1 = 2 := rfl
    rw [hp1, Int.one_mul] at hlt
    rw [pow2Int_add, hp1]
    have hpt := pow2Int_pos t.exp
    have hmul : (t.num * 2 - pow2Int t.exp) * pow2Int t.exp < t.num * pow2Int t.exp := by
      have : t.num * 2 - pow2Int t.exp < t.num := by omega
      exact Int.mul_lt_mul_of_pos_right this hpt
    have hL : (t.num * 2 * 2 + -1 * pow2Int t.exp) * pow2Int t.exp =
              (2 * (t.num * 2 - pow2Int t.exp) + pow2Int t.exp) * pow2Int t.exp := by congr 1; omega
    have hR : t.num * (pow2Int t.exp * 2) = (2 * t.num) * pow2Int t.exp := by ac_rfl
    rw [hR]
    exact Int.mul_lt_mul_of_pos_right (by omega) hpt

theorem theorem_utEqExpH2_parametric_paHomeo_pl_ivt (k : Nat) (hk : 3 ≤ k) :
    let g := utEqExpH2PA k
    g.WF ∧
    RightmostLeId g ∧
    (∃ (r : Dyad) (fg : SelfCapturingFixedGerm g.eval),
      RightmostLtId g r ∧
      Dyad.lt Dyad.zero fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.lt fg.hi r ∧
      fg.slope ≤ -1 ∧
      RatQ.lt (RatQ.ofDyad Dyad.zero) fg.fixedPt ∧
      RatQ.lt fg.fixedPt (RatQ.ofDyad r) ∧
      (RatQ.affEval fg.slope fg.offset fg.fixedPt).valEq fg.fixedPt) ∧
    (∃ fg : SelfCapturingFixedGerm g.eval,
      fg.lo = ⟨1, k + 1⟩ ∧ fg.hi = ⟨1, 2⟩ ∧ fg.slope = -2 ∧ fg.offset = ⟨1, 4⟩ ∧
      fg.fixedPt.valEq ⟨1, 12, by omega⟩) := by
  have hwf := utEqExpH2PA_wf k hk
  have hH1 := utEqExpH2PA_H1 k hk
  -- Explicit `SelfCapturingFixedGerm` on `seg2 = [1/2^{k+1}, 1/4] -> (1/4)x + 1/16`, `p_* = 1/12`!
  have hlo_le : Dyad.le ⟨1, k + 1⟩ ⟨1, 2⟩ := by
    unfold Dyad.le; dsimp only; rw [Int.one_mul, Int.one_mul]
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold pow2Int; omega
  have hmap_lo : Dyad.le ⟨1, k + 1⟩ ((AffPieceRec.mk ⟨1, k + 1⟩ (some ⟨1, 2⟩) (-2) ⟨1, 4⟩).eval ⟨1, k + 1⟩) := by
    unfold AffPieceRec.eval; dsimp only
    have hraw := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg ⟨1, k + 1⟩ 2) (Dyad.valEq_refl ⟨1, 4⟩))
      (Dyad.add_valEq_raw ⟨1, (k + 1) + 2⟩ ⟨1, 4⟩)
    refine (Dyad.valEq_congr_le (Dyad.valEq_refl _) hraw).mpr ?_
    unfold Dyad.le; dsimp only
    rw [pow2Int_add, Int.one_mul, Int.one_mul, Int.one_mul]
    have h16 : pow2Int 4 = 16 := rfl
    have hge16 : 16 ≤ pow2Int (k + 1) := by
      unfold pow2Int; have : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpk3 : pow2Int ((k + 1) + 2) = 4 * pow2Int (k + 1) := by
      rw [pow2Int_add]; have : pow2Int 2 = 4 := rfl; rw [this]; ac_rfl
    rw [h16, hpk3]
    have hpos := pow2Int_pos (k + 1)
    have h1 : 64 * pow2Int (k + 1) ≤ (16 + 4 * pow2Int (k + 1)) * pow2Int (k + 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hL : 4 * pow2Int (k + 1) * 16 = 64 * pow2Int (k + 1) := by ac_rfl
    rw [hL]; exact h1
  have hagr2 : ∀ t : Dyad, Dyad.le ⟨1, k + 1⟩ t → Dyad.le t ⟨1, 2⟩ →
      (utEqExpH2PA k).eval t = (AffPieceRec.mk ⟨1, k + 1⟩ (some ⟨1, 2⟩) (-2) ⟨1, 4⟩).eval t := by
    intro t hlo hhi
    have hlt0 : Dyad.lt ⟨1, k + 2⟩ ⟨1, k + 1⟩ := by
      unfold Dyad.lt; dsimp only; rw [pow2Int_succ (k + 1), Int.one_mul, Int.one_mul]; have := pow2Int_pos (k + 1); omega
    have hnot0 : t.leBool ⟨1, k + 2⟩ ≠ true := fun h =>
      Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le (Dyad.lt_of_lt_of_le hlt0 hlo) ((Dyad.leBool_eq_true ..).mp h))
    have hle2 : t.leBool ⟨1, 2⟩ = true := (Dyad.leBool_eq_true ..).mpr hhi
    unfold PAHomeo.eval utEqExpH2PA; dsimp only
    unfold evalSegChain; rw [if_neg hnot0]
    unfold evalSegChain
    by_cases h1 : t.leBool ⟨1, k + 1⟩ = true
    · rw [if_pos h1]
      have ht_eq : t.valEq ⟨1, k + 1⟩ := by
        have hle1 := (Dyad.leBool_eq_true ..).mp h1
        unfold Dyad.le at hlo hle1; unfold Dyad.valEq; omega
      -- Continuity at `⟨1, k + 1⟩` gives exact equality (both sides are canonical via `Dyad.add`)
      have hseg1_eq : (PASeg.eval ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩ t).valEq
                      (PASeg.eval ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩ ⟨1, k + 1⟩) :=
        Dyad.add_valEq_congr (Dyad.scalePow2_valEq_congr ht_eq (-1)) (Dyad.valEq_refl _)
      have hseg2_eq : (PASeg.eval ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩ ⟨1, k + 1⟩).valEq
                      (PASeg.eval ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩ t) :=
        Dyad.add_valEq_congr (Dyad.scalePow2_valEq_congr ht_eq.symm (-2)) (Dyad.valEq_refl _)
      have hc12 : (PASeg.eval ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩ ⟨1, k + 1⟩).valEq
                  (PASeg.eval ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩ ⟨1, k + 1⟩) := hwf.2.2.2.2.2.1.2
      exact Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..)
        (Dyad.valEq_trans hseg1_eq (Dyad.valEq_trans hc12 hseg2_eq))
    · rw [if_neg h1]; unfold evalSegChain; rw [if_pos hle2]; rfl
  let fg12 : SelfCapturingFixedGerm (utEqExpH2PA k).eval :=
    { lo := ⟨1, k + 1⟩
      hi := ⟨1, 2⟩
      slope := -2
      offset := ⟨1, 4⟩
      hslope_neg := by omega
      hlo_le_hi := hlo_le
      hmap_lo := hmap_lo
      hmap_hi := by dsimp only [AffPieceRec.eval]; decide
      hagree := hagr2 }
  have hplivt := theorem_H1_and_a0_pos_forces_interior_fixed_germ (utEqExpH2PA k) hwf hH1
    ⟨Dyad.zero, ⟨1, k + 2⟩, ((k - 2 : Nat) : Int), Dyad.zero⟩
    [ ⟨⟨1, k + 2⟩, ⟨1, k + 1⟩, -1, ⟨pow2Int (k - 1) - 1, k + 3⟩⟩,
      ⟨⟨1, k + 1⟩, ⟨1, 2⟩, -2, ⟨1, 4⟩⟩,
      ⟨⟨1, 2⟩, ⟨3, 3⟩, 0, ⟨-1, 3⟩⟩,
      ⟨⟨3, 3⟩, ⟨1, 1⟩, 1, ⟨-1, 1⟩⟩ ]
    rfl (Dyad.valEq_refl Dyad.zero) (by dsimp only; omega)
  exact ⟨hwf, hH1, hplivt, ⟨fg12, rfl, rfl, rfl, rfl, by unfold SelfCapturingFixedGerm.fixedPt fixedPtRatQ RatQ.valEq; dsimp only [fg12]; rfl⟩⟩

-- -----------------------------------------------------------------------------
-- 4.3  Concrete Closed-UTLC Flagships & Pure-Kernel `by decide` Witness
--      (`utEqExp_H2(3)`, `utE_pr6` [B=3], `H2_3 ∘ L^2(H2_3)` [B=4],
--       `Cpl_3way@st1258/1931`, & Tier-4 `nonSelfSimilarStaircase 3`)
-- -----------------------------------------------------------------------------

/-- Exact 10-piece `PAHomeo` of Sprint 58D/59B/60B flagship `utE_pr6` (`B = 3` pieces, `p_* = 5/48`). -/
def utE_pr6_PA : PAHomeo :=
  { segs :=
      [ ⟨Dyad.zero, ⟨1, 5⟩, 1, Dyad.zero⟩,
        ⟨⟨1, 5⟩, ⟨1, 4⟩, 0, ⟨1, 5⟩⟩,
        ⟨⟨1, 4⟩, ⟨1, 3⟩, -2, ⟨5, 6⟩⟩,
        ⟨⟨1, 3⟩, ⟨1, 2⟩, -3, ⟨3, 5⟩⟩,
        ⟨⟨1, 2⟩, ⟨5, 4⟩, -2, ⟨1, 4⟩⟩,
        ⟨⟨5, 4⟩, ⟨11, 5⟩, -1, ⟨-1, 6⟩⟩,
        ⟨⟨11, 5⟩, ⟨23, 6⟩, 1, ⟨-17, 5⟩⟩,
        ⟨⟨23, 6⟩, ⟨3, 3⟩, 2, ⟨-5, 2⟩⟩,
        ⟨⟨3, 3⟩, ⟨1, 1⟩, 1, ⟨-1, 1⟩⟩ ]
    tailLo := ⟨1, 1⟩
    tailSlope := 0
    tailOffset := Dyad.zero }

/-- Exact 8-piece `PAHomeo` of Pillar 1 `(H2)` equal-wire expanding `H2_3 ∘ L^2(H2_3)`
    (`B = 4` transient pieces before interior germ `[1/256, 1/32] -> (1/2)x + 1/128`, `p_* = 1/64`)! -/
def utH2_3_comp_L2_PA : PAHomeo :=
  { segs :=
      [ ⟨Dyad.zero, ⟨1, 9⟩, 2, Dyad.zero⟩,
        ⟨⟨1, 9⟩, ⟨1, 8⟩, 0, ⟨3, 9⟩⟩,
        ⟨⟨1, 8⟩, ⟨1, 5⟩, -1, ⟨1, 7⟩⟩,
        ⟨⟨1, 5⟩, ⟨1, 4⟩, -2, ⟨1, 6⟩⟩,
        ⟨⟨1, 4⟩, ⟨1, 3⟩, -1, Dyad.zero⟩,
        ⟨⟨1, 3⟩, ⟨3, 4⟩, 0, ⟨-1, 4⟩⟩,
        ⟨⟨3, 4⟩, ⟨1, 2⟩, 1, ⟨-1, 2⟩⟩ ]
    tailLo := ⟨1, 2⟩
    tailSlope := 0
    tailOffset := Dyad.zero }

/-- **Pure-Kernel Witness (`theorem_track60b_kernel_witness`, ZERO dependencies, `by decide`)**:
    Executes directly inside Lean's kernel on Pillar 1's sharpest closed-UTLC & Tier-4 witnesses:
    1. `utEqExp_H2(3)`: WF + `paIVTFindGerm` extracts `[1/16, 1/4] -> (1/4)x + 1/16`, `p_* = 1/12`;
    2. `utE_pr6` (`B = 3`): WF + `paIVTFindGerm` extracts `[1/16, 1/8] -> (1/4)x + 5/64`, `p_* = 5/48`,
       plus exact 4-step trajectory `15/32 -> 7/16 -> 3/8 -> 1/4 -> 1/8` into germ;
    3. `H2_3 ∘ L^2(H2_3)` (`B = 4`!): WF + `paIVTFindGerm` extracts `[1/256, 1/32] -> (1/2)x + 1/128`, `p_* = 1/64`,
       plus exact 4-step / 4-piece trajectory `7/32 -> 3/16 -> 1/8 -> 1/16 -> 1/32` into germ;
    4. `Cpl_3way@st1258` (`[5, 6] -> (1/2)x + 3`, `p_* = 6`, `g(1) = 323/64 ∈ [5, 6]`) &
       `Cpl_3way@st1931` (`[3, 4] -> (1/4)x + 5/2`, `p_* = 10/3`, `g(1) = 99/32 ∈ [3, 4]`);
    5. `nonSelfSimilarStaircase 3` (`29` nodes): `root(17) = 4862 = 19 * 2^8 - 2`, `g_0(17) = 36`,
       non-additivity `g_0(18) = 38 ≠ 37`, non-scaling `g_0(34) = 70 ≠ 72`, AND Thue-Morse
       aperiodicity on all 8 shells (`r = 1, 2, 3`)! -/
theorem theorem_track60b_kernel_witness :
    -- (1) `utEqExp_H2(3)`
    (utEqExpH2PA 3).wfBool = true ∧
    paIVTFindGerm (utEqExpH2PA 3) ⟨1, 5⟩ ⟨3, 3⟩ = ⟨⟨1, 4⟩, some ⟨1, 2⟩, -2, ⟨1, 4⟩⟩ ∧
    (fixedPtRatQ (-2) ⟨1, 4⟩ (by decide)).valEq ⟨1, 12, by decide⟩ ∧
    -- (2) `utE_pr6` (`B = 3`, `p_* = 5/48`)
    utE_pr6_PA.wfBool = true ∧
    paIVTFindGerm utE_pr6_PA ⟨1, 5⟩ ⟨3, 3⟩ = ⟨⟨1, 4⟩, some ⟨1, 3⟩, -2, ⟨5, 6⟩⟩ ∧
    (fixedPtRatQ (-2) ⟨5, 6⟩ (by decide)).valEq ⟨5, 48, by decide⟩ ∧
    utE_pr6_PA.eval ⟨15, 5⟩ = ⟨7, 4⟩ ∧
    utE_pr6_PA.eval ⟨7, 4⟩ = ⟨3, 3⟩ ∧
    utE_pr6_PA.eval ⟨3, 3⟩ = ⟨1, 2⟩ ∧
    utE_pr6_PA.eval ⟨1, 2⟩ = ⟨1, 3⟩ ∧
    -- (3) `H2_3 ∘ L^2(H2_3)` (`B = 4`, `p_* = 1/64`)
    utH2_3_comp_L2_PA.wfBool = true ∧
    paIVTFindGerm utH2_3_comp_L2_PA ⟨1, 9⟩ ⟨3, 4⟩ = ⟨⟨1, 8⟩, some ⟨1, 5⟩, -1, ⟨1, 7⟩⟩ ∧
    (fixedPtRatQ (-1) ⟨1, 7⟩ (by decide)).valEq ⟨1, 64, by decide⟩ ∧
    utH2_3_comp_L2_PA.eval ⟨7, 5⟩ = ⟨3, 4⟩ ∧
    utH2_3_comp_L2_PA.eval ⟨3, 4⟩ = ⟨1, 3⟩ ∧
    utH2_3_comp_L2_PA.eval ⟨1, 3⟩ = ⟨1, 4⟩ ∧
    utH2_3_comp_L2_PA.eval ⟨1, 4⟩ = ⟨1, 5⟩ ∧
    -- (4) `Cpl_3way@st1258` & `@st1931`
    (fixedPtRatQ (-1) (Dyad.ofInt 3) (by decide)).valEq ⟨6, 1, by decide⟩ ∧
    (AffPieceRec.mk (Dyad.ofInt 5) (some (Dyad.ofInt 6)) (-1) (Dyad.ofInt 3)).containsBool ⟨323, 6⟩ = true ∧
    (fixedPtRatQ (-2) ⟨5, 1⟩ (by decide)).valEq ⟨10, 3, by decide⟩ ∧
    (AffPieceRec.mk (Dyad.ofInt 3) (some (Dyad.ofInt 4)) (-2) ⟨5, 1⟩).containsBool ⟨99, 5⟩ = true ∧
    -- (5) Tier-4 `nonSelfSimilarStaircase 3`
    (nssStaircaseRules 3).length = 29 ∧
    evalNode (nssStaircaseRules 3) 28 (Dyad.ofInt 17) = Dyad.ofInt 4862 ∧
    evalNode (nssStaircaseRules 3) 25 (Dyad.ofInt 17) = Dyad.ofInt 36 ∧
    evalNode (nssStaircaseRules 3) 25 (Dyad.ofInt 18) = Dyad.ofInt 38 ∧
    evalNode (nssStaircaseRules 3) 25 (Dyad.ofInt 34) = Dyad.ofInt 70 ∧
    (List.range 8).map thueMorse = [false, true, true, false, true, false, false, true] ∧
    evalNode (nssStaircaseRules 3) 25 (Dyad.ofInt 24) = Dyad.ofInt 58 ∧
    evalNode (nssStaircaseRules 3) 25 (Dyad.ofInt 48) = Dyad.ofInt 90 := by
  decide

-- -----------------------------------------------------------------------------
-- 4.4  GRAND MASTER CAPSTONE (`track60b_pl_ivt_fixed_germ_and_orbit_tier4_master`)
-- -----------------------------------------------------------------------------

/-- **GRAND MASTER CAPSTONE (`track60b_pl_ivt_fixed_germ_and_orbit_tier4_master`)**:
    Unifies ALL Track 60B machine-proved pillars in a single 100% choice-free statement:
    1. Unconditional Constructive PL-IVT & Attracting Fixed Germ in Thompson's F (`PAHomeo`);
    2. Cross-Track Unification: `(H1) ∧ (∃ x0 > 0, g(x0) > x0) ⇒` Strictly Interior `SelfCapturingFixedGerm`;
    3. Origin-Expansion & Commutator-Bump Corollaries (`a_0 ≥ 1` and `a_∞ = 0`);
    4. PL-IVT + `FixedGermJump` Unconditional `W_ext ≤ B + 2` & `DetPolyRAM` on `(H1)` Iterated `CompDAG`s;
    5. Strict 4-Tier OrbitJump Obstruction (`nonSelfSimilarStaircase k`, `5k + 14` nodes) beating
       Tier 1 (`Naive ≥ 2^k`), Tier 2 (`Additive ∀ p > 0`), Tier 3 (`Multiplicative ∀ r ≥ 1`),
       AND Tier 3.5 (`Thue-Morse Aperiodic Shells`);
    6. Parametric Closed-UTLC Infinite Families `Cpl_H7jK1_n{k}e1` (`∀ k ≥ 2`) & `utEqExp_H2(k)` (`∀ k ≥ 3`);
    7. Pure-Kernel Witness (`utEqExp_H2(3)`, `utE_pr6`, `H2_3 ∘ L^2(H2_3)`, `Cpl_3way@st1258/1931`, `NSS 3`). -/
theorem track60b_pl_ivt_fixed_germ_and_orbit_tier4_master :
    -- (1) Constructive PL-IVT in Thompson's F
    (∀ (g : PAHomeo) (hwf : g.WF) (a b : Dyad) (h0a : Dyad.le Dyad.zero a) (hab : Dyad.lt a b)
       (hga : Dyad.lt a (g.eval a)) (hgb : Dyad.le (g.eval b) b),
       let fg := paIVTConstructGerm g hwf a b h0a hab (Dyad.le_of_lt hga) hgb (Or.inl hga)
       Dyad.le a fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.le fg.hi b ∧
       fg.slope ≤ -1 ∧
       RatQ.lt (RatQ.ofDyad fg.lo) fg.fixedPt ∧ RatQ.le fg.fixedPt (RatQ.ofDyad fg.hi) ∧
       (RatQ.affEval fg.slope fg.offset fg.fixedPt).valEq fg.fixedPt) ∧
    -- (2) Cross-Track Unification: `(H1) ∧ Expansion ⇒ Interior SelfCapturingFixedGerm`
    (∀ (g : PAHomeo), g.WF → RightmostLeId g →
       ∀ x0 : Dyad, Dyad.lt Dyad.zero x0 → Dyad.lt x0 (g.eval x0) →
         ∃ (r : Dyad) (fg : SelfCapturingFixedGerm g.eval),
           RightmostLtId g r ∧ Dyad.le x0 fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.lt fg.hi r ∧
           fg.slope ≤ -1 ∧ RatQ.lt (RatQ.ofDyad Dyad.zero) fg.fixedPt ∧
           RatQ.lt fg.fixedPt (RatQ.ofDyad r)) ∧
    -- (3) Commutator-Bump Corollary (`a_∞ = 0`, `tailSlope = 0`, `tailOffset = 0`)
    (∀ (g : PAHomeo), g.WF → g.tailSlope = 0 → g.tailOffset = Dyad.zero →
       ∀ x0 : Dyad, Dyad.lt Dyad.zero x0 → Dyad.lt x0 (g.eval x0) →
         ∃ fg : SelfCapturingFixedGerm g.eval,
           Dyad.le x0 fg.lo ∧ Dyad.lt fg.lo fg.hi ∧ Dyad.le fg.hi g.tailLo ∧ fg.slope ≤ -1) ∧
    -- (4) PL-IVT + `FixedGermJump` `DetPolyRAM` (`W_ext ≤ B + 2`)
    (∀ (B : Nat) (nodes : List (H1ExpandingIterNodeSpec B)) (queries : List (Nat × Dyad)),
       (∀ q ∈ queries, match nodes[q.1]? with | none => True | some spec => q.2.IsCanon ∧ spec.Dom q.2) →
       let fgNodes := nodes.map H1ExpandingIterNodeSpec.toFGIterNodeSpec
       let res := runFGCompDAGTrace fgNodes (List.replicate fgNodes.length FGNodeCache.empty) queries
       res.1 = semFGCompDAGTrace fgNodes queries ∧
       fgTraceMaxWidth res.2.1 ≤ B + 2 ∧
       res.2.2 ≤ queries.length * ((B + 1) * (2 * B + 2) + 1)) ∧
    -- (5) Strict 4-Tier OrbitJump Obstruction (`nonSelfSimilarStaircase k`)
    (∀ k : Nat,
       let D := nonSelfSimilarStaircase k
       let g0 := evalNode D.rules (13 + 4 * k)
       D.size = 5 * k + 14 ∧
       evalNode D.rules D.root (Dyad.ofInt 17) = Dyad.ofInt (19 * pow2Int (2 ^ k) - 2) ∧
       (∀ tbl : List AffPieceRec, IntervalTableSoundFor tbl g0 →
         (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (nssOrbitPt m)) → 2 ^ k ≤ tbl.length) ∧
       (∀ p : Dyad, Dyad.lt Dyad.zero p →
         ¬ (g0 ((Dyad.ofInt 17).add p)).valEq ((g0 (Dyad.ofInt 17)).add p)) ∧
       (∀ r : Nat, 1 ≤ r →
         ¬ (g0 ((Dyad.ofInt 17).scalePow2 (r : Int))).valEq ((g0 (Dyad.ofInt 17)).scalePow2 (r : Int))) ∧
       (∀ r : Nat, 1 ≤ r → 2 * r < 2 ^ k →
         ∃ m : Nat, m + r < 2 ^ k ∧
           ¬ ((g0 (Dyad.ofInt (24 * pow2Int (m + r)))).sub (g0 (Dyad.ofInt (20 * pow2Int (m + r))))).valEq
             (((g0 (Dyad.ofInt (24 * pow2Int m))).sub (g0 (Dyad.ofInt (20 * pow2Int m)))).scalePow2 (r : Int)))) ∧
    -- (6) Parametric Infinite Families (`Cpl_H7jK1_n{k}e1` & `utEqExp_H2(k)`)
    ((∀ k : Nat, 2 ≤ k → ∀ g : Dyad → Dyad,
        (∀ t, Dyad.le ⟨1, 1⟩ t → Dyad.le t (Dyad.ofInt 1) → g t = (cplH7jK1GermPiece k).eval t) →
        ∃ fg : SelfCapturingFixedGerm g,
          fg.slope = -((2 * k - 1 : Nat) : Int) ∧
          (g (Dyad.ofInt 1)).valEq ⟨pow2Int (2 * k) - 2 * pow2Int k + 3, 2 * k⟩) ∧
     (∀ k : Nat, 3 ≤ k →
        (utEqExpH2PA k).WF ∧ RightmostLeId (utEqExpH2PA k) ∧
        ∃ fg : SelfCapturingFixedGerm (utEqExpH2PA k).eval,
          fg.slope = -2 ∧ fg.fixedPt.valEq ⟨1, 12, by omega⟩)) ∧
    -- (7) Pure-Kernel Witness
    ((utEqExpH2PA 3).wfBool = true ∧ utE_pr6_PA.wfBool = true ∧ utH2_3_comp_L2_PA.wfBool = true ∧
     evalNode (nssStaircaseRules 3) 28 (Dyad.ofInt 17) = Dyad.ofInt 4862) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro g hwf a b h0a hab hga hgb
    have h := theorem_pa_ivt_interior_attracting_fixed_germ g hwf a b h0a hab hga hgb
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro g hwf hH1 x0 hx0 hexp
    rcases theorem_H1_and_expand_forces_interior_fixed_germ g hwf hH1 x0 hx0 hexp with
      ⟨r, fg, hrl, h1, h2, h3, h4, h5, _, _, h6, _, _⟩
    exact ⟨r, fg, hrl, h1, h2, h3, h4, h5, h6⟩
  · intro g hwf hts hto x0 hx0 hexp
    rcases theorem_commutator_bump_forces_interior_fixed_germ g hwf hts hto x0 hx0 hexp with
      ⟨fg, h1, h2, h3, h4, _, _, _, _⟩
    exact ⟨fg, h1, h2, h3, h4⟩
  · intro B nodes queries hvalid
    have h := theorem_bounded_crossing_H1_compdag_detPolyRAM nodes queries hvalid
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro k
    have h := theorem_nonSelfSimilar_staircase_beats_all_3_orbitjump_tiers k
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro k hk g hagr
    rcases theorem_cplH7jK1_parametric_fixed_germ k hk g hagr with ⟨fg, _, _, hsl, _, hg1, _, _, _, _⟩
    exact ⟨fg, hsl, hg1⟩
  · intro k hk
    rcases theorem_utEqExpH2_parametric_paHomeo_pl_ivt k hk with ⟨hwf, hH1, _, ⟨fg, _, _, hsl, _, hfp⟩⟩
    exact ⟨hwf, hH1, ⟨fg, hsl, hfp⟩⟩
  · have hk := theorem_track60b_kernel_witness
    exact ⟨hk.1, hk.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Track60BWitnessesAndCapstone

end S8S10.PLIVTFixedGermAndOrbitTier4

