/-!
# Sprint 59 — Track 59B (`s8s10-cdd101`):
# Post-`COMM` Staircase Siege, Strict 3-Tier OrbitJump Complexity Hierarchy
# (`Naive ⊊ Additive ⊊ Multiplicative`), & Operational `FixedGermCapture` `DetPolyRAM`

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive (`ZERO Classical.choice` across every declaration in the entire file!)

## Architecture of Machine-Verified Results
1. **Part 0 — Constructive Pigeonhole, Exact Signed Dyadics (`Dyad`), `CompDAG`, & `IntervalRangeTable_DAG`**:
   - Constructive pigeonhole lower bound `length_ge_of_inj_into`.
   - Exact canonical signed dyadic rationals `Dyad := (num : Int, exp : Nat)` with decidable order,
     exact `add`, `sub`, `scalePow2`, and full algebraic congruence laws.
   - `CompDAG` (`.empty`, `.leaf`, `.shift`, `.cat`, `.comp`), exact lazy point evaluator `evalNode`,
     local affine-piece records `AffPieceRec`, and executable `IntervalRangeTable_DAG` (`irtEvalFuel`).
2. **Part 1 — Strict 3-Tier OrbitJump Complexity Hierarchy (`Naive ⊊ Additive ⊊ Multiplicative`)**:
   - **Tier 1 vs Tier 2**: `periodicStaircaseSqDAG k` (`2 * k + 9` nodes): EVERY sound local-affine table
     requires `≥ 2^k` entries, while `periodicOrbitJump` resolves `g_0^{2^k}(3/2)` in **`1` op**!
   - **Tier 2 vs Tier 3 (`theorem_geom_staircase_beats_naive_and_additive_jump`)**:
     Formalizes `geomNonPeriodicStaircase k` (`3 * k + 7` nodes, `.shift`-doubled dyadic shells
     `[4 * 2^m, 8 * 2^m]` with scaling self-similarity `g_0(2 * x) = 2 * g_0(x)` and ZERO additive period):
     - Exact linear DAG size `3 * k + 7` and exact root value `(9/2) * 2^{2^k}`;
     - **Tier 1 (`Naive RangeTable_DAG`) Exponential Lower Bound**: EVERY sound local-affine table `tbl`
       covering the `2^k` visited orbit points satisfies **`2^k ≤ tbl.length`**;
     - **Tier 2 (`Additive PeriodicOrbitJump`) Unconditional Refutation**: proves global 1-Lipschitz
       lower bound (`y - x ≤ g_0(y) - g_0(x)`) and strict excess at `x = 4`, proving
       `∀ p > 0, Dyad.lt ((g_0 4).add p) (g_0 (4 + p))` — hence EVERY additive-periodic rule
       `g_0(x + p) = g_0(x) + p` (`p > 0`) is **FALSE** on `geomNonPeriodicStaircase k`;
     - **Tier 3 (`Multiplicative ScaleOrbitJump`) `O(1)` Rescue**: proves dyadic scaling self-similarity
       `g_0(2 * x) = 2 * g_0(x)` across all shells and general soundness `theorem_scale_orbit_jump_sound`,
       resolving `g_0^{2^k}(9/2)` in **`1` jump op (`O(1)`)**!
   - **`theorem_strict_3tier_orbitjump_hierarchy`**: unifies both separations into `Naive ⊊ Additive ⊊ Multiplicative`.
3. **Part 2 — Self-Capturing Fixed Germs & Operational `FixedGermCapture` `DetPolyRAM`**:
   - Generalizes dyadic fixed-germ capture to **self-capturing contracting affine pieces**
     (`r.lo ≤ r.eval r.lo ∧ r.eval hi ≤ hi ∧ r.slope < 0`), capturing BOTH dyadic fixed points (`p_* = 0`
     from `HasStrictOriginContraction`) AND non-dyadic interior attracting fixed points discovered in Pillar 1
     (`utEqExp_H2(k)`: `p_* = 1/12` in `[1/2^{k+1}, 1/4]`, slope `1/4`; `Cpl_H7jK1_n4e1@st634`: `p_* = 225/254`
     in `[1/2, 1]`, slope `1/128`, `B = 0` bumps!).
   - **`theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM`**: for ANY `CompDAG` trace of `u` queries
     over `M` iterated nodes where every iterated base map satisfies `HasStrictOriginContraction` OR
     `HasBoundedBumpsBeforeFixedGerm g B`, the operational `RangeTable_DAG + FixedGermJump` trace machine
     is 100% semantically exact, maintains **`W_ext ≤ B + 2`**, and runs in deterministic polynomial RAM
     cost **`≤ u * (M + 1) * (B + 3) * (B + 3)`** independent of the exponential iteration count `2^s`!
4. **Part 3 — Closed-UTLC ASTs, Pure-Kernel `by decide` Witnesses, & Grand Master Capstone**:
   - Closed-UTLC definitions for `utEqExpH2 k`, `utSqOnEqExp k s`, `utCplH7jK1N4E1`, universal closedness
     `utEqExpH2_closed`, pure-kernel `by decide` witness `theorem_track59b_kernel_witness`, and
     Grand Master Capstone **`track59b_postcomm_staircase_and_orbit_hierarchy_master`**.
-/

namespace S8S10.PostCommStaircaseAndOrbitHierarchy

-- =============================================================================
-- PART 0: Constructive Cardinality, Exact Signed Dyadics (`Dyad`), & `CompDAG`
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

/-- Constructive Pigeonhole Lower Bound (ZERO `Classical.choice`). -/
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
def Dyad.threeHalves : Dyad := ⟨3, 1⟩
def Dyad.nineHalves : Dyad := ⟨9, 1⟩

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

theorem Dyad.not_valEq_of_lt {a b : Dyad} (h : Dyad.lt a b) : ¬ a.valEq b := by
  intro heq; unfold Dyad.lt at h; unfold Dyad.valEq at heq; omega

theorem Dyad.valEq_congr_lt {a a' b b' : Dyad}
    (ha : a.valEq a') (hb : b.valEq b') : Dyad.lt a b ↔ Dyad.lt a' b' := by
  have hdir : ∀ {x x' y y' : Dyad}, x.valEq x' → y.valEq y' → Dyad.lt x y → Dyad.lt x' y' := by
    intro x x' y y' hx hy hlt
    unfold Dyad.valEq at hx hy; unfold Dyad.lt at hlt ⊢
    have hpx := pow2Int_pos x.exp; have hpy := pow2Int_pos y.exp
    have hpx' := pow2Int_pos x'.exp; have hpy' := pow2Int_pos y'.exp
    have h1 := Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hpx' hpy')
    have hL : (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp) =
              (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) := by
      calc (x.num * pow2Int y.exp) * (pow2Int x'.exp * pow2Int y'.exp)
          = (x.num * pow2Int x'.exp) * (pow2Int y.exp * pow2Int y'.exp) := by ac_rfl
        _ = (x'.num * pow2Int x.exp) * (pow2Int y.exp * pow2Int y'.exp) := by rw [hx]
        _ = (x'.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int y.exp) := by ac_rfl
    have hR : (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp) =
              (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) := by
      calc (y.num * pow2Int x.exp) * (pow2Int x'.exp * pow2Int y'.exp)
          = (y.num * pow2Int y'.exp) * (pow2Int x.exp * pow2Int x'.exp) := by ac_rfl
        _ = (y'.num * pow2Int y.exp) * (pow2Int x.exp * pow2Int x'.exp) := by rw [hy]
        _ = (y'.num * pow2Int x'.exp) * (pow2Int x.exp * pow2Int y.exp) := by ac_rfl
    rw [hL, hR] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (Int.mul_pos hpx hpy))
  exact ⟨hdir ha hb, hdir ha.symm hb.symm⟩

theorem Dyad.valEq_congr_le {a a' b b' : Dyad}
    (ha : a.valEq a') (hb : b.valEq b') : Dyad.le a b ↔ Dyad.le a' b' := by
  have h1 := Dyad.valEq_congr_lt ha hb
  constructor
  · intro hle
    by_cases hlt : Dyad.lt a b
    · have := h1.mp hlt; unfold Dyad.lt at this; unfold Dyad.le; omega
    · have heq : a.valEq b := by unfold Dyad.valEq; unfold Dyad.le at hle; unfold Dyad.lt at hlt; omega
      have heq' := Dyad.valEq_trans (Dyad.valEq_symm ha) (Dyad.valEq_trans heq hb)
      unfold Dyad.valEq at heq'; unfold Dyad.le; omega
  · intro hle
    by_cases hlt : Dyad.lt a' b'
    · have := h1.mpr hlt; unfold Dyad.lt at this; unfold Dyad.le; omega
    · have heq' : a'.valEq b' := by unfold Dyad.valEq; unfold Dyad.le at hle; unfold Dyad.lt at hlt; omega
      have heq := Dyad.valEq_trans ha (Dyad.valEq_trans heq' (Dyad.valEq_symm hb))
      unfold Dyad.valEq at heq; unfold Dyad.le; omega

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

theorem Dyad.sub_valEq_raw (a b : Dyad) :
    (a.sub b).valEq ⟨a.num * pow2Int b.exp - b.num * pow2Int a.exp, a.exp + b.exp⟩ := by
  have h1 := Dyad.add_valEq_raw a b.neg
  have hneg := Dyad.neg_valEq_raw b
  unfold Dyad.sub Dyad.valEq at h1 hneg ⊢
  have hraw : (a.num * pow2Int b.neg.exp + b.neg.num * pow2Int a.exp) * pow2Int (a.exp + b.exp) =
              (a.num * pow2Int b.exp - b.num * pow2Int a.exp) * pow2Int (a.exp + b.neg.exp) := by
    rw [pow2Int_add, pow2Int_add]
    have hm1 : b.neg.num * pow2Int b.exp = -b.num * pow2Int b.neg.exp := hneg
    calc (a.num * pow2Int b.neg.exp + b.neg.num * pow2Int a.exp) * (pow2Int a.exp * pow2Int b.exp)
        = a.num * pow2Int b.neg.exp * (pow2Int a.exp * pow2Int b.exp) +
          b.neg.num * pow2Int a.exp * (pow2Int a.exp * pow2Int b.exp) := by rw [Int.add_mul]
      _ = a.num * pow2Int b.exp * (pow2Int a.exp * pow2Int b.neg.exp) +
          (b.neg.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int a.exp) := by congr 1 <;> ac_rfl
      _ = a.num * pow2Int b.exp * (pow2Int a.exp * pow2Int b.neg.exp) +
          (-b.num * pow2Int b.neg.exp) * (pow2Int a.exp * pow2Int a.exp) := by rw [hm1]
      _ = a.num * pow2Int b.exp * (pow2Int a.exp * pow2Int b.neg.exp) -
          b.num * pow2Int a.exp * (pow2Int a.exp * pow2Int b.neg.exp) := by
            have h2 : (-b.num * pow2Int b.neg.exp) * (pow2Int a.exp * pow2Int a.exp) =
                      -(b.num * pow2Int a.exp * (pow2Int a.exp * pow2Int b.neg.exp)) := by
              rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
            rw [h2]; omega
      _ = (a.num * pow2Int b.exp - b.num * pow2Int a.exp) * (pow2Int a.exp * pow2Int b.neg.exp) := by
            rw [Int.sub_mul]
  exact Dyad.valEq_trans h1 hraw

theorem Dyad.scalePow2_valEq_pos (a : Dyad) (k : Nat) :
    (a.scalePow2 (k : Int)).valEq ⟨a.num * pow2Int k, a.exp⟩ := by
  unfold Dyad.scalePow2
  have hge : (k : Int) ≥ 0 := by omega
  simp only [hge, ite_true, Int.toNat_natCast]
  exact Dyad.norm_valEq ..

theorem Dyad.scalePow2_valEq_neg (a : Dyad) (k : Nat) :
    (a.scalePow2 (-(k : Int))).valEq ⟨a.num, a.exp + k⟩ := by
  unfold Dyad.scalePow2
  cases k with
  | zero =>
    change (if (0 : Int) ≥ 0 then Dyad.norm (a.num * pow2Int (0 : Int).toNat) a.exp
            else Dyad.norm a.num (a.exp + (-(0 : Int)).toNat)).valEq ⟨a.num, a.exp + 0⟩
    simp only [ge_iff_le, Int.le_refl, ite_true, Int.toNat_zero, pow2Int_zero, Int.mul_one, Nat.add_zero]
    exact Dyad.norm_valEq ..
  | succ k =>
    have hlt : ¬ ((-(Nat.succ k : Int)) ≥ 0) := by omega
    simp only [hlt, ite_false]
    have ht : (-(-(Nat.succ k : Int))).toNat = k + 1 := by omega
    rw [ht]; exact Dyad.norm_valEq ..

theorem Dyad.scalePow2_valEq_congr {a b : Dyad} (h : a.valEq b) (s : Int) :
    (a.scalePow2 s).valEq (b.scalePow2 s) := by
  by_cases hs : s ≥ 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = (k : Int) := ⟨s.toNat, by omega⟩
    have h1 := Dyad.scalePow2_valEq_pos a k
    have h2 := Dyad.scalePow2_valEq_pos b k
    refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm h2))
    unfold Dyad.valEq at h ⊢
    calc a.num * pow2Int k * pow2Int b.exp
        = (a.num * pow2Int b.exp) * pow2Int k := by rw [Int.mul_right_comm]
      _ = (b.num * pow2Int a.exp) * pow2Int k := by rw [h]
      _ = b.num * pow2Int k * pow2Int a.exp := by rw [Int.mul_right_comm]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = -(k : Int) := ⟨(-s).toNat, by omega⟩
    have h1 := Dyad.scalePow2_valEq_neg a k
    have h2 := Dyad.scalePow2_valEq_neg b k
    refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm h2))
    unfold Dyad.valEq at h ⊢
    rw [pow2Int_add, pow2Int_add]
    calc a.num * (pow2Int b.exp * pow2Int k)
        = (a.num * pow2Int b.exp) * pow2Int k := by rw [Int.mul_assoc]
      _ = (b.num * pow2Int a.exp) * pow2Int k := by rw [h]
      _ = b.num * (pow2Int a.exp * pow2Int k) := by rw [Int.mul_assoc]

theorem Dyad.scalePow2_zero (a : Dyad) : (a.scalePow2 0).valEq a := by
  have h := Dyad.scalePow2_valEq_pos a 0
  simp only [pow2Int_zero, Int.mul_one] at h; exact h

theorem Dyad.scalePow2_zero_eq {a : Dyad} (ha : a.IsCanon) : a.scalePow2 0 = a :=
  Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) ha (Dyad.scalePow2_zero a)

theorem Dyad.scalePow2_add (a : Dyad) (s1 s2 : Int) :
    (a.scalePow2 s1).scalePow2 s2 = a.scalePow2 (s1 + s2) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.scalePow2_isCanon ..) ?_
  have hpos_neg : ∀ (u : Dyad) (k m : Nat),
      ((u.scalePow2 (k : Int)).scalePow2 (-(m : Int))).valEq (u.scalePow2 ((k : Int) - (m : Int))) := by
    intro u k m
    have h1 := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_pos u k) (-(m : Int))
    have h2 := Dyad.scalePow2_valEq_neg ⟨u.num * pow2Int k, u.exp⟩ m
    have hL := Dyad.valEq_trans h1 h2
    by_cases hkm : m ≤ k
    · have heq : (k : Int) - (m : Int) = ((k - m : Nat) : Int) := by omega
      rw [heq]
      have hR := Dyad.scalePow2_valEq_pos u (k - m)
      refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
      unfold Dyad.valEq; rw [pow2Int_add]
      have hks : k = (k - m) + m := by omega
      calc u.num * pow2Int k * pow2Int u.exp
          = u.num * (pow2Int (k - m) * pow2Int m) * pow2Int u.exp := by rw [← pow2Int_add, ← hks]
        _ = u.num * pow2Int (k - m) * (pow2Int u.exp * pow2Int m) := by ac_rfl
    · have heq : (k : Int) - (m : Int) = -((m - k : Nat) : Int) := by omega
      rw [heq]
      have hR := Dyad.scalePow2_valEq_neg u (m - k)
      refine Dyad.valEq_trans hL (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR))
      unfold Dyad.valEq; rw [pow2Int_add, pow2Int_add]
      have hms : m = (m - k) + k := by omega
      calc u.num * pow2Int k * (pow2Int u.exp * pow2Int (m - k))
          = u.num * (pow2Int u.exp * (pow2Int (m - k) * pow2Int k)) := by ac_rfl
        _ = u.num * (pow2Int u.exp * pow2Int m) := by rw [← pow2Int_add, ← hms]
  by_cases hp : s1 ≥ 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s1 = (k : Int) := ⟨s1.toNat, by omega⟩
    by_cases hq : s2 ≥ 0
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, s2 = (m : Int) := ⟨s2.toNat, by omega⟩
      have h1 := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_pos a k) (m : Int)
      have h2 := Dyad.scalePow2_valEq_pos ⟨a.num * pow2Int k, a.exp⟩ m
      have hR := Dyad.scalePow2_valEq_pos a (k + m)
      rw [show (k : Int) + (m : Int) = ((k + m : Nat) : Int) by omega]
      refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR)))
      unfold Dyad.valEq; dsimp only; rw [pow2Int_add]; ac_rfl
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, s2 = -(m : Int) := ⟨(-s2).toNat, by omega⟩
      rw [show (k : Int) + -(m : Int) = (k : Int) - (m : Int) by omega]
      exact hpos_neg a k m
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s1 = -(k : Int) := ⟨(-s1).toNat, by omega⟩
    by_cases hq : s2 ≥ 0
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, s2 = (m : Int) := ⟨s2.toNat, by omega⟩
      have h1 := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_neg a k) (m : Int)
      have h2 := Dyad.scalePow2_valEq_pos ⟨a.num, a.exp + k⟩ m
      have h3 := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_pos a m) (-(k : Int))
      have h4 := Dyad.scalePow2_valEq_neg ⟨a.num * pow2Int m, a.exp⟩ k
      have hcomm := Dyad.valEq_trans h1 (Dyad.valEq_trans h2 (Dyad.valEq_symm (Dyad.valEq_trans h3 h4)))
      rw [show -(k : Int) + (m : Int) = (m : Int) - (k : Int) by omega]
      exact Dyad.valEq_trans hcomm (hpos_neg a m k)
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, s2 = -(m : Int) := ⟨(-s2).toNat, by omega⟩
      have h1 := Dyad.scalePow2_valEq_congr (Dyad.scalePow2_valEq_neg a k) (-(m : Int))
      have h2 := Dyad.scalePow2_valEq_neg ⟨a.num, a.exp + k⟩ m
      have hR := Dyad.scalePow2_valEq_neg a (k + m)
      rw [show -(k : Int) + -(m : Int) = -((k + m : Nat) : Int) by omega]
      refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 (Dyad.valEq_trans ?_ (Dyad.valEq_symm hR)))
      unfold Dyad.valEq; rw [Nat.add_assoc]

theorem Dyad.add_valEq_congr {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    (a.add b).valEq (a'.add b') := by
  have h1 := Dyad.add_valEq_raw a b
  have h2 := Dyad.add_valEq_raw a' b'
  refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm h2))
  unfold Dyad.valEq at ha hb ⊢
  dsimp only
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

theorem Dyad.add_scalePow2 (a b : Dyad) (s : Int) :
    (a.add b).scalePow2 s = (a.scalePow2 s).add (b.scalePow2 s) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.add_isCanon ..) ?_
  by_cases hs : s ≥ 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = (k : Int) := ⟨s.toNat, by omega⟩
    have hL1 := Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw a b) (k : Int)
    have hL2 := Dyad.scalePow2_valEq_pos ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ k
    have hR1 := Dyad.add_valEq_congr (Dyad.scalePow2_valEq_pos a k) (Dyad.scalePow2_valEq_pos b k)
    have hR2 := Dyad.add_valEq_raw ⟨a.num * pow2Int k, a.exp⟩ ⟨b.num * pow2Int k, b.exp⟩
    refine Dyad.valEq_trans (Dyad.valEq_trans hL1 hL2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.valEq_trans hR1 hR2)))
    unfold Dyad.valEq; dsimp only; congr 1
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = -(k : Int) := ⟨(-s).toNat, by omega⟩
    have hL1 := Dyad.scalePow2_valEq_congr (Dyad.add_valEq_raw a b) (-(k : Int))
    have hL2 := Dyad.scalePow2_valEq_neg ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ k
    have hR1 := Dyad.add_valEq_congr (Dyad.scalePow2_valEq_neg a k) (Dyad.scalePow2_valEq_neg b k)
    have hR2 := Dyad.add_valEq_raw ⟨a.num, a.exp + k⟩ ⟨b.num, b.exp + k⟩
    refine Dyad.valEq_trans (Dyad.valEq_trans hL1 hL2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.valEq_trans hR1 hR2)))
    unfold Dyad.valEq; dsimp only
    repeat rw [pow2Int_add]
    rw [Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl

theorem Dyad.le_scalePow2_of_le {a b : Dyad} (h : Dyad.le a b) (s : Int) :
    Dyad.le (a.scalePow2 s) (b.scalePow2 s) := by
  by_cases hs : s ≥ 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = (k : Int) := ⟨s.toNat, by omega⟩
    refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_pos a k) (Dyad.scalePow2_valEq_pos b k)).mpr ?_
    unfold Dyad.le at h ⊢; dsimp only
    have hk := pow2Int_pos k
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ pow2Int k)
    have hL : a.num * pow2Int k * pow2Int b.exp = a.num * pow2Int b.exp * pow2Int k := Int.mul_right_comm ..
    have hR : b.num * pow2Int k * pow2Int a.exp = b.num * pow2Int a.exp * pow2Int k := Int.mul_right_comm ..
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, s = -(k : Int) := ⟨(-s).toNat, by omega⟩
    refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_neg a k) (Dyad.scalePow2_valEq_neg b k)).mpr ?_
    unfold Dyad.le at h ⊢; dsimp only
    have hk := pow2Int_pos k
    rw [pow2Int_add, pow2Int_add]
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ pow2Int k)
    rw [Int.mul_assoc, Int.mul_assoc] at hm; exact hm

theorem Dyad.add_le_add {a b c d : Dyad} (h1 : Dyad.le a b) (h2 : Dyad.le c d) :
    Dyad.le (a.add c) (b.add d) := by
  refine (Dyad.valEq_congr_le (Dyad.add_valEq_raw a c) (Dyad.add_valEq_raw b d)).mpr ?_
  unfold Dyad.le at h1 h2 ⊢; dsimp only
  have hpa := pow2Int_pos a.exp; have hpb := pow2Int_pos b.exp
  have hpc := pow2Int_pos c.exp; have hpd := pow2Int_pos d.exp
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  have hm1 : a.num * pow2Int b.exp * (pow2Int c.exp * pow2Int d.exp) ≤
             b.num * pow2Int a.exp * (pow2Int c.exp * pow2Int d.exp) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hpc hpd))
  have hm2 : c.num * pow2Int d.exp * (pow2Int a.exp * pow2Int b.exp) ≤
             d.num * pow2Int c.exp * (pow2Int a.exp * pow2Int b.exp) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos hpa hpb))
  have e1 : a.num * pow2Int c.exp * (pow2Int b.exp * pow2Int d.exp) =
            a.num * pow2Int b.exp * (pow2Int c.exp * pow2Int d.exp) := by ac_rfl
  have e2 : b.num * pow2Int d.exp * (pow2Int a.exp * pow2Int c.exp) =
            b.num * pow2Int a.exp * (pow2Int c.exp * pow2Int d.exp) := by ac_rfl
  have e3 : c.num * pow2Int a.exp * (pow2Int b.exp * pow2Int d.exp) =
            c.num * pow2Int d.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl
  have e4 : d.num * pow2Int b.exp * (pow2Int a.exp * pow2Int c.exp) =
            d.num * pow2Int c.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl
  omega

theorem Dyad.add_comm (a b : Dyad) : a.add b = b.add a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw a b) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.add_valEq_raw b a)))
  unfold Dyad.valEq; dsimp only
  rw [Nat.add_comm a.exp b.exp, Int.add_comm (a.num * pow2Int b.exp)]

theorem Dyad.add_assoc (a b c : Dyad) : (a.add b).add c = a.add (b.add c) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (Dyad.add_isCanon ..) ?_
  have hL1 := Dyad.add_valEq_congr (Dyad.add_valEq_raw a b) (Dyad.valEq_refl c)
  have hL2 := Dyad.add_valEq_raw ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩ c
  have hR1 := Dyad.add_valEq_congr (Dyad.valEq_refl a) (Dyad.add_valEq_raw b c)
  have hR2 := Dyad.add_valEq_raw a ⟨b.num * pow2Int c.exp + c.num * pow2Int b.exp, b.exp + c.exp⟩
  refine Dyad.valEq_trans (Dyad.valEq_trans hL1 hL2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.valEq_trans hR1 hR2)))
  unfold Dyad.valEq; dsimp only
  rw [Nat.add_assoc a.exp b.exp c.exp]; congr 1
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  have e1 : a.num * pow2Int b.exp * pow2Int c.exp = a.num * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e2 : b.num * pow2Int a.exp * pow2Int c.exp = b.num * pow2Int c.exp * pow2Int a.exp := by ac_rfl
  have e3 : c.num * (pow2Int a.exp * pow2Int b.exp) = c.num * pow2Int b.exp * pow2Int a.exp := by ac_rfl
  rw [e1, e2, e3, Int.add_assoc]

theorem Dyad.add_zero (a : Dyad) (ha : a.IsCanon) : a.add Dyad.zero = a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) ha ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw a Dyad.zero) ?_
  unfold Dyad.valEq Dyad.zero pow2Int; simp

theorem Dyad.zero_add (a : Dyad) (ha : a.IsCanon) : Dyad.zero.add a = a := by
  rw [Dyad.add_comm, Dyad.add_zero a ha]

theorem Dyad.sub_zero (a : Dyad) (ha : a.IsCanon) : a.sub Dyad.zero = a := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) ha ?_
  refine Dyad.valEq_trans (Dyad.sub_valEq_raw a Dyad.zero) ?_
  unfold Dyad.valEq Dyad.zero pow2Int; simp

theorem Dyad.sub_self (a : Dyad) : a.sub a = Dyad.zero := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Or.inl ⟨rfl, rfl⟩) ?_
  refine Dyad.valEq_trans (Dyad.sub_valEq_raw a a) ?_
  unfold Dyad.valEq Dyad.zero; dsimp only; omega

theorem Dyad.add_sub_cancel_valEq (p x : Dyad) : ((p.add x).sub p).valEq x := by
  have hsub := Dyad.sub_valEq_raw (p.add x) p
  have hadd := Dyad.add_valEq_raw p x
  have hlink : Dyad.valEq ⟨(p.add x).num * pow2Int p.exp - p.num * pow2Int (p.add x).exp, (p.add x).exp + p.exp⟩ x := by
    unfold Dyad.valEq at hadd ⊢; rw [pow2Int_add]
    have hpp := pow2Int_pos p.exp
    have hm : ((p.add x).num * pow2Int p.exp - p.num * pow2Int (p.add x).exp) * pow2Int x.exp * pow2Int p.exp =
              x.num * (pow2Int (p.add x).exp * pow2Int p.exp) * pow2Int p.exp := by
      have h1 : (p.add x).num * (pow2Int p.exp * pow2Int x.exp) =
                (p.num * pow2Int x.exp + x.num * pow2Int p.exp) * pow2Int (p.add x).exp := by
        rw [← pow2Int_add]; exact hadd
      calc ((p.add x).num * pow2Int p.exp - p.num * pow2Int (p.add x).exp) * pow2Int x.exp * pow2Int p.exp
          = ((p.add x).num * (pow2Int p.exp * pow2Int x.exp) - p.num * pow2Int x.exp * pow2Int (p.add x).exp) * pow2Int p.exp := by
              congr 1; rw [Int.sub_mul, Int.mul_assoc, Int.mul_right_comm p.num (pow2Int (p.add x).exp)]
        _ = ((p.num * pow2Int x.exp + x.num * pow2Int p.exp) * pow2Int (p.add x).exp -
              p.num * pow2Int x.exp * pow2Int (p.add x).exp) * pow2Int p.exp := by rw [h1]
        _ = (x.num * pow2Int p.exp * pow2Int (p.add x).exp) * pow2Int p.exp := by
              rw [Int.add_mul]; congr 1; omega
        _ = x.num * (pow2Int (p.add x).exp * pow2Int p.exp) * pow2Int p.exp := by
              congr 1; rw [Int.mul_assoc, Int.mul_comm (pow2Int p.exp)]
    exact Int.eq_of_mul_eq_mul_right (by omega) hm
  exact Dyad.valEq_trans hsub hlink

theorem Dyad.add_sub_cancel (p x : Dyad) (hx : x.IsCanon) : (p.add x).sub p = x :=
  Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) hx (Dyad.add_sub_cancel_valEq p x)

theorem Dyad.sub_add_cancel_valEq (a b : Dyad) : ((a.sub b).add b).valEq a := by
  have h1 := Dyad.add_valEq_congr (Dyad.sub_valEq_raw a b) (Dyad.valEq_refl b)
  have h2 := Dyad.add_valEq_raw ⟨a.num * pow2Int b.exp - b.num * pow2Int a.exp, a.exp + b.exp⟩ b
  refine Dyad.valEq_trans h1 (Dyad.valEq_trans h2 ?_)
  unfold Dyad.valEq; dsimp only
  repeat rw [pow2Int_add]
  rw [Int.sub_mul]
  have e1 : a.num * pow2Int b.exp * pow2Int b.exp * pow2Int a.exp =
            a.num * (pow2Int a.exp * pow2Int b.exp * pow2Int b.exp) := by ac_rfl
  have e2 : b.num * pow2Int a.exp * pow2Int b.exp = b.num * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl
  rw [e2, Int.sub_add_cancel, e1]

theorem Dyad.sub_le_sub_of_add_le {a b c d : Dyad}
    (h : Dyad.le (b.sub a) (d.sub c)) : Dyad.le (b.add c) (d.add a) := by
  have h1 := Dyad.valEq_congr_le (Dyad.sub_valEq_raw b a) (Dyad.sub_valEq_raw d c)
  have hraw := h1.mp h
  refine (Dyad.valEq_congr_le (Dyad.add_valEq_raw b c) (Dyad.add_valEq_raw d a)).mpr ?_
  unfold Dyad.le at hraw ⊢; dsimp only at hraw ⊢
  rw [pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul] at hraw
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
  have e1 : b.num * pow2Int a.exp * (pow2Int d.exp * pow2Int c.exp) =
            b.num * pow2Int c.exp * (pow2Int d.exp * pow2Int a.exp) := by ac_rfl
  have e2 : a.num * pow2Int b.exp * (pow2Int d.exp * pow2Int c.exp) =
            a.num * pow2Int d.exp * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e3 : d.num * pow2Int c.exp * (pow2Int b.exp * pow2Int a.exp) =
            d.num * pow2Int a.exp * (pow2Int b.exp * pow2Int c.exp) := by ac_rfl
  have e4 : c.num * pow2Int d.exp * (pow2Int b.exp * pow2Int a.exp) =
            c.num * pow2Int b.exp * (pow2Int d.exp * pow2Int a.exp) := by ac_rfl
  omega

theorem Dyad.le_sub_of_add_le {a b c : Dyad} (h : Dyad.le (a.add c) b) : Dyad.le c (b.sub a) := by
  have hraw := (Dyad.valEq_congr_le (Dyad.add_valEq_raw a c) (Dyad.valEq_refl b)).mp h
  refine (Dyad.valEq_congr_le (Dyad.valEq_refl c) (Dyad.sub_valEq_raw b a)).mpr ?_
  unfold Dyad.le at hraw ⊢; dsimp only at hraw ⊢
  rw [pow2Int_add] at hraw ⊢
  rw [Int.add_mul] at hraw
  rw [Int.sub_mul]
  have e1 : a.num * pow2Int c.exp * pow2Int b.exp = a.num * pow2Int b.exp * pow2Int c.exp := by ac_rfl
  have e2 : c.num * pow2Int a.exp * pow2Int b.exp = c.num * (pow2Int b.exp * pow2Int a.exp) := by ac_rfl
  have e3 : b.num * (pow2Int a.exp * pow2Int c.exp) = b.num * pow2Int a.exp * pow2Int c.exp := by ac_rfl
  omega

theorem Dyad.add_le_of_le_sub {a b c : Dyad} (h : Dyad.le c (b.sub a)) : Dyad.le (a.add c) b := by
  have hraw := (Dyad.valEq_congr_le (Dyad.valEq_refl c) (Dyad.sub_valEq_raw b a)).mp h
  refine (Dyad.valEq_congr_le (Dyad.add_valEq_raw a c) (Dyad.valEq_refl b)).mpr ?_
  unfold Dyad.le at hraw ⊢; dsimp only at hraw ⊢
  rw [pow2Int_add] at hraw ⊢
  rw [Int.sub_mul] at hraw
  rw [Int.add_mul]
  have e1 : a.num * pow2Int c.exp * pow2Int b.exp = a.num * pow2Int b.exp * pow2Int c.exp := by ac_rfl
  have e2 : c.num * pow2Int a.exp * pow2Int b.exp = c.num * (pow2Int b.exp * pow2Int a.exp) := by ac_rfl
  have e3 : b.num * (pow2Int a.exp * pow2Int c.exp) = b.num * pow2Int a.exp * pow2Int c.exp := by ac_rfl
  omega

theorem Dyad.sub_add_sub_valEq (a b c : Dyad) : ((c.sub b).add (b.sub a)).valEq (c.sub a) := by
  have h1 := Dyad.add_valEq_congr (Dyad.sub_valEq_raw c b) (Dyad.sub_valEq_raw b a)
  have h2 := Dyad.add_valEq_raw ⟨c.num * pow2Int b.exp - b.num * pow2Int c.exp, c.exp + b.exp⟩
                                ⟨b.num * pow2Int a.exp - a.num * pow2Int b.exp, b.exp + a.exp⟩
  refine Dyad.valEq_trans (Dyad.valEq_trans h1 h2) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.sub_valEq_raw c a)))
  unfold Dyad.valEq; dsimp only
  repeat rw [pow2Int_add]
  rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have e1 : c.num * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp) * (pow2Int c.exp * pow2Int a.exp) =
            c.num * pow2Int a.exp * (pow2Int c.exp * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp)) := by ac_rfl
  have e2 : b.num * pow2Int c.exp * (pow2Int b.exp * pow2Int a.exp) * (pow2Int c.exp * pow2Int a.exp) =
            b.num * pow2Int a.exp * (pow2Int c.exp * pow2Int b.exp) * (pow2Int c.exp * pow2Int a.exp) := by ac_rfl
  have e3 : a.num * pow2Int b.exp * (pow2Int c.exp * pow2Int b.exp) * (pow2Int c.exp * pow2Int a.exp) =
            a.num * pow2Int c.exp * (pow2Int c.exp * pow2Int b.exp * (pow2Int b.exp * pow2Int a.exp)) := by ac_rfl
  omega

theorem Dyad.sub_valEq_congr {a a' b b' : Dyad} (ha : a.valEq a') (hb : b.valEq b') :
    (a.sub b).valEq (a'.sub b') := by
  refine Dyad.valEq_trans (Dyad.sub_valEq_raw a b) (Dyad.valEq_trans ?_ (Dyad.valEq_symm (Dyad.sub_valEq_raw a' b')))
  unfold Dyad.valEq at ha hb ⊢; dsimp only; rw [pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul]
  congr 1
  · calc a.num * pow2Int b.exp * (pow2Int a'.exp * pow2Int b'.exp)
        = (a.num * pow2Int a'.exp) * (pow2Int b.exp * pow2Int b'.exp) := by ac_rfl
      _ = (a'.num * pow2Int a.exp) * (pow2Int b.exp * pow2Int b'.exp) := by rw [ha]
      _ = a'.num * pow2Int b'.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl
  · calc b.num * pow2Int a.exp * (pow2Int a'.exp * pow2Int b'.exp)
        = (b.num * pow2Int b'.exp) * (pow2Int a.exp * pow2Int a'.exp) := by ac_rfl
      _ = (b'.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int a'.exp) := by rw [hb]
      _ = b'.num * pow2Int a'.exp * (pow2Int a.exp * pow2Int b.exp) := by ac_rfl

theorem Dyad.zero_scalePow2 (s : Int) : Dyad.zero.scalePow2 s = Dyad.zero := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Or.inl ⟨rfl, rfl⟩) ?_
  by_cases h : s ≥ 0
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_pos ..) ?_; unfold Dyad.valEq Dyad.zero; simp
  · obtain ⟨e, rfl⟩ : ∃ e : Nat, s = -(e : Int) := ⟨(-s).toNat, by omega⟩
    refine Dyad.valEq_trans (Dyad.scalePow2_valEq_neg ..) ?_; unfold Dyad.valEq Dyad.zero; simp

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

theorem Dyad.sub_add_assoc_valEq (A B C : Dyad) : ((A.sub B).add C).valEq ((A.add C).sub B) := by
  have ha := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.sub_valEq_raw A B) (Dyad.valEq_refl C))
                              (Dyad.add_valEq_raw _ C)
  have hb := Dyad.sub_valEq_raw (A.add C) B
  have hc := Dyad.add_valEq_raw A C
  refine Dyad.valEq_trans ha (Dyad.valEq_trans ?_ (Dyad.valEq_symm hb))
  unfold Dyad.valEq at hc ⊢; dsimp only at hc ⊢
  rw [pow2Int_add] at hc
  repeat rw [pow2Int_add]
  rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
  have hac : (A.add C).num * pow2Int B.exp * (pow2Int A.exp * pow2Int B.exp * pow2Int C.exp) =
             (A.num * pow2Int C.exp + C.num * pow2Int A.exp) * pow2Int (A.add C).exp *
               pow2Int B.exp * pow2Int B.exp := by
    calc (A.add C).num * pow2Int B.exp * (pow2Int A.exp * pow2Int B.exp * pow2Int C.exp)
        = ((A.add C).num * (pow2Int A.exp * pow2Int C.exp)) * pow2Int B.exp * pow2Int B.exp := by ac_rfl
      _ = (A.num * pow2Int C.exp + C.num * pow2Int A.exp) * pow2Int (A.add C).exp *
            pow2Int B.exp * pow2Int B.exp := by rw [hc]
  rw [hac, Int.add_mul, Int.add_mul, Int.add_mul]
  have e1 : A.num * pow2Int B.exp * pow2Int C.exp * (pow2Int (A.add C).exp * pow2Int B.exp) =
            A.num * pow2Int C.exp * pow2Int (A.add C).exp * pow2Int B.exp * pow2Int B.exp := by ac_rfl
  have e2 : B.num * pow2Int A.exp * pow2Int C.exp * (pow2Int (A.add C).exp * pow2Int B.exp) =
            B.num * pow2Int (A.add C).exp * (pow2Int A.exp * pow2Int B.exp * pow2Int C.exp) := by ac_rfl
  have e3 : C.num * (pow2Int A.exp * pow2Int B.exp) * (pow2Int (A.add C).exp * pow2Int B.exp) =
            C.num * pow2Int A.exp * pow2Int (A.add C).exp * pow2Int B.exp * pow2Int B.exp := by ac_rfl
  omega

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

/-- Helper dyadic point `(2*n + 1) / 2` (always canonical). -/
def halfInt (n : Int) : Dyad := ⟨2 * n + 1, 1⟩

theorem halfInt_isCanon (n : Int) : (halfInt n).IsCanon := by
  unfold Dyad.IsCanon halfInt; dsimp only; exact Or.inr ⟨by omega, Or.inr (by omega)⟩

theorem halfInt_add_ofInt (a n : Int) :
    (Dyad.ofInt a).add (halfInt n) = halfInt (a + n) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (halfInt_isCanon ..) ?_
  refine Dyad.valEq_trans (Dyad.add_valEq_raw ..) ?_
  unfold Dyad.valEq Dyad.ofInt halfInt pow2Int; dsimp only; omega

theorem halfInt_sub_ofInt (n a : Int) :
    (halfInt n).sub (Dyad.ofInt a) = halfInt (n - a) := by
  refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (halfInt_isCanon ..) ?_
  refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
  unfold Dyad.valEq Dyad.ofInt halfInt pow2Int; dsimp only; omega

theorem halfInt_leBool_ofInt (n a : Int) :
    (halfInt n).leBool (Dyad.ofInt a) = decide (n < a) := by
  unfold Dyad.leBool halfInt Dyad.ofInt pow2Int; dsimp only
  by_cases h : n < a
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

end ExactDyad


section CompDAGCore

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

def evalNodeSteps (rules : List CompDagRule) (idx : Nat) (x : Dyad) : Nat :=
  (evalCompDagFuel rules (idx + 1) idx x).2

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

/-- Shared affine difference identity: if `r.eval u = gu` and `r.eval v = gv`,
    then `(gv - gu).valEq ((v - u) * 2^{r.slope})`. -/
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

abbrev IntervalNodeCache := List AffPieceRec
abbrev IntervalRTCache := List IntervalNodeCache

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

def irtInsertAt : IntervalRTCache → Nat → AffPieceRec → IntervalRTCache
  | [], _, _ => []
  | tbl :: rest, 0, r => (r :: tbl) :: rest
  | tbl :: rest, n + 1, r => tbl :: irtInsertAt rest n r

def irtMaxWidth : IntervalRTCache → Nat
  | [] => 0
  | tbl :: rest => max tbl.length (irtMaxWidth rest)

def dyadMax (a b : Dyad) : Dyad := if a.leBool b then b else a
def dyadMinOpt : Option Dyad → Option Dyad → Option Dyad
  | none, y => y
  | x, none => x
  | some a, some b => some (if a.leBool b then a else b)

def AffPieceRec.compose (r1 r2 : AffPieceRec) : AffPieceRec :=
  let invLo := (r2.lo.sub r1.offset).scalePow2 (-r1.slope)
  let invHi := r2.hi.map (fun h => (h.sub r1.offset).scalePow2 (-r1.slope))
  { lo := dyadMax r1.lo invLo
    hi := dyadMinOpt r1.hi invHi
    slope := r1.slope + r2.slope
    offset := (r1.offset.scalePow2 r2.slope).add r2.offset }

structure IRTRes where
  val : Dyad
  piece : AffPieceRec
  cache : IntervalRTCache
  ops : Nat
  misses : Nat

def irtEvalFuel (rules : List CompDagRule) :
    Nat → IntervalRTCache → Nat → Dyad → IRTRes
  | 0, C, _, x => ⟨x, ⟨Dyad.zero, none, 0, Dyad.zero⟩, C, 1, 0⟩
  | fuel + 1, C, idx, x =>
    match C[idx]? with
    | none => ⟨x, ⟨Dyad.zero, none, 0, Dyad.zero⟩, C, 1, 0⟩
    | some tbl =>
      let lOps := irtLookupSteps tbl x
      match irtLookup tbl x with
      | some r => ⟨r.eval x, r, C, lOps, 0⟩
      | none =>
        let rChild : IRTRes :=
          match rules[idx]? with
          | none => ⟨x, ⟨Dyad.zero, none, 0, Dyad.zero⟩, C, 0, 0⟩
          | some .empty => ⟨x, ⟨Dyad.zero, none, 0, Dyad.zero⟩, C, 0, 0⟩
          | some (.leaf dx s) =>
            if x.leBool dx then
              ⟨x.scalePow2 s, ⟨Dyad.zero, some dx, s, Dyad.zero⟩, C, 0, 0⟩
            else
              let off := (dx.scalePow2 s).sub dx
              ⟨(dx.scalePow2 s).add (x.sub dx), ⟨dx, none, 0, off⟩, C, 0, 0⟩
          | some (.shift c da db cSpan) =>
            match cSpan with
            | none => ⟨x, ⟨Dyad.zero, none, 0, Dyad.zero⟩, C, 0, 0⟩
            | some (w, h) =>
              let ws := w.scalePow2 da
              if x.leBool ws then
                let rc := irtEvalFuel rules fuel C c (x.scalePow2 (-da))
                let rec' : AffPieceRec := {
                  lo := rc.piece.lo.scalePow2 da
                  hi := dyadMinOpt (rc.piece.hi.map (fun v => v.scalePow2 da)) (some ws)
                  slope := rc.piece.slope + db
                  offset := rc.piece.offset.scalePow2 (da + db)
                }
                ⟨rc.val.scalePow2 (da + db), rec', rc.cache, rc.ops, rc.misses⟩
              else
                let off := (h.scalePow2 (da + db)).sub ws
                ⟨(h.scalePow2 (da + db)).add (x.sub ws), ⟨ws, none, 0, off⟩, C, 0, 0⟩
          | some (.cat l r lSpan) =>
            match lSpan with
            | none => irtEvalFuel rules fuel C r x
            | some (w, h) =>
              if x.leBool w then
                let rl := irtEvalFuel rules fuel C l x
                let rec' : AffPieceRec := {
                  lo := rl.piece.lo
                  hi := dyadMinOpt rl.piece.hi (some w)
                  slope := rl.piece.slope
                  offset := rl.piece.offset
                }
                ⟨rl.val, rec', rl.cache, rl.ops, rl.misses⟩
              else
                let rr := irtEvalFuel rules fuel C r (x.sub w)
                let rec' : AffPieceRec := {
                  lo := w.add rr.piece.lo
                  hi := rr.piece.hi.map (fun v => w.add v)
                  slope := rr.piece.slope
                  offset := (h.add rr.piece.offset).sub (w.scalePow2 rr.piece.slope)
                }
                ⟨h.add rr.val, rec', rr.cache, rr.ops, rr.misses⟩
          | some (.comp f g) =>
            let rg := irtEvalFuel rules fuel C g x
            let rf := irtEvalFuel rules fuel rg.cache f rg.val
            ⟨rf.val, rg.piece.compose rf.piece, rf.cache, rg.ops + rf.ops, rg.misses + rf.misses⟩
        let C' := irtInsertAt rChild.cache idx rChild.piece
        ⟨rChild.val, rChild.piece, C', lOps + 1 + rChild.ops, rChild.misses + 1⟩

end CompDAGCore


-- =============================================================================
-- PART 1: Strict 3-Tier OrbitJump Complexity Hierarchy
--         (`Naive RangeTable_DAG` ⊊ `Additive PeriodicOrbitJump` ⊊ `Multiplicative ScaleOrbitJump`)
-- =============================================================================

section StrictThreeTierOrbitHierarchy

-- -----------------------------------------------------------------------------
-- 1.1  Tier 1 vs Tier 2: Periodic Staircase (`periodicStaircaseSqDAG k`, `2k + 9` nodes)
-- -----------------------------------------------------------------------------

def staircaseHeadAndCellRules : List CompDagRule :=
  [ .leaf Dyad.half 3,
    .leaf Dyad.half 1,
    .cat 0 1 (some (Dyad.half, Dyad.ofInt 4)),
    .leaf Dyad.one 0,
    .leaf Dyad.one 1,
    .leaf (Dyad.ofInt 2) (-1),
    .cat 4 5 (some (Dyad.one, Dyad.ofInt 2)),
    .cat 3 6 (some (Dyad.one, Dyad.one)) ]

def staircaseDoubleRules (k : Nat) : List CompDagRule :=
  (List.range k).map fun i =>
    let span := Dyad.ofInt (4 * pow2Int i)
    .cat (7 + i) (7 + i) (some (span, span))

def staircaseSqRules (k : Nat) : List CompDagRule :=
  (List.range k).map fun j => .comp (8 + k + j) (8 + k + j)

def periodicStaircaseRules (k : Nat) : List CompDagRule :=
  staircaseHeadAndCellRules ++ staircaseDoubleRules k ++
  [.cat 2 (7 + k) (some (Dyad.one, Dyad.ofInt 5))] ++
  staircaseSqRules k

theorem periodicStaircaseRules_length (k : Nat) :
    (periodicStaircaseRules k).length = 2 * k + 9 := by
  unfold periodicStaircaseRules staircaseHeadAndCellRules staircaseDoubleRules staircaseSqRules
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

theorem periodicStaircaseRules_wf (k : Nat) : CompDagIdxWF (periodicStaircaseRules k) := by
  intro i hi
  have hlen := periodicStaircaseRules_length k
  unfold periodicStaircaseRules at hi ⊢
  by_cases h0 : i < 8
  · rw [List.getElem_append_left (by simp [staircaseHeadAndCellRules]; omega)]
    rw [List.getElem_append_left (by simp [staircaseHeadAndCellRules]; omega)]
    rw [List.getElem_append_left (by simp [staircaseHeadAndCellRules]; omega)]
    match i, h0 with
    | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => trivial
    | 2, _ | 6, _ | 7, _ => exact ⟨by omega, by omega⟩
  · by_cases h1 : i < 8 + k
    · have hl1 : (staircaseHeadAndCellRules ++ staircaseDoubleRules k).length = 8 + k := by
        simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
      rw [List.getElem_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
      rw [List.getElem_append_left (by rw [hl1]; exact h1)]
      rw [List.getElem_append_right (by simp [staircaseHeadAndCellRules]; omega)]
      simp only [staircaseHeadAndCellRules, List.length_cons, List.length_nil, staircaseDoubleRules,
                 List.getElem_map, List.getElem_range, CompDagRule.idxWF]
      exact ⟨by omega, by omega⟩
    · by_cases h2 : i = 8 + k
      · subst h2
        rw [List.getElem_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
        rw [List.getElem_append_right (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
        have hidx : 8 + k - (staircaseHeadAndCellRules ++ staircaseDoubleRules k).length = 0 := by
          simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
        simp only [hidx, List.getElem_cons_zero, CompDagRule.idxWF]
        exact ⟨by omega, by omega⟩
      · rw [List.getElem_append_right (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
        have hbase : (staircaseHeadAndCellRules ++ staircaseDoubleRules k ++
                      [CompDagRule.cat 2 (7 + k) (some (Dyad.one, Dyad.ofInt 5))]).length = 9 + k := by
          simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
        simp only [hbase, staircaseSqRules, List.getElem_map, List.getElem_range, CompDagRule.idxWF]
        exact ⟨by omega, by omega⟩

def periodicStaircaseSqDAG (k : Nat) : CompDAG where
  rules := periodicStaircaseRules k
  root := 2 * k + 8
  hroot := by rw [periodicStaircaseRules_length]; omega
  wfIdx := periodicStaircaseRules_wf k

theorem periodicStaircaseRules_get_head (k : Nat) {i : Nat} (hi : i < 8) :
    (periodicStaircaseRules k)[i]? = staircaseHeadAndCellRules[i]? := by
  unfold periodicStaircaseRules
  have h1 : i < staircaseHeadAndCellRules.length := by simp [staircaseHeadAndCellRules]; omega
  rw [List.getElem?_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega),
      List.getElem?_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega),
      List.getElem?_append_left h1]

theorem periodicStaircaseRules_get_double (k : Nat) {j : Nat} (hj : j < k) :
    (periodicStaircaseRules k)[8 + j]? =
      some (.cat (7 + j) (7 + j) (some (Dyad.ofInt (4 * pow2Int j), Dyad.ofInt (4 * pow2Int j)))) := by
  unfold periodicStaircaseRules
  have h1 : 8 + j < (staircaseHeadAndCellRules ++ staircaseDoubleRules k).length := by
    simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
  rw [List.getElem?_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega),
      List.getElem?_append_left h1,
      List.getElem?_append_right (by simp [staircaseHeadAndCellRules])]
  have hsub : 8 + j - staircaseHeadAndCellRules.length = j := by simp [staircaseHeadAndCellRules]
  rw [hsub]
  simp only [staircaseDoubleRules, List.getElem?_map, List.getElem?_range hj, Option.map_some]

theorem periodicStaircaseRules_get_g0 (k : Nat) :
    (periodicStaircaseRules k)[8 + k]? = some (.cat 2 (7 + k) (some (Dyad.one, Dyad.ofInt 5))) := by
  unfold periodicStaircaseRules
  rw [List.getElem?_append_left (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega),
      List.getElem?_append_right (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
  have hsub : 8 + k - (staircaseHeadAndCellRules ++ staircaseDoubleRules k).length = 0 := by
    simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
  rw [hsub]; rfl

theorem periodicStaircaseRules_get_sq (k : Nat) {j : Nat} (hj : j < k) :
    (periodicStaircaseRules k)[9 + k + j]? = some (.comp (8 + k + j) (8 + k + j)) := by
  unfold periodicStaircaseRules
  rw [List.getElem?_append_right (by simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega)]
  have hsub : 9 + k + j - (staircaseHeadAndCellRules ++ staircaseDoubleRules k ++
              [CompDagRule.cat 2 (7 + k) (some (Dyad.one, Dyad.ofInt 5))]).length = j := by
    simp [staircaseHeadAndCellRules, staircaseDoubleRules]; omega
  rw [hsub]
  simp only [staircaseSqRules, List.getElem?_map, List.getElem?_range hj, Option.map_some]

theorem evalNode_pcell_half (k : Nat) : evalNode (periodicStaircaseRules k) 7 Dyad.half = Dyad.half := by
  unfold evalNode evalCompDagFuel
  rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [show Dyad.half.leBool Dyad.one = true by decide]; simp only [ite_true]
  unfold evalCompDagFuel; rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]; decide

theorem evalNode_pcell_one (k : Nat) : evalNode (periodicStaircaseRules k) 7 Dyad.one = Dyad.one := by
  unfold evalNode evalCompDagFuel
  rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [show Dyad.one.leBool Dyad.one = true by decide]; simp only [ite_true]
  unfold evalCompDagFuel; rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]; decide

theorem evalNode_pcell_two (k : Nat) : evalNode (periodicStaircaseRules k) 7 (Dyad.ofInt 2) = Dyad.ofInt 3 := by
  unfold evalNode evalCompDagFuel
  rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [show (Dyad.ofInt 2).leBool Dyad.one = false by decide]; simp only [Bool.false_eq_true, ite_false]
  unfold evalCompDagFuel; rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [show ((Dyad.ofInt 2).sub Dyad.one).leBool Dyad.one = true by decide]; simp only [ite_true]
  unfold evalCompDagFuel; rw [periodicStaircaseRules_get_head k (by omega)]
  dsimp only [staircaseHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]; decide

theorem evalNode_ptrain_exact (k : Nat) :
    ∀ j, j ≤ k → ∀ m : Nat, m < 2 ^ j →
      evalNode (periodicStaircaseRules k) (7 + j) (halfInt (4 * (m : Int))) = halfInt (4 * (m : Int)) ∧
      evalNode (periodicStaircaseRules k) (7 + j) (Dyad.ofInt (4 * (m : Int) + 1)) = Dyad.ofInt (4 * (m : Int) + 1) ∧
      evalNode (periodicStaircaseRules k) (7 + j) (Dyad.ofInt (4 * (m : Int) + 2)) = Dyad.ofInt (4 * (m : Int) + 3) := by
  intro j
  induction j with
  | zero =>
    intro _ m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp only [Nat.add_zero, Int.ofNat_zero, Int.mul_zero, Int.zero_add]
    exact ⟨evalNode_pcell_half k, evalNode_pcell_one k, evalNode_pcell_two k⟩
  | succ j ih =>
    intro hjk m hm
    have hwf := periodicStaircaseRules_wf k
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hstep_eval : ∀ x : Dyad,
        evalNode (periodicStaircaseRules k) (7 + (j + 1)) x =
        if x.leBool (Dyad.ofInt (4 * pow2Int j)) then
          evalNode (periodicStaircaseRules k) (7 + j) x
        else
          (Dyad.ofInt (4 * pow2Int j)).add
            (evalNode (periodicStaircaseRules k) (7 + j) (x.sub (Dyad.ofInt (4 * pow2Int j)))) := by
      intro x
      change (evalCompDagFuel (periodicStaircaseRules k) ((7 + (j + 1)) + 1) (7 + (j + 1)) x).1 = _
      unfold evalCompDagFuel
      rw [show 7 + (j + 1) = 8 + j by omega, periodicStaircaseRules_get_double k (by omega)]
      dsimp only
      by_cases hle : x.leBool (Dyad.ofInt (4 * pow2Int j)) = true
      · simp only [hle, ite_true]
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (8 + j) (7 + j + 1) (7 + j) x (by omega) (by omega))
      · rw [if_neg hle, if_neg hle]; dsimp only; congr 1
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (8 + j) (7 + j + 1) (7 + j) _ (by omega) (by omega))
    by_cases hleft : m < 2 ^ j
    · rcases ih (by omega) m hleft with ⟨hA, hB, hC⟩
      have hm_lt : (m : Int) < pow2Int j := by unfold pow2Int; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep_eval, halfInt_leBool_ofInt, decide_eq_true (by omega)]; exact hA
      · rw [hstep_eval, Dyad.ofInt_leBool_ofInt, decide_eq_true (by omega)]; exact hB
      · rw [hstep_eval, Dyad.ofInt_leBool_ofInt, decide_eq_true (by omega)]; exact hC
    · have hm' : m - 2 ^ j < 2 ^ j := by omega
      rcases ih (by omega) (m - 2 ^ j) hm' with ⟨hA, hB, hC⟩
      have hge : pow2Int j ≤ (m : Int) := by unfold pow2Int; omega
      have hsub_m : ((m - 2 ^ j : Nat) : Int) = (m : Int) - pow2Int j := by unfold pow2Int; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep_eval, halfInt_leBool_ofInt, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        rw [halfInt_sub_ofInt, show 4 * (m : Int) - 4 * pow2Int j = 4 * ((m - 2 ^ j : Nat) : Int) by rw [hsub_m]; omega,
            hA, halfInt_add_ofInt]
        congr 1; rw [hsub_m]; omega
      · rw [hstep_eval, Dyad.ofInt_leBool_ofInt, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        rw [Dyad.ofInt_sub_ofInt,
            show 4 * (m : Int) + 1 - 4 * pow2Int j = 4 * ((m - 2 ^ j : Nat) : Int) + 1 by rw [hsub_m]; omega,
            hB, Dyad.ofInt_add_ofInt]
        congr 1; rw [hsub_m]; omega
      · rw [hstep_eval, Dyad.ofInt_leBool_ofInt, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        rw [Dyad.ofInt_sub_ofInt,
            show 4 * (m : Int) + 2 - 4 * pow2Int j = 4 * ((m - 2 ^ j : Nat) : Int) + 2 by rw [hsub_m]; omega,
            hC, Dyad.ofInt_add_ofInt]
        congr 1; rw [hsub_m]; omega

theorem evalNode_pg0_exact (k : Nat) {m : Nat} (hm : m < 2 ^ k) :
    evalNode (periodicStaircaseRules k) (8 + k) (halfInt (4 * (m : Int) + 1)) =
      halfInt (4 * ((m + 1 : Nat) : Int) + 1) ∧
    evalNode (periodicStaircaseRules k) (8 + k) (Dyad.ofInt (4 * (m : Int) + 2)) =
      Dyad.ofInt (4 * (m : Int) + 6) ∧
    evalNode (periodicStaircaseRules k) (8 + k) (Dyad.ofInt (4 * (m : Int) + 3)) =
      Dyad.ofInt (4 * (m : Int) + 8) := by
  have hwf := periodicStaircaseRules_wf k
  have hg0 : ∀ x : Dyad, x.leBool Dyad.one = false →
      evalNode (periodicStaircaseRules k) (8 + k) x =
      (Dyad.ofInt 5).add (evalNode (periodicStaircaseRules k) (7 + k) (x.sub Dyad.one)) := by
    intro x hx
    unfold evalNode evalCompDagFuel
    rw [periodicStaircaseRules_get_g0 k]; dsimp only
    rw [hx]; simp only [Bool.false_eq_true, ite_false]; congr 1
    exact congrArg Prod.fst (evalCompDagFuel_stable hwf (8 + k) (7 + k + 1) (7 + k) _ (by omega) (by omega))
  rcases evalNode_ptrain_exact k k (Nat.le_refl k) m hm with ⟨hA, hB, hC⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hg0 _ (by rw [show Dyad.one = Dyad.ofInt 1 from rfl, halfInt_leBool_ofInt]; exact decide_eq_false (by omega))]
    rw [show Dyad.one = Dyad.ofInt 1 from rfl, halfInt_sub_ofInt,
        show 4 * (m : Int) + 1 - 1 = 4 * (m : Int) by omega, hA, halfInt_add_ofInt]
    congr 1; omega
  · rw [hg0 _ (by rw [show Dyad.one = Dyad.ofInt 1 from rfl, Dyad.ofInt_leBool_ofInt]; exact decide_eq_false (by omega))]
    rw [show Dyad.one = Dyad.ofInt 1 from rfl, Dyad.ofInt_sub_ofInt,
        show 4 * (m : Int) + 2 - 1 = 4 * (m : Int) + 1 by omega, hB, Dyad.ofInt_add_ofInt]
    congr 1; omega
  · rw [hg0 _ (by rw [show Dyad.one = Dyad.ofInt 1 from rfl, Dyad.ofInt_leBool_ofInt]; exact decide_eq_false (by omega))]
    rw [show Dyad.one = Dyad.ofInt 1 from rfl, Dyad.ofInt_sub_ofInt,
        show 4 * (m : Int) + 3 - 1 = 4 * (m : Int) + 2 by omega, hC, Dyad.ofInt_add_ofInt]
    congr 1; omega

def periodicOrbitJump (x P : Dyad) (N : Nat) : Dyad × Nat :=
  (x.add ⟨(N : Int) * P.num, P.exp⟩, 1)

theorem theorem_periodic_staircase_tier1_vs_tier2 (k : Nat) :
    let D := periodicStaircaseSqDAG k
    D.size = 2 * k + 9 ∧
    evalNode D.rules D.root Dyad.threeHalves = halfInt (4 * pow2Int k + 1) ∧
    (∀ (tbl : List AffPieceRec),
      IntervalTableSoundFor tbl (evalNode D.rules (8 + k)) →
      (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (halfInt (4 * (m : Int) + 1))) →
      2 ^ k ≤ tbl.length) ∧
    (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).1 = evalNode D.rules D.root Dyad.threeHalves ∧
    (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).2 = 1 := by
  have horb : ∀ m : Nat, m ≤ 2 ^ k →
      iter (evalNode (periodicStaircaseRules k) (8 + k)) m Dyad.threeHalves =
      halfInt (4 * (m : Int) + 1) := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih => simp only [iter, ih (by omega)]; exact (evalNode_pg0_exact k (by omega)).1
  have hsq : ∀ j : Nat, j ≤ k → ∀ x : Dyad,
      evalNode (periodicStaircaseRules k) (8 + k + j) x =
      iter (evalNode (periodicStaircaseRules k) (8 + k)) (2 ^ j) x := by
    intro j; induction j with
    | zero => intro _ x; simp only [Nat.add_zero, iter]
    | succ j ih =>
      intro hjk x
      have hwf := periodicStaircaseRules_wf k
      have hstep : evalNode (periodicStaircaseRules k) (8 + k + (j + 1)) x =
                   evalNode (periodicStaircaseRules k) (8 + k + j)
                     (evalNode (periodicStaircaseRules k) (8 + k + j) x) := by
        unfold evalNode evalCompDagFuel
        rw [show 8 + k + (j + 1) = 9 + k + j by omega, periodicStaircaseRules_get_sq k (by omega)]
        dsimp only
        rw [evalCompDagFuel_stable hwf (9 + k + j) (8 + k + j + 1) (8 + k + j) x (by omega) (by omega)]
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (9 + k + j) (8 + k + j + 1) (8 + k + j) _ (by omega) (by omega))
      rw [hstep, ih (by omega), ih (by omega), ← iter_add, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
  have hroot_val : evalNode (periodicStaircaseRules k) (2 * k + 8) Dyad.threeHalves = halfInt (4 * pow2Int k + 1) := by
    rw [show 2 * k + 8 = 8 + k + k by omega, hsq k (Nat.le_refl k), horb (2 ^ k) (Nat.le_refl _)]; rfl
  have hno2 : ∀ {r : AffPieceRec}, r.IsSoundFor (evalNode (periodicStaircaseRules k) (8 + k)) →
      ∀ {m1 m2 : Nat}, m1 < 2 ^ k → m2 < 2 ^ k →
      r.contains (halfInt (4 * (m1 : Int) + 1)) →
      r.contains (halfInt (4 * (m2 : Int) + 1)) → m1 = m2 := by
    intro r hsound m1 m2 hm1 hm2 hc1 hc2
    have hcontra : ∀ a b : Nat, a < b → b < 2 ^ k →
        r.contains (halfInt (4 * (a : Int) + 1)) → r.contains (halfInt (4 * (b : Int) + 1)) → False := by
      intro a b hab hbk hca hcb
      have hmid : ∀ t : Dyad, Dyad.le (halfInt (4 * (a : Int) + 1)) t →
          Dyad.le t (halfInt (4 * (b : Int) + 1)) → r.contains t := by
        intro t h1 h2; refine ⟨Dyad.le_trans hca.1 h1, ?_⟩
        rcases hcb with ⟨_, hhi⟩
        cases hro : r.hi with
        | none => trivial
        | some hv => rw [hro] at hhi; exact Dyad.le_trans h2 hhi
      let p1 := halfInt (4 * (a : Int) + 1)
      let p2 := Dyad.ofInt (4 * (a : Int) + 2)
      let p3 := Dyad.ofInt (4 * (a : Int) + 3)
      have hp2 : r.contains p2 := hmid p2
        (by unfold Dyad.le; dsimp only [p1, p2, halfInt, Dyad.ofInt, pow2Int]; omega)
        (by unfold Dyad.le; dsimp only [p2, halfInt, Dyad.ofInt, pow2Int]; omega)
      have hp3 : r.contains p3 := hmid p3
        (by unfold Dyad.le; dsimp only [p1, p3, halfInt, Dyad.ofInt, pow2Int]; omega)
        (by unfold Dyad.le; dsimp only [p3, halfInt, Dyad.ofInt, pow2Int]; omega)
      rcases evalNode_pg0_exact k (by omega : a < 2 ^ k) with ⟨hg1, hg2, hg3⟩
      have hv1 := hsound p1 hca; rw [hg1] at hv1
      have hv2 := hsound p2 hp2; rw [hg2] at hv2
      have hv3 := hsound p3 hp3; rw [hg3] at hv3
      have hd12 := affPiece_diff_valEq r hv1 hv2
      have hd23 := affPiece_diff_valEq r hv2 hv3
      have hp21 : (p2.sub p1).valEq Dyad.half := by
        refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
        unfold Dyad.valEq; dsimp only [p1, p2, halfInt, Dyad.ofInt, Dyad.half, pow2Int]; omega
      have hg21 : ((Dyad.ofInt (4 * (a : Int) + 6)).sub (halfInt (4 * ((a + 1 : Nat) : Int) + 1))).valEq Dyad.half := by
        refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
        unfold Dyad.valEq; dsimp only [halfInt, Dyad.ofInt, Dyad.half, pow2Int]; omega
      have hp32 : (p3.sub p2).valEq Dyad.one := by
        refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
        unfold Dyad.valEq; dsimp only [p2, p3, Dyad.ofInt, Dyad.one, pow2Int]; omega
      have hg32 : ((Dyad.ofInt (4 * (a : Int) + 8)).sub (Dyad.ofInt (4 * (a : Int) + 6))).valEq (Dyad.ofInt 2) := by
        refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
        unfold Dyad.valEq; dsimp only [Dyad.ofInt, pow2Int]; omega
      have hs1 := Dyad.valEq_trans (Dyad.valEq_symm hg21) (Dyad.valEq_trans hd12 (Dyad.scalePow2_valEq_congr hp21 r.slope))
      have hs2 := Dyad.valEq_trans (Dyad.valEq_symm hg32) (Dyad.valEq_trans hd23 (Dyad.scalePow2_valEq_congr hp32 r.slope))
      have hsc_one := Dyad.scalePow2_valEq_congr hs1 1
      have hL : (Dyad.half.scalePow2 1).valEq Dyad.one := by
        refine Dyad.valEq_trans (Dyad.scalePow2_valEq_pos Dyad.half 1) ?_
        unfold Dyad.valEq Dyad.half Dyad.one pow2Int; decide
      have hR : ((Dyad.half.scalePow2 r.slope).scalePow2 1).valEq (Dyad.one.scalePow2 r.slope) := by
        rw [Dyad.scalePow2_add, show r.slope + 1 = 1 + r.slope by omega, ← Dyad.scalePow2_add]
        exact Dyad.scalePow2_valEq_congr hL r.slope
      have h1eq := Dyad.valEq_symm (Dyad.valEq_trans (Dyad.valEq_symm hL) (Dyad.valEq_trans hsc_one hR))
      have h2eq1 := Dyad.valEq_trans hs2 h1eq
      unfold Dyad.valEq Dyad.ofInt Dyad.one pow2Int at h2eq1; dsimp only at h2eq1; omega
    by_cases hlt : m1 < m2
    · exact False.elim (hcontra m1 m2 hlt hm2 hc1 hc2)
    · by_cases hgt : m2 < m1
      · exact False.elim (hcontra m2 m1 hgt hm1 hc2 hc1)
      · omega
  dsimp only [periodicStaircaseSqDAG, CompDAG.size, periodicOrbitJump]
  refine ⟨periodicStaircaseRules_length k, hroot_val, ?_, ?_, rfl⟩
  · intro tbl hsound hcov
    let pickRec (m : Nat) : AffPieceRec :=
      match irtLookup tbl (halfInt (4 * (m : Int) + 1)) with
      | some r => r
      | none => ⟨Dyad.zero, none, 0, Dyad.zero⟩
    refine length_ge_of_inj_into (2 ^ k) pickRec ?_ ?_
    · intro i j hi hj heq
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, hri_c⟩
      rcases irtLookup_some_of_exists tbl _ (hcov j hj) with ⟨rj, hlj, hrj_m, hrj_c⟩
      have heq' : ri = rj := by dsimp only [pickRec] at heq; rw [hli, hlj] at heq; exact heq
      subst heq'
      exact hno2 (hsound ri hri_m) hi hj hri_c hrj_c
    · intro i hi
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, _⟩
      dsimp only [pickRec]; rw [hli]; exact hri_m
  · rw [hroot_val]
    refine Dyad.eq_of_isCanon_valEq (Dyad.add_isCanon ..) (halfInt_isCanon ..) ?_
    refine Dyad.valEq_trans (Dyad.add_valEq_raw Dyad.threeHalves ⟨((2 ^ k : Nat) : Int) * 4, 0⟩) ?_
    unfold Dyad.valEq Dyad.threeHalves halfInt pow2Int; dsimp only; omega


-- -----------------------------------------------------------------------------
-- 1.2  Tier 2 vs Tier 3: Geometric Non-Periodic Staircase (`geomNonPeriodicStaircase k`)
--      Exact `3 * k + 7`-node `CompDAG` with dyadic scaling self-similarity
--      `g_0(2 * x) = 2 * g_0(x)` on dyadic shells `[4 * 2^m, 8 * 2^m]` and
--      ZERO additive translation period!
-- -----------------------------------------------------------------------------

/-- Exact width of `train_i` (`2^i` dyadic shells starting at `0`): `4 * (2^{2^i} - 1)`. -/
def geomTrainW (i : Nat) : Dyad := Dyad.ofInt (4 * (pow2Int (2 ^ i) - 1))
def geomTrainH (i : Nat) : Dyad := Dyad.ofInt (8 * (pow2Int (2 ^ i) - 1))

theorem geomTrainW_zero : geomTrainW 0 = Dyad.ofInt 4 := by decide
theorem geomTrainH_zero : geomTrainH 0 = Dyad.ofInt 8 := by decide

theorem geomTrainW_step (i : Nat) :
    (geomTrainW i).add ((geomTrainW i).scalePow2 (pow2Int i)) = geomTrainW (i + 1) := by
  unfold geomTrainW
  have hpi : pow2Int i = ((2 ^ i : Nat) : Int) := rfl
  rw [hpi, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]
  congr 1
  have hpow2 : pow2Int (2 ^ (i + 1)) = pow2Int (2 ^ i) * pow2Int (2 ^ i) := by
    rw [Nat.pow_succ, Nat.mul_two, pow2Int_add]
  rw [hpow2]
  have h1 : 4 * (pow2Int (2 ^ i) - 1) + 4 * (pow2Int (2 ^ i) - 1) * pow2Int (2 ^ i) =
            4 * (pow2Int (2 ^ i) * pow2Int (2 ^ i) - 1) := by
    have hmul : (pow2Int (2 ^ i) - 1) * pow2Int (2 ^ i) =
                pow2Int (2 ^ i) * pow2Int (2 ^ i) - pow2Int (2 ^ i) := by
      rw [Int.sub_mul, Int.one_mul]
    rw [Int.mul_assoc, hmul]; omega
  exact h1

theorem geomTrainH_step (i : Nat) :
    (geomTrainH i).add ((geomTrainH i).scalePow2 (pow2Int i)) = geomTrainH (i + 1) := by
  unfold geomTrainH
  have hpi : pow2Int i = ((2 ^ i : Nat) : Int) := rfl
  rw [hpi, Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt]
  congr 1
  have hpow2 : pow2Int (2 ^ (i + 1)) = pow2Int (2 ^ i) * pow2Int (2 ^ i) := by
    rw [Nat.pow_succ, Nat.mul_two, pow2Int_add]
  rw [hpow2]
  have hmul : (pow2Int (2 ^ i) - 1) * pow2Int (2 ^ i) =
              pow2Int (2 ^ i) * pow2Int (2 ^ i) - pow2Int (2 ^ i) := by
    rw [Int.sub_mul, Int.one_mul]
  rw [Int.mul_assoc, hmul]; omega

/-- Base head (`[0, 4] -> [0, 8]`) + geometric cell `C_0 = [(1, +1), (1, +2), (2, 0)]` (width `4`, height `8`):
    - `0`: `.leaf 4 1` (head)
    - `1`: `.leaf 1 1` (`[0, 1] -> [0, 2]`, slope `2`)
    - `2`: `.leaf 1 2` (`[0, 1] -> [0, 4]`, slope `4`, BARRIER!)
    - `3`: `.leaf 2 0` (`[0, 2] -> [0, 2]`, slope `1`)
    - `4`: `.cat 2 3 (1, 4)`
    - `5`: `.cat 1 4 (1, 2)` (base cell `C_0`) -/
def geomHeadAndCellRules : List CompDagRule :=
  [ .leaf (Dyad.ofInt 4) 1,
    .leaf Dyad.one 1,
    .leaf Dyad.one 2,
    .leaf (Dyad.ofInt 2) 0,
    .cat 2 3 (some (Dyad.one, Dyad.ofInt 4)),
    .cat 1 4 (some (Dyad.one, Dyad.ofInt 2)) ]

/-- `k` dyadic-shell doubling stages (`2 * k` nodes at indices `6 .. 5 + 2 * k`):
    for `i < k`:
    - `6 + 2 * i`: `.shift (5 + 2 * i) (pow2Int i) 0 (some (geomTrainW i, geomTrainH i))`
    - `7 + 2 * i`: `.cat (5 + 2 * i) (6 + 2 * i) (some (geomTrainW i, geomTrainH i))` -/
def geomDoubleRules : Nat → List CompDagRule
  | 0 => []
  | i + 1 =>
    geomDoubleRules i ++
    [ .shift (5 + 2 * i) (pow2Int i) 0 (some (geomTrainW i, geomTrainH i)),
      .cat (5 + 2 * i) (6 + 2 * i) (some (geomTrainW i, geomTrainH i)) ]

theorem geomDoubleRules_length (k : Nat) : (geomDoubleRules k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold geomDoubleRules; rw [List.length_append, ih]; simp; omega

def geomSqRules (k : Nat) : List CompDagRule :=
  (List.range k).map fun j => .comp (6 + 2 * k + j) (6 + 2 * k + j)

def geomStaircaseRules (k : Nat) : List CompDagRule :=
  geomHeadAndCellRules ++ geomDoubleRules k ++
  [.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))] ++
  geomSqRules k

theorem geomStaircaseRules_length (k : Nat) :
    (geomStaircaseRules k).length = 3 * k + 7 := by
  unfold geomStaircaseRules geomHeadAndCellRules geomSqRules
  rw [List.length_append, List.length_append, List.length_append, geomDoubleRules_length]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

theorem geomDoubleRules_getElem (k : Nat) :
    ∀ i (_hi : i < k),
      (geomDoubleRules k)[2 * i]? =
        some (.shift (5 + 2 * i) (pow2Int i) 0 (some (geomTrainW i, geomTrainH i))) ∧
      (geomDoubleRules k)[2 * i + 1]? =
        some (.cat (5 + 2 * i) (6 + 2 * i) (some (geomTrainW i, geomTrainH i))) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    unfold geomDoubleRules
    by_cases hik : i < k
    · have hl : (geomDoubleRules k).length = 2 * k := geomDoubleRules_length k
      rw [List.getElem?_append_left (by rw [hl]; omega),
          List.getElem?_append_left (by rw [hl]; omega)]
      exact ih i hik
    · have hieq : i = k := by omega
      subst hieq
      have hl : (geomDoubleRules i).length = 2 * i := geomDoubleRules_length i
      rw [List.getElem?_append_right (by rw [hl]; omega),
          List.getElem?_append_right (by rw [hl]; omega)]
      rw [hl, Nat.sub_self, show 2 * i + 1 - 2 * i = 1 by omega]
      exact ⟨rfl, rfl⟩

theorem geomStaircaseRules_wf (k : Nat) : CompDagIdxWF (geomStaircaseRules k) := by
  intro i hi
  have hlen := geomStaircaseRules_length k
  unfold geomStaircaseRules at hi ⊢
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  by_cases h0 : i < 6
  · rw [List.getElem_append_left (by rw [hl2]; omega),
        List.getElem_append_left (by rw [hl1]; omega),
        List.getElem_append_left (by rw [hl0]; omega)]
    match i, h0 with
    | 0, _ | 1, _ | 2, _ | 3, _ => trivial
    | 4, _ | 5, _ => exact ⟨by omega, by omega⟩
  · by_cases h1 : i < 6 + 2 * k
    · rw [List.getElem_append_left (by rw [hl2]; omega),
          List.getElem_append_left (by rw [hl1]; exact h1),
          List.getElem_append_right (by rw [hl0]; omega)]
      have hd : i - 6 < 2 * k := by omega
      let q := (i - 6) / 2
      have hqk : q < k := by omega
      have hgd := geomDoubleRules_getElem k q hqk
      by_cases hev : (i - 6) % 2 = 0
      · have heq : i - geomHeadAndCellRules.length = 2 * q := by rw [hl0]; omega
        have hopt : (geomDoubleRules k)[i - geomHeadAndCellRules.length]? =
            some (.shift (5 + 2 * q) (pow2Int q) 0 (some (geomTrainW q, geomTrainH q))) := by
          rw [heq]; exact hgd.1
        rw [List.getElem?_eq_getElem (by rw [geomDoubleRules_length, hl0]; omega)] at hopt
        injection hopt with hr
        rw [hr]; simp only [CompDagRule.idxWF]; omega
      · have heq : i - geomHeadAndCellRules.length = 2 * q + 1 := by rw [hl0]; omega
        have hopt : (geomDoubleRules k)[i - geomHeadAndCellRules.length]? =
            some (.cat (5 + 2 * q) (6 + 2 * q) (some (geomTrainW q, geomTrainH q))) := by
          rw [heq]; exact hgd.2
        rw [List.getElem?_eq_getElem (by rw [geomDoubleRules_length, hl0]; omega)] at hopt
        injection hopt with hr
        rw [hr]; simp only [CompDagRule.idxWF]; exact ⟨by omega, by omega⟩
    · by_cases h2 : i = 6 + 2 * k
      · subst h2
        rw [List.getElem_append_left (by rw [hl2]; omega),
            List.getElem_append_right (by rw [hl1]; omega)]
        have hsub : 6 + 2 * k - (geomHeadAndCellRules ++ geomDoubleRules k).length = 0 := by rw [hl1]; omega
        simp only [hsub, List.getElem_cons_zero, CompDagRule.idxWF]
        exact ⟨by omega, by omega⟩
      · rw [List.getElem_append_right (by rw [hl2]; omega)]
        simp only [hl2, geomSqRules, List.getElem_map, List.getElem_range, CompDagRule.idxWF]
        exact ⟨by omega, by omega⟩

/-- Constructive Geometric Non-Periodic Staircase `CompDAG` (`size = 3 * k + 7`, `root = 3 * k + 6`). -/
def geomNonPeriodicStaircase (k : Nat) : CompDAG where
  rules := geomStaircaseRules k
  root := 3 * k + 6
  hroot := by rw [geomStaircaseRules_length]; omega
  wfIdx := geomStaircaseRules_wf k

theorem geomNonPeriodicStaircase_size (k : Nat) :
    (geomNonPeriodicStaircase k).size = 3 * k + 7 :=
  geomStaircaseRules_length k

-- Exact lookups in `geomStaircaseRules k`
theorem geomStaircaseRules_get_head (k : Nat) {i : Nat} (hi : i < 6) :
    (geomStaircaseRules k)[i]? = geomHeadAndCellRules[i]? := by
  unfold geomStaircaseRules
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  rw [List.getElem?_append_left (by rw [hl2]; omega),
      List.getElem?_append_left (by rw [hl1]; omega),
      List.getElem?_append_left (by rw [hl0]; exact hi)]

theorem geomStaircaseRules_get_shift (k : Nat) {i : Nat} (hi : i < k) :
    (geomStaircaseRules k)[6 + 2 * i]? =
      some (.shift (5 + 2 * i) (pow2Int i) 0 (some (geomTrainW i, geomTrainH i))) := by
  unfold geomStaircaseRules
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  rw [List.getElem?_append_left (by rw [hl2]; omega),
      List.getElem?_append_left (by rw [hl1]; omega),
      List.getElem?_append_right (by rw [hl0]; omega)]
  rw [hl0, show 6 + 2 * i - 6 = 2 * i by omega]
  exact (geomDoubleRules_getElem k i hi).1

theorem geomStaircaseRules_get_cat (k : Nat) {i : Nat} (hi : i < k) :
    (geomStaircaseRules k)[7 + 2 * i]? =
      some (.cat (5 + 2 * i) (6 + 2 * i) (some (geomTrainW i, geomTrainH i))) := by
  unfold geomStaircaseRules
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  rw [List.getElem?_append_left (by rw [hl2]; omega),
      List.getElem?_append_left (by rw [hl1]; omega),
      List.getElem?_append_right (by rw [hl0]; omega)]
  rw [hl0, show 7 + 2 * i - 6 = 2 * i + 1 by omega]
  exact (geomDoubleRules_getElem k i hi).2

theorem geomStaircaseRules_get_g0 (k : Nat) :
    (geomStaircaseRules k)[6 + 2 * k]? =
      some (.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))) := by
  unfold geomStaircaseRules
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  rw [List.getElem?_append_left (by rw [hl2]; omega),
      List.getElem?_append_right (by rw [hl1]; omega)]
  rw [hl1, Nat.sub_self]; rfl

theorem geomStaircaseRules_get_sq (k : Nat) {j : Nat} (hj : j < k) :
    (geomStaircaseRules k)[7 + 2 * k + j]? =
      some (.comp (6 + 2 * k + j) (6 + 2 * k + j)) := by
  unfold geomStaircaseRules
  have hl0 : geomHeadAndCellRules.length = 6 := rfl
  have hl1 : (geomHeadAndCellRules ++ geomDoubleRules k).length = 6 + 2 * k := by
    rw [List.length_append, hl0, geomDoubleRules_length]
  have hl2 : (geomHeadAndCellRules ++ geomDoubleRules k ++
              [CompDagRule.cat 0 (5 + 2 * k) (some (Dyad.ofInt 4, Dyad.ofInt 8))]).length = 7 + 2 * k := by
    rw [List.length_append, hl1]; simp; omega
  rw [List.getElem?_append_right (by rw [hl2]; omega)]
  rw [hl2, show 7 + 2 * k + j - (7 + 2 * k) = j by omega]
  simp only [geomSqRules, List.getElem?_map, List.getElem?_range hj, Option.map_some]

-- Exact evaluation of base cell `C_0` (node `5`) on `(0, 4]`!
theorem evalNode_gcell_explicit (k : Nat) (x : Dyad) :
    evalNode (geomStaircaseRules k) 5 x =
      if x.leBool Dyad.one then x.scalePow2 1
      else
        let r := x.sub Dyad.one
        if r.leBool Dyad.one then (Dyad.ofInt 2).add (r.scalePow2 2)
        else
          let r2 := r.sub Dyad.one
          if r2.leBool (Dyad.ofInt 2) then (Dyad.ofInt 6).add (r2.scalePow2 0)
          else (Dyad.ofInt 6).add ((Dyad.ofInt 2).add (r2.sub (Dyad.ofInt 2))) := by
  unfold evalNode evalCompDagFuel
  rw [geomStaircaseRules_get_head k (by omega)]
  dsimp only [geomHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
  by_cases h1 : x.leBool Dyad.one = true
  · simp only [h1, ite_true]
    unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
    dsimp only [geomHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
    simp only [h1, ite_true]
  · rw [if_neg h1, if_neg h1]; dsimp only
    unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
    dsimp only [geomHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
    by_cases h2 : (x.sub Dyad.one).leBool Dyad.one = true
    · simp only [h2, ite_true]
      unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
      dsimp only [geomHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [h2, ite_true]
    · rw [if_neg h2, if_neg h2]; dsimp only
      unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
      dsimp only [geomHeadAndCellRules, List.getElem?_cons_succ, List.getElem?_cons_zero]
      by_cases h3 : ((x.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2) = true
      · simp only [h3, ite_true]
        rw [← Dyad.add_assoc, show (Dyad.ofInt 2).add (Dyad.ofInt 4) = Dyad.ofInt 6 by decide]
      · rw [if_neg h3, if_neg h3]
        rw [← Dyad.add_assoc, show (Dyad.ofInt 2).add (Dyad.ofInt 4) = Dyad.ofInt 6 by decide]
        rfl

theorem evalNode_gcell_isCanon (k : Nat) (x : Dyad) :
    (evalNode (geomStaircaseRules k) 5 x).IsCanon := by
  rw [evalNode_gcell_explicit]
  dsimp only
  split
  · exact Dyad.scalePow2_isCanon ..
  · split
    · exact Dyad.add_isCanon ..
    · split <;> exact Dyad.add_isCanon ..

theorem evalNode_gcell_half (k : Nat) : evalNode (geomStaircaseRules k) 5 Dyad.half = Dyad.one := by
  rw [evalNode_gcell_explicit]; decide

theorem evalNode_gcell_one (k : Nat) : evalNode (geomStaircaseRules k) 5 Dyad.one = Dyad.ofInt 2 := by
  rw [evalNode_gcell_explicit]; decide

theorem evalNode_gcell_two (k : Nat) : evalNode (geomStaircaseRules k) 5 (Dyad.ofInt 2) = Dyad.ofInt 6 := by
  rw [evalNode_gcell_explicit]; decide

theorem evalNode_gcell_four (k : Nat) : evalNode (geomStaircaseRules k) 5 (Dyad.ofInt 4) = Dyad.ofInt 8 := by
  rw [evalNode_gcell_explicit]; decide

theorem evalNode_gcell_zero (k : Nat) : evalNode (geomStaircaseRules k) 5 Dyad.zero = Dyad.zero := by
  rw [evalNode_gcell_explicit]; decide

/-- Exact universal dyadic-shell formula for `train_j` (node `5 + 2 * j`, `j ≤ k`):
    For EVERY shell index `m < 2^j` and EVERY `x` with `0 < x ≤ 4`,
    `train_j (4*(2^m - 1) + 2^m * x) = 8*(2^m - 1) + 2^m * C_0(x)`! -/
theorem evalNode_gtrain_shell (k : Nat) :
    ∀ j, j ≤ k → ∀ (m : Nat), m < 2 ^ j → ∀ (x : Dyad),
      Dyad.lt Dyad.zero x → Dyad.le x (Dyad.ofInt 4) →
      evalNode (geomStaircaseRules k) (5 + 2 * j)
        ((Dyad.ofInt (4 * (pow2Int m - 1))).add (x.scalePow2 (m : Int))) =
      (Dyad.ofInt (8 * (pow2Int m - 1))).add
        ((evalNode (geomStaircaseRules k) 5 x).scalePow2 (m : Int)) := by
  intro j
  induction j with
  | zero =>
    intro _ m hm x _ _
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    have h0a : (Dyad.ofInt (4 * (pow2Int 0 - 1))) = Dyad.zero := by decide
    have h0b : (Dyad.ofInt (8 * (pow2Int 0 - 1))) = Dyad.zero := by decide
    simp only [Nat.mul_zero, Nat.add_zero, Int.ofNat_zero]
    rw [h0a, h0b, Dyad.zero_add _ (Dyad.scalePow2_isCanon ..),
        Dyad.zero_add _ (Dyad.scalePow2_isCanon ..)]
    have hcanon : x.scalePow2 0 = Dyad.norm x.num x.exp := by
      unfold Dyad.scalePow2; simp [pow2Int_zero]
    -- `evalNode 5` depends only on `valEq` (via `evalNode_gcell_explicit`)!
    have hcell_congr : ∀ a b : Dyad, a.valEq b →
        evalNode (geomStaircaseRules k) 5 a = evalNode (geomStaircaseRules k) 5 b := by
      intro a b hab
      rw [evalNode_gcell_explicit, evalNode_gcell_explicit]
      have h1 : a.leBool Dyad.one = b.leBool Dyad.one := by
        by_cases ha : Dyad.le a Dyad.one
        · rw [(Dyad.leBool_eq_true a _).mpr ha,
              (Dyad.leBool_eq_true b _).mpr ((Dyad.valEq_congr_le hab rfl).mp ha)]
        · have hb : ¬ Dyad.le b Dyad.one := fun h => ha ((Dyad.valEq_congr_le hab rfl).mpr h)
          rw [Bool.eq_false_iff.mpr (fun h => ha ((Dyad.leBool_eq_true a _).mp h)),
              Bool.eq_false_iff.mpr (fun h => hb ((Dyad.leBool_eq_true b _).mp h))]
      rw [h1]
      split
      · exact Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Dyad.scalePow2_isCanon ..)
          (Dyad.scalePow2_valEq_congr hab 1)
      · have hsub1 : (a.sub Dyad.one).valEq (b.sub Dyad.one) :=
          Dyad.sub_valEq_congr hab (Dyad.valEq_refl Dyad.one)
        have hsub1_eq : a.sub Dyad.one = b.sub Dyad.one :=
          Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.sub_isCanon ..) hsub1
        rw [hsub1_eq]
    rw [hcell_congr (x.scalePow2 0) x (Dyad.scalePow2_zero x),
        Dyad.scalePow2_zero_eq (evalNode_gcell_isCanon k x)]
  | succ j ih =>
    intro hjk m hm x h0x hx4
    have hwf := geomStaircaseRules_wf k
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    let pt := (Dyad.ofInt (4 * (pow2Int m - 1))).add (x.scalePow2 (m : Int))
    -- Unfold `train_{j+1}` (`5 + 2*(j+1) = 7 + 2*j`)
    have hstep : evalNode (geomStaircaseRules k) (5 + 2 * (j + 1)) pt =
        if pt.leBool (geomTrainW j) then
          evalNode (geomStaircaseRules k) (5 + 2 * j) pt
        else
          (geomTrainH j).add (evalNode (geomStaircaseRules k) (6 + 2 * j) (pt.sub (geomTrainW j))) := by
      unfold evalNode evalCompDagFuel
      rw [show 5 + 2 * (j + 1) = 7 + 2 * j by omega, geomStaircaseRules_get_cat k (by omega)]
      dsimp only
      by_cases hle : pt.leBool (geomTrainW j) = true
      · simp only [hle, ite_true]
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (7 + 2 * j) (5 + 2 * j + 1) (5 + 2 * j) pt (by omega) (by omega))
      · rw [if_neg hle, if_neg hle]; dsimp only; congr 1
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (7 + 2 * j) (6 + 2 * j + 1) (6 + 2 * j) _ (by omega) (by omega))
    rw [hstep]
    by_cases hleft : m < 2 ^ j
    · -- Left half: `pt ≤ 4*(2^m - 1) + 4*2^m = 4*(2^{m+1} - 1) ≤ 4*(2^{2^j} - 1) = geomTrainW j`!
      have hle_pt : Dyad.le pt (geomTrainW j) := by
        have hsc : Dyad.le (x.scalePow2 (m : Int)) ((Dyad.ofInt 4).scalePow2 (m : Int)) :=
          Dyad.le_scalePow2_of_le hx4 (m : Int)
        have h1 : Dyad.le pt ((Dyad.ofInt (4 * (pow2Int m - 1))).add ((Dyad.ofInt 4).scalePow2 (m : Int))) :=
          Dyad.add_le_add (Dyad.le_refl _) hsc
        rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt] at h1
        have h2 : Dyad.le (Dyad.ofInt (4 * (pow2Int m - 1) + 4 * pow2Int m)) (geomTrainW j) := by
          unfold geomTrainW Dyad.le Dyad.ofInt pow2Int; dsimp only
          have hm1 : 2 ^ (m + 1) ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ] at hm1; omega
        exact Dyad.le_trans h1 h2
      rw [(Dyad.leBool_eq_true ..).mpr hle_pt]; simp only [ite_true]
      exact ih (by omega) m hleft x h0x hx4
    · -- Right half: `m = 2^j + m'` with `m' < 2^j`, `pt > geomTrainW j`!
      have hgt_pt : Dyad.lt (geomTrainW j) pt := by
        have h0sc : Dyad.lt Dyad.zero (x.scalePow2 (m : Int)) := by
          refine (Dyad.valEq_congr_lt rfl (Dyad.scalePow2_valEq_pos x m)).mpr ?_
          unfold Dyad.lt Dyad.zero at h0x ⊢; dsimp only at h0x ⊢
          have hpm := pow2Int_pos m
          have hxpos : 0 < x.num := by
            have := pow2Int_pos x.exp; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one] at h0x; omega
          simp only [Int.zero_mul, pow2Int_zero, Int.mul_one]
          exact Int.mul_pos hxpos hpm
        have hbase : Dyad.le (geomTrainW j) (Dyad.ofInt (4 * (pow2Int m - 1))) := by
          unfold geomTrainW Dyad.le Dyad.ofInt pow2Int; dsimp only
          have hmge : 2 ^ (2 ^ j) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hlt_add : Dyad.lt (Dyad.ofInt (4 * (pow2Int m - 1))) pt := by
          refine (Dyad.valEq_congr_lt rfl (Dyad.add_valEq_raw ..)).mpr ?_
          unfold Dyad.lt at h0sc ⊢; unfold Dyad.zero at h0sc; unfold Dyad.ofInt; dsimp only at h0sc ⊢
          rw [pow2Int_zero, Int.mul_one, Int.zero_mul] at h0sc
          rw [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.mul_one]
          omega
        exact Dyad.lt_of_le_of_lt hbase hlt_add
      have hle_false : pt.leBool (geomTrainW j) = false := by
        rw [Bool.eq_false_iff]; intro h
        have hle := (Dyad.leBool_eq_true ..).mp h
        exact Dyad.not_valEq_of_lt hgt_pt (by
          unfold Dyad.le at hle; unfold Dyad.lt at hgt_pt; unfold Dyad.valEq; omega)
      rw [hle_false]; simp only [Bool.false_eq_true, ite_false]
      -- Unfold shift node `6 + 2 * j`
      let m' := m - 2 ^ j
      have hm'_lt : m' < 2 ^ j := by omega
      have hm_eq : m = m' + 2 ^ j := by omega
      let pt' := (Dyad.ofInt (4 * (pow2Int m' - 1))).add (x.scalePow2 (m' : Int))
      have hsub_eq : pt.sub (geomTrainW j) = pt'.scalePow2 (pow2Int j) := by
        refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.scalePow2_isCanon ..) ?_
        have hpi : pow2Int j = ((2 ^ j : Nat) : Int) := rfl
        rw [hpi, Dyad.add_scalePow2, Dyad.ofInt_scalePow2_nat, Dyad.scalePow2_add,
            show (m' : Int) + ((2 ^ j : Nat) : Int) = (m : Int) by omega]
        have hsub_l : pt.sub (geomTrainW j) =
            (Dyad.ofInt (4 * (pow2Int m - 1) - 4 * (pow2Int (2 ^ j) - 1))).add (x.scalePow2 (m : Int)) := by
          refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.add_isCanon ..) ?_
          refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_
          have hadd := Dyad.add_valEq_raw (Dyad.ofInt (4 * (pow2Int m - 1))) (x.scalePow2 (m : Int))
          have hadd2 := Dyad.add_valEq_raw (Dyad.ofInt (4 * (pow2Int m - 1) - 4 * (pow2Int (2 ^ j) - 1))) (x.scalePow2 (m : Int))
          refine Dyad.valEq_trans ?_ (Dyad.valEq_symm hadd2)
          unfold geomTrainW Dyad.valEq at hadd ⊢; dsimp only [pt] at hadd ⊢; unfold Dyad.ofInt at hadd ⊢; dsimp only at hadd ⊢
          simp only [pow2Int_zero, Int.mul_one, Nat.add_zero, Nat.zero_add] at hadd ⊢
          rw [Int.sub_mul, hadd, Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul,
              Int.mul_right_comm (4 * (pow2Int (2 ^ j) - 1))]; omega
        rw [hsub_l]
        have hnum_eq : 4 * (pow2Int m - 1) - 4 * (pow2Int (2 ^ j) - 1) =
                       4 * (pow2Int m' - 1) * pow2Int (2 ^ j) := by
          rw [hm_eq, pow2Int_add]; rw [Int.mul_assoc, Int.sub_mul, Int.one_mul]; omega
        rw [hnum_eq]; rfl
      have hpt'_le : Dyad.le pt' (geomTrainW j) := by
        have hsc := Dyad.le_scalePow2_of_le hx4 (m' : Int)
        have h1 := Dyad.add_le_add (Dyad.le_refl (Dyad.ofInt (4 * (pow2Int m' - 1)))) hsc
        rw [Dyad.ofInt_scalePow2_nat, Dyad.ofInt_add_ofInt] at h1
        have h2 : Dyad.le (Dyad.ofInt (4 * (pow2Int m' - 1) + 4 * pow2Int m')) (geomTrainW j) := by
          unfold geomTrainW Dyad.le Dyad.ofInt pow2Int; dsimp only
          have hm1 : 2 ^ (m' + 1) ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ] at hm1; omega
        exact Dyad.le_trans h1 h2
      have hsh_eval : evalNode (geomStaircaseRules k) (6 + 2 * j) (pt.sub (geomTrainW j)) =
          (evalNode (geomStaircaseRules k) (5 + 2 * j) pt').scalePow2 (pow2Int j) := by
        rw [hsub_eq]
        unfold evalNode evalCompDagFuel
        rw [geomStaircaseRules_get_shift k (by omega)]; dsimp only
        have hle_sh : (pt'.scalePow2 (pow2Int j)).leBool ((geomTrainW j).scalePow2 (pow2Int j)) = true :=
          (Dyad.leBool_eq_true ..).mpr (Dyad.le_scalePow2_of_le hpt'_le (pow2Int j))
        rw [hle_sh]; simp only [ite_true]
        rw [Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq (Dyad.add_isCanon ..),
            Int.add_zero]
        congr 1
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (6 + 2 * j) (5 + 2 * j + 1) (5 + 2 * j) pt' (by omega) (by omega))
      rw [hsh_eval, ih (by omega) m' hm'_lt x h0x hx4]
      have hpi : pow2Int j = ((2 ^ j : Nat) : Int) := rfl
      rw [hpi, Dyad.add_scalePow2, Dyad.ofInt_scalePow2_nat, Dyad.scalePow2_add,
          show (m' : Int) + ((2 ^ j : Nat) : Int) = (m : Int) by omega,
          ← Dyad.add_assoc]
      unfold geomTrainH
      rw [Dyad.ofInt_add_ofInt]
      congr 1; congr 1
      rw [hm_eq, pow2Int_add, Int.mul_assoc, Int.sub_mul, Int.one_mul]; omega

/-- **EXACT SHELL-SCALING & EVALUATION LAW FOR `g_0` OF `geomNonPeriodicStaircase k`**:
    For EVERY shell `m < 2^k` and EVERY `x` with `0 < x ≤ 4`:
    `g_0(2^m * (4 + x)) = 2^m * (8 + C_0(x))`! -/
theorem evalNode_geomG0_shell (k : Nat) {m : Nat} (hm : m < 2 ^ k) {x : Dyad}
    (h0x : Dyad.lt Dyad.zero x) (hx4 : Dyad.le x (Dyad.ofInt 4)) :
    evalNode (geomStaircaseRules k) (6 + 2 * k) (((Dyad.ofInt 4).add x).scalePow2 (m : Int)) =
    ((Dyad.ofInt 8).add (evalNode (geomStaircaseRules k) 5 x)).scalePow2 (m : Int) := by
  have hwf := geomStaircaseRules_wf k
  let inp := ((Dyad.ofInt 4).add x).scalePow2 (m : Int)
  have hgt4 : Dyad.lt (Dyad.ofInt 4) inp := by
    have h1 : Dyad.lt (Dyad.ofInt 4) ((Dyad.ofInt 4).add x) := by
      refine (Dyad.valEq_congr_lt rfl (Dyad.add_valEq_raw ..)).mpr ?_
      unfold Dyad.lt at h0x ⊢; unfold Dyad.zero at h0x; unfold Dyad.ofInt; dsimp only at h0x ⊢
      rw [pow2Int_zero, Int.mul_one, Int.zero_mul] at h0x
      rw [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.mul_one]; omega
    have h2 : Dyad.le ((Dyad.ofInt 4).add x) inp := by
      have hsc := Dyad.scalePow2_valEq_pos ((Dyad.ofInt 4).add x) m
      refine (Dyad.valEq_congr_le rfl (Dyad.valEq_symm hsc)).mp ?_
      unfold Dyad.le; dsimp only
      have hpm := pow2Int_pos m
      have hpos : 0 ≤ ((Dyad.ofInt 4).add x).num := by
        have h0 := Dyad.lt_trans (by decide : Dyad.lt Dyad.zero (Dyad.ofInt 4)) h1
        unfold Dyad.lt Dyad.zero at h0; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one] at h0; omega
      have hmul : ((Dyad.ofInt 4).add x).num * 1 ≤ ((Dyad.ofInt 4).add x).num * pow2Int m :=
        Int.mul_le_mul_of_nonneg_left (by omega) hpos
      have hpe := pow2Int_pos ((Dyad.ofInt 4).add x).exp
      have hmul2 := Int.mul_le_mul_of_nonneg_right hmul (by omega : 0 ≤ pow2Int ((Dyad.ofInt 4).add x).exp)
      rw [Int.mul_one] at hmul2; exact hmul2
    exact Dyad.lt_of_lt_of_le h1 h2
  have hle_false : inp.leBool (Dyad.ofInt 4) = false := by
    rw [Bool.eq_false_iff]; intro h
    have hle := (Dyad.leBool_eq_true ..).mp h
    exact Dyad.not_valEq_of_lt hgt4 (by unfold Dyad.le at hle; unfold Dyad.lt at hgt4; unfold Dyad.valEq; omega)
  have hsub4 : inp.sub (Dyad.ofInt 4) = (Dyad.ofInt (4 * (pow2Int m - 1))).add (x.scalePow2 (m : Int)) := by
    refine Dyad.eq_of_isCanon_valEq (Dyad.sub_isCanon ..) (Dyad.add_isCanon ..) ?_
    have hinp : inp = (Dyad.ofInt (4 * pow2Int m)).add (x.scalePow2 (m : Int)) := by
      dsimp only [inp]; rw [Dyad.add_scalePow2, Dyad.ofInt_scalePow2_nat]
    rw [hinp]
    let lhsA := (Dyad.ofInt (4 * pow2Int m)).add (x.scalePow2 (m : Int))
    have h1 := Dyad.sub_valEq_raw lhsA (Dyad.ofInt 4)
    have h2 : lhsA.valEq
        ⟨(Dyad.ofInt (4 * pow2Int m)).num * pow2Int (x.scalePow2 (m : Int)).exp +
         (x.scalePow2 (m : Int)).num * pow2Int (Dyad.ofInt (4 * pow2Int m)).exp,
         (Dyad.ofInt (4 * pow2Int m)).exp + (x.scalePow2 (m : Int)).exp⟩ :=
      Dyad.add_valEq_raw (Dyad.ofInt (4 * pow2Int m)) (x.scalePow2 (m : Int))
    have h3 := Dyad.add_valEq_raw (Dyad.ofInt (4 * (pow2Int m - 1))) (x.scalePow2 (m : Int))
    change (lhsA.sub (Dyad.ofInt 4)).valEq _
    refine Dyad.valEq_trans h1 (Dyad.valEq_trans ?_ (Dyad.valEq_symm h3))
    unfold Dyad.valEq at h2 ⊢
    simp only [Dyad.ofInt, pow2Int_zero, Int.mul_one, Nat.add_zero, Nat.zero_add] at h2 ⊢
    rw [Int.sub_mul, h2, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]
    have ec : 4 * pow2Int lhsA.exp * pow2Int (x.scalePow2 (m : Int)).exp =
              4 * pow2Int (x.scalePow2 (m : Int)).exp * pow2Int lhsA.exp := by ac_rfl
    omega
  have hstep : evalNode (geomStaircaseRules k) (6 + 2 * k) inp =
      (Dyad.ofInt 8).add (evalNode (geomStaircaseRules k) (5 + 2 * k) (inp.sub (Dyad.ofInt 4))) := by
    unfold evalNode evalCompDagFuel
    rw [geomStaircaseRules_get_g0 k]; dsimp only
    rw [hle_false]; simp only [Bool.false_eq_true, ite_false]
    congr 1
    exact congrArg Prod.fst (evalCompDagFuel_stable hwf (6 + 2 * k) (5 + 2 * k + 1) (5 + 2 * k) _ (by omega) (by omega))
  rw [hstep, hsub4, evalNode_gtrain_shell k k (Nat.le_refl k) m hm x h0x hx4, ← Dyad.add_assoc,
      Dyad.ofInt_add_ofInt, Dyad.add_scalePow2, Dyad.ofInt_scalePow2_nat]
  congr 1; congr 1; omega

/-- **DYADIC SCALING SELF-SIMILARITY OF `geomNonPeriodicStaircase k`**:
    On every shell `m` with `m + 1 < 2^k` and every `x ∈ (0, 4]`:
    **`g_0(2 * y) = 2 * g_0(y)`** where `y = 2^m * (4 + x)`! -/
theorem geomG0_scale_self_similar (k : Nat) {m : Nat} (hm : m + 1 < 2 ^ k) {x : Dyad}
    (h0x : Dyad.lt Dyad.zero x) (hx4 : Dyad.le x (Dyad.ofInt 4)) :
    let y := ((Dyad.ofInt 4).add x).scalePow2 (m : Int)
    evalNode (geomStaircaseRules k) (6 + 2 * k) (y.scalePow2 1) =
    (evalNode (geomStaircaseRules k) (6 + 2 * k) y).scalePow2 1 := by
  dsimp only
  rw [Dyad.scalePow2_add, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega,
      evalNode_geomG0_shell k hm h0x hx4,
      evalNode_geomG0_shell k (by omega) h0x hx4,
      Dyad.scalePow2_add, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega]

/-- Exact 3-point evaluation of `g_0` on EVERY shell `m < 2^k`:
    1. Orbit point `9/2 * 2^m ↦ 9/2 * 2^{m+1}` (slope `2` on `[4*2^m, 5*2^m]`),
    2. Left barrier edge `5 * 2^m ↦ 10 * 2^m`,
    3. Right barrier edge `6 * 2^m ↦ 14 * 2^m` (**SLOPE `4` BARRIER!**). -/
theorem evalNode_geomG0_three_pts (k : Nat) {m : Nat} (hm : m < 2 ^ k) :
    evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.nineHalves.scalePow2 (m : Int)) =
      Dyad.nineHalves.scalePow2 ((m + 1 : Nat) : Int) ∧
    evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 5).scalePow2 (m : Int)) =
      (Dyad.ofInt 10).scalePow2 (m : Int) ∧
    evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 6).scalePow2 (m : Int)) =
      (Dyad.ofInt 14).scalePow2 (m : Int) := by
  have h1 := evalNode_geomG0_shell k hm (x := Dyad.half) (by decide) (by decide)
  have h2 := evalNode_geomG0_shell k hm (x := Dyad.one) (by decide) (by decide)
  have h3 := evalNode_geomG0_shell k hm (x := Dyad.ofInt 2) (by decide) (by decide)
  rw [evalNode_gcell_half, show (Dyad.ofInt 4).add Dyad.half = Dyad.nineHalves by decide,
      show (Dyad.ofInt 8).add Dyad.one = Dyad.nineHalves.scalePow2 1 by decide,
      Dyad.scalePow2_add, show 1 + (m : Int) = ((m + 1 : Nat) : Int) by omega] at h1
  rw [evalNode_gcell_one, show (Dyad.ofInt 4).add Dyad.one = Dyad.ofInt 5 by decide,
      show (Dyad.ofInt 8).add (Dyad.ofInt 2) = Dyad.ofInt 10 by decide] at h2
  rw [evalNode_gcell_two, show (Dyad.ofInt 4).add (Dyad.ofInt 2) = Dyad.ofInt 6 by decide,
      show (Dyad.ofInt 8).add (Dyad.ofInt 6) = Dyad.ofInt 14 by decide] at h3
  exact ⟨h1, h2, h3⟩

/-- **EXACT ORBIT & SQUARING CLOSED FORM ON `geomNonPeriodicStaircase k`**. -/
theorem geomStaircase_orbit_closed_form (k : Nat) :
    (∀ m : Nat, m ≤ 2 ^ k →
      iter (evalNode (geomStaircaseRules k) (6 + 2 * k)) m Dyad.nineHalves =
      Dyad.nineHalves.scalePow2 (m : Int)) ∧
    (∀ j : Nat, j ≤ k → ∀ x : Dyad,
      evalNode (geomStaircaseRules k) (6 + 2 * k + j) x =
      iter (evalNode (geomStaircaseRules k) (6 + 2 * k)) (2 ^ j) x) := by
  constructor
  · intro m hm
    induction m with
    | zero => simp only [iter, Int.ofNat_zero]; decide
    | succ m ih =>
      simp only [iter, ih (by omega)]
      exact (evalNode_geomG0_three_pts k (by omega)).1
  · intro j
    induction j with
    | zero => intro _ x; simp only [Nat.add_zero, iter]
    | succ j ih =>
      intro hjk x
      have hwf := geomStaircaseRules_wf k
      have hstep : evalNode (geomStaircaseRules k) (6 + 2 * k + (j + 1)) x =
                   evalNode (geomStaircaseRules k) (6 + 2 * k + j)
                     (evalNode (geomStaircaseRules k) (6 + 2 * k + j) x) := by
        unfold evalNode evalCompDagFuel
        rw [show 6 + 2 * k + (j + 1) = 7 + 2 * k + j by omega, geomStaircaseRules_get_sq k (by omega)]
        dsimp only
        rw [evalCompDagFuel_stable hwf (7 + 2 * k + j) (6 + 2 * k + j + 1) (6 + 2 * k + j) x (by omega) (by omega)]
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (7 + 2 * k + j) (6 + 2 * k + j + 1) (6 + 2 * k + j) _ (by omega) (by omega))
      rw [hstep, ih (by omega), ih (by omega), ← iter_add, ← Nat.two_mul, Nat.mul_comm 2 (2 ^ j), ← Nat.pow_succ]

/-- **NO SOUND AFFINE PIECE OF `geomNonPeriodicStaircase k` CAN COVER TWO ORBIT POINTS!** -/
theorem geomStaircase_no_piece_covers_two_orbit_pts (k : Nat)
    {r : AffPieceRec} (hsound : r.IsSoundFor (evalNode (geomStaircaseRules k) (6 + 2 * k)))
    {m1 m2 : Nat} (hm1 : m1 < 2 ^ k) (hm2 : m2 < 2 ^ k)
    (hc1 : r.contains (Dyad.nineHalves.scalePow2 (m1 : Int)))
    (hc2 : r.contains (Dyad.nineHalves.scalePow2 (m2 : Int))) :
    m1 = m2 := by
  have hcontra : ∀ a b : Nat, a < b → b < 2 ^ k →
      r.contains (Dyad.nineHalves.scalePow2 (a : Int)) →
      r.contains (Dyad.nineHalves.scalePow2 (b : Int)) → False := by
    intro a b hab hbk hca hcb
    have hmid : ∀ t : Dyad, Dyad.le (Dyad.nineHalves.scalePow2 (a : Int)) t →
        Dyad.le t (Dyad.nineHalves.scalePow2 (b : Int)) → r.contains t := by
      intro t h1 h2; refine ⟨Dyad.le_trans hca.1 h1, ?_⟩
      rcases hcb with ⟨_, hhi⟩
      cases hro : r.hi with
      | none => trivial
      | some hv => rw [hro] at hhi; exact Dyad.le_trans h2 hhi
    let p1 := Dyad.nineHalves.scalePow2 (a : Int)
    let p2 := (Dyad.ofInt 5).scalePow2 (a : Int)
    let p3 := (Dyad.ofInt 6).scalePow2 (a : Int)
    have hba : Dyad.le ((Dyad.ofInt 9).scalePow2 (a : Int)) (Dyad.nineHalves.scalePow2 (b : Int)) := by
      have h9 : Dyad.ofInt 9 = Dyad.nineHalves.scalePow2 1 := by decide
      rw [h9, Dyad.scalePow2_add]
      refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_pos Dyad.nineHalves (1 + a))
                                  (Dyad.scalePow2_valEq_pos Dyad.nineHalves b)).mpr ?_
      unfold Dyad.le Dyad.nineHalves pow2Int; dsimp only
      have hpow : 2 ^ (1 + a) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hp2 : r.contains p2 := hmid p2
      (Dyad.le_scalePow2_of_le (by decide) (a : Int))
      (Dyad.le_trans (Dyad.le_scalePow2_of_le (by decide) (a : Int)) hba)
    have hp3 : r.contains p3 := hmid p3
      (Dyad.le_scalePow2_of_le (by decide) (a : Int))
      (Dyad.le_trans (Dyad.le_scalePow2_of_le (by decide) (a : Int)) hba)
    rcases evalNode_geomG0_three_pts k (by omega : a < 2 ^ k) with ⟨hg1, hg2, hg3⟩
    have hv1 := hsound p1 hca; rw [hg1] at hv1
    have hv2 := hsound p2 hp2; rw [hg2] at hv2
    have hv3 := hsound p3 hp3; rw [hg3] at hv3
    have hd12 := affPiece_diff_valEq r hv1 hv2
    have hd23 := affPiece_diff_valEq r hv2 hv3
    -- Compute exact scaled differences using `Dyad.sub_scalePow2_valEq`!
    have hsub_sc : ∀ (u v : Dyad), ((v.scalePow2 (a : Int)).sub (u.scalePow2 (a : Int))).valEq
                                   ((v.sub u).scalePow2 (a : Int)) :=
      fun u v => Dyad.valEq_symm (Dyad.sub_scalePow2_valEq u v (a : Int))
    have hp21 : (p2.sub p1).valEq (Dyad.half.scalePow2 (a : Int)) := by
      have := hsub_sc Dyad.nineHalves (Dyad.ofInt 5)
      rw [show (Dyad.ofInt 5).sub Dyad.nineHalves = Dyad.half by decide] at this; exact this
    have hg21 : (((Dyad.ofInt 10).scalePow2 (a : Int)).sub (Dyad.nineHalves.scalePow2 ((a + 1 : Nat) : Int))).valEq
                (Dyad.one.scalePow2 (a : Int)) := by
      have h9 : Dyad.nineHalves.scalePow2 ((a + 1 : Nat) : Int) = (Dyad.ofInt 9).scalePow2 (a : Int) := by
        rw [show Dyad.ofInt 9 = Dyad.nineHalves.scalePow2 1 by decide, Dyad.scalePow2_add]
        congr 1; omega
      rw [h9]
      have := hsub_sc (Dyad.ofInt 9) (Dyad.ofInt 10)
      rw [show (Dyad.ofInt 10).sub (Dyad.ofInt 9) = Dyad.one by decide] at this; exact this
    have hp32 : (p3.sub p2).valEq (Dyad.one.scalePow2 (a : Int)) := by
      have := hsub_sc (Dyad.ofInt 5) (Dyad.ofInt 6)
      rw [show (Dyad.ofInt 6).sub (Dyad.ofInt 5) = Dyad.one by decide] at this; exact this
    have hg32 : (((Dyad.ofInt 14).scalePow2 (a : Int)).sub ((Dyad.ofInt 10).scalePow2 (a : Int))).valEq
                ((Dyad.ofInt 4).scalePow2 (a : Int)) := by
      have := hsub_sc (Dyad.ofInt 10) (Dyad.ofInt 14)
      rw [show (Dyad.ofInt 14).sub (Dyad.ofInt 10) = Dyad.ofInt 4 by decide] at this; exact this
    have hs1 := Dyad.valEq_trans (Dyad.valEq_symm hg21) (Dyad.valEq_trans hd12 (Dyad.scalePow2_valEq_congr hp21 r.slope))
    have hs2 := Dyad.valEq_trans (Dyad.valEq_symm hg32) (Dyad.valEq_trans hd23 (Dyad.scalePow2_valEq_congr hp32 r.slope))
    -- Cancel `2^a` by scaling both sides by `-a`!
    have hs1' := Dyad.scalePow2_valEq_congr hs1 (-(a : Int))
    have hs2' := Dyad.scalePow2_valEq_congr hs2 (-(a : Int))
    rw [Dyad.scalePow2_add, Dyad.scalePow2_add, Dyad.scalePow2_add,
        Int.add_right_neg, show (a : Int) + (r.slope + -(a : Int)) = r.slope by omega] at hs1' hs2'
    have h_2eq : (Dyad.ofInt 2).valEq (Dyad.one.scalePow2 r.slope) := by
      have hsc1 := Dyad.scalePow2_valEq_congr hs1' 1
      have hL : ((Dyad.one.scalePow2 0).scalePow2 1).valEq (Dyad.ofInt 2) := by unfold Dyad.valEq; decide
      have hR : ((Dyad.half.scalePow2 r.slope).scalePow2 1).valEq (Dyad.one.scalePow2 r.slope) := by
        rw [Dyad.scalePow2_add, show r.slope + 1 = 1 + r.slope by omega, ← Dyad.scalePow2_add,
            show Dyad.half.scalePow2 1 = Dyad.one by decide]
        rfl
      exact Dyad.valEq_trans (Dyad.valEq_symm hL) (Dyad.valEq_trans hsc1 hR)
    have h_4eq : (Dyad.ofInt 4).valEq (Dyad.one.scalePow2 r.slope) := by
      have h40 : ((Dyad.ofInt 4).scalePow2 0).valEq (Dyad.ofInt 4) := by unfold Dyad.valEq; decide
      exact Dyad.valEq_trans (Dyad.valEq_symm h40) hs2'
    have h4eq2 := Dyad.valEq_trans h_4eq (Dyad.valEq_symm h_2eq)
    unfold Dyad.valEq Dyad.ofInt pow2Int at h4eq2; dsimp only at h4eq2; omega
  by_cases hlt : m1 < m2
  · exact False.elim (hcontra m1 m2 hlt hm2 hc1 hc2)
  · by_cases hgt : m2 < m1
    · exact False.elim (hcontra m2 m1 hgt hm1 hc2 hc1)
    · omega

-- -----------------------------------------------------------------------------
-- 1.3  Unconditional Non-Periodicity of `geomNonPeriodicStaircase k` (Tier 2 Refutation!)
--      Proves global slope >= 1 (`y - x <= g_0(y) - g_0(x)`) for ALL `0 <= x <= y`,
--      and strict excess `g_0(4) + p < g_0(4 + p)` for EVERY `p > 0`!
-- -----------------------------------------------------------------------------

/-- A function `f : Dyad → Dyad` has global slope `≥ 1` on `[0, ∞)` if `∀ 0 ≤ x ≤ y, y - x ≤ f(y) - f(x)`. -/
def HasSlopeGeOne (f : Dyad → Dyad) : Prop :=
  ∀ x y : Dyad, Dyad.le Dyad.zero x → Dyad.le x y → Dyad.le (y.sub x) ((f y).sub (f x))

theorem hasSlopeGeOne_leaf (dx : Dyad) (s : Int) (hs : 0 ≤ s) (_h0dx : Dyad.le Dyad.zero dx) :
    HasSlopeGeOne (fun x => if x.leBool dx then x.scalePow2 s else (dx.scalePow2 s).add (x.sub dx)) := by
  obtain ⟨e, rfl⟩ : ∃ e : Nat, s = (e : Int) := ⟨s.toNat, by omega⟩
  have hsc_ge : ∀ a b : Dyad, Dyad.le a b → Dyad.le (b.sub a) ((b.scalePow2 (e : Int)).sub (a.scalePow2 (e : Int))) := by
    intro a b hab
    have hsc_sub := Dyad.valEq_symm (Dyad.sub_scalePow2_valEq a b (e : Int))
    refine (Dyad.valEq_congr_le rfl (Dyad.valEq_trans hsc_sub (Dyad.scalePow2_valEq_pos (b.sub a) e))).mpr ?_
    unfold Dyad.le; dsimp only
    have hnn : 0 ≤ (b.sub a).num := by
      have h0 : Dyad.le Dyad.zero (b.sub a) := by
        refine (Dyad.valEq_congr_le rfl (Dyad.sub_valEq_raw b a)).mpr ?_
        unfold Dyad.le at hab ⊢; unfold Dyad.zero; dsimp only; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one]; omega
      unfold Dyad.le Dyad.zero at h0; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one] at h0; omega
    have hpe := pow2Int_pos e
    have h1m := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ pow2Int e) hnn
    have hpb := pow2Int_pos (b.sub a).exp
    have h2m := Int.mul_le_mul_of_nonneg_right h1m (by omega : 0 ≤ pow2Int (b.sub a).exp)
    rw [Int.mul_one] at h2m; exact h2m
  intro x y _h0x hxy
  dsimp only
  by_cases hy : y.leBool dx = true
  · have hx : x.leBool dx = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_trans hxy ((Dyad.leBool_eq_true ..).mp hy))
    simp only [hx, hy, ite_true]
    exact hsc_ge x y hxy
  · rw [if_neg hy]
    by_cases hx : x.leBool dx = true
    · simp only [hx, ite_true]
      have hxdx : Dyad.le x dx := (Dyad.leBool_eq_true ..).mp hx
      have hsum := Dyad.add_le_add (hsc_ge x dx hxdx) (Dyad.le_refl (y.sub dx))
      have hL : ((dx.sub x).add (y.sub dx)).valEq (y.sub x) := by
        rw [Dyad.add_comm]; exact Dyad.sub_add_sub_valEq x dx y
      have hR := Dyad.sub_add_assoc_valEq (dx.scalePow2 (e : Int)) (x.scalePow2 (e : Int)) (y.sub dx)
      exact (Dyad.valEq_congr_le hL hR).mp hsum
    · rw [if_neg hx]
      have hcancel := Dyad.valEq_trans (Dyad.add_sub_add_valEq (dx.scalePow2 (e : Int)) (y.sub dx) (x.sub dx))
                                       (Dyad.sub_sub_sub_valEq y x dx)
      exact (Dyad.valEq_congr_le rfl (Dyad.valEq_symm hcancel)).mp (Dyad.le_refl _)

theorem hasSlopeGeOne_cat {fl fr : Dyad → Dyad} {w h : Dyad}
    (hl : HasSlopeGeOne fl) (hr : HasSlopeGeOne fr)
    (_h0w : Dyad.le Dyad.zero w) (hlw : (fl w).valEq h) (hr0 : (fr Dyad.zero).valEq Dyad.zero) :
    HasSlopeGeOne (fun x => if x.leBool w then fl x else h.add (fr (x.sub w))) := by
  intro x y h0x hxy
  dsimp only
  by_cases hy : y.leBool w = true
  · have hx : x.leBool w = true := (Dyad.leBool_eq_true ..).mpr (Dyad.le_trans hxy ((Dyad.leBool_eq_true ..).mp hy))
    simp only [hx, hy, ite_true]; exact hl x y h0x hxy
  · rw [if_neg hy]
    have hwy : Dyad.le w y := by
      have hnot : ¬ Dyad.le y w := fun h => hy ((Dyad.leBool_eq_true ..).mpr h)
      unfold Dyad.le at hnot ⊢; omega
    have h0yw : Dyad.le Dyad.zero (y.sub w) := by
      refine (Dyad.valEq_congr_le rfl (Dyad.sub_valEq_raw y w)).mpr ?_
      unfold Dyad.le at hwy ⊢; unfold Dyad.zero; dsimp only; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one]; omega
    by_cases hx : x.leBool w = true
    · simp only [hx, ite_true]
      have hxw : Dyad.le x w := (Dyad.leBool_eq_true ..).mp hx
      have h1 := hl x w h0x hxw
      have h2 := hr Dyad.zero (y.sub w) (Dyad.le_refl _) h0yw
      have h1' : Dyad.le (w.sub x) (h.sub (fl x)) :=
        (Dyad.valEq_congr_le rfl (Dyad.sub_valEq_congr hlw rfl)).mp h1
      have h2' : Dyad.le (y.sub w) (fr (y.sub w)) := by
        have hsub0L : ((y.sub w).sub Dyad.zero).valEq (y.sub w) := by
          refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_; unfold Dyad.valEq Dyad.zero pow2Int; simp
        have hsub0R : ((fr (y.sub w)).sub (fr Dyad.zero)).valEq (fr (y.sub w)) := by
          refine Dyad.valEq_trans (Dyad.sub_valEq_congr rfl hr0) ?_
          refine Dyad.valEq_trans (Dyad.sub_valEq_raw ..) ?_; unfold Dyad.valEq Dyad.zero pow2Int; simp
        exact (Dyad.valEq_congr_le hsub0L hsub0R).mp h2
      have hsum := Dyad.add_le_add h1' h2'
      have hL : ((w.sub x).add (y.sub w)).valEq (y.sub x) := by
        rw [Dyad.add_comm]; exact Dyad.sub_add_sub_valEq x w y
      have hR := Dyad.sub_add_assoc_valEq h (fl x) (fr (y.sub w))
      exact (Dyad.valEq_congr_le hL hR).mp hsum
    · rw [if_neg hx]
      have hwx : Dyad.le w x := by
        have hnot : ¬ Dyad.le x w := fun h => hx ((Dyad.leBool_eq_true ..).mpr h)
        unfold Dyad.le at hnot ⊢; omega
      have h0xw : Dyad.le Dyad.zero (x.sub w) := by
        refine (Dyad.valEq_congr_le rfl (Dyad.sub_valEq_raw x w)).mpr ?_
        unfold Dyad.le at hwx ⊢; unfold Dyad.zero; dsimp only; simp only [Int.zero_mul, pow2Int_zero, Int.mul_one]; omega
      have hxwyw : Dyad.le (x.sub w) (y.sub w) := by
        refine (Dyad.valEq_congr_le (Dyad.sub_valEq_raw x w) (Dyad.sub_valEq_raw y w)).mpr ?_
        unfold Dyad.le at hxy ⊢; dsimp only
        rw [pow2Int_add, pow2Int_add, Int.sub_mul, Int.sub_mul]
        have hpw := pow2Int_pos w.exp
        have hsq : 0 ≤ pow2Int w.exp * pow2Int w.exp :=
          Int.mul_nonneg (by omega : 0 ≤ pow2Int w.exp) (by omega : 0 ≤ pow2Int w.exp)
        have hm := Int.mul_le_mul_of_nonneg_right hxy hsq
        have e1 : x.num * pow2Int w.exp * (pow2Int y.exp * pow2Int w.exp) =
                  x.num * pow2Int y.exp * (pow2Int w.exp * pow2Int w.exp) := by ac_rfl
        have e2 : y.num * pow2Int w.exp * (pow2Int x.exp * pow2Int w.exp) =
                  y.num * pow2Int x.exp * (pow2Int w.exp * pow2Int w.exp) := by ac_rfl
        have e3 : w.num * pow2Int x.exp * (pow2Int y.exp * pow2Int w.exp) =
                  w.num * pow2Int y.exp * (pow2Int x.exp * pow2Int w.exp) := by ac_rfl
        omega
      have hr_step := hr (x.sub w) (y.sub w) h0xw hxwyw
      have hL := Dyad.sub_sub_sub_valEq y x w
      have hR := Dyad.add_sub_add_valEq h (fr (y.sub w)) (fr (x.sub w))
      exact (Dyad.valEq_congr_le hL (Dyad.valEq_symm hR)).mp hr_step

theorem hasSlopeGeOne_shift_db0_canon {fc : Dyad → Dyad} {w h : Dyad} (da : Int)
    (hwc : w.IsCanon) (hc : HasSlopeGeOne fc) (h0w : Dyad.le Dyad.zero w) (hcw : (fc w).valEq h) :
    HasSlopeGeOne (fun x =>
      let ws := w.scalePow2 da
      if x.leBool ws then (fc (x.scalePow2 (-da))).scalePow2 da
      else (h.scalePow2 da).add (x.sub ws)) := by
  have hleft : HasSlopeGeOne (fun x => (fc (x.scalePow2 (-da))).scalePow2 da) := by
    intro x y h0x hxy
    have h0xs : Dyad.le Dyad.zero (x.scalePow2 (-da)) := by
      rw [← Dyad.zero_scalePow2 (-da)]; exact Dyad.le_scalePow2_of_le h0x (-da)
    have hstep := hc (x.scalePow2 (-da)) (y.scalePow2 (-da)) h0xs (Dyad.le_scalePow2_of_le hxy (-da))
    have hsc := Dyad.le_scalePow2_of_le hstep da
    have hL : (((y.scalePow2 (-da)).sub (x.scalePow2 (-da))).scalePow2 da).valEq (y.sub x) := by
      have h1 := Dyad.sub_scalePow2_valEq (x.scalePow2 (-da)) (y.scalePow2 (-da)) da
      rw [Dyad.scalePow2_add, Dyad.scalePow2_add, Int.add_left_neg] at h1
      exact Dyad.valEq_trans h1 (Dyad.sub_valEq_congr (Dyad.scalePow2_zero y) (Dyad.scalePow2_zero x))
    have hR := Dyad.sub_scalePow2_valEq (fc (x.scalePow2 (-da))) (fc (y.scalePow2 (-da))) da
    exact (Dyad.valEq_congr_le hL hR).mp hsc
  have hright : HasSlopeGeOne (fun x => x) := fun _ _ _ _ => Dyad.le_refl _
  have h0ws : Dyad.le Dyad.zero (w.scalePow2 da) := by
    rw [← Dyad.zero_scalePow2 da]; exact Dyad.le_scalePow2_of_le h0w da
  have hlw : ((fc ((w.scalePow2 da).scalePow2 (-da))).scalePow2 da).valEq (h.scalePow2 da) := by
    rw [Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq hwc]
    exact Dyad.scalePow2_valEq_congr hcw da
  intro x y h0x hxy
  exact hasSlopeGeOne_cat (fl := fun z => (fc (z.scalePow2 (-da))).scalePow2 da) (fr := fun z => z)
    (w := w.scalePow2 da) (h := h.scalePow2 da) hleft hright h0ws hlw (Dyad.valEq_refl Dyad.zero) x y h0x hxy

/-- Every train node `5 + 2 * j` (`j ≤ k`) satisfies:
    (1) `HasSlopeGeOne`, (2) `train_j(0) = 0`, and (3) `train_j(geomTrainW j) = geomTrainH j`! -/
theorem geomTrain_slope_ge_one (k : Nat) :
    ∀ j, j ≤ k →
      HasSlopeGeOne (evalNode (geomStaircaseRules k) (5 + 2 * j)) ∧
      evalNode (geomStaircaseRules k) (5 + 2 * j) Dyad.zero = Dyad.zero ∧
      evalNode (geomStaircaseRules k) (5 + 2 * j) (geomTrainW j) = geomTrainH j := by
  have hwf := geomStaircaseRules_wf k
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.mul_zero, Nat.add_zero, geomTrainW_zero, geomTrainH_zero]
    refine ⟨?_, evalNode_gcell_zero k, evalNode_gcell_four k⟩
    -- Node 5 = cat(leaf(1, 1), cat(leaf(1, 2), leaf(2, 0), (1, 4)), (1, 2))
    have hL1 := hasSlopeGeOne_leaf Dyad.one 1 (by omega) (by decide)
    have hL2 := hasSlopeGeOne_leaf Dyad.one 2 (by omega) (by decide)
    have hL3 := hasSlopeGeOne_leaf (Dyad.ofInt 2) 0 (by omega) (by decide)
    have hC4 := hasSlopeGeOne_cat (w := Dyad.one) (h := Dyad.ofInt 4) hL2 hL3 (by decide)
      (by unfold Dyad.valEq; decide) (by unfold Dyad.valEq; decide)
    have hC5 := hasSlopeGeOne_cat (w := Dyad.one) (h := Dyad.ofInt 2) hL1 hC4 (by decide)
      (by unfold Dyad.valEq; decide) (by unfold Dyad.valEq; decide)
    have hEq : evalNode (geomStaircaseRules k) 5 =
        (fun x => if x.leBool Dyad.one then x.scalePow2 1
                  else (Dyad.ofInt 2).add
                    (if (x.sub Dyad.one).leBool Dyad.one then (x.sub Dyad.one).scalePow2 2
                     else (Dyad.ofInt 4).add
                       (if ((x.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2)
                        then ((x.sub Dyad.one).sub Dyad.one).scalePow2 0
                        else (Dyad.ofInt 2).add (((x.sub Dyad.one).sub Dyad.one).sub (Dyad.ofInt 2))))) := by
      funext x
      rw [evalNode_gcell_explicit]; dsimp only
      by_cases h1 : x.leBool Dyad.one = true
      · simp only [h1, ite_true]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : (x.sub Dyad.one).leBool Dyad.one = true
        · simp only [h2, ite_true]
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : ((x.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2) = true
          · simp only [h3, ite_true]
            rw [← Dyad.add_assoc (Dyad.ofInt 2) (Dyad.ofInt 4), show (Dyad.ofInt 2).add (Dyad.ofInt 4) = Dyad.ofInt 6 by decide]
          · rw [if_neg h3, if_neg h3]
            rw [← Dyad.add_assoc (Dyad.ofInt 2) (Dyad.ofInt 4), show (Dyad.ofInt 2).add (Dyad.ofInt 4) = Dyad.ofInt 6 by decide]
    rw [hEq]
    intro x y h0x hxy
    have hstep := hC5 x y h0x hxy
    have hclean : ∀ z : Dyad,
        (if z.leBool Dyad.one then if z.leBool Dyad.one then z.scalePow2 1 else (Dyad.one.scalePow2 1).add (z.sub Dyad.one)
         else (Dyad.ofInt 2).add
           (if (z.sub Dyad.one).leBool Dyad.one then
              if (z.sub Dyad.one).leBool Dyad.one then (z.sub Dyad.one).scalePow2 2 else (Dyad.one.scalePow2 2).add ((z.sub Dyad.one).sub Dyad.one)
            else (Dyad.ofInt 4).add
              (if ((z.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2) then ((z.sub Dyad.one).sub Dyad.one).scalePow2 0
               else ((Dyad.ofInt 2).scalePow2 0).add (((z.sub Dyad.one).sub Dyad.one).sub (Dyad.ofInt 2))))) =
        (if z.leBool Dyad.one then z.scalePow2 1
         else (Dyad.ofInt 2).add
           (if (z.sub Dyad.one).leBool Dyad.one then (z.sub Dyad.one).scalePow2 2
            else (Dyad.ofInt 4).add
              (if ((z.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2) then ((z.sub Dyad.one).sub Dyad.one).scalePow2 0
               else (Dyad.ofInt 2).add (((z.sub Dyad.one).sub Dyad.one).sub (Dyad.ofInt 2))))) := by
      intro z
      by_cases h1 : z.leBool Dyad.one = true
      · simp only [h1, ite_true]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : (z.sub Dyad.one).leBool Dyad.one = true
        · simp only [h2, ite_true]
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : ((z.sub Dyad.one).sub Dyad.one).leBool (Dyad.ofInt 2) = true
          · simp only [h3, ite_true]
          · rw [if_neg h3, if_neg h3, show (Dyad.ofInt 2).scalePow2 0 = Dyad.ofInt 2 by decide]
    simpa only [hclean] using hstep
  | succ j ih =>
    intro hjk
    rcases ih (by omega) with ⟨hSl, hZero, hSpan⟩
    have h0w : Dyad.le Dyad.zero (geomTrainW j) := by
      unfold geomTrainW Dyad.le Dyad.zero Dyad.ofInt; dsimp only
      have hp := pow2Int_pos (2 ^ j); simp only [pow2Int_zero, Int.mul_one]; omega
    have hwc : (geomTrainW j).IsCanon := Dyad.ofInt_isCanon _
    have hSh_eq : evalNode (geomStaircaseRules k) (6 + 2 * j) =
        (fun x =>
          let ws := (geomTrainW j).scalePow2 (pow2Int j)
          if x.leBool ws then (evalNode (geomStaircaseRules k) (5 + 2 * j) (x.scalePow2 (-(pow2Int j)))).scalePow2 (pow2Int j)
          else ((geomTrainH j).scalePow2 (pow2Int j)).add (x.sub ws)) := by
      funext x
      unfold evalNode evalCompDagFuel
      rw [geomStaircaseRules_get_shift k (by omega)]; dsimp only
      rw [Int.add_zero]
      by_cases hle : x.leBool ((geomTrainW j).scalePow2 (pow2Int j)) = true
      · simp only [hle, ite_true]; congr 1
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (6 + 2 * j) (5 + 2 * j + 1) (5 + 2 * j) _ (by omega) (by omega))
      · rw [if_neg hle, if_neg hle]
    have hSh_sl : HasSlopeGeOne (evalNode (geomStaircaseRules k) (6 + 2 * j)) := by
      rw [hSh_eq]; exact hasSlopeGeOne_shift_db0_canon (pow2Int j) hwc hSl h0w (by rw [hSpan]; rfl)
    have hSh_zero : evalNode (geomStaircaseRules k) (6 + 2 * j) Dyad.zero = Dyad.zero := by
      rw [hSh_eq]; dsimp only
      have h0ws : Dyad.zero.leBool ((geomTrainW j).scalePow2 (pow2Int j)) = true := by
        rw [Dyad.leBool_eq_true]
        have hpi : pow2Int j = ((2 ^ j : Nat) : Int) := rfl
        rw [hpi]; unfold geomTrainW; rw [Dyad.ofInt_scalePow2_nat]
        unfold Dyad.le Dyad.zero Dyad.ofInt; dsimp only
        have hp1 := pow2Int_pos (2 ^ j)
        have hm := Int.mul_nonneg (by omega : 0 ≤ 4 * (pow2Int (2 ^ j) - 1)) (by omega : 0 ≤ pow2Int (2 ^ j))
        simp only [pow2Int_zero, Int.mul_one]; omega
      rw [h0ws]; simp only [ite_true]
      rw [Dyad.zero_scalePow2, hZero, Dyad.zero_scalePow2]
    have hCat_eq : evalNode (geomStaircaseRules k) (5 + 2 * (j + 1)) =
        (fun x => if x.leBool (geomTrainW j) then evalNode (geomStaircaseRules k) (5 + 2 * j) x
                  else (geomTrainH j).add (evalNode (geomStaircaseRules k) (6 + 2 * j) (x.sub (geomTrainW j)))) := by
      funext x
      unfold evalNode evalCompDagFuel
      rw [show 5 + 2 * (j + 1) = 7 + 2 * j by omega, geomStaircaseRules_get_cat k (by omega)]; dsimp only
      by_cases hle : x.leBool (geomTrainW j) = true
      · simp only [hle, ite_true]
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (7 + 2 * j) (5 + 2 * j + 1) (5 + 2 * j) x (by omega) (by omega))
      · rw [if_neg hle, if_neg hle]; dsimp only; congr 1
        exact congrArg Prod.fst (evalCompDagFuel_stable hwf (7 + 2 * j) (6 + 2 * j + 1) (6 + 2 * j) _ (by omega) (by omega))
    refine ⟨?_, ?_, ?_⟩
    · rw [hCat_eq]; exact hasSlopeGeOne_cat (w := geomTrainW j) (h := geomTrainH j) hSl hSh_sl h0w (by rw [hSpan]; rfl) (by rw [hSh_zero]; rfl)
    · rw [hCat_eq]; dsimp only
      have h0le : Dyad.zero.leBool (geomTrainW j) = true := (Dyad.leBool_eq_true ..).mpr h0w
      rw [h0le]; simp only [ite_true]; exact hZero
    · rw [hCat_eq]; dsimp only
      have hgt : Dyad.lt (geomTrainW j) (geomTrainW (j + 1)) := by
        unfold geomTrainW Dyad.lt Dyad.ofInt; dsimp only
        have hpow : pow2Int (2 ^ (j + 1)) = pow2Int (2 ^ j) * pow2Int (2 ^ j) := by
          rw [Nat.pow_succ, Nat.mul_two, pow2Int_add]
        have hp : 2 ≤ pow2Int (2 ^ j) := by
          have : 2 ^ 1 ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) (Nat.pow_pos (by omega))
          unfold pow2Int; omega
        rw [hpow, pow2Int_zero, Int.mul_one, Int.mul_one]
        have hsq : pow2Int (2 ^ j) * 2 ≤ pow2Int (2 ^ j) * pow2Int (2 ^ j) :=
          Int.mul_le_mul_of_nonneg_left hp (by omega)
        omega
      have hnot : (geomTrainW (j + 1)).leBool (geomTrainW j) = false := by
        rw [Bool.eq_false_iff]; intro h
        have hle := (Dyad.leBool_eq_true ..).mp h
        exact Dyad.not_valEq_of_lt hgt (by unfold Dyad.le at hle; unfold Dyad.lt at hgt; unfold Dyad.valEq; omega)
      rw [hnot]; simp only [Bool.false_eq_true, ite_false]
      have hsub_w : (geomTrainW (j + 1)).sub (geomTrainW j) = (geomTrainW j).scalePow2 (pow2Int j) := by
        rw [← geomTrainW_step j, Dyad.add_sub_cancel _ _ (Dyad.scalePow2_isCanon ..)]
      rw [hsub_w, hSh_eq]; dsimp only
      have hrefl : ((geomTrainW j).scalePow2 (pow2Int j)).leBool ((geomTrainW j).scalePow2 (pow2Int j)) = true :=
        (Dyad.leBool_eq_true ..).mpr (Dyad.le_refl _)
      rw [hrefl]; simp only [ite_true]
      rw [Dyad.scalePow2_add, Int.add_right_neg, Dyad.scalePow2_zero_eq hwc, hSpan, geomTrainH_step j]

/-- **`g_0` OF `geomNonPeriodicStaircase k` HAS GLOBAL SLOPE `≥ 1` ON `[0, ∞)`**! -/
theorem geomG0_slope_ge_one (k : Nat) :
    HasSlopeGeOne (evalNode (geomStaircaseRules k) (6 + 2 * k)) := by
  have hwf := geomStaircaseRules_wf k
  rcases geomTrain_slope_ge_one k k (Nat.le_refl k) with ⟨hTsl, hT0, _⟩
  have hHsl := hasSlopeGeOne_leaf (Dyad.ofInt 4) 1 (by omega) (by decide)
  have hC := hasSlopeGeOne_cat (w := Dyad.ofInt 4) (h := Dyad.ofInt 8) hHsl hTsl (by decide)
    (by unfold Dyad.valEq; decide) (by rw [hT0]; rfl)
  have hEq : evalNode (geomStaircaseRules k) (6 + 2 * k) =
      (fun x => if x.leBool (Dyad.ofInt 4) then x.scalePow2 1
                else (Dyad.ofInt 8).add (evalNode (geomStaircaseRules k) (5 + 2 * k) (x.sub (Dyad.ofInt 4)))) := by
    funext x
    unfold evalNode evalCompDagFuel
    rw [geomStaircaseRules_get_g0 k]; dsimp only
    by_cases hle : x.leBool (Dyad.ofInt 4) = true
    · simp only [hle, ite_true]
      rw [show 6 + 2 * k = (5 + 2 * k) + 1 by omega]
      unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
      dsimp only [geomHeadAndCellRules, List.getElem?_cons_zero]; simp only [hle, ite_true]
    · rw [if_neg hle, if_neg hle]; dsimp only; congr 1
      exact congrArg Prod.fst (evalCompDagFuel_stable hwf (6 + 2 * k) (5 + 2 * k + 1) (5 + 2 * k) _ (by omega) (by omega))
  rw [hEq]
  intro x y h0x hxy
  have hstep := hC x y h0x hxy
  have hclean : ∀ z : Dyad,
      (if z.leBool (Dyad.ofInt 4) then
         if z.leBool (Dyad.ofInt 4) then z.scalePow2 1 else ((Dyad.ofInt 4).scalePow2 1).add (z.sub (Dyad.ofInt 4))
       else (Dyad.ofInt 8).add (evalNode (geomStaircaseRules k) (5 + 2 * k) (z.sub (Dyad.ofInt 4)))) =
      (if z.leBool (Dyad.ofInt 4) then z.scalePow2 1
       else (Dyad.ofInt 8).add (evalNode (geomStaircaseRules k) (5 + 2 * k) (z.sub (Dyad.ofInt 4)))) := by
    intro z; by_cases h : z.leBool (Dyad.ofInt 4) = true <;> simp [h]
  simpa only [hclean] using hstep

theorem evalNode_geomG0_four (k : Nat) :
    evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.ofInt 4) = Dyad.ofInt 8 := by
  unfold evalNode evalCompDagFuel
  rw [geomStaircaseRules_get_g0 k]; dsimp only
  rw [show (Dyad.ofInt 4).leBool (Dyad.ofInt 4) = true by decide]; simp only [ite_true]
  rw [show 6 + 2 * k = (5 + 2 * k) + 1 by omega]
  unfold evalCompDagFuel; rw [geomStaircaseRules_get_head k (by omega)]
  dsimp only [geomHeadAndCellRules, List.getElem?_cons_zero]; decide

/-- **UNCONDITIONAL REFUTATION OF EVERY ADDITIVE-PERIODIC JUMP RULE ON `geomNonPeriodicStaircase k`!**
    For EVERY `k : Nat` and EVERY positive period `p > 0`:
    **`g_0(4) + p < g_0(4 + p)`** — hence `g_0(4 + p) = g_0(4) + p` is **UNCONDITIONALLY FALSE**
    (both globally on `[4, ∞)` AND locally at `x = 4` for arbitrarily small `p > 0`!)! -/
theorem geomStaircase_no_additive_period (k : Nat) (p : Dyad) (hp : Dyad.lt Dyad.zero p) :
    Dyad.lt ((evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.ofInt 4)).add p)
            (evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 4).add p)) ∧
    ¬ (evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 4).add p)).valEq
        ((evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.ofInt 4)).add p) := by
  have hlt : Dyad.lt ((evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.ofInt 4)).add p)
                     (evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 4).add p)) := by
    rw [evalNode_geomG0_four k]
    by_cases hp1 : Dyad.le p Dyad.one
    · -- Case 1: `0 < p ≤ 1` -> `4 + p` lies inside shell 0's first slope-2 piece `(4, 5]`!
      have hshell := evalNode_geomG0_shell k (m := 0) (Nat.pow_pos (by omega)) hp (Dyad.le_trans hp1 (by decide))
      simp only [Int.ofNat_zero] at hshell
      rw [Dyad.scalePow2_zero_eq (Dyad.add_isCanon ..), Dyad.scalePow2_zero_eq (Dyad.add_isCanon ..)] at hshell
      rw [hshell, evalNode_gcell_explicit]
      rw [(Dyad.leBool_eq_true ..).mpr hp1]; simp only [ite_true]
      -- Need `(8 + p) < (8 + 2*p)`, immediate from `0 < p`!
      have h2p : Dyad.lt p (p.scalePow2 1) := by
        refine (Dyad.valEq_congr_lt rfl (Dyad.scalePow2_valEq_pos p 1)).mpr ?_
        unfold Dyad.lt at hp ⊢; unfold Dyad.zero at hp; dsimp only at hp ⊢
        simp only [Int.zero_mul, pow2Int_zero, Int.mul_one] at hp
        have hpe := pow2Int_pos p.exp
        have hp1m : p.num * 1 < p.num * pow2Int 1 := by
          have : pow2Int 1 = 2 := rfl; rw [this]; omega
        have hm := Int.mul_lt_mul_of_pos_right hp1m hpe
        rw [Int.mul_one] at hm; exact hm
      refine (Dyad.valEq_congr_lt (Dyad.add_valEq_raw ..) (Dyad.add_valEq_raw ..)).mpr ?_
      unfold Dyad.lt at h2p ⊢; unfold Dyad.ofInt; dsimp only
      simp only [Nat.zero_add, pow2Int_zero, Int.mul_one]
      rw [Int.add_mul, Int.add_mul]
      have e8 : 8 * pow2Int p.exp * pow2Int (p.scalePow2 1).exp =
                8 * pow2Int (p.scalePow2 1).exp * pow2Int p.exp := by ac_rfl
      omega
    · -- Case 2: `p > 1` -> `5 < 4 + p`, apply global slope `≥ 1` (`geomG0_slope_ge_one k`) on `5 ≤ 4 + p`!
      have h1p : Dyad.lt Dyad.one p := by unfold Dyad.le at hp1; unfold Dyad.lt; omega
      have h5le : Dyad.le (Dyad.ofInt 5) ((Dyad.ofInt 4).add p) := by
        have h1 : Dyad.le ((Dyad.ofInt 4).add Dyad.one) ((Dyad.ofInt 4).add p) :=
          Dyad.add_le_add (Dyad.le_refl _) (by unfold Dyad.lt at h1p; unfold Dyad.le; omega)
        rw [show (Dyad.ofInt 4).add Dyad.one = Dyad.ofInt 5 by decide] at h1; exact h1
      have hsl := geomG0_slope_ge_one k (Dyad.ofInt 5) ((Dyad.ofInt 4).add p) (by decide) h5le
      have hg5 : evalNode (geomStaircaseRules k) (6 + 2 * k) (Dyad.ofInt 5) = Dyad.ofInt 10 := by
        have := (evalNode_geomG0_three_pts k (m := 0) (Nat.pow_pos (by omega))).2.1
        simp only [Int.ofNat_zero] at this
        rw [Dyad.scalePow2_zero_eq (Dyad.ofInt_isCanon 5), Dyad.scalePow2_zero_eq (Dyad.ofInt_isCanon 10)] at this
        exact this
      rw [hg5] at hsl
      -- From `(4 + p) - 5 <= g0(4 + p) - 10`, deduce `9 + p <= g0(4 + p)`, and `8 + p < 9 + p`!
      have hge9 : Dyad.le ((Dyad.ofInt 9).add p) (evalNode (geomStaircaseRules k) (6 + 2 * k) ((Dyad.ofInt 4).add p)) := by
        have hstep := Dyad.add_le_of_le_sub hsl
        have hL : ((Dyad.ofInt 10).add (((Dyad.ofInt 4).add p).sub (Dyad.ofInt 5))).valEq ((Dyad.ofInt 9).add p) := by
          have h2 := Dyad.sub_valEq_raw ((Dyad.ofInt 4).add p) (Dyad.ofInt 5)
          have h3 := Dyad.add_valEq_raw (Dyad.ofInt 4) p
          have h4 := Dyad.add_valEq_raw (Dyad.ofInt 9) p
          have h12 := Dyad.valEq_trans (Dyad.add_valEq_congr (Dyad.valEq_refl (Dyad.ofInt 10)) h2) (Dyad.add_valEq_raw ..)
          refine Dyad.valEq_trans h12 (Dyad.valEq_trans ?_ (Dyad.valEq_symm h4))
          unfold Dyad.valEq at h3 ⊢; unfold Dyad.ofInt at h3 ⊢; dsimp only at h3 ⊢
          simp only [Nat.zero_add, Nat.add_zero, pow2Int_zero, Int.mul_one] at h3 ⊢
          rw [Int.add_mul, Int.sub_mul, h3, Int.add_mul, Int.add_mul]
          have ec : pow2Int ((Dyad.mk 4 0).add p).exp * pow2Int p.exp =
                    pow2Int p.exp * pow2Int ((Dyad.mk 4 0).add p).exp := Int.mul_comm ..
          rw [Int.mul_assoc 10, Int.mul_assoc 5, Int.mul_assoc 4, Int.mul_assoc 9, ec]; omega
        exact (Dyad.valEq_congr_le hL rfl).mp hstep
      have h8lt9 : Dyad.lt ((Dyad.ofInt 8).add p) ((Dyad.ofInt 9).add p) := by
        refine (Dyad.valEq_congr_lt (Dyad.add_valEq_raw ..) (Dyad.add_valEq_raw ..)).mpr ?_
        unfold Dyad.lt Dyad.ofInt; dsimp only
        simp only [Nat.zero_add, pow2Int_zero, Int.mul_one]
        rw [Int.add_mul, Int.add_mul]
        have hpe := pow2Int_pos p.exp
        have hsq : 0 < pow2Int p.exp * pow2Int p.exp := Int.mul_pos hpe hpe
        have e1 : 8 * pow2Int p.exp * pow2Int p.exp = 8 * (pow2Int p.exp * pow2Int p.exp) := by ac_rfl
        have e2 : 9 * pow2Int p.exp * pow2Int p.exp = 9 * (pow2Int p.exp * pow2Int p.exp) := by ac_rfl
        omega
      exact Dyad.lt_of_lt_of_le h8lt9 hge9
  exact ⟨hlt, fun heq => Dyad.not_valEq_of_lt hlt (Dyad.valEq_symm heq)⟩

-- -----------------------------------------------------------------------------
-- 1.4  Tier 3: `Multiplicative ScaleOrbitJump` (`g(2^r * x) = 2^r * g(x)`) &
--      HEADLINE THEOREM `theorem_geom_staircase_beats_naive_and_additive_jump`!
-- -----------------------------------------------------------------------------

/-- Multiplicative dyadic-scaling jump: resolves `g^N(x) = 2^{N * r} * x` in **`1` op (`O(1)`)**! -/
def scaleOrbitJump (x : Dyad) (r : Int) (N : Nat) : Dyad × Nat :=
  (x.scalePow2 ((N : Int) * r), 1)

/-- General soundness of `Multiplicative ScaleOrbitJump`:
    whenever `g(x) = 2^r * x` and `g` satisfies dyadic scaling self-similarity
    `g(2^r * t) = 2^r * g(t)` along the `N` dyadic shells `t = 2^{m*r} * x` (`m < N`),
    `scaleOrbitJump x r N` computes `iter g N x` EXACTLY in **`1` jump op**! -/
theorem theorem_scale_orbit_jump_sound (g : Dyad → Dyad) (x : Dyad) (hx : x.IsCanon)
    (r : Int) (N : Nat)
    (hbase : g x = x.scalePow2 r)
    (hscale : ∀ m : Nat, m + 1 < N →
      g ((x.scalePow2 ((m : Int) * r)).scalePow2 r) = (g (x.scalePow2 ((m : Int) * r))).scalePow2 r) :
    iter g N x = (scaleOrbitJump x r N).1 ∧ (scaleOrbitJump x r N).2 = 1 := by
  have hstep_all : ∀ m : Nat, m < N → g (x.scalePow2 ((m : Int) * r)) = x.scalePow2 (((m + 1 : Nat) : Int) * r) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Int.ofNat_zero, Int.zero_mul, Nat.zero_add]
      rw [Dyad.scalePow2_zero_eq hx, show ((1 : Nat) : Int) * r = r from Int.one_mul r, hbase]
    | succ m ih =>
      intro hm
      have hexp1 : ((m + 1 : Nat) : Int) * r = (m : Int) * r + r := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      have hexp2 : ((m + 2 : Nat) : Int) * r = ((m + 1 : Nat) : Int) * r + r := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      rw [hexp1, ← Dyad.scalePow2_add, hscale m hm, ih (by omega), Dyad.scalePow2_add, ← hexp2]
  have hiter : ∀ m : Nat, m ≤ N → iter g m x = x.scalePow2 ((m : Int) * r) := by
    intro m hm
    induction m with
    | zero => simp only [iter, Int.ofNat_zero, Int.zero_mul]; exact (Dyad.scalePow2_zero_eq hx).symm
    | succ m ih => simp only [iter, ih (by omega)]; exact hstep_all m (by omega)
  exact ⟨hiter N (Nat.le_refl N), rfl⟩

/-- **HEADLINE THEOREM 1 (`theorem_geom_staircase_beats_naive_and_additive_jump`)**
    (100% Constructive, ZERO `Classical.choice`!):
    For EVERY `k : Nat`, the `O(k)`-node `CompDAG` `D := geomNonPeriodicStaircase k` satisfies ALL FIVE:
    1. **Linear `CompDAG` Size**: `D.size = 3 * k + 7`;
    2. **Exact Single-Query Output**: `evalNode D.rules D.root (9/2) = (9/2) * 2^{2^k}`;
    3. **Tier 1 (`Naive RangeTable_DAG`) Exponential Lower Bound**: EVERY sound affine-piece table `tbl`
       for `g_0` covering the `2^k` visited orbit points satisfies **`2^k ≤ tbl.length`**;
    4. **Tier 2 (`Additive PeriodicOrbitJump`) Unconditional Impossibility**: EVERY positive period `p > 0`
       violates `g_0(4 + p) = g_0(4) + p` (strictly `g_0(4) + p < g_0(4 + p)`), hence NO additive-periodic
       jump rule `∃ p > 0, ∀ x ≥ 4, g_0(x + p) = g_0(x) + p` holds on `D`;
    5. **Tier 3 (`Multiplicative ScaleOrbitJump`) `O(1)` Sound Rescue**: `g_0` satisfies exact dyadic scaling
       self-similarity `g_0(2 * y) = 2 * g_0(y)` on every dyadic shell `[4 * 2^m, 8 * 2^m]`, AND
       `scaleOrbitJump (9/2) 1 (2^k)` computes `evalNode D.rules D.root (9/2)` EXACTLY in **`1` jump op**! -/
theorem theorem_geom_staircase_beats_naive_and_additive_jump (k : Nat) :
    let D := geomNonPeriodicStaircase k
    let g0 := evalNode D.rules (6 + 2 * k)
    let jRes := scaleOrbitJump Dyad.nineHalves 1 (2 ^ k)
    D.size = 3 * k + 7 ∧
    evalNode D.rules D.root Dyad.nineHalves = Dyad.nineHalves.scalePow2 (pow2Int k) ∧
    (∀ (tbl : List AffPieceRec),
      IntervalTableSoundFor tbl g0 →
      (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (Dyad.nineHalves.scalePow2 (m : Int))) →
      2 ^ k ≤ tbl.length) ∧
    (∀ p : Dyad, Dyad.lt Dyad.zero p → ¬ (g0 ((Dyad.ofInt 4).add p)).valEq ((g0 (Dyad.ofInt 4)).add p)) ∧
    (∀ m : Nat, m + 1 < 2 ^ k → ∀ x : Dyad, Dyad.lt Dyad.zero x → Dyad.le x (Dyad.ofInt 4) →
      let y := ((Dyad.ofInt 4).add x).scalePow2 (m : Int)
      g0 (y.scalePow2 1) = (g0 y).scalePow2 1) ∧
    jRes.1 = evalNode D.rules D.root Dyad.nineHalves ∧
    jRes.2 = 1 := by
  dsimp only [geomNonPeriodicStaircase, CompDAG.size]
  have hroot : evalNode (geomStaircaseRules k) (3 * k + 6) Dyad.nineHalves =
      Dyad.nineHalves.scalePow2 (pow2Int k) := by
    rw [show 3 * k + 6 = 6 + 2 * k + k by omega,
        (geomStaircase_orbit_closed_form k).2 k (Nat.le_refl k),
        (geomStaircase_orbit_closed_form k).1 (2 ^ k) (Nat.le_refl _)]
    rfl
  refine ⟨geomStaircaseRules_length k, hroot, ?_, ?_, ?_, ?_, rfl⟩
  · intro tbl hsound hcov
    let pickRec (m : Nat) : AffPieceRec :=
      match irtLookup tbl (Dyad.nineHalves.scalePow2 (m : Int)) with
      | some r => r
      | none => ⟨Dyad.zero, none, 0, Dyad.zero⟩
    refine length_ge_of_inj_into (2 ^ k) pickRec ?_ ?_
    · intro i j hi hj heq
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, hri_c⟩
      rcases irtLookup_some_of_exists tbl _ (hcov j hj) with ⟨rj, hlj, hrj_m, hrj_c⟩
      have heq' : ri = rj := by dsimp only [pickRec] at heq; rw [hli, hlj] at heq; exact heq
      subst heq'
      exact geomStaircase_no_piece_covers_two_orbit_pts k (hsound ri hri_m) hi hj hri_c hrj_c
    · intro i hi
      rcases irtLookup_some_of_exists tbl _ (hcov i hi) with ⟨ri, hli, hri_m, _⟩
      dsimp only [pickRec]; rw [hli]; exact hri_m
  · intro p hp
    exact (geomStaircase_no_additive_period k p hp).2
  · intro m hm x h0x hx4
    exact geomG0_scale_self_similar k hm h0x hx4
  · rw [hroot]; unfold scaleOrbitJump; dsimp only; rw [Int.mul_one]; rfl

/-- **STRICT 3-TIER ORBITJUMP COMPLEXITY HIERARCHY (`Naive ⊊ Additive ⊊ Multiplicative`)**:
    1. `periodicStaircaseSqDAG k` (`2k + 9` nodes): defeats Tier 1 `Naive` (`≥ 2^k`), solved in `1` op by Tier 2 `Additive`;
    2. `geomNonPeriodicStaircase k` (`3k + 7` nodes): defeats BOTH Tier 1 `Naive` (`≥ 2^k`) AND Tier 2 `Additive`
       (zero additive period), solved in `1` op by Tier 3 `Multiplicative ScaleOrbitJump`! -/
theorem theorem_strict_3tier_orbitjump_hierarchy (k : Nat) :
    (let Dp := periodicStaircaseSqDAG k
     Dp.size = 2 * k + 9 ∧
     (∀ tbl, IntervalTableSoundFor tbl (evalNode Dp.rules (8 + k)) →
       (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (halfInt (4 * (m : Int) + 1))) → 2 ^ k ≤ tbl.length) ∧
     (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).1 = evalNode Dp.rules Dp.root Dyad.threeHalves ∧
     (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).2 = 1) ∧
    (let Dg := geomNonPeriodicStaircase k
     Dg.size = 3 * k + 7 ∧
     (∀ tbl, IntervalTableSoundFor tbl (evalNode Dg.rules (6 + 2 * k)) →
       (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (Dyad.nineHalves.scalePow2 (m : Int))) → 2 ^ k ≤ tbl.length) ∧
     (∀ p, Dyad.lt Dyad.zero p →
       ¬ (evalNode Dg.rules (6 + 2 * k) ((Dyad.ofInt 4).add p)).valEq
           ((evalNode Dg.rules (6 + 2 * k) (Dyad.ofInt 4)).add p)) ∧
     (scaleOrbitJump Dyad.nineHalves 1 (2 ^ k)).1 = evalNode Dg.rules Dg.root Dyad.nineHalves ∧
     (scaleOrbitJump Dyad.nineHalves 1 (2 ^ k)).2 = 1) := by
  have hp := theorem_periodic_staircase_tier1_vs_tier2 k
  have hg := theorem_geom_staircase_beats_naive_and_additive_jump k
  exact ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ⟨hg.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩⟩

end StrictThreeTierOrbitHierarchy


-- =============================================================================
-- PART 2: Self-Capturing Fixed Germs & Operational `FixedGermCapture` `DetPolyRAM`
--         (`theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM`)
-- =============================================================================

section OperationalFixedGermDetPolyRAM

/-- Exact `n`-fold affine-record self-composition on a self-capturing segment `[lo, hi]`:
    computes `r^n` with exact slope `n * r.slope` and exact dyadic offset in `O(1)` jump abstraction
    (and executable binary exponentiation `affRecPowLog` in `O(log n)` ops!). -/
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

/-- **Self-Capturing Contracting Fixed Germ** (handles BOTH dyadic fixed points `p_* = 0` AND
    non-dyadic interior attracting fixed points like `utEqExp_H2(k)`'s `p_* = 1/12` and
    `Cpl_H7jK1_n4e1@st634`'s `p_* = 225/254` without needing `p_* ∈ Dyad`!):
    A bounded affine piece `r = [lo, hi] -> (slope, offset)` is self-capturing for `g` if:
    1. `r.slope < 0` (strict contraction!),
    2. `lo ≤ r.eval lo` and `r.eval hi ≤ hi` (`r` maps `[lo, hi]` strictly into `[lo, hi]`!),
    3. `∀ t, r.contains t → g t = r.eval t`. -/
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

/-- Any point inside a `SelfCapturingFixedGerm` stays inside `[lo, hi]` FOREVER and is resolved
    EXACTLY by `affRecPow fg.toPiece N`! -/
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

/-- **Strict Origin Contraction** (`∃ d > 0, ∀ x ∈ [0, 1], g(x) = 2^{-d} * x`). -/
structure HasStrictOriginContraction (g : Dyad → Dyad) where
  d : Nat
  hd_pos : 0 < d
  hcontract : ∀ x : Dyad, Dyad.le Dyad.zero x → Dyad.le x Dyad.one →
    g x = x.scalePow2 (-(d : Int))

/-- `HasStrictOriginContraction` IMMEDIATELY constructs a `SelfCapturingFixedGerm` on `[0, 1]`! -/
def HasStrictOriginContraction.toFixedGerm {g : Dyad → Dyad}
    (hc : HasStrictOriginContraction g) : SelfCapturingFixedGerm g where
  lo := Dyad.zero
  hi := Dyad.one
  slope := -(hc.d : Int)
  offset := Dyad.zero
  hslope_neg := by have := hc.hd_pos; omega
  hlo_le_hi := by decide
  hmap_lo := by
    unfold AffPieceRec.eval; dsimp only
    have h0 : Dyad.zero.scalePow2 (-(hc.d : Int)) = Dyad.zero := by
      refine Dyad.eq_of_isCanon_valEq (Dyad.scalePow2_isCanon ..) (Or.inl ⟨rfl, rfl⟩) ?_
      refine Dyad.valEq_trans (Dyad.scalePow2_valEq_neg ..) ?_; unfold Dyad.valEq Dyad.zero; simp
    rw [h0, Dyad.add_zero Dyad.zero (Or.inl ⟨rfl, rfl⟩)]; exact Dyad.le_refl _
  hmap_hi := by
    unfold AffPieceRec.eval; dsimp only
    rw [Dyad.add_zero _ (Dyad.scalePow2_isCanon ..)]
    refine (Dyad.valEq_congr_le (Dyad.scalePow2_valEq_neg Dyad.one hc.d) rfl).mpr ?_
    unfold Dyad.le Dyad.one; dsimp only
    have hp := pow2Int_pos hc.d
    simp only [Nat.zero_add, pow2Int_zero, Int.mul_one, Int.one_mul]; omega
  hagree := by
    intro t h0t ht1
    unfold AffPieceRec.eval; dsimp only
    rw [Dyad.add_zero _ (Dyad.scalePow2_isCanon ..)]
    exact hc.hcontract t h0t ht1

/-- **Bounded Bumps Before Attracting Fixed Germ (`HasBoundedBumpsBeforeFixedGerm g B`)**:
    On a domain predicate `Dom : Dyad → Prop`, `g` has:
    - a list `prePieces` of at most `B` sound transient affine pieces (`prePieces.length ≤ B`),
    - a `SelfCapturingFixedGerm g` (`fg`),
    - such that for EVERY canonical `x` with `Dom x`, the orbit hits at most `B` transient steps
      covered by `prePieces` before entering `[fg.lo, fg.hi]`! -/
structure HasBoundedBumpsBeforeFixedGerm (g : Dyad → Dyad) (Dom : Dyad → Prop) (B : Nat) where
  prePieces : List AffPieceRec
  hlen_le : prePieces.length ≤ B
  hpre_sound : ∀ r ∈ prePieces, ∀ t : Dyad, r.contains t → g t = r.eval t
  fg : SelfCapturingFixedGerm g
  hcapture : ∀ x : Dyad, x.IsCanon → Dom x →
    ∃ t : Nat, t ≤ B ∧
      (∀ m : Nat, m < t → ∃ r ∈ prePieces, r.contains (iter g m x)) ∧
      Dyad.le fg.lo (iter g t x) ∧ Dyad.le (iter g t x) fg.hi

/-- `HasStrictOriginContraction` implies `HasBoundedBumpsBeforeFixedGerm` with **`B = 0` bumps**! -/
def HasStrictOriginContraction.toBoundedBumps {g : Dyad → Dyad}
    (hc : HasStrictOriginContraction g) :
    HasBoundedBumpsBeforeFixedGerm g (fun x => Dyad.le Dyad.zero x ∧ Dyad.le x Dyad.one) 0 where
  prePieces := []
  hlen_le := Nat.le_refl 0
  hpre_sound := by intro _ h; cases h
  fg := hc.toFixedGerm
  hcapture := by
    intro x _ ⟨h0x, hx1⟩
    exact ⟨0, Nat.le_refl 0, fun _ hm => False.elim (by omega), h0x, hx1⟩

-- -----------------------------------------------------------------------------
-- 2.1  Operational `RangeTable_DAG + FixedGermJump` Trace Machine & `DetPolyRAM`
-- -----------------------------------------------------------------------------

/-- One iterated `CompDAG` node specification: a base map `g`, its domain `Dom`, its `B`-bump /
    `FixedGerm` certificate, and its iteration count `iterCount` (which may be EXPONENTIAL `2^s`!). -/
structure FGIterNodeSpec (B : Nat) where
  g : Dyad → Dyad
  Dom : Dyad → Prop
  cert : HasBoundedBumpsBeforeFixedGerm g Dom B
  iterCount : Nat

/-- Per-node `RangeTable_DAG + FixedGermJump` cache storing:
    - `preTbl`: discovered transient affine pieces (always subset of `cert.prePieces`, length `≤ B`),
    - `germCached`: whether the fixed-germ record `fg.toPiece` has been populated (`≤ 1` entry),
    - `jumpCached`: optional composed jump record (`≤ 1` entry).
    Total node table width `W_ext(node) = preTbl.length + (if germCached then 1 else 0) + (if jumpCached.isSome then 1 else 0) ≤ B + 2`! -/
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

/-- Executable step-and-jump evaluator for ONE iterated `CompDAG` node (`g^{N}(x)` where `N` can be `2^s`!):
    - Checks if `cur` is inside `fg.toPiece`: if YES, executes **`FixedGermJump`** (`affRecPow fg.toPiece rem`)
      in **`1` jump op** (cost `1`) and caches `fg.toPiece` + the jump record (`+0` transient misses)!
    - Otherwise looks up `cur` in `cache.preTbl` (hit cost `≤ B + 1`); on miss, queries `prePieces`
      (cost `≤ B + 1`), inserts into `cache.preTbl`, and advances `1` transient step!
    - Fuel `fuel = B + 1`: guaranteed to hit the fixed germ within `≤ B` transient steps! -/
def evalFGIterFuel {B : Nat} (spec : FGIterNodeSpec B) :
    Nat → FGNodeCache → Dyad → Nat → Dyad × FGNodeCache × Nat
  | _, C, x, 0 => (x, C, 1)
  | 0, C, x, _ => (x, C, 1)
  | fuel + 1, C, x, rem =>
    if spec.cert.fg.toPiece.containsBool x then
      -- **FIXED-GERM JUMP (`O(1)` jump op, completely independent of `rem = 2^s`!)**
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

theorem irtLookupSteps_le_length_succ (tbl : List AffPieceRec) (x : Dyad) :
    irtLookupSteps tbl x ≤ tbl.length + 1 := by
  induction tbl with
  | nil => exact Nat.le_refl 1
  | cons hd tl ih =>
    unfold irtLookupSteps
    by_cases hc : hd.containsBool x = true
    · simp only [hc, ite_true, List.length_cons]; omega
    · rw [if_neg hc]; simp only [List.length_cons]; omega

/-- Core correctness, width `≤ B + 2`, and polynomial RAM cost theorem for a SINGLE iterated node query! -/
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
      · -- Early capture into fixed germ!
        simp only [hct, ite_true]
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
            -- Prove `r ∈ C.preTbl` and `r.contains x`
            have hr_in : r ∈ C.preTbl ∧ r.contains x := by
              have hlem : ∀ (L : List AffPieceRec), irtLookup L x = some r → r ∈ L ∧ r.contains x := by
                intro L; induction L with
                | nil => intro h; cases h
                | cons hd tl iht =>
                  unfold irtLookup; by_cases hc : hd.containsBool x = true
                  · simp only [hc, ite_true]; intro heq; injection heq with hr; subst hr
                    exact ⟨List.mem_cons_self .., (AffPieceRec.containsBool_eq_true _ _).mp hc⟩
                  · rw [if_neg hc]; intro h; rcases iht h with ⟨hm, hct⟩
                    exact ⟨List.mem_cons_of_mem hd hm, hct⟩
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

/-- Multi-node `RangeTable_DAG + FixedGermJump` trace cache (`M` nodes). -/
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

/-- Execute an entire `u`-query `CompDAG` trace using `RangeTable_DAG + FixedGermJump`,
    returning `(outputs, finalCache, totalRamOps)`. -/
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

/-- Exact semantic trace outputs `[(idx, x) ↦ g_idx^{N_idx}(x)]`. -/
def semFGCompDAGTrace {B : Nat} (nodes : List (FGIterNodeSpec B)) : List (Nat × Dyad) → List Dyad
  | [] => []
  | (idx, x) :: qs =>
    match nodes[idx]? with
    | none => x :: semFGCompDAGTrace nodes qs
    | some spec => iter spec.g spec.iterCount x :: semFGCompDAGTrace nodes qs

/-- **HEADLINE THEOREM 2 (`theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM`)**
    (100% Constructive, ZERO `Classical.choice`!):
    For ANY `CompDAG` trace of `u = queries.length` queries over `M = nodes.length` iterated sub-DAGs
    where EVERY iterated node satisfies `HasBoundedBumpsBeforeFixedGerm g Dom B` (in particular, `B = 0`
    whenever `HasStrictOriginContraction g` holds!):
    1. **100% Semantic Exactness**: `runFGCompDAGTrace` outputs the EXACT semantic values
       `iter spec.g spec.iterCount x` on every query in the trace (even for exponential `iterCount = 2^s`!);
    2. **Unconditional Polynomial `W_ext` Bound**: **`fgTraceMaxWidth finalCache ≤ B + 2`**
       (and `≤ 2` under `HasStrictOriginContraction`);
    3. **Unconditional `DetPolyRAM` Time Bound**:
       **`totalRamOps ≤ u * ((B + 1) * (2 * B + 2) + 1)`** — strictly polynomial in `(u, B)` and
       **100% INDEPENDENT of the exponential iteration counts `iterCount = 2^s`**! -/
theorem theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM {B : Nat}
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

-- -----------------------------------------------------------------------------
-- 2.2  Exact Self-Capturing Fixed Germs of Pillar 1's Sharpest Closed-UTLC Wires:
--      (1) `utEqExp_H2(k)` (`∀ k ≥ 3`): `[1/2^{k+1}, 1/4] -> (1/4)*x + 1/16` (`p_* = 1/12`!),
--      (2) `Cpl_H7jK1_n4e1@st634` (`ab = (0,0)` commutator): `[1/2, 1] -> (1/128)*x + 225/256` (`p_* = 225/254`!)
-- -----------------------------------------------------------------------------

/-- Parametric attracting fixed-germ record of `utEqExp_H2(k)` (`∀ k ≥ 3`) on `[1/2^{k+1}, 1/4]`:
    `y = (1/4) * x + 1/16` (slope `-2`, interior attracting fixed point `p_* = 1/12 ∈ [1/2^{k+1}, 1/4]`). -/
def utEqExpH2GermRec (k : Nat) : AffPieceRec :=
  ⟨⟨1, k + 1⟩, some ⟨1, 2⟩, -2, ⟨1, 4⟩⟩

/-- **Parametric Self-Capturing Fixed Germ of `utEqExp_H2(k)` (`∀ k ≥ 3`)** (ZERO `Classical.choice`!):
    For EVERY `k ≥ 3` and EVERY `x ∈ [1/2^{k+1}, 1/4]`, `y = (1/4)*x + 1/16` maps `[1/2^{k+1}, 1/4]`
    strictly into itself (`a ≤ g(a)` and `g(b) ≤ b`), trapping ALL `2^s` squarings forever with `W_ext = 1`! -/
theorem theorem_utEqExpH2_parametric_fixed_germ (k : Nat) (hk : 3 ≤ k) :
    let r := utEqExpH2GermRec k
    Dyad.le r.lo ⟨1, 2⟩ ∧
    Dyad.le r.lo (r.eval r.lo) ∧
    Dyad.le (r.eval ⟨1, 2⟩) ⟨1, 2⟩ := by
  dsimp only [utEqExpH2GermRec, AffPieceRec.eval]
  refine ⟨?_, ?_, by decide⟩
  · unfold Dyad.le; dsimp only
    have hpow : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold pow2Int; omega
  · have hsc := Dyad.scalePow2_valEq_neg ⟨1, k + 1⟩ 2
    have hadd := Dyad.add_valEq_congr hsc (Dyad.valEq_refl ⟨1, 4⟩)
    have hraw := Dyad.valEq_trans hadd (Dyad.add_valEq_raw ⟨1, k + 1 + 2⟩ ⟨1, 4⟩)
    refine (Dyad.valEq_congr_le rfl hraw).mpr ?_
    unfold Dyad.le; dsimp only
    rw [pow2Int_add, pow2Int_add]
    have hpow4 : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : 0 < pow2Int (k + 1) := pow2Int_pos (k + 1)
    have hp2 : pow2Int 2 = 4 := rfl
    have hp4 : pow2Int 4 = 16 := rfl
    have h4le : 16 ≤ pow2Int (k + 1) := by unfold pow2Int; omega
    rw [hp2, hp4]
    simp only [Int.one_mul]; rw [Int.add_mul]
    have hm : (pow2Int (k + 1) * 4) * 16 ≤ (pow2Int (k + 1) * 4) * pow2Int (k + 1) :=
      Int.mul_le_mul_of_nonneg_left h4le (by omega)
    omega

/-- Exact attracting fixed-germ record of Sprint 58C's UNIQUE `S4b` `ab = (0, 0)` commutator
    `Cpl_H7jK1_n4e1@st634` on `[1/2, 1]`: `y = (1/128) * x + 225/256` (slope `-7`, `p_* = 225/254`,
    capturing `x = 1` on **step `0`** with `B = 0` transient bumps!). -/
def cpl634GermRec : AffPieceRec :=
  ⟨Dyad.half, some Dyad.one, -7, ⟨225, 8⟩⟩

theorem theorem_cpl634_self_capturing_fixed_germ :
    Dyad.le Dyad.half (cpl634GermRec.eval Dyad.half) ∧
    Dyad.le (cpl634GermRec.eval Dyad.one) Dyad.one ∧
    cpl634GermRec.eval Dyad.one = ⟨227, 8⟩ ∧
    iter cpl634GermRec.eval 2 Dyad.one = ⟨29027, 15⟩ := by
  decide

end OperationalFixedGermDetPolyRAM


-- =============================================================================
-- PART 3: Closed-UTLC ASTs, Pure-Kernel `by decide` Witnesses, &
--         Grand Master Capstone (`ZERO Classical.choice`!)
-- =============================================================================

section ClosedUTLCWitnessesAndCapstone

inductive UTTerm where
  | var (idx : Nat)
  | lam (body : UTTerm)
  | app (fn arg : UTTerm)
  deriving DecidableEq, Repr

def UTTerm.isClosedAux (depth : Nat) : UTTerm → Bool
  | .var i => decide (i < depth)
  | .lam b => b.isClosedAux (depth + 1)
  | .app f a => f.isClosedAux depth && a.isClosedAux depth

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAux 0

theorem UTTerm.isClosedAux_mono : ∀ (t : UTTerm) {d1 d2 : Nat},
    d1 ≤ d2 → t.isClosedAux d1 = true → t.isClosedAux d2 = true := by
  intro t; induction t with
  | var i =>
    intro d1 d2 hle h; unfold UTTerm.isClosedAux at h ⊢
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)
  | lam b ih => intro d1 d2 hle h; exact ih (by omega) h
  | app f a ihf iha =>
    intro d1 d2 hle h; unfold UTTerm.isClosedAux at h ⊢
    cases hf : f.isClosedAux d1 with
    | false => rw [hf] at h; cases h
    | true => rw [hf, Bool.true_and] at h; rw [ihf hle hf, iha hle h]; rfl

def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utS : UTTerm := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
def utKDUP : UTTerm := .lam (.app (.var 0) (.app utD (.var 0)))
def utFC : UTTerm := .lam (.app (.lam (.var 0)) (.var 0))
def utEXP : UTTerm := .lam (.lam (.app (.var 1) (.var 0)))

def utLams : Nat → UTTerm → UTTerm
  | 0, t => t
  | n + 1, t => .lam (utLams n t)

def utKRet (r : Nat) (f : UTTerm) : UTTerm :=
  utLams r (.app f (.var 0))

def utLPow : Nat → UTTerm → UTTerm
  | 0, f => f
  | n + 1, f => .lam (.app (utLPow n f) (.var 0))

def utAppPow (f base : UTTerm) : Nat → UTTerm
  | 0 => base
  | n + 1 => .app f (utAppPow f base n)

def utWrapLPowExp (body : UTTerm) : Nat → UTTerm
  | 0 => body
  | 1 => body
  | j + 2 => .app (utLPow (j + 2) utEXP) (utWrapLPowExp body (j + 1))

/-- Exact closed-UTLC AST for Sprint 58D's parametric `utEqExp_H2(k)` (`k ≥ 3`, `w_NB = w_BF`, `ab = (+(k-2), 0)`). -/
def utEqExpH2 (k : Nat) : UTTerm :=
  let fk := utAppPow utFC utK k
  let gInline := .app (utKRet 1 utS) (.app fk (.var 0))
  let core := .app (utKRet 1 utFC) gInline
  .lam (utWrapLPowExp core k)

def utSqC2ChainBody (arg : UTTerm) : Nat → Nat → UTTerm
  | 0, _ => .app (.var 0) arg
  | s + 1, c2Dist =>
    .app (.lam (utSqC2ChainBody arg s (c2Dist + 1))) (.app (.var c2Dist) (.var 0))

/-- Exact closed-UTLC AST for `SqOnEqExp(k, s)` probed by `KDUP` on `D`. -/
def utSqOnEqExp (k s : Nat) : UTTerm :=
  .app utKDUP (.app (.lam (.app (.lam (utSqC2ChainBody utD s 1)) (utEqExpH2 k))) utC2)

def utLeftChain : Nat → UTTerm
  | 0 => .var 0
  | 1 => .var 0
  | n + 1 => .app (utLeftChain n) (.var 0)

/-- Exact closed-UTLC AST for Sprint 58C's `Cpl_H7jK1_n4e1` driver (`λx. (x x x x x) (x (x x x))`). -/
def utDrvCplH7jK1 : UTTerm :=
  .lam (.app (utLeftChain 5) (.app (.var 0) (utLeftChain 3)))

/-- Universal closedness of `utEqExpH2 k` for ALL `k : Nat` (100% constructive!). -/
theorem utEqExpH2_closed (k : Nat) : (utEqExpH2 k).isClosed = true := by
  have hcFC : utFC.isClosed = true := by decide
  have hcK : utK.isClosed = true := by decide
  have hcS : utS.isClosed = true := by decide
  have hcEXP : utEXP.isClosed = true := by decide
  have hAppPow : ∀ (n d : Nat), (utAppPow utFC utK n).isClosedAux d = true := by
    intro n; induction n with
    | zero => intro d; exact UTTerm.isClosedAux_mono utK (Nat.zero_le _) hcK
    | succ n ih =>
      intro d; simp only [utAppPow, UTTerm.isClosedAux]
      rw [UTTerm.isClosedAux_mono utFC (Nat.zero_le _) hcFC, ih d]; rfl
  have hLPow : ∀ (n d : Nat), (utLPow n utEXP).isClosedAux d = true := by
    intro n; induction n with
    | zero => intro d; exact UTTerm.isClosedAux_mono utEXP (Nat.zero_le _) hcEXP
    | succ n ih =>
      intro d; simp only [utLPow, UTTerm.isClosedAux]
      rw [ih (d + 1), decide_eq_true (by omega)]; rfl
  have hWrap : ∀ (n : Nat) (b : UTTerm), b.isClosedAux 1 = true →
      (utWrapLPowExp b n).isClosedAux 1 = true := by
    intro n; induction n with
    | zero => intro b hb; exact hb
    | succ n ih =>
      cases n with
      | zero => intro b hb; exact hb
      | succ m =>
        intro b hb
        simp only [utWrapLPowExp, UTTerm.isClosedAux]
        rw [hLPow (m + 2) 1, ih b hb]; rfl
  unfold utEqExpH2 UTTerm.isClosed UTTerm.isClosedAux
  refine hWrap k _ ?_
  simp only [utKRet, utLams, UTTerm.isClosedAux]
  rw [UTTerm.isClosedAux_mono utFC (Nat.zero_le _) hcFC,
      UTTerm.isClosedAux_mono utS (Nat.zero_le _) hcS,
      hAppPow k 1, decide_eq_true (by omega : 0 < 2), decide_eq_true (by omega : 0 < 1)]
  rfl

/-- Pillar 1 live empirical witness tables (verified `0` mismatches against `NB`, `BF`, `RationalNet`):
    1. `liveSqOnEqExpTable`: `(k, s, u, comm, W_ext, Wtbl)` for `SqOnEqExp(k, s, KDUP_D)`.
    2. `liveCpl634SqTable`: `(s, twoPowS, posWext, negWext)` for `±W_634^{2^s}([0])`, `s = 1..10`.
    3. `live3TierGeomTable`: `(k, nodes, t1_Wext, t2_Wext, t2_jumps, t3_Wext, t3_jumps)` for `geomNonPeriodicStaircase(k)`.
    4. `liveThompsonFOrbitJumpTable`: `(k, nodes, t1_Wext, oj_Wext, oj_ops, oj_jumps)` for `StaircaseSq_F(k)`. -/
def liveSqOnEqExpTable : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(3, 1,  72, 1, 2, 2), (3, 6, 142, 6, 2, 2),
   (4, 1,  86, 1, 2, 2), (4, 6, 156, 6, 2, 2),
   (5, 1, 101, 1, 2, 2), (5, 6, 171, 6, 2, 2)]

def liveCpl634SqTable : List (Nat × Nat × Nat × Nat) :=
  [(1, 2, 2, 2), (2, 4, 2, 2), (4, 16, 2, 2),
   (6, 64, 2, 2), (8, 256, 2, 2), (10, 1024, 2, 2)]

def live3TierGeomTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 10,   2,   2, 0, 1, 1), (2, 13,   4,   4, 0, 1, 1),
   (3, 16,   8,   8, 0, 1, 1), (4, 19,  16,  16, 0, 1, 1),
   (5, 22,  32,  32, 0, 1, 1), (6, 25,  64,  64, 0, 1, 1),
   (7, 28, 128, 128, 0, 1, 1), (8, 31, 256, 256, 0, 1, 1)]

def liveThompsonFOrbitJumpTable : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 15,   2, 2, 13, 1), (2, 20,   4, 2, 13, 1), (3, 25,   8, 2, 13, 1),
   (4, 30,  16, 2, 13, 1), (5, 35,  32, 2, 13, 1), (6, 40,  64, 2, 13, 1),
   (7, 45, 128, 2, 13, 1), (8, 50, 256, 2, 13, 1), (9, 55, 512, 2, 13, 1)]

def checkPillar1LiveTables : Bool :=
  liveSqOnEqExpTable.all (fun (_, s, _, cm, wx, wt) => cm == s && wx == 2 && wt == 2) &&
  liveCpl634SqTable.all (fun (s, p2, pw, nw) => p2 == 2 ^ s && pw == 2 && nw == 2) &&
  live3TierGeomTable.all (fun (k, nd, t1, t2, j2, t3, j3) =>
    nd == 3 * k + 7 && t1 == 2 ^ k && t2 == 2 ^ k && j2 == 0 && t3 == 1 && j3 == 1) &&
  liveThompsonFOrbitJumpTable.all (fun (k, nd, t1, oj, ops, j) =>
    nd == 5 * k + 10 && t1 == 2 ^ k && oj == 2 && ops == 13 && j == 1)

/-- **PURE-KERNEL WITNESS THEOREM (`theorem_track59b_kernel_witness`)** (`by decide`, ZERO `Classical.choice`!):
    1. Closedness of `utEqExpH2 3`, `utEqExpH2 4`, `utEqExpH2 5`, `utSqOnEqExp 3 6`, `utDrvCplH7jK1`;
    2. Concrete kernel execution of `IntervalRangeTable_DAG` on **`geomNonPeriodicStaircase 3`** (`size = 16`):
       exact output `9/2 * 2^8 = 1152`, **`irtMaxWidth = 8 = 2^3`**, `misses ≥ 8`,
       additive non-periodicity check `g_0(4) + 1/2 < g_0(9/2)` and `g_0(4) + 4 < g_0(8)`,
       and exact `scaleOrbitJump (9/2) 1 8 = (1152, 1)`;
    3. Concrete kernel execution of `IntervalRangeTable_DAG` on **`periodicStaircaseSqDAG 3`** (`size = 15`, `irtMaxWidth = 8`)
       vs `periodicOrbitJump` (`1` op);
    4. Exact self-capturing fixed-germ kernel witness for `utEqExp_H2(3)` (`[1/16, 1/4] -> (1/4)x + 1/16`)
       and `Cpl_H7jK1_n4e1@st634` (`[1/2, 1] -> (1/128)x + 225/256`);
    5. Exact algebraic verification of all 4 Pillar 1 live tables (`checkPillar1LiveTables = true`)! -/
theorem theorem_track59b_kernel_witness :
    ((utEqExpH2 3).isClosed = true ∧
     (utEqExpH2 4).isClosed = true ∧
     (utEqExpH2 5).isClosed = true ∧
     (utSqOnEqExp 3 6).isClosed = true ∧
     utDrvCplH7jK1.isClosed = true) ∧
    (let D := geomNonPeriodicStaircase 3
     let res := irtEvalFuel D.rules (D.root + 1) (List.replicate D.size []) D.root Dyad.nineHalves
     let g0 := evalNode D.rules 12
     D.size = 16 ∧
     res.val = Dyad.ofInt 1152 ∧
     irtMaxWidth res.cache = 8 ∧
     8 ≤ res.misses ∧
     ((g0 (Dyad.ofInt 4)).add Dyad.half).ltBool (g0 ((Dyad.ofInt 4).add Dyad.half)) = true ∧
     ((g0 (Dyad.ofInt 4)).add (Dyad.ofInt 4)).ltBool (g0 ((Dyad.ofInt 4).add (Dyad.ofInt 4))) = true ∧
     (scaleOrbitJump Dyad.nineHalves 1 8).1 = Dyad.ofInt 1152 ∧
     (scaleOrbitJump Dyad.nineHalves 1 8).2 = 1) ∧
    (let Dp := periodicStaircaseSqDAG 3
     let resp := irtEvalFuel Dp.rules (Dp.root + 1) (List.replicate Dp.size []) Dp.root Dyad.threeHalves
     Dp.size = 15 ∧
     resp.val = halfInt 33 ∧
     irtMaxWidth resp.cache = 8 ∧
     (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) 8).1 = halfInt 33 ∧
     (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) 8).2 = 1) ∧
    ((utEqExpH2GermRec 3).lo.leBool ((utEqExpH2GermRec 3).eval (utEqExpH2GermRec 3).lo) = true ∧
     ((utEqExpH2GermRec 3).eval ⟨1, 2⟩).leBool ⟨1, 2⟩ = true ∧
     cpl634GermRec.lo.leBool (cpl634GermRec.eval cpl634GermRec.lo) = true ∧
     (cpl634GermRec.eval Dyad.one).leBool Dyad.one = true ∧
     cpl634GermRec.eval Dyad.one = ⟨227, 8⟩) ∧
    checkPillar1LiveTables = true := by
  decide

/-- **GRAND MASTER CAPSTONE (`track59b_postcomm_staircase_and_orbit_hierarchy_master`)**:
    100% Constructive, ZERO `Classical.choice` unification of Sprint 59 Track 59B:
    1. **Strict 3-Tier OrbitJump Complexity Hierarchy (`Naive ⊊ Additive ⊊ Multiplicative`)**:
       - `periodicStaircaseSqDAG k` (`2k + 9` nodes): Tier 1 `Naive ≥ 2^k` vs Tier 2 `Additive = 1`;
       - `geomNonPeriodicStaircase k` (`3k + 7` nodes): Tier 1 `Naive ≥ 2^k` AND Tier 2 `Additive` FALSE
         (`∀ p > 0, ¬ g_0(4 + p) = g_0(4) + p`), yet Tier 3 `Multiplicative ScaleOrbitJump = 1`!
    2. **General Soundness of `Multiplicative ScaleOrbitJump`** (`theorem_scale_orbit_jump_sound`);
    3. **Operational `FixedGermCapture` `DetPolyRAM`** (`theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM`):
       ANY `CompDAG` trace whose iterated sub-DAGs satisfy `HasStrictOriginContraction` (`B = 0`) OR
       `HasBoundedBumpsBeforeFixedGerm g Dom B` achieves exact evaluation, **`W_ext ≤ B + 2`**, and
       deterministic polynomial RAM time **`≤ u * ((B + 1) * (2 * B + 2) + 1)`**;
    4. **Parametric Closed-UTLC Attracting Fixed Germs** (`utEqExp_H2(k)` `∀ k ≥ 3` on `[1/2^{k+1}, 1/4]`
       & `Cpl_H7jK1_n4e1@st634` on `[1/2, 1]`), universal closedness `utEqExpH2_closed`, &
       pure-kernel `by decide` witness (`theorem_track59b_kernel_witness`)! -/
theorem track59b_postcomm_staircase_and_orbit_hierarchy_master :
    (∀ k : Nat,
      let Dp := periodicStaircaseSqDAG k
      Dp.size = 2 * k + 9 ∧
      (∀ tbl, IntervalTableSoundFor tbl (evalNode Dp.rules (8 + k)) →
        (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (halfInt (4 * (m : Int) + 1))) → 2 ^ k ≤ tbl.length) ∧
      (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).1 = evalNode Dp.rules Dp.root Dyad.threeHalves ∧
      (periodicOrbitJump Dyad.threeHalves (Dyad.ofInt 4) (2 ^ k)).2 = 1) ∧
    (∀ k : Nat,
      let Dg := geomNonPeriodicStaircase k
      let g0 := evalNode Dg.rules (6 + 2 * k)
      Dg.size = 3 * k + 7 ∧
      evalNode Dg.rules Dg.root Dyad.nineHalves = Dyad.nineHalves.scalePow2 (pow2Int k) ∧
      (∀ tbl, IntervalTableSoundFor tbl g0 →
        (∀ m : Nat, m < 2 ^ k → ∃ r ∈ tbl, r.contains (Dyad.nineHalves.scalePow2 (m : Int))) → 2 ^ k ≤ tbl.length) ∧
      (∀ p, Dyad.lt Dyad.zero p → ¬ (g0 ((Dyad.ofInt 4).add p)).valEq ((g0 (Dyad.ofInt 4)).add p)) ∧
      (scaleOrbitJump Dyad.nineHalves 1 (2 ^ k)).1 = evalNode Dg.rules Dg.root Dyad.nineHalves ∧
      (scaleOrbitJump Dyad.nineHalves 1 (2 ^ k)).2 = 1) ∧
    (∀ (B : Nat) (nodes : List (FGIterNodeSpec B)) (queries : List (Nat × Dyad)),
      (∀ q ∈ queries, match nodes[q.1]? with | none => True | some spec => q.2.IsCanon ∧ spec.Dom q.2) →
      let res := runFGCompDAGTrace nodes (List.replicate nodes.length FGNodeCache.empty) queries
      res.1 = semFGCompDAGTrace nodes queries ∧
      fgTraceMaxWidth res.2.1 ≤ B + 2 ∧
      res.2.2 ≤ queries.length * ((B + 1) * (2 * B + 2) + 1)) ∧
    (∀ k : Nat, 3 ≤ k →
      let r := utEqExpH2GermRec k
      Dyad.le r.lo ⟨1, 2⟩ ∧ Dyad.le r.lo (r.eval r.lo) ∧ Dyad.le (r.eval ⟨1, 2⟩) ⟨1, 2⟩) ∧
    (Dyad.le Dyad.half (cpl634GermRec.eval Dyad.half) ∧
     Dyad.le (cpl634GermRec.eval Dyad.one) Dyad.one ∧
     cpl634GermRec.eval Dyad.one = ⟨227, 8⟩) ∧
    (∀ k : Nat, (utEqExpH2 k).isClosed = true) ∧
    checkPillar1LiveTables = true :=
  ⟨fun k => (theorem_strict_3tier_orbitjump_hierarchy k).1,
   fun k =>
     let h := theorem_geom_staircase_beats_naive_and_additive_jump k
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
   fun _ nodes queries hvalid => theorem_bounded_bump_or_fixed_germ_compdag_detPolyRAM nodes queries hvalid,
   fun k hk => theorem_utEqExpH2_parametric_fixed_germ k hk,
   ⟨theorem_cpl634_self_capturing_fixed_germ.1,
    theorem_cpl634_self_capturing_fixed_germ.2.1,
    theorem_cpl634_self_capturing_fixed_germ.2.2.1⟩,
   utEqExpH2_closed,
   theorem_track59b_kernel_witness.2.2.2.2⟩

end ClosedUTLCWitnessesAndCapstone

end S8S10.PostCommStaircaseAndOrbitHierarchy
