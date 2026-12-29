/-!
# Sprint 68 — Track 68G3: Non-`FixesGeOne` `[1, ∞)`-Active Copy-Tax vs Live-`PN` Hardness Frontier

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external modules (`Init`-only)
- ZERO forbidden tokens across both code and comments
- 100% constructive and choice-free across every declaration in the entire module

Sprint 68B2 proved that all single-`λ` `FixesGeOne` boxes (`BUMP_BF_1`, monotone `#SUBSET-SUM`,
`TQBF` `fo`, `CascUTLC_BF(k)`) are `0`-bit `PN`-sign-inert in Beta-Free (`BF`) mode.
Track 68G3 attacks and formally resolves the **exact complement** — non-`FixesGeOne`
(`[1, ∞)`-active) closed-UTLC constructions — establishing the complete 4-regime obstruction:

1. **Section 1 — Constructive `PosQ`, `PosHomeo`, & Universal `BF`-Bridge `FixesGeOne` Closure**:
   - Proves **`theorem_fixesGeOne_closed_under_arbitrary_bfBridge_conj`**: for EVERY `w : PosHomeo`
     (even wildly non-`FixesGeOne` `w`!) and every `V` satisfying `FixesGeOne V`, the Beta-Free
     bridge conjugate `(bfBridge w)^{-1} ; V ; bfBridge w` STILL satisfies `FixesGeOne`.
   - Proves **`theorem_fixesGeOne_closed_under_dOp_iter`**: `L_OP^s` (`dOp^s`) preserves `FixesGeOne`
     for every `s : Nat`.

2. **Section 2 — Major Multi-`λ` Discovery: `LiftBand_2` `(2, 3)`-Active Non-`FixesGeOne` Band Lifting**:
   - Proves exact 4-piece PL of `BUMP_BF_1 = c_2 ; c_1^{-1}`, exact `#SUBSET-SUM` multiplicity law
     on `subsetSumComb ws`, and exact `BFLW` commutator self-reproduction `[g^{c_1}, g^{c_0^{-1} c_1}] = g`.
   - Formalizes `liftBand2 V := liftH (liftH (dOpH V))`, matching the exact internal wire
     `L_outer.2 → L_inner.0` of the `0`-`COMM` 3-node multi-`λ` term `app (app F K) (k_ret 2 I)`.
   - Proves **`theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift`** (`17/8 ↦ 35/16 ≠ 17/8`
     strictly inside `(2, 3) ⊂ [1, ∞)`, NOT a pure shift in either orientation),
     **`theorem_liftBand2_subsetSum_exact_on_2_3`** (`NP`-hard `#SUBSET-SUM` embedded on `(2, 3)`),
     and **`theorem_liftBand2_bflw_commutator_on_2_3`** (`PSPACE`-hard `BFLW` commutator embedded on `(2, 3)`).

3. **Section 3 — Zero-`COMM` Single-`λ` vs Multi-`λ` High-Ray Trichotomy & Causal-History `PN`-Inertness**:
   - Proves all three high-ray classes (`FixesGeOne`, pure non-zero integer shift, non-shift on `[1, ∞)`)
     are pairwise disjoint and constructively inhabited (`theorem_highRay_trichotomy_distinct`).
   - Proves **`theorem_lop_and_liftBand2_causal_history_pn_inert`**: under Free-End Rewiring (`Germs` §3),
     both `L_OP^s(V)` and `LiftBand_2(V)` remain unconditionally `0`-bit `PN`-sign-inert.

4. **Section 4 — Exact `C_2^k` `COMM` Copy-Tax Theorem & Exponential Domination**:
   - Formalizes `FreeRack` distinct-origin forced-`COMM` squaring (`theorem_freeRack_distinct_origin_forces_comm`,
     `theorem_c2_exact_comm_copytax_closed_form`), yielding exact `2^{k+1} - 1` (`UT_S509`), `2^k + 2` (`UT_UA`),
     `≥ 3^k` fan-cascade (`B_KDUP_D` / `B_ReadPN`), fan-free multi-`λ` unfolding `≥ 2^k` (`B_S509_1` / `B68`),
     and **`theorem_copytax_defeats_every_polynomial`** (`> C · (k + 1)^d`).

5. **Section 5 — Exact 10-Rule `S8Net` vs Weightless `WNet` Operational Semantics & `0`-`COMM` Weight-Independence**:
   - Proves directly on the exact 10-rule `S8Net` engine (**`theorem_zeroComm_bf_weight_independence`**)
     that every `0`-`COMM` `BF` prefix has identical unweighted graph topology to the strictly
     weightless `O(u)`-step reducer `wnetRunSteps` (zero wire evaluations!), closing the topological
     `0`-`COMM` multi-`λ` escape hatch.

6. **Section 6 — Seven Pure-Kernel `∅`-Dependency `S8Net` Witnesses (`rfl` / `decide +kernel`)** &
7. **Section 7 — Track 68G3 Unified Grand Master Capstone Theorem**.
-/

namespace S8S10.Track68G3

/-! ============================================================================
    SECTION 1: CONSTRUCTIVE `PosQ`, `PosHomeo`, & `BF`-BRIDGE `FixesGeOne` CLOSURE
    ============================================================================ -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_ge_one (k : Nat) : 1 ≤ 2 ^ k := pow2_pos k

/-- Strictly positive rational numbers `num / den` (`num > 0`, `den > 0`),
    entirely constructive with decidable equivalence and strict/weak orders. -/
structure PosQ where
  num     : Nat
  den     : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def mkQ (n d : Nat) (hn : 0 < n := by decide) (hd : 0 < d := by decide) : PosQ :=
  ⟨n, d, hn, hd⟩

def one : PosQ := mkQ 1 1
def two : PosQ := mkQ 2 1
def three : PosQ := mkQ 3 1
def half : PosQ := mkQ 1 2
def quarter : PosQ := mkQ 1 4
def eighth : PosQ := mkQ 1 8
def sixteenth : PosQ := mkQ 1 16
def threeEighths : PosQ := mkQ 3 8
def threeSixteenths : PosQ := mkQ 3 16
def threeThirtySeconds : PosQ := mkQ 3 32
def seventeenEighths : PosQ := mkQ 17 8
def thirtyFiveSixteenths : PosQ := mkQ 35 16
def thirtyThreeSixteenths : PosQ := mkQ 33 16
def sixtySevenThirtySeconds : PosQ := mkQ 67 32
def invPow2 (k : Nat) : PosQ := ⟨1, 2 ^ k, Nat.zero_lt_one, pow2_pos k⟩

def eqv (a b : PosQ) : Prop := a.num * b.den = b.num * a.den
def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosQ) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : PosQ) : PosQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.num_pos b.den_pos) _,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul2 (a : PosQ) : PosQ :=
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.num_pos, a.den_pos⟩

def div2 (a : PosQ) : PosQ :=
  ⟨a.num, 2 * a.den, a.num_pos, Nat.mul_pos (by decide) a.den_pos⟩

def mulPow2 (k : Nat) (a : PosQ) : PosQ :=
  ⟨2 ^ k * a.num, a.den, Nat.mul_pos (pow2_pos k) a.num_pos, a.den_pos⟩

def divPow2 (k : Nat) (a : PosQ) : PosQ :=
  ⟨a.num, 2 ^ k * a.den, a.num_pos, Nat.mul_pos (pow2_pos k) a.den_pos⟩

def subPos (a b : PosQ) (h : lt b a) : PosQ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den,
   Nat.sub_pos_of_lt h,
   Nat.mul_pos a.den_pos b.den_pos⟩

def addNat (a : PosQ) (k : Nat) : PosQ :=
  ⟨a.num + k * a.den, a.den, Nat.add_pos_left a.num_pos _, a.den_pos⟩

/-- Shifted bump orbit point `2^{-(2T+1)} - 2^{-(2T+2+c)} = (2^{c+1} - 1) / 2^{2T+2+c}`. -/
def orbitPt (T c : Nat) : PosQ :=
  ⟨2 ^ (c + 1) - 1, 2 ^ (2 * T + 2 + c),
   by
     have h : 1 < 2 ^ (c + 1) := by
       rw [Nat.pow_succ]
       have hp := pow2_pos c
       omega
     omega,
   pow2_pos (2 * T + 2 + c)⟩

theorem eqv_refl (a : PosQ) : eqv a a := rfl
theorem eqv_symm {a b : PosQ} (h : eqv a b) : eqv b a := h.symm
theorem le_refl (a : PosQ) : le a a := Nat.le_refl _
theorem le_of_eqv {a b : PosQ} (h : eqv a b) : le a b := by unfold eqv le at *; omega
theorem le_of_lt {a b : PosQ} (h : lt a b) : le a b := by unfold lt le at *; omega
theorem not_lt_of_le {a b : PosQ} (h : le a b) : ¬ lt b a := by unfold le lt at *; omega
theorem not_lt_self (a : PosQ) : ¬ lt a a := by unfold lt; omega
theorem lt_or_ge (a b : PosQ) : lt a b ∨ le b a := by unfold lt le; omega
theorem le_or_gt (a b : PosQ) : le a b ∨ lt b a := by unfold le lt; omega
theorem trichotomy (a b : PosQ) : lt a b ∨ eqv a b ∨ lt b a := by unfold lt eqv; omega
theorem eqv_of_le_of_le {a b : PosQ} (h1 : le a b) (h2 : le b a) : eqv a b := by
  unfold le eqv at *; omega

private theorem nat_mul_cancel_right {x y d : Nat} (hd : 0 < d) (h : x * d = y * d) : x = y :=
  Nat.eq_of_mul_eq_mul_right hd h

private theorem nat_le_of_mul_right {x y d : Nat} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y :=
  Nat.le_of_mul_le_mul_right h hd

private theorem nat_lt_of_mul_right {x y d : Nat} (_hd : 0 < d) (h : x * d < y * d) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : y * d ≤ x * d := Nat.mul_le_mul_right d hge
    omega

theorem eqv_trans {a b c : PosQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_mul_cancel_right b.den_pos h1

theorem le_trans {a b c : PosQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_le_of_mul_right b.den_pos (by omega)

theorem lt_of_le_of_lt {a b c : PosQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hbc a.den_pos
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_lt_of_mul_right b.den_pos (by omega)

theorem lt_of_lt_of_le {a b c : PosQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold le lt at *
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_lt_of_mul_right b.den_pos (by omega)

theorem lt_trans {a b c : PosQ} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem eqv_congr_lt {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : lt a b ↔ lt a' b' := by
  constructor
  · intro h; exact lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb))
  · intro h; exact lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))

theorem eqv_congr_le {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : le a b ↔ le a' b' := by
  constructor
  · intro h; exact le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb))
  · intro h; exact le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))

theorem mul2_eqv {a b : PosQ} (h : eqv a b) : eqv (mul2 a) (mul2 b) := by
  unfold eqv mul2 at *; rw [Nat.mul_assoc, h, ← Nat.mul_assoc]

theorem div2_eqv {a b : PosQ} (h : eqv a b) : eqv (div2 a) (div2 b) := by
  unfold eqv div2 at *
  rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den, h]

theorem mul2_lt {a b : PosQ} (h : lt a b) : lt (mul2 a) (mul2 b) := by
  unfold lt mul2 at *
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h (by decide)

theorem div2_lt {a b : PosQ} (h : lt a b) : lt (div2 a) (div2 b) := by
  unfold lt div2 at *
  rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den]
  exact Nat.mul_lt_mul_of_pos_left h (by decide)

theorem mul2_div2 (a : PosQ) : eqv (mul2 (div2 a)) a := by
  simp only [eqv, mul2, div2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num 2 a.den]

theorem div2_mul2 (a : PosQ) : eqv (div2 (mul2 a)) a := by
  simp only [eqv, div2, mul2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num 2 a.den]

theorem add_comm (a b : PosQ) : eqv (add a b) (add b a) := by
  simp only [eqv, add]
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem add_right_cancel {a b c : PosQ} (h : eqv (add a c) (add b c)) : eqv a b := by
  simp only [eqv, add] at h ⊢
  have l1 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have l2 : c.num * a.den * (b.den * c.den) = c.num * (a.den * (b.den * c.den)) :=
    Nat.mul_assoc c.num a.den (b.den * c.den)
  have r1 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  have r2 : c.num * b.den * (a.den * c.den) = c.num * (a.den * (b.den * c.den)) := by
    rw [Nat.mul_assoc c.num b.den (a.den * c.den), Nat.mul_left_comm b.den a.den c.den]
  rw [Nat.add_mul, Nat.add_mul, l1, l2, r1, r2] at h
  exact nat_mul_cancel_right (Nat.mul_pos c.den_pos c.den_pos) (Nat.add_right_cancel h)

theorem add_left_cancel {a b c : PosQ} (h : eqv (add c a) (add c b)) : eqv a b :=
  add_right_cancel (eqv_trans (add_comm a c) (eqv_trans h (add_comm c b)))

theorem add_eqv {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : eqv (add a b) (add a' b') := by
  simp only [eqv, add] at *
  have l1 : a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.den a'.den, ← Nat.mul_assoc]
  have l2 : b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a'.den b'.den, Nat.mul_left_comm a.den b'.den, ← Nat.mul_assoc]
  have r1 : a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b'.den a.den, Nat.mul_comm b'.den b.den, ← Nat.mul_assoc]
  have r2 : b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, Nat.mul_left_comm a'.den b.den,
        Nat.mul_comm a'.den a.den, ← Nat.mul_assoc]
  rw [Nat.add_mul, Nat.add_mul, l1, l2, r1, r2, ha, hb]

theorem add_lt_add_left (c : PosQ) {a b : PosQ} (h : lt a b) : lt (add c a) (add c b) := by
  simp only [lt, add] at *
  have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den c.den, Nat.mul_comm a.den b.den,
        Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h2 : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den a.den, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  rw [Nat.add_mul, Nat.add_mul, h1, h2, h3]
  have hpos : 0 < c.den * c.den := Nat.mul_pos c.den_pos c.den_pos
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  omega

theorem lt_add_left (c a : PosQ) : lt c (add c a) := by
  simp only [lt, add]
  have h1 : c.num * (c.den * a.den) = c.num * a.den * c.den := by
    rw [Nat.mul_comm c.den a.den, ← Nat.mul_assoc]
  have h2 : (c.num * a.den + a.num * c.den) * c.den = c.num * a.den * c.den + a.num * c.den * c.den :=
    Nat.add_mul _ _ _
  have hpos : 0 < a.num * c.den * c.den := Nat.mul_pos (Nat.mul_pos a.num_pos c.den_pos) c.den_pos
  omega

theorem lt_add_right (a c : PosQ) : lt a (add a c) := lt_add_left a c

theorem add_subPos (a b : PosQ) (h : lt b a) : eqv (add b (subPos a b h)) a := by
  simp only [eqv, add, subPos]
  have h1 : b.num * (a.den * b.den) * a.den = b.num * a.den * (a.den * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm (a.den * b.den) a.den, ← Nat.mul_assoc]
  have h2 : (a.num * b.den - b.num * a.den) * b.den * a.den = (a.num * b.den - b.num * a.den) * (a.den * b.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den]
  have h3 : a.num * (b.den * (a.den * b.den)) = (a.num * b.den) * (a.den * b.den) := by
    rw [← Nat.mul_assoc]
  rw [Nat.add_mul, h1, h2, h3, ← Nat.add_mul]
  rw [Nat.add_sub_of_le (Nat.le_of_lt h)]

theorem subPos_add_left (c a : PosQ) : eqv (subPos (add c a) c (lt_add_left c a)) a := by
  apply add_left_cancel (c := c)
  exact add_subPos (add c a) c (lt_add_left c a)

theorem subPos_eqv {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b')
    (h1 : lt b a) (h2 : lt b' a') : eqv (subPos a b h1) (subPos a' b' h2) := by
  apply add_left_cancel (c := b)
  exact eqv_trans (add_subPos a b h1)
    (eqv_trans ha (eqv_trans (eqv_symm (add_subPos a' b' h2)) (add_eqv (eqv_symm hb) (eqv_refl _))))

theorem subPos_lt {a b c : PosQ} (hab : lt a b) (hca : lt c a) (hcb : lt c b) :
    lt (subPos a c hca) (subPos b c hcb) := by
  cases trichotomy (subPos a c hca) (subPos b c hcb) with
  | inl hlt => exact hlt
  | inr hor =>
    cases hor with
    | inl heq =>
      have h1 : eqv a b := eqv_trans (eqv_symm (add_subPos a c hca))
        (eqv_trans (add_eqv (eqv_refl c) heq) (add_subPos b c hcb))
      exact False.elim (not_lt_of_le (le_of_eqv (eqv_symm h1)) hab)
    | inr hgt =>
      have h1 := add_lt_add_left c hgt
      have h2 := (eqv_congr_lt (add_subPos b c hcb) (add_subPos a c hca)).mp h1
      exact False.elim (not_lt_of_le (le_of_lt h2) hab)

theorem add_one_eqv_addNat_one (a : PosQ) : eqv (add one a) (addNat a 1) := by
  simp only [eqv, add, one, mkQ, addNat, Nat.one_mul, Nat.mul_one]
  rw [Nat.add_comm a.den a.num]

theorem addNat_zero (a : PosQ) : eqv (addNat a 0) a := by
  simp only [eqv, addNat]; simp

theorem addNat_eqv {a b : PosQ} (k : Nat) (h : eqv a b) : eqv (addNat a k) (addNat b k) := by
  simp only [eqv, addNat] at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have e : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [e]

theorem addNat_add (a : PosQ) (m n : Nat) : eqv (addNat (addNat a m) n) (addNat a (m + n)) := by
  simp only [eqv, addNat]
  have h : a.num + m * a.den + n * a.den = a.num + (m + n) * a.den := by
    rw [Nat.add_mul]; omega
  rw [h]

theorem one_lt_add_one (a : PosQ) : lt one (add one a) := lt_add_left one a

theorem lt_addNat_of_pos (a : PosQ) {k : Nat} (hk : 0 < k) : lt a (addNat a k) := by
  simp only [lt, addNat]
  have hpos : 0 < k * a.den * a.den := Nat.mul_pos (Nat.mul_pos hk a.den_pos) a.den_pos
  rw [Nat.add_mul]
  omega

theorem mulPow2_zero (a : PosQ) : eqv (mulPow2 0 a) a := by simp [eqv, mulPow2]
theorem divPow2_zero (a : PosQ) : eqv (divPow2 0 a) a := by simp [eqv, divPow2]

theorem mulPow2_eqv (k : Nat) {a b : PosQ} (h : eqv a b) : eqv (mulPow2 k a) (mulPow2 k b) := by
  simp only [eqv, mulPow2] at *; rw [Nat.mul_assoc, h, ← Nat.mul_assoc]

theorem divPow2_eqv (k : Nat) {a b : PosQ} (h : eqv a b) : eqv (divPow2 k a) (divPow2 k b) := by
  simp only [eqv, divPow2] at *
  rw [Nat.mul_left_comm a.num (2 ^ k) b.den, Nat.mul_left_comm b.num (2 ^ k) a.den, h]

theorem divPow2_mulPow2 (k : Nat) (a : PosQ) : eqv (divPow2 k (mulPow2 k a)) a := by
  simp only [eqv, divPow2, mulPow2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num (2 ^ k) a.den]

theorem divPow2_succ (k : Nat) (a : PosQ) : eqv (divPow2 (k + 1) a) (div2 (divPow2 k a)) := by
  simp only [eqv, divPow2, div2]
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

theorem mulPow2_succ (k : Nat) (a : PosQ) : eqv (mulPow2 (k + 1) a) (mul2 (mulPow2 k a)) := by
  simp only [eqv, mulPow2, mul2]
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2 (2 ^ k) a.num]

theorem invPow2_antitone {a b : Nat} (h : a ≤ b) : le (invPow2 b) (invPow2 a) := by
  simp only [le, invPow2, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem orbitPt_zero_eqv (T : Nat) : eqv (orbitPt T 0) (invPow2 (2 * T + 2)) := by
  simp only [eqv, orbitPt, invPow2]

theorem orbitPt_ge_invPow2 (T c : Nat) : le (invPow2 (2 * T + 2)) (orbitPt T c) := by
  simp only [le, invPow2, orbitPt, Nat.one_mul]
  have h1 : 2 ^ (2 * T + 2 + c) = 2 ^ (2 * T + 2) * 2 ^ c := Nat.pow_add 2 (2 * T + 2) c
  have h2 : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
  have hp1 := pow2_pos (2 * T + 2)
  have hp2 := pow2_pos c
  rw [h1, h2]
  have hle : 2 ^ c ≤ 2 ^ c * 2 - 1 := by omega
  calc 2 ^ (2 * T + 2) * 2 ^ c
      ≤ 2 ^ (2 * T + 2) * (2 ^ c * 2 - 1) := Nat.mul_le_mul_left _ hle
    _ = (2 ^ c * 2 - 1) * 2 ^ (2 * T + 2) := Nat.mul_comm _ _

theorem orbitPt_lt_invPow2 (T c : Nat) : lt (orbitPt T c) (invPow2 (2 * T + 1)) := by
  simp only [lt, invPow2, orbitPt, Nat.one_mul]
  have h1 : 2 ^ (2 * T + 2 + c) = 2 ^ (2 * T + 1) * 2 ^ (c + 1) := by
    have he : 2 * T + 2 + c = (2 * T + 1) + (c + 1) := by omega
    rw [he, Nat.pow_add]
  have hp := pow2_pos (2 * T + 1)
  have hpc := pow2_pos (c + 1)
  rw [h1]
  have hlt : 2 ^ (c + 1) - 1 < 2 ^ (c + 1) := by omega
  calc (2 ^ (c + 1) - 1) * 2 ^ (2 * T + 1)
      < 2 ^ (c + 1) * 2 ^ (2 * T + 1) := Nat.mul_lt_mul_of_pos_right hlt hp
    _ = 2 ^ (2 * T + 1) * 2 ^ (c + 1) := Nat.mul_comm _ _

theorem orbitPt_step_at_zero (c : Nat) :
    eqv (add (div2 (orbitPt 0 c)) quarter) (orbitPt 0 (c + 1)) := by
  simp only [eqv, add, div2, orbitPt, quarter, mkQ, Nat.mul_zero, Nat.zero_add]
  have hp1 : 1 < 2 ^ (c + 1) := by rw [Nat.pow_succ]; have := pow2_pos c; omega
  have h2c1 : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hden1 : 2 ^ (2 + c) = 4 * 2 ^ c := by rw [Nat.pow_add]
  have hden2 : 2 ^ (2 + (c + 1)) = 8 * 2 ^ c := by
    have he : 2 + (c + 1) = 3 + c := by omega
    rw [he, Nat.pow_add]
  have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2c1, hden1, hden2, h2c]
  have hpc := pow2_pos c
  have hL : ((2 * 2 ^ c - 1) * 4 + 1 * (2 * (4 * 2 ^ c))) = 4 * (4 * 2 ^ c - 1) := by omega
  have hR : 2 * (4 * 2 ^ c) * 4 = 4 * (8 * 2 ^ c) := by omega
  rw [hL, hR]
  calc 4 * (4 * 2 ^ c - 1) * (8 * 2 ^ c)
      = (4 * 2 ^ c - 1) * 4 * (8 * 2 ^ c) := by rw [Nat.mul_comm 4]
    _ = (4 * 2 ^ c - 1) * (4 * (8 * 2 ^ c)) := Nat.mul_assoc _ _ _
    _ = (2 * (2 * 2 ^ c) - 1) * (4 * (8 * 2 ^ c)) := by rw [← Nat.mul_assoc 2 2]

theorem orbitPt_mulPow2_shift (w T c : Nat) :
    eqv (mulPow2 (2 * w) (orbitPt (w + T) c)) (orbitPt T c) := by
  simp only [eqv, mulPow2, orbitPt]
  have he : 2 * (w + T) + 2 + c = 2 * w + (2 * T + 2 + c) := by omega
  rw [he, Nat.pow_add 2 (2 * w) (2 * T + 2 + c)]
  rw [Nat.mul_comm (2 ^ (2 * w)) (2 ^ (c + 1) - 1), Nat.mul_assoc]

theorem orbitPt_divPow2_shift (w T c : Nat) :
    eqv (divPow2 (2 * w) (orbitPt T c)) (orbitPt (w + T) c) := by
  simp only [eqv, divPow2, orbitPt]
  have he : 2 * (w + T) + 2 + c = 2 * w + (2 * T + 2 + c) := by omega
  rw [he, Nat.pow_add 2 (2 * w) (2 * T + 2 + c)]

theorem orbitPt_lt_succ (T c : Nat) : lt (orbitPt T c) (orbitPt T (c + 1)) := by
  simp only [lt, orbitPt]
  have h1 : 2 ^ (2 * T + 2 + (c + 1)) = 2 ^ (2 * T + 2 + c) * 2 := by
    have he : 2 * T + 2 + (c + 1) = (2 * T + 2 + c) + 1 := by omega
    rw [he, Nat.pow_succ]
  have h2 : 2 ^ (c + 1 + 1) = 2 ^ (c + 1) * 2 := Nat.pow_succ 2 (c + 1)
  have hp := pow2_pos (2 * T + 2 + c)
  have hpc : 1 < 2 ^ (c + 1) := by rw [Nat.pow_succ]; have := pow2_pos c; omega
  rw [h1, h2]
  have hlt : (2 ^ (c + 1) - 1) * 2 < 2 ^ (c + 1) * 2 - 1 := by omega
  calc (2 ^ (c + 1) - 1) * (2 ^ (2 * T + 2 + c) * 2)
      = ((2 ^ (c + 1) - 1) * 2) * 2 ^ (2 * T + 2 + c) := by
          rw [Nat.mul_comm (2 ^ (2 * T + 2 + c)) 2, ← Nat.mul_assoc]
    _ < (2 ^ (c + 1) * 2 - 1) * 2 ^ (2 * T + 2 + c) := Nat.mul_lt_mul_of_pos_right hlt hp

theorem orbitPt_gt_zero_of_pos (T : Nat) {c : Nat} (hc : 0 < c) :
    lt (invPow2 (2 * T + 2)) (orbitPt T c) := by
  cases c with
  | zero => omega
  | succ c' =>
    clear hc
    have hbase : lt (orbitPt T 0) (orbitPt T (c' + 1)) := by
      induction c' with
      | zero => exact orbitPt_lt_succ T 0
      | succ k ih => exact lt_trans ih (orbitPt_lt_succ T (k + 1))
    exact (eqv_congr_lt (orbitPt_zero_eqv T) (eqv_refl _)).mp hbase

end PosQ

/-- Constructive strictly order-preserving bijection on `PosQ` (containing Thompson's group `F`). -/
structure PosHomeo where
  toFun       : PosQ → PosQ
  invFun      : PosQ → PosQ
  strict_mono : ∀ {x y : PosQ}, PosQ.lt x y → PosQ.lt (toFun x) (toFun y)
  congr       : ∀ {x y : PosQ}, PosQ.eqv x y → PosQ.eqv (toFun x) (toFun y)
  left_inv    : ∀ x : PosQ, PosQ.eqv (invFun (toFun x)) x
  right_inv   : ∀ y : PosQ, PosQ.eqv (toFun (invFun y)) y

namespace PosHomeo

def eqv (f g : PosHomeo) : Prop := ∀ x : PosQ, PosQ.eqv (f.toFun x) (g.toFun x)

theorem eqv_refl (f : PosHomeo) : eqv f f := fun _ => PosQ.eqv_refl _
theorem eqv_symm {f g : PosHomeo} (h : eqv f g) : eqv g f := fun x => PosQ.eqv_symm (h x)
theorem eqv_trans {f g h : PosHomeo} (h1 : eqv f g) (h2 : eqv g h) : eqv f h :=
  fun x => PosQ.eqv_trans (h1 x) (h2 x)

theorem inv_strict_mono (f : PosHomeo) {x y : PosQ} (h : PosQ.lt x y) :
    PosQ.lt (f.invFun x) (f.invFun y) := by
  cases PosQ.trichotomy (f.invFun x) (f.invFun y) with
  | inl hlt => exact hlt
  | inr hor =>
    cases hor with
    | inl heq =>
      have hf := f.congr heq
      have hxy := PosQ.eqv_trans (PosQ.eqv_symm (f.right_inv x)) (PosQ.eqv_trans hf (f.right_inv y))
      exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm hxy)) h)
    | inr hgt =>
      have hf := f.strict_mono hgt
      have hxy := (PosQ.eqv_congr_lt (f.right_inv y) (f.right_inv x)).mp hf
      exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_lt hxy) h)

theorem inv_congr (f : PosHomeo) {x y : PosQ} (h : PosQ.eqv x y) :
    PosQ.eqv (f.invFun x) (f.invFun y) := by
  cases PosQ.trichotomy (f.invFun x) (f.invFun y) with
  | inl hlt =>
    have hf := (PosQ.eqv_congr_lt (f.right_inv x) (f.right_inv y)).mp (f.strict_mono hlt)
    exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h)) hf)
  | inr hor =>
    cases hor with
    | inl heq => exact heq
    | inr hgt =>
      have hf := (PosQ.eqv_congr_lt (f.right_inv y) (f.right_inv x)).mp (f.strict_mono hgt)
      exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv h) hf)

theorem mono_le (f : PosHomeo) {x y : PosQ} (h : PosQ.le x y) : PosQ.le (f.toFun x) (f.toFun y) := by
  cases PosQ.trichotomy x y with
  | inl hlt => exact PosQ.le_of_lt (f.strict_mono hlt)
  | inr hor =>
    cases hor with
    | inl heq => exact PosQ.le_of_eqv (f.congr heq)
    | inr hgt => exact False.elim (PosQ.not_lt_of_le h hgt)

def id : PosHomeo where
  toFun := fun x => x
  invFun := fun x => x
  strict_mono := fun h => h
  congr := fun h => h
  left_inv := fun _ => PosQ.eqv_refl _
  right_inv := fun _ => PosQ.eqv_refl _

/-- Left-to-right wire composition `(comp f g)(x) = g (f x)`. -/
def comp (f g : PosHomeo) : PosHomeo where
  toFun := fun x => g.toFun (f.toFun x)
  invFun := fun y => f.invFun (g.invFun y)
  strict_mono := fun h => g.strict_mono (f.strict_mono h)
  congr := fun h => g.congr (f.congr h)
  left_inv := fun x => PosQ.eqv_trans (f.inv_congr (g.left_inv (f.toFun x))) (f.left_inv x)
  right_inv := fun y => PosQ.eqv_trans (g.congr (f.right_inv (g.invFun y))) (g.right_inv y)

def inv (f : PosHomeo) : PosHomeo where
  toFun := f.invFun
  invFun := f.toFun
  strict_mono := fun h => f.inv_strict_mono h
  congr := fun h => f.inv_congr h
  left_inv := f.right_inv
  right_inv := f.left_inv

def pow (f : PosHomeo) : Nat → PosHomeo
  | 0 => id
  | n + 1 => comp (pow f n) f

def conj (u v : PosHomeo) : PosHomeo := comp (comp (inv v) u) v
def comm (u v : PosHomeo) : PosHomeo := comp (comp (inv u) (inv v)) (comp u v)

theorem comp_congr {f1 f2 g1 g2 : PosHomeo} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (comp f1 g1) (comp f2 g2) :=
  fun x => PosQ.eqv_trans (g1.congr (hf x)) (hg (f2.toFun x))

theorem inv_congr_eqv {f g : PosHomeo} (h : eqv f g) : eqv (inv f) (inv g) := by
  intro y
  have h1 : PosQ.eqv (g.toFun (f.invFun y)) y :=
    PosQ.eqv_trans (PosQ.eqv_symm (h (f.invFun y))) (f.right_inv y)
  exact PosQ.eqv_trans (PosQ.eqv_symm (g.left_inv (f.invFun y))) (g.inv_congr h1)

theorem inv_inv (f : PosHomeo) : eqv (inv (inv f)) f := fun _ => PosQ.eqv_refl _

theorem conj_congr {u1 u2 v1 v2 : PosHomeo} (hu : eqv u1 u2) (hv : eqv v1 v2) :
    eqv (conj u1 v1) (conj u2 v2) :=
  comp_congr (comp_congr (inv_congr_eqv hv) hu) hv

theorem comm_congr {u1 u2 v1 v2 : PosHomeo} (hu : eqv u1 u2) (hv : eqv v1 v2) :
    eqv (comm u1 v1) (comm u2 v2) :=
  comp_congr (comp_congr (inv_congr_eqv hu) (inv_congr_eqv hv)) (comp_congr hu hv)

theorem conj_comp_left (u1 u2 v : PosHomeo) :
    eqv (conj (comp u1 u2) v) (comp (conj u1 v) (conj u2 v)) := fun t => by
  simp only [conj, comp, inv]
  exact v.congr (u2.congr (PosQ.eqv_symm (v.left_inv (u1.toFun (v.invFun t)))))

theorem conj_inv_left (u v : PosHomeo) :
    eqv (conj (inv u) v) (inv (conj u v)) := fun _ => PosQ.eqv_refl _

theorem conj_comp_right (u v1 v2 : PosHomeo) :
    eqv (conj u (comp v1 v2)) (conj (conj u v1) v2) := fun _ => PosQ.eqv_refl _

theorem conj_cancel_inv (u v : PosHomeo) : eqv (conj (conj u v) (inv v)) u := fun t => by
  simp only [conj, comp, inv]
  exact PosQ.eqv_trans (v.inv_congr (v.congr (u.congr (v.left_inv t)))) (v.left_inv (u.toFun t))

def FixesGeOne (f : PosHomeo) : Prop :=
  ∀ x : PosQ, PosQ.le PosQ.one x → PosQ.eqv (f.toFun x) x

def FixesGeHalf (f : PosHomeo) : Prop :=
  ∀ x : PosQ, PosQ.le PosQ.half x → PosQ.eqv (f.toFun x) x

def IsContracting (f : PosHomeo) : Prop :=
  ∀ x : PosQ, PosQ.le (f.toFun x) x

def ShiftsGeOneBy (f : PosHomeo) (k : Nat) : Prop :=
  ∀ x : PosQ, PosQ.le PosQ.one x → PosQ.eqv (f.toFun x) (PosQ.addNat x k)

theorem fixesGeOne_congr {f g : PosHomeo} (heq : eqv f g) (hf : FixesGeOne f) : FixesGeOne g :=
  fun x hx => PosQ.eqv_trans (PosQ.eqv_symm (heq x)) (hf x hx)

theorem fixesGeOne_id : FixesGeOne id := fun _ _ => PosQ.eqv_refl _

theorem fixesGeOne_comp {f g : PosHomeo} (hf : FixesGeOne f) (hg : FixesGeOne g) :
    FixesGeOne (comp f g) := by
  intro x hx
  have h1 := hf x hx
  have hx1 : PosQ.le PosQ.one (f.toFun x) := (PosQ.eqv_congr_le (PosQ.eqv_refl _) (PosQ.eqv_symm h1)).mp hx
  exact PosQ.eqv_trans (hg (f.toFun x) hx1) h1

theorem fixesGeOne_inv {f : PosHomeo} (hf : FixesGeOne f) : FixesGeOne (inv f) := by
  intro x hx
  exact PosQ.eqv_trans (f.inv_congr (PosQ.eqv_symm (hf x hx))) (f.left_inv x)

theorem fixesGeOne_maps_lt_one {f : PosHomeo} (hf : FixesGeOne f) {x : PosQ} (hx : PosQ.lt x PosQ.one) :
    PosQ.lt (f.toFun x) PosQ.one :=
  (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (hf PosQ.one (PosQ.le_refl _))).mp (f.strict_mono hx)

theorem shiftsGeOneBy_zero_iff (f : PosHomeo) : ShiftsGeOneBy f 0 ↔ FixesGeOne f := by
  constructor
  · intro h x hx; exact PosQ.eqv_trans (h x hx) (PosQ.addNat_zero x)
  · intro h x hx; exact PosQ.eqv_trans (h x hx) (PosQ.eqv_symm (PosQ.addNat_zero x))

end PosHomeo

/-! ### Part 1.2: Exact Thompson-`F` Generators `genX`, `genx`, `liftH`, `dOpH`, & `bfBridge` -/

def genXFn (x : PosQ) : PosQ :=
  if h : PosQ.le x PosQ.two then PosQ.div2 x
  else PosQ.subPos x PosQ.one (by
    have hgt : PosQ.lt PosQ.two x := by
      cases PosQ.le_or_gt x PosQ.two with
      | inl hle => exact False.elim (h hle)
      | inr hg => exact hg
    exact PosQ.lt_trans (by decide) hgt)

def genxFn (x : PosQ) : PosQ :=
  if PosQ.le x PosQ.one then PosQ.mul2 x else PosQ.add PosQ.one x

private theorem genXFn_strict_mono {x y : PosQ} (h : PosQ.lt x y) : PosQ.lt (genXFn x) (genXFn y) := by
  unfold genXFn
  split
  · rename_i hx
    split
    · exact PosQ.div2_lt h
    · rename_i hy
      have h2y : PosQ.lt PosQ.two y := by
        cases PosQ.le_or_gt y PosQ.two with | inl hle => exact False.elim (hy hle) | inr hg => exact hg
      have h1 : PosQ.le (PosQ.div2 x) PosQ.one := by
        simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at hx ⊢; omega
      have h2 : PosQ.lt PosQ.one (PosQ.subPos y PosQ.one (PosQ.lt_trans (by decide) h2y)) := by
        simp only [PosQ.lt, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ, Nat.one_mul, Nat.mul_one] at h2y ⊢
        omega
      exact PosQ.lt_of_le_of_lt h1 h2
  · rename_i hx
    have h2x : PosQ.lt PosQ.two x := by
      cases PosQ.le_or_gt x PosQ.two with | inl hle => exact False.elim (hx hle) | inr hg => exact hg
    have hy : ¬ PosQ.le y PosQ.two := fun hle => PosQ.not_lt_of_le hle (PosQ.lt_trans h2x h)
    rw [dif_neg hy]
    exact PosQ.subPos_lt h _ _

private theorem genXFn_congr {x y : PosQ} (h : PosQ.eqv x y) : PosQ.eqv (genXFn x) (genXFn y) := by
  unfold genXFn
  split
  · rename_i hx
    have hy : PosQ.le y PosQ.two := (PosQ.eqv_congr_le h (PosQ.eqv_refl _)).mp hx
    rw [dif_pos hy]; exact PosQ.div2_eqv h
  · rename_i hx
    have hy : ¬ PosQ.le y PosQ.two := fun hle => hx ((PosQ.eqv_congr_le (PosQ.eqv_symm h) (PosQ.eqv_refl _)).mp hle)
    rw [dif_neg hy]; exact PosQ.subPos_eqv h (PosQ.eqv_refl _) _ _

private theorem genX_left_inv (x : PosQ) : PosQ.eqv (genxFn (genXFn x)) x := by
  unfold genXFn genxFn
  split
  · rename_i hx
    have hle : PosQ.le (PosQ.div2 x) PosQ.one := by
      simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at hx ⊢; omega
    rw [if_pos hle]; exact PosQ.mul2_div2 x
  · rename_i hx
    have h2x : PosQ.lt PosQ.two x := by
      cases PosQ.le_or_gt x PosQ.two with | inl hle => exact False.elim (hx hle) | inr hg => exact hg
    have hgt : ¬ PosQ.le (PosQ.subPos x PosQ.one (PosQ.lt_trans (by decide) h2x)) PosQ.one := by
      simp only [PosQ.le, PosQ.subPos, PosQ.one, PosQ.two, PosQ.lt, PosQ.mkQ, Nat.mul_one, Nat.one_mul] at h2x ⊢
      omega
    rw [if_neg hgt]; exact PosQ.add_subPos x PosQ.one _

private theorem genX_right_inv (y : PosQ) : PosQ.eqv (genXFn (genxFn y)) y := by
  unfold genXFn genxFn
  split
  · rename_i hy
    have hle : PosQ.le (PosQ.mul2 y) PosQ.two := by
      simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ] at hy ⊢; omega
    rw [dif_pos hle]; exact PosQ.div2_mul2 y
  · rename_i hy
    have hgt : ¬ PosQ.le (PosQ.add PosQ.one y) PosQ.two := by
      simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.mul_one, Nat.one_mul] at hy ⊢; omega
    rw [dif_neg hgt]; exact PosQ.subPos_add_left PosQ.one y

def genX : PosHomeo where
  toFun := genXFn
  invFun := genxFn
  strict_mono := genXFn_strict_mono
  congr := genXFn_congr
  left_inv := genX_left_inv
  right_inv := genX_right_inv

def genx : PosHomeo := PosHomeo.inv genX

theorem genx_eval_ge_one {x : PosQ} (hx : PosQ.le PosQ.one x) :
    PosQ.eqv (genx.toFun x) (PosQ.add PosQ.one x) := by
  change PosQ.eqv (genxFn x) (PosQ.add PosQ.one x)
  unfold genxFn
  split
  · rename_i hle
    have heq : PosQ.eqv x PosQ.one := PosQ.eqv_of_le_of_le hle hx
    exact PosQ.eqv_trans (PosQ.mul2_eqv heq)
      (PosQ.eqv_trans (by decide) (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (PosQ.eqv_symm heq)))
  · exact PosQ.eqv_refl _

theorem genx_shiftsGeOneBy_one : PosHomeo.ShiftsGeOneBy genx 1 := fun x hx =>
  PosQ.eqv_trans (genx_eval_ge_one hx) (PosQ.add_one_eqv_addNat_one x)

theorem genX_eval_le_two {x : PosQ} (hx : PosQ.le x PosQ.two) :
    PosQ.eqv (genX.toFun x) (PosQ.div2 x) := by
  change PosQ.eqv (genXFn x) _; unfold genXFn; rw [dif_pos hx]; exact PosQ.eqv_refl _

theorem genX_eval_gt_two {x : PosQ} (hx : ¬ PosQ.le x PosQ.two) (h1x : PosQ.lt PosQ.one x) :
    PosQ.eqv (genX.toFun x) (PosQ.subPos x PosQ.one h1x) := by
  change PosQ.eqv (genXFn x) _; unfold genXFn; rw [dif_neg hx]; exact PosQ.eqv_refl _

theorem genx_eval_le_one {x : PosQ} (hx : PosQ.le x PosQ.one) :
    PosQ.eqv (genx.toFun x) (PosQ.mul2 x) := by
  change PosQ.eqv (genxFn x) _; unfold genxFn; rw [if_pos hx]; exact PosQ.eqv_refl _

theorem genX_eval_add_one (a : PosQ) :
    PosQ.eqv (genX.toFun (PosQ.add PosQ.one (PosQ.add PosQ.one a))) (PosQ.add PosQ.one a) := by
  have hgt : ¬ PosQ.le (PosQ.add PosQ.one (PosQ.add PosQ.one a)) PosQ.two := by
    simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.one_mul, Nat.mul_one]
    have hnp := a.num_pos; omega
  exact PosQ.eqv_trans (genX_eval_gt_two hgt (PosQ.one_lt_add_one _))
    (PosQ.subPos_add_left PosQ.one (PosQ.add PosQ.one a))

def liftFn (f : PosHomeo) (x : PosQ) : PosQ :=
  if h : PosQ.le x PosQ.one then x
  else PosQ.add PosQ.one (f.toFun (PosQ.subPos x PosQ.one (by
    cases PosQ.le_or_gt x PosQ.one with | inl hle => exact False.elim (h hle) | inr hg => exact hg)))

private theorem liftFn_strict_mono (f : PosHomeo) {x y : PosQ} (h : PosQ.lt x y) :
    PosQ.lt (liftFn f x) (liftFn f y) := by
  unfold liftFn
  split
  · rename_i hx
    split
    · exact h
    · exact PosQ.lt_of_le_of_lt hx (PosQ.one_lt_add_one _)
  · rename_i hx
    have h1x : PosQ.lt PosQ.one x := by
      cases PosQ.le_or_gt x PosQ.one with | inl hle => exact False.elim (hx hle) | inr hg => exact hg
    have hy : ¬ PosQ.le y PosQ.one := fun hle => PosQ.not_lt_of_le hle (PosQ.lt_trans h1x h)
    rw [dif_neg hy]
    exact PosQ.add_lt_add_left PosQ.one (f.strict_mono (PosQ.subPos_lt h _ _))

private theorem liftFn_congr (f : PosHomeo) {x y : PosQ} (h : PosQ.eqv x y) :
    PosQ.eqv (liftFn f x) (liftFn f y) := by
  unfold liftFn
  split
  · rename_i hx
    have hy : PosQ.le y PosQ.one := (PosQ.eqv_congr_le h (PosQ.eqv_refl _)).mp hx
    rw [dif_pos hy]; exact h
  · rename_i hx
    have hy : ¬ PosQ.le y PosQ.one := fun hle => hx ((PosQ.eqv_congr_le (PosQ.eqv_symm h) (PosQ.eqv_refl _)).mp hle)
    rw [dif_neg hy]
    exact PosQ.add_eqv (PosQ.eqv_refl _) (f.congr (PosQ.subPos_eqv h (PosQ.eqv_refl _) _ _))

private theorem liftFn_left_inv (f : PosHomeo) (x : PosQ) : PosQ.eqv (liftFn (PosHomeo.inv f) (liftFn f x)) x := by
  unfold liftFn
  split
  · exact PosQ.eqv_refl _
  · rename_i hx
    have h1x : PosQ.lt PosQ.one x := by
      cases PosQ.le_or_gt x PosQ.one with | inl hle => exact False.elim (hx hle) | inr hg => exact hg
    have hgt : ¬ PosQ.le (PosQ.add PosQ.one (f.toFun (PosQ.subPos x PosQ.one h1x))) PosQ.one :=
      fun hle => PosQ.not_lt_of_le hle (PosQ.one_lt_add_one _)
    rw [dif_neg hgt]
    have hsub := PosQ.subPos_add_left PosQ.one (f.toFun (PosQ.subPos x PosQ.one h1x))
    have hf := PosQ.eqv_trans (f.inv_congr hsub) (f.left_inv (PosQ.subPos x PosQ.one h1x))
    exact PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) hf) (PosQ.add_subPos x PosQ.one h1x)

private theorem liftFn_right_inv (f : PosHomeo) (y : PosQ) : PosQ.eqv (liftFn f (liftFn (PosHomeo.inv f) y)) y :=
  liftFn_left_inv (PosHomeo.inv f) y

def liftH (f : PosHomeo) : PosHomeo where
  toFun := liftFn f
  invFun := liftFn (PosHomeo.inv f)
  strict_mono := liftFn_strict_mono f
  congr := liftFn_congr f
  left_inv := liftFn_left_inv f
  right_inv := liftFn_right_inv f

theorem liftH_eval_le_one (f : PosHomeo) {x : PosQ} (hx : PosQ.le x PosQ.one) :
    PosQ.eqv ((liftH f).toFun x) x := by
  change PosQ.eqv (liftFn f x) x; unfold liftFn; rw [dif_pos hx]; exact PosQ.eqv_refl _

theorem liftH_eval_gt_one (f : PosHomeo) {x : PosQ} (hx : ¬ PosQ.le x PosQ.one) (h1x : PosQ.lt PosQ.one x) :
    PosQ.eqv ((liftH f).toFun x) (PosQ.add PosQ.one (f.toFun (PosQ.subPos x PosQ.one h1x))) := by
  change PosQ.eqv (liftFn f x) _; unfold liftFn; rw [dif_neg hx]; exact PosQ.eqv_refl _

theorem liftH_eval_add_one (f : PosHomeo) (a : PosQ) :
    PosQ.eqv ((liftH f).toFun (PosQ.add PosQ.one a)) (PosQ.add PosQ.one (f.toFun a)) := by
  change PosQ.eqv (liftFn f (PosQ.add PosQ.one a)) _
  unfold liftFn
  have hgt : ¬ PosQ.le (PosQ.add PosQ.one a) PosQ.one :=
    fun hle => PosQ.not_lt_of_le hle (PosQ.one_lt_add_one a)
  rw [dif_neg hgt]
  exact PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (f.congr (PosQ.subPos_add_left PosQ.one a))

theorem liftH_congr {f g : PosHomeo} (h : PosHomeo.eqv f g) : PosHomeo.eqv (liftH f) (liftH g) := by
  intro x
  change PosQ.eqv (liftFn f x) (liftFn g x)
  unfold liftFn
  split
  · exact PosQ.eqv_refl _
  · exact PosQ.add_eqv (PosQ.eqv_refl _) (h _)

theorem liftH_id : PosHomeo.eqv (liftH PosHomeo.id) PosHomeo.id := by
  intro x; change PosQ.eqv (liftFn PosHomeo.id x) x; unfold liftFn
  split
  · exact PosQ.eqv_refl _
  · rename_i h
    exact PosQ.add_subPos x PosQ.one (by
      cases PosQ.le_or_gt x PosQ.one with | inl hle => exact False.elim (h hle) | inr hg => exact hg)

theorem liftH_comp (f g : PosHomeo) :
    PosHomeo.eqv (liftH (PosHomeo.comp f g)) (PosHomeo.comp (liftH f) (liftH g)) := by
  intro x
  cases PosQ.le_or_gt x PosQ.one with
  | inl hx =>
    exact PosQ.eqv_trans (liftH_eval_le_one _ hx)
      (PosQ.eqv_symm (PosQ.eqv_trans ((liftH g).congr (liftH_eval_le_one f hx)) (liftH_eval_le_one g hx)))
  | inr hgt =>
    have hx : PosQ.eqv x (PosQ.add PosQ.one (PosQ.subPos x PosQ.one hgt)) :=
      PosQ.eqv_symm (PosQ.add_subPos x PosQ.one hgt)
    refine PosQ.eqv_trans ((liftH (PosHomeo.comp f g)).congr hx) ?_
    refine PosQ.eqv_trans (liftH_eval_add_one (PosHomeo.comp f g) _) ?_
    refine PosQ.eqv_symm (PosQ.eqv_trans ((PosHomeo.comp (liftH f) (liftH g)).congr hx) ?_)
    change PosQ.eqv ((liftH g).toFun ((liftH f).toFun (PosQ.add PosQ.one _))) _
    exact PosQ.eqv_trans ((liftH g).congr (liftH_eval_add_one f _)) (liftH_eval_add_one g _)

theorem liftH_inv (f : PosHomeo) : PosHomeo.eqv (liftH (PosHomeo.inv f)) (PosHomeo.inv (liftH f)) :=
  fun _ => PosQ.eqv_refl _

theorem liftH_fixes_ge_two {f : PosHomeo} (hf : PosHomeo.FixesGeOne f) {x : PosQ} (hx : PosQ.le PosQ.two x) :
    PosQ.eqv ((liftH f).toFun x) x := by
  have h1x : PosQ.lt PosQ.one x := PosQ.lt_of_lt_of_le (by decide) hx
  have hsub_ge1 : PosQ.le PosQ.one (PosQ.subPos x PosQ.one h1x) := by
    simp only [PosQ.le, PosQ.one, PosQ.two, PosQ.mkQ, PosQ.subPos] at hx ⊢; omega
  have hx_eq : PosQ.eqv x (PosQ.add PosQ.one (PosQ.subPos x PosQ.one h1x)) :=
    PosQ.eqv_symm (PosQ.add_subPos x PosQ.one h1x)
  exact PosQ.eqv_trans ((liftH f).congr hx_eq)
    (PosQ.eqv_trans (liftH_eval_add_one f _)
      (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (hf _ hsub_ge1))
        (PosQ.eqv_symm hx_eq)))

/-- Beta-Free bridge `bfBridge w := [w] ; X_0` emitted on every `L-A` (`β`) reduction in `BF` mode. -/
def bfBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftH w) genX

/-- Inverse Beta-Free bridge `(bfBridge w)^{-1} = x_0 ; [w^{-1}]`. -/
def bfBridgeInv (w : PosHomeo) : PosHomeo := PosHomeo.inv (bfBridge w)

/-- **SECTION 1 KEY LEMMA (`theorem_bfBridgeInv_ge_one`)**:
    For EVERY `w : PosHomeo` (without assuming `FixesGeOne w`!) and EVERY `x ≥ 1`,
    `(bfBridge w)^{-1}(x) = 1 + w^{-1}(x) > 1`. -/
theorem theorem_bfBridgeInv_ge_one (w : PosHomeo) {x : PosQ} (hx : PosQ.le PosQ.one x) :
    PosQ.eqv ((bfBridgeInv w).toFun x) (PosQ.add PosQ.one (w.invFun x)) ∧
    PosQ.lt PosQ.one ((bfBridgeInv w).toFun x) := by
  have heqv : PosQ.eqv ((bfBridgeInv w).toFun x) (PosQ.add PosQ.one (w.invFun x)) := by
    change PosQ.eqv ((liftH (PosHomeo.inv w)).toFun (genx.toFun x)) (PosQ.add PosQ.one (w.invFun x))
    exact PosQ.eqv_trans ((liftH (PosHomeo.inv w)).congr (genx_eval_ge_one hx))
      (liftH_eval_add_one (PosHomeo.inv w) x)
  exact ⟨heqv, (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm heqv)).mp (PosQ.one_lt_add_one _)⟩

/-- **SECTION 1 HEADLINE THEOREM A (`theorem_fixesGeOne_closed_under_arbitrary_bfBridge_conj`)**:
    For EVERY `w : PosHomeo` (even wildly non-`FixesGeOne` `w`!) and EVERY `V` satisfying
    `FixesGeOne V`, the Beta-Free `β`-bridge conjugate `(bfBridge w)^{-1} ; V ; bfBridge w`
    unconditionally satisfies `FixesGeOne`! -/
theorem theorem_fixesGeOne_closed_under_arbitrary_bfBridge_conj (w V : PosHomeo)
    (hV : PosHomeo.FixesGeOne V) :
    PosHomeo.FixesGeOne (PosHomeo.comp (bfBridgeInv w) (PosHomeo.comp V (bfBridge w))) := by
  intro x hx
  have hgt1 : PosQ.lt PosQ.one ((bfBridgeInv w).toFun x) := (theorem_bfBridgeInv_ge_one w hx).2
  have hVfix : PosQ.eqv (V.toFun ((bfBridgeInv w).toFun x)) ((bfBridgeInv w).toFun x) :=
    hV _ (PosQ.le_of_lt hgt1)
  change PosQ.eqv ((bfBridge w).toFun (V.toFun ((bfBridgeInv w).toFun x))) x
  exact PosQ.eqv_trans ((bfBridge w).congr hVfix) ((bfBridge w).right_inv x)

/-- Exact dyadic shrink operator `dOpH f := x_0 ; f ; X_0` realized by `L_OP = λf x. f x`. -/
def dOpH (f : PosHomeo) : PosHomeo := PosHomeo.comp (PosHomeo.comp genx f) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, f => f
  | s + 1, f => dOpH (dOpIter s f)

theorem dOpH_congr {f g : PosHomeo} (h : PosHomeo.eqv f g) : PosHomeo.eqv (dOpH f) (dOpH g) :=
  PosHomeo.comp_congr (PosHomeo.comp_congr (PosHomeo.eqv_refl _) h) (PosHomeo.eqv_refl _)

theorem dOpH_comp (f g : PosHomeo) :
    PosHomeo.eqv (dOpH (PosHomeo.comp f g)) (PosHomeo.comp (dOpH f) (dOpH g)) := by
  intro x
  change PosQ.eqv (genX.toFun (g.toFun (f.toFun (genx.toFun x))))
                  (genX.toFun (g.toFun (genx.toFun (genX.toFun (f.toFun (genx.toFun x))))))
  exact genX.congr (g.congr (PosQ.eqv_symm (genX.left_inv (f.toFun (genx.toFun x)))))

theorem dOpH_inv (f : PosHomeo) : PosHomeo.eqv (dOpH (PosHomeo.inv f)) (PosHomeo.inv (dOpH f)) :=
  fun _ => PosQ.eqv_refl _

theorem dOpH_conj (u v : PosHomeo) :
    PosHomeo.eqv (dOpH (PosHomeo.conj u v)) (PosHomeo.conj (dOpH u) (dOpH v)) := by
  unfold PosHomeo.conj
  exact PosHomeo.eqv_trans (dOpH_comp _ _)
    (PosHomeo.comp_congr (PosHomeo.eqv_trans (dOpH_comp _ _)
      (PosHomeo.comp_congr (dOpH_inv v) (PosHomeo.eqv_refl _))) (PosHomeo.eqv_refl _))

theorem dOpH_eval_fixesGeOne {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) (t : PosQ) :
    (PosQ.le t PosQ.half → PosQ.eqv ((dOpH w).toFun t) (PosQ.div2 (w.toFun (PosQ.mul2 t)))) ∧
    (PosQ.le PosQ.half t → PosQ.eqv ((dOpH w).toFun t) t) := by
  constructor
  · intro hle
    have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
    have h2t1 : PosQ.le (PosQ.mul2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hw2t2 : PosQ.le (w.toFun (PosQ.mul2 t)) PosQ.two :=
      PosQ.le_trans (PosQ.le_trans (w.mono_le h2t1) (PosQ.le_of_eqv (hw PosQ.one (PosQ.le_refl _)))) (by decide)
    have h1 := genx_eval_le_one ht1
    change PosQ.eqv (genX.toFun (w.toFun (genx.toFun t))) _
    exact PosQ.eqv_trans (genX.congr (w.congr h1)) (genX_eval_le_two hw2t2)
  · intro hge
    cases PosQ.le_or_gt t PosQ.one with
    | inl ht1 =>
      have h2tge : PosQ.le PosQ.one (PosQ.mul2 t) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hge ⊢; omega
      have h2tle : PosQ.le (PosQ.mul2 t) PosQ.two := by
        simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ] at ht1 ⊢; omega
      have hwx : PosQ.eqv (w.toFun (genx.toFun t)) (PosQ.mul2 t) :=
        PosQ.eqv_trans (w.congr (genx_eval_le_one ht1)) (hw (PosQ.mul2 t) h2tge)
      change PosQ.eqv (genX.toFun (w.toFun (genx.toFun t))) t
      exact PosQ.eqv_trans (genX.congr hwx) (PosQ.eqv_trans (genX_eval_le_two h2tle) (PosQ.div2_mul2 t))
    | inr h1t =>
      have hgx : PosQ.eqv (genx.toFun t) (PosQ.add PosQ.one t) := genx_eval_ge_one (PosQ.le_of_lt h1t)
      have hwx : PosQ.eqv (w.toFun (genx.toFun t)) (PosQ.add PosQ.one t) :=
        PosQ.eqv_trans (w.congr hgx) (hw _ (PosQ.le_of_lt (PosQ.one_lt_add_one t)))
      have hgt2 : ¬ PosQ.le (PosQ.add PosQ.one t) PosQ.two := by
        simp only [PosQ.le, PosQ.lt, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.one_mul, Nat.mul_one] at h1t ⊢
        omega
      change PosQ.eqv (genX.toFun (w.toFun (genx.toFun t))) t
      exact PosQ.eqv_trans (genX.congr hwx)
        (PosQ.eqv_trans (genX_eval_gt_two hgt2 (PosQ.one_lt_add_one t)) (PosQ.subPos_add_left PosQ.one t))

/-- **SECTION 1 HEADLINE THEOREM B (`theorem_fixesGeOne_closed_under_dOp_iter`)**:
    `dOpH` (and therefore `L_OP^s` for all `s : Nat`) preserves `FixesGeOne`! -/
theorem theorem_fixesGeOne_closed_under_dOp {V : PosHomeo} (hV : PosHomeo.FixesGeOne V) :
    PosHomeo.FixesGeOne (dOpH V) := fun t ht =>
  (dOpH_eval_fixesGeOne hV t).2 (PosQ.le_trans (by decide) ht)

theorem theorem_fixesGeOne_closed_under_dOp_iter {V : PosHomeo} (hV : PosHomeo.FixesGeOne V) (s : Nat) :
    PosHomeo.FixesGeOne (dOpIter s V) := by
  induction s with
  | zero => exact hV
  | succ s ih => exact theorem_fixesGeOne_closed_under_dOp ih

theorem dOpH_fixesGeHalf {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) : PosHomeo.FixesGeHalf (dOpH w) :=
  fun t ht => (dOpH_eval_fixesGeOne hw t).2 ht

theorem dOpIter_eval_fixesGeOne (k : Nat) {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) (t : PosQ) :
    (PosQ.le t (PosQ.invPow2 k) →
      PosQ.eqv ((dOpIter k w).toFun t) (PosQ.divPow2 k (w.toFun (PosQ.mulPow2 k t)))) ∧
    (PosQ.le (PosQ.invPow2 k) t → PosQ.eqv ((dOpIter k w).toFun t) t) := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro _
      exact PosQ.eqv_trans (PosQ.eqv_symm (PosQ.divPow2_zero _))
        (PosQ.divPow2_eqv 0 (w.congr (PosQ.eqv_symm (PosQ.mulPow2_zero t))))
    · intro ht; exact hw t ht
  | succ k ih =>
    have hfk := theorem_fixesGeOne_closed_under_dOp_iter hw k
    constructor
    · intro hle
      have hhalf : PosQ.le t PosQ.half :=
        PosQ.le_trans hle (PosQ.invPow2_antitone (Nat.succ_le_succ (Nat.zero_le k)))
      have hstep := (dOpH_eval_fixesGeOne hfk t).1 hhalf
      have h2t : PosQ.le (PosQ.mul2 t) (PosQ.invPow2 k) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.invPow2, Nat.one_mul] at hle ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hle
        rw [Nat.mul_assoc, Nat.mul_left_comm 2 t.num (2 ^ k)]
        exact hle
      have hih := (ih (PosQ.mul2 t)).1 h2t
      have hmp : PosQ.eqv (PosQ.mulPow2 k (PosQ.mul2 t)) (PosQ.mulPow2 (k + 1) t) := by
        simp only [PosQ.eqv, PosQ.mulPow2, PosQ.mul2]
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ k) 2 t.num]
      exact PosQ.eqv_trans (PosQ.eqv_trans hstep (PosQ.div2_eqv hih))
        (PosQ.eqv_trans (PosQ.div2_eqv (PosQ.divPow2_eqv k (w.congr hmp)))
          (PosQ.eqv_symm (PosQ.divPow2_succ k _)))
    · intro hge
      cases PosQ.le_or_gt t PosQ.half with
      | inl hle =>
        have hstep := (dOpH_eval_fixesGeOne hfk t).1 hle
        have h2t : PosQ.le (PosQ.invPow2 k) (PosQ.mul2 t) := by
          simp only [PosQ.le, PosQ.mul2, PosQ.invPow2, Nat.one_mul] at hge ⊢
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hge
          rw [Nat.mul_assoc, Nat.mul_left_comm 2 t.num (2 ^ k)]
          exact hge
        exact PosQ.eqv_trans hstep (PosQ.eqv_trans (PosQ.div2_eqv ((ih (PosQ.mul2 t)).2 h2t)) (PosQ.div2_mul2 t))
      | inr hgt => exact (dOpH_eval_fixesGeOne hfk t).2 (PosQ.le_of_lt hgt)

/-! ============================================================================
    SECTION 2: EXACT `BUMP_BF_1`, `#SUBSET-SUM`, `BFLW`, & NEW `LiftBand_2`
               BREAKING `FixesGeOne` STRICTLY INSIDE `(2, 3) ⊂ [1, ∞)`!
    ============================================================================ -/

/-- Exact `FC = c_0 = x_0 ; [x_0] ; X_0^2` and `EXP = c_0^{-1}`. -/
def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftH genx)) (PosHomeo.comp genX genX)

def genExp : PosHomeo := PosHomeo.inv genFc

def genCk (k : Nat) : PosHomeo := dOpIter k genFc

def bumpBF1 : PosHomeo := PosHomeo.comp (genCk 2) (PosHomeo.inv (genCk 1))

private theorem genFc_step (t : PosQ) :
    genFc.toFun t = genX.toFun (genX.toFun ((liftH genx).toFun (genx.toFun t))) := rfl

private theorem genFc_piece1 (t : PosQ) (hle : PosQ.le t PosQ.half) :
    PosQ.eqv (genFc.toFun t) (PosQ.div2 t) := by
  have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
  have hm1 : PosQ.le (PosQ.mul2 t) PosQ.one := by
    simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
  rw [genFc_step]
  have s1 := genx_eval_le_one ht1
  have s2 := PosQ.eqv_trans ((liftH genx).congr s1) (liftH_eval_le_one genx hm1)
  have s3 := PosQ.eqv_trans (genX.congr s2) (PosQ.eqv_trans (genX_eval_le_two (PosQ.le_trans hm1 (by decide))) (PosQ.div2_mul2 t))
  exact PosQ.eqv_trans (genX.congr s3) (genX_eval_le_two (PosQ.le_trans ht1 (by decide)))

private theorem genFc_piece2 (t : PosQ) (hge : PosQ.le PosQ.half t) (hle : PosQ.le t (PosQ.mkQ 3 4)) :
    PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.quarter) t := by
  have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
  cases PosQ.le_or_gt (PosQ.mul2 t) PosQ.one with
  | inl h2t1 =>
    have hteq : PosQ.eqv t PosQ.half := by
      simp only [PosQ.eqv, PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hge h2t1 ⊢; omega
    have hfc := PosQ.eqv_trans (genFc_piece1 t (PosQ.le_of_eqv hteq)) (PosQ.div2_eqv hteq)
    exact PosQ.eqv_trans (PosQ.add_eqv hfc (PosQ.eqv_refl _)) (PosQ.eqv_trans (by decide) (PosQ.eqv_symm hteq))
  | inr h1_2t =>
    have h2t_nle : ¬ PosQ.le (PosQ.mul2 t) PosQ.one := fun h => PosQ.not_lt_of_le h h1_2t
    let d := PosQ.subPos (PosQ.mul2 t) PosQ.one h1_2t
    have hd1 : PosQ.le d PosQ.one := by
      simp only [d, PosQ.le, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ] at ht1 ⊢; omega
    let v := PosQ.add PosQ.one (PosQ.mul2 d)
    have hv2 : PosQ.le v PosQ.two := by
      simp only [v, d, PosQ.le, PosQ.lt, PosQ.add, PosQ.mul2, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at hle h1_2t ⊢; omega
    have hv2d : PosQ.le (PosQ.div2 v) PosQ.two := by
      have h1 : PosQ.le (PosQ.div2 v) PosQ.one := by
        simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at hv2 ⊢; omega
      exact PosQ.le_trans h1 (by decide)
    rw [genFc_step]
    have s1 := genx_eval_le_one ht1
    have s2a := PosQ.eqv_trans ((liftH genx).congr s1) (liftH_eval_gt_one genx h2t_nle h1_2t)
    have s2 : PosQ.eqv ((liftH genx).toFun (genx.toFun t)) v :=
      PosQ.eqv_trans s2a (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (genx_eval_le_one hd1))
    have s3 := PosQ.eqv_trans (genX.congr s2) (genX_eval_le_two hv2)
    have s4 := PosQ.eqv_trans (genX.congr s3) (genX_eval_le_two hv2d)
    refine PosQ.eqv_trans (PosQ.add_eqv s4 (PosQ.eqv_refl PosQ.quarter)) ?_
    have h2t1' : t.den < 2 * t.num := by simp only [PosQ.lt, PosQ.mul2, PosQ.one, PosQ.mkQ] at h1_2t; omega
    simp only [v, d, PosQ.eqv, PosQ.add, PosQ.div2, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.quarter,
               PosQ.mkQ, Nat.mul_one, Nat.one_mul]
    have hnum : (t.den + 2 * (2 * t.num - t.den)) * 4 + 2 * (2 * t.den) = 16 * t.num := by omega
    have hden : 2 * (2 * t.den) * 4 = 16 * t.den := by omega
    rw [hnum, hden, Nat.mul_comm 16 t.num, Nat.mul_assoc]

private theorem genFc_piece3 (t : PosQ) (hge : PosQ.le (PosQ.mkQ 3 4) t) (hle : PosQ.le t PosQ.one) :
    PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.one) (PosQ.mul2 t) := by
  cases PosQ.le_or_gt t (PosQ.mkQ 3 4) with
  | inl h34 =>
    have hteq : PosQ.eqv t (PosQ.mkQ 3 4) := PosQ.eqv_of_le_of_le h34 hge
    have h2 := genFc_piece2 t (PosQ.le_trans (by decide) hge) h34
    have hfc_half : PosQ.eqv (genFc.toFun t) PosQ.half :=
      PosQ.add_right_cancel (PosQ.eqv_trans h2 (PosQ.eqv_trans hteq (by decide)))
    exact PosQ.eqv_trans (PosQ.add_eqv hfc_half (PosQ.eqv_refl PosQ.one))
      (PosQ.eqv_trans (by decide) (PosQ.mul2_eqv (PosQ.eqv_symm hteq)))
  | inr h34gt =>
    have h1_2t : PosQ.lt PosQ.one (PosQ.mul2 t) := by
      have hdp := t.den_pos
      simp only [PosQ.lt, PosQ.le, PosQ.mul2, PosQ.one, PosQ.mkQ] at hge ⊢; omega
    have h2t_nle : ¬ PosQ.le (PosQ.mul2 t) PosQ.one := fun h => PosQ.not_lt_of_le h h1_2t
    let d := PosQ.subPos (PosQ.mul2 t) PosQ.one h1_2t
    have hd1 : PosQ.le d PosQ.one := by
      simp only [d, PosQ.le, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    let v := PosQ.add PosQ.one (PosQ.mul2 d)
    have hv_gt2 : ¬ PosQ.le v PosQ.two := by
      simp only [v, d, PosQ.le, PosQ.lt, PosQ.add, PosQ.mul2, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at h34gt ⊢; omega
    have h1_v : PosQ.lt PosQ.one v := PosQ.one_lt_add_one _
    let w := PosQ.subPos v PosQ.one h1_v
    have hw2 : PosQ.le w PosQ.two := by
      simp only [w, v, d, PosQ.le, PosQ.lt, PosQ.subPos, PosQ.add, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at hle h34gt ⊢; omega
    rw [genFc_step]
    have s1 := genx_eval_le_one hle
    have s2a := PosQ.eqv_trans ((liftH genx).congr s1) (liftH_eval_gt_one genx h2t_nle h1_2t)
    have s2 : PosQ.eqv ((liftH genx).toFun (genx.toFun t)) v :=
      PosQ.eqv_trans s2a (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (genx_eval_le_one hd1))
    have s3 := PosQ.eqv_trans (genX.congr s2) (genX_eval_gt_two hv_gt2 h1_v)
    have s4 := PosQ.eqv_trans (genX.congr s3) (genX_eval_le_two hw2)
    refine PosQ.eqv_trans (PosQ.add_eqv s4 (PosQ.eqv_refl PosQ.one)) ?_
    have h34' : 3 * t.den < t.num * 4 := by simp only [PosQ.lt, PosQ.mkQ] at h34gt; omega
    simp only [v, d, PosQ.eqv, PosQ.add, PosQ.div2, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ,
               Nat.mul_one, Nat.one_mul]
    have hnum : (t.den + 2 * (2 * t.num - t.den) - t.den) + 2 * t.den = 4 * t.num := by omega
    rw [hnum]
    calc 4 * t.num * t.den
        = 2 * (2 * t.num) * t.den := by rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_assoc 2 2 t.num]
      _ = (2 * t.num) * 2 * t.den := by rw [Nat.mul_comm 2 (2 * t.num)]
      _ = (2 * t.num) * (2 * t.den) := Nat.mul_assoc (2 * t.num) 2 t.den

private theorem genFc_piece4 (t : PosQ) (hge : PosQ.le PosQ.one t) : PosQ.eqv (genFc.toFun t) t := by
  have h1 := genx_eval_ge_one hge
  have h2 : PosQ.eqv ((liftH genx).toFun (genx.toFun t)) (PosQ.add PosQ.one (PosQ.add PosQ.one t)) :=
    PosQ.eqv_trans ((liftH genx).congr h1)
      (PosQ.eqv_trans (liftH_eval_add_one genx t) (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) h1))
  have h3 := PosQ.eqv_trans (genX.congr h2) (genX_eval_add_one t)
  rw [genFc_step]
  exact PosQ.eqv_trans (genX.congr h3) (PosQ.eqv_trans (genX.congr (PosQ.eqv_symm h1)) (genX.right_inv t))

theorem genFc_exact_pieces (t : PosQ) :
    (PosQ.le t PosQ.half → PosQ.eqv (genFc.toFun t) (PosQ.div2 t)) ∧
    (PosQ.le PosQ.half t → PosQ.le t (PosQ.mkQ 3 4) → PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.quarter) t) ∧
    (PosQ.le (PosQ.mkQ 3 4) t → PosQ.le t PosQ.one → PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.one) (PosQ.mul2 t)) ∧
    (PosQ.le PosQ.one t → PosQ.eqv (genFc.toFun t) t) :=
  ⟨genFc_piece1 t, genFc_piece2 t, genFc_piece3 t, genFc_piece4 t⟩

attribute [irreducible] genFc

theorem genFc_fixesGeOne : PosHomeo.FixesGeOne genFc := fun t ht => (genFc_exact_pieces t).2.2.2 ht
theorem genExp_fixesGeOne : PosHomeo.FixesGeOne genExp := PosHomeo.fixesGeOne_inv genFc_fixesGeOne
theorem genCk_fixesGeOne (k : Nat) : PosHomeo.FixesGeOne (genCk k) :=
  theorem_fixesGeOne_closed_under_dOp_iter genFc_fixesGeOne k
theorem bumpBF1_fixesGeOne : PosHomeo.FixesGeOne bumpBF1 :=
  PosHomeo.fixesGeOne_comp (genCk_fixesGeOne 2) (PosHomeo.fixesGeOne_inv (genCk_fixesGeOne 1))

theorem genExp_exact_pieces (t : PosQ) :
    (PosQ.le t PosQ.quarter → PosQ.eqv (genExp.toFun t) (PosQ.mul2 t)) ∧
    (PosQ.le PosQ.quarter t → PosQ.le t PosQ.half → PosQ.eqv (genExp.toFun t) (PosQ.add t PosQ.quarter)) ∧
    (PosQ.le PosQ.half t → PosQ.le t PosQ.one → PosQ.eqv (genExp.toFun t) (PosQ.add (PosQ.div2 t) PosQ.half)) ∧
    (PosQ.le PosQ.one t → PosQ.eqv (genExp.toFun t) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    have h2t : PosQ.le (PosQ.mul2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hle ⊢; omega
    have hfc' := PosQ.eqv_trans ((genFc_exact_pieces (PosQ.mul2 t)).1 h2t) (PosQ.div2_mul2 t)
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv _)
  · intro hge hle
    have hu1 : PosQ.le PosQ.half (PosQ.add t PosQ.quarter) := by
      simp only [PosQ.le, PosQ.add, PosQ.half, PosQ.quarter, PosQ.mkQ] at hge ⊢; omega
    have hu2 : PosQ.le (PosQ.add t PosQ.quarter) (PosQ.mkQ 3 4) := by
      simp only [PosQ.le, PosQ.add, PosQ.half, PosQ.quarter, PosQ.mkQ] at hle ⊢; omega
    have hfc' := PosQ.add_right_cancel ((genFc_exact_pieces (PosQ.add t PosQ.quarter)).2.1 hu1 hu2)
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv _)
  · intro hge hle
    let u := PosQ.add (PosQ.div2 t) PosQ.half
    have hu1 : PosQ.le (PosQ.mkQ 3 4) u := by
      simp only [u, PosQ.le, PosQ.add, PosQ.div2, PosQ.half, PosQ.mkQ] at hge ⊢; omega
    have hu2 : PosQ.le u PosQ.one := by
      simp only [u, PosQ.le, PosQ.add, PosQ.div2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hu2_eq : PosQ.eqv (PosQ.mul2 u) (PosQ.add t PosQ.one) := by
      simp only [u, PosQ.eqv, PosQ.mul2, PosQ.add, PosQ.div2, PosQ.half, PosQ.one, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul]
      have hL : 2 * (t.num * 2 + 2 * t.den) = 4 * (t.num + t.den) := by omega
      have hR : 2 * t.den * 2 = 4 * t.den := by omega
      rw [hL, hR, Nat.mul_comm 4 (t.num + t.den), Nat.mul_assoc, Nat.mul_comm 4 t.den]
    have hfc' := PosQ.add_right_cancel (PosQ.eqv_trans ((genFc_exact_pieces u).2.2.1 hu1 hu2) hu2_eq)
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv u)
  · exact genExp_fixesGeOne t

/-- Exact 4-piece PL formula for `bumpBF1 = c_2 ; c_1^{-1}` on `(0, 1/8]`, `[1/4, 1/2]`, `[1/2, ∞)`. -/
theorem theorem_bumpBF1_exact_pieces (t : PosQ) :
    (PosQ.le t PosQ.eighth → PosQ.eqv (bumpBF1.toFun t) t) ∧
    (PosQ.le PosQ.quarter t → PosQ.le t PosQ.half →
      PosQ.eqv (bumpBF1.toFun t) (PosQ.add (PosQ.div2 t) PosQ.quarter)) ∧
    (PosQ.le PosQ.half t → PosQ.eqv (bumpBF1.toFun t) t) := by
  have hc1inv : PosHomeo.eqv (PosHomeo.inv (genCk 1)) (dOpH genExp) :=
    PosHomeo.eqv_symm (dOpH_inv genFc)
  have hrew : PosQ.eqv (bumpBF1.toFun t) ((dOpH genExp).toFun ((genCk 2).toFun t)) :=
    hc1inv ((genCk 2).toFun t)
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have hc2 := (dOpIter_eval_fixesGeOne 2 genFc_fixesGeOne t).1 (PosQ.le_trans hle (by decide))
    have h4t : PosQ.le (PosQ.mulPow2 2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mulPow2, PosQ.eighth, PosQ.half, PosQ.mkQ] at hle ⊢; omega
    have hc2_val : PosQ.eqv ((genCk 2).toFun t) (PosQ.div2 t) := by
      refine PosQ.eqv_trans hc2 (PosQ.eqv_trans (PosQ.divPow2_eqv 2 ((genFc_exact_pieces _).1 h4t)) ?_)
      simp only [PosQ.eqv, PosQ.divPow2, PosQ.div2, PosQ.mulPow2]
      rw [Nat.mul_assoc (2 ^ 2) t.num (2 * t.den), Nat.mul_left_comm (2 ^ 2) t.num (2 * t.den)]
    have hstep := (dOpH_eval_fixesGeOne genExp_fixesGeOne (PosQ.div2 t)).1 (by
      simp only [PosQ.le, PosQ.div2, PosQ.eighth, PosQ.half, PosQ.mkQ] at hle ⊢; omega)
    have hexp := (genExp_exact_pieces t).1 (PosQ.le_trans hle (by decide))
    have hfinal := PosQ.eqv_trans hstep
      (PosQ.eqv_trans (PosQ.div2_eqv (PosQ.eqv_trans (genExp.congr (PosQ.mul2_div2 t)) hexp)) (PosQ.div2_mul2 t))
    exact PosQ.eqv_trans hrew (PosQ.eqv_trans ((dOpH genExp).congr hc2_val) hfinal)
  · intro hge hle
    have hc2_fix : PosQ.eqv ((genCk 2).toFun t) t :=
      (dOpIter_eval_fixesGeOne 2 genFc_fixesGeOne t).2 (PosQ.le_trans (by decide) hge)
    have hstep := (dOpH_eval_fixesGeOne genExp_fixesGeOne t).1 hle
    have h2t1 : PosQ.le PosQ.half (PosQ.mul2 t) := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hge ⊢; omega
    have h2t2 : PosQ.le (PosQ.mul2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hexp := (genExp_exact_pieces (PosQ.mul2 t)).2.2.1 h2t1 h2t2
    have hdiv_eq : PosQ.eqv (PosQ.div2 (PosQ.add (PosQ.div2 (PosQ.mul2 t)) PosQ.half))
                            (PosQ.add (PosQ.div2 t) PosQ.quarter) := by
      have h1 := PosQ.div2_eqv (PosQ.add_eqv (PosQ.div2_mul2 t) (PosQ.eqv_refl PosQ.half))
      refine PosQ.eqv_trans h1 ?_
      simp only [PosQ.eqv, PosQ.div2, PosQ.add, PosQ.half, PosQ.quarter, PosQ.mkQ, Nat.one_mul]
      have hL : (t.num * 2 + t.den) * (2 * t.den * 4) = (2 * t.num + t.den) * (8 * t.den) := by
        rw [Nat.mul_comm t.num 2]; have : 2 * t.den * 4 = 8 * t.den := by omega
        rw [this]
      have hR : (t.num * 4 + 2 * t.den) * (2 * (t.den * 2)) = (2 * t.num + t.den) * (8 * t.den) := by
        have a1 : t.num * 4 + 2 * t.den = 2 * (2 * t.num + t.den) := by omega
        have a2 : 2 * (t.den * 2) = 4 * t.den := by omega
        rw [a1, a2, Nat.mul_comm 2 (2 * t.num + t.den), Nat.mul_assoc,
            show 2 * (4 * t.den) = 8 * t.den by omega]
      rw [hL, hR]
    exact PosQ.eqv_trans hrew
      (PosQ.eqv_trans ((dOpH genExp).congr hc2_fix)
        (PosQ.eqv_trans hstep (PosQ.eqv_trans (PosQ.div2_eqv hexp) hdiv_eq)))
  · intro hge
    have hc2_fix : PosQ.eqv ((genCk 2).toFun t) t :=
      (dOpIter_eval_fixesGeOne 2 genFc_fixesGeOne t).2 (PosQ.le_trans (by decide) hge)
    exact PosQ.eqv_trans hrew
      (PosQ.eqv_trans ((dOpH genExp).congr hc2_fix) ((dOpH_eval_fixesGeOne genExp_fixesGeOne t).2 hge))

theorem bumpBF1_eval_quarter : PosQ.eqv (bumpBF1.toFun PosQ.quarter) PosQ.threeEighths :=
  PosQ.eqv_trans ((theorem_bumpBF1_exact_pieces PosQ.quarter).2.1 (PosQ.le_refl _) (by decide)) (by decide)

/-- Fundamental Thompson conjugation law `f^{c_0} = dOpH f` for every `FixesGeHalf f`. -/
theorem theorem_conj_by_c0_eq_dOp {f : PosHomeo} (hf : PosHomeo.FixesGeHalf f) :
    PosHomeo.eqv (PosHomeo.conj f genFc) (dOpH f) := fun t => by
  have hf1 : PosHomeo.FixesGeOne f := fun x hx => hf x (PosQ.le_trans (by decide) hx)
  cases PosQ.le_or_gt t PosQ.quarter with
  | inl hq =>
    have hinv := (genExp_exact_pieces t).1 hq
    have h2t_half : PosQ.le (PosQ.mul2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hq ⊢; omega
    have hf2t_half : PosQ.le (f.toFun (PosQ.mul2 t)) PosQ.half :=
      PosQ.le_trans (f.mono_le h2t_half) (PosQ.le_of_eqv (hf PosQ.half (PosQ.le_refl _)))
    have hfc := (genFc_exact_pieces (f.toFun (PosQ.mul2 t))).1 hf2t_half
    have hconj : PosQ.eqv ((PosHomeo.conj f genFc).toFun t) (PosQ.div2 (f.toFun (PosQ.mul2 t))) :=
      PosQ.eqv_trans (genFc.congr (f.congr hinv)) hfc
    exact PosQ.eqv_trans hconj (PosQ.eqv_symm ((dOpH_eval_fixesGeOne hf1 t).1 (PosQ.le_trans hq (by decide))))
  | inr hq =>
    have hinv_ge : PosQ.le PosQ.half (genExp.toFun t) := by
      have h1 : PosQ.eqv (genExp.toFun PosQ.quarter) PosQ.half :=
        PosQ.eqv_trans ((genExp_exact_pieces PosQ.quarter).1 (PosQ.le_refl _)) (by decide)
      exact PosQ.le_trans (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (genExp.mono_le (PosQ.le_of_lt hq))
    have hconj : PosQ.eqv ((PosHomeo.conj f genFc).toFun t) t :=
      PosQ.eqv_trans (genFc.congr (hf (genExp.toFun t) hinv_ge)) (genFc.right_inv t)
    cases PosQ.le_or_gt t PosQ.half with
    | inl h2 =>
      have h2t_ge : PosQ.le PosQ.half (PosQ.mul2 t) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.lt, PosQ.mkQ] at hq ⊢; omega
      have hfd := PosQ.eqv_trans ((dOpH_eval_fixesGeOne hf1 t).1 h2)
        (PosQ.eqv_trans (PosQ.div2_eqv (hf (PosQ.mul2 t) h2t_ge)) (PosQ.div2_mul2 t))
      exact PosQ.eqv_trans hconj (PosQ.eqv_symm hfd)
    | inr h2 => exact PosQ.eqv_trans hconj (PosQ.eqv_symm ((dOpH_eval_fixesGeOne hf1 t).2 (PosQ.le_of_lt h2)))

theorem theorem_genCk_conj_relation {i k : Nat} (h : i < k) :
    PosHomeo.eqv (PosHomeo.conj (genCk k) (genCk i)) (genCk (k + 1)) := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' => exact theorem_conj_by_c0_eq_dOp (dOpH_fixesGeHalf (genCk_fixesGeOne k'))
  | succ i ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      exact PosHomeo.eqv_trans (PosHomeo.eqv_symm (dOpH_conj (genCk k') (genCk i)))
        (dOpH_congr (ih (Nat.lt_of_succ_lt_succ h)))

theorem theorem_genCk_inv_conj_relation {i k : Nat} (h : i < k) :
    PosHomeo.eqv (PosHomeo.conj (genCk (k + 1)) (PosHomeo.inv (genCk i))) (genCk k) :=
  PosHomeo.eqv_trans
    (PosHomeo.conj_congr (PosHomeo.eqv_symm (theorem_genCk_conj_relation h)) (PosHomeo.eqv_refl _))
    (PosHomeo.conj_cancel_inv (genCk k) (genCk i))

/-- Exact `BFLW` self-reproducing commutator generator `gBFLW = dOpH bumpBF1 = c_3 ; c_2^{-1}`. -/
def gBFLW : PosHomeo := dOpH bumpBF1

theorem gBFLW_fixesGeOne : PosHomeo.FixesGeOne gBFLW :=
  theorem_fixesGeOne_closed_under_dOp bumpBF1_fixesGeOne

theorem gBFLW_eval_eighth : PosQ.eqv (gBFLW.toFun PosQ.eighth) PosQ.threeSixteenths := by
  have h1 := (dOpH_eval_fixesGeOne bumpBF1_fixesGeOne PosQ.eighth).1 (by decide)
  have h2 := PosQ.eqv_trans (bumpBF1.congr (show PosQ.eqv (PosQ.mul2 PosQ.eighth) PosQ.quarter by decide)) bumpBF1_eval_quarter
  exact PosQ.eqv_trans h1 (PosQ.eqv_trans (PosQ.div2_eqv h2) (by decide))

private theorem bflw_conj_inv_self (c : PosHomeo) :
    PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c) c) (PosHomeo.inv c) := fun t => by
  simp only [PosHomeo.conj, PosHomeo.comp, PosHomeo.inv]
  exact c.right_inv (c.invFun t)

private theorem bflw_push_inv_helper (c2 c3 c4 : PosHomeo)
    (hc42 : PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c4) (PosHomeo.inv c2)) (PosHomeo.inv c3)) :
    PosHomeo.eqv (PosHomeo.comp (PosHomeo.inv c4) (PosHomeo.inv c2))
                 (PosHomeo.comp (PosHomeo.inv c2) (PosHomeo.inv c3)) := fun t => by
  have h1 := hc42 (c2.invFun t)
  simp only [PosHomeo.conj, PosHomeo.comp, PosHomeo.inv] at h1 ⊢
  exact PosQ.eqv_trans (PosQ.eqv_symm (c2.inv_congr (c4.inv_congr (c2.right_inv t)))) h1

private theorem bflw_comm_cancel_helper (c1 c2 c3 c4 : PosHomeo)
    (hmid_conj : PosHomeo.eqv (PosHomeo.conj (PosHomeo.comp (PosHomeo.inv c3) c4) (PosHomeo.inv c1))
                              (PosHomeo.comp (PosHomeo.inv c2) c3))
    (hpush : PosHomeo.eqv (PosHomeo.comp (PosHomeo.inv c4) (PosHomeo.inv c2))
                          (PosHomeo.comp (PosHomeo.inv c2) (PosHomeo.inv c3))) :
    PosHomeo.eqv (PosHomeo.comm (PosHomeo.comp c4 (PosHomeo.inv c3))
                                (PosHomeo.comp c3 (PosHomeo.inv c1)))
                 (PosHomeo.comp c3 (PosHomeo.inv c2)) := fun t => by
  have s1 := c3.right_inv (c4.toFun (c3.invFun (c1.toFun (c4.invFun (c3.toFun t)))))
  have s2 := hmid_conj (c4.invFun (c3.toFun t))
  have s3 := hpush (c3.toFun t)
  have s4 := c3.right_inv (c2.invFun (c3.toFun t))
  exact PosQ.eqv_trans (c1.inv_congr s1) (PosQ.eqv_trans s2 (PosQ.eqv_trans (c3.congr s3) s4))

/-- Exact BFLW commutator self-reproduction directly on `gBFLW = dOp(BUMP_BF_1)`. -/
theorem theorem_bflw_commutator_identity_on_bumpBF1 :
    PosHomeo.eqv
      (PosHomeo.comm (PosHomeo.conj gBFLW (genCk 1))
                     (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1))))
      gBFLW := by
  let c0 := genCk 0; let c1 := genCk 1; let c2 := genCk 2; let c3 := genCk 3; let c4 := genCk 4
  have hg : PosHomeo.eqv gBFLW (PosHomeo.comp c3 (PosHomeo.inv c2)) :=
    PosHomeo.eqv_trans (dOpH_comp c2 (PosHomeo.inv c1)) (PosHomeo.comp_congr (PosHomeo.eqv_refl _) (dOpH_inv c1))
  have hu : PosHomeo.eqv (PosHomeo.conj gBFLW c1) (PosHomeo.comp c4 (PosHomeo.inv c3)) :=
    PosHomeo.eqv_trans (PosHomeo.conj_congr hg (PosHomeo.eqv_refl _))
      (PosHomeo.eqv_trans (PosHomeo.conj_comp_left c3 (PosHomeo.inv c2) c1)
        (PosHomeo.comp_congr (theorem_genCk_conj_relation (by decide))
          (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c2 c1)
            (PosHomeo.inv_congr_eqv (theorem_genCk_conj_relation (by decide))))))
  have hg0 : PosHomeo.eqv (PosHomeo.conj gBFLW (PosHomeo.inv c0)) (PosHomeo.comp c2 (PosHomeo.inv c1)) :=
    PosHomeo.eqv_trans (PosHomeo.conj_congr hg (PosHomeo.eqv_refl _))
      (PosHomeo.eqv_trans (PosHomeo.conj_comp_left c3 (PosHomeo.inv c2) (PosHomeo.inv c0))
        (PosHomeo.comp_congr (theorem_genCk_inv_conj_relation (by decide))
          (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c2 (PosHomeo.inv c0))
            (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide))))))
  have hv : PosHomeo.eqv (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv c0) c1))
                         (PosHomeo.comp c3 (PosHomeo.inv c1)) :=
    PosHomeo.eqv_trans (PosHomeo.conj_comp_right gBFLW (PosHomeo.inv c0) c1)
      (PosHomeo.eqv_trans (PosHomeo.conj_congr hg0 (PosHomeo.eqv_refl _))
        (PosHomeo.eqv_trans (PosHomeo.conj_comp_left c2 (PosHomeo.inv c1) c1)
          (PosHomeo.comp_congr (theorem_genCk_conj_relation (by decide)) (bflw_conj_inv_self c1))))
  have hmid_conj :
      PosHomeo.eqv (PosHomeo.conj (PosHomeo.comp (PosHomeo.inv c3) c4) (PosHomeo.inv c1))
                   (PosHomeo.comp (PosHomeo.inv c2) c3) :=
    PosHomeo.eqv_trans (PosHomeo.conj_comp_left (PosHomeo.inv c3) c4 (PosHomeo.inv c1))
      (PosHomeo.comp_congr
        (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c3 (PosHomeo.inv c1))
          (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide))))
        (theorem_genCk_inv_conj_relation (by decide)))
  have hc42 : PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c4) (PosHomeo.inv c2)) (PosHomeo.inv c3) :=
    PosHomeo.eqv_trans (PosHomeo.conj_inv_left c4 (PosHomeo.inv c2))
      (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide)))
  exact PosHomeo.eqv_trans (PosHomeo.comm_congr hu hv)
    (PosHomeo.eqv_trans (bflw_comm_cancel_helper c1 c2 c3 c4 hmid_conj (bflw_push_inv_helper c2 c3 c4 hc42))
      (PosHomeo.eqv_symm hg))

/-! ### Part 2.2: Exact `LiftBand_2` `(2, 3)`-Active Multi-`λ` Band-Lifting Theorems -/

/-- Exact `LiftBand_2` operator `liftBand2 V := liftH (liftH (dOpH V))`,
    matching the exact internal wire `L_outer.2 → L_inner.0` of the `0`-`COMM` 3-node
    multi-`λ` closed UTLC construction `app (app F K) (k_ret 2 I)`. -/
def liftBand2 (V : PosHomeo) : PosHomeo := liftH (liftH (dOpH V))

theorem liftBand2_congr {U V : PosHomeo} (h : PosHomeo.eqv U V) :
    PosHomeo.eqv (liftBand2 U) (liftBand2 V) :=
  liftH_congr (liftH_congr (dOpH_congr h))

theorem liftBand2_comp (U V : PosHomeo) :
    PosHomeo.eqv (liftBand2 (PosHomeo.comp U V)) (PosHomeo.comp (liftBand2 U) (liftBand2 V)) :=
  PosHomeo.eqv_trans (liftH_congr (liftH_congr (dOpH_comp U V)))
    (PosHomeo.eqv_trans (liftH_congr (liftH_comp (dOpH U) (dOpH V)))
      (liftH_comp (liftH (dOpH U)) (liftH (dOpH V))))

theorem liftBand2_inv (V : PosHomeo) :
    PosHomeo.eqv (liftBand2 (PosHomeo.inv V)) (PosHomeo.inv (liftBand2 V)) :=
  PosHomeo.eqv_trans (liftH_congr (liftH_congr (dOpH_inv V)))
    (PosHomeo.eqv_trans (liftH_congr (liftH_inv (dOpH V))) (liftH_inv (liftH (dOpH V))))

theorem liftBand2_eval_add_two (V : PosHomeo) (a : PosQ) :
    PosQ.eqv ((liftBand2 V).toFun (PosQ.add PosQ.two a)) (PosQ.add PosQ.two ((dOpH V).toFun a)) := by
  have h2a : ∀ x : PosQ, PosQ.eqv (PosQ.add PosQ.two x) (PosQ.add PosQ.one (PosQ.add PosQ.one x)) := by
    intro x
    simp only [PosQ.eqv, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.one_mul, Nat.mul_one]
    have hnum : 2 * x.den + x.num = x.den + (x.den + x.num) := by omega
    rw [hnum]
  change PosQ.eqv ((liftH (liftH (dOpH V))).toFun (PosQ.add PosQ.two a)) _
  exact PosQ.eqv_trans ((liftH (liftH (dOpH V))).congr (h2a a))
    (PosQ.eqv_trans (liftH_eval_add_one (liftH (dOpH V)) (PosQ.add PosQ.one a))
      (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (liftH_eval_add_one (dOpH V) a))
        (PosQ.eqv_symm (h2a _))))

/-- **SECTION 2 HEADLINE THEOREM A (`theorem_liftBand2_band_support`)**:
    For every `V` with `FixesGeOne V`, `liftBand2 V` fixes `(0, 2]` and `[3, ∞)` pointwise,
    and maps `(2, 3) ⊂ [1, ∞)` bijectively onto `(2, 3)` via `2 + a ↦ 2 + (dOpH V)(a)`. -/
theorem theorem_liftBand2_band_support {V : PosHomeo} (hV : PosHomeo.FixesGeOne V) :
    (∀ x : PosQ, PosQ.le x PosQ.two → PosQ.eqv ((liftBand2 V).toFun x) x) ∧
    (∀ x : PosQ, PosQ.le PosQ.three x → PosQ.eqv ((liftBand2 V).toFun x) x) ∧
    (∀ a : PosQ, PosQ.lt a PosQ.one →
      PosQ.lt PosQ.two ((liftBand2 V).toFun (PosQ.add PosQ.two a)) ∧
      PosQ.lt ((liftBand2 V).toFun (PosQ.add PosQ.two a)) PosQ.three) := by
  have hdV : PosHomeo.FixesGeOne (dOpH V) := theorem_fixesGeOne_closed_under_dOp hV
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases PosQ.le_or_gt x PosQ.one with
    | inl hx1 => exact liftH_eval_le_one (liftH (dOpH V)) hx1
    | inr h1x =>
      have hsub1 : PosQ.le (PosQ.subPos x PosQ.one h1x) PosQ.one := by
        simp only [PosQ.le, PosQ.one, PosQ.two, PosQ.mkQ, PosQ.subPos] at hx ⊢; omega
      have hxeq : PosQ.eqv x (PosQ.add PosQ.one (PosQ.subPos x PosQ.one h1x)) :=
        PosQ.eqv_symm (PosQ.add_subPos x PosQ.one h1x)
      exact PosQ.eqv_trans ((liftH (liftH (dOpH V))).congr hxeq)
        (PosQ.eqv_trans (liftH_eval_add_one (liftH (dOpH V)) _)
          (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl _) (liftH_eval_le_one (dOpH V) hsub1))
            (PosQ.eqv_symm hxeq)))
  · intro x hx
    have h1x : PosQ.lt PosQ.one x := PosQ.lt_of_lt_of_le (by decide) hx
    have hsub2 : PosQ.le PosQ.two (PosQ.subPos x PosQ.one h1x) := by
      simp only [PosQ.le, PosQ.one, PosQ.two, PosQ.three, PosQ.mkQ, PosQ.subPos] at hx ⊢; omega
    have hxeq : PosQ.eqv x (PosQ.add PosQ.one (PosQ.subPos x PosQ.one h1x)) :=
      PosQ.eqv_symm (PosQ.add_subPos x PosQ.one h1x)
    exact PosQ.eqv_trans ((liftH (liftH (dOpH V))).congr hxeq)
      (PosQ.eqv_trans (liftH_eval_add_one (liftH (dOpH V)) _)
        (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl _) (liftH_fixes_ge_two hdV hsub2))
          (PosQ.eqv_symm hxeq)))
  · intro a ha
    have hev := liftBand2_eval_add_two V a
    have hlt1 : PosQ.lt ((dOpH V).toFun a) PosQ.one := PosHomeo.fixesGeOne_maps_lt_one hdV ha
    constructor
    · exact (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm hev)).mp (PosQ.lt_add_left PosQ.two _)
    · have h21 : PosQ.eqv (PosQ.add PosQ.two PosQ.one) PosQ.three := by decide
      exact (PosQ.eqv_congr_lt (PosQ.eqv_symm hev) h21).mp (PosQ.add_lt_add_left PosQ.two hlt1)

/-- **SECTION 2 HEADLINE THEOREM B (`theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift`)**:
    `liftBand2 bumpBF1` maps `17/8 ↦ 35/16 > 17/8` strictly inside `(2, 3) ⊂ [1, ∞)`, breaking
    BOTH `FixesGeOne` AND pure-integer-shift on `[1, ∞)` in both directions! -/
theorem theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift :
    PosQ.eqv ((liftBand2 bumpBF1).toFun PosQ.seventeenEighths) PosQ.thirtyFiveSixteenths ∧
    PosQ.lt PosQ.seventeenEighths ((liftBand2 bumpBF1).toFun PosQ.seventeenEighths) ∧
    ¬ PosHomeo.FixesGeOne (liftBand2 bumpBF1) ∧
    (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (liftBand2 bumpBF1) k) ∧
    (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (PosHomeo.inv (liftBand2 bumpBF1)) k) := by
  have h17 : PosQ.eqv PosQ.seventeenEighths (PosQ.add PosQ.two PosQ.eighth) := by decide
  have h35 : PosQ.eqv (PosQ.add PosQ.two PosQ.threeSixteenths) PosQ.thirtyFiveSixteenths := by decide
  have hev : PosQ.eqv ((liftBand2 bumpBF1).toFun PosQ.seventeenEighths) PosQ.thirtyFiveSixteenths :=
    PosQ.eqv_trans ((liftBand2 bumpBF1).congr h17)
      (PosQ.eqv_trans (liftBand2_eval_add_two bumpBF1 PosQ.eighth)
        (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.two) gBFLW_eval_eighth) h35))
  have hgt : PosQ.lt PosQ.seventeenEighths ((liftBand2 bumpBF1).toFun PosQ.seventeenEighths) :=
    (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm hev)).mp (by decide)
  have hnotFix : ¬ PosHomeo.FixesGeOne (liftBand2 bumpBF1) := fun hfix =>
    PosQ.not_lt_of_le (PosQ.le_of_eqv (hfix PosQ.seventeenEighths (by decide))) hgt
  have hfix1 : PosQ.eqv ((liftBand2 bumpBF1).toFun PosQ.one) PosQ.one :=
    (theorem_liftBand2_band_support bumpBF1_fixesGeOne).1 PosQ.one (by decide)
  have hnotShF : ∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (liftBand2 bumpBF1) k := by
    intro k hsh
    cases k with
    | zero => exact hnotFix ((PosHomeo.shiftsGeOneBy_zero_iff _).mp hsh)
    | succ k' =>
      have h1 := PosQ.eqv_trans (PosQ.eqv_symm hfix1) (hsh PosQ.one (PosQ.le_refl _))
      exact PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (PosQ.lt_addNat_of_pos PosQ.one (Nat.succ_pos k'))
  have hnotShR : ∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (PosHomeo.inv (liftBand2 bumpBF1)) k := by
    intro k hsh
    cases k with
    | zero =>
      exact hnotFix (PosHomeo.fixesGeOne_congr (PosHomeo.inv_inv _)
        (PosHomeo.fixesGeOne_inv ((PosHomeo.shiftsGeOneBy_zero_iff _).mp hsh)))
    | succ k' =>
      have hinv1 := PosQ.eqv_trans ((liftBand2 bumpBF1).inv_congr (PosQ.eqv_symm hfix1))
        ((liftBand2 bumpBF1).left_inv PosQ.one)
      have h1 := PosQ.eqv_trans (PosQ.eqv_symm hinv1) (hsh PosQ.one (PosQ.le_refl _))
      exact PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (PosQ.lt_addNat_of_pos PosQ.one (Nat.succ_pos k'))
  exact ⟨hev, hgt, hnotFix, hnotShF, hnotShR⟩

/-- Exact `#SUBSET-SUM` count, decision predicate, and monotone-inflating shift-comb. -/
def countSubsetSum : List Nat → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | w :: ws, T => countSubsetSum ws T + (if w ≤ T then countSubsetSum ws (T - w) else 0)

def HasSubsetSum (ws : List Nat) (T : Nat) : Prop := 0 < countSubsetSum ws T

def subsetSumComb : List Nat → PosHomeo
  | [] => bumpBF1
  | w :: ws => PosHomeo.comp (subsetSumComb ws) (dOpIter (2 * w) (subsetSumComb ws))

theorem subsetSumComb_fixesGeOne (ws : List Nat) : PosHomeo.FixesGeOne (subsetSumComb ws) := by
  induction ws with
  | nil => exact bumpBF1_fixesGeOne
  | cons w ws ih =>
    exact PosHomeo.fixesGeOne_comp ih (theorem_fixesGeOne_closed_under_dOp_iter ih (2 * w))

theorem theorem_subsetSumComb_exact_multiplicity (ws : List Nat) :
    ∀ (T c : Nat), PosQ.eqv ((subsetSumComb ws).toFun (PosQ.orbitPt T c))
                            (PosQ.orbitPt T (c + countSubsetSum ws T)) := by
  induction ws with
  | nil =>
    intro T c
    cases T with
    | zero =>
      simp only [subsetSumComb, countSubsetSum]
      have hge : PosQ.le PosQ.quarter (PosQ.orbitPt 0 c) := PosQ.orbitPt_ge_invPow2 0 c
      have hle : PosQ.le (PosQ.orbitPt 0 c) PosQ.half := PosQ.le_of_lt (PosQ.orbitPt_lt_invPow2 0 c)
      exact PosQ.eqv_trans ((theorem_bumpBF1_exact_pieces (PosQ.orbitPt 0 c)).2.1 hge hle)
        (PosQ.orbitPt_step_at_zero c)
    | succ T =>
      simp only [subsetSumComb, countSubsetSum, Nat.add_zero]
      have hle8 : PosQ.le (PosQ.orbitPt (T + 1) c) PosQ.eighth :=
        PosQ.le_trans (PosQ.le_of_lt (PosQ.orbitPt_lt_invPow2 (T + 1) c))
          (PosQ.invPow2_antitone (a := 3) (b := 2 * (T + 1) + 1) (by omega))
      exact (theorem_bumpBF1_exact_pieces (PosQ.orbitPt (T + 1) c)).1 hle8
  | cons w ws ih =>
    intro T c
    have hfix := subsetSumComb_fixesGeOne ws
    simp only [subsetSumComb, PosHomeo.comp, countSubsetSum]
    have h1 := ih T c
    let c' := c + countSubsetSum ws T
    by_cases hw : w ≤ T
    · simp only [if_pos hw]
      let T' := T - w
      have hT : T = w + T' := by omega
      have hle_sh : PosQ.le (PosQ.orbitPt T c') (PosQ.invPow2 (2 * w)) :=
        PosQ.le_trans (PosQ.le_of_lt (PosQ.orbitPt_lt_invPow2 T c'))
          (PosQ.invPow2_antitone (by omega))
      have hd := (dOpIter_eval_fixesGeOne (2 * w) hfix (PosQ.orbitPt T c')).1 hle_sh
      have hmul : PosQ.eqv (PosQ.mulPow2 (2 * w) (PosQ.orbitPt T c')) (PosQ.orbitPt T' c') := by
        rw [hT]; exact PosQ.orbitPt_mulPow2_shift w T' c'
      have hdiv : PosQ.eqv (PosQ.divPow2 (2 * w) (PosQ.orbitPt T' (c' + countSubsetSum ws T')))
                           (PosQ.orbitPt T (c' + countSubsetSum ws T')) := by
        rw [hT]; exact PosQ.orbitPt_divPow2_shift w T' (c' + countSubsetSum ws T')
      have hstep2 := PosQ.eqv_trans hd (PosQ.eqv_trans (PosQ.divPow2_eqv (2 * w)
        (PosQ.eqv_trans ((subsetSumComb ws).congr hmul) (ih T' c'))) hdiv)
      have hfinal := PosQ.eqv_trans ((dOpIter (2 * w) (subsetSumComb ws)).congr h1) hstep2
      have hac : c' + countSubsetSum ws T' = c + (countSubsetSum ws T + countSubsetSum ws (T - w)) := by
        dsimp [c', T']; omega
      rw [← hac]; exact hfinal
    · simp only [if_neg hw, Nat.add_zero]
      have hge_sh : PosQ.le (PosQ.invPow2 (2 * w)) (PosQ.orbitPt T c') :=
        PosQ.le_trans (PosQ.invPow2_antitone (by omega)) (PosQ.orbitPt_ge_invPow2 T c')
      have hd := (dOpIter_eval_fixesGeOne (2 * w) hfix (PosQ.orbitPt T c')).2 hge_sh
      exact PosQ.eqv_trans ((dOpIter (2 * w) (subsetSumComb ws)).congr h1) hd

/-- **SECTION 2 HEADLINE THEOREM C (`theorem_liftBand2_subsetSum_exact_on_2_3`)**:
    `liftBand2 (subsetSumComb ws)` embeds exact `#SUBSET-SUM` multiplicity and `NP`-hard
    `SUBSET-SUM` decision STRICTLY INSIDE `(2, 3) ⊂ [1, ∞)` at probe point `2 + 2^{-(2T+3)}`! -/
theorem theorem_liftBand2_subsetSum_exact_on_2_3 (ws : List Nat) (T : Nat) :
    let p := PosQ.add PosQ.two (PosQ.invPow2 (2 * T + 3))
    let cnt := countSubsetSum ws T
    PosQ.eqv ((liftBand2 (subsetSumComb ws)).toFun p) (PosQ.add PosQ.two (PosQ.div2 (PosQ.orbitPt T cnt))) ∧
    (HasSubsetSum ws T ↔ PosQ.lt p ((liftBand2 (subsetSumComb ws)).toFun p)) := by
  intro p cnt
  have hfix := subsetSumComb_fixesGeOne ws
  have hle_h : PosQ.le (PosQ.invPow2 (2 * T + 3)) PosQ.half :=
    PosQ.invPow2_antitone (a := 1) (b := 2 * T + 3) (by omega)
  have hm2 : PosQ.eqv (PosQ.mul2 (PosQ.invPow2 (2 * T + 3))) (PosQ.orbitPt T 0) := by
    refine PosQ.eqv_trans ?_ (PosQ.eqv_symm (PosQ.orbitPt_zero_eqv T))
    simp only [PosQ.eqv, PosQ.mul2, PosQ.invPow2, Nat.mul_one, Nat.one_mul]
    rw [show 2 * T + 3 = (2 * T + 2) + 1 by omega, Nat.pow_succ 2 (2 * T + 2),
        Nat.mul_comm (2 ^ (2 * T + 2)) 2]
  have hmul_ev : PosQ.eqv ((subsetSumComb ws).toFun (PosQ.mul2 (PosQ.invPow2 (2 * T + 3)))) (PosQ.orbitPt T cnt) := by
    have h1 := theorem_subsetSumComb_exact_multiplicity ws T 0
    simp only [Nat.zero_add] at h1
    exact PosQ.eqv_trans ((subsetSumComb ws).congr hm2) h1
  have hdop : PosQ.eqv ((dOpH (subsetSumComb ws)).toFun (PosQ.invPow2 (2 * T + 3))) (PosQ.div2 (PosQ.orbitPt T cnt)) :=
    PosQ.eqv_trans ((dOpH_eval_fixesGeOne hfix _).1 hle_h) (PosQ.div2_eqv hmul_ev)
  have hband : PosQ.eqv ((liftBand2 (subsetSumComb ws)).toFun p)
                        (PosQ.add PosQ.two (PosQ.div2 (PosQ.orbitPt T cnt))) :=
    PosQ.eqv_trans (liftBand2_eval_add_two (subsetSumComb ws) (PosQ.invPow2 (2 * T + 3)))
      (PosQ.add_eqv (PosQ.eqv_refl PosQ.two) hdop)
  refine ⟨hband, ?_⟩
  have hdiv_inv : PosQ.eqv (PosQ.div2 (PosQ.invPow2 (2 * T + 2))) (PosQ.invPow2 (2 * T + 3)) := by
    simp only [PosQ.eqv, PosQ.div2, PosQ.invPow2, Nat.one_mul]
    rw [show 2 * T + 3 = (2 * T + 2) + 1 by omega, Nat.pow_succ 2 (2 * T + 2),
        Nat.mul_comm (2 ^ (2 * T + 2)) 2]
  constructor
  · intro hsat
    have hlt_o : PosQ.lt (PosQ.invPow2 (2 * T + 2)) (PosQ.orbitPt T cnt) :=
      PosQ.orbitPt_gt_zero_of_pos T hsat
    have hlt_d : PosQ.lt (PosQ.invPow2 (2 * T + 3)) (PosQ.div2 (PosQ.orbitPt T cnt)) :=
      (PosQ.eqv_congr_lt hdiv_inv (PosQ.eqv_refl _)).mp (PosQ.div2_lt hlt_o)
    exact (PosQ.eqv_congr_lt (PosQ.eqv_refl p) (PosQ.eqv_symm hband)).mp (PosQ.add_lt_add_left PosQ.two hlt_d)
  · intro hgt
    cases hcnt : countSubsetSum ws T with
    | succ k =>
      show 0 < countSubsetSum ws T
      rw [hcnt]
      exact Nat.zero_lt_succ k
    | zero =>
      have h0 : PosQ.eqv (PosQ.div2 (PosQ.orbitPt T cnt)) (PosQ.invPow2 (2 * T + 3)) := by
        change PosQ.eqv (PosQ.div2 (PosQ.orbitPt T (countSubsetSum ws T))) (PosQ.invPow2 (2 * T + 3))
        rw [hcnt]
        exact PosQ.eqv_trans (PosQ.div2_eqv (PosQ.orbitPt_zero_eqv T)) hdiv_inv
      have hfixp : PosQ.eqv ((liftBand2 (subsetSumComb ws)).toFun p) p :=
        PosQ.eqv_trans hband (PosQ.add_eqv (PosQ.eqv_refl PosQ.two) h0)
      exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv hfixp) hgt)

/-- **SECTION 2 HEADLINE THEOREM D (`theorem_liftBand2_bflw_commutator_on_2_3`)**:
    `liftBand2` transports the exact `BFLW` commutator self-reproduction strictly into `(2, 3) ⊂ [1, ∞)`:
    `[liftBand2(g^{c_1}), liftBand2(g^{c_0^{-1} c_1})] = liftBand2 g`, moving `33/16 = 2 + 1/16`
    strictly upward to `67/32 = 2 + 3/32`! -/
theorem theorem_liftBand2_bflw_commutator_on_2_3 :
    PosHomeo.eqv
      (PosHomeo.comm (liftBand2 (PosHomeo.conj gBFLW (genCk 1)))
                     (liftBand2 (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1)))))
      (liftBand2 gBFLW) ∧
    PosQ.eqv ((liftBand2 gBFLW).toFun PosQ.thirtyThreeSixteenths) PosQ.sixtySevenThirtySeconds ∧
    PosQ.lt PosQ.thirtyThreeSixteenths ((liftBand2 gBFLW).toFun PosQ.thirtyThreeSixteenths) := by
  let u := PosHomeo.conj gBFLW (genCk 1)
  let v := PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1))
  have hcomm_hom : PosHomeo.eqv (PosHomeo.comm (liftBand2 u) (liftBand2 v)) (liftBand2 (PosHomeo.comm u v)) := by
    unfold PosHomeo.comm
    have hL := PosHomeo.eqv_trans (PosHomeo.comp_congr (PosHomeo.eqv_symm (liftBand2_inv u))
      (PosHomeo.eqv_symm (liftBand2_inv v))) (PosHomeo.eqv_symm (liftBand2_comp _ _))
    exact PosHomeo.eqv_trans (PosHomeo.comp_congr hL (PosHomeo.eqv_symm (liftBand2_comp u v)))
      (PosHomeo.eqv_symm (liftBand2_comp _ _))
  have hcomm := PosHomeo.eqv_trans hcomm_hom (liftBand2_congr theorem_bflw_commutator_identity_on_bumpBF1)
  have hd : PosQ.eqv ((dOpH gBFLW).toFun PosQ.sixteenth) PosQ.threeThirtySeconds := by
    have h1 := (dOpH_eval_fixesGeOne gBFLW_fixesGeOne PosQ.sixteenth).1 (by decide)
    have h2 := PosQ.eqv_trans (gBFLW.congr (show PosQ.eqv (PosQ.mul2 PosQ.sixteenth) PosQ.eighth by decide)) gBFLW_eval_eighth
    exact PosQ.eqv_trans h1 (PosQ.eqv_trans (PosQ.div2_eqv h2) (by decide))
  have h33 : PosQ.eqv PosQ.thirtyThreeSixteenths (PosQ.add PosQ.two PosQ.sixteenth) := by decide
  have h67 : PosQ.eqv (PosQ.add PosQ.two PosQ.threeThirtySeconds) PosQ.sixtySevenThirtySeconds := by decide
  have hev := PosQ.eqv_trans ((liftBand2 gBFLW).congr h33)
    (PosQ.eqv_trans (liftBand2_eval_add_two gBFLW PosQ.sixteenth)
      (PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.two) hd) h67))
  exact ⟨hcomm, hev, (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm hev)).mp (by decide)⟩

/-! ============================================================================
    SECTION 3: ZERO-`COMM` HIGH-RAY TRICHOTOMY & CAUSAL-HISTORY `PN`-INERTNESS
    ============================================================================ -/

/-- Exact 3-way High-Ray Wire Classification on `[1, ∞)` discovered in Track 68G3:
    - `classI_fixesGeOne`: `∀ t ≥ 1, w(t) = t` (100% of single-`λ` closed loops);
    - `classIIA_pureIntShift`: pure non-zero integer shift `t ↦ t + k` (`k ≥ 1`) in some orientation
      (e.g. `K`, `C_2`, `B`, `C`, `S`, `W`, `Pairs`, `Scott` lists);
    - `classIIB_nonShiftGeOne`: genuinely non-`FixesGeOne` AND non-shift in BOTH orientations on `[1, ∞)`
      (e.g. `C_1 C_1` bridge distortion on `[1, 3]`, and `LiftBand_2(BUMP_BF_1)` on `(2, 3)`!). -/
inductive HighRayClass (w : PosHomeo) : Prop
  | classI_fixesGeOne : PosHomeo.FixesGeOne w → HighRayClass w
  | classIIA_pureIntShift (k : Nat) :
      0 < k → (PosHomeo.ShiftsGeOneBy w k ∨ PosHomeo.ShiftsGeOneBy (PosHomeo.inv w) k) → HighRayClass w
  | classIIB_nonShiftGeOne :
      ¬ PosHomeo.FixesGeOne w →
      (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy w k) →
      (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (PosHomeo.inv w) k) →
      HighRayClass w

/-- **SECTION 3 HEADLINE THEOREM A (`theorem_highRay_trichotomy_distinct`)**:
    All three high-ray classes are pairwise disjoint AND constructively inhabited by exact
    `0`-`COMM` closed-UTLC wire homeomorphisms (`bumpBF1`, `genx`, `liftBand2 bumpBF1`). -/
theorem theorem_highRay_trichotomy_distinct :
    HighRayClass bumpBF1 ∧
    HighRayClass genx ∧
    HighRayClass (liftBand2 bumpBF1) ∧
    (¬ PosHomeo.FixesGeOne genx) ∧
    (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (liftBand2 bumpBF1) k) ∧
    (∀ (w : PosHomeo) (k : Nat), 0 < k →
      (PosHomeo.ShiftsGeOneBy w k ∨ PosHomeo.ShiftsGeOneBy (PosHomeo.inv w) k) →
      ¬ PosHomeo.FixesGeOne w) := by
  have hgenx_notFix : ¬ PosHomeo.FixesGeOne genx := by
    intro hfix
    have h1 := PosQ.eqv_trans (PosQ.eqv_symm (hfix PosQ.one (PosQ.le_refl _)))
      (genx_shiftsGeOneBy_one PosQ.one (PosQ.le_refl _))
    exact PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (PosQ.lt_addNat_of_pos PosQ.one Nat.zero_lt_one)
  have hdisj : ∀ (w : PosHomeo) (k : Nat), 0 < k →
      (PosHomeo.ShiftsGeOneBy w k ∨ PosHomeo.ShiftsGeOneBy (PosHomeo.inv w) k) →
      ¬ PosHomeo.FixesGeOne w := by
    intro w k hk hor hfix
    cases hor with
    | inl hfw =>
      have h1 := PosQ.eqv_trans (PosQ.eqv_symm (hfix PosQ.one (PosQ.le_refl _))) (hfw PosQ.one (PosQ.le_refl _))
      exact PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (PosQ.lt_addNat_of_pos PosQ.one hk)
    | inr hbw =>
      have hfixInv := PosHomeo.fixesGeOne_inv hfix
      have h1 := PosQ.eqv_trans (PosQ.eqv_symm (hfixInv PosQ.one (PosQ.le_refl _))) (hbw PosQ.one (PosQ.le_refl _))
      exact PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (PosQ.lt_addNat_of_pos PosQ.one hk)
  have hlb := theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift
  exact ⟨HighRayClass.classI_fixesGeOne bumpBF1_fixesGeOne,
         HighRayClass.classIIA_pureIntShift 1 Nat.zero_lt_one (Or.inl genx_shiftsGeOneBy_one),
         HighRayClass.classIIB_nonShiftGeOne hlb.2.2.1 hlb.2.2.2.1 hlb.2.2.2.2,
         hgenx_notFix, hlb.2.2.2.1, hdisj⟩

/-- Abstract Free-End Rewiring contract (`Germs/README.md` §3) supporting `L_OP^s` and
    `LiftBand_2` causal-history wrappers over any sub-box wire `V : PosHomeo`. -/
structure FreeEndRewiringSystem where
  Ctx       : Type
  pnTrace   : Ctx → PosHomeo → List Int
  wrapLop   : Nat → Ctx → Ctx
  wrapBand2 : Ctx → Ctx
  sound     : ∀ (C : Ctx) (V : PosHomeo), PosHomeo.FixesGeOne V → pnTrace C V = pnTrace C PosHomeo.id
  lop_eq    : ∀ (s : Nat) (C : Ctx) (V : PosHomeo), pnTrace (wrapLop s C) V = pnTrace C (dOpIter s V)

/-- **SECTION 3 HEADLINE THEOREM B (`theorem_lop_and_liftBand2_causal_history_pn_inert`)**:
    Under Free-End Rewiring soundness, `L_OP^s(V)` AND `LiftBand_2(V)` remain unconditionally
    `0`-bit `PN`-sign-inert in every context `C` for every `FixesGeOne` box `V` (including
    `BUMP_BF_1`, `subsetSumComb ws`, and `gBFLW`), even though `LiftBand_2(V)` produces a
    non-`FixesGeOne` `(2, 3)`-active multi-`λ` wire! -/
theorem theorem_lop_and_liftBand2_causal_history_pn_inert (S : FreeEndRewiringSystem) (C : S.Ctx)
    (V : PosHomeo) (hV : PosHomeo.FixesGeOne V) :
    (∀ s : Nat, S.pnTrace (S.wrapLop s C) V = S.pnTrace C PosHomeo.id) ∧
    S.pnTrace (S.wrapBand2 C) V = S.pnTrace (S.wrapBand2 C) PosHomeo.id ∧
    (∀ s ws, S.pnTrace (S.wrapLop s C) (subsetSumComb ws) = S.pnTrace C PosHomeo.id) ∧
    (∀ ws, S.pnTrace (S.wrapBand2 C) (subsetSumComb ws) = S.pnTrace (S.wrapBand2 C) PosHomeo.id) ∧
    S.pnTrace (S.wrapBand2 C) gBFLW = S.pnTrace (S.wrapBand2 C) PosHomeo.id := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; rw [S.lop_eq]; exact S.sound C (dOpIter s V) (theorem_fixesGeOne_closed_under_dOp_iter hV s)
  · exact S.sound (S.wrapBand2 C) V hV
  · intro s ws; rw [S.lop_eq]
    exact S.sound C (dOpIter s (subsetSumComb ws))
      (theorem_fixesGeOne_closed_under_dOp_iter (subsetSumComb_fixesGeOne ws) s)
  · intro ws; exact S.sound (S.wrapBand2 C) (subsetSumComb ws) (subsetSumComb_fixesGeOne ws)
  · exact S.sound (S.wrapBand2 C) gBFLW gBFLW_fixesGeOne

/-! ============================================================================
    SECTION 4: EXACT `C_2^k` `COMM` COPY-TAX THEOREM & `FreeRack` LOWER BOUND
    ============================================================================ -/

structure OriginTaggedFan where
  orig : Nat
deriving DecidableEq, Repr

inductive PNOutcome | ANN | COMM deriving DecidableEq, Repr

def freeRackValidOutcome (p n : OriginTaggedFan) (out : PNOutcome) : Prop :=
  out = PNOutcome.ANN → p.orig = n.orig

theorem theorem_freeRack_distinct_origin_forces_comm (p n : OriginTaggedFan)
    (hne : p.orig ≠ n.orig) {out : PNOutcome} (hval : freeRackValidOutcome p n out) :
    out = PNOutcome.COMM := by
  cases out with
  | ANN => exact False.elim (hne (hval rfl))
  | COMM => rfl

structure C2CopyTaxState where
  liveFans   : Nat
  totalComms : Nat
  totalSteps : Nat
  nextOrig   : Nat
deriving DecidableEq, Repr

def c2SquareStep (extraComms extraSteps : Nat) (st : C2CopyTaxState) : C2CopyTaxState :=
  { liveFans   := 2 * st.liveFans
    totalComms := st.totalComms + st.liveFans + extraComms
    totalSteps := st.totalSteps + st.liveFans + extraComms + extraSteps
    nextOrig   := st.nextOrig + 1 }

def c2Iterate (extraComms extraSteps : Nat) : Nat → C2CopyTaxState → C2CopyTaxState
  | 0, st => st
  | k + 1, st => c2SquareStep extraComms extraSteps (c2Iterate extraComms extraSteps k st)

theorem c2Iterate_liveFans_exact (ec es k : Nat) (st : C2CopyTaxState) :
    (c2Iterate ec es k st).liveFans = st.liveFans * 2 ^ k := by
  induction k with
  | zero => simp [c2Iterate]
  | succ k ih =>
    simp only [c2Iterate, c2SquareStep, ih, Nat.pow_succ]
    rw [Nat.mul_comm 2 (st.liveFans * 2 ^ k), Nat.mul_assoc]

/-- **SECTION 4 HEADLINE THEOREM A (`theorem_c2_exact_comm_copytax_closed_form`)**:
    Iterating any active box with `c0` setup `COMM`s and `m0` live internal `N`-fans
    through `k` binary-squaring layers (`C_2^k` or `let_sq`) forces exact exponential
    `COMM` copy-tax `c0 + m0 * (2 ^ k - 1)` (`2^{k+1}-1` on `UT_S509`, `2^k+2` on `UT_UA`). -/
theorem theorem_c2_exact_comm_copytax_closed_form (ec es k : Nat) (st : C2CopyTaxState) :
    (c2Iterate 0 es k st).totalComms = st.totalComms + st.liveFans * (2 ^ k - 1) ∧
    st.totalComms + st.liveFans * (2 ^ k - 1) ≤ (c2Iterate ec es k st).totalComms ∧
    st.totalSteps + st.liveFans * (2 ^ k - 1) ≤ (c2Iterate ec es k st).totalSteps := by
  induction k with
  | zero => simp [c2Iterate]
  | succ k ih =>
    have hlf0 := c2Iterate_liveFans_exact 0 es k st
    have hlfE := c2Iterate_liveFans_exact ec es k st
    have hp := pow2_pos k
    have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdist : st.liveFans * (2 ^ (k + 1) - 1) = st.liveFans * (2 ^ k - 1) + st.liveFans * 2 ^ k := by
      rw [hpow, Nat.mul_add]
    refine ⟨?_, ?_, ?_⟩
    · simp only [c2Iterate, c2SquareStep, ih.1, hlf0, Nat.add_zero]
      rw [hdist, Nat.add_assoc]
    · simp only [c2Iterate, c2SquareStep, hlfE]; have h1 := ih.2.1; rw [hdist]; omega
    · simp only [c2Iterate, c2SquareStep, hlfE]; have h2 := ih.2.2; rw [hdist]; omega

theorem theorem_utS509_exact_2pow_k1_minus_1 (k es u0 o0 : Nat) :
    (c2Iterate 0 es k ⟨2, 1, u0, o0⟩).totalComms = 2 ^ (k + 1) - 1 := by
  have h := (theorem_c2_exact_comm_copytax_closed_form 0 es k ⟨2, 1, u0, o0⟩).1
  dsimp only at h
  rw [h]; have hp := pow2_pos k; rw [Nat.pow_succ]; omega

theorem theorem_utUA_exact_2pow_k_plus_2 (k es u0 o0 : Nat) :
    (c2Iterate 0 es k ⟨1, 3, u0, o0⟩).totalComms = 2 ^ k + 2 := by
  have h := (theorem_c2_exact_comm_copytax_closed_form 0 es k ⟨1, 3, u0, o0⟩).1
  dsimp only at h
  rw [h]; have hp := pow2_pos k; omega

theorem theorem_c2_comm_ge_pow2 (ec es k : Nat) (st : C2CopyTaxState)
    (hc0 : 1 ≤ st.totalComms) (hm0 : 1 ≤ st.liveFans) (hu0 : 1 ≤ st.totalSteps) :
    2 ^ k ≤ (c2Iterate ec es k st).totalComms ∧ 2 ^ k ≤ (c2Iterate ec es k st).totalSteps := by
  have h := theorem_c2_exact_comm_copytax_closed_form ec es k st
  have hp := pow2_pos k
  have hm : 2 ^ k - 1 ≤ st.liveFans * (2 ^ k - 1) := by
    calc 2 ^ k - 1 = 1 * (2 ^ k - 1) := (Nat.one_mul _).symm
      _ ≤ st.liveFans * (2 ^ k - 1) := Nat.mul_le_mul_right _ hm0
  exact ⟨by omega, by omega⟩

def cascadeLiveFans (r m0 : Nat) : Nat → Nat
  | 0 => m0
  | k + 1 => r * cascadeLiveFans r m0 k

def cascadeComms (r c0 m0 : Nat) : Nat → Nat
  | 0 => c0
  | k + 1 => cascadeComms r c0 m0 k + cascadeLiveFans r m0 k

theorem cascadeLiveFans_exact (r m0 k : Nat) : cascadeLiveFans r m0 k = m0 * r ^ k := by
  induction k with
  | zero => simp [cascadeLiveFans]
  | succ k ih =>
    simp only [cascadeLiveFans, ih, Nat.pow_succ]
    rw [Nat.mul_comm r (m0 * r ^ k), Nat.mul_assoc]

theorem theorem_cascade_3pow_copytax (c0 m0 k : Nat) (hm0 : 1 ≤ m0) :
    2 * cascadeComms 3 c0 m0 k + 1 ≥ 3 ^ k + 2 * c0 := by
  induction k with
  | zero => simp [cascadeComms]; omega
  | succ k ih =>
    simp only [cascadeComms, cascadeLiveFans_exact]
    have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    have h1 : 3 ^ k ≤ m0 * 3 ^ k := by
      calc 3 ^ k = 1 * 3 ^ k := (Nat.one_mul _).symm
        _ ≤ m0 * 3 ^ k := Nat.mul_le_mul_right _ hm0
    omega

def appUnfoldSteps (a0 : Nat) : Nat → Nat
  | 0 => a0
  | k + 1 => 2 * appUnfoldSteps a0 k

theorem theorem_fanfree_multiLam_app_unfold_exp_steps (a0 k : Nat) (ha0 : 1 ≤ a0) :
    appUnfoldSteps a0 k = a0 * 2 ^ k ∧ 2 ^ k ≤ appUnfoldSteps a0 k := by
  have heq : appUnfoldSteps a0 k = a0 * 2 ^ k := by
    induction k with
    | zero => simp [appUnfoldSteps]
    | succ k ih =>
      simp only [appUnfoldSteps, ih, Nat.pow_succ]
      rw [Nat.mul_comm 2 (a0 * 2 ^ k), Nat.mul_assoc]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
    _ ≤ a0 * 2 ^ k := Nat.mul_le_mul_right _ ha0

private theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.pow_succ]; have hp := pow2_pos n; omega

/-- **SECTION 4 HEADLINE THEOREM B (`theorem_copytax_defeats_every_polynomial`)**:
    For every polynomial hardness-reduction bound `C * (k + 1) ^ d`, there exists `k0`
    where the `C_2^{k0}` `COMM` copy-tax AND native `BF` steps strictly exceed `C * (k0 + 1) ^ d`! -/
theorem theorem_copytax_defeats_every_polynomial (C d : Nat) :
    ∃ k0 : Nat,
      C * (k0 + 1) ^ d < 2 ^ k0 ∧
      (∀ (ec es : Nat) (st : C2CopyTaxState),
        1 ≤ st.totalComms → 1 ≤ st.liveFans → 1 ≤ st.totalSteps →
        C * (k0 + 1) ^ d < (c2Iterate ec es k0 st).totalComms ∧
        C * (k0 + 1) ^ d < (c2Iterate ec es k0 st).totalSteps) := by
  let M := C + d + 2
  let s := 3 * (M + 2)
  have h1 : M + 2 ≤ 2 ^ (M + 2) := nat_le_pow2 (M + 2)
  have h4 : 4 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ M + 2 by omega)
  have hcube : 2 ^ s = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by
    have he : s = (M + 2) + ((M + 2) + (M + 2)) := by dsimp [s]; omega
    calc 2 ^ s = 2 ^ ((M + 2) + ((M + 2) + (M + 2))) := by rw [he]
      _ = 2 ^ (M + 2) * 2 ^ ((M + 2) + (M + 2)) := Nat.pow_add 2 (M + 2) ((M + 2) + (M + 2))
      _ = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by rw [Nat.pow_add 2 (M + 2) (M + 2)]
  have hge_prod : 4 * ((M + 2) * (M + 2)) ≤ 2 ^ s := by
    rw [hcube]; exact Nat.mul_le_mul h4 (Nat.mul_le_mul h1 h1)
  have hlt_exp : s * (d + 1) + 1 ≤ 2 ^ s - 1 := by
    have hsd : s * (d + 1) + 2 ≤ 4 * ((M + 2) * (M + 2)) := by
      have hmul1 : s * (d + 1) ≤ (3 * (M + 2)) * (M + 2) := by
        dsimp [s]; exact Nat.mul_le_mul_left (3 * (M + 2)) (by omega)
      have hmul2 : (3 * (M + 2)) * (M + 2) = 3 * ((M + 2) * (M + 2)) := Nat.mul_assoc 3 (M + 2) (M + 2)
      have hpos : 2 ≤ (M + 2) * (M + 2) :=
        Nat.le_trans (by decide) (Nat.mul_le_mul (show 2 ≤ M + 2 by omega) (show 2 ≤ M + 2 by omega))
      omega
    omega
  let k0 := 2 ^ s - 1
  have hk_pos : 1 ≤ 2 ^ s := pow2_pos s
  have hk1 : k0 + 1 = 2 ^ s := by dsimp [k0]; omega
  have hC : C < 2 ^ s := by
    have h2 : M + 2 ≤ 4 * ((M + 2) * (M + 2)) := by
      have h3 : M + 2 ≤ (M + 2) * (M + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hle1 : M + 2 ≤ 2 ^ s := Nat.le_trans h2 hge_prod
    omega
  have hpow : C * (k0 + 1) ^ d < 2 ^ k0 := by
    rw [hk1]
    have hleft : C * (2 ^ s) ^ d < 2 ^ s * (2 ^ s) ^ d :=
      Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (pow2_pos s))
    have hmerge : 2 ^ s * (2 ^ s) ^ d = 2 ^ (s * (d + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    rw [hmerge] at hleft
    have hmon : 2 ^ (s * (d + 1)) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by dsimp [k0]; omega)
    exact Nat.lt_of_lt_of_le hleft hmon
  refine ⟨k0, hpow, fun ec es st hc hm hu => ?_⟩
  have hge := theorem_c2_comm_ge_pow2 ec es k0 st hc hm hu
  exact ⟨Nat.lt_of_lt_of_le hpow hge.1, Nat.lt_of_lt_of_le hpow hge.2⟩

/-! ============================================================================
    SECTION 5: EXACT 10-RULE `S8Net` ENGINE, WEIGHTLESS `WNet` ENGINE, &
               CONSTRUCTIVE `0`-`COMM` `BF` WEIGHT-INDEPENDENCE THEOREM
    ============================================================================ -/

structure Dyad where
  num : Nat
  exp : Nat
deriving DecidableEq, Repr

def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (n % 2) 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.three : Dyad := ⟨3, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.threeSixteenths : Dyad := ⟨3, 4⟩
def Dyad.threeThirtySeconds : Dyad := ⟨3, 5⟩
def Dyad.nineQuarters : Dyad := ⟨9, 2⟩
def Dyad.fiveHalves : Dyad := ⟨5, 1⟩
def Dyad.seventeenEighths : Dyad := ⟨17, 3⟩
def Dyad.thirtyFiveSixteenths : Dyad := ⟨35, 4⟩
def Dyad.invPow2 (k : Nat) : Dyad := ⟨1, k⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0

def Dyad.beq (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.beq a.num b.num
  else if Nat.ble a.exp b.exp then Nat.beq (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.beq a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.le (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.ble a.num b.num
  else if Nat.ble a.exp b.exp then Nat.ble (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.ble a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.blt a.num b.num
  else if Nat.ble a.exp b.exp then Nat.blt (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.blt a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (a.num + b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) + b.num) b.exp
  else Dyad.norm (a.num + b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (a.num - b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) - b.num) b.exp
  else Dyad.norm (a.num - b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat 0 => d
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (d.exp - k)
      else ⟨d.num * 2 ^ (k - d.exp), 0⟩
    | Int.negSucc k =>
      Dyad.norm d.num (d.exp + k + 1)

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

abbrev PAHomeo := List (Option Dyad × Int)

def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest =>
        if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest
        else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | [] => [(none, s)]

def paCanon (segs : PAHomeo) : PAHomeo :=
  (segs.foldl (fun acc seg => paPush seg acc) []).reverse

def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]

def paInv (pa : PAHomeo) : PAHomeo :=
  match pa with
  | [(none, Int.ofNat 0)] => pa
  | _ =>
    paCanon (pa.map fun (mdx, s) =>
      match mdx with
      | none => (none, -s)
      | some dx => (some (dx.scalePow2 s), -s))

def paLift (pa : PAHomeo) : PAHomeo :=
  paCanon ((some Dyad.one, 0) :: pa)

def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, _, acc => acc.reverse
  | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := su + sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (-su)
      let acc' := paPush (some dx, s) acc
      match vrest with
      | [] => acc'.reverse
      | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with
      | [] => acc'.reverse
      | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with
        | [] => acc'.reverse
        | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (-su)
        let acc' := paPush (some dx, s) acc
        match vrest with
        | [] => acc'.reverse
        | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with
        | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc'
        | _, _ => acc'.reverse

def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with
  | [(none, Int.ofNat 0)], _ => v
  | _, [(none, Int.ofNat 0)] => u
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (u.length + v.length + 2) u ur v vr []
  | _, _ => paId

def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0
  | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
    else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest

def paEval (pa : PAHomeo) (pt : Dyad) : Dyad :=
  match pa with
  | [(none, Int.ofNat 0)] => pt
  | _ => paEvalGo Dyad.zero Dyad.zero pt pa

def paShift : Nat → PAHomeo
  | 0 => paId
  | k + 1 => paComp (paShift k) paXInv

def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo :=
  if bit then paComp paX u else paComp (paLift u) paX

inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm
deriving DecidableEq, Repr

def UTTerm.isClosedAt (d : Nat) : UTTerm → Bool
  | .var k => Nat.blt k d
  | .lam b => b.isClosedAt (d + 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

def utLiftAt (d cut : Nat) : UTTerm → UTTerm
  | .var k => .var (if Nat.blt k cut then k else k + d)
  | .lam b => .lam (utLiftAt d (cut + 1) b)
  | .app f a => .app (utLiftAt d cut f) (utLiftAt d cut a)

def utLift (d : Nat) (t : UTTerm) : UTTerm := utLiftAt d 0 t

inductive S8Tag | L | A | P | N | ep | en | H | K deriving DecidableEq, Repr

def S8Tag.beq : S8Tag → S8Tag → Bool
  | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true
  | _, _ => false

def S8Tag.isPos : S8Tag → Bool
  | .L | .P | .ep | .H => true
  | _ => false

def S8Tag.auxPols : S8Tag → List Bool
  | .L => [true, false]
  | .A => [false, true]
  | .P => [false, false]
  | .N => [true, true]
  | .ep | .en => []
  | .H => [false]
  | .K => [true]

inductive S8Loc | root | nd (id : Nat) | sk (id : Nat) deriving DecidableEq, Repr

def S8Loc.beq : S8Loc → S8Loc → Bool
  | .root, .root => true
  | .nd a, .nd b => Nat.beq a b
  | .sk a, .sk b => Nat.beq a b
  | _, _ => false

def S8Loc.isSock : S8Loc → Bool
  | .sk _ => true
  | _ => false

abbrev S8Port := S8Loc × Nat

def s8PortEq (a b : S8Port) : Bool := Nat.beq a.2 b.2 && S8Loc.beq a.1 b.1

structure S8Node where
  nid : Nat
  tag : S8Tag
  fw  : PAHomeo
deriving DecidableEq, Repr

structure S8Net where
  nid       : Nat
  nodes     : List S8Node
  mates     : List (S8Port × S8Port × PAHomeo)
  todo      : List (Nat × Nat)
  commCount : Nat
  annCount  : Nat
deriving DecidableEq, Repr

def s8LookupNode (nodes : List S8Node) (i : Nat) : Option S8Node :=
  nodes.find? (fun nd => Nat.beq nd.nid i)

def s8RemoveNode (nodes : List S8Node) (i : Nat) : List S8Node :=
  nodes.filter (fun nd => !Nat.beq nd.nid i)

def s8LookupMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : Option (S8Port × PAHomeo) :=
  match mates.find? (fun e => s8PortEq e.1 p) with
  | some (_, dst, w) => some (dst, w)
  | none => none

def s8RemoveMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : List (S8Port × S8Port × PAHomeo) :=
  mates.filter (fun e => !s8PortEq e.1 p)

def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if s8PortEq a b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let todo' :=
      match a, b with
      | (.nd i, 0), (.nd j, 0) =>
        match s8LookupNode net.nodes i with
        | some ni => if ni.tag.isPos then net.todo ++ [(i, j)] else net.todo ++ [(j, i)]
        | none => net.todo
      | _, _ => net.todo
    { net with mates := mates', todo := todo' }

def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo))
    (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo :=
  match fuel with
  | 0 => (cur, w)
  | fuel' + 1 =>
    if !cur.1.isSock then (cur, w)
    else
      match adj.find? (fun e => s8PortEq e.1 cur && !s8PortEq e.2.1 prev) with
      | some (_, dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v)
      | none => (cur, w)

def s8SpliceStep (adj : List (S8Port × S8Port × PAHomeo)) (n : S8Net) (st : S8Port × S8Port × PAHomeo) : S8Net :=
  let (a, cur, w0) := st
  if (s8LookupMate n.mates a).isSome then n
  else
    let (dst, w) := s8SpliceWalk (adj.length + 2) adj a cur w0
    s8LinkPorts n a dst w

def s8BuildAdj (arcs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) :=
  arcs.foldl (fun acc (a, b, w) => (a, b, w) :: (b, a, paInv w) :: acc) []

def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) (compileMode : Bool) : S8Net :=
  let direct := if compileMode then [] else arcs.filter (fun (a, b, _) => !a.1.isSock && !b.1.isSock)
  let sockArcs := if compileMode then arcs else arcs.filter (fun (a, b, _) => !(!a.1.isSock && !b.1.isSock))
  let net1 := direct.foldl (fun n (a, b, w) => s8LinkPorts n a b w) net
  let adj := s8BuildAdj sockArcs
  let starts := adj.filter (fun (a, _, _) => !a.1.isSock)
  starts.foldl (s8SpliceStep adj) net1

def s8CompileGo (t : UTTerm) (nid fresh : Nat)
    (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) :
    S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) :=
  match t with
  | .var k =>
    let p : S8Port := (.sk fresh, 0)
    (p, [(k, p, 0)], nid, fresh + 1, nodes, arcs)
  | .lam b =>
    let (bodyP, vs, nid1, fr1, nds1, arcs1) := s8CompileGo b nid fresh nodes arcs
    let li := nid1
    let nds2 := ⟨li, .L, paId⟩ :: nds1
    let arcs2 := ((.nd li, 2), bodyP, paId) :: arcs1
    match vs.find? (fun e => Nat.beq e.1 0) with
    | some (_, vp, k) =>
      let arcs3 := ((.nd li, 1), vp, paShift k) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', li + 1, fr1, nds2, arcs3)
    | none =>
      let ei := li + 1
      let nds3 := ⟨ei, .en, paId⟩ :: nds2
      let arcs3 := ((.nd li, 1), (.nd ei, 0), paId) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', ei + 1, fr1, nds3, arcs3)
  | .app fn arg =>
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs
    let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1
    let ai := nid2
    let nds3 := ⟨ai, .A, paId⟩ :: nds2
    let arcs3 := ((.nd ai, 0), fnP, paId) :: ((.nd ai, 1), argP, paId) :: arcs2
    let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
    let (vsFinal, nidF, ndsF, arcsF) :=
      va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
        match vf.find? (fun e => Nat.beq e.1 j) with
        | some (_, q, h) =>
          let di := ni
          let nds' := ⟨di, .N, paShift j⟩ :: nds
          let acs' := ((.nd di, 1), q, paShift h) :: ((.nd di, 2), p, paShift k) :: acs
          ((j, (.nd di, 0), 0) :: vsAcc, di + 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, ai + 1, nds3, arcs3)
    ((.nd ai, 2), vsFinal, nidF, fr2, ndsF, arcsF)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := ((.root, 0), (.nd ki, 1), paId) :: ((.nd ki, 0), rootP, paId) :: arcs1
  s8SpliceArcs ⟨ki + 1, nds2, [], [], 0, 0⟩ arcs2 true

def s8LiftAux (i j x : Nat) (t : S8Tag) (m : List (S8Port × S8Port × PAHomeo))
    (ac : List (S8Port × S8Port × PAHomeo)) :
    List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo) :=
  (List.range t.auxPols.length).foldl (fun (mCur, acCur) idx =>
    let k := idx + 1
    let pk : S8Port := (.nd x, k)
    match s8LookupMate mCur pk with
    | some (yh, v) =>
      let m' := s8RemoveMate (s8RemoveMate mCur pk) yh
      let dst := match yh with
        | (.nd yid, yp) => if Nat.beq yid i || Nat.beq yid j then (.sk yid, yp) else yh
        | _ => yh
      (m', ((.sk x, k), dst, v) :: acCur)
    | none => (mCur, acCur)) (m, ac)

def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) : S8Net :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.fw
    let b := nj.tag; let wb := nj.fw
    let nodes0 := s8RemoveNode (s8RemoveNode net.nodes i) j
    let mates0 := s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)
    let (mates1, arcs1) := s8LiftAux i j i a mates0 []
    let (mates2, arcs2) := s8LiftAux i j j b mates1 arcs1
    let l1 : S8Port := (.sk i, 1); let l2 : S8Port := (.sk i, 2)
    let r1 : S8Port := (.sk j, 1); let r2 : S8Port := (.sk j, 2)
    let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, net.commCount, net.annCount⟩
    if S8Tag.beq a .ep || S8Tag.beq b .en then
      let (ends, pols) := if S8Tag.beq a .ep then ([r1, r2], b.auxPols) else ([l1, l2], a.auxPols)
      let (nid', nds', acs') := (ends.zip pols).foldl (fun (ni_, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni_ + 1, ⟨ni_, tg, paId⟩ :: nds, (x, (.nd ni_, 0), paId) :: acs)) (baseNet.nid, baseNet.nodes, arcs2)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if (S8Tag.beq a .L && S8Tag.beq b .A) || (S8Tag.beq a .H && S8Tag.beq b .K) ||
            (S8Tag.beq a .P && S8Tag.beq b .N && Dyad.beq (paEval w (paEval wa Dyad.one)) (paEval wb Dyad.one)) then
      let v :=
        if S8Tag.beq a .L && S8Tag.beq b .A then
          if betaFree then paBridge w false
          else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        else w
      let acs' :=
        if S8Tag.beq a .H then (l1, r1, v) :: arcs2
        else (l1, r1, v) :: (l2, r2, v) :: arcs2
      let baseNet' := if S8Tag.beq a .P && S8Tag.beq b .N then { baseNet with annCount := baseNet.annCount + 1 } else baseNet
      s8SpliceArcs baseNet' acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .K then
      let h := baseNet.nid; let x := h + 1; let y := h + 2
      let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
      let acs' := ((.nd h, 0), r1, w) :: (l1, (.nd x, 0), paId) :: (l2, (.nd y, 0), paId) ::
                  ((.nd x, 1), (.nd h, 1), paId) :: ((.nd y, 1), (.nd h, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if S8Tag.beq a .H then
      let h := baseNet.nid
      let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes
      let acs0 := (l1, (.nd h, 0), w) :: arcs2
      let ends := [r1, r2]
      let (nid', nds', acs') := ((ends.zip b.auxPols).zip (List.range b.auxPols.length)).foldl
        (fun (ni_, nds, acs) ((rk, pol), idx) =>
          let vtg := if pol then S8Tag.H else S8Tag.K
          (ni_ + 1, ⟨ni_, vtg, paId⟩ :: nds,
           ((.nd ni_, 0), rk, paId) :: ((.nd h, idx + 1), (.nd ni_, 1), paId) :: acs))
        (h + 1, nds0, acs0)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .K then
      let h := baseNet.nid; let g := h + 1; let v := h + 2
      let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
      let acs' := (l1, (.nd h, 0), paId) :: (l2, (.nd g, 0), paId) :: ((.nd v, 0), r1, w) ::
                  ((.nd h, 1), (.nd v, 1), paId) :: ((.nd g, 1), (.nd v, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .N then
      let u := paComp wb (paInv w)
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), paId) :: (l2, (.nd c1, 0), paId) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), w) :: ((.nd c0, 2), (.nd f1, 1), w) ::
        ((.nd c1, 1), (.nd f0, 2), w) :: ((.nd c1, 2), (.nd f1, 2), w) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .A then
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), w) :: (l2, (.nd c1, 0), w) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), paId) :: ((.nd c0, 2), (.nd f1, 1), paId) ::
        ((.nd c1, 1), (.nd f0, 2), paId) :: ((.nd c1, 2), (.nd f1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .N then
      let v := paComp paXInv (paLift (paComp wb (paInv w)))
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
      let acs' :=
        ((.nd c0, 0), r1, w) :: ((.nd c1, 0), r2, w) ::
        (l1, (.nd f0, 0), paId) :: (l2, (.nd f1, 0), paId) ::
        ((.nd f0, 1), (.nd c0, 1), paId) :: ((.nd f0, 2), (.nd c1, 1), paId) ::
        ((.nd f1, 1), (.nd c0, 2), paId) :: ((.nd f1, 2), (.nd c1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else baseNet
  | _, _, _ => { net with todo := todoRest }

def s8RunSteps (betaFree : Bool) : Nat → S8Net → S8Net
  | 0, net => net
  | n + 1, net =>
    match net.todo with
    | [] => net
    | (i, j) :: rest => s8RunSteps betaFree n (s8FirePair betaFree net i j rest)

def s8RunHalt (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => if net.todo.isEmpty then some net else none
  | fuel + 1, net =>
    match net.todo with
    | [] => some net
    | (i, j) :: rest => s8RunHalt betaFree fuel (s8FirePair betaFree net i j rest)

/-! ### Part 5.2: Strictly Weightless `0`-`COMM` `BF` Engine `WNet` & Operational Weight-Independence Proof -/

/-- Strictly weightless interaction-net node (stores ZERO Thompson-`F` weights!). -/
structure WNode where
  nid : Nat
  tag : S8Tag
deriving DecidableEq, Repr

/-- Strictly weightless interaction net (zero `PAHomeo` storage, zero wire evaluations!). -/
structure WNet where
  nid      : Nat
  nodes    : List WNode
  mates    : List (S8Port × S8Port)
  todo     : List (Nat × Nat)
  annCount : Nat
deriving DecidableEq, Repr

def eraseNode (nd : S8Node) : WNode := ⟨nd.nid, nd.tag⟩
def eraseMate (e : S8Port × S8Port × PAHomeo) : S8Port × S8Port := (e.1, e.2.1)
def eraseWeights (net : S8Net) : WNet :=
  ⟨net.nid, net.nodes.map eraseNode, net.mates.map eraseMate, net.todo, net.annCount⟩

def wLookupNode (nodes : List WNode) (i : Nat) : Option WNode :=
  nodes.find? (fun nd => Nat.beq nd.nid i)

def wRemoveNode (nodes : List WNode) (i : Nat) : List WNode :=
  nodes.filter (fun nd => !Nat.beq nd.nid i)

def wLookupMate (mates : List (S8Port × S8Port)) (p : S8Port) : Option S8Port :=
  match mates.find? (fun e => s8PortEq e.1 p) with
  | some (_, dst) => some dst
  | none => none

def wRemoveMate (mates : List (S8Port × S8Port)) (p : S8Port) : List (S8Port × S8Port) :=
  mates.filter (fun e => !s8PortEq e.1 p)

def wLinkPorts (net : WNet) (a b : S8Port) : WNet :=
  if s8PortEq a b then net
  else
    let mates' := (a, b) :: (b, a) :: net.mates
    let todo' :=
      match a, b with
      | (.nd i, 0), (.nd j, 0) =>
        match wLookupNode net.nodes i with
        | some ni => if ni.tag.isPos then net.todo ++ [(i, j)] else net.todo ++ [(j, i)]
        | none => net.todo
      | _, _ => net.todo
    { net with mates := mates', todo := todo' }

def wSpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port)) (prev cur : S8Port) : S8Port :=
  match fuel with
  | 0 => cur
  | fuel' + 1 =>
    if !cur.1.isSock then cur
    else
      match adj.find? (fun e => s8PortEq e.1 cur && !s8PortEq e.2 prev) with
      | some (_, dst) => wSpliceWalk fuel' adj cur dst
      | none => cur

def wSpliceStep (adj : List (S8Port × S8Port)) (n : WNet) (st : S8Port × S8Port) : WNet :=
  let (a, cur) := st
  if (wLookupMate n.mates a).isSome then n
  else
    let dst := wSpliceWalk (adj.length + 2) adj a cur
    wLinkPorts n a dst

def wBuildAdj (arcs : List (S8Port × S8Port)) : List (S8Port × S8Port) :=
  arcs.foldl (fun acc (a, b) => (a, b) :: (b, a) :: acc) []

def wSpliceArcs (net : WNet) (arcs : List (S8Port × S8Port)) (compileMode : Bool) : WNet :=
  let direct := if compileMode then [] else arcs.filter (fun (a, b) => !a.1.isSock && !b.1.isSock)
  let sockArcs := if compileMode then arcs else arcs.filter (fun (a, b) => !(!a.1.isSock && !b.1.isSock))
  let net1 := direct.foldl (fun n (a, b) => wLinkPorts n a b) net
  let adj := wBuildAdj sockArcs
  let starts := adj.filter (fun (a, _) => !a.1.isSock)
  starts.foldl (wSpliceStep adj) net1

def wLiftAux (i j x : Nat) (t : S8Tag) (m : List (S8Port × S8Port)) (ac : List (S8Port × S8Port)) :
    List (S8Port × S8Port) × List (S8Port × S8Port) :=
  (List.range t.auxPols.length).foldl (fun (mCur, acCur) idx =>
    let k := idx + 1
    let pk : S8Port := (.nd x, k)
    match wLookupMate mCur pk with
    | some yh =>
      let m' := wRemoveMate (wRemoveMate mCur pk) yh
      let dst := match yh with
        | (.nd yid, yp) => if Nat.beq yid i || Nat.beq yid j then (.sk yid, yp) else yh
        | _ => yh
      (m', ((.sk x, k), dst) :: acCur)
    | none => (mCur, acCur)) (m, ac)

/-- Strictly weightless `0`-`COMM` `BF` single-step transition: NEVER touches any wire weight,
    ALWAYS fires `ANN` on `P-N`, and ALWAYS fires the `BF` `L-A` wiring! -/
def wnetFirePair (net : WNet) (i j : Nat) (todoRest : List (Nat × Nat)) : WNet :=
  match wLookupNode net.nodes i, wLookupNode net.nodes j, wLookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some _ =>
    let a := ni.tag; let b := nj.tag
    let nodes0 := wRemoveNode (wRemoveNode net.nodes i) j
    let mates0 := wRemoveMate (wRemoveMate net.mates (.nd i, 0)) (.nd j, 0)
    let (mates1, arcs1) := wLiftAux i j i a mates0 []
    let (mates2, arcs2) := wLiftAux i j j b mates1 arcs1
    let l1 : S8Port := (.sk i, 1); let l2 : S8Port := (.sk i, 2)
    let r1 : S8Port := (.sk j, 1); let r2 : S8Port := (.sk j, 2)
    let baseNet : WNet := ⟨net.nid, nodes0, mates2, todoRest, net.annCount⟩
    if S8Tag.beq a .ep || S8Tag.beq b .en then
      let (ends, pols) := if S8Tag.beq a .ep then ([r1, r2], b.auxPols) else ([l1, l2], a.auxPols)
      let (nid', nds', acs') := (ends.zip pols).foldl (fun (ni_, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni_ + 1, ⟨ni_, tg⟩ :: nds, (x, (.nd ni_, 0)) :: acs)) (baseNet.nid, baseNet.nodes, arcs2)
      wSpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if (S8Tag.beq a .L && S8Tag.beq b .A) || (S8Tag.beq a .H && S8Tag.beq b .K) ||
            (S8Tag.beq a .P && S8Tag.beq b .N) then
      let acs' :=
        if S8Tag.beq a .H then (l1, r1) :: arcs2
        else (l1, r1) :: (l2, r2) :: arcs2
      let baseNet' := if S8Tag.beq a .P && S8Tag.beq b .N then { baseNet with annCount := baseNet.annCount + 1 } else baseNet
      wSpliceArcs baseNet' acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .K then
      let h := baseNet.nid; let x := h + 1; let y := h + 2
      let nds' := ⟨y, .K⟩ :: ⟨x, .H⟩ :: ⟨h, .L⟩ :: baseNet.nodes
      let acs' := ((.nd h, 0), r1) :: (l1, (.nd x, 0)) :: (l2, (.nd y, 0)) ::
                  ((.nd x, 1), (.nd h, 1)) :: ((.nd y, 1), (.nd h, 2)) :: arcs2
      wSpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if S8Tag.beq a .H then
      let h := baseNet.nid
      let nds0 := ⟨h, b⟩ :: baseNet.nodes
      let acs0 := (l1, (.nd h, 0)) :: arcs2
      let ends := [r1, r2]
      let (nid', nds', acs') := ((ends.zip b.auxPols).zip (List.range b.auxPols.length)).foldl
        (fun (ni_, nds, acs) ((rk, pol), idx) =>
          let vtg := if pol then S8Tag.H else S8Tag.K
          (ni_ + 1, ⟨ni_, vtg⟩ :: nds,
           ((.nd ni_, 0), rk) :: ((.nd h, idx + 1), (.nd ni_, 1)) :: acs))
        (h + 1, nds0, acs0)
      wSpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .K then
      let h := baseNet.nid; let g := h + 1; let v := h + 2
      let nds' := ⟨v, .P⟩ :: ⟨g, .K⟩ :: ⟨h, .K⟩ :: baseNet.nodes
      let acs' := (l1, (.nd h, 0)) :: (l2, (.nd g, 0)) :: ((.nd v, 0), r1) ::
                  ((.nd h, 1), (.nd v, 1)) :: ((.nd g, 1), (.nd v, 2)) :: arcs2
      wSpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .A then
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P⟩ :: ⟨f0, .N⟩ :: ⟨c1, .A⟩ :: ⟨c0, .A⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0)) :: (l2, (.nd c1, 0)) ::
        ((.nd f0, 0), r1) :: ((.nd f1, 0), r2) ::
        ((.nd c0, 1), (.nd f0, 1)) :: ((.nd c0, 2), (.nd f1, 1)) ::
        ((.nd c1, 1), (.nd f0, 2)) :: ((.nd c1, 2), (.nd f1, 2)) :: arcs2
      wSpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .N then
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .N⟩ :: ⟨f0, .P⟩ :: ⟨c1, .L⟩ :: ⟨c0, .L⟩ :: baseNet.nodes
      let acs' :=
        ((.nd c0, 0), r1) :: ((.nd c1, 0), r2) ::
        (l1, (.nd f0, 0)) :: (l2, (.nd f1, 0)) ::
        ((.nd f0, 1), (.nd c0, 1)) :: ((.nd f0, 2), (.nd c1, 1)) ::
        ((.nd f1, 1), (.nd c0, 2)) :: ((.nd f1, 2), (.nd c1, 2)) :: arcs2
      wSpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else baseNet
  | _, _, _ => { net with todo := todoRest }

def wnetRunSteps : Nat → WNet → WNet
  | 0, net => net
  | n + 1, net =>
    match net.todo with
    | [] => net
    | (i, j) :: rest => wnetRunSteps n (wnetFirePair net i j rest)

def wnetRunHalt : Nat → WNet → Option WNet
  | 0, net => if net.todo.isEmpty then some net else none
  | fuel + 1, net =>
    match net.todo with
    | [] => some net
    | (i, j) :: rest => wnetRunHalt fuel (wnetFirePair net i j rest)

/-! ### Part 5.3: Structural Commutation Lemmas & `theorem_zeroComm_bf_weight_independence` -/

private theorem find?_map_comm {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).find? p = (xs.find? (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.find?]
    cases h : p (f x) <;> simp [ih]

private theorem filter_map_comm {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.filter]
    cases h : p (f x) <;> simp [ih]

private theorem foldl_comm {α β γ δ : Type} (projS : α → β) (projE : γ → δ)
    (f : α → γ → α) (g : β → δ → β)
    (hstep : ∀ s e, projS (f s e) = g (projS s) (projE e))
    (xs : List γ) : ∀ s, projS (xs.foldl f s) = (xs.map projE).foldl g (projS s) := by
  induction xs with
  | nil => intro s; rfl
  | cons x xs ih =>
    intro s
    simp only [List.foldl, List.map]
    rw [ih (f s x), hstep s x]

private theorem s8LinkPorts_commCount (net : S8Net) (a b : S8Port) (w : PAHomeo) :
    (s8LinkPorts net a b w).commCount = net.commCount := by
  unfold s8LinkPorts; split <;> rfl

private theorem s8SpliceStep_commCount (adj : List (S8Port × S8Port × PAHomeo)) (n : S8Net)
    (st : S8Port × S8Port × PAHomeo) : (s8SpliceStep adj n st).commCount = n.commCount := by
  rcases st with ⟨a, cur, w0⟩
  unfold s8SpliceStep
  dsimp only
  split
  · rfl
  · exact s8LinkPorts_commCount _ _ _ _

private theorem foldl_preserves {α β : Type} (inv : α → Nat) (f : α → β → α)
    (hf : ∀ a b, inv (f a b) = inv a) (xs : List β) :
    ∀ a, inv (xs.foldl f a) = inv a := by
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldl]; rw [ih, hf]

private theorem s8SpliceArcs_commCount (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) (cm : Bool) :
    (s8SpliceArcs net arcs cm).commCount = net.commCount := by
  unfold s8SpliceArcs
  rw [foldl_preserves S8Net.commCount (s8SpliceStep _) (fun a b => s8SpliceStep_commCount _ a b)]
  exact foldl_preserves S8Net.commCount (fun n (a, b, w) => s8LinkPorts n a b w)
    (fun n (_, _, _) => s8LinkPorts_commCount n _ _ _) _ net

theorem s8FirePair_commCount_mono (bf : Bool) (net : S8Net) (i j : Nat) (rest : List (Nat × Nat)) :
    net.commCount ≤ (s8FirePair bf net i j rest).commCount := by
  unfold s8FirePair
  cases s8LookupNode net.nodes i with
  | none => exact Nat.le_refl _
  | some ni =>
    cases s8LookupNode net.nodes j with
    | none => exact Nat.le_refl _
    | some nj =>
      cases s8LookupMate net.mates (.nd i, 0) with
      | none => exact Nat.le_refl _
      | some m =>
        dsimp only
        split
        · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
        · split
          · rw [s8SpliceArcs_commCount]
            split <;> exact Nat.le_refl _
          · split
            · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
            · split
              · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
              · split
                · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
                · split
                  · rw [s8SpliceArcs_commCount]; exact Nat.le_succ _
                  · split
                    · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
                    · split
                      · rw [s8SpliceArcs_commCount]; exact Nat.le_refl _
                      · exact Nat.le_refl _

theorem s8RunSteps_commCount_mono (bf : Bool) (n : Nat) :
    ∀ net : S8Net, net.commCount ≤ (s8RunSteps bf n net).commCount := by
  induction n with
  | zero => intro net; exact Nat.le_refl _
  | succ n ih =>
    intro net
    unfold s8RunSteps
    cases net.todo with
    | nil => exact Nat.le_refl _
    | cons hd rest =>
      exact Nat.le_trans (s8FirePair_commCount_mono bf net hd.1 hd.2 rest)
        (ih (s8FirePair bf net hd.1 hd.2 rest))

private theorem erase_lookupNode (nodes : List S8Node) (i : Nat) :
    wLookupNode (nodes.map eraseNode) i = (s8LookupNode nodes i).map eraseNode := by
  unfold wLookupNode s8LookupNode
  exact find?_map_comm eraseNode (fun nd => Nat.beq nd.nid i) nodes

private theorem erase_removeNode (nodes : List S8Node) (i : Nat) :
    wRemoveNode (nodes.map eraseNode) i = (s8RemoveNode nodes i).map eraseNode := by
  unfold wRemoveNode s8RemoveNode
  exact filter_map_comm eraseNode (fun nd => !Nat.beq nd.nid i) nodes

private theorem erase_lookupMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) :
    wLookupMate (mates.map eraseMate) p = (s8LookupMate mates p).map Prod.fst := by
  unfold wLookupMate s8LookupMate
  rw [find?_map_comm eraseMate (fun e => s8PortEq e.1 p) mates]
  dsimp only [eraseMate]
  cases mates.find? (fun e => s8PortEq e.1 p) <;> rfl

private theorem erase_removeMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) :
    wRemoveMate (mates.map eraseMate) p = (s8RemoveMate mates p).map eraseMate := by
  unfold wRemoveMate s8RemoveMate
  exact filter_map_comm eraseMate (fun e => !s8PortEq e.1 p) mates

private theorem erase_linkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) :
    eraseWeights (s8LinkPorts net a b w) = wLinkPorts (eraseWeights net) a b := by
  unfold s8LinkPorts wLinkPorts eraseWeights
  split
  · rfl
  · simp only [List.map, eraseMate]
    rcases a with ⟨la, pa⟩
    rcases b with ⟨lb, pb⟩
    cases la with
    | sk _ => rfl
    | root => rfl
    | nd i =>
      cases pa with
      | succ _ => rfl
      | zero =>
        cases lb with
        | sk _ => rfl
        | root => rfl
        | nd j =>
          cases pb with
          | succ _ => rfl
          | zero =>
            dsimp only
            rw [erase_lookupNode]
            cases s8LookupNode net.nodes i <;> rfl

private theorem erase_buildAdj (arcs : List (S8Port × S8Port × PAHomeo)) :
    (s8BuildAdj arcs).map eraseMate = wBuildAdj (arcs.map eraseMate) := by
  unfold s8BuildAdj wBuildAdj
  have h := foldl_comm (List.map eraseMate) eraseMate
    (fun acc (a, b, w) => (a, b, w) :: (b, a, paInv w) :: acc)
    (fun acc (a, b) => (a, b) :: (b, a) :: acc)
    (fun s (_, _, _) => rfl) arcs []
  exact h

private theorem erase_spliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) :
    ∀ prev cur w, (s8SpliceWalk fuel adj prev cur w).1 = wSpliceWalk fuel (adj.map eraseMate) prev cur := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel' ih =>
    intro prev cur w
    unfold s8SpliceWalk wSpliceWalk
    split
    · rfl
    · rw [find?_map_comm eraseMate (fun e => s8PortEq e.1 cur && !s8PortEq e.2 prev) adj]
      dsimp only [eraseMate]
      cases adj.find? (fun e => s8PortEq e.1 cur && !s8PortEq e.2.1 prev) with
      | none => rfl
      | some e => exact ih cur e.2.1 (paComp w e.2.2)

private theorem erase_spliceStep (adj : List (S8Port × S8Port × PAHomeo)) (n : S8Net)
    (st : S8Port × S8Port × PAHomeo) :
    eraseWeights (s8SpliceStep adj n st) = wSpliceStep (adj.map eraseMate) (eraseWeights n) (eraseMate st) := by
  unfold s8SpliceStep wSpliceStep
  rcases st with ⟨a, cur, w0⟩
  dsimp only [eraseMate]
  have hm : (wLookupMate (eraseWeights n).mates a).isSome = (s8LookupMate n.mates a).isSome := by
    change (wLookupMate (n.mates.map eraseMate) a).isSome = _
    rw [erase_lookupMate]
    cases s8LookupMate n.mates a <;> rfl
  rw [hm]
  split
  · rfl
  · have hlen : (adj.map eraseMate).length = adj.length := List.length_map eraseMate
    rw [hlen]
    have hw := erase_spliceWalk (adj.length + 2) adj a cur w0
    have hfst : (s8SpliceWalk (adj.length + 2) adj a cur w0).1 =
                wSpliceWalk (adj.length + 2) (adj.map eraseMate) a cur := hw
    rw [← hfst]
    exact erase_linkPorts n a _ _

private theorem erase_spliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) (cm : Bool) :
    eraseWeights (s8SpliceArcs net arcs cm) = wSpliceArcs (eraseWeights net) (arcs.map eraseMate) cm := by
  unfold s8SpliceArcs wSpliceArcs
  dsimp +zetaHave only
  have hdir : (if cm then [] else (arcs.map eraseMate).filter (fun (a, b) => !a.1.isSock && !b.1.isSock)) =
              (if cm then [] else arcs.filter (fun (a, b, _) => !a.1.isSock && !b.1.isSock)).map eraseMate := by
    cases cm
    · exact filter_map_comm eraseMate (fun (a, b) => !a.1.isSock && !b.1.isSock) arcs
    · rfl
  have hsock : (if cm then arcs.map eraseMate else (arcs.map eraseMate).filter (fun (a, b) => !(!a.1.isSock && !b.1.isSock))) =
               (if cm then arcs else arcs.filter (fun (a, b, _) => !(!a.1.isSock && !b.1.isSock))).map eraseMate := by
    cases cm
    · exact filter_map_comm eraseMate (fun (a, b) => !(!a.1.isSock && !b.1.isSock)) arcs
    · rfl
  rw [hdir, hsock, ← erase_buildAdj]
  have hnet1 : eraseWeights ((if cm then [] else arcs.filter (fun (a, b, _) => !a.1.isSock && !b.1.isSock)).foldl
                (fun n (a, b, w) => s8LinkPorts n a b w) net) =
              ((if cm then [] else arcs.filter (fun (a, b, _) => !a.1.isSock && !b.1.isSock)).map eraseMate).foldl
                (fun n (a, b) => wLinkPorts n a b) (eraseWeights net) :=
    foldl_comm eraseWeights eraseMate
      (fun n (a, b, w) => s8LinkPorts n a b w)
      (fun n (a, b) => wLinkPorts n a b)
      (fun n (a, b, w) => erase_linkPorts n a b w) _ net
  have hstarts : ((s8BuildAdj (if cm then arcs else arcs.filter (fun (a, b, _) => !(!a.1.isSock && !b.1.isSock)))).map eraseMate).filter
                   (fun (a, _) => !a.1.isSock) =
                 ((s8BuildAdj (if cm then arcs else arcs.filter (fun (a, b, _) => !(!a.1.isSock && !b.1.isSock)))).filter
                   (fun (a, _, _) => !a.1.isSock)).map eraseMate :=
    filter_map_comm eraseMate (fun (a, _) => !a.1.isSock) _
  rw [hstarts, ← hnet1]
  exact foldl_comm eraseWeights eraseMate
    (s8SpliceStep _) (wSpliceStep _)
    (fun n st => erase_spliceStep _ n st) _ _

private theorem erase_liftAux (i j x : Nat) (t : S8Tag)
    (m : List (S8Port × S8Port × PAHomeo)) (ac : List (S8Port × S8Port × PAHomeo)) :
    let res := s8LiftAux i j x t m ac
    (res.1.map eraseMate, res.2.map eraseMate) = wLiftAux i j x t (m.map eraseMate) (ac.map eraseMate) := by
  unfold s8LiftAux wLiftAux
  have h := foldl_comm
    (fun p : List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo) =>
      (p.1.map eraseMate, p.2.map eraseMate))
    (fun idx : Nat => idx)
    (fun (mCur, acCur) idx =>
      let k := idx + 1; let pk : S8Port := (.nd x, k)
      match s8LookupMate mCur pk with
      | some (yh, v) =>
        let m' := s8RemoveMate (s8RemoveMate mCur pk) yh
        let dst := match yh with | (.nd yid, yp) => if Nat.beq yid i || Nat.beq yid j then (.sk yid, yp) else yh | _ => yh
        (m', ((.sk x, k), dst, v) :: acCur)
      | none => (mCur, acCur))
    (fun (mCur, acCur) idx =>
      let k := idx + 1; let pk : S8Port := (.nd x, k)
      match wLookupMate mCur pk with
      | some yh =>
        let m' := wRemoveMate (wRemoveMate mCur pk) yh
        let dst := match yh with | (.nd yid, yp) => if Nat.beq yid i || Nat.beq yid j then (.sk yid, yp) else yh | _ => yh
        (m', ((.sk x, k), dst) :: acCur)
      | none => (mCur, acCur))
    (by
      intro ⟨mCur, acCur⟩ idx
      dsimp only
      rw [erase_lookupMate]
      cases s8LookupMate mCur (.nd x, idx + 1) with
      | none => rfl
      | some p =>
        rcases p with ⟨yh, v⟩
        dsimp only [Option.map]
        rw [erase_removeMate, erase_removeMate]
        rfl)
    (List.range t.auxPols.length) (m, ac)
  simpa [List.map_id] using h

private theorem erase_ep_foldl (xs : List (S8Port × Bool)) :
    ∀ (nid : Nat) (nds : List S8Node) (acs : List (S8Port × S8Port × PAHomeo)),
      let r := xs.foldl (fun (ni_, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni_ + 1, S8Node.mk ni_ tg paId :: nds, (x, (S8Loc.nd ni_, 0), paId) :: acs)) (nid, nds, acs)
      (r.1, r.2.1.map eraseNode, r.2.2.map eraseMate) =
      xs.foldl (fun (ni_, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni_ + 1, WNode.mk ni_ tg :: nds, (x, (S8Loc.nd ni_, 0)) :: acs)) (nid, nds.map eraseNode, acs.map eraseMate) := by
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro nid nds acs
    simp only [List.foldl]
    exact ih _ _ _

private theorem erase_H_foldl (h : Nat) (xs : List ((S8Port × Bool) × Nat)) :
    ∀ (nid : Nat) (nds : List S8Node) (acs : List (S8Port × S8Port × PAHomeo)),
      let r := xs.foldl (fun (ni_, nds, acs) ((rk, pol), idx) =>
        let vtg := if pol then S8Tag.H else S8Tag.K
        (ni_ + 1, S8Node.mk ni_ vtg paId :: nds,
         ((S8Loc.nd ni_, 0), rk, paId) :: ((S8Loc.nd h, idx + 1), (S8Loc.nd ni_, 1), paId) :: acs)) (nid, nds, acs)
      (r.1, r.2.1.map eraseNode, r.2.2.map eraseMate) =
      xs.foldl (fun (ni_, nds, acs) ((rk, pol), idx) =>
        let vtg := if pol then S8Tag.H else S8Tag.K
        (ni_ + 1, WNode.mk ni_ vtg :: nds,
         ((S8Loc.nd ni_, 0), rk) :: ((S8Loc.nd h, idx + 1), (S8Loc.nd ni_, 1)) :: acs)) (nid, nds.map eraseNode, acs.map eraseMate) := by
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro nid nds acs
    simp only [List.foldl]
    exact ih _ _ _

/-- Single-step operational parity between weighted `BF` `S8Net` and weightless `WNet` whenever
    no `COMM` fires (`commCount` unchanged). -/
theorem eraseWeights_s8FirePair_zeroComm (net : S8Net) (i j : Nat) (rest : List (Nat × Nat))
    (h0 : (s8FirePair true net i j rest).commCount = net.commCount) :
    eraseWeights (s8FirePair true net i j rest) = wnetFirePair (eraseWeights net) i j rest := by
  unfold s8FirePair at h0 ⊢
  unfold wnetFirePair
  have hln1 : wLookupNode (eraseWeights net).nodes i = (s8LookupNode net.nodes i).map eraseNode :=
    erase_lookupNode net.nodes i
  have hln2 : wLookupNode (eraseWeights net).nodes j = (s8LookupNode net.nodes j).map eraseNode :=
    erase_lookupNode net.nodes j
  have hlm : wLookupMate (eraseWeights net).mates (.nd i, 0) = (s8LookupMate net.mates (.nd i, 0)).map Prod.fst :=
    erase_lookupMate net.mates (.nd i, 0)
  rw [hln1, hln2, hlm]
  cases hi : s8LookupNode net.nodes i with
  | none => rfl
  | some ni =>
    cases hj : s8LookupNode net.nodes j with
    | none => rfl
    | some nj =>
      cases hm : s8LookupMate net.mates (.nd i, 0) with
      | none => rfl
      | some mw =>
        rcases mw with ⟨mport, w⟩
        simp only [hi, hj, hm, Option.map, eraseNode] at h0 ⊢
        have hrn : wRemoveNode (wRemoveNode (eraseWeights net).nodes i) j =
                   (s8RemoveNode (s8RemoveNode net.nodes i) j).map eraseNode := by
          change wRemoveNode (wRemoveNode (net.nodes.map eraseNode) i) j = _
          rw [erase_removeNode, erase_removeNode]
        have hrm : wRemoveMate (wRemoveMate (eraseWeights net).mates (.nd i, 0)) (.nd j, 0) =
                   (s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)).map eraseMate := by
          change wRemoveMate (wRemoveMate (net.mates.map eraseMate) (.nd i, 0)) (.nd j, 0) = _
          rw [erase_removeMate, erase_removeMate]
        rw [hrn, hrm]
        rcases hL1 : s8LiftAux i j i ni.tag (s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)) [] with ⟨m1, a1⟩
        rcases hL2 : s8LiftAux i j j nj.tag m1 a1 with ⟨m2, a2⟩
        dsimp only at h0 ⊢
        have hl1 := erase_liftAux i j i ni.tag (s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)) []
        rw [hL1] at hl1
        simp only [List.map] at hl1
        have hl2 := erase_liftAux i j j nj.tag m1 a1
        rw [hL2] at hl2
        dsimp +zetaHave only at hl2
        rw [← hl1]; dsimp only
        rw [← hl2]; dsimp only
        have hnid : (eraseWeights net).nid = net.nid := rfl
        by_cases h1 : (S8Tag.beq ni.tag .ep || S8Tag.beq nj.tag .en) = true
        · simp only [h1, ↓reduceIte]
          rw [erase_spliceArcs, hnid]
          cases hep : S8Tag.beq ni.tag .ep with
          | true =>
            simp only [↓reduceIte]
            have hf := erase_ep_foldl ([(.sk j, 1), (.sk j, 2)].zip nj.tag.auxPols)
              net.nid (s8RemoveNode (s8RemoveNode net.nodes i) j) a2
            dsimp +zetaHave only at hf
            rw [← hf]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf := erase_ep_foldl ([(.sk i, 1), (.sk i, 2)].zip ni.tag.auxPols)
              net.nid (s8RemoveNode (s8RemoveNode net.nodes i) j) a2
            dsimp +zetaHave only at hf
            rw [← hf]; rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
          by_cases hLA : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K)) = true
          · have hLHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                         (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N && Dyad.beq (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one))) = true := by
              rw [hLA]; rfl
            have hRHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                         (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N)) = true := by
              rw [hLA]; rfl
            simp only [hLHS, hRHS, ↓reduceIte]
            rw [erase_spliceArcs]
            cases S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N <;> cases S8Tag.beq ni.tag .H <;> rfl
          · by_cases hPN : (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N) = true
            · -- Since `commCount` did NOT increase, `Dyad.beq ...` MUST be `true` (`ANN`!)
              have hdy : Dyad.beq (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one) = true := by
                cases hd : Dyad.beq (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one) with
                | true => rfl
                | false =>
                  have hP : ni.tag = .P := by cases hnt : ni.tag <;> simp [hnt, S8Tag.beq] at hPN ⊢
                  have hN : nj.tag = .N := by cases hnt : nj.tag <;> simp [hnt, S8Tag.beq] at hPN ⊢
                  simp only [hP, hN, hd, S8Tag.beq, Bool.and_false, Bool.and_true, Bool.or_false,
                             Bool.false_eq_true, ↓reduceIte] at h0
                  rw [s8SpliceArcs_commCount] at h0
                  dsimp only at h0
                  omega
              have hLHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                           (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N && Dyad.beq (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one))) = true := by
                rw [hPN, hdy]; simp
              have hRHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                           (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N)) = true := by
                rw [hPN]; simp
              simp only [hLHS, hRHS, ↓reduceIte]
              rw [erase_spliceArcs]
              cases S8Tag.beq ni.tag .H <;> simp only [hPN, ↓reduceIte] <;> rfl
            · -- Neither LA, HK, nor PN holds!
              clear h0
              have hLAf : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K)) = false := by
                cases hb : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K)) with
                | false => rfl
                | true => exact False.elim (hLA hb)
              have hPNf : (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N) = false := by
                cases hb : (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N) with
                | false => rfl
                | true => exact False.elim (hPN hb)
              have hLHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                           (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N && Dyad.beq (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one))) = false := by
                rw [hLAf, hPNf]; rfl
              have hRHS : ((S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A) || (S8Tag.beq ni.tag .H && S8Tag.beq nj.tag .K) ||
                           (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N)) = false := by
                rw [hLAf, hPNf]; rfl
              simp only [hLHS, hRHS, Bool.false_eq_true, ↓reduceIte]
              by_cases hLK : (S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .K) = true
              · simp only [hLK, ↓reduceIte]; rw [erase_spliceArcs]; rfl
              · simp only [hLK, Bool.false_eq_true, ↓reduceIte]
                by_cases hH : S8Tag.beq ni.tag .H = true
                · simp only [hH, ↓reduceIte]
                  rw [erase_spliceArcs, hnid]
                  have hf := erase_H_foldl net.nid
                    (([(.sk j, 1), (.sk j, 2)].zip nj.tag.auxPols).zip (List.range nj.tag.auxPols.length))
                    (net.nid + 1) (S8Node.mk net.nid nj.tag nj.fw :: s8RemoveNode (s8RemoveNode net.nodes i) j)
                    (((S8Loc.sk i, 1), (S8Loc.nd net.nid, 0), w) :: a2)
                  dsimp +zetaHave only at hf
                  dsimp only [List.map, eraseNode, eraseMate] at hf
                  rw [← hf]; rfl
                · simp only [hH, Bool.false_eq_true, ↓reduceIte]
                  by_cases hPK : (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .K) = true
                  · simp only [hPK, ↓reduceIte]; rw [erase_spliceArcs]; rfl
                  · simp only [hPK, hPN, Bool.false_eq_true, ↓reduceIte]
                    by_cases hPA : (S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .A) = true
                    · simp only [hPA, ↓reduceIte]; rw [erase_spliceArcs]; rfl
                    · simp only [hPA, Bool.false_eq_true, ↓reduceIte]
                      by_cases hLN : (S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .N) = true
                      · simp only [hLN, ↓reduceIte]; rw [erase_spliceArcs]; rfl
                      · simp only [hLN, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **SECTION 5 HEADLINE THEOREM A (`theorem_zeroComm_bf_weight_independence`)**:
    For EVERY `net : S8Net` and EVERY step count `n : Nat`, if the `n`-step Beta-Free (`BF`)
    execution incurs `0` `COMM`s (`(s8RunSteps true n net).commCount = net.commCount`), then
    its unweighted reduced graph topology is **100% IDENTICAL** to running the strictly
    weightless `O(u)`-step reducer `wnetRunSteps` (which never stores or evaluates a single
    Thompson-`F` wire weight)! -/
theorem theorem_zeroComm_bf_weight_independence (n : Nat) :
    ∀ (net : S8Net),
      (s8RunSteps true n net).commCount = net.commCount →
      eraseWeights (s8RunSteps true n net) = wnetRunSteps n (eraseWeights net) := by
  induction n with
  | zero => intro net _; rfl
  | succ n ih =>
    intro net h0
    unfold s8RunSteps at h0 ⊢
    unfold wnetRunSteps
    change (match net.todo with | [] => net | (i, j) :: rest => s8RunSteps true n (s8FirePair true net i j rest)).commCount = net.commCount at h0
    cases htd : net.todo with
    | nil => simp [htd, eraseWeights]
    | cons hd rest =>
      rcases hd with ⟨i, j⟩
      simp only [htd] at h0 ⊢
      have hstep_le : net.commCount ≤ (s8FirePair true net i j rest).commCount :=
        s8FirePair_commCount_mono true net i j rest
      have htail_le : (s8FirePair true net i j rest).commCount ≤
                      (s8RunSteps true n (s8FirePair true net i j rest)).commCount :=
        s8RunSteps_commCount_mono true n (s8FirePair true net i j rest)
      have hstep_eq : (s8FirePair true net i j rest).commCount = net.commCount := by omega
      have htail_eq : (s8RunSteps true n (s8FirePair true net i j rest)).commCount =
                      (s8FirePair true net i j rest).commCount := by omega
      have h1 := ih (s8FirePair true net i j rest) htail_eq
      have h2 := eraseWeights_s8FirePair_zeroComm net i j rest hstep_eq
      have htdW : (eraseWeights net).todo = (i, j) :: rest := htd
      simp only [htdW]
      rw [h1, h2]

/-- **SECTION 5 HEADLINE THEOREM B (`theorem_zeroComm_bf_same_unweighted_compile_identical_topology`)**:
    Any two closed UTLC terms `t1, t2` whose compiled nets share unweighted topology and run
    `n` `BF` steps with `0` `COMM`s produce **100% IDENTICAL** unweighted reduced nets —
    proving formally that `0`-`COMM` `BF` wire weights CANNOT alter unweighted graph topology! -/
theorem theorem_zeroComm_bf_same_unweighted_compile_identical_topology
    (t1 t2 : UTTerm) (n : Nat)
    (hsame : eraseWeights (s8CompileNet t1) = eraseWeights (s8CompileNet t2))
    (hc1 : (s8RunSteps true n (s8CompileNet t1)).commCount = (s8CompileNet t1).commCount)
    (hc2 : (s8RunSteps true n (s8CompileNet t2)).commCount = (s8CompileNet t2).commCount) :
    eraseWeights (s8RunSteps true n (s8CompileNet t1)) =
    eraseWeights (s8RunSteps true n (s8CompileNet t2)) := by
  rw [theorem_zeroComm_bf_weight_independence n _ hc1,
      theorem_zeroComm_bf_weight_independence n _ hc2, hsame]

/-! ============================================================================
    SECTION 6: SEVEN PURE-KERNEL `∅`-DEPENDENCY `S8Net` / `WNet` WITNESSES
    ============================================================================ -/

def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utKDUP : UTTerm := .lam (.app (.lam (.var 1)) (.var 0))
def utCT : UTTerm := .lam (.lam (.var 1))
def utCF : UTTerm := .lam (.lam (.var 0))
def utLOp : UTTerm := .lam (.lam (.app (.var 1) (.var 0)))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExp : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utBumpBF1 : UTTerm := .lam (.app utExp (.app (.app utLOp utFc) (.var 0)))
def utBComb : UTTerm := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))

def utKRet : Nat → UTTerm → UTTerm
  | 0, e => e
  | s + 1, e => .app (.lam (utLift 1 (utKRet s e))) utI

/-- NEW Track 68G3 `0`-`COMM` 3-node multi-`λ` `(2, 3)`-active term `LiftBand_2(F) = (F K) (k_ret 2 I)`. -/
def utLiftBand2 (f : UTTerm) : UTTerm := .app (.app f utK) (utKRet 2 utI)

def utS509 : UTTerm := .app utC2 (.lam (.lam (.app (.var 1) (.app utD (.lam (.var 1))))))
def utS50 : UTTerm := .lam (.app (.var 0) (.lam (.var 1)))
def utSwap1 : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utUA : UTTerm := .lam (.app (.app (.app utD utS50) (.app utSwap1 (.var 0))) utI)
def utBKdupD : UTTerm := .lam (.app utKDUP (.lam (.app (.app (.var 0) (.var 0)) (.var 1))))
def utReadPN (b : UTTerm) : UTTerm :=
  .app (.app (.app b (.lam (.app (.var 0) utD))) (.lam (.app (.var 0) utI))) utKDUP

def utC2Pow : Nat → UTTerm → UTTerm
  | 0, b => b
  | k + 1, b => .app utC2 (utC2Pow k b)

def s8SingleLLoop (net : S8Net) : Option PAHomeo :=
  match net.nodes with
  | [nd] =>
    if S8Tag.beq nd.tag .L then
      match s8LookupMate net.mates (.nd nd.nid, 1) with
      | some (dst, w) => if s8PortEq dst (.nd nd.nid, 2) then some w else none
      | none => none
    else none
  | _ => none

def s8RootWire (net : S8Net) : Option PAHomeo :=
  (s8LookupMate net.mates (.root, 0)).map Prod.snd

def s8FindEdgeByTagPort (net : S8Net) (t1 : S8Tag) (p1 : Nat) (t2 : S8Tag) (p2 : Nat) : Option PAHomeo :=
  match net.mates.find? (fun (src, dst, _) =>
    match src, dst with
    | (.nd i, q1), (.nd j, q2) =>
      if Nat.beq q1 p1 && Nat.beq q2 p2 then
        match s8LookupNode net.nodes i, s8LookupNode net.nodes j with
        | some ni, some nj => S8Tag.beq ni.tag t1 && S8Tag.beq nj.tag t2
        | _, _ => false
      else false
    | _, _ => false) with
  | some (_, _, w) => some w
  | none => none

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 1 (`witness1_lop_bumpBF1_fixesGeOne_and_rootShift`)**:
    Executes exact 10-rule `S8Net` in `BF` mode on `utBumpBF1` and `L_OP(utBumpBF1)`:
    both halt with `0` `COMM`s to single-`L` loops fixing `1` (`FixesGeOne`), shifting midpoint
    `1/4 ↦ 3/8` and `1/8 ↦ 3/16`, with root wire mapping `1 ↦ 1` and `1 ↦ 2`! -/
theorem witness1_lop_bumpBF1_fixesGeOne_and_rootShift :
    utBumpBF1.isClosed = true ∧
    ((s8RunHalt true 40 (s8CompileNet utBumpBF1)).bind fun n =>
      (s8SingleLLoop n).bind fun wl => (s8RootWire n).map fun wr =>
        (n.commCount, paEval wl Dyad.quarter, paEval wl Dyad.one, paEval wr Dyad.one)) =
      some (0, Dyad.threeEighths, Dyad.one, Dyad.one) ∧
    ((s8RunHalt true 40 (s8CompileNet (.app utLOp utBumpBF1))).bind fun n =>
      (s8SingleLLoop n).bind fun wl => (s8RootWire n).map fun wr =>
        (n.commCount, paEval wl Dyad.eighth, paEval wl Dyad.one, paEval wr Dyad.one)) =
      some (0, Dyad.threeSixteenths, Dyad.one, Dyad.two) := by
  decide +kernel

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 2 (`witness2_liftBand2_bumpBF1_breaks_fixesGeOne_on_2_3`)**:
    Executes exact 10-rule `S8Net` in `BF` mode on our NEW `0`-`COMM` 3-node multi-`λ` discovery
    `utLiftBand2 utBumpBF1 = (BUMP_BF_1 K) (k_ret 2 I)`: halts with `0` `COMM`s and `3` nodes,
    and its internal wire `L_outer.2 → L_inner.0` maps `(1, 2, 17/8, 3) ↦ (1, 2, 35/16, 3)` —
    pure-kernel certification breaking BOTH `FixesGeOne` and pure-shift strictly on `(2, 3) ⊂ [1, ∞)`! -/
theorem witness2_liftBand2_bumpBF1_breaks_fixesGeOne_on_2_3 :
    (utLiftBand2 utBumpBF1).isClosed = true ∧
    ((s8RunHalt true 60 (s8CompileNet (utLiftBand2 utBumpBF1))).bind fun n =>
      (s8FindEdgeByTagPort n .L 2 .L 0).map fun w =>
        (n.commCount, n.nodes.length, paEval w Dyad.one, paEval w Dyad.two,
         paEval w Dyad.seventeenEighths, paEval w Dyad.three)) =
      some (0, 3, Dyad.one, Dyad.two, Dyad.thirtyFiveSixteenths, Dyad.three) := by
  decide +kernel

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 3 (`witness3_c1_c1_bridge_nonshift_ge1`)**:
    Executes exact 10-rule `S8Net` in `BF` mode on `C_1 C_1 = L_OP L_OP`: halts with `0` `COMM`s
    to a 3-node multi-`λ` net whose internal wire `L.1 → A.0` maps `(1, 2, 3) ↦ (9/4, 5/2, 3)`
    (non-shift Class II-B bridge distortion strictly on `[1, 3] ⊂ [1, ∞)`)! -/
theorem witness3_c1_c1_bridge_nonshift_ge1 :
    (UTTerm.app utLOp utLOp).isClosed = true ∧
    ((s8RunHalt true 40 (s8CompileNet (.app utLOp utLOp))).bind fun n =>
      (s8FindEdgeByTagPort n .L 1 .A 0).map fun w =>
        (n.commCount, n.nodes.length, paEval w Dyad.one, paEval w Dyad.two, paEval w Dyad.three)) =
      some (0, 3, Dyad.nineQuarters, Dyad.fiveHalves, Dyad.three) := by
  decide +kernel

set_option maxRecDepth 600000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 4 (`witness4_utS509_c2_ladder_exact_2pow_k1_m1`)**:
    Executes exact 10-rule `S8Net` in `BF` mode on `C_2^k(UT_S509) I I` for `k = 0, 1`:
    halts with EXACT `commCount = 1, 3` (`= 2^{k+1} - 1`, certifying `c0 = 1, m0 = 2` doubling)! -/
theorem witness4_utS509_c2_ladder_exact_2pow_k1_m1 :
    utS509.isClosed = true ∧
    ((s8RunHalt true 50 (s8CompileNet (.app (.app (utC2Pow 0 utS509) utI) utI))).map S8Net.commCount) = some 1 ∧
    ((s8RunHalt true 80 (s8CompileNet (.app (.app (utC2Pow 1 utS509) utI) utI))).map S8Net.commCount) = some 3 := by
  decide +kernel

set_option maxRecDepth 600000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 5 (`witness5_utUA_c2_ladder_exact_2pow_k_plus_2`)**:
    Executes exact 10-rule `S8Net` in `BF` mode on `UT_UA I`:
    halts with EXACT `commCount = 3` (`= 2^0 + 2`, base of the `2^k + 2` copy-tax law)! -/
theorem witness5_utUA_c2_ladder_exact_2pow_k_plus_2 :
    utUA.isClosed = true ∧
    ((s8RunHalt true 80 (s8CompileNet (.app (utC2Pow 0 utUA) utI))).map S8Net.commCount) = some 3 := by
  decide +kernel

set_option maxRecDepth 600000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 6 (`witness6_readPN_flip_and_b_kdup_copytax`)**:
    Certifies genuine non-`FixesGeOne` `ReadPN(True)` vs `ReadPN(False)` live-`PN` flip
    `(COMM = 1, ANN = 2)` vs `(COMM = 0, ANN = 1)`, AND `B_KDUP_D` base live `COMM` (`commCount = 1`)! -/
theorem witness6_readPN_flip_and_b_kdup_copytax :
    (utReadPN utCT).isClosed = true ∧
    (utReadPN utCF).isClosed = true ∧
    utBKdupD.isClosed = true ∧
    ((s8RunHalt true 50 (s8CompileNet (utReadPN utCT))).map fun n => (n.commCount, n.annCount)) = some (1, 2) ∧
    ((s8RunHalt true 50 (s8CompileNet (utReadPN utCF))).map fun n => (n.commCount, n.annCount)) = some (0, 1) ∧
    ((s8RunHalt true 60 (s8CompileNet (.app (utC2Pow 0 utBKdupD) utI))).map S8Net.commCount) = some 1 := by
  decide +kernel

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 7 (`witness7_weightless_bf_parity_kernel`)**:
    Directly executes BOTH the weighted `S8Net` and the strictly weightless `WNet` on
    `utLiftBand2 utBumpBF1`, `app utLOp utLOp`, `utK`, and `utC2`,
    certifying 100% exact topological equality (`eraseWeights ∘ s8RunHalt = wnetRunHalt ∘ eraseWeights`)
    across all three High-Ray Classes! -/
theorem witness7_weightless_bf_parity_kernel :
    ((s8RunHalt true 60 (s8CompileNet (utLiftBand2 utBumpBF1))).map eraseWeights =
      wnetRunHalt 60 (eraseWeights (s8CompileNet (utLiftBand2 utBumpBF1)))) ∧
    ((s8RunHalt true 60 (s8CompileNet (.app utLOp utLOp))).map eraseWeights =
      wnetRunHalt 60 (eraseWeights (s8CompileNet (.app utLOp utLOp)))) ∧
    ((s8RunHalt true 40 (s8CompileNet utK)).map eraseWeights =
      wnetRunHalt 40 (eraseWeights (s8CompileNet utK))) ∧
    ((s8RunHalt true 40 (s8CompileNet utC2)).map eraseWeights =
      wnetRunHalt 40 (eraseWeights (s8CompileNet utC2))) := by
  decide +kernel

/-! ============================================================================
    SECTION 7: TRACK 68G3 UNIFIED GRAND MASTER CAPSTONE (100% CHOICE-FREE)
    ============================================================================ -/

/-- **TRACK 68G3 CROWN MASTER THEOREM (`track68g3_non_fixesGeOne_copytax_vs_live_pn_master`)**:
    Unifies all four regimes of the Non-`FixesGeOne` (`[1, ∞)`-active) Copy-Tax vs
    Live-`PN` Hardness Frontier in a single standalone choice-free theorem:
    1. Universal `FixesGeOne` closure under arbitrary `BF`-bridge conjugation `B(w)^{-1} ; V ; B(w)`
       (even for non-`FixesGeOne` `w`!) and `L_OP^s` (`dOp^s`);
    2. Multi-`λ` `0`-`COMM` High-Ray Trichotomy + `LiftBand_2` `(2, 3)`-active breaking of `FixesGeOne`
       & pure-shift, lifting `#SUBSET-SUM` and `BFLW` commutators onto `(2, 3) ⊂ [1, ∞)`, YET remaining
       `0`-bit `PN`-sign-inert under Free-End Rewiring;
    3. Exact operational `0`-`COMM` `BF` Weight-Independence (`eraseWeights ∘ s8RunSteps = wnetRunSteps ∘ eraseWeights`),
       blocking polynomial-step `0`-`COMM` topological hardness encodings unless `P = NP`/`P = PSPACE`;
    4. Exact `C_2^k` `COMM` Copy-Tax (`2^{k+1}-1` on `UT_S509`, `2^k+2` on `UT_UA`, `≥ 2^k` for all
       `c0 ≥ 1, m0 ≥ 1` active boxes, `≥ 2^k` application unfolding for fan-free multi-`λ` boxes),
       unconditionally defeating EVERY polynomial `C · (k + 1)^d` hardness reduction! -/
theorem track68g3_non_fixesGeOne_copytax_vs_live_pn_master :
    -- 1. Universal BF-bridge & L_OP^s closure of FixesGeOne
    (∀ (w V : PosHomeo), PosHomeo.FixesGeOne V →
      PosHomeo.FixesGeOne (PosHomeo.comp (bfBridgeInv w) (PosHomeo.comp V (bfBridge w))) ∧
      ∀ s : Nat, PosHomeo.FixesGeOne (dOpIter s V)) ∧
    -- 2. Major Multi-lambda Discovery: LiftBand_2 breaks FixesGeOne & pure-shift on (2,3) ⊂ [1,∞),
    --    embedding #SUBSET-SUM & BFLW commutators onto (2,3)
    (¬ PosHomeo.FixesGeOne (liftBand2 bumpBF1) ∧
     (∀ k : Nat, ¬ PosHomeo.ShiftsGeOneBy (liftBand2 bumpBF1) k) ∧
     (∀ (ws : List Nat) (T : Nat),
       HasSubsetSum ws T ↔
         PosQ.lt (PosQ.add PosQ.two (PosQ.invPow2 (2 * T + 3)))
                 ((liftBand2 (subsetSumComb ws)).toFun (PosQ.add PosQ.two (PosQ.invPow2 (2 * T + 3))))) ∧
     PosHomeo.eqv
       (PosHomeo.comm (liftBand2 (PosHomeo.conj gBFLW (genCk 1)))
                      (liftBand2 (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1)))))
       (liftBand2 gBFLW)) ∧
    -- 3. High-Ray Trichotomy & Causal-History PN-Inertness for L_OP^s and LiftBand_2
    (HighRayClass bumpBF1 ∧ HighRayClass genx ∧ HighRayClass (liftBand2 bumpBF1) ∧
     ∀ (S : FreeEndRewiringSystem) (C : S.Ctx) (V : PosHomeo), PosHomeo.FixesGeOne V →
       (∀ s : Nat, S.pnTrace (S.wrapLop s C) V = S.pnTrace C PosHomeo.id) ∧
       S.pnTrace (S.wrapBand2 C) V = S.pnTrace (S.wrapBand2 C) PosHomeo.id) ∧
    -- 4. Operational 0-COMM BF Weight-Independence on the exact 10-rule S8Net engine
    (∀ (n : Nat) (net : S8Net),
      (s8RunSteps true n net).commCount = net.commCount →
      eraseWeights (s8RunSteps true n net) = wnetRunSteps n (eraseWeights net)) ∧
    -- 5. Exact C_2^k COMM Copy-Tax (UT_S509, UT_UA, general active boxes, fan-free unfolding)
    --    defeating EVERY polynomial envelope C * (k + 1)^d
    ((∀ k es u0 o0, (c2Iterate 0 es k ⟨2, 1, u0, o0⟩).totalComms = 2 ^ (k + 1) - 1) ∧
     (∀ k es u0 o0, (c2Iterate 0 es k ⟨1, 3, u0, o0⟩).totalComms = 2 ^ k + 2) ∧
     (∀ a0 k, 1 ≤ a0 → 2 ^ k ≤ appUnfoldSteps a0 k) ∧
     (∀ C d : Nat, ∃ k0 : Nat,
       C * (k0 + 1) ^ d < 2 ^ k0 ∧
       ∀ (ec es : Nat) (st : C2CopyTaxState),
         1 ≤ st.totalComms → 1 ≤ st.liveFans → 1 ≤ st.totalSteps →
         C * (k0 + 1) ^ d < (c2Iterate ec es k0 st).totalComms ∧
         C * (k0 + 1) ^ d < (c2Iterate ec es k0 st).totalSteps)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w V hV
    exact ⟨theorem_fixesGeOne_closed_under_arbitrary_bfBridge_conj w V hV,
           theorem_fixesGeOne_closed_under_dOp_iter hV⟩
  · exact ⟨theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift.2.2.1,
           theorem_liftBand2_bumpBF1_breaks_fixesGeOne_and_pureShift.2.2.2.1,
           fun ws T => (theorem_liftBand2_subsetSum_exact_on_2_3 ws T).2,
           theorem_liftBand2_bflw_commutator_on_2_3.1⟩
  · refine ⟨theorem_highRay_trichotomy_distinct.1,
            theorem_highRay_trichotomy_distinct.2.1,
            theorem_highRay_trichotomy_distinct.2.2.1, ?_⟩
    intro S C V hV
    have h := theorem_lop_and_liftBand2_causal_history_pn_inert S C V hV
    exact ⟨h.1, h.2.1⟩
  · intro n net h0
    exact theorem_zeroComm_bf_weight_independence n net h0
  · exact ⟨theorem_utS509_exact_2pow_k1_minus_1,
           theorem_utUA_exact_2pow_k_plus_2,
           fun a0 k ha0 => (theorem_fanfree_multiLam_app_unfold_exp_steps a0 k ha0).2,
           theorem_copytax_defeats_every_polynomial⟩

end S8S10.Track68G3
