/-!
# Sprint 52 — Track 52B (Candidate 101 / s8s10-cdd101):
# Symmetric Online `SegSLP ∘ SegSLP` Composition (`compSegSLP_sym`),
# Automatic `O(1)` `.affineRepeat` Self-Squaring (`compSegSLP_self_square_O1`),
# Formal Refutation of `dd_amp_quot_segslp ≤ 3` & `O(log u)`, and
# Constructive Zero-`Classical.choice` Two-Tier Symmetric Quotient `DetPolyRAM` Capstone

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external modules (`Init`-only)
- ZERO forbidden tokens or custom assumptions
- 100% computable executable `SegSLP` / `compSegSLP_sym` / `compSegSLP_sym_auto` / `OrbitBox` / `SymDag` stack
- ZERO `Classical.choice` (`[propext, Quot.sound]` only) on the Highway #2 Two-Tier Quotient `DetPolyRAM` Capstone (`theorem_symmetric_segslp_quotient_detPolyRAM`), `theorem_two_tier_quotient_dd_mul_bound`, `theorem_evalSegSLP_sound`, `theorem_evalSegSLP_polyram_cost`, `theorem_segSlp_inv_sound`, and `theorem_segSlp_distinct_nzSlopeDiffs_le_size`; standard `[propext, Classical.choice, Quot.sound]` only (via `omega` inside `Prop` proofs) on the remaining theorems!
-/

namespace S8S10.SymmetricSegSLPCompositionAndSiege

/-! ============================================================================
    PART 0: Constructive Utilities, Exact `DyadPos` / `DyadInt`, `PAHomeo`, & `SegSLP`
    ============================================================================ -/

def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_step {n : Nat} (h : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k => simp [log2Nat]; congr 1; omega

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a < 2
    · have : log2Nat a = 0 := by
        cases a with
        | zero => exact log2Nat_zero
        | succ m => cases m with | zero => exact log2Nat_one | succ _ => omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_step ha2, log2Nat_step hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have := ih (a / 2) hlt hdiv
      omega

theorem pow2_log2Nat_le {q : Nat} (hq : 1 ≤ q) : 2 ^ log2Nat q ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq2 : q < 2
    · have : q = 1 := by omega
      subst this; simp [log2Nat_one]
    · have h2 : 2 ≤ q := by omega
      rw [log2Nat_step h2]
      have hlt : q / 2 < q := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (q / 2) hlt (by omega)
      have hp : 2 ^ (1 + log2Nat (q / 2)) = 2 * 2 ^ log2Nat (q / 2) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      rw [hp]; omega

theorem pow2_log2Nat_succ_gt (n : Nat) : n < 2 ^ (log2Nat n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · cases n with
      | zero => simp [log2Nat_zero]
      | succ m => cases m with | zero => simp [log2Nat_one] | succ _ => omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_step hge]
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / 2) hlt
      have hp : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        rw [show 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 by omega, Nat.pow_succ]; omega
      rw [hp]; omega

/-- Exact ceiling log2 for binary-split recursion depth on `.geomRun` / `.repeat` / `.affineRepeat`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else log2Nat (n - 1) + 1

theorem ceilLog2_le_log2Nat_succ (n : Nat) : ceilLog2 n ≤ log2Nat (n + 1) + 1 := by
  unfold ceilLog2
  by_cases h : n ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    have := log2Nat_mono (show n - 1 ≤ n + 1 by omega)
    omega

theorem ceilLog2_div2_succ_le {n : Nat} (hn : 2 ≤ n) : ceilLog2 (n / 2) + 1 ≤ ceilLog2 n := by
  unfold ceilLog2
  have hn1 : ¬ (n ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hd : n / 2 ≤ 1
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, ↓reduceIte]
    have hge : 2 ≤ n - 1 := by omega
    rw [log2Nat_step hge]
    have hm := log2Nat_mono (show n / 2 - 1 ≤ (n - 1) / 2 by omega)
    omega

theorem ceilLog2_sub_div2_succ_le {n : Nat} (hn : 2 ≤ n) : ceilLog2 (n - n / 2) + 1 ≤ ceilLog2 n := by
  unfold ceilLog2
  have hn1 : ¬ (n ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hd : n - n / 2 ≤ 1
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, ↓reduceIte]
    have hge : 2 ≤ n - 1 := by omega
    rw [log2Nat_step hge]
    have hm := log2Nat_mono (show (n - n / 2) - 1 ≤ (n - 1) / 2 by omega)
    omega

theorem log2Nat_pow2 (j : Nat) : log2Nat (2 ^ j) = j := by
  induction j with
  | zero => exact log2Nat_one
  | succ j ih =>
    have hge : 2 ≤ 2 ^ (j + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
    rw [log2Nat_step hge,
        show 2 ^ (j + 1) / 2 = 2 ^ j by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by omega), ih]
    omega

theorem log2Nat_pow2_succ_le (k : Nat) : log2Nat (2 ^ k + 1) ≤ k + 1 := by
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  have hm := log2Nat_mono hle
  rwa [log2Nat_pow2 (k + 1)] at hm

/-- Clean constructive exponential dominance: `n` beats `C * log2Nat (n + 1) + K`! -/
theorem linear_beats_log2 (C K : Nat) : ∃ n : Nat, C * log2Nat (n + 1) + K < n := by
  have hsq : ∀ t : Nat, (t + 1) * (t + 1) < 2 ^ (t + 4) := by
    intro t; induction t with
    | zero => decide
    | succ m ih =>
      cases m with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ j =>
          have hih : (j + 3) * (j + 3) < 2 ^ (j + 6) := ih
          have hp : 2 ^ (j + 7) = 2 ^ (j + 6) * 2 := by rw [Nat.pow_succ]
          have h1 : (j + 4) * (j + 4) = j * j + 8 * j + 16 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have h2 : (j + 3) * (j + 3) = j * j + 6 * j + 9 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          change (j + 4) * (j + 4) < 2 ^ (j + 7)
          omega
  let t := C + K + 5
  refine ⟨2 ^ (t + 4), ?_⟩
  have hl := log2Nat_pow2_succ_le (t + 4)
  have h1 : C * log2Nat (2 ^ (t + 4) + 1) ≤ C * (t + 5) := Nat.mul_le_mul_left C hl
  have h2 : C * (t + 5) + K ≤ (t + 1) * (t + 1) := by
    have hC : C ≤ t - 5 := by omega
    have hK : K ≤ t - 5 := by omega
    have hm1 : C * (t + 5) ≤ (t - 5) * (t + 5) := Nat.mul_le_mul_right (t + 5) hC
    have hm2 : (t - 5) * (t + 5) + (t - 5) ≤ (t + 1) * (t + 1) := by
      have ha : (t - 5) * (t + 5) + (t - 5) = (t - 5) * (t + 6) := by
        rw [Nat.mul_add (t - 5) (t + 5) 1, Nat.mul_one]
      rw [ha]
      have hb : (t - 5) * (t + 6) = (t - 5) * (t - 5) + 11 * (t - 5) := by
        rw [show t + 6 = (t - 5) + 11 by omega, Nat.mul_add, Nat.mul_comm (t - 5) 11]
      have hc : (t + 1) * (t + 1) = (t - 5) * (t - 5) + 12 * (t - 5) + 36 := by
        rw [show t + 1 = (t - 5) + 6 by omega, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega
    omega
  have h3 := hsq t
  omega

-- =============================================================================
-- Exact Dyadic Arithmetic (`DyadPos` & `DyadInt`) — 100% Constructive!
-- =============================================================================

structure DyadPos where
  oddHalf : Nat
  exp     : Int
  deriving DecidableEq, Repr

def DyadPos.one  : DyadPos := ⟨0, 0⟩
def DyadPos.two  : DyadPos := ⟨0, 1⟩
def DyadPos.half : DyadPos := ⟨0, -1⟩
def DyadPos.mant (d : DyadPos) : Nat := 2 * d.oddHalf + 1
def DyadPos.scale (d : DyadPos) (s : Int) : DyadPos := ⟨d.oddHalf, d.exp + s⟩

def stripTwosAux : Nat → Nat → Int → DyadPos
  | 0, _, e => ⟨0, e⟩
  | fuel + 1, m, e =>
    if m = 0 then ⟨0, e⟩
    else if m % 2 = 0 then stripTwosAux fuel (m / 2) (e + 1)
    else ⟨m / 2, e⟩

def stripTwos (m : Nat) (e : Int) : DyadPos := stripTwosAux m m e

def DyadPos.cmp (a b : DyadPos) : Ordering :=
  if a.exp ≥ b.exp then
    compare (a.mant * 2 ^ (a.exp - b.exp).toNat) b.mant
  else
    compare a.mant (b.mant * 2 ^ (b.exp - a.exp).toNat)

def DyadPos.add (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp
  else
    stripTwos (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

def DyadPos.sub (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp
  else
    stripTwos (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

structure DyadInt where
  num : Int
  exp : Int
  deriving DecidableEq, Repr

def DyadInt.zero : DyadInt := ⟨0, 0⟩
def DyadInt.ofDyadPos (d : DyadPos) : DyadInt := ⟨(d.mant : Int), d.exp⟩
def DyadInt.neg (a : DyadInt) : DyadInt := ⟨-a.num, a.exp⟩
def DyadInt.ofInt (z : Int) : DyadInt := ⟨z, 0⟩
def DyadInt.scale (a : DyadInt) (s : Int) : DyadInt := ⟨a.num, a.exp + s⟩

def DyadInt.add (a b : DyadInt) : DyadInt :=
  if a.exp ≥ b.exp then
    ⟨a.num * (2 ^ (a.exp - b.exp).toNat : Nat) + b.num, b.exp⟩
  else
    ⟨a.num + b.num * (2 ^ (b.exp - a.exp).toNat : Nat), a.exp⟩

def DyadInt.toFloorInt (a : DyadInt) : Int :=
  if 0 ≤ a.exp then a.num * (2 ^ a.exp.toNat : Nat)
  else a.num / (2 ^ (-a.exp).toNat : Nat)

def DyadInt.eqv (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) = b.num
  else
    a.num = b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

def DyadInt.lt (a b : DyadInt) : Prop :=
  let e := min a.exp b.exp
  a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
  b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int)

theorem int_pow2_pos (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have h : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2); omega

theorem int_pow2_add (m n : Nat) :
    ((2 ^ (m + n) : Nat) : Int) = ((2 ^ m : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
  rw [Nat.pow_add, Int.natCast_mul]

theorem int_mul_pow2_cancel_right {x y : Int} {k : Nat}
    (h : x * ((2 ^ k : Nat) : Int) = y * ((2 ^ k : Nat) : Int)) : x = y := by
  have hpos := int_pow2_pos k
  exact Int.eq_of_mul_eq_mul_right (by omega) h

theorem DyadInt.eqv_iff_common (a b : DyadInt) :
    a.eqv b ↔
    ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) =
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  constructor
  · intro hab e hea heb
    unfold DyadInt.eqv at hab
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (a.exp - e).toNat = (a.exp - b.exp).toNat + (b.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc, hab]
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (b.exp - e).toNat = (b.exp - a.exp).toNat + (a.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc, ← hab]
  · intro hall
    unfold DyadInt.eqv
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte]
      have h := hall b.exp (by omega) (by omega)
      have h0 : (b.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h
    · simp only [hge, ↓reduceIte]
      have h := hall a.exp (by omega) (by omega)
      have h0 : (a.exp - a.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h

theorem DyadInt.eqv_refl (a : DyadInt) : a.eqv a := by
  rw [DyadInt.eqv_iff_common]; intro _ _ _; rfl

theorem DyadInt.eqv_symm {a b : DyadInt} (h : a.eqv b) : b.eqv a := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e heb hea; exact (h e hea heb).symm

theorem DyadInt.eqv_trans {a b c : DyadInt} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  rw [DyadInt.eqv_iff_common] at hab hbc ⊢
  intro e hea hec
  let m := min e b.exp
  have h1 := hab m (by omega) (by omega)
  have h2 := hbc m (by omega) (by omega)
  have heq : a.num * ((2 ^ (a.exp - m).toNat : Nat) : Int) =
             c.num * ((2 ^ (c.exp - m).toNat : Nat) : Int) := h1.trans h2
  have ha : (a.exp - m).toNat = (a.exp - e).toNat + (e - m).toNat := by omega
  have hc : (c.exp - m).toNat = (c.exp - e).toNat + (e - m).toNat := by omega
  rw [ha, hc, int_pow2_add, int_pow2_add, ← Int.mul_assoc, ← Int.mul_assoc] at heq
  exact int_mul_pow2_cancel_right heq

theorem DyadInt.add_exp (a b : DyadInt) : (a.add b).exp = min a.exp b.exp := by
  unfold DyadInt.add; by_cases h : a.exp ≥ b.exp <;> simp only [h, ↓reduceIte] <;> omega

theorem DyadInt.add_val_at (a b : DyadInt) (e : Int) (he : e ≤ min a.exp b.exp) :
    (a.add b).exp = min a.exp b.exp ∧
    (a.add b).num * ((2 ^ ((a.add b).exp - e).toNat : Nat) : Int) =
    a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) +
    b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  unfold DyadInt.add
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = b.exp := by omega
    refine ⟨hmin.symm, ?_⟩
    have hsplit : (a.exp - e).toNat = (a.exp - b.exp).toNat + (b.exp - e).toNat := by omega
    rw [Int.add_mul, Int.mul_assoc, ← int_pow2_add, ← hsplit]
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = a.exp := by omega
    refine ⟨hmin.symm, ?_⟩
    have hsplit : (b.exp - e).toNat = (b.exp - a.exp).toNat + (a.exp - e).toNat := by omega
    rw [Int.add_mul, Int.mul_assoc, ← int_pow2_add, ← hsplit]

theorem DyadInt.add_congr {a1 a2 b1 b2 : DyadInt} (ha : a1.eqv a2) (hb : b1.eqv b2) :
    (a1.add b1).eqv (a2.add b2) := by
  rw [DyadInt.eqv_iff_common] at ha hb ⊢
  intro e he1 he2; rw [DyadInt.add_exp] at he1 he2
  rw [(DyadInt.add_val_at a1 b1 e he1).2, (DyadInt.add_val_at a2 b2 e he2).2]
  have ha' := ha e (by omega) (by omega); have hb' := hb e (by omega) (by omega); omega

theorem DyadInt.add_comm_eqv (a b : DyadInt) : (a.add b).eqv (b.add a) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2; rw [DyadInt.add_exp] at he1 he2
  rw [(DyadInt.add_val_at a b e he1).2, (DyadInt.add_val_at b a e he2).2]; omega

theorem DyadInt.add_assoc_eqv (a b c : DyadInt) : ((a.add b).add c).eqv (a.add (b.add c)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2; rw [DyadInt.add_exp, DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at (a.add b) c e (by rw [DyadInt.add_exp]; omega)
  have h1a := DyadInt.add_val_at a b e (by omega)
  have h2 := DyadInt.add_val_at a (b.add c) e (by rw [DyadInt.add_exp]; omega)
  have h2b := DyadInt.add_val_at b c e (by omega)
  rw [h1.2, h1a.2, h2.2, h2b.2]; omega

theorem DyadInt.add_zero_left_eqv (a : DyadInt) : (DyadInt.zero.add a).eqv a := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _; rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at DyadInt.zero a e he1).2]; simp [DyadInt.zero]

theorem DyadInt.add_zero_right_eqv (a : DyadInt) : (a.add DyadInt.zero).eqv a :=
  DyadInt.eqv_trans (DyadInt.add_comm_eqv a DyadInt.zero) (DyadInt.add_zero_left_eqv a)

theorem DyadInt.add_neg_eqv (a : DyadInt) : (a.add a.neg).eqv DyadInt.zero := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _; rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at a a.neg e he1).2]
  simp only [DyadInt.neg, DyadInt.zero, Int.zero_mul, Int.neg_mul]; omega

theorem DyadInt.neg_congr {a b : DyadInt} (h : a.eqv b) : a.neg.eqv b.neg := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e ha hb
  simp only [DyadInt.neg, Int.neg_mul]; have := h e ha hb; omega

theorem DyadInt.neg_add_eqv (a b : DyadInt) : (a.add b).neg.eqv (a.neg.add b.neg) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp at he1; rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b e he1
  have h2 := DyadInt.add_val_at a.neg b.neg e he2
  simp only [DyadInt.neg, Int.neg_mul] at h2 ⊢; rw [h1.2, h2.2]; omega

theorem DyadInt.scale_congr {a b : DyadInt} (s : Int) (h : a.eqv b) : (a.scale s).eqv (b.scale s) := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e ha hb; simp only [DyadInt.scale] at ha hb ⊢
  have h' := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h'

theorem DyadInt.scale_add_eqv (a b : DyadInt) (s : Int) :
    ((a.add b).scale s).eqv ((a.scale s).add (b.scale s)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp + s at he1; rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b (e - s) (by omega)
  have h2 := DyadInt.add_val_at (a.scale s) (b.scale s) e (by simp only [DyadInt.scale] at he2 ⊢; omega)
  simp only [DyadInt.scale] at h2 ⊢
  have h0 : (a.add b).exp + s - e = (a.add b).exp - (e - s) := by omega
  have ha : a.exp + s - e = a.exp - (e - s) := by omega
  have hb : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h0, h1.2, h2.2, ha, hb]

theorem DyadInt.ofInt_add_eqv (x y : Int) :
    (DyadInt.ofInt x |>.add (DyadInt.ofInt y)).eqv (DyadInt.ofInt (x + y)) := by
  unfold DyadInt.add DyadInt.ofInt DyadInt.eqv; simp

theorem DyadInt.ofInt_neg_eqv (x : Int) :
    (DyadInt.ofInt x).neg.eqv (DyadInt.ofInt (-x)) := by
  unfold DyadInt.neg DyadInt.ofInt DyadInt.eqv; simp

theorem DyadInt.eqv_ofInt_toFloorInt {a : DyadInt} {z : Int} (h : a.eqv (DyadInt.ofInt z)) :
    a.toFloorInt = z := by
  unfold DyadInt.eqv DyadInt.ofInt at h; unfold DyadInt.toFloorInt
  by_cases h0 : 0 ≤ a.exp
  · have hge : a.exp ≥ 0 := by omega
    simp only [hge, ↓reduceIte, Int.sub_zero] at h; simp only [h0, ↓reduceIte]; exact h
  · have hge : ¬ (a.exp ≥ 0) := by omega
    simp only [hge, ↓reduceIte, Int.zero_sub] at h; simp only [h0, ↓reduceIte]; rw [h]
    have hpos : ((2 ^ (-a.exp).toNat : Nat) : Int) ≠ 0 := by have := int_pow2_pos (-a.exp).toNat; omega
    exact Int.mul_ediv_cancel z hpos

theorem stripTwosAux_eqv (fuel m : Nat) (e : Int) (hm : 0 < m) (hfl : m ≤ fuel) :
    (DyadInt.ofDyadPos (stripTwosAux fuel m e)).eqv ⟨(m : Int), e⟩ := by
  induction fuel generalizing m e with
  | zero => exact False.elim (by omega)
  | succ fuel ih =>
    unfold stripTwosAux
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hrec := ih (m / 2) (e + 1) (by omega) (by omega)
      refine DyadInt.eqv_trans hrec ?_; unfold DyadInt.eqv
      have hge : e + 1 ≥ e := by omega
      simp only [hge, ↓reduceIte]
      have h1 : (e + 1 - e).toNat = 1 := by omega
      rw [h1]; omega
    · simp only [hev, ↓reduceIte]
      unfold DyadInt.ofDyadPos DyadPos.mant DyadInt.eqv
      have hge : e ≥ e := by omega
      simp only [hge, ↓reduceIte]
      have h0 : (e - e).toNat = 0 := by omega
      rw [h0]; simp; omega

theorem stripTwos_eqv (m : Nat) (e : Int) (hm : 0 < m) :
    (DyadInt.ofDyadPos (stripTwos m e)).eqv ⟨(m : Int), e⟩ :=
  stripTwosAux_eqv m m e hm (Nat.le_refl m)

theorem DyadPos.eq_of_eqv {a b : DyadPos}
    (h : (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b)) : a = b := by
  unfold DyadInt.eqv DyadInt.ofDyadPos at h
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h
    by_cases heq : a.exp = b.exp
    · have h0 : (a.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one] at h
      have hm : a.mant = b.mant := Int.ofNat.inj h
      unfold DyadPos.mant at hm; cases a; cases b; simp only at heq hm; congr <;> omega
    · exfalso
      have hk : 1 ≤ (a.exp - b.exp).toNat := by omega
      have h2 : 2 ^ (a.exp - b.exp).toNat = 2 ^ ((a.exp - b.exp).toNat - 1) * 2 := by
        have : (a.exp - b.exp).toNat = ((a.exp - b.exp).toNat - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      have hnat : a.mant * 2 ^ (a.exp - b.exp).toNat = b.mant := by
        have : ((a.mant * 2 ^ (a.exp - b.exp).toNat : Nat) : Int) = (b.mant : Int) := by
          rw [Int.natCast_mul]; exact h
        exact Int.ofNat.inj this
      rw [h2, ← Nat.mul_assoc] at hnat; unfold DyadPos.mant at hnat; omega
  · simp only [hge, ↓reduceIte] at h; exfalso
    have hk : 1 ≤ (b.exp - a.exp).toNat := by omega
    have h2 : 2 ^ (b.exp - a.exp).toNat = 2 ^ ((b.exp - a.exp).toNat - 1) * 2 := by
      have : (b.exp - a.exp).toNat = ((b.exp - a.exp).toNat - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hnat : a.mant = b.mant * 2 ^ (b.exp - a.exp).toNat := by
      have : (a.mant : Int) = ((b.mant * 2 ^ (b.exp - a.exp).toNat : Nat) : Int) := by
        rw [Int.natCast_mul]; exact h
      exact Int.ofNat.inj this
    rw [h2, ← Nat.mul_assoc] at hnat; unfold DyadPos.mant at hnat; omega

theorem DyadPos.add_eqv (a b : DyadPos) :
    (DyadInt.ofDyadPos (a.add b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b)) := by
  unfold DyadPos.add DyadInt.add DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant := by unfold DyadPos.mant; omega
    simpa [Int.natCast_add, Int.natCast_mul] using stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp hpos
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat := by unfold DyadPos.mant; omega
    simpa [Int.natCast_add, Int.natCast_mul] using stripTwos_eqv (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp hpos

theorem DyadPos.cmp_eq_eqv {a b : DyadPos} (h : a.cmp b = .eq) :
    (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp at h; unfold DyadInt.eqv DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢; rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]
  · simp only [hge, ↓reduceIte] at h ⊢; rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]

theorem DyadPos.cmp_gt_sub_eqv {a b : DyadPos} (h : a.cmp b = .gt) :
    (DyadInt.ofDyadPos (a.sub b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b).neg) := by
  unfold DyadPos.cmp at h; unfold DyadPos.sub DyadInt.add DyadInt.neg DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := (Nat.compare_eq_gt).mp h
    have hs := stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp (by omega)
    refine DyadInt.eqv_trans hs ?_; unfold DyadInt.eqv
    have hr : b.exp ≥ b.exp := by omega
    simp only [hr, ↓reduceIte]; have h0 : (b.exp - b.exp).toNat = 0 := by omega
    rw [h0]
    have hsub_cast : ((a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant : Nat) : Int) =
        (a.mant : Int) * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) - (b.mant : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    rw [hsub_cast]; simp; omega
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := (Nat.compare_eq_gt).mp h
    have hs := stripTwos_eqv (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp (by omega)
    refine DyadInt.eqv_trans hs ?_; unfold DyadInt.eqv
    have hr : a.exp ≥ a.exp := by omega
    simp only [hr, ↓reduceIte]; have h0 : (a.exp - a.exp).toNat = 0 := by omega
    rw [h0]
    have hsub_cast : ((a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat : Nat) : Int) =
        (a.mant : Int) - (b.mant : Int) * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    rw [hsub_cast, Int.neg_mul]; simp; omega

theorem DyadPos.cmp_lt_sub_eqv {a b : DyadPos} (h : a.cmp b = .lt) :
    (DyadInt.ofDyadPos (b.sub a)).eqv ((DyadInt.ofDyadPos b).add (DyadInt.ofDyadPos a).neg) := by
  have hgt : b.cmp a = .gt := by
    unfold DyadPos.cmp at h ⊢
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte] at h
      have hlt := (Nat.compare_eq_lt).mp h
      by_cases heq : a.exp = b.exp
      · have hge2 : b.exp ≥ a.exp := by omega
        simp only [hge2, ↓reduceIte]
        have h0a : (a.exp - b.exp).toNat = 0 := by omega
        have h0b : (b.exp - a.exp).toNat = 0 := by omega
        rw [h0a] at hlt; rw [h0b]; exact (Nat.compare_eq_gt).mpr (by simpa using hlt)
      · have hge2 : ¬ (b.exp ≥ a.exp) := by omega
        simp only [hge2, ↓reduceIte]; exact (Nat.compare_eq_gt).mpr hlt
    · simp only [hge, ↓reduceIte] at h
      have hlt := (Nat.compare_eq_lt).mp h
      have hge2 : b.exp ≥ a.exp := by omega
      simp only [hge2, ↓reduceIte]; exact (Nat.compare_eq_gt).mpr hlt
  exact DyadPos.cmp_gt_sub_eqv hgt

theorem DyadInt.lt_iff_common (a b : DyadInt) :
    a.lt b ↔ ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  unfold DyadInt.lt; constructor
  · intro h e ha hb
    let k := (min a.exp b.exp - e).toNat
    have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
    have hka : (a.exp - e).toNat = (a.exp - min a.exp b.exp).toNat + k := by omega
    have hkb : (b.exp - e).toNat = (b.exp - min a.exp b.exp).toNat + k := by omega
    rw [hka, hkb, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right h hp
  · intro hall; exact hall (min a.exp b.exp) (Int.min_le_left _ _) (Int.min_le_right _ _)

theorem DyadInt.lt_trans {a b c : DyadInt} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  rw [DyadInt.lt_iff_common] at hab hbc ⊢
  intro e ha hc; let e0 := min e b.exp
  have h1 := hab e0 (by omega) (by omega)
  have h2 := hbc e0 (by omega) (by omega)
  have h12 : a.num * ((2 ^ (a.exp - e0).toNat : Nat) : Int) < c.num * ((2 ^ (c.exp - e0).toNat : Nat) : Int) := by omega
  let k := (e - e0).toNat
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
  have hka : (a.exp - e0).toNat = (a.exp - e).toNat + k := by omega
  have hkc : (c.exp - e0).toNat = (c.exp - e).toNat + k := by omega
  rw [hka, hkc, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc] at h12
  by_cases hlt : a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) < c.num * ((2 ^ (c.exp - e).toNat : Nat) : Int)
  · exact hlt
  · have hle : c.num * ((2 ^ (c.exp - e).toNat : Nat) : Int) ≤ a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp); omega

theorem DyadInt.lt_congr {a1 a2 b1 b2 : DyadInt} (ha : a1.eqv a2) (hb : b1.eqv b2) (h : a1.lt b1) : a2.lt b2 := by
  rw [DyadInt.eqv_iff_common] at ha hb; rw [DyadInt.lt_iff_common] at h ⊢
  intro e ha2 hb2; let e0 := min e (min a1.exp b1.exp)
  have h1 := ha e0 (by omega) (by omega); have h2 := hb e0 (by omega) (by omega)
  have h3 := h e0 (by omega) (by omega)
  have h4 : a2.num * ((2 ^ (a2.exp - e0).toNat : Nat) : Int) < b2.num * ((2 ^ (b2.exp - e0).toNat : Nat) : Int) := by omega
  let k := (e - e0).toNat
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
  have hka : (a2.exp - e0).toNat = (a2.exp - e).toNat + k := by omega
  have hkb : (b2.exp - e0).toNat = (b2.exp - e).toNat + k := by omega
  rw [hka, hkb, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc] at h4
  by_cases hlt : a2.num * ((2 ^ (a2.exp - e).toNat : Nat) : Int) < b2.num * ((2 ^ (b2.exp - e).toNat : Nat) : Int)
  · exact hlt
  · have hle : b2.num * ((2 ^ (b2.exp - e).toNat : Nat) : Int) ≤ a2.num * ((2 ^ (a2.exp - e).toNat : Nat) : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp); omega

theorem DyadInt.add_lt_add_left (c : DyadInt) {a b : DyadInt} (h : a.lt b) : (c.add a).lt (c.add b) := by
  rw [DyadInt.lt_iff_common] at h ⊢; intro e hca hcb; rw [DyadInt.add_exp] at hca hcb
  rw [(DyadInt.add_val_at c a e hca).2, (DyadInt.add_val_at c b e hcb).2]
  have hab := h e (by omega) (by omega); omega

theorem DyadInt.scale_lt {a b : DyadInt} (s : Int) (h : a.lt b) : (a.scale s).lt (b.scale s) := by
  rw [DyadInt.lt_iff_common] at h ⊢; intro e ha hb; simp only [DyadInt.scale] at ha hb ⊢
  have h0 := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h0

theorem DyadInt.zero_lt_ofDyadPos (d : DyadPos) : DyadInt.zero.lt (DyadInt.ofDyadPos d) := by
  rw [DyadInt.lt_iff_common]; intro e _ _
  simp only [DyadInt.zero, DyadInt.ofDyadPos, Int.zero_mul]
  have hm : (0 : Int) < (d.mant : Int) := by unfold DyadPos.mant; omega
  exact Int.mul_pos hm (int_pow2_pos _)

theorem DyadPos.cmp_lt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .lt ↔ (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos; dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]; have hmin : min a.exp b.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]; have hmin : min a.exp b.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega

theorem DyadPos.cmp_gt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .gt ↔ (DyadInt.ofDyadPos b).lt (DyadInt.ofDyadPos a) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos; dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]; have hmin : min b.exp a.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]; have hmin : min b.exp a.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega

theorem DyadPos.scale_zero (d : DyadPos) : d.scale 0 = d := by cases d; simp [DyadPos.scale]
theorem DyadPos.scale_add_exp (d : DyadPos) (s1 s2 : Int) : (d.scale s1).scale s2 = d.scale (s1 + s2) := by
  cases d; simp [DyadPos.scale, Int.add_assoc]

theorem DyadPos.scale_inj {a : DyadPos} {s1 s2 : Int} (h : a.scale s1 = a.scale s2) : s1 = s2 := by
  cases a; unfold DyadPos.scale at h; injection h with _ he; omega

theorem DyadPos.add_comm (a b : DyadPos) : a.add b = b.add a :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv a b)
    (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.add_eqv b a))))

theorem DyadPos.add_assoc (a b c : DyadPos) : (a.add b).add c = a.add (b.add c) :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv _ _)
    (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv _ _) (DyadInt.eqv_refl _))
      (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))
          (DyadInt.eqv_symm (DyadPos.add_eqv _ _))))))

theorem DyadPos.scale_add (a b : DyadPos) (s : Int) : (a.add b).scale s = (a.scale s).add (b.scale s) := by
  apply DyadPos.eq_of_eqv
  change ((DyadInt.ofDyadPos (a.add b)).scale s).eqv _
  exact DyadInt.eqv_trans (DyadInt.scale_congr s (DyadPos.add_eqv a b))
    (DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ s) (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))

theorem DyadPos.cmp_eq_iff (a b : DyadPos) : a.cmp b = .eq ↔ a = b := by
  constructor
  · intro h; exact DyadPos.eq_of_eqv (DyadPos.cmp_eq_eqv h)
  · intro h; subst h; unfold DyadPos.cmp
    rw [if_pos (Int.le_refl a.exp), Int.sub_self]
    exact (Nat.compare_eq_eq).mpr (Nat.mul_one a.mant)

theorem DyadPos.cmp_self_eq (a : DyadPos) : a.cmp a = .eq := (DyadPos.cmp_eq_iff a a).mpr rfl

theorem DyadPos.cmp_flip_lt_gt {a b : DyadPos} (h : a.cmp b = .lt) : b.cmp a = .gt :=
  (DyadPos.cmp_gt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h)

theorem DyadPos.cmp_flip_gt_lt {a b : DyadPos} (h : a.cmp b = .gt) : b.cmp a = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h)

theorem DyadPos.cmp_scale (a b : DyadPos) (s : Int) : (a.scale s).cmp (b.scale s) = a.cmp b := by
  cases h : a.cmp b with
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp h; subst heq; exact (DyadPos.cmp_eq_iff _ _).mpr rfl
  | lt => exact (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr (DyadInt.scale_lt s ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h))
  | gt => exact (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr (DyadInt.scale_lt s ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h))

theorem DyadPos.sub_scale {a b : DyadPos} (h : a.cmp b = .gt) (s : Int) :
    (a.scale s).sub (b.scale s) = (a.sub b).scale s := by
  have hs : (a.scale s).cmp (b.scale s) = .gt := by rw [DyadPos.cmp_scale, h]
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv hs) (DyadInt.eqv_symm ?_)
  change ((DyadInt.ofDyadPos (a.sub b)).scale s).eqv _
  exact DyadInt.eqv_trans (DyadInt.scale_congr s (DyadPos.cmp_gt_sub_eqv h)) (DyadInt.scale_add_eqv _ _ s)

theorem DyadPos.cmp_lt_add_right (a b : DyadPos) : a.cmp (a.add b) = .lt := by
  rw [DyadPos.cmp_lt_iff_dyadInt_lt]
  exact DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_symm (DyadPos.add_eqv a b))
    (DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) (DyadInt.zero_lt_ofDyadPos b))

theorem DyadPos.cmp_gt_add_left (a b : DyadPos) : (a.add b).cmp a = .gt :=
  DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_add_right a b)

theorem DyadPos.add_sub_left (a b : DyadPos) : (a.add b).sub a = b := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv (DyadPos.cmp_gt_add_left a b)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv a b) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  exact DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv _)) (DyadInt.add_zero_right_eqv _)

theorem DyadPos.add_left_cancel {a b c : DyadPos} (h : a.add b = a.add c) : b = c := by
  have hsub := congrArg (fun d => d.sub a) h
  dsimp only at hsub; rwa [DyadPos.add_sub_left, DyadPos.add_sub_left] at hsub

theorem DyadPos.sub_add_cancel {a b : DyadPos} (h : a.cmp b = .gt) : (a.sub b).add b = a := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.add_eqv _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.cmp_gt_sub_eqv h) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.add_neg_eqv _))) ?_
  exact DyadInt.add_zero_right_eqv _

theorem DyadPos.cmp_sub_iff {x a b : DyadPos} (h : x.cmp a = .gt) :
    (x.sub a).cmp b = x.cmp (a.add b) := by
  have hxa : (x.sub a).add a = x := DyadPos.sub_add_cancel h
  cases hc : (x.sub a).cmp b with
  | eq =>
    have heq := (DyadPos.cmp_eq_iff _ _).mp hc
    symm; apply (DyadPos.cmp_eq_iff _ _).mpr; rw [← hxa, heq, DyadPos.add_comm]
  | lt =>
    symm; rw [DyadPos.cmp_lt_iff_dyadInt_lt]
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hc)
    have hl : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr hl (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hadd
  | gt =>
    symm; rw [DyadPos.cmp_gt_iff_dyadInt_lt]
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hc)
    have hr : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hr hadd

theorem DyadPos.cmp_add_left (a b c : DyadPos) : (a.add b).cmp (a.add c) = b.cmp c := by
  have h1 := DyadPos.cmp_sub_iff (x := a.add b) (a := a) (b := c) (DyadPos.cmp_gt_add_left a b)
  rw [DyadPos.add_sub_left] at h1; exact h1.symm

theorem DyadPos.cmp_lt_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c = .lt) : a.cmp c = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt a c).mpr
    (DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h1) ((DyadPos.cmp_lt_iff_dyadInt_lt b c).mp h2))

theorem DyadPos.cmp_le_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c ≠ .gt) : a.cmp c ≠ .gt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt =>
    cases hc2 : b.cmp c with
    | gt => exact absurd hc2 h2
    | eq => have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; rw [hc1]; intro k; cases k
    | lt => rw [DyadPos.cmp_lt_trans hc1 hc2]; intro k; cases k

theorem DyadPos.cmp_le_lt_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c = .lt) : a.cmp c = .lt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt => exact DyadPos.cmp_lt_trans hc1 h2

theorem DyadPos.cmp_lt_le_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c ≠ .gt) : a.cmp c = .lt := by
  cases hc2 : b.cmp c with
  | gt => exact absurd hc2 h2
  | eq => have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; exact h1
  | lt => exact DyadPos.cmp_lt_trans h1 hc2

theorem DyadPos.cmp_add_right_le {a b c : DyadPos} (h : a.cmp b ≠ .gt) : (a.add c).cmp (b.add c) ≠ .gt := by
  rw [DyadPos.add_comm a c, DyadPos.add_comm b c, DyadPos.cmp_add_left]; exact h

theorem DyadPos.sub_sub_eq_sub_add {x a b : DyadPos} (h1 : x.cmp a = .gt) (h2 : (x.sub a).cmp b = .gt) :
    (x.sub a).sub b = x.sub (a.add b) := by
  have hgt : x.cmp (a.add b) = .gt := by rw [← DyadPos.cmp_sub_iff h1, h2]
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv h2) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.cmp_gt_sub_eqv h1) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _)
    (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.neg_add_eqv _ _)) (DyadInt.neg_congr (DyadInt.eqv_symm (DyadPos.add_eqv a b))))) ?_
  exact DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hgt)

theorem DyadPos.add_sub_right {a b c : DyadPos} (h : a.cmp c = .gt) : (a.add b).sub c = (a.sub c).add b := by
  have hgt : (a.add b).cmp c = .gt :=
    DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt h) (DyadPos.cmp_lt_add_right a b))
  apply DyadPos.add_left_cancel (a := c)
  have h1 : c.add ((a.add b).sub c) = a.add b := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
  have h2 : c.add (a.sub c) = a := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel h
  rw [h1, ← DyadPos.add_assoc, h2]

theorem DyadPos.sub_sub_right {y0 dx h : DyadPos} (h1 : y0.cmp h = .lt) (h2 : dx.cmp (h.sub y0) = .gt) :
    dx.sub (h.sub y0) = (y0.add dx).sub h := by
  have hh : y0.add (h.sub y0) = h := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt h1)
  have hgt : (y0.add dx).cmp h = .gt := by rw [← hh, DyadPos.cmp_add_left]; exact h2
  apply DyadPos.add_left_cancel (a := h)
  have hL : h.add ((y0.add dx).sub h) = y0.add dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
  have hR : (h.sub y0).add (dx.sub (h.sub y0)) = dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel h2
  rw [hL]; conv => lhs; arg 1; rw [← hh]
  rw [DyadPos.add_assoc, hR]

theorem DyadPos.sub_sub_inner {y0 dx h : DyadPos} (h1 : (y0.add dx).cmp h = .lt) :
    (h.sub y0).sub dx = h.sub (y0.add dx) := by
  have hy0 : h.cmp y0 = .gt :=
    DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right y0 dx) h1)
  have hgt : (h.sub y0).cmp dx = .gt := by
    rw [DyadPos.cmp_sub_iff hy0]; exact DyadPos.cmp_flip_lt_gt h1
  exact DyadPos.sub_sub_eq_sub_add hy0 hgt

-- =============================================================================
-- Exact `Seg`, `CanonicalSegs`, `PAHomeo`, & `evalPt` (Zero `Classical.choice`!)
-- =============================================================================

abbrev ABDrift := Int × Int
def abZero : ABDrift := (0, 0)
def abAdd (u v : ABDrift) : ABDrift := (u.1 + v.1, u.2 + v.2)
def abNeg (u : ABDrift) : ABDrift := (-u.1, -u.2)

structure Seg where
  dx       : DyadPos
  logSlope : Int
  deriving DecidableEq, Repr

def AdjacentDistinct : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ AdjacentDistinct (b :: rest)

def slopesOf (l : List Seg) : List Int := l.map (·.logSlope) ++ [0]
def CanonicalSegs (l : List Seg) : Prop := AdjacentDistinct (slopesOf l)

def mergeAdjAux (cur : Seg) : List Seg → List Seg
  | [] => [cur]
  | y :: rest =>
    if cur.logSlope = y.logSlope then mergeAdjAux ⟨cur.dx.add y.dx, cur.logSlope⟩ rest
    else cur :: mergeAdjAux y rest

def mergeAdj : List Seg → List Seg
  | [] => []
  | x :: rest => mergeAdjAux x rest

def dropTrailZero : List Seg → List Seg
  | [] => []
  | x :: xs =>
    match dropTrailZero xs with
    | [] => if x.logSlope = 0 then [] else [x]
    | ys => x :: ys

def simplifySegs (l : List Seg) : List Seg := dropTrailZero (mergeAdj l)

theorem mergeAdjAux_head_slope (cur : Seg) (rest : List Seg) :
    ∃ y ys, mergeAdjAux cur rest = y :: ys ∧ y.logSlope = cur.logSlope := by
  induction rest generalizing cur with
  | nil => exact ⟨cur, [], rfl, rfl⟩
  | cons z zs ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = z.logSlope
    · rw [if_pos h]; exact ih ⟨cur.dx.add z.dx, cur.logSlope⟩
    · rw [if_neg h]; exact ⟨cur, mergeAdjAux z zs, rfl, rfl⟩

theorem mergeAdjAux_adjDistinct (cur : Seg) (rest : List Seg) :
    AdjacentDistinct ((mergeAdjAux cur rest).map (·.logSlope)) := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux, AdjacentDistinct]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]; exact ih ⟨cur.dx.add y.dx, cur.logSlope⟩
    · rw [if_neg h]; simp only [List.map_cons]
      rcases mergeAdjAux_head_slope y ys with ⟨z, zs, hmz, hsz⟩
      have hrec := ih y; rw [hmz] at hrec ⊢; simp only [List.map_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mergeAdj_adjDistinct (l : List Seg) : AdjacentDistinct ((mergeAdj l).map (·.logSlope)) := by
  cases l with | nil => simp [mergeAdj, AdjacentDistinct] | cons x xs => exact mergeAdjAux_adjDistinct x xs

theorem dropTrailZero_head_eq {x : Seg} {xs : List Seg} {y : Seg} {ys : List Seg}
    (h : dropTrailZero (x :: xs) = y :: ys) : y = x := by
  unfold dropTrailZero at h
  cases hd : dropTrailZero xs with
  | nil =>
    rw [hd] at h; by_cases h0 : x.logSlope = 0
    · simp [h0] at h
    · simp [h0] at h; exact h.1.symm
  | cons z zs => rw [hd] at h; injection h with h1 _; exact h1.symm

theorem dropTrailZero_canonical (l : List Seg)
    (hadj : AdjacentDistinct (l.map (·.logSlope))) : CanonicalSegs (dropTrailZero l) := by
  induction l with
  | nil => simp [dropTrailZero, CanonicalSegs, slopesOf, AdjacentDistinct]
  | cons x xs ih =>
    have hadj_xs : AdjacentDistinct (xs.map (·.logSlope)) := by
      cases xs with | nil => trivial | cons _ _ => exact hadj.2
    have hrec := ih hadj_xs; unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil => by_cases h0 : x.logSlope = 0 <;> simp [h0, CanonicalSegs, slopesOf, AdjacentDistinct]
    | cons y ys =>
      rw [hd] at hrec
      have hne : x.logSlope ≠ y.logSlope := by
        cases xs with
        | nil => simp [dropTrailZero] at hd
        | cons z zs => have hyz : y = z := dropTrailZero_head_eq hd; subst hyz; exact hadj.1
      unfold CanonicalSegs slopesOf at hrec ⊢; simp only [List.map_cons, List.cons_append] at hrec ⊢
      exact ⟨hne, hrec⟩

theorem simplifySegs_canonical (l : List Seg) : CanonicalSegs (simplifySegs l) :=
  dropTrailZero_canonical (mergeAdj l) (mergeAdj_adjDistinct l)

theorem simplifySegs_of_canonical (l : List Seg) (hc : CanonicalSegs l) : simplifySegs l = l := by
  unfold simplifySegs
  have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
    intro xs; induction xs with
    | nil => intro _; trivial
    | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
  have hmerg : ∀ xs : List Seg, AdjacentDistinct (xs.map (·.logSlope)) → mergeAdj xs = xs := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro ha; cases tl with
      | nil => rfl
      | cons b bs =>
        change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
        rw [if_neg ha.1]; exact congrArg (a :: ·) (ih ha.2)
  have hdrop : ∀ xs : List Seg, CanonicalSegs xs → dropTrailZero xs = xs := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro h; cases tl with
      | nil =>
        unfold CanonicalSegs slopesOf AdjacentDistinct at h
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
        unfold dropTrailZero; simp [dropTrailZero, h.1]
      | cons _ _ => unfold dropTrailZero; rw [ih h.2]
  rw [hmerg l (hstrip _ hc), hdrop l hc]

structure PAHomeo where
  segs      : List Seg
  canonical : CanonicalSegs segs

theorem PAHomeo.ext {g1 g2 : PAHomeo} (h : g1.segs = g2.segs) : g1 = g2 := by
  cases g1; cases g2; simp only at h; subst h; rfl

def PAHomeo.id   : PAHomeo := ⟨[], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xGen : PAHomeo := ⟨[⟨DyadPos.two, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xInv : PAHomeo := ⟨[⟨DyadPos.one, 1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.pieces (g : PAHomeo) : Nat := g.segs.length + 1

def invSegs (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale s.logSlope, -s.logSlope⟩)

def PAHomeo.inv (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (invSegs g.segs), simplifySegs_canonical _⟩

def PAHomeo.lift (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs), simplifySegs_canonical _⟩

def compAuxFuel : Nat → List Seg → List Seg → List Seg
  | 0, hs, gs => hs ++ gs
  | _, [], gs => gs
  | _, hs, [] => hs
  | fuel + 1, h :: hs, g :: gs =>
    let dyH := h.dx.scale h.logSlope
    match DyadPos.cmp dyH g.dx with
    | .lt =>
      let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs (gRem :: gs)
    | .eq =>
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs gs
    | .gt =>
      let dxUsed := g.dx.scale (-h.logSlope)
      let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
      ⟨dxUsed, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel (hRem :: hs) gs

def compAux (hs gs : List Seg) : List Seg := compAuxFuel (hs.length + gs.length) hs gs

/-- Exact Thompson-`F` composition `PAHomeo.comp h g` (`h.comp g`, applying `h` first then `g`: `x ↦ g(h(x))`). -/
def PAHomeo.comp (h g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (compAux h.segs g.segs), simplifySegs_canonical _⟩

def evalPtAux (segs : List Seg) (xRem : DyadPos) (yAcc : Option DyadPos) : DyadPos :=
  match segs with
  | [] => match yAcc with | none => xRem | some y => y.add xRem
  | seg :: rest =>
    match DyadPos.cmp xRem seg.dx with
    | .gt =>
      let dy := seg.dx.scale seg.logSlope
      let yAcc' := match yAcc with | none => some dy | some y => some (y.add dy)
      evalPtAux rest (xRem.sub seg.dx) yAcc'
    | _ =>
      let dy := xRem.scale seg.logSlope
      match yAcc with | none => dy | some y => y.add dy

def PAHomeo.evalPt (g : PAHomeo) (pt : DyadPos) : DyadPos := evalPtAux g.segs pt none

def segDelta (s : Seg) : DyadInt :=
  (DyadInt.ofDyadPos (s.dx.scale s.logSlope)).add (DyadInt.ofDyadPos s.dx).neg

def segsDelta (l : List Seg) : DyadInt :=
  l.foldl (fun acc s => acc.add (segDelta s)) DyadInt.zero

def PAHomeo.ab (g : PAHomeo) : ABDrift :=
  let ab0 : Int := match g.segs with | [] => 0 | s :: _ => s.logSlope
  (ab0, (segsDelta g.segs).toFloorInt)

def HasIntDelta (g : PAHomeo) : Prop :=
  ∃ z : Int, (segsDelta g.segs).eqv (DyadInt.ofInt z)

def optAddPos (a b : Option DyadPos) : Option DyadPos :=
  match a with
  | none => b
  | some x => match b with | none => some x | some y => some (x.add y)

def optAddRight (a : Option DyadPos) (b : DyadPos) : DyadPos :=
  match a with | none => b | some x => x.add b

def optScalePos (s : Int) : Option DyadPos → Option DyadPos
  | none => none
  | some d => some (d.scale s)

def optDyadInt : Option DyadPos → DyadInt
  | none => DyadInt.zero
  | some y => DyadInt.ofDyadPos y

theorem optAddPos_assoc (a b c : Option DyadPos) :
    optAddPos (optAddPos a b) c = optAddPos a (optAddPos b c) := by
  cases a <;> cases b <;> cases c <;> simp [optAddPos, DyadPos.add_assoc]

theorem optAddPos_none_right (a : Option DyadPos) : optAddPos a none = a := by
  cases a <;> rfl

theorem optAddRight_optAddPos (a b : Option DyadPos) (c : DyadPos) :
    optAddRight (optAddPos a b) c = optAddRight a (optAddRight b c) := by
  cases a <;> cases b <;> simp [optAddPos, optAddRight, DyadPos.add_assoc]

theorem optScalePos_add (a b : Option DyadPos) (s : Int) :
    optScalePos s (optAddPos a b) = optAddPos (optScalePos s a) (optScalePos s b) := by
  cases a <;> cases b <;> simp [optScalePos, optAddPos, DyadPos.scale_add]

theorem evalPtAux_yAcc_shift (segs : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      (DyadInt.ofDyadPos (evalPtAux segs x yAcc)).eqv
        ((optDyadInt yAcc).add (DyadInt.ofDyadPos (evalPtAux segs x none))) := by
  induction segs with
  | nil =>
    intro x yAcc; unfold evalPtAux optDyadInt
    cases yAcc with
    | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
    | some y => exact DyadPos.add_eqv y x
  | cons seg rest ih =>
    intro x yAcc; unfold evalPtAux
    cases DyadPos.cmp x seg.dx with
    | lt | eq =>
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y => exact DyadPos.add_eqv y (x.scale seg.logSlope)
    | gt =>
      dsimp only; let dy := seg.dx.scale seg.logSlope
      have hL := ih (x.sub seg.dx) (match yAcc with | none => some dy | some y => some (y.add dy))
      have hR := ih (x.sub seg.dx) (some dy)
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y =>
        exact DyadInt.eqv_trans hL
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv y dy) (DyadInt.eqv_refl _))
            (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
              (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hR))))

theorem evalPtAux_yAcc_eq (segs : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux segs x yAcc = optAddRight yAcc (evalPtAux segs x none) := by
  apply DyadPos.eq_of_eqv
  have hsh := evalPtAux_yAcc_shift segs x yAcc
  cases yAcc with
  | none => exact DyadInt.eqv_trans hsh (DyadInt.add_zero_left_eqv _)
  | some y => exact DyadInt.eqv_trans hsh (DyadInt.eqv_symm (DyadPos.add_eqv y _))

theorem evalPtAux_same_slope_merge (dx1 dx2 : DyadPos) (s : Int) (rest : List Seg)
    (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (⟨dx1.add dx2, s⟩ :: rest) x yAcc =
    evalPtAux (⟨dx1, s⟩ :: ⟨dx2, s⟩ :: rest) x yAcc := by
  unfold evalPtAux
  cases hc1 : DyadPos.cmp x dx1 with
  | lt =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right dx1 dx2)
    rw [hlt_tot]
  | eq =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt :=
      DyadPos.cmp_le_lt_trans (by rw [hc1]; intro c; cases c) (DyadPos.cmp_lt_add_right dx1 dx2)
    rw [hlt_tot]
  | gt =>
    dsimp only; rw [← DyadPos.cmp_sub_iff hc1]; conv => rhs; unfold evalPtAux
    cases hc2 : (x.sub dx1).cmp dx2 with
    | lt | eq =>
      dsimp only
      have hsub_add : (dx1.scale s).add ((x.sub dx1).scale s) = x.scale s := by
        rw [← DyadPos.scale_add, DyadPos.add_comm, DyadPos.sub_add_cancel hc1]
      cases yAcc with
      | none => exact hsub_add.symm
      | some y => dsimp only; rw [DyadPos.add_assoc, hsub_add]
    | gt =>
      dsimp only; rw [DyadPos.sub_sub_eq_sub_add hc1 hc2, DyadPos.scale_add]
      cases yAcc with | none => rfl | some y => dsimp only; rw [DyadPos.add_assoc]

theorem evalPtAux_mergeAdjAux (cur : Seg) (rest : List Seg) :
    ∀ x yAcc, evalPtAux (mergeAdjAux cur rest) x yAcc = evalPtAux (cur :: rest) x yAcc := by
  induction rest generalizing cur with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro x yAcc; unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h, ih ⟨cur.dx.add y.dx, cur.logSlope⟩ x yAcc]
      cases cur; cases y; dsimp only at h; subst h; exact evalPtAux_same_slope_merge _ _ _ ys x yAcc
    · rw [if_neg h]; unfold evalPtAux
      cases DyadPos.cmp x cur.dx with | lt | eq => rfl | gt => exact ih y (x.sub cur.dx) _

theorem evalPtAux_mergeAdj (l : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (mergeAdj l) x yAcc = evalPtAux l x yAcc := by
  cases l with | nil => rfl | cons s rest => exact evalPtAux_mergeAdjAux s rest x yAcc

theorem evalPtAux_dropTrailZero (l : List Seg) :
    ∀ x yAcc, evalPtAux (dropTrailZero l) x yAcc = evalPtAux l x yAcc := by
  induction l with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x yAcc; unfold dropTrailZero
    cases hd : dropTrailZero rest with
    | nil =>
      have hnil : ∀ u acc, evalPtAux rest u acc = evalPtAux [] u acc := fun u acc => by rw [← ih u acc, hd]
      by_cases h0 : s.logSlope = 0
      · simp only [h0, ↓reduceIte]
        have htriv : evalPtAux (s :: rest) x yAcc = optAddRight yAcc x := by
          unfold evalPtAux
          cases hc : DyadPos.cmp x s.dx with
          | lt | eq => dsimp only; rw [h0, DyadPos.scale_zero]; cases yAcc <;> rfl
          | gt =>
            dsimp only; rw [hnil, h0, DyadPos.scale_zero]; unfold evalPtAux
            cases yAcc with
            | none => dsimp only; rw [DyadPos.add_comm, DyadPos.sub_add_cancel hc]; rfl
            | some y => dsimp only; rw [DyadPos.add_assoc, DyadPos.add_comm s.dx, DyadPos.sub_add_cancel hc]; rfl
        rw [htriv]; unfold evalPtAux; cases yAcc <;> rfl
      · simp only [h0, ↓reduceIte]; unfold evalPtAux
        cases DyadPos.cmp x s.dx with | lt | eq => rfl | gt => exact (hnil (x.sub s.dx) _).symm
    | cons y ys =>
      unfold evalPtAux
      cases DyadPos.cmp x s.dx with | lt | eq => rfl | gt => dsimp only; rw [← hd, ih]

theorem theorem_evalPtAux_simplifySegs (l : List Seg) (x : DyadPos) :
    evalPtAux (simplifySegs l) x none = evalPtAux l x none := by
  unfold simplifySegs; rw [evalPtAux_dropTrailZero, evalPtAux_mergeAdj]

theorem evalPtAux_compAuxFuel (fuel : Nat) :
    ∀ (hs gs : List Seg) (x : DyadPos) (yAcc : Option DyadPos),
      hs.length + gs.length ≤ fuel →
      evalPtAux (compAuxFuel fuel hs gs) x yAcc = evalPtAux gs (evalPtAux hs x none) yAcc := by
  induction fuel with
  | zero =>
    intro hs gs x yAcc hfl
    cases hs with
    | nil => cases gs with | nil => rfl | cons _ _ => simp at hfl
    | cons _ _ => simp at hfl
  | succ fuel ih =>
    intro hs gs x yAcc hfl
    cases hs with
    | nil => simp [compAuxFuel, evalPtAux]
    | cons h hs' =>
      cases gs with
      | nil =>
        change evalPtAux (h :: hs') x yAcc = evalPtAux [] (evalPtAux (h :: hs') x none) yAcc
        rw [evalPtAux_yAcc_eq]; cases yAcc <;> rfl
      | cons g gs' =>
        unfold compAuxFuel; dsimp only
        cases hcmp : (h.dx.scale h.logSlope).cmp g.dx with
        | lt =>
          dsimp only
          let dyH := h.dx.scale h.logSlope
          let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
          have hgt_g : g.dx.cmp dyH = .gt := DyadPos.cmp_flip_lt_gt hcmp
          have hsplit_g : dyH.add gRem.dx = g.dx := by
            dsimp only [gRem]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_g
          have hmerge_g : ∀ u acc, evalPtAux (g :: gs') u acc = evalPtAux (⟨dyH, g.logSlope⟩ :: gRem :: gs') u acc := by
            intro u acc
            have hge : g = ⟨dyH.add gRem.dx, g.logSlope⟩ := by cases g; dsimp only at hsplit_g; congr 1; exact hsplit_g.symm
            conv => lhs; rw [hge]
            exact evalPtAux_same_slope_merge dyH gRem.dx g.logSlope gs' u acc
          rw [hmerge_g]
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp h.dx with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_scale x h.dx h.logSlope, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' (gRem :: gs') (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some dyH)]; simp only [optAddRight]
            conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left dyH _, DyadPos.add_sub_left dyH _]; dsimp only; rw [DyadPos.scale_add_exp]
        | eq =>
          dsimp only
          have heq_g : h.dx.scale h.logSlope = g.dx := (DyadPos.cmp_eq_iff _ _).mp hcmp
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp h.dx with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp h.dx := by rw [← heq_g]; exact DyadPos.cmp_scale x h.dx h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' gs' (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some (h.dx.scale h.logSlope))]; simp only [optAddRight]
            rw [heq_g]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only; rw [← heq_g, DyadPos.scale_add_exp]
        | gt =>
          dsimp only
          let dxUsed := g.dx.scale (-h.logSlope)
          let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
          have hdx_sc : dxUsed.scale h.logSlope = g.dx := by
            dsimp only [dxUsed]; rw [DyadPos.scale_add_exp, show -h.logSlope + h.logSlope = 0 by omega, DyadPos.scale_zero]
          have hgt_h : h.dx.cmp dxUsed = .gt := by
            rw [← DyadPos.cmp_scale h.dx dxUsed h.logSlope, hdx_sc]; exact hcmp
          have hsplit_h : dxUsed.add hRem.dx = h.dx := by
            dsimp only [hRem]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_h
          have hmerge_h : evalPtAux (h :: hs') x none = evalPtAux (⟨dxUsed, h.logSlope⟩ :: hRem :: hs') x none := by
            have hhe : h = ⟨dxUsed.add hRem.dx, h.logSlope⟩ := by cases h; dsimp only at hsplit_h; congr 1; exact hsplit_h.symm
            conv => lhs; rw [hhe]
            exact evalPtAux_same_slope_merge dxUsed hRem.dx h.logSlope hs' x none
          rw [hmerge_h]
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp dxUsed with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp dxUsed := by rw [← hdx_sc]; exact DyadPos.cmp_scale x dxUsed h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih (hRem :: hs') gs' (x.sub dxUsed) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq (hRem :: hs') (x.sub dxUsed) (some (dxUsed.scale h.logSlope))]; simp only [optAddRight]
            rw [hdx_sc]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only
            have hsc2 : dxUsed.scale (h.logSlope + g.logSlope) = g.dx.scale g.logSlope := by rw [← DyadPos.scale_add_exp, hdx_sc]
            rw [hsc2]

theorem theorem_comp_evalPt (h g : PAHomeo) (x : DyadPos) :
    (PAHomeo.comp h g).evalPt x = g.evalPt (h.evalPt x) := by
  unfold PAHomeo.evalPt PAHomeo.comp compAux; dsimp only
  rw [theorem_evalPtAux_simplifySegs]
  exact evalPtAux_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs x none (Nat.le_refl _)

theorem evalPtAux_head_le (s : Seg) (rest : List Seg) (x : DyadPos) (hx : x.cmp s.dx ≠ .gt) :
    evalPtAux (s :: rest) x none = x.scale s.logSlope := by
  unfold evalPtAux; cases hc : x.cmp s.dx with | gt => exact absurd hc hx | lt | eq => rfl

theorem evalPtAux_head_gt (s : Seg) (rest : List Seg) (y : DyadPos) :
    evalPtAux (s :: rest) (s.dx.add y) none = (s.dx.scale s.logSlope).add (evalPtAux rest y none) := by
  conv => lhs; unfold evalPtAux
  rw [DyadPos.cmp_gt_add_left s.dx y, DyadPos.add_sub_left s.dx y]; dsimp only
  rw [evalPtAux_yAcc_eq rest y (some (s.dx.scale s.logSlope))]; rfl

theorem canonical_cons_tail {s : Seg} {rest : List Seg} (hc : CanonicalSegs (s :: rest)) : CanonicalSegs rest := by
  unfold CanonicalSegs slopesOf at hc ⊢
  cases rest with | nil => simp [AdjacentDistinct] | cons t ts => simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc ⊢; exact hc.2

theorem canonical_cons_slope_ne_next {s t : Seg} {rest : List Seg} (hc : CanonicalSegs (s :: t :: rest)) : s.logSlope ≠ t.logSlope := by
  unfold CanonicalSegs slopesOf at hc; simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc; exact hc.1

theorem canonical_singleton_ne_zero {s : Seg} (hc : CanonicalSegs [s]) : s.logSlope ≠ 0 := by
  unfold CanonicalSegs slopesOf at hc; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct] at hc; exact hc.1

theorem canonical_eq_of_evalPtAux (l1 l2 : List Seg)
    (hc1 : CanonicalSegs l1) (hc2 : CanonicalSegs l2)
    (heq : ∀ x : DyadPos, evalPtAux l1 x none = evalPtAux l2 x none) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons s2 r2 =>
      have hs0 : s2.logSlope = 0 := by
        have h := heq s2.dx; simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s2.dx.scale 0 = s2.dx.scale s2.logSlope := by rw [DyadPos.scale_zero]; exact h
        exact (DyadPos.scale_inj hsc).symm
      cases r2 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc2)
      | cons t2 r2' =>
        have hne := canonical_cons_slope_ne_next hc2
        have h := heq (s2.dx.add t2.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t2 r2' t2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h; rw [hs0, DyadPos.scale_zero] at h
        have ht : t2.dx = t2.dx.scale t2.logSlope := DyadPos.add_left_cancel h
        have ht0 : t2.logSlope = 0 := by
          have : t2.dx.scale 0 = t2.dx.scale t2.logSlope := by rw [DyadPos.scale_zero]; exact ht
          exact (DyadPos.scale_inj this).symm
        exact absurd (hs0.trans ht0.symm) hne
  | cons s1 r1 ih =>
    cases l2 with
    | nil =>
      have hs0 : s1.logSlope = 0 := by
        have h := heq s1.dx; simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s1.dx.scale s1.logSlope = s1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact h
        exact DyadPos.scale_inj hsc
      cases r1 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc1)
      | cons t1 r1' =>
        have hne := canonical_cons_slope_ne_next hc1
        have h := heq (s1.dx.add t1.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' t1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h; rw [hs0, DyadPos.scale_zero] at h
        have ht : t1.dx.scale t1.logSlope = t1.dx := DyadPos.add_left_cancel h
        have ht0 : t1.logSlope = 0 := by
          have : t1.dx.scale t1.logSlope = t1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact ht
          exact DyadPos.scale_inj this
        exact absurd (hs0.trans ht0.symm) hne
    | cons s2 r2 =>
      have hslope : s1.logSlope = s2.logSlope := by
        cases hcmp : s1.dx.cmp s2.dx with
        | lt | eq =>
          have h1 := evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s1.dx (by rw [hcmp]; intro c; cases c)
          have h := heq s1.dx; rw [h1, h2] at h; exact DyadPos.scale_inj h
        | gt =>
          have h1 := evalPtAux_head_le s1 r1 s2.dx (by rw [DyadPos.cmp_flip_gt_lt hcmp]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h := heq s2.dx; rw [h1, h2] at h; exact DyadPos.scale_inj h
      have hdx : s1.dx = s2.dx := by
        cases hcmp : s1.dx.cmp s2.dx with
        | eq => exact (DyadPos.cmp_eq_iff s1.dx s2.dx).mp hcmp
        | lt =>
          exfalso; have hgt := DyadPos.cmp_flip_lt_gt hcmp
          let gap := s2.dx.sub s1.dx
          have hsum : s1.dx.add gap = s2.dx := by dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
          cases r1 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc1
            have h := heq s2.dx
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [hsum, evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, DyadPos.scale_add, ← hslope] at h
            have hgap := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj (by rw [DyadPos.scale_zero]; exact hgap)).symm
          | cons t1 r1' =>
            have hne := canonical_cons_slope_ne_next hc1
            let d := match gap.cmp t1.dx with | .gt => t1.dx | _ => gap
            have hd_le_t1 : d.cmp t1.dx ≠ .gt := by
              dsimp only [d]; cases hgt1 : gap.cmp t1.dx with
              | gt => rw [DyadPos.cmp_self_eq]; intro c; cases c
              | lt | eq => rw [hgt1]; intro c; cases c
            have hd_le_gap : d.cmp gap ≠ .gt := by
              dsimp only [d]; cases hgt1 : gap.cmp t1.dx with
              | gt => rw [DyadPos.cmp_flip_gt_lt hgt1]; intro c; cases c
              | lt | eq => rw [DyadPos.cmp_self_eq]; intro c; cases c
            have hxd_le : (s1.dx.add d).cmp s2.dx ≠ .gt := by
              rw [← hsum, DyadPos.add_comm s1.dx d, DyadPos.add_comm s1.dx gap]; exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s1.dx.add d)
            rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' d hd_le_t1,
                evalPtAux_head_le s2 r2 (s1.dx.add d) hxd_le, DyadPos.scale_add, ← hslope] at h
            exact hne (DyadPos.scale_inj (DyadPos.add_left_cancel h)).symm
        | gt =>
          exfalso; let gap := s1.dx.sub s2.dx
          have hsum : s2.dx.add gap = s1.dx := by dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hcmp
          cases r2 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc2
            have h := heq s1.dx
            rw [evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [DyadPos.scale_add, hslope] at h
            have hgap := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj (by rw [DyadPos.scale_zero]; exact hgap))
          | cons t2 r2' =>
            have hne := canonical_cons_slope_ne_next hc2
            let d := match gap.cmp t2.dx with | .gt => t2.dx | _ => gap
            have hd_le_t2 : d.cmp t2.dx ≠ .gt := by
              dsimp only [d]; cases hgt2 : gap.cmp t2.dx with
              | gt => rw [DyadPos.cmp_self_eq]; intro c; cases c
              | lt | eq => rw [hgt2]; intro c; cases c
            have hd_le_gap : d.cmp gap ≠ .gt := by
              dsimp only [d]; cases hgt2 : gap.cmp t2.dx with
              | gt => rw [DyadPos.cmp_flip_gt_lt hgt2]; intro c; cases c
              | lt | eq => rw [DyadPos.cmp_self_eq]; intro c; cases c
            have hxd_le : (s2.dx.add d).cmp s1.dx ≠ .gt := by
              rw [← hsum, DyadPos.add_comm s2.dx d, DyadPos.add_comm s2.dx gap]; exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s2.dx.add d)
            rw [evalPtAux_head_le s1 r1 (s2.dx.add d) hxd_le,
                evalPtAux_head_gt, evalPtAux_head_le t2 r2' d hd_le_t2, DyadPos.scale_add, hslope] at h
            exact hne (DyadPos.scale_inj (DyadPos.add_left_cancel h))
      have hs_eq : s1 = s2 := by cases s1; cases s2; dsimp only at hdx hslope; rw [hdx, hslope]
      subst hs_eq; congr 1
      apply ih r2 (canonical_cons_tail hc1) (canonical_cons_tail hc2)
      intro y; have h := heq (s1.dx.add y); rw [evalPtAux_head_gt, evalPtAux_head_gt] at h
      exact DyadPos.add_left_cancel h

theorem theorem_pa_ext_of_evalPt (f g : PAHomeo) (h : ∀ x : DyadPos, f.evalPt x = g.evalPt x) : f = g :=
  PAHomeo.ext (canonical_eq_of_evalPtAux f.segs g.segs f.canonical g.canonical h)

theorem theorem_pa_comp_assoc (f g h : PAHomeo) :
    PAHomeo.comp (PAHomeo.comp f g) h = PAHomeo.comp f (PAHomeo.comp g h) := by
  apply theorem_pa_ext_of_evalPt; intro x; simp only [theorem_comp_evalPt]

theorem theorem_pa_comp_id_left (g : PAHomeo) : PAHomeo.comp PAHomeo.id g = g := by
  apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl

theorem theorem_pa_comp_id_right (g : PAHomeo) : PAHomeo.comp g PAHomeo.id = g := by
  apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl

-- =============================================================================
-- Width/Height Sums, Geometric Sums, `shiftSegs`, `expandAffineRepeatAux`, & `SegSLP`
-- =============================================================================

def headSlope : List Seg → Int
  | [] => 0
  | s :: _ => s.logSlope

theorem headSlope_mergeAdj (l : List Seg) : headSlope (mergeAdj l) = headSlope l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    rcases mergeAdjAux_head_slope x xs with ⟨y, ys, hEq, hs⟩
    change headSlope (mergeAdjAux x xs) = x.logSlope; rw [hEq]; exact hs

theorem headSlope_dropTrailZero (l : List Seg) : headSlope (dropTrailZero l) = headSlope l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    cases hd : dropTrailZero (x :: xs) with
    | nil =>
      unfold dropTrailZero at hd
      cases hxs : dropTrailZero xs with
      | nil =>
        rw [hxs] at hd
        by_cases h0 : x.logSlope = 0 <;> simp [headSlope, h0] at hd ⊢
      | cons _ _ => rw [hxs] at hd; cases hd
    | cons y ys => have hy : y = x := dropTrailZero_head_eq hd; subst hy; rfl

theorem headSlope_simplifySegs (l : List Seg) : headSlope (simplifySegs l) = headSlope l := by
  unfold simplifySegs; rw [headSlope_dropTrailZero, headSlope_mergeAdj]

def segsOptWidth : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some s.dx) (segsOptWidth rest)

def segsOptHeight : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some (s.dx.scale s.logSlope)) (segsOptHeight rest)

theorem segsOptWidth_none_iff (l : List Seg) : segsOptWidth l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptWidth]
  | cons s rest =>
    simp only [segsOptWidth, List.cons_ne_nil, iff_false]
    cases segsOptWidth rest <;> intro h <;> cases h

theorem segsOptHeight_none_iff (l : List Seg) : segsOptHeight l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptHeight]
  | cons s rest =>
    simp only [segsOptHeight, List.cons_ne_nil, iff_false]
    cases segsOptHeight rest <;> intro h <;> cases h

theorem segsOptWidth_some_of_ne_nil {l : List Seg} (hne : l ≠ []) : ∃ w, segsOptWidth l = some w := by
  cases hw : segsOptWidth l with
  | some w => exact ⟨w, rfl⟩
  | none => exact absurd ((segsOptWidth_none_iff l).mp hw) hne

theorem segsOptHeight_some_of_ne_nil {l : List Seg} (hne : l ≠ []) : ∃ h, segsOptHeight l = some h := by
  cases hh : segsOptHeight l with
  | some h => exact ⟨h, rfl⟩
  | none => exact absurd ((segsOptHeight_none_iff l).mp hh) hne

theorem segsOptWidth_append (l1 l2 : List Seg) :
    segsOptWidth (l1 ++ l2) = optAddPos (segsOptWidth l1) (segsOptWidth l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, segsOptWidth, ih, optAddPos_assoc]

theorem segsOptHeight_append (l1 l2 : List Seg) :
    segsOptHeight (l1 ++ l2) = optAddPos (segsOptHeight l1) (segsOptHeight l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, segsOptHeight, ih, optAddPos_assoc]

def shiftSegs (da db : Int) (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale da, s.logSlope + db⟩)

theorem shiftSegs_append (da db : Int) (l1 l2 : List Seg) :
    shiftSegs da db (l1 ++ l2) = shiftSegs da db l1 ++ shiftSegs da db l2 := List.map_append

theorem shiftSegs_zero (l : List Seg) : shiftSegs 0 0 l = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, Int.add_zero] at ih ⊢
    cases s with | mk dx sl => cases dx; simp [DyadPos.scale]

theorem shiftSegs_comp (da1 db1 da2 db2 : Int) (l : List Seg) :
    shiftSegs da1 db1 (shiftSegs da2 db2 l) = shiftSegs (da1 + da2) (db1 + db2) l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    unfold shiftSegs at ih ⊢; simp only [List.map_cons, ih, DyadPos.scale_add_exp]
    congr 1; congr 1
    · congr 1; omega
    · omega

theorem segsOptWidth_shiftSegs (da db : Int) (l : List Seg) :
    segsOptWidth (shiftSegs da db l) = optScalePos da (segsOptWidth l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, segsOptWidth] at ih ⊢
    rw [ih, optScalePos_add]; rfl

theorem segsOptHeight_shiftSegs (da db : Int) (l : List Seg) :
    segsOptHeight (shiftSegs da db l) = optScalePos (da + db) (segsOptHeight l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, segsOptHeight] at ih ⊢
    rw [ih, optScalePos_add]; congr 1
    simp only [optScalePos, DyadPos.scale_add_exp]; congr 2; omega

theorem evalPtAux_append_split (l1 l2 : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux (l1 ++ l2) x yAcc =
      match segsOptWidth l1 with
      | none => evalPtAux l2 x yAcc
      | some w1 =>
        match x.cmp w1 with
        | .gt => evalPtAux l2 (x.sub w1) (optAddPos yAcc (segsOptHeight l1))
        | _   => evalPtAux l1 x yAcc := by
  induction l1 with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x yAcc
    simp only [List.cons_append, segsOptWidth, segsOptHeight]
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptHeight, optAddPos, List.nil_append]
      conv => lhs; unfold evalPtAux
      cases hc : x.cmp s.dx with
      | lt | eq => simp [evalPtAux, hc]
      | gt => cases yAcc <;> rfl
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hr
      obtain ⟨hrest, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [hhr, optAddPos]
      conv => lhs; unfold evalPtAux
      cases hc1 : x.cmp s.dx with
      | lt =>
        have hlt_tot : x.cmp (s.dx.add wr) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right s.dx wr)
        rw [hlt_tot]; unfold evalPtAux; rw [hc1]
      | eq =>
        have hlt_tot : x.cmp (s.dx.add wr) = .lt :=
          DyadPos.cmp_le_lt_trans (by rw [hc1]; intro c; cases c) (DyadPos.cmp_lt_add_right s.dx wr)
        rw [hlt_tot]; unfold evalPtAux; rw [hc1]
      | gt =>
        dsimp only; rw [ih (x.sub s.dx) _, hr, ← DyadPos.cmp_sub_iff hc1]; dsimp only
        cases hc2 : (x.sub s.dx).cmp wr with
        | lt | eq =>
          dsimp only; conv => rhs; unfold evalPtAux
          rw [hc1]
        | gt =>
          dsimp only; rw [DyadPos.sub_sub_eq_sub_add hc1 hc2, hhr]
          cases yAcc <;> simp [optAddPos, DyadPos.add_assoc]

theorem evalPtAux_at_width (l : List Seg) :
    ∀ (w h : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
      evalPtAux l w none = h := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h hw hh
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      rw [evalPtAux_head_le s [] s.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)]
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
      obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      rw [evalPtAux_head_gt, ih wr hr hwr hhr]

theorem evalPtAux_le_height (l : List Seg) :
    ∀ (w h x : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
      x.cmp w ≠ .gt → (evalPtAux l x none).cmp h ≠ .gt := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h x hw hh hle
    unfold evalPtAux
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      cases hc : x.cmp s.dx with
      | gt => exact absurd hc hle
      | lt | eq => dsimp only; rw [DyadPos.cmp_scale x s.dx s.logSlope, hc]; intro c; cases c
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
      obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      cases hc : x.cmp s.dx with
      | lt | eq =>
        dsimp only
        have h1 : (x.scale s.logSlope).cmp (s.dx.scale s.logSlope) ≠ .gt := by
          rw [DyadPos.cmp_scale, hc]; intro c; cases c
        have hlt := DyadPos.cmp_le_lt_trans h1 (DyadPos.cmp_lt_add_right (s.dx.scale s.logSlope) hr)
        rw [hlt]; intro c; cases c
      | gt =>
        dsimp only
        have hle' : (x.sub s.dx).cmp wr ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hle
        rw [evalPtAux_yAcc_eq rest (x.sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        have hrec := ih wr hr (x.sub s.dx) hwr hhr hle'
        rw [DyadPos.add_comm (s.dx.scale s.logSlope), DyadPos.add_comm (s.dx.scale s.logSlope)]
        exact DyadPos.cmp_add_right_le hrec

theorem evalPtAux_shiftSegs_inRange (da db : Int) (l : List Seg) :
    ∀ (w x : DyadPos) (yAcc : Option DyadPos),
      segsOptWidth l = some w → x.cmp (w.scale da) ≠ .gt →
      evalPtAux (shiftSegs da db l) x yAcc =
      optAddRight yAcc ((evalPtAux l (x.scale (-da)) none).scale (da + db)) := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w x yAcc hw hle
    change evalPtAux (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) x yAcc = _
    conv => lhs; unfold evalPtAux
    conv => rhs; arg 2; arg 1; unfold evalPtAux
    have hcmp : x.cmp (s.dx.scale da) = (x.scale (-da)).cmp s.dx := by
      have h := DyadPos.cmp_scale x (s.dx.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at h
      exact h.symm
    rw [hcmp]
    cases hc : (x.scale (-da)).cmp s.dx with
    | lt | eq =>
      dsimp only
      rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp,
          show -da + (s.logSlope + (da + db)) = s.logSlope + db by omega]
      cases yAcc <;> rfl
    | gt =>
      dsimp only
      have hgt_orig : x.cmp (s.dx.scale da) = .gt := by rw [hcmp, hc]
      cases hwr : segsOptWidth rest with
      | none =>
        exfalso; simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq; exact hle hgt_orig
      | some wr =>
        simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq
        have hsub : (x.sub (s.dx.scale da)).scale (-da) = (x.scale (-da)).sub s.dx := by
          rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp,
              show da + -da = 0 by omega, DyadPos.scale_zero]
        have hle_rest : (x.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hgt_orig, ← DyadPos.scale_add]; exact hle
        rw [ih wr (x.sub (s.dx.scale da)) _ hwr hle_rest, hsub]
        rw [evalPtAux_yAcc_eq rest ((x.scale (-da)).sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
            show s.logSlope + (da + db) = da + (s.logSlope + db) by omega]
        cases yAcc with
        | none => rfl
        | some y => simp only [DyadPos.add_assoc]

theorem evalPtAux_none_strictMono (segs : List Seg) :
    ∀ {x1 x2 : DyadPos}, (DyadInt.ofDyadPos x1).lt (DyadInt.ofDyadPos x2) →
      (DyadInt.ofDyadPos (evalPtAux segs x1 none)).lt (DyadInt.ofDyadPos (evalPtAux segs x2 none)) := by
  induction segs with
  | nil => intro _ _ h; exact h
  | cons seg rest ih =>
    intro x1 x2 hlt; unfold evalPtAux
    have hlt_sc : ∀ {a b : DyadPos}, (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) →
        (DyadInt.ofDyadPos (a.scale seg.logSlope)).lt (DyadInt.ofDyadPos (b.scale seg.logSlope)) :=
      fun hab => DyadInt.scale_lt seg.logSlope hab
    cases hc1 : DyadPos.cmp x1 seg.dx <;> cases hc2 : DyadPos.cmp x2 seg.dx
    · exact hlt_sc hlt
    · exact hlt_sc hlt
    · dsimp only
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h1 := hlt_sc ((DyadPos.cmp_lt_iff_dyadInt_lt x1 seg.dx).mp hc1)
      have h2 := DyadInt.lt_congr
        (DyadInt.add_zero_right_eqv (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)))
        (DyadInt.eqv_refl _)
        (DyadInt.add_lt_add_left (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope))
          (DyadInt.zero_lt_ofDyadPos (evalPtAux rest (x2.sub seg.dx) none)))
      exact DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hsh) (DyadInt.lt_trans h1 h2)
    · exfalso; have hcontra := DyadInt.lt_trans hlt (DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1)) ((DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2))
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso; have hcontra := DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans (DyadPos.cmp_eq_eqv hc2) (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1))) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h2 := DyadInt.lt_congr
        (DyadInt.add_zero_right_eqv (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)))
        (DyadInt.eqv_refl _)
        (DyadInt.add_lt_add_left (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope))
          (DyadInt.zero_lt_ofDyadPos (evalPtAux rest (x2.sub seg.dx) none)))
      exact DyadInt.lt_congr (DyadInt.scale_congr seg.logSlope (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1))) (DyadInt.eqv_symm hsh) h2
    · exfalso; have hcontra := DyadInt.lt_trans (DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2) ((DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1)) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso; have hcontra := DyadInt.lt_trans (DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc2)) (DyadInt.eqv_refl _) ((DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1)) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have hsub_lt : (DyadInt.ofDyadPos (x1.sub seg.dx)).lt (DyadInt.ofDyadPos (x2.sub seg.dx)) :=
        DyadInt.lt_congr
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hc1)))
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hc2)))
          (DyadInt.add_lt_add_left (DyadInt.ofDyadPos seg.dx).neg hlt)
      exact DyadInt.lt_congr
        (DyadInt.eqv_symm (evalPtAux_yAcc_shift rest (x1.sub seg.dx) (some (seg.dx.scale seg.logSlope))))
        (DyadInt.eqv_symm (evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))))
        (DyadInt.add_lt_add_left _ (ih hsub_lt))

theorem theorem_pa_evalPt_strictMono (g : PAHomeo) {x1 x2 : DyadPos} (h : x1.cmp x2 = .lt) :
    (g.evalPt x1).cmp (g.evalPt x2) = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr
    (evalPtAux_none_strictMono g.segs ((DyadPos.cmp_lt_iff_dyadInt_lt x1 x2).mp h))

-- =============================================================================
-- Exact Geometric Sums & Binary-Lifting Copy Search (`O(log2(reps + 1))`)
-- =============================================================================

def expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => ⟨dx0.scale ((j : Int) * a), s0 + (j : Int) * b⟩ :: expandGeomRunAux dx0 a s0 b (j + 1) n

def expandAffineRepeatAux (base : List Seg) (a b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) n

def geomSumSpec (w : DyadPos) (step : Int) : Nat → Option DyadPos
  | 0 => none
  | n + 1 => optAddPos (geomSumSpec w step n) (some (w.scale ((n : Int) * step)))

theorem geomSumSpec_some_of_pos (w : DyadPos) (step : Int) {n : Nat} (hn : 1 ≤ n) :
    ∃ d, geomSumSpec w step n = some d := by
  cases n with
  | zero => omega
  | succ m =>
    unfold geomSumSpec
    cases geomSumSpec w step m with
    | none => exact ⟨w.scale ((m : Int) * step), rfl⟩
    | some d => exact ⟨d.add (w.scale ((m : Int) * step)), rfl⟩

theorem geomSumSpec_scale (w : DyadPos) (step s : Int) (n : Nat) :
    geomSumSpec (w.scale s) step n = optScalePos s (geomSumSpec w step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geomSumSpec, ih, optScalePos_add]; congr 1
    simp only [optScalePos, DyadPos.scale_add_exp]; congr 1; congr 1; omega

theorem geomSumSpec_add (w : DyadPos) (step : Int) (m k : Nat) :
    geomSumSpec w step (m + k) =
    optAddPos (geomSumSpec w step m) (optScalePos ((m : Int) * step) (geomSumSpec w step k)) := by
  induction k with
  | zero => simp [geomSumSpec, optScalePos, optAddPos_none_right]
  | succ k ih =>
    have hmk : m + (k + 1) = (m + k) + 1 := by omega
    rw [hmk]; simp only [geomSumSpec, ih, optScalePos_add, optAddPos_assoc]
    congr 1; simp only [optScalePos, DyadPos.scale_add_exp]; congr 3; congr 1
    rw [Int.natCast_add, Int.add_mul]; omega

def pow2GeomSum (w : DyadPos) (step : Int) : Nat → DyadPos
  | 0 => w
  | j + 1 =>
    let half := pow2GeomSum w step j
    half.add (half.scale (((2 ^ j : Nat) : Int) * step))

theorem pow2GeomSum_eq_spec (w : DyadPos) (step : Int) (j : Nat) :
    some (pow2GeomSum w step j) = geomSumSpec w step (2 ^ j) := by
  induction j with
  | zero => simp [pow2GeomSum, geomSumSpec, DyadPos.scale_zero, optAddPos]
  | succ j ih =>
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [h2, geomSumSpec_add, ← ih]; rfl

def dyadGeomSumAux (w : DyadPos) (step : Int) : Nat → Nat → DyadPos → Nat → Option DyadPos
  | 0, _, _, _ => none
  | fuel + 1, n, curPow, curShift =>
    if n = 0 then none
    else
      let rest := dyadGeomSumAux w step fuel (n / 2) (curPow.add (curPow.scale ((curShift : Int) * step))) (2 * curShift)
      if n % 2 = 1 then optAddPos (some curPow) (optScalePos ((curShift : Int) * step) rest)
      else rest

def dyadGeomSum (w : DyadPos) (step : Int) (n : Nat) : Option DyadPos :=
  dyadGeomSumAux w step (log2Nat n + 2) n w 1

theorem dyadGeomSumAux_eq_spec (w : DyadPos) (step : Int) (fuel : Nat) :
    ∀ (n j : Nat), log2Nat n + 1 ≤ fuel →
      dyadGeomSumAux w step fuel n (pow2GeomSum w step j) (2 ^ j) = geomSumSpec w step (n * 2 ^ j) := by
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro n j hfl; unfold dyadGeomSumAux
    by_cases hn0 : n = 0
    · subst hn0; simp [geomSumSpec]
    · simp only [hn0, ↓reduceIte]
      have hnext_pow : (pow2GeomSum w step j).add ((pow2GeomSum w step j).scale (((2 ^ j : Nat) : Int) * step)) =
                       pow2GeomSum w step (j + 1) := rfl
      have hnext_2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hn1 : n = 1
      · subst hn1
        have hzero : dyadGeomSumAux w step fuel 0 (pow2GeomSum w step (j + 1)) (2 ^ (j + 1)) = none := by
          cases fuel <;> simp [dyadGeomSumAux]
        rw [hnext_pow, hnext_2, hzero]; simp only [Nat.one_mul, ↓reduceIte, optScalePos, optAddPos_none_right]
        exact pow2GeomSum_eq_spec w step j
      · have hge2 : 2 ≤ n := by omega
        have hfl' : log2Nat (n / 2) + 1 ≤ fuel := by rw [log2Nat_step hge2] at hfl; omega
        rw [hnext_pow, hnext_2, ih (n / 2) (j + 1) hfl']
        have hdivmod : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        by_cases hodd : n % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hsplit : n * 2 ^ j = 2 ^ j + (n / 2) * 2 ^ (j + 1) := by
            conv => lhs; rw [hdivmod, hodd]
            rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc,
                Nat.mul_comm (n / 2) 2, Nat.add_comm]
          rw [hsplit, geomSumSpec_add, ← pow2GeomSum_eq_spec w step j]
        · simp only [hodd, ↓reduceIte]
          have hev : n % 2 = 0 := by omega
          have hsplit : n * 2 ^ j = (n / 2) * 2 ^ (j + 1) := by
            conv => lhs; rw [hdivmod, hev, Nat.add_zero]
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm (n / 2) 2]
          rw [hsplit]

theorem dyadGeomSum_eq_spec (w : DyadPos) (step : Int) (n : Nat) :
    dyadGeomSum w step n = geomSumSpec w step n := by
  unfold dyadGeomSum
  simpa [pow2GeomSum] using dyadGeomSumAux_eq_spec w step (log2Nat n + 2) n 0 (by omega)

theorem segsOptWidth_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptWidth (expandAffineRepeatAux base a b j n) =
    match segsOptWidth base with
    | none => none
    | some w => optScalePos ((j : Int) * a) (geomSumSpec w a n) := by
  induction n generalizing j with
  | zero => cases segsOptWidth base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [segsOptWidth_append, segsOptWidth_shiftSegs, ih (j + 1)]
    cases hw : segsOptWidth base with
    | none => rfl
    | some w =>
      dsimp only; rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]; congr 1
      · simp [geomSumSpec, DyadPos.scale_zero, optAddPos, optScalePos]
      · cases geomSumSpec w a n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1; rw [DyadPos.scale_add_exp]; congr 1
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem segsOptHeight_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptHeight (expandAffineRepeatAux base a b j n) =
    match segsOptHeight base with
    | none => none
    | some h => optScalePos ((j : Int) * (a + b)) (geomSumSpec h (a + b) n) := by
  induction n generalizing j with
  | zero => cases segsOptHeight base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [segsOptHeight_append, segsOptHeight_shiftSegs, ih (j + 1)]
    cases hh : segsOptHeight base with
    | none => rfl
    | some h =>
      dsimp only; rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]; congr 1
      · simp only [geomSumSpec, optAddPos, optScalePos, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero]
        congr 2; rw [Int.mul_add]
      · cases geomSumSpec h (a + b) n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1; rw [DyadPos.scale_add_exp]; congr 1
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem expandGeomRunAux_eq_affineRepeat (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    expandGeomRunAux dx0 a s0 b j n = expandAffineRepeatAux [⟨dx0, s0⟩] a b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux expandAffineRepeatAux shiftSegs
    simp only [List.map_cons, List.map_nil, List.singleton_append, ih (j + 1)]

theorem expandAffineRepeatAux_split (base : List Seg) (a b : Int) (j m k : Nat) :
    expandAffineRepeatAux base a b j (m + k) =
    expandAffineRepeatAux base a b j m ++ expandAffineRepeatAux base a b (j + m) k := by
  induction m generalizing j with
  | zero => simp [expandAffineRepeatAux]
  | succ m ih =>
    have hmk : m + 1 + k = (m + k) + 1 := by omega
    rw [hmk]
    change shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) (m + k) =
           (shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) m) ++
           expandAffineRepeatAux base a b (j + (m + 1)) k
    rw [ih (j + 1), List.append_assoc]; rw [show j + 1 + m = j + (m + 1) by omega]

theorem shiftSegs_expandAffineRepeatAux (da db : Int) (base : List Seg) (a b : Int) (j n : Nat) :
    shiftSegs da db (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (shiftSegs da db base) a b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [shiftSegs_append, ih (j + 1)]; congr 1
    rw [shiftSegs_comp, shiftSegs_comp, Int.add_comm da, Int.add_comm db]

theorem shiftSegs_expandAffineRepeatAux_offset (base : List Seg) (a b : Int) (m j n : Nat) :
    shiftSegs ((m : Int) * a) ((m : Int) * b) (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux base a b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [shiftSegs_append, ih (j + 1)]
    rw [show m + (j + 1) = (m + j) + 1 by omega]; congr 1
    rw [shiftSegs_comp]; congr 1 <;> rw [Int.natCast_add, Int.add_mul]

theorem expandGeomRunAux_offset (dx0 : DyadPos) (a s0 b : Int) (m j n : Nat) :
    expandGeomRunAux (dx0.scale ((m : Int) * a)) a (s0 + (m : Int) * b) b j n =
    expandGeomRunAux dx0 a s0 b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux; rw [ih (j + 1), DyadPos.scale_add_exp]
    rw [show m + (j + 1) = (m + j) + 1 by omega]; congr 1; congr 1
    · congr 1; rw [Int.natCast_add, Int.add_mul]
    · rw [Int.natCast_add, Int.add_mul]; omega

def buildPow2Table (w h : DyadPos) (a b : Int) : Nat → List (Nat × DyadPos × DyadPos)
  | 0 => []
  | j + 1 => (2 ^ j, pow2GeomSum w a j, pow2GeomSum h (a + b) j) :: buildPow2Table w h a b j

def liftCopyAux (a b : Int) (reps : Nat) :
    List (Nat × DyadPos × DyadPos) → Nat → DyadPos → Option DyadPos → Nat × DyadPos × Option DyadPos
  | [], kAcc, xRem, yAcc => (kAcc, xRem, yAcc)
  | (p2, bw, bh) :: rest, kAcc, xRem, yAcc =>
    if kAcc + p2 < reps then
      let wBlock := bw.scale ((kAcc : Int) * a)
      match xRem.cmp wBlock with
      | .gt =>
        let hBlock := bh.scale ((kAcc : Int) * (a + b))
        liftCopyAux a b reps rest (kAcc + p2) (xRem.sub wBlock) (optAddPos yAcc (some hBlock))
      | _ => liftCopyAux a b reps rest kAcc xRem yAcc
    else liftCopyAux a b reps rest kAcc xRem yAcc

def findGeomCopy (w h : DyadPos) (a b : Int) (reps : Nat) (x : DyadPos) (yAcc : Option DyadPos) :
    Nat × DyadPos × Option DyadPos :=
  liftCopyAux a b reps (buildPow2Table w h a b (log2Nat reps + 1)) 0 x yAcc

theorem liftCopyAux_sound (w h : DyadPos) (a b : Int) (reps : Nat) :
    ∀ (j kAcc : Nat) (xRem : DyadPos) (yAcc : Option DyadPos),
      kAcc < reps →
      (∀ d, geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ j)) = some d → xRem.cmp d ≠ .gt) →
      let res := liftCopyAux a b reps (buildPow2Table w h a b j) kAcc xRem yAcc
      res.1 < reps ∧
      res.2.1.cmp (w.scale ((res.1 : Int) * a)) ≠ .gt ∧
      (∀ (base : List Seg), segsOptWidth base = some w → segsOptHeight base = some h →
        evalPtAux (expandAffineRepeatAux base a b kAcc (reps - kAcc)) xRem yAcc =
        evalPtAux (shiftSegs ((res.1 : Int) * a) ((res.1 : Int) * b) base) res.2.1 res.2.2) := by
  intro j; induction j with
  | zero =>
    intro kAcc xRem yAcc hlt hbound
    simp only [buildPow2Table, liftCopyAux]
    have hmin : min (reps - kAcc) (2 ^ 0) = 1 := by simp; omega
    have hspec1 : geomSumSpec (w.scale ((kAcc : Int) * a)) a 1 = some (w.scale ((kAcc : Int) * a)) := by
      simp [geomSumSpec, DyadPos.scale_zero, optAddPos]
    have hle : xRem.cmp (w.scale ((kAcc : Int) * a)) ≠ .gt := hbound _ (by rw [hmin, hspec1])
    refine ⟨hlt, hle, fun base hw _ => ?_⟩
    rw [show reps - kAcc = 1 + (reps - kAcc - 1) by omega, expandAffineRepeatAux_split]
    have h1 : expandAffineRepeatAux base a b kAcc 1 = shiftSegs ((kAcc : Int) * a) ((kAcc : Int) * b) base := by
      simp [expandAffineRepeatAux]
    rw [h1]
    have hsp := evalPtAux_append_split (shiftSegs ((kAcc : Int) * a) ((kAcc : Int) * b) base)
      (expandAffineRepeatAux base a b (kAcc + 1) (reps - kAcc - 1)) xRem yAcc
    rw [segsOptWidth_shiftSegs, hw] at hsp; simp only [optScalePos] at hsp
    cases hc : xRem.cmp (w.scale ((kAcc : Int) * a)) with
    | gt => exact absurd hc hle
    | lt | eq => exact hsp
  | succ j ih =>
    intro kAcc xRem yAcc hlt hbound
    simp only [buildPow2Table, liftCopyAux]
    by_cases hfit : kAcc + 2 ^ j < reps
    · simp only [hfit, ↓reduceIte]
      have hbw_spec : some ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) =
                      geomSumSpec (w.scale ((kAcc : Int) * a)) a (2 ^ j) := by
        rw [geomSumSpec_scale, ← pow2GeomSum_eq_spec w a j]; rfl
      cases hcmp : xRem.cmp ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) with
      | lt | eq =>
        have hle_j : ∀ d, geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ j)) = some d →
            xRem.cmp d ≠ .gt := by
          intro d hd
          have hmin : min (reps - kAcc) (2 ^ j) = 2 ^ j := by omega
          rw [hmin, ← hbw_spec] at hd; injection hd with hd'; subst hd'
          rw [hcmp]; intro hc; cases hc
        exact ih kAcc xRem yAcc hlt hle_j
      | gt =>
        dsimp only
        have hle_next : ∀ d, geomSumSpec (w.scale (((kAcc + 2 ^ j : Nat) : Int) * a)) a (min (reps - (kAcc + 2 ^ j)) (2 ^ j)) = some d →
            (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a))).cmp d ≠ .gt := by
          intro d hd; rw [DyadPos.cmp_sub_iff hcmp]
          have hmin_sum : min (reps - kAcc) (2 ^ (j + 1)) = 2 ^ j + min (reps - (kAcc + 2 ^ j)) (2 ^ j) := by
            rw [Nat.pow_succ]; omega
          have htot : geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ (j + 1))) =
                      some (((pow2GeomSum w a j).scale ((kAcc : Int) * a)).add d) := by
            rw [hmin_sum, geomSumSpec_add, ← hbw_spec, ← geomSumSpec_scale, DyadPos.scale_add_exp]
            rw [show (kAcc : Int) * a + ((2 ^ j : Nat) : Int) * a = ((kAcc + 2 ^ j : Nat) : Int) * a by
                  rw [Int.natCast_add, Int.add_mul], hd]; rfl
          exact hbound _ htot
        have hrec := ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a)))
          (optAddPos yAcc (some ((pow2GeomSum h (a + b) j).scale ((kAcc : Int) * (a + b))))) hfit hle_next
        refine ⟨hrec.1, hrec.2.1, fun base hw hh => ?_⟩
        rw [show reps - kAcc = 2 ^ j + (reps - (kAcc + 2 ^ j)) by omega, expandAffineRepeatAux_split]
        have hsp := evalPtAux_append_split (expandAffineRepeatAux base a b kAcc (2 ^ j))
          (expandAffineRepeatAux base a b (kAcc + 2 ^ j) (reps - (kAcc + 2 ^ j))) xRem yAcc
        simp only [segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux, hw, hh,
                   ← pow2GeomSum_eq_spec w a j, ← pow2GeomSum_eq_spec h (a + b) j, optScalePos, hcmp] at hsp
        rw [hsp]; exact hrec.2.2 base hw hh
    · simp only [hfit, ↓reduceIte]
      have hmin_eq : min (reps - kAcc) (2 ^ j) = min (reps - kAcc) (2 ^ (j + 1)) := by rw [Nat.pow_succ]; omega
      exact ih kAcc xRem yAcc hlt (fun d hd => hbound d (by rwa [← hmin_eq]))

theorem liftCopyAux_geomSum_eq (w h : DyadPos) (a b : Int) (reps : Nat) :
    ∀ (j kAcc : Nat) (xRem : DyadPos) (yAcc : Option DyadPos),
      let res := liftCopyAux a b reps (buildPow2Table w h a b j) kAcc xRem yAcc
      optAddPos (geomSumSpec w a res.1) (some res.2.1) = optAddPos (geomSumSpec w a kAcc) (some xRem) := by
  intro j; induction j with
  | zero => intro _ _ _; rfl
  | succ j ih =>
    intro kAcc xRem yAcc; simp only [buildPow2Table, liftCopyAux]
    by_cases hfit : kAcc + 2 ^ j < reps
    · simp only [hfit, ↓reduceIte]
      cases hcmp : xRem.cmp ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) with
      | lt | eq => exact ih kAcc xRem yAcc
      | gt =>
        dsimp only
        rw [ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a))) _]
        rw [geomSumSpec_add, ← pow2GeomSum_eq_spec w a j]
        simp only [optScalePos, optAddPos_assoc]; congr 1; simp only [optAddPos]
        rw [DyadPos.add_comm, DyadPos.sub_add_cancel hcmp]
    · simp only [hfit, ↓reduceIte]; exact ih kAcc xRem yAcc

-- =============================================================================
-- Exact Hierarchical `SegSLP` (with `.single`, `.geomRun`, `.shift`, `.repeat`, `.affineRepeat`, `.cat`)
-- =============================================================================

inductive SegRule where
  | empty
  | single       (s : Seg)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (len : Nat)
  | shift        (child : Nat) (da : Int) (db : Int)
  | repeat       (child : Nat) (reps : Nat)
  | affineRepeat (child : Nat) (a : Int) (b : Int) (reps : Nat)
  | cat          (left right : Nat)
  deriving DecidableEq, Repr

def SegRule.wf (bound : Nat) : SegRule → Prop
  | .empty | .single _ | .geomRun _ _ _ _ _ => True
  | .shift c _ _ | .repeat c _ | .affineRepeat c _ _ _ => c < bound
  | .cat l r => l < bound ∧ r < bound

def SegRule.repsOf : SegRule → Nat
  | .geomRun _ _ _ _ len => len
  | .repeat _ reps => reps
  | .affineRepeat _ _ _ reps => reps
  | _ => 1

def SegRulesWF (rules : List SegRule) : Prop :=
  ∀ i (hi : i < rules.length), (rules[i]'hi).wf i

structure SegSLP where
  rules : List SegRule
  wf    : SegRulesWF rules
  root  : Nat
  hroot : root < rules.length

def SegSLP.size (G : SegSLP) : Nat := G.rules.length
def SegSLP.maxReps (G : SegSLP) : Nat := G.rules.foldl (fun acc r => max acc r.repsOf) 1

theorem SegSLP.size_pos (G : SegSLP) : 1 ≤ G.size := by
  have := G.hroot; unfold SegSLP.size; omega

theorem foldl_max_ge (l : List SegRule) (init : Nat) :
    init ≤ l.foldl (fun acc r => max acc r.repsOf) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init r.repsOf))

theorem foldl_max_mem (l : List SegRule) (init : Nat) :
    ∀ r ∈ l, r.repsOf ≤ l.foldl (fun acc x => max acc x.repsOf) init := by
  induction l generalizing init with
  | nil => intro _ hr; cases hr
  | cons x xs ih =>
    intro r hr; simp only [List.foldl_cons]
    cases hr with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge xs _)
    | tail _ hmem => exact ih (max init x.repsOf) r hmem

theorem foldl_max_append_one (l1 l2 : List SegRule) :
    (l1 ++ l2).foldl (fun acc r => max acc r.repsOf) 1 =
    max (l1.foldl (fun acc r => max acc r.repsOf) 1) (l2.foldl (fun acc r => max acc r.repsOf) 1) := by
  have hgen : ∀ (xs : List SegRule) (a b : Nat),
      xs.foldl (fun acc r => max acc r.repsOf) (max a b) =
      max a (xs.foldl (fun acc r => max acc r.repsOf) b) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih => intro a b; simp only [List.foldl_cons, Nat.max_assoc]; exact ih a (max b x.repsOf)
  rw [List.foldl_append]
  have hge := foldl_max_ge l1 1
  conv => lhs; rw [(Nat.max_eq_left hge).symm]
  exact hgen l2 _ 1

theorem foldl_max_append_bound (rules extra : List SegRule)
    (hbound : ∀ r ∈ extra, r.repsOf ≤ rules.foldl (fun acc r => max acc r.repsOf) 1) :
    (rules ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤
    rules.foldl (fun acc r => max acc r.repsOf) 1 := by
  rw [List.foldl_append]
  have hgen : ∀ (l : List SegRule) (acc : Nat), (∀ r ∈ l, r.repsOf ≤ acc) →
      l.foldl (fun a r => max a r.repsOf) acc = acc := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hb; simp only [List.foldl_cons]
      rw [Nat.max_eq_left (hb x (List.Mem.head _))]
      exact ih acc (fun r hr => hb r (List.Mem.tail _ hr))
  rw [hgen extra _ hbound]; exact Nat.le_refl _

theorem segRulesWF_append_extra {rules extra : List SegRule}
    (hwf : SegRulesWF rules)
    (hex : ∀ j (hj : j < extra.length), (extra[j]'hj).wf (rules.length + j)) :
    SegRulesWF (rules ++ extra) := by
  intro i hi
  by_cases hlt : i < rules.length
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - rules.length < extra.length := by simp at hi; omega
    have h := hex (i - rules.length) hj
    rwa [show rules.length + (i - rules.length) = i by omega] at h

def expandRuleFuel (rules : List SegRule) : Nat → Nat → List Seg
  | 0, _ => []
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => []
    | some .empty => []
    | some (.single s) => [s]
    | some (.geomRun dx0 a s0 b len) => expandGeomRunAux dx0 a s0 b 0 len
    | some (.shift c da db) => shiftSegs da db (expandRuleFuel rules fuel c)
    | some (.repeat c reps) => expandAffineRepeatAux (expandRuleFuel rules fuel c) 0 0 0 reps
    | some (.affineRepeat c a b reps) => expandAffineRepeatAux (expandRuleFuel rules fuel c) a b 0 reps
    | some (.cat l r) => expandRuleFuel rules fuel l ++ expandRuleFuel rules fuel r

def expandRule (rules : List SegRule) (idx : Nat) : List Seg :=
  expandRuleFuel rules (idx + 1) idx

theorem expandRuleFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      expandRuleFuel rules f1 idx = expandRuleFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold expandRuleFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c da db =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (shiftSegs da db) (ih f2 c (by omega) (by omega))
        | «repeat» c reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ih f2 c (by omega) (by omega))
        | affineRepeat c a b reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem expandRule_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    expandRule rules idx =
    match rules[idx]'hi with
    | .empty => []
    | .single s => [s]
    | .geomRun dx0 a s0 b len => expandGeomRunAux dx0 a s0 b 0 len
    | .shift c da db => shiftSegs da db (expandRule rules c)
    | .repeat c reps => expandAffineRepeatAux (expandRule rules c) 0 0 0 reps
    | .affineRepeat c a b reps => expandAffineRepeatAux (expandRule rules c) a b 0 reps
    | .cat l r => expandRule rules l ++ expandRule rules r := by
  conv => lhs; unfold expandRule expandRuleFuel
  rw [List.getElem?_eq_getElem hi]
  have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c da db =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (shiftSegs da db) (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | «repeat» c reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps)
      (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | affineRepeat c a b reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps)
      (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    rw [expandRuleFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        expandRuleFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem expandRule_eq_of_getElem? {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} {r : SegRule}
    (h : rules[idx]? = some r) :
    expandRule rules idx =
    match r with
    | .empty => []
    | .single s => [s]
    | .geomRun dx0 a s0 b len => expandGeomRunAux dx0 a s0 b 0 len
    | .shift c da db => shiftSegs da db (expandRule rules c)
    | .repeat c reps => expandAffineRepeatAux (expandRule rules c) 0 0 0 reps
    | .affineRepeat c a b reps => expandAffineRepeatAux (expandRule rules c) a b 0 reps
    | .cat l r' => expandRule rules l ++ expandRule rules r' := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [expandRule_eq_of_wf hwf hi]
  rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]; cases r <;> rfl

theorem expandRule_append_prefix {rules : List SegRule} (hwf : SegRulesWF rules) (extra : List SegRule) :
    ∀ idx < rules.length, expandRule (rules ++ extra) idx = expandRule rules idx := by
  intro idx hi
  have hfuel : ∀ f idx', idx' < rules.length → idx' < f →
      expandRuleFuel (rules ++ extra) f idx' = expandRuleFuel rules f idx' := by
    intro f; induction f with
    | zero => intro _ _ h; omega
    | succ f ihf =>
      intro idx' hi' hf'; unfold expandRuleFuel
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      have hrwf := hwf idx' hi'
      cases hr : rules[idx']'hi' with
      | empty | single _ | geomRun _ _ _ _ _ => rfl
      | shift c da db =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (shiftSegs da db) (ihf c (by omega) (by omega))
      | «repeat» c reps =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ihf c (by omega) (by omega))
      | affineRepeat c a b reps =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ihf c (by omega) (by omega))
      | cat l r =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        rw [ihf l (by omega) (by omega), ihf r (by omega) (by omega)]
  exact hfuel (idx + 1) idx hi (by omega)

def SegSLP.expand (G : SegSLP) : List Seg := expandRule G.rules G.root
def SegSLP.toPA (G : SegSLP) : PAHomeo := ⟨simplifySegs G.expand, simplifySegs_canonical _⟩

-- Rule index shifting for combining two `SegSLP` DAGs:
def SegRule.shiftIdx (off : Nat) : SegRule → SegRule
  | .empty => .empty
  | .single s => .single s
  | .geomRun dx0 a s0 b len => .geomRun dx0 a s0 b len
  | .shift c da db => .shift (c + off) da db
  | .repeat c reps => .repeat (c + off) reps
  | .affineRepeat c a b reps => .affineRepeat (c + off) a b reps
  | .cat l r => .cat (l + off) (r + off)

theorem SegRule.shiftIdx_repsOf (off : Nat) (r : SegRule) : (r.shiftIdx off).repsOf = r.repsOf := by
  cases r <;> rfl

theorem SegRule.shiftIdx_wf {off bound : Nat} {r : SegRule} (h : r.wf bound) :
    (r.shiftIdx off).wf (bound + off) := by
  cases r with
  | empty | single _ | geomRun _ _ _ _ _ => trivial
  | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega
  | cat _ _ => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega

theorem segRulesWF_append_shifted {r1 r2 : List SegRule} (h1 : SegRulesWF r1) (h2 : SegRulesWF r2) :
    SegRulesWF (r1 ++ r2.map (SegRule.shiftIdx r1.length)) := by
  intro i hi
  by_cases hlt : i < r1.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - r1.length < r2.length := by simp at hi; omega
    rw [List.getElem_map]
    have hwf := SegRule.shiftIdx_wf (off := r1.length) (h2 (i - r1.length) hj)
    rwa [show i - r1.length + r1.length = i by omega] at hwf

theorem expandRule_append_shifted_right {r1 r2 : List SegRule} (h1 : SegRulesWF r1) (h2 : SegRulesWF r2) :
    ∀ j < r2.length,
      expandRule (r1 ++ r2.map (SegRule.shiftIdx r1.length)) (r1.length + j) = expandRule r2 j := by
  let comb := r1 ++ r2.map (SegRule.shiftIdx r1.length)
  have hwf : SegRulesWF comb := segRulesWF_append_shifted h1 h2
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hlt_c : r1.length + j < comb.length := by simp [comb]; omega
    have hget : comb[r1.length + j]'hlt_c = (r2[j]'hj).shiftIdx r1.length := by
      simp only [comb]; rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_map]
    rw [expandRule_eq_of_wf hwf hlt_c, hget, expandRule_eq_of_wf h2 hj]
    have hwf_j := h2 j hj
    cases hr : r2[j]'hj with
    | empty | single _ | geomRun _ _ _ _ _ => rfl
    | shift c da db =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (shiftSegs da db) (ih c hwf_j (by omega))
    | «repeat» c reps =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ih c hwf_j (by omega))
    | affineRepeat c a b reps =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ih c hwf_j (by omega))
    | cat l r =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm l r1.length, Nat.add_comm r r1.length]
      rw [ih l hwf_j.1 (by omega), ih r hwf_j.2 (by omega)]

theorem foldl_max_map_shiftIdx (l : List SegRule) (off init : Nat) :
    (l.map (SegRule.shiftIdx off)).foldl (fun acc r => max acc r.repsOf) init =
    l.foldl (fun acc r => max acc r.repsOf) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, SegRule.shiftIdx_repsOf]; exact ih _

-- =============================================================================
-- Exact Bottom-Up Spans, DAG Depth, & Verified `DetPolyRAM` Point Evaluator `evalSegSLP`
-- =============================================================================

abbrev SegSpan := Option DyadPos × Option DyadPos

def computeRuleSpan (spans : List SegSpan) : SegRule → SegSpan
  | .empty => (none, none)
  | .single s => (some s.dx, some (s.dx.scale s.logSlope))
  | .geomRun dx0 a s0 b len => (dyadGeomSum dx0 a len, dyadGeomSum (dx0.scale s0) (a + b) len)
  | .shift c da db =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) => (optScalePos da w, optScalePos (da + db) h)
  | .repeat c reps =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) =>
      (match w with | none => none | some dw => dyadGeomSum dw 0 reps,
       match h with | none => none | some dh => dyadGeomSum dh 0 reps)
  | .affineRepeat c a b reps =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) =>
      (match w with | none => none | some dw => dyadGeomSum dw a reps,
       match h with | none => none | some dh => dyadGeomSum dh (a + b) reps)
  | .cat l r =>
    match spans[l]?, spans[r]? with
    | some (wl, hl), some (wr, hr) => (optAddPos wl wr, optAddPos hl hr)
    | _, _ => (none, none)

def buildSpansAux : List SegRule → List SegSpan → List SegSpan
  | [], acc => acc
  | r :: rs, acc => buildSpansAux rs (acc ++ [computeRuleSpan acc r])

def buildSpans (rules : List SegRule) : List SegSpan := buildSpansAux rules []

theorem buildSpansAux_length (rs : List SegRule) (acc : List SegSpan) :
    (buildSpansAux rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [buildSpansAux]
  | cons r rs ih => simp [buildSpansAux, ih]; omega

theorem buildSpans_sound (rules : List SegRule) (hwf : SegRulesWF rules) :
    (buildSpans rules).length = rules.length ∧
    ∀ i < rules.length,
      (buildSpans rules)[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
  have hgen : ∀ (rs pref : List SegRule) (acc : List SegSpan),
      pref ++ rs = rules → acc.length = pref.length →
      (∀ i < pref.length, acc[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i))) →
      ∀ i < rules.length, (buildSpansAux rs acc)[i]? =
        some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
    intro rs; induction rs with
    | nil =>
      intro pref acc heq _ hacc i hi; simp only [List.append_nil] at heq; subst heq; exact hacc i hi
    | cons r rs ih =>
      intro pref acc heq hlen hacc
      have hidx_lt : pref.length < rules.length := by rw [← heq]; simp
      have hget_r : rules[pref.length]'hidx_lt = r := by
        have : (pref ++ r :: rs)[pref.length]'(by simp) = r := by simp
        simpa [heq] using this
      have hwf_r : r.wf pref.length := by rw [← hget_r]; exact hwf pref.length hidx_lt
      have hspan_r : computeRuleSpan acc r =
          (segsOptWidth (expandRule rules pref.length), segsOptHeight (expandRule rules pref.length)) := by
        rw [expandRule_eq_of_wf hwf hidx_lt, hget_r]
        cases r with
        | empty => rfl
        | single _ => rfl
        | geomRun dx0 a s0 b len =>
          dsimp only
          rw [expandGeomRunAux_eq_affineRepeat, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux]
          simp only [computeRuleSpan, segsOptWidth, segsOptHeight, optAddPos, dyadGeomSum_eq_spec, Int.natCast_zero, Int.zero_mul]
          apply Prod.ext <;> dsimp only
          · cases geomSumSpec dx0 a len with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases geomSumSpec (dx0.scale s0) (a + b) len with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | shift c da db =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_shiftSegs, segsOptHeight_shiftSegs]
        | «repeat» c reps =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux,
                     Int.natCast_zero, Int.zero_mul, Int.add_zero]
          apply Prod.ext <;> dsimp only
          · cases segsOptWidth (expandRule rules c) with
            | none => rfl
            | some w =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec w 0 reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases segsOptHeight (expandRule rules c) with
            | none => rfl
            | some h =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec h 0 reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | affineRepeat c a b reps =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux,
                     Int.natCast_zero, Int.zero_mul]
          apply Prod.ext <;> dsimp only
          · cases segsOptWidth (expandRule rules c) with
            | none => rfl
            | some w =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec w a reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases segsOptHeight (expandRule rules c) with
            | none => rfl
            | some h =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec h (a + b) reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | cat l r' =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc l hwf_r.1, hacc r' hwf_r.2, segsOptWidth_append, segsOptHeight_append]
      unfold buildSpansAux
      apply ih (pref ++ [r]) (acc ++ [computeRuleSpan acc r]) (by simp [List.append_assoc, heq]) (by simp [hlen])
      intro i hi
      by_cases hlt : i < pref.length
      · rw [List.getElem?_append_left (by omega)]; exact hacc i hlt
      · have heqi : i = pref.length := by simp at hi; omega
        subst heqi; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp [hspan_r]
  refine ⟨by unfold buildSpans; rw [buildSpansAux_length]; simp, fun i hi => ?_⟩
  exact hgen rules [] [] rfl rfl (fun _ h => by simp at h) i hi

def evalRuleDown (rules : List SegRule) (spans : List SegSpan) :
    Nat → Nat → Int → Int → DyadPos → Option DyadPos → DyadPos
  | 0, _, _, _, xRem, yAcc => optAddRight yAcc xRem
  | fuel + 1, idx, da, db, xRem, yAcc =>
    match rules[idx]? with
    | none => optAddRight yAcc xRem
    | some .empty => optAddRight yAcc xRem
    | some (.single s) => optAddRight yAcc (xRem.scale (s.logSlope + db))
    | some (.geomRun dx0 a s0 b len) =>
      if len = 0 then optAddRight yAcc xRem
      else
        let (k, xIn, yIn) := findGeomCopy (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b len xRem yAcc
        optAddRight yIn (xIn.scale (s0 + db + (k : Int) * b))
    | some (.shift c da' db') =>
      evalRuleDown rules spans fuel c (da + da') (db + db') xRem yAcc
    | some (.repeat c reps) =>
      match spans[c]? with
      | some (some wc, some hc) =>
        if reps = 0 then optAddRight yAcc xRem
        else
          let (_, xIn, yIn) := findGeomCopy (wc.scale da) (hc.scale (da + db)) 0 0 reps xRem yAcc
          evalRuleDown rules spans fuel c da db xIn yIn
      | _ => optAddRight yAcc xRem
    | some (.affineRepeat c a b reps) =>
      match spans[c]? with
      | some (some wc, some hc) =>
        if reps = 0 then optAddRight yAcc xRem
        else
          let (k, xIn, yIn) := findGeomCopy (wc.scale da) (hc.scale (da + db)) a b reps xRem yAcc
          evalRuleDown rules spans fuel c (da + (k : Int) * a) (db + (k : Int) * b) xIn yIn
      | _ => optAddRight yAcc xRem
    | some (.cat l r) =>
      match spans[l]? with
      | some (none, _) => evalRuleDown rules spans fuel r da db xRem yAcc
      | some (some wl, hl) =>
        let wl' := wl.scale da
        match xRem.cmp wl' with
        | .gt => evalRuleDown rules spans fuel r da db (xRem.sub wl') (optAddPos yAcc (optScalePos (da + db) hl))
        | _   => evalRuleDown rules spans fuel l da db xRem yAcc
      | none => optAddRight yAcc xRem

def evalSegSLP (G : SegSLP) (x : DyadPos) : DyadPos :=
  let spans := buildSpans G.rules
  match spans[G.root]? with
  | some (some w, some h) =>
    match x.cmp w with
    | .gt => h.add (x.sub w)
    | _   => evalRuleDown G.rules spans (G.root + 1) G.root 0 0 x none
  | _ => x

theorem theorem_evalSegSLP_sound (G : SegSLP) (x : DyadPos) :
    evalSegSLP G x = G.toPA.evalPt x := by
  have hsp := buildSpans_sound G.rules G.wf
  have hdown : ∀ (fuel idx : Nat) (da db : Int) (xRem : DyadPos) (yAcc : Option DyadPos) (w : DyadPos),
      idx < G.rules.length → idx < fuel →
      segsOptWidth (expandRule G.rules idx) = some w →
      xRem.cmp (w.scale da) ≠ .gt →
      evalRuleDown G.rules (buildSpans G.rules) fuel idx da db xRem yAcc =
      evalPtAux (shiftSegs da db (expandRule G.rules idx)) xRem yAcc := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ _ _ h; omega
    | succ fuel ih =>
      intro idx da db xRem yAcc w hi hf hw hle
      unfold evalRuleDown; rw [List.getElem?_eq_getElem hi]
      have hrwf := G.wf idx hi
      have hexp := expandRule_eq_of_wf G.wf hi
      cases hr : G.rules[idx]'hi with
      | empty => rw [hr] at hexp; rw [hexp] at hw; simp [segsOptWidth] at hw
      | single s =>
        rw [hr] at hexp; rw [hexp] at hw ⊢
        simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
        unfold shiftSegs; simp only [List.map_cons, List.map_nil]; unfold evalPtAux
        cases hc : xRem.cmp (s.dx.scale da) with
        | gt => exact absurd hc hle
        | lt | eq => dsimp only; cases yAcc <;> rfl
      | geomRun dx0 a s0 b len =>
        rw [hr] at hexp; dsimp only at hexp ⊢; rw [hexp] at hw ⊢
        have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
        simp only [hlen_ne, ↓reduceIte]
        rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
        rw [shiftSegs_expandAffineRepeatAux]
        have hw_spec : some (w.scale da) = geomSumSpec (dx0.scale da) a len := by
          rw [segsOptWidth_expandAffineRepeatAux] at hw
          simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
          rw [geomSumSpec_scale]
          cases hg : geomSumSpec dx0 a len with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
        have hfind := liftCopyAux_sound (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b len
          (log2Nat len + 1) 0 xRem yAcc (by omega)
          (fun d hd => by
            have hmin : min (len - 0) (2 ^ (log2Nat len + 1)) = len := by have := pow2_log2Nat_succ_gt len; omega
            rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
            injection hd with hd'; subst hd'; exact hle)
        unfold findGeomCopy; dsimp only at hfind ⊢
        generalize hres : liftCopyAux a b len (buildPow2Table (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b (log2Nat len + 1)) 0 xRem yAcc = res at hfind ⊢
        rcases res with ⟨k, xIn, yIn⟩
        have hw1 : segsOptWidth (shiftSegs da db [⟨dx0, s0⟩]) = some (dx0.scale da) := rfl
        have hh1 : segsOptHeight (shiftSegs da db [⟨dx0, s0⟩]) = some ((dx0.scale s0).scale (da + db)) := by
          simp only [shiftSegs, List.map_cons, List.map_nil, segsOptHeight, optAddPos, DyadPos.scale_add_exp]
          congr 1; congr 1; omega
        have hev := hfind.2.2 _ hw1 hh1
        simp only [Nat.sub_zero] at hev; rw [hev]
        simp only [shiftSegs, List.map_cons, List.map_nil, evalPtAux]
        cases hc : xIn.cmp ((dx0.scale da).scale ((k : Int) * a)) with
        | gt => exact absurd hc hfind.2.1
        | lt | eq => dsimp only; cases yIn <;> rfl
      | shift c da' db' =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [segsOptWidth_shiftSegs] at hw
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [hwc] at hw; cases hw
        | some wc =>
          rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
          rw [DyadPos.scale_add_exp] at hle
          have hle' : xRem.cmp (wc.scale (da + da')) ≠ .gt := by rwa [show da + da' = da' + da by omega]
          rw [ih c (da + da') (db + db') xRem yAcc wc (by omega) (by omega) hwc hle', shiftSegs_comp]
      | «repeat» c reps =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 c (by omega)]
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
        | some wc =>
          have hne_c : expandRule G.rules c ≠ [] := fun h => by rw [h] at hwc; cases hwc
          cases hhc : segsOptHeight (expandRule G.rules c) with
          | none => exact absurd ((segsOptHeight_none_iff _).mp hhc) hne_c
          | some hc =>
            dsimp only
            have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
            simp only [hreps_ne, ↓reduceIte]; rw [shiftSegs_expandAffineRepeatAux]
            have hw_spec : some (w.scale da) = geomSumSpec (wc.scale da) 0 reps := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hfind := liftCopyAux_sound (wc.scale da) (hc.scale (da + db)) 0 0 reps
              (log2Nat reps + 1) 0 xRem yAcc (by omega)
              (fun d hd => by
                have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
                rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
                injection hd with hd'; subst hd'; exact hle)
            unfold findGeomCopy; dsimp only at hfind ⊢
            generalize hres : liftCopyAux 0 0 reps (buildPow2Table (wc.scale da) (hc.scale (da + db)) 0 0 (log2Nat reps + 1)) 0 xRem yAcc = res at hfind ⊢
            rcases res with ⟨k, xIn, yIn⟩
            have hev := hfind.2.2 (shiftSegs da db (expandRule G.rules c))
              (by rw [segsOptWidth_shiftSegs, hwc]; rfl) (by rw [segsOptHeight_shiftSegs, hhc]; rfl)
            simp only [Nat.sub_zero, Int.mul_zero, shiftSegs_zero] at hev
            rw [hev]
            have hle_c : xIn.cmp (wc.scale da) ≠ .gt := by
              have h0 := hfind.2.1; simp only [Int.mul_zero, DyadPos.scale_zero] at h0; exact h0
            exact ih c da db xIn yIn wc (by omega) (by omega) hwc hle_c
      | affineRepeat c a b reps =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 c (by omega)]
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
        | some wc =>
          have hne_c : expandRule G.rules c ≠ [] := fun h => by rw [h] at hwc; cases hwc
          cases hhc : segsOptHeight (expandRule G.rules c) with
          | none => exact absurd ((segsOptHeight_none_iff _).mp hhc) hne_c
          | some hc =>
            dsimp only
            have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
            simp only [hreps_ne, ↓reduceIte]; rw [shiftSegs_expandAffineRepeatAux]
            have hw_spec : some (w.scale da) = geomSumSpec (wc.scale da) a reps := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hfind := liftCopyAux_sound (wc.scale da) (hc.scale (da + db)) a b reps
              (log2Nat reps + 1) 0 xRem yAcc (by omega)
              (fun d hd => by
                have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
                rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
                injection hd with hd'; subst hd'; exact hle)
            unfold findGeomCopy; dsimp only at hfind ⊢
            generalize hres : liftCopyAux a b reps (buildPow2Table (wc.scale da) (hc.scale (da + db)) a b (log2Nat reps + 1)) 0 xRem yAcc = res at hfind ⊢
            rcases res with ⟨k, xIn, yIn⟩
            have hev := hfind.2.2 (shiftSegs da db (expandRule G.rules c))
              (by rw [segsOptWidth_shiftSegs, hwc]; rfl) (by rw [segsOptHeight_shiftSegs, hhc]; rfl)
            simp only [Nat.sub_zero] at hev; rw [hev]
            have hle_c : xIn.cmp (wc.scale (da + (k : Int) * a)) ≠ .gt := by rw [← DyadPos.scale_add_exp]; exact hfind.2.1
            rw [ih c (da + (k : Int) * a) (db + (k : Int) * b) xIn yIn wc (by omega) (by omega) hwc hle_c,
                shiftSegs_comp, Int.add_comm ((k : Int) * a) da, Int.add_comm ((k : Int) * b) db]
      | cat l r =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 l (by omega), shiftSegs_append]
        have hsplit := evalPtAux_append_split (shiftSegs da db (expandRule G.rules l))
          (shiftSegs da db (expandRule G.rules r)) xRem yAcc
        rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs] at hsplit
        cases hwl : segsOptWidth (expandRule G.rules l) with
        | none =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit; rw [hsplit]
          rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
          exact ih r da db xRem yAcc w (by omega) (by omega) hw hle
        | some wl =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit; dsimp only at hsplit ⊢
          cases hcmp : xRem.cmp (wl.scale da) with
          | lt | eq =>
            rw [hcmp] at hsplit; rw [hsplit]
            exact ih l da db xRem yAcc wl (by omega) (by omega) hwl (by rw [hcmp]; intro hc; cases hc)
          | gt =>
            rw [hcmp] at hsplit; rw [hsplit]; rw [segsOptWidth_append, hwl] at hw
            cases hwr : segsOptWidth (expandRule G.rules r) with
            | none => exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw; exact hle hcmp
            | some wr =>
              rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
              have hle_r : (xRem.sub (wl.scale da)).cmp (wr.scale da) ≠ .gt := by
                rw [DyadPos.cmp_sub_iff hcmp, ← DyadPos.scale_add]; exact hle
              exact ih r da db (xRem.sub (wl.scale da))
                (optAddPos yAcc (optScalePos (da + db) (segsOptHeight (expandRule G.rules l)))) wr (by omega) (by omega) hwr hle_r
  unfold evalSegSLP PAHomeo.evalPt SegSLP.toPA SegSLP.expand; dsimp only
  rw [theorem_evalPtAux_simplifySegs, hsp.2 G.root G.hroot]
  cases hw : segsOptWidth (expandRule G.rules G.root) with
  | none => rw [(segsOptWidth_none_iff _).mp hw]; rfl
  | some w =>
    have hne : expandRule G.rules G.root ≠ [] := fun h => by rw [h] at hw; cases hw
    cases hh : segsOptHeight (expandRule G.rules G.root) with
    | none => exact absurd ((segsOptHeight_none_iff _).mp hh) hne
    | some h =>
      dsimp only
      cases hc : x.cmp w with
      | gt =>
        have hsp_nil := evalPtAux_append_split (expandRule G.rules G.root) [] x none
        rw [List.append_nil, hw, hh] at hsp_nil; dsimp only at hsp_nil; rw [hc] at hsp_nil; exact hsp_nil.symm
      | lt | eq =>
        have hle : x.cmp (w.scale 0) ≠ .gt := by rw [DyadPos.scale_zero, hc]; intro c; cases c
        have hd := hdown (G.root + 1) G.root 0 0 x none w G.hroot (by omega) hw hle
        rw [shiftSegs_zero] at hd; exact hd

def SegRule.stepCost : SegRule → Nat
  | .geomRun _ _ _ _ len => 2 * (log2Nat (len + 1) + 2)
  | .repeat _ reps => 2 * (log2Nat (reps + 1) + 2)
  | .affineRepeat _ _ _ reps => 2 * (log2Nat (reps + 1) + 2)
  | _ => 1

def SegSLP.spanBuildSteps (G : SegSLP) : Nat := G.rules.foldl (fun acc r => acc + r.stepCost) 0

def evalDownSteps (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => 1
    | some .empty | some (.single _) => 1
    | some (.geomRun _ _ _ _ len) => 2 * (log2Nat (len + 1) + 2)
    | some (.shift c _ _) => 1 + evalDownSteps rules fuel c
    | some (.repeat c reps) => 2 * (log2Nat (reps + 1) + 2) + evalDownSteps rules fuel c
    | some (.affineRepeat c _ _ reps) => 2 * (log2Nat (reps + 1) + 2) + evalDownSteps rules fuel c
    | some (.cat l r) => 1 + max (evalDownSteps rules fuel l) (evalDownSteps rules fuel r)

def SegSLP.totalEvalSteps (G : SegSLP) : Nat :=
  G.spanBuildSteps + evalDownSteps G.rules (G.root + 1) G.root + 1

theorem theorem_evalSegSLP_polyram_cost (G : SegSLP) :
    G.totalEvalSteps ≤ 4 * G.size * (log2Nat (G.maxReps + 1) + 2) + 1 := by
  let perNode := 2 * (log2Nat (G.maxReps + 1) + 2)
  have hrule_le : ∀ r ∈ G.rules, r.stepCost ≤ perNode := by
    intro r hr; have hrm : r.repsOf ≤ G.maxReps := foldl_max_mem G.rules 1 r hr
    cases r with
    | empty | single _ | shift _ _ _ | cat _ _ => simp [SegRule.stepCost, perNode]; omega
    | geomRun _ _ _ _ len =>
      have := log2Nat_mono (show len + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
    | «repeat» _ reps =>
      have := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
    | affineRepeat _ _ _ reps =>
      have := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
  have hspan : G.spanBuildSteps ≤ G.size * perNode := by
    have hgen : ∀ (l : List SegRule) (acc : Nat), (∀ r ∈ l, r.stepCost ≤ perNode) →
        l.foldl (fun a r => a + r.stepCost) acc ≤ acc + l.length * perNode := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro acc hall; simp only [List.foldl_cons, List.length_cons]
        have hx := hall x (List.Mem.head xs)
        have hrec := ih (acc + x.stepCost) (fun r hr => hall r (List.Mem.tail x hr))
        rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [SegSLP.spanBuildSteps, SegSLP.size] using hgen G.rules 0 hrule_le
  have hdown : ∀ (fuel idx : Nat), idx < G.rules.length → evalDownSteps G.rules fuel idx ≤ (idx + 1) * perNode := by
    intro fuel; induction fuel with
    | zero =>
      intro idx _; have : 1 ≤ perNode := by simp [perNode]; omega
      have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega)
      simp [evalDownSteps]; omega
    | succ fuel ih =>
      intro idx hi; unfold evalDownSteps; rw [List.getElem?_eq_getElem hi]
      have hwf := G.wf idx hi; have hrle := hrule_le _ (List.getElem_mem hi)
      cases hr : G.rules[idx]'hi with
      | empty | single _ =>
        dsimp only; have : 1 ≤ perNode := by simp [perNode]; omega
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega); omega
      | geomRun _ _ _ _ len =>
        dsimp only; rw [hr] at hrle; simp only [SegRule.stepCost] at hrle
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega); omega
      | shift c _ _ =>
        dsimp only; rw [hr] at hwf; simp only [SegRule.wf] at hwf
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; simp [perNode] at hrec hm ⊢; omega
      | «repeat» c reps =>
        dsimp only; rw [hr] at hwf hrle; simp only [SegRule.wf] at hwf; simp only [SegRule.stepCost] at hrle
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      | affineRepeat c _ _ reps =>
        dsimp only; rw [hr] at hwf hrle; simp only [SegRule.wf] at hwf; simp only [SegRule.stepCost] at hrle
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      | cat l r =>
        dsimp only; rw [hr] at hwf; simp only [SegRule.wf] at hwf
        have hl := ih l (by omega); have hr' := ih r (by omega)
        have hml : (l + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        have hmr : (r + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; simp [perNode] at hl hr' hml hmr ⊢; omega
  have hroot_step := hdown (G.root + 1) G.root G.hroot
  have hroot_le : (G.root + 1) * perNode ≤ G.size * perNode :=
    Nat.mul_le_mul_right perNode (by unfold SegSLP.size; have := G.hroot; omega)
  unfold SegSLP.totalEvalSteps
  have hmul : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) = G.size * perNode + G.size * perNode := by
    dsimp only [perNode]
    have h1 : G.size * (2 * (log2Nat (G.maxReps + 1) + 2)) + G.size * (2 * (log2Nat (G.maxReps + 1) + 2)) =
              2 * (G.size * (2 * (log2Nat (G.maxReps + 1) + 2))) := by omega
    rw [h1, ← Nat.mul_assoc 2 G.size, Nat.mul_comm 2 G.size, Nat.mul_assoc G.size 2,
        ← Nat.mul_assoc 2 2, ← Nat.mul_assoc G.size (2 * 2), Nat.mul_comm G.size (2 * 2)]
  omega

-- Exact DAG depth and symmetric binary-split tree depth:
def ruleDepthFuel (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    match rules[idx]? with
    | some (.shift c _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.repeat c _) => 1 + ruleDepthFuel rules fuel c
    | some (.affineRepeat c _ _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.cat l r) => 1 + max (ruleDepthFuel rules fuel l) (ruleDepthFuel rules fuel r)
    | _ => 0

def ruleDepth (rules : List SegRule) (idx : Nat) : Nat := ruleDepthFuel rules (idx + 1) idx
def SegSLP.dagDepth (G : SegSLP) : Nat := ruleDepth G.rules G.root

def ruleDepthStep (rules : List SegRule) : SegRule → Nat
  | .empty | .single _ | .geomRun _ _ _ _ _ => 0
  | .shift c _ _ | .repeat c _ | .affineRepeat c _ _ _ => 1 + ruleDepth rules c
  | .cat l r => 1 + max (ruleDepth rules l) (ruleDepth rules r)

theorem ruleDepthFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 → ruleDepthFuel rules f1 idx = ruleDepthFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2; cases f2 with
    | zero => omega
    | succ f2 =>
      unfold ruleDepthFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c _ _ | «repeat» c _ | affineRepeat c _ _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem ruleDepth_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    ruleDepth rules idx = ruleDepthStep rules (rules[idx]'hi) := by
  conv => lhs; unfold ruleDepth ruleDepthFuel
  rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c _ _ | «repeat» c _ | affineRepeat c _ _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    exact congrArg (1 + ·) (ruleDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    rw [ruleDepthFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        ruleDepthFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem ruleDepth_eq_of_getElem? {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} {r : SegRule}
    (h : rules[idx]? = some r) : ruleDepth rules idx = ruleDepthStep rules r := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [ruleDepth_eq_of_wf hwf hi]; rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]

def symTreeDepthFuel (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    match rules[idx]? with
    | some (.geomRun _ _ _ _ len) => ceilLog2 len + 1
    | some (.shift c _ _) => 1 + symTreeDepthFuel rules fuel c
    | some (.repeat c reps) => ceilLog2 reps + 2 + symTreeDepthFuel rules fuel c
    | some (.affineRepeat c _ _ reps) => ceilLog2 reps + 2 + symTreeDepthFuel rules fuel c
    | some (.cat l r) => 1 + max (symTreeDepthFuel rules fuel l) (symTreeDepthFuel rules fuel r)
    | _ => 0

def symTreeDepth (rules : List SegRule) (idx : Nat) : Nat := symTreeDepthFuel rules (idx + 1) idx
def SegSLP.symDepth (G : SegSLP) : Nat := symTreeDepth G.rules G.root

def symTreeDepthStep (rules : List SegRule) : SegRule → Nat
  | .empty | .single _ => 0
  | .geomRun _ _ _ _ len => ceilLog2 len + 1
  | .shift c _ _ => 1 + symTreeDepth rules c
  | .repeat c reps => ceilLog2 reps + 2 + symTreeDepth rules c
  | .affineRepeat c _ _ reps => ceilLog2 reps + 2 + symTreeDepth rules c
  | .cat l r => 1 + max (symTreeDepth rules l) (symTreeDepth rules r)

theorem symTreeDepthFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 → symTreeDepthFuel rules f1 idx = symTreeDepthFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2; cases f2 with
    | zero => omega
    | succ f2 =>
      unfold symTreeDepthFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | «repeat» c reps | affineRepeat c _ _ reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (ceilLog2 reps + 2 + ·) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem symTreeDepth_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    symTreeDepth rules idx = symTreeDepthStep rules (rules[idx]'hi) := by
  conv => lhs; unfold symTreeDepth symTreeDepthFuel
  rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    exact congrArg (1 + ·) (symTreeDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | «repeat» c reps | affineRepeat c _ _ reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    exact congrArg (ceilLog2 reps + 2 + ·) (symTreeDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    rw [symTreeDepthFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        symTreeDepthFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem symTreeDepth_le_dagDepth_mul_log (G : SegSLP) :
    G.symDepth ≤ (G.dagDepth + 1) * (log2Nat (G.maxReps + 1) + 3) := by
  let L := log2Nat (G.maxReps + 1) + 3
  have hgen : ∀ idx < G.rules.length, symTreeDepth G.rules idx ≤ (ruleDepth G.rules idx + 1) * L := by
    intro idx; induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hi
      rw [symTreeDepth_eq_of_wf G.wf hi, ruleDepth_eq_of_wf G.wf hi]
      have hwf := G.wf idx hi
      have hrm : (G.rules[idx]'hi).repsOf ≤ G.maxReps := foldl_max_mem G.rules 1 _ (List.getElem_mem hi)
      cases hr : G.rules[idx]'hi with
      | empty | single _ => simp [symTreeDepthStep, ruleDepthStep]
      | geomRun _ _ _ _ len =>
        rw [hr] at hrm; simp only [SegRule.repsOf] at hrm
        simp only [symTreeDepthStep, ruleDepthStep, Nat.zero_add, Nat.one_mul, L]
        have h1 := ceilLog2_le_log2Nat_succ len
        have h2 := log2Nat_mono (show len + 1 ≤ G.maxReps + 1 by omega)
        omega
      | shift c _ _ =>
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
        simp only [symTreeDepthStep, ruleDepthStep]
        have hrec := ih c hwf (by omega)
        rw [show 1 + ruleDepth G.rules c + 1 = (ruleDepth G.rules c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hrec ⊢; omega
      | «repeat» c reps | affineRepeat c _ _ reps =>
        rw [hr] at hwf hrm; simp only [SegRule.wf] at hwf; simp only [SegRule.repsOf] at hrm
        simp only [symTreeDepthStep, ruleDepthStep]
        have hrec := ih c hwf (by omega)
        have h1 := ceilLog2_le_log2Nat_succ reps
        have h2 := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by omega)
        rw [show 1 + ruleDepth G.rules c + 1 = (ruleDepth G.rules c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hrec ⊢; omega
      | cat l r =>
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
        simp only [symTreeDepthStep, ruleDepthStep]
        have hl := ih l hwf.1 (by omega); have hr' := ih r hwf.2 (by omega)
        have hm1 : (ruleDepth G.rules l + 1) * L ≤ (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        have hm2 : (ruleDepth G.rules r + 1) * L ≤ (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        rw [show 1 + max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1 =
                 (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hl hr' hm1 hm2 ⊢; omega
  exact hgen G.root G.hroot

/-! ============================================================================
    PART 1A (`[机证]`): Exact Domain Splitting (`splitSegsByX`, `sliceSegsX`),
    Breakpoint Counting (`countSlopeChanges`), Compressed Slope-Tag Oracle
    (`buildTags`, `queryConstSlopeGlobal`), & DAG Domain Slicing (`splitRuleByXAux`, `sliceRuleByXAux`)
    ============================================================================ -/

def splitSegsByX : List Seg → DyadPos → List Seg × List Seg
  | [], _ => ([], [])
  | s :: rest, xCut =>
    match xCut.cmp s.dx with
    | .lt => ([⟨xCut, s.logSlope⟩], ⟨s.dx.sub xCut, s.logSlope⟩ :: rest)
    | .eq => ([s], rest)
    | .gt =>
      let (l1, l2) := splitSegsByX rest (xCut.sub s.dx)
      (s :: l1, l2)

theorem evalPtAux_splitSegsByX (l : List Seg) :
    ∀ (xCut x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux ((splitSegsByX l xCut).1 ++ (splitSegsByX l xCut).2) x yAcc = evalPtAux l x yAcc := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro xCut x yAcc; unfold splitSegsByX
    cases hc : xCut.cmp s.dx with
    | lt =>
      dsimp only [List.singleton_append]
      have hdx : xCut.add (s.dx.sub xCut) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)
      rw [← evalPtAux_same_slope_merge, hdx]
    | eq => rfl
    | gt =>
      dsimp only [List.cons_append]; unfold evalPtAux
      cases x.cmp s.dx with
      | lt | eq => rfl
      | gt => exact ih (xCut.sub s.dx) (x.sub s.dx) _

theorem segsOptWidth_splitSegsByX (l : List Seg) :
    ∀ (xCut W : DyadPos), segsOptWidth l = some W →
      (xCut.cmp W ≠ .gt → segsOptWidth (splitSegsByX l xCut).1 = some xCut) ∧
      (xCut.cmp W = .lt → segsOptWidth (splitSegsByX l xCut).2 = some (W.sub xCut)) ∧
      (xCut.cmp W ≠ .lt → splitSegsByX l xCut = (l, [])) := by
  induction l with
  | nil => intro _ _ h; simp [segsOptWidth] at h
  | cons s rest ih =>
    intro xCut W hw
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      unfold splitSegsByX
      cases hc : xCut.cmp s.dx with
      | lt => exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        exact ⟨fun _ => by simp [segsOptWidth, optAddPos, heq], (fun h => by cases h), fun _ => rfl⟩
      | gt => exact ⟨fun h => absurd rfl h, (fun h => by cases h), fun _ => rfl⟩
    | some wrest =>
      simp only [segsOptWidth, hr, optAddPos, Option.some.injEq] at hw; subst hw
      unfold splitSegsByX
      cases hc : xCut.cmp s.dx with
      | lt =>
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := DyadPos.cmp_lt_trans hc (DyadPos.cmp_lt_add_right _ _)
        refine ⟨fun _ => rfl, fun _ => ?_, fun h => absurd hlt_tot h⟩
        simp only [segsOptWidth, hr, optAddPos]; congr 1
        exact (DyadPos.add_sub_right (DyadPos.cmp_flip_lt_gt hc)).symm
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := by rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        refine ⟨fun _ => by simp [segsOptWidth, optAddPos, heq], fun _ => ?_, fun h => absurd hlt_tot h⟩
        rw [hr, heq, DyadPos.add_sub_left]
      | gt =>
        have hrec := ih (xCut.sub s.dx) wrest hr
        have hcmp_tot : xCut.cmp (s.dx.add wrest) = (xCut.sub s.dx).cmp wrest := (DyadPos.cmp_sub_iff hc).symm
        refine ⟨fun hle => ?_, fun hlt => ?_, fun hge => ?_⟩
        · rw [hcmp_tot] at hle; simp only [segsOptWidth, hrec.1 hle, optAddPos]
          congr 1; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        · rw [hcmp_tot] at hlt; rw [hrec.2.1 hlt]; congr 1
          have hgt_r : wrest.cmp (xCut.sub s.dx) = .gt := DyadPos.cmp_flip_lt_gt hlt
          apply DyadPos.add_left_cancel (a := xCut)
          have h1 : xCut.add ((s.dx.add wrest).sub xCut) = s.dx.add wrest := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt (by rwa [hcmp_tot]))
          have h2 : s.dx.add (xCut.sub s.dx) = xCut := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
          have h3 : (xCut.sub s.dx).add (wrest.sub (xCut.sub s.dx)) = wrest := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_r
          rw [h1]; conv => lhs; arg 1; rw [← h2]
          rw [DyadPos.add_assoc, h3]
        · rw [hcmp_tot] at hge; rw [hrec.2.2 hge]

theorem splitSegsByX_append (l1 l2 : List Seg) (xCut : DyadPos) :
    match segsOptWidth l1 with
    | none => splitSegsByX (l1 ++ l2) xCut = splitSegsByX l2 xCut
    | some w1 =>
      match xCut.cmp w1 with
      | .lt => splitSegsByX (l1 ++ l2) xCut = ((splitSegsByX l1 xCut).1, (splitSegsByX l1 xCut).2 ++ l2)
      | .eq => splitSegsByX (l1 ++ l2) xCut = (l1, l2)
      | .gt => splitSegsByX (l1 ++ l2) xCut = (l1 ++ (splitSegsByX l2 (xCut.sub w1)).1, (splitSegsByX l2 (xCut.sub w1)).2) := by
  induction l1 generalizing xCut with
  | nil => rfl
  | cons s rest ih =>
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptWidth, optAddPos, List.singleton_append]
      cases hc : xCut.cmp s.dx <;> simp [splitSegsByX, hc]
    | some wrest =>
      simp only [segsOptWidth, hr, optAddPos, List.cons_append]
      cases hc1 : xCut.cmp s.dx with
      | lt =>
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right _ _)
        rw [hlt_tot]; simp [splitSegsByX, hc1]
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc1
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := by rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        rw [hlt_tot]; simp [splitSegsByX, hc1]
      | gt =>
        have hrec := ih (xCut.sub s.dx); rw [hr] at hrec; dsimp only at hrec
        rw [← DyadPos.cmp_sub_iff hc1]
        cases hc2 : (xCut.sub s.dx).cmp wrest with
        | lt | eq => rw [hc2] at hrec; dsimp only at hrec ⊢; unfold splitSegsByX; simp only [hc1, hrec]
        | gt =>
          rw [hc2] at hrec; dsimp only at hrec ⊢
          conv => lhs; unfold splitSegsByX
          simp only [hc1, hrec, DyadPos.sub_sub_eq_sub_add hc1 hc2]

theorem splitSegsByX_shiftSegs (da db : Int) (l : List Seg) :
    ∀ xCut : DyadPos,
      splitSegsByX (shiftSegs da db l) xCut =
      (shiftSegs da db (splitSegsByX l (xCut.scale (-da))).1,
       shiftSegs da db (splitSegsByX l (xCut.scale (-da))).2) := by
  induction l with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro xCut
    change splitSegsByX (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) xCut = _
    unfold splitSegsByX
    have hcmp : xCut.cmp (s.dx.scale da) = (xCut.scale (-da)).cmp s.dx := by
      rw [← DyadPos.cmp_scale xCut _ (-da), DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero]
    rw [hcmp]
    cases hc : (xCut.scale (-da)).cmp s.dx with
    | lt =>
      dsimp only [shiftSegs, List.map_cons, List.map_nil]
      congr 1
      · congr 1; congr 1; rw [DyadPos.scale_add_exp, show -da + da = 0 by omega, DyadPos.scale_zero]
      · congr 1; congr 1
        have h1 := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt hc) da
        rw [DyadPos.scale_add_exp, show -da + da = 0 by omega, DyadPos.scale_zero] at h1; exact h1
    | eq => rfl
    | gt =>
      dsimp only
      have hgt_orig : xCut.cmp (s.dx.scale da) = .gt := by rw [hcmp, hc]
      have hsub : (xCut.sub (s.dx.scale da)).scale (-da) = (xCut.scale (-da)).sub s.dx := by
        rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero]
      rw [ih (xCut.sub (s.dx.scale da)), hsub]; rfl

theorem splitSegsByX_slice_eq (l : List Seg) :
    ∀ (x0 dx : DyadPos),
      (splitSegsByX (splitSegsByX l (x0.add dx)).1 x0).2 = (splitSegsByX (splitSegsByX l x0).2 dx).1 ∧
      (splitSegsByX (splitSegsByX l x0).2 dx).2 = (splitSegsByX l (x0.add dx)).2 := by
  induction l with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro x0 dx
    cases hc0 : x0.cmp s.dx with
    | lt =>
      have hsum : x0.add (s.dx.sub x0) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc0)
      have hcmp_sum : (x0.add dx).cmp s.dx = dx.cmp (s.dx.sub x0) := by
        conv => lhs; rw [← hsum]
        exact DyadPos.cmp_add_left x0 dx (s.dx.sub x0)
      cases hc1 : (x0.add dx).cmp s.dx with
      | lt =>
        have hdx_lt : dx.cmp (s.dx.sub x0) = .lt := by rw [← hcmp_sum, hc1]
        have hlt_x0 : x0.cmp (x0.add dx) = .lt := DyadPos.cmp_lt_add_right x0 dx
        simp only [splitSegsByX, hc0, hc1, hlt_x0, hdx_lt, DyadPos.add_sub_left, DyadPos.sub_sub_inner hc1, and_self]
      | eq =>
        have hdx_eq : dx.cmp (s.dx.sub x0) = .eq := by rw [← hcmp_sum, hc1]
        simp only [splitSegsByX, hc0, hc1, hdx_eq, and_self]
      | gt =>
        have hdx_gt : dx.cmp (s.dx.sub x0) = .gt := by rw [← hcmp_sum, hc1]
        simp only [splitSegsByX, hc0, hc1, hdx_gt, DyadPos.sub_sub_right hc0 hdx_gt, and_self]
    | eq =>
      have hx0_eq : x0 = s.dx := (DyadPos.cmp_eq_iff _ _).mp hc0
      have h1 : splitSegsByX (s :: rest) (x0.add dx) =
          (s :: (splitSegsByX rest dx).1, (splitSegsByX rest dx).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hx0_eq, DyadPos.cmp_gt_add_left, DyadPos.add_sub_left]
      have h2 : splitSegsByX (s :: rest) x0 = ([s], rest) := by
        conv => lhs; unfold splitSegsByX
        simp only [hc0]
      rw [h1, h2]; simp only [splitSegsByX, hc0, and_self]
    | gt =>
      have hgt_sum : (x0.add dx).cmp s.dx = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc0) (DyadPos.cmp_lt_add_right x0 dx))
      have h1 : splitSegsByX (s :: rest) (x0.add dx) =
          (s :: (splitSegsByX rest ((x0.sub s.dx).add dx)).1, (splitSegsByX rest ((x0.sub s.dx).add dx)).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hgt_sum, DyadPos.add_sub_right hc0]
      have h2 : splitSegsByX (s :: rest) x0 =
          (s :: (splitSegsByX rest (x0.sub s.dx)).1, (splitSegsByX rest (x0.sub s.dx)).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hc0]
      rw [h1, h2]; dsimp only
      conv => lhs; arg 1; arg 1; unfold splitSegsByX
      simp only [hc0]; exact ih (x0.sub s.dx) dx

theorem splitSegsByX_expandAffineRepeatAux (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot xCut : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot) (hlt : xCut.cmp wTot = .lt) :
    let res := findGeomCopy wc wc a 0 reps xCut none
    let k := res.1
    let xRem := res.2.1
    let sp := splitSegsByX base (xRem.scale (-((k : Int) * a)))
    k < reps ∧
    xRem.cmp (wc.scale ((k : Int) * a)) ≠ .gt ∧
    splitSegsByX (expandAffineRepeatAux base a b 0 reps) xCut =
      (expandAffineRepeatAux base a b 0 k ++ shiftSegs ((k : Int) * a) ((k : Int) * b) sp.1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) sp.2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
  have hfind := liftCopyAux_sound wc wc a 0 reps (log2Nat reps + 1) 0 xCut none (by omega)
    (fun d hd => by
      have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
      rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, hwtot] at hd
      injection hd with hd'; subst hd'; rw [hlt]; intro c; cases c)
  have hinv := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 xCut none
  dsimp only [findGeomCopy] at hfind hinv ⊢
  generalize hres : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 xCut none = res at hfind hinv ⊢
  rcases res with ⟨k, xRem, yAcc'⟩; dsimp only at hfind hinv ⊢
  have hk_lt : k < reps := hfind.1
  have hxRem_le : xRem.cmp (wc.scale ((k : Int) * a)) ≠ .gt := hfind.2.1
  refine ⟨hk_lt, hxRem_le, ?_⟩
  conv => lhs; arg 1; rw [show reps = k + (1 + (reps - k - 1)) by omega, expandAffineRepeatAux_split, expandAffineRepeatAux_split]
  have hcopy : expandAffineRepeatAux base a b (0 + k) 1 = shiftSegs ((k : Int) * a) ((k : Int) * b) base := by
    simp [expandAffineRepeatAux]
  have hsuf : expandAffineRepeatAux base a b (0 + k + 1) (reps - k - 1) =
              shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1)) := by
    rw [shiftSegs_expandAffineRepeatAux_offset]; simp
  rw [hcopy, hsuf]
  have hsp_mid : splitSegsByX (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
      shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xRem =
      (shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByX base (xRem.scale (-((k : Int) * a)))).1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByX base (xRem.scale (-((k : Int) * a)))).2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
    have happ := splitSegsByX_append (shiftSegs ((k : Int) * a) ((k : Int) * b) base)
      (shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xRem
    have hwk : segsOptWidth (shiftSegs ((k : Int) * a) ((k : Int) * b) base) = some (wc.scale ((k : Int) * a)) := by
      rw [segsOptWidth_shiftSegs, hwc]; rfl
    rw [hwk] at happ; dsimp only at happ
    have hsh := splitSegsByX_shiftSegs ((k : Int) * a) ((k : Int) * b) base xRem
    cases hcx : xRem.cmp (wc.scale ((k : Int) * a)) with
    | gt => exact absurd hcx hxRem_le
    | lt => rw [hcx] at happ; rw [happ, hsh]
    | eq =>
      rw [hcx] at happ; rw [happ]
      have hge := (segsOptWidth_splitSegsByX (shiftSegs ((k : Int) * a) ((k : Int) * b) base) xRem _ hwk).2.2 (by rw [hcx]; intro c; cases c)
      rw [hsh] at hge; injection hge with hL hR; rw [hL, hR]; simp
  have hsp_pref := splitSegsByX_append (expandAffineRepeatAux base a b 0 k)
    (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
     shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xCut
  rw [segsOptWidth_expandAffineRepeatAux, hwc] at hsp_pref; simp only [Int.natCast_zero, Int.zero_mul] at hsp_pref
  cases hk0 : k with
  | zero =>
    subst hk0; simp only [geomSumSpec, optScalePos] at hsp_pref hinv; simp only [optAddPos, Option.some.injEq] at hinv
    subst hinv; rw [hsp_pref, hsp_mid]; simp [expandAffineRepeatAux]
  | succ m =>
    subst hk0
    obtain ⟨wPref, wPref_eq⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
    rw [wPref_eq] at hsp_pref hinv
    simp only [geomSumSpec, optScalePos, DyadPos.scale_zero, optAddPos, Option.some.injEq] at hsp_pref hinv
    have hgt_pref : xCut.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRem
    have hsub_pref : xCut.sub wPref = xRem := by rw [← hinv]; exact DyadPos.add_sub_left wPref xRem
    rw [hgt_pref, hsub_pref] at hsp_pref; rw [hsp_pref, hsp_mid]

-- Exact domain slicing `cutPrefixByX` & `sliceSegsX` (including trailing slope-0 ray `[W_l, ∞)`!):
def cutPrefixByX (l : List Seg) (xLen : DyadPos) : List Seg :=
  match segsOptWidth l with
  | none => [⟨xLen, 0⟩]
  | some w =>
    match xLen.cmp w with
    | .gt => l ++ [⟨xLen.sub w, 0⟩]
    | _   => (splitSegsByX l xLen).1

def sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) : List Seg :=
  match xLo with
  | none => cutPrefixByX l xLen
  | some lo => cutPrefixByX (splitSegsByX l lo).2 xLen

theorem segsOptWidth_cutPrefixByX (l : List Seg) (xLen : DyadPos) :
    segsOptWidth (cutPrefixByX l xLen) = some xLen := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none => rfl
  | some w =>
    dsimp only
    cases hc : xLen.cmp w with
    | gt =>
      rw [segsOptWidth_append, hw]; simp only [segsOptWidth, optAddPos]
      congr 1; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
    | lt | eq =>
      exact (segsOptWidth_splitSegsByX l xLen w hw).1 (by rw [hc]; intro c; cases c)

theorem segsOptWidth_sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) :
    segsOptWidth (sliceSegsX l xLo xLen) = some xLen := by
  cases xLo <;> exact segsOptWidth_cutPrefixByX _ xLen

theorem sliceSegsX_ne_nil (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) :
    sliceSegsX l xLo xLen ≠ [] := fun h => by
  have hw := segsOptWidth_sliceSegsX l xLo xLen; rw [h] at hw; cases hw

theorem cutPrefixByX_of_le {l : List Seg} {w xLen : DyadPos}
    (hw : segsOptWidth l = some w) (hle : xLen.cmp w ≠ .gt) :
    cutPrefixByX l xLen = (splitSegsByX l xLen).1 := by
  unfold cutPrefixByX; rw [hw]; dsimp only
  cases hc : xLen.cmp w with | gt => exact absurd hc hle | lt | eq => rfl

theorem cutPrefixByX_full {l : List Seg} {w : DyadPos} (hw : segsOptWidth l = some w) :
    cutPrefixByX l w = l := by
  rw [cutPrefixByX_of_le hw (by rw [DyadPos.cmp_self_eq]; intro c; cases c)]
  have hge := (segsOptWidth_splitSegsByX l w w hw).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
  rw [hge]

theorem evalPtAux_cutPrefixByX (l : List Seg) (xLen u : DyadPos) (hu : u.cmp xLen ≠ .gt) :
    evalPtAux (cutPrefixByX l xLen) u none = evalPtAux l u none := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none =>
    rw [(segsOptWidth_none_iff l).mp hw]
    rw [evalPtAux_head_le ⟨xLen, 0⟩ [] u hu, DyadPos.scale_zero]; rfl
  | some w =>
    dsimp only
    cases hc : xLen.cmp w with
    | gt =>
      rw [evalPtAux_append_split, hw]; dsimp only
      cases huw : u.cmp w with
      | lt | eq => rfl
      | gt =>
        have hle_sub : (u.sub w).cmp (xLen.sub w) ≠ .gt := by
          intro hgt
          have h1 : u.cmp xLen = .gt := by
            rw [← DyadPos.sub_add_cancel hc, DyadPos.add_comm (xLen.sub w) w, ← DyadPos.cmp_sub_iff huw]; exact hgt
          exact hu h1
        rw [evalPtAux_yAcc_eq _ (u.sub w) _, evalPtAux_head_le ⟨xLen.sub w, 0⟩ [] (u.sub w) hle_sub, DyadPos.scale_zero]
        have hsp := evalPtAux_append_split l [] u none
        rw [List.append_nil, hw] at hsp; dsimp only at hsp; rw [huw] at hsp; rw [hsp]; simp only [optAddPos]
        cases segsOptHeight l <;> rfl
    | lt | eq =>
      have hsp := evalPtAux_append_split (splitSegsByX l xLen).1 (splitSegsByX l xLen).2 u none
      rw [evalPtAux_splitSegsByX] at hsp
      have hw1 := (segsOptWidth_splitSegsByX l xLen w hw).1 (by rw [hc]; intro c; cases c)
      rw [hw1] at hsp; dsimp only at hsp; cases hux : u.cmp xLen with
      | gt => exact absurd hux hu
      | lt | eq => rw [hux] at hsp; exact hsp.symm

theorem evalPtAux_sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen u : DyadPos) (hu : u.cmp xLen ≠ .gt) :
    match xLo with
    | none => evalPtAux (sliceSegsX l none xLen) u none = evalPtAux l u none
    | some lo => (evalPtAux l lo none).add (evalPtAux (sliceSegsX l (some lo) xLen) u none) = evalPtAux l (lo.add u) none := by
  cases xLo with
  | none => exact evalPtAux_cutPrefixByX l xLen u hu
  | some lo =>
    dsimp only [sliceSegsX]
    rw [evalPtAux_cutPrefixByX (splitSegsByX l lo).2 xLen u hu]
    cases hw : segsOptWidth l with
    | none =>
      rw [(segsOptWidth_none_iff l).mp hw]; rfl
    | some w =>
      cases hc : lo.cmp w with
      | lt | eq =>
        have hw1 := (segsOptWidth_splitSegsByX l lo w hw).1 (by rw [hc]; intro c; cases c)
        have hne1 : (splitSegsByX l lo).1 ≠ [] := fun h => by rw [h] at hw1; cases hw1
        obtain ⟨h1, hh1⟩ := segsOptHeight_some_of_ne_nil hne1
        have hsp_lo := evalPtAux_append_split (splitSegsByX l lo).1 (splitSegsByX l lo).2 lo none
        rw [evalPtAux_splitSegsByX, hw1] at hsp_lo; dsimp only at hsp_lo; rw [DyadPos.cmp_self_eq] at hsp_lo
        have hlo_eq : evalPtAux l lo none = h1 := by
          rw [hsp_lo]; exact evalPtAux_at_width _ lo h1 hw1 hh1
        have hsp_sum := evalPtAux_append_split (splitSegsByX l lo).1 (splitSegsByX l lo).2 (lo.add u) none
        rw [evalPtAux_splitSegsByX, hw1] at hsp_sum; dsimp only at hsp_sum
        rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hh1] at hsp_sum; dsimp only at hsp_sum
        rw [hsp_sum, hlo_eq]; simp only [optAddPos]; rw [evalPtAux_yAcc_eq _ u (some h1)]; rfl
      | gt =>
        have hge := (segsOptWidth_splitSegsByX l lo w hw).2.2 (by rw [hc]; intro c; cases c)
        rw [hge]; dsimp only [evalPtAux]
        have hne : l ≠ [] := fun h => by rw [h] at hw; cases hw
        obtain ⟨hl, hhl⟩ := segsOptHeight_some_of_ne_nil hne
        have h1 := evalPtAux_append_split l [] lo none
        rw [List.append_nil, hw] at h1; dsimp only at h1; rw [hc, hhl] at h1
        have hgt_sum : (lo.add u).cmp w = .gt :=
          DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc) (DyadPos.cmp_lt_add_right lo u))
        have h2 := evalPtAux_append_split l [] (lo.add u) none
        rw [List.append_nil, hw] at h2; dsimp only at h2; rw [hgt_sum, hhl] at h2
        rw [h1, h2]; simp only [optAddPos, evalPtAux, DyadPos.add_assoc, DyadPos.add_sub_right hc]

theorem splitSegsByX_prefix_prefix (l : List Seg) :
    ∀ (x0 dx : DyadPos), (splitSegsByX (splitSegsByX l (x0.add dx)).1 x0).1 = (splitSegsByX l x0).1 := by
  induction l with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x0 dx
    cases hc0 : x0.cmp s.dx with
    | lt =>
      cases hc1 : (x0.add dx).cmp s.dx with
      | lt =>
        have hlt : x0.cmp (x0.add dx) = .lt := DyadPos.cmp_lt_add_right x0 dx
        simp only [splitSegsByX, hc0, hc1, hlt]
      | eq => simp only [splitSegsByX, hc0, hc1]
      | gt => simp only [splitSegsByX, hc0, hc1]
    | eq =>
      have hx0 : x0 = s.dx := (DyadPos.cmp_eq_iff _ _).mp hc0
      have hgt : (x0.add dx).cmp s.dx = .gt := by rw [← hx0]; exact DyadPos.cmp_gt_add_left x0 dx
      simp only [splitSegsByX, hc0, hgt]
    | gt =>
      have hgt : (x0.add dx).cmp s.dx = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc0) (DyadPos.cmp_lt_add_right x0 dx))
      simp only [splitSegsByX, hc0, hgt, DyadPos.add_sub_right hc0]
      exact congrArg (s :: ·) (ih (x0.sub s.dx) dx)

theorem splitSegsByX_cutPrefixByX_add (l : List Seg) (h1 h2 : DyadPos) :
    splitSegsByX (cutPrefixByX l (h1.add h2)) h1 =
    (cutPrefixByX l h1, cutPrefixByX (splitSegsByX l h1).2 h2) := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none =>
    rw [(segsOptWidth_none_iff l).mp hw]
    simp only [splitSegsByX, DyadPos.cmp_lt_add_right, DyadPos.add_sub_left, segsOptWidth]
  | some w =>
    dsimp only
    cases hc1 : h1.cmp w with
    | lt =>
      have hw2 := (segsOptWidth_splitSegsByX l h1 w hw).2.1 hc1
      rw [hw2]; dsimp only
      have hcmp_sum : (h1.add h2).cmp w = h2.cmp (w.sub h1) := by
        have hs : h1.add (w.sub h1) = w := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc1)
        conv => lhs; rw [← hs]
        exact DyadPos.cmp_add_left h1 h2 (w.sub h1)
      cases hc2 : (h1.add h2).cmp w with
      | lt =>
        have hh2 : h2.cmp (w.sub h1) = .lt := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        exact Prod.ext (splitSegsByX_prefix_prefix l h1 h2) (splitSegsByX_slice_eq l h1 h2).1
      | eq =>
        have hh2 : h2.cmp (w.sub h1) = .eq := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        have hge := (segsOptWidth_splitSegsByX l (h1.add h2) w hw).2.2 (by rw [hc2]; intro c; cases c)
        rw [hge]; dsimp only
        have hge2 := (segsOptWidth_splitSegsByX (splitSegsByX l h1).2 h2 (w.sub h1) hw2).2.2 (by rw [hh2]; intro c; cases c)
        rw [hge2]
      | gt =>
        have hh2 : h2.cmp (w.sub h1) = .gt := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
        rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ]
        congr 1; congr 1; congr 1; congr 1
        exact (DyadPos.sub_sub_right hc1 hh2).symm
    | eq =>
      have hge := (segsOptWidth_splitSegsByX l h1 w hw).2.2 (by rw [hc1]; intro c; cases c)
      have heq := (DyadPos.cmp_eq_iff h1 w).mp hc1
      have hgt : (h1.add h2).cmp w = .gt := by rw [← heq]; exact DyadPos.cmp_gt_add_left h1 h2
      rw [hge, hgt]; simp only [segsOptWidth]
      have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
      rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ, heq, DyadPos.add_sub_left]
    | gt =>
      have hge := (segsOptWidth_splitSegsByX l h1 w hw).2.2 (by rw [hc1]; intro c; cases c)
      have hgt : (h1.add h2).cmp w = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc1) (DyadPos.cmp_lt_add_right h1 h2))
      rw [hge, hgt]; simp only [segsOptWidth]
      have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
      rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ]
      simp only [splitSegsByX, DyadPos.add_sub_right hc1, DyadPos.cmp_lt_add_right, DyadPos.add_sub_left]

theorem splitSegsByX_sliceSegsX_add (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1 =
    (sliceSegsX l xLo h1, sliceSegsX l (optAddPos xLo (some h1)) h2) := by
  cases xLo with
  | none => exact splitSegsByX_cutPrefixByX_add l h1 h2
  | some lo =>
    simp only [sliceSegsX, optAddPos]
    rw [splitSegsByX_cutPrefixByX_add (splitSegsByX l lo).2 h1 h2, (splitSegsByX_slice_eq l lo h1).2]

theorem sliceSegsX_full {l : List Seg} {w : DyadPos} (hw : segsOptWidth l = some w) :
    sliceSegsX l none w = l := cutPrefixByX_full hw

theorem sliceSegsX_shiftSegs (da db : Int) (l : List Seg) (xLo : Option DyadPos) (xLen w : DyadPos)
    (hw : segsOptWidth l = some w) (hle : (optAddRight xLo xLen).cmp (w.scale da) ≠ .gt) :
    sliceSegsX (shiftSegs da db l) xLo xLen =
    shiftSegs da db (sliceSegsX l (optScalePos (-da) xLo) (xLen.scale (-da))) := by
  cases xLo with
  | none =>
    simp only [sliceSegsX, optScalePos, optAddRight] at hle ⊢
    have hw_sh : segsOptWidth (shiftSegs da db l) = some (w.scale da) := by rw [segsOptWidth_shiftSegs, hw]; rfl
    have hle' : (xLen.scale (-da)).cmp w ≠ .gt := by
      have hsc := DyadPos.cmp_scale xLen (w.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
      rw [hsc]; exact hle
    rw [cutPrefixByX_of_le hw_sh hle, cutPrefixByX_of_le hw hle', splitSegsByX_shiftSegs]
  | some lo =>
    simp only [sliceSegsX, optScalePos, optAddRight] at hle ⊢
    have hlt_lo : lo.cmp (w.scale da) = .lt :=
      DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle
    have hlt_lo' : (lo.scale (-da)).cmp w = .lt := by
      have hsc := DyadPos.cmp_scale lo (w.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
      rw [hsc]; exact hlt_lo
    have hw_sh : segsOptWidth (shiftSegs da db l) = some (w.scale da) := by rw [segsOptWidth_shiftSegs, hw]; rfl
    have hw2_sh := (segsOptWidth_splitSegsByX (shiftSegs da db l) lo (w.scale da) hw_sh).2.1 hlt_lo
    have hw2 := (segsOptWidth_splitSegsByX l (lo.scale (-da)) w hw).2.1 hlt_lo'
    have hle_rem : xLen.cmp ((w.scale da).sub lo) ≠ .gt := by
      have hsum : lo.add ((w.scale da).sub lo) = w.scale da := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hsum]; exact hle
    have hle_rem' : (xLen.scale (-da)).cmp (w.sub (lo.scale (-da))) ≠ .gt := by
      have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt hlt_lo) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsub
      rw [hsub, DyadPos.cmp_scale]; exact hle_rem
    rw [cutPrefixByX_of_le hw2_sh hle_rem, cutPrefixByX_of_le hw2 hle_rem',
        splitSegsByX_shiftSegs, splitSegsByX_shiftSegs]

theorem sliceSegsX_append_cases (l1 l2 : List Seg) (w1 : DyadPos) (hw1 : segsOptWidth l1 = some w1)
    (xLo : Option DyadPos) (xLen : DyadPos) :
    match (optAddRight xLo xLen).cmp w1 with
    | .lt | .eq => sliceSegsX (l1 ++ l2) xLo xLen = sliceSegsX l1 xLo xLen
    | .gt =>
      match xLo with
      | none => sliceSegsX (l1 ++ l2) none xLen = l1 ++ sliceSegsX l2 none (xLen.sub w1)
      | some lo =>
        match lo.cmp w1 with
        | .gt => sliceSegsX (l1 ++ l2) (some lo) xLen = sliceSegsX l2 (some (lo.sub w1)) xLen
        | .eq => sliceSegsX (l1 ++ l2) (some lo) xLen = sliceSegsX l2 none xLen
        | .lt => sliceSegsX (l1 ++ l2) (some lo) xLen =
                   sliceSegsX l1 (some lo) (w1.sub lo) ++ sliceSegsX l2 none ((lo.add xLen).sub w1) := by
  cases hEnd : (optAddRight xLo xLen).cmp w1 with
  | lt | eq =>
    have hle_end : (optAddRight xLo xLen).cmp w1 ≠ .gt := by rw [hEnd]; intro c; cases c
    cases xLo with
    | none =>
      simp only [sliceSegsX, optAddRight] at hle_end ⊢
      rw [cutPrefixByX_of_le hw1 hle_end]
      have happ := splitSegsByX_append l1 l2 xLen
      rw [hw1] at happ; dsimp only at happ
      cases hw2 : segsOptWidth l2 with
      | none => rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil]; exact cutPrefixByX_of_le hw1 hle_end
      | some w2 =>
        have hlt_tot : xLen.cmp (w1.add w2) = .lt := DyadPos.cmp_le_lt_trans hle_end (DyadPos.cmp_lt_add_right w1 w2)
        have hwtot : segsOptWidth (l1 ++ l2) = some (w1.add w2) := by rw [segsOptWidth_append, hw1, hw2]; rfl
        rw [cutPrefixByX_of_le hwtot (by rw [hlt_tot]; intro c; cases c)]
        cases hx1 : xLen.cmp w1 with
        | gt => exact absurd hx1 hle_end
        | lt => rw [hx1] at happ; rw [happ]
        | eq =>
          rw [hx1] at happ; rw [happ]
          have hge := (segsOptWidth_splitSegsByX l1 xLen w1 hw1).2.2 (by rw [hx1]; intro c; cases c)
          rw [hge]
    | some lo =>
      simp only [sliceSegsX, optAddRight] at hle_end ⊢
      have hlt_lo : lo.cmp w1 = .lt := DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle_end
      have happ := splitSegsByX_append l1 l2 lo; rw [hw1] at happ; dsimp only at happ; rw [hlt_lo] at happ
      rw [happ]; dsimp only
      have hw1r := (segsOptWidth_splitSegsByX l1 lo w1 hw1).2.1 hlt_lo
      have hle_rem : xLen.cmp (w1.sub lo) ≠ .gt := by
        have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
        rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hle_end
      rw [cutPrefixByX_of_le hw1r hle_rem]
      cases hw2 : segsOptWidth l2 with
      | none => rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil]; exact cutPrefixByX_of_le hw1r hle_rem
      | some w2 =>
        have hwtot : segsOptWidth ((splitSegsByX l1 lo).2 ++ l2) = some ((w1.sub lo).add w2) := by
          rw [segsOptWidth_append, hw1r, hw2]; rfl
        have hlt_tot : xLen.cmp ((w1.sub lo).add w2) = .lt :=
          DyadPos.cmp_le_lt_trans hle_rem (DyadPos.cmp_lt_add_right _ _)
        rw [cutPrefixByX_of_le hwtot (by rw [hlt_tot]; intro c; cases c)]
        have happ2 := splitSegsByX_append (splitSegsByX l1 lo).2 l2 xLen; rw [hw1r] at happ2; dsimp only at happ2
        cases hx : xLen.cmp (w1.sub lo) with
        | gt => exact absurd hx hle_rem
        | lt => rw [hx] at happ2; rw [happ2]
        | eq =>
          rw [hx] at happ2; rw [happ2]
          have hge := (segsOptWidth_splitSegsByX _ xLen (w1.sub lo) hw1r).2.2 (by rw [hx]; intro c; cases c)
          rw [hge]
  | gt =>
    cases xLo with
    | none =>
      simp only [optAddRight] at hEnd
      have hcat : sliceSegsX (l1 ++ l2) none xLen = l1 ++ cutPrefixByX l2 (xLen.sub w1) := by
        unfold sliceSegsX cutPrefixByX
        cases hw2 : segsOptWidth l2 with
        | none =>
          rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil, hw1]; dsimp only; rw [hEnd]
        | some w2 =>
          rw [segsOptWidth_append, hw1, hw2]; simp only [optAddPos]
          rw [← DyadPos.cmp_sub_iff hEnd]
          cases hc2 : (xLen.sub w1).cmp w2 with
          | gt =>
            dsimp only; rw [List.append_assoc, ← DyadPos.sub_sub_eq_sub_add hEnd hc2]
          | lt | eq =>
            dsimp only
            have happ := splitSegsByX_append l1 l2 xLen; rw [hw1] at happ; dsimp only at happ; rw [hEnd] at happ; rw [happ]
      exact hcat
    | some lo =>
      simp only [optAddRight] at hEnd
      have happ := splitSegsByX_append l1 l2 lo; rw [hw1] at happ; dsimp only at happ
      dsimp only
      cases hlo : lo.cmp w1 with
      | gt => rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
      | eq => rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
      | lt =>
        rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
        have hw1r := (segsOptWidth_splitSegsByX l1 lo w1 hw1).2.1 hlo
        have hgt_rem : xLen.cmp (w1.sub lo) = .gt := by
          have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
          rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
        have hsub_eq : xLen.sub (w1.sub lo) = (lo.add xLen).sub w1 := DyadPos.sub_sub_right hlo hgt_rem
        rw [cutPrefixByX_full hw1r, ← hsub_eq]
        unfold cutPrefixByX
        cases hw2 : segsOptWidth l2 with
        | none =>
          rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil, hw1r]; dsimp only; rw [hgt_rem]
        | some w2 =>
          rw [segsOptWidth_append, hw1r, hw2]; simp only [optAddPos]
          rw [← DyadPos.cmp_sub_iff hgt_rem]
          cases hc2 : (xLen.sub (w1.sub lo)).cmp w2 with
          | gt => dsimp only; rw [List.append_assoc, ← DyadPos.sub_sub_eq_sub_add hgt_rem hc2]
          | lt | eq =>
            dsimp only
            have happ2 := splitSegsByX_append (splitSegsByX l1 lo).2 l2 xLen
            rw [hw1r] at happ2; dsimp only at happ2; rw [hgt_rem] at happ2; rw [happ2]

-- =============================================================================
-- Breakpoint Counting (`countSlopeChanges`) & Constant-Slope Lemmas
-- =============================================================================

def countSlopeChangesAux (prev : Int) : List Seg → Nat
  | [] => 0
  | s :: rest => (if s.logSlope = prev then 0 else 1) + countSlopeChangesAux s.logSlope rest

def countSlopeChanges : List Seg → Nat
  | [] => 0
  | s :: rest => countSlopeChangesAux s.logSlope rest

theorem countSlopeChangesAux_zero_iff (prev : Int) (l : List Seg) :
    countSlopeChangesAux prev l = 0 ↔ ∀ s ∈ l, s.logSlope = prev := by
  induction l generalizing prev with
  | nil => simp [countSlopeChangesAux]
  | cons a as ih =>
    unfold countSlopeChangesAux
    constructor
    · intro h s hs
      have ha : a.logSlope = prev := by by_cases he : a.logSlope = prev; exact he; simp [he] at h
      have hrest : countSlopeChangesAux a.logSlope as = 0 := by simp [ha] at h; rw [ha]; exact h
      cases hs with
      | head => exact ha
      | tail _ hm => rw [← ha]; exact (ih a.logSlope).mp hrest s hm
    · intro hall
      have ha : a.logSlope = prev := hall a (List.Mem.head _)
      simp only [ha, ↓reduceIte, Nat.zero_add]
      exact (ih prev).mpr (fun s hm => hall s (List.Mem.tail _ hm))

theorem countSlopeChanges_zero_iff (l : List Seg) :
    countSlopeChanges l = 0 ↔ ∀ s ∈ l, s.logSlope = headSlope l := by
  cases l with
  | nil => simp [countSlopeChanges]
  | cons a as =>
    simp only [countSlopeChanges, headSlope, countSlopeChangesAux_zero_iff]
    constructor
    · intro h s hs; cases hs with | head => rfl | tail _ hm => exact h s hm
    · intro h s hm; exact h s (List.Mem.tail _ hm)

theorem countSlopeChanges_of_all_eq {l : List Seg} {sl : Int} (h : ∀ s ∈ l, s.logSlope = sl) :
    countSlopeChanges l = 0 := by
  rw [countSlopeChanges_zero_iff]
  cases l with
  | nil => intro _ hm; cases hm
  | cons a as =>
    have ha := h a (List.Mem.head _)
    intro s hs; simp only [headSlope]; rw [ha]; exact h s hs

theorem countSlopeChanges_pos_of_two_diff {l : List Seg} {s1 s2 : Seg}
    (h1 : s1 ∈ l) (h2 : s2 ∈ l) (hne : s1.logSlope ≠ s2.logSlope) :
    1 ≤ countSlopeChanges l := by
  by_cases hz : countSlopeChanges l = 0
  · exfalso
    have hall := (countSlopeChanges_zero_iff l).mp hz
    exact hne ((hall s1 h1).trans (hall s2 h2).symm)
  · omega

theorem countSlopeChangesAux_append (prev : Int) (l1 l2 : List Seg) :
    countSlopeChangesAux prev l1 + countSlopeChanges l2 ≤ countSlopeChangesAux prev (l1 ++ l2) := by
  induction l1 generalizing prev with
  | nil =>
    simp only [List.nil_append, countSlopeChangesAux, Nat.zero_add]
    cases l2 with
    | nil => simp [countSlopeChanges, countSlopeChangesAux]
    | cons a as => simp only [countSlopeChanges, countSlopeChangesAux]; omega
  | cons a as ih =>
    simp only [List.cons_append, countSlopeChangesAux]
    have h := ih a.logSlope; omega

theorem countSlopeChanges_append (l1 l2 : List Seg) :
    countSlopeChanges l1 + countSlopeChanges l2 ≤ countSlopeChanges (l1 ++ l2) := by
  cases l1 with
  | nil => simp [countSlopeChanges]
  | cons a as =>
    simp only [List.cons_append, countSlopeChanges]
    exact countSlopeChangesAux_append a.logSlope as l2

theorem countSlopeChanges_shiftSegs (da db : Int) (l : List Seg) :
    countSlopeChanges (shiftSegs da db l) = countSlopeChanges l := by
  have haux : ∀ prev xs, countSlopeChangesAux (prev + db) (shiftSegs da db xs) = countSlopeChangesAux prev xs := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl
    | cons a as ih =>
      simp only [shiftSegs, List.map_cons, countSlopeChangesAux] at ih ⊢
      have heq : (a.logSlope + db = prev + db) ↔ (a.logSlope = prev) := by omega
      by_cases h : a.logSlope = prev
      · have h' : a.logSlope + db = prev + db := heq.mpr h
        simp only [h, ↓reduceIte, ih]
      · have h' : ¬ (a.logSlope + db = prev + db) := fun k => h (heq.mp k)
        simp only [h, h', ↓reduceIte, ih]
  cases l with
  | nil => rfl
  | cons a as => simp only [shiftSegs, List.map_cons, countSlopeChanges]; exact haux a.logSlope as

theorem splitSegsByX_fst_head_slope (s : Seg) (rest : List Seg) (xCut : DyadPos) :
    ∃ a as, (splitSegsByX (s :: rest) xCut).1 = a :: as ∧ a.logSlope = s.logSlope := by
  unfold splitSegsByX
  cases xCut.cmp s.dx with
  | lt => exact ⟨⟨xCut, s.logSlope⟩, [], rfl, rfl⟩
  | eq => exact ⟨s, [], rfl, rfl⟩
  | gt => exact ⟨s, (splitSegsByX rest (xCut.sub s.dx)).1, rfl, rfl⟩

theorem countSlopeChanges_splitSegsByX_le (l : List Seg) :
    ∀ xCut : DyadPos,
      countSlopeChanges (splitSegsByX l xCut).1 + countSlopeChanges (splitSegsByX l xCut).2 ≤
      countSlopeChanges l := by
  induction l with
  | nil => intro _; simp [splitSegsByX, countSlopeChanges]
  | cons s rest ih =>
    intro xCut; unfold splitSegsByX
    cases xCut.cmp s.dx with
    | lt => simp [countSlopeChanges, countSlopeChangesAux]
    | eq =>
      simp only [countSlopeChanges, countSlopeChangesAux, Nat.zero_add]
      cases rest with
      | nil => simp
      | cons t ts => simp only [countSlopeChangesAux]; omega
    | gt =>
      dsimp only
      have hrec := ih (xCut.sub s.dx)
      cases rest with
      | nil => simp [splitSegsByX, countSlopeChanges, countSlopeChangesAux]
      | cons t ts =>
        rcases splitSegsByX_fst_head_slope t ts (xCut.sub s.dx) with ⟨a, as, hEq, hsl⟩
        rw [hEq] at hrec ⊢
        simp only [countSlopeChanges, countSlopeChangesAux, hsl] at hrec ⊢
        omega

theorem countSlopeChanges_sliceSegsX_add_le (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    countSlopeChanges (sliceSegsX l xLo h1) + countSlopeChanges (sliceSegsX l (optAddPos xLo (some h1)) h2) ≤
    countSlopeChanges (sliceSegsX l xLo (h1.add h2)) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have hle := countSlopeChanges_splitSegsByX_le (sliceSegsX l xLo (h1.add h2)) h1
  rw [hsp] at hle; exact hle

theorem evalPtAux_of_all_slope (l : List Seg) (sl : Int) :
    ∀ (w u : DyadPos), segsOptWidth l = some w → (∀ s ∈ l, s.logSlope = sl) → u.cmp w ≠ .gt →
      evalPtAux l u none = u.scale sl := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w u hw hall hle
    have hs : s.logSlope = sl := hall s (List.Mem.head _)
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [evalPtAux_head_le s [] u hle, hs]
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      cases hc : u.cmp s.dx with
      | lt | eq => rw [evalPtAux_head_le s rest u (by rw [hc]; intro c; cases c), hs]
      | gt =>
        have hsum : s.dx.add (u.sub s.dx) = u := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        have hle_r : (u.sub s.dx).cmp wr ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hle
        conv => lhs; rw [← hsum]
        rw [evalPtAux_head_gt, hs, ih wr (u.sub s.dx) hwr (fun t ht => hall t (List.Mem.tail _ ht)) hle_r,
            ← DyadPos.scale_add, hsum]

-- =============================================================================
-- Compressed `SlopeTag` Table & `queryConstSlopeGlobal` (ZERO Unrolling of `G1`!)
-- =============================================================================

inductive SlopeTag where
  | empty
  | uniform (s : Int)
  | mixed
  deriving DecidableEq, Repr

def combineTag : SlopeTag → SlopeTag → SlopeTag
  | .empty, t => t
  | t, .empty => t
  | .uniform s1, .uniform s2 => if s1 = s2 then .uniform s1 else .mixed
  | _, _ => .mixed

def computeRuleTag (tags : List SlopeTag) : SegRule → SlopeTag
  | .empty => .empty
  | .single s => .uniform s.logSlope
  | .geomRun _ _ s0 b len =>
    if len = 0 then .empty else if len = 1 ∨ b = 0 then .uniform s0 else .mixed
  | .shift c _ db =>
    match tags[c]? with
    | some .empty => .empty
    | some (.uniform s) => .uniform (s + db)
    | _ => .mixed
  | .repeat c reps =>
    if reps = 0 then .empty
    else match tags[c]? with | some t => t | none => .empty
  | .affineRepeat c _ b reps =>
    if reps = 0 then .empty
    else match tags[c]? with
      | some .empty => .empty
      | some (.uniform s) => if reps = 1 ∨ b = 0 then .uniform s else .mixed
      | _ => .mixed
  | .cat l r => combineTag (tags[l]?.getD .empty) (tags[r]?.getD .empty)

def buildTagsAux : List SegRule → List SlopeTag → List SlopeTag
  | [], acc => acc
  | r :: rs, acc => buildTagsAux rs (acc ++ [computeRuleTag acc r])

def buildTags (rules : List SegRule) : List SlopeTag := buildTagsAux rules []

def SlopeTagSpec (t : SlopeTag) (l : List Seg) : Prop :=
  match t with
  | .empty => l = []
  | .uniform s => l ≠ [] ∧ ∀ seg ∈ l, seg.logSlope = s
  | .mixed => 1 ≤ countSlopeChanges l

theorem buildTagsAux_length (rs : List SegRule) (acc : List SlopeTag) :
    (buildTagsAux rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [buildTagsAux]
  | cons r rs ih => simp [buildTagsAux, ih]; omega

theorem expandAffineRepeatAux_nil (a b : Int) (j n : Nat) :
    expandAffineRepeatAux [] a b j n = [] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [expandAffineRepeatAux, shiftSegs, ih]

theorem expandAffineRepeatAux_ne_nil {base : List Seg} (hne : base ≠ []) (a b : Int) (j : Nat) {n : Nat} (hn : 1 ≤ n) :
    expandAffineRepeatAux base a b j n ≠ [] := by
  cases n with
  | zero => omega
  | succ m =>
    unfold expandAffineRepeatAux; intro h
    have h1 := List.append_eq_nil_iff.mp h
    cases base with
    | nil => exact hne rfl
    | cons _ _ => simp [shiftSegs] at h1

theorem mem_shiftSegs_iff {da db : Int} {l : List Seg} {s : Seg} :
    s ∈ shiftSegs da db l ↔ ∃ t ∈ l, s = ⟨t.dx.scale da, t.logSlope + db⟩ := by
  unfold shiftSegs; rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

theorem all_slope_expandAffineRepeatAux_zero {base : List Seg} {s0 : Int}
    (hall : ∀ seg ∈ base, seg.logSlope = s0) (a : Int) (j n : Nat) :
    ∀ seg ∈ expandAffineRepeatAux base a 0 j n, seg.logSlope = s0 := by
  induction n generalizing j with
  | zero => intro _ hm; cases hm
  | succ n ih =>
    intro seg hm; unfold expandAffineRepeatAux at hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases mem_shiftSegs_iff.mp h1 with ⟨t, ht, rfl⟩
      simp only [Int.mul_zero, Int.add_zero]; exact hall t ht
    · exact ih (j + 1) seg h2

theorem countSlopeChanges_expandAffineRepeatAux_ge {base : List Seg} (a b : Int) (j : Nat) {n : Nat} (hn : 1 ≤ n) :
    countSlopeChanges base ≤ countSlopeChanges (expandAffineRepeatAux base a b j n) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold expandAffineRepeatAux
    have h := countSlopeChanges_append (shiftSegs ((j : Int) * a) ((j : Int) * b) base) (expandAffineRepeatAux base a b (j + 1) m)
    rw [countSlopeChanges_shiftSegs] at h; omega

theorem countSlopeChanges_expandAffineRepeatAux_mixed {base : List Seg} {s0 : Int}
    (hne : base ≠ []) (hall : ∀ seg ∈ base, seg.logSlope = s0) (a b : Int) (hb : b ≠ 0) (j : Nat) {n : Nat} (hn : 2 ≤ n) :
    1 ≤ countSlopeChanges (expandAffineRepeatAux base a b j n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      cases base with
      | nil => exact absurd rfl hne
      | cons t ts =>
        have ht : t.logSlope = s0 := hall t (List.Mem.head _)
        let seg1 : Seg := ⟨t.dx.scale ((j : Int) * a), t.logSlope + (j : Int) * b⟩
        let seg2 : Seg := ⟨t.dx.scale (((j + 1 : Nat) : Int) * a), t.logSlope + ((j + 1 : Nat) : Int) * b⟩
        have hmem1 : seg1 ∈ expandAffineRepeatAux (t :: ts) a b j (k + 2) := by
          unfold expandAffineRepeatAux; apply List.mem_append_left
          simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
        have hmem2 : seg2 ∈ expandAffineRepeatAux (t :: ts) a b j (k + 2) := by
          unfold expandAffineRepeatAux; apply List.mem_append_right
          unfold expandAffineRepeatAux; apply List.mem_append_left
          simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
        apply countSlopeChanges_pos_of_two_diff hmem1 hmem2
        dsimp only [seg1, seg2]
        have heq : ((j + 1 : Nat) : Int) * b = (j : Int) * b + b := by rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        omega

theorem combineTag_spec {t1 t2 : SlopeTag} {l1 l2 : List Seg}
    (h1 : SlopeTagSpec t1 l1) (h2 : SlopeTagSpec t2 l2) :
    SlopeTagSpec (combineTag t1 t2) (l1 ++ l2) := by
  cases t1 with
  | empty => simp only [SlopeTagSpec] at h1; subst h1; simpa [combineTag] using h2
  | uniform s1 =>
    cases t2 with
    | empty => simp only [SlopeTagSpec] at h2; subst h2; simpa [combineTag] using h1
    | uniform s2 =>
      simp only [SlopeTagSpec] at h1 h2
      unfold combineTag
      by_cases he : s1 = s2
      · subst he; simp only [↓reduceIte, SlopeTagSpec]
        refine ⟨fun h => h1.1 (List.append_eq_nil_iff.mp h).1, fun seg hm => ?_⟩
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact h1.2 seg hm1
        · exact h2.2 seg hm2
      · simp only [he, ↓reduceIte, SlopeTagSpec]
        cases l1 with
        | nil => exact absurd rfl h1.1
        | cons a as =>
          cases l2 with
          | nil => exact absurd rfl h2.1
          | cons b bs =>
            apply countSlopeChanges_pos_of_two_diff (s1 := a) (s2 := b)
              (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
            rw [h1.2 a (List.Mem.head _), h2.2 b (List.Mem.head _)]; exact he
    | mixed =>
      simp only [combineTag, SlopeTagSpec] at h2 ⊢
      have := countSlopeChanges_append l1 l2; omega
  | mixed =>
    cases t2 <;> (simp only [combineTag, SlopeTagSpec] at h1 ⊢; have := countSlopeChanges_append l1 l2; omega)

theorem buildTags_sound (rules : List SegRule) (hwf : SegRulesWF rules) :
    (buildTags rules).length = rules.length ∧
    ∀ i < rules.length, ∃ t, (buildTags rules)[i]? = some t ∧ SlopeTagSpec t (expandRule rules i) := by
  have hgen : ∀ (rs pref : List SegRule) (acc : List SlopeTag),
      pref ++ rs = rules → acc.length = pref.length →
      (∀ i < pref.length, ∃ t, acc[i]? = some t ∧ SlopeTagSpec t (expandRule rules i)) →
      ∀ i < rules.length, ∃ t, (buildTagsAux rs acc)[i]? = some t ∧ SlopeTagSpec t (expandRule rules i) := by
    intro rs; induction rs with
    | nil =>
      intro pref acc heq _ hacc i hi; simp only [List.append_nil] at heq; subst heq; exact hacc i hi
    | cons r rs ih =>
      intro pref acc heq hlen hacc
      have hidx_lt : pref.length < rules.length := by rw [← heq]; simp
      have hget_r : rules[pref.length]'hidx_lt = r := by
        have : (pref ++ r :: rs)[pref.length]'(by simp) = r := by simp
        simpa [heq] using this
      have hwf_r : r.wf pref.length := by rw [← hget_r]; exact hwf pref.length hidx_lt
      have htag_r : SlopeTagSpec (computeRuleTag acc r) (expandRule rules pref.length) := by
        rw [expandRule_eq_of_wf hwf hidx_lt, hget_r]
        cases r with
        | empty => rfl
        | single s =>
          simp only [computeRuleTag, SlopeTagSpec, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
          intro seg hm; cases hm with | head => rfl | tail _ h => cases h
        | geomRun dx0 a s0 b len =>
          dsimp only [computeRuleTag]; rw [expandGeomRunAux_eq_affineRepeat]
          by_cases h0 : len = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            by_cases h1 : len = 1 ∨ b = 0
            · simp only [h1, ↓reduceIte, SlopeTagSpec]
              refine ⟨expandAffineRepeatAux_ne_nil (by simp) a b 0 (by omega), fun seg hm => ?_⟩
              rcases h1 with rfl | rfl
              · simp only [expandAffineRepeatAux, shiftSegs, List.map_cons, List.map_nil, List.append_nil,
                           Int.natCast_zero, Int.zero_mul, Int.add_zero] at hm
                cases hm with | head => rfl | tail _ h => cases h
              · exact all_slope_expandAffineRepeatAux_zero (fun u hu => by cases hu with | head => rfl | tail _ h => cases h) a 0 len seg hm
            · simp only [h1, ↓reduceIte, SlopeTagSpec]
              have hge2 : 2 ≤ len := by omega
              have hne0 : b ≠ 0 := fun hb => h1 (Or.inr hb)
              exact countSlopeChanges_expandAffineRepeatAux_mixed (by simp)
                (fun u hu => by cases hu with | head => rfl | tail _ h => cases h) a b hne0 0 hge2
        | shift c da db =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
          cases tc with
          | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc]; rfl
          | uniform s =>
            simp only [SlopeTagSpec] at hsc ⊢
            refine ⟨fun h => hsc.1 (by cases he : expandRule rules c with | nil => rfl | cons _ _ => rw [he] at h; simp [shiftSegs] at h), ?_⟩
            intro seg hm; rcases mem_shiftSegs_iff.mp hm with ⟨t, ht, rfl⟩; simp [hsc.2 t ht]
          | mixed => simp only [SlopeTagSpec] at hsc ⊢; rw [countSlopeChanges_shiftSegs]; exact hsc
        | «repeat» c reps =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          by_cases h0 : reps = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
            cases tc with
            | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc, expandAffineRepeatAux_nil]
            | uniform s =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact ⟨expandAffineRepeatAux_ne_nil hsc.1 0 0 0 (by omega),
                     all_slope_expandAffineRepeatAux_zero hsc.2 0 0 reps⟩
            | mixed =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact Nat.le_trans hsc (countSlopeChanges_expandAffineRepeatAux_ge 0 0 0 (by omega))
        | affineRepeat c a b reps =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          by_cases h0 : reps = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
            cases tc with
            | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc, expandAffineRepeatAux_nil]
            | uniform s =>
              simp only [SlopeTagSpec] at hsc ⊢
              by_cases h1 : reps = 1 ∨ b = 0
              · simp only [h1, ↓reduceIte]
                refine ⟨expandAffineRepeatAux_ne_nil hsc.1 a b 0 (by omega), fun seg hm => ?_⟩
                rcases h1 with rfl | rfl
                · simp only [expandAffineRepeatAux, Int.natCast_zero, Int.zero_mul, shiftSegs_zero, List.append_nil] at hm
                  exact hsc.2 seg hm
                · exact all_slope_expandAffineRepeatAux_zero hsc.2 a 0 reps seg hm
              · simp only [h1, ↓reduceIte]
                have hge2 : 2 ≤ reps := by omega
                have hne0 : b ≠ 0 := fun hb => h1 (Or.inr hb)
                exact countSlopeChanges_expandAffineRepeatAux_mixed hsc.1 hsc.2 a b hne0 0 hge2
            | mixed =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact Nat.le_trans hsc (countSlopeChanges_expandAffineRepeatAux_ge a b 0 (by omega))
        | cat l r' =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          obtain ⟨tl, hgl, hsl⟩ := hacc l hwf_r.1
          obtain ⟨tr, hgr, hsr⟩ := hacc r' hwf_r.2
          rw [hgl, hgr]; exact combineTag_spec hsl hsr
      unfold buildTagsAux
      apply ih (pref ++ [r]) (acc ++ [computeRuleTag acc r]) (by simp [List.append_assoc, heq]) (by simp [hlen])
      intro i hi
      by_cases hlt : i < pref.length
      · rw [List.getElem?_append_left (by omega)]; exact hacc i hlt
      · have heqi : i = pref.length := by simp at hi; omega
        subst heqi; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        exact ⟨computeRuleTag acc r, by simp, htag_r⟩
  refine ⟨by unfold buildTags; rw [buildTagsAux_length]; simp, fun i hi => ?_⟩
  exact hgen rules [] [] rfl rfl (fun _ h => by simp at h) i hi

-- Helper: `splitSegsByX` and `sliceSegsX` preserve uniform slope!
theorem all_slope_splitSegsByX {l : List Seg} {sl : Int} (hall : ∀ s ∈ l, s.logSlope = sl) (xCut : DyadPos) :
    (∀ s ∈ (splitSegsByX l xCut).1, s.logSlope = sl) ∧ (∀ s ∈ (splitSegsByX l xCut).2, s.logSlope = sl) := by
  induction l generalizing xCut with
  | nil => simp [splitSegsByX]
  | cons a rest ih =>
    have ha := hall a (List.Mem.head _)
    have hrest : ∀ s ∈ rest, s.logSlope = sl := fun s hs => hall s (List.Mem.tail _ hs)
    unfold splitSegsByX
    cases xCut.cmp a.dx with
    | lt =>
      constructor
      · intro s hs; cases hs with | head => exact ha | tail _ h => cases h
      · intro s hs; cases hs with | head => exact ha | tail _ h => exact hrest s h
    | eq =>
      constructor
      · intro s hs; cases hs with | head => exact ha | tail _ h => cases h
      · exact hrest
    | gt =>
      have hrec := ih hrest (xCut.sub a.dx)
      exact ⟨fun s hs => by cases hs with | head => exact ha | tail _ h => exact hrec.1 s h, hrec.2⟩

theorem all_slope_sliceSegsX_of_le {l : List Seg} {w : DyadPos} {sl : Int}
    (hw : segsOptWidth l = some w) (hall : ∀ s ∈ l, s.logSlope = sl)
    (xLo : Option DyadPos) (xLen : DyadPos) (hle : (optAddRight xLo xLen).cmp w ≠ .gt) :
    ∀ s ∈ sliceSegsX l xLo xLen, s.logSlope = sl := by
  cases xLo with
  | none =>
    simp only [sliceSegsX, optAddRight] at hle ⊢
    rw [cutPrefixByX_of_le hw hle]; exact (all_slope_splitSegsByX hall xLen).1
  | some lo =>
    simp only [sliceSegsX, optAddRight] at hle ⊢
    have hlt_lo : lo.cmp w = .lt := DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle
    have hw2 := (segsOptWidth_splitSegsByX l lo w hw).2.1 hlt_lo
    have hle_rem : xLen.cmp (w.sub lo) ≠ .gt := by
      have hs : lo.add (w.sub lo) = w := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hle
    rw [cutPrefixByX_of_le hw2 hle_rem]
    exact (all_slope_splitSegsByX (all_slope_splitSegsByX hall lo).2 xLen).1

-- Unified `sliceSegsX` decomposition for `expandAffineRepeatAux` (powers `.geomRun`, `.repeat`, AND `.affineRepeat`!):
theorem sliceSegsX_expandAffineRepeatAux_decomp (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot)
    (xLo : Option DyadPos) (xLen : DyadPos) (hle : (optAddRight xLo xLen).cmp wTot ≠ .gt) :
    let xEnd := optAddRight xLo xLen
    let res := findGeomCopy wc wc a 0 reps xEnd none
    let kEnd := res.1
    let xRemEnd := res.2.1
    kEnd < reps ∧
    xRemEnd.cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt ∧
    (xLen.cmp xRemEnd = .lt →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) (some (xRemEnd.sub xLen)) xLen) ∧
    (xLen.cmp xRemEnd = .eq →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xLen) ∧
    (xLen.cmp xRemEnd = .gt →
      1 ≤ kEnd ∧
      let kPrev := kEnd - 1
      let wPrev := wc.scale ((kPrev : Int) * a)
      let xBefore := xLen.sub xRemEnd
      (xBefore.cmp wPrev = .lt →
        sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) (some (wPrev.sub xBefore)) xBefore ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) ∧
      (xBefore.cmp wPrev = .eq →
        sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) none wPrev ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) ∧
      (xBefore.cmp wPrev = .gt →
        (splitSegsByX (sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen) (xBefore.sub wPrev)).2 =
        shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd)) := by
  let xEnd := optAddRight xLo xLen
  have hfind := liftCopyAux_sound wc wc a 0 reps (log2Nat reps + 1) 0 xEnd none (by omega)
    (fun d hd => by
      have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
      rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, hwtot] at hd
      injection hd with hd'; subst hd'; exact hle)
  have hinv := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 xEnd none
  dsimp only [findGeomCopy] at hfind hinv ⊢
  generalize hres : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 xEnd none = res at hfind hinv ⊢
  rcases res with ⟨kEnd, xRemEnd, yAcc'⟩; dsimp only at hfind hinv ⊢
  have hk_lt : kEnd < reps := hfind.1
  have hrem_le : xRemEnd.cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt := hfind.2.1
  have hL_split : expandAffineRepeatAux base a b 0 reps =
      expandAffineRepeatAux base a b 0 kEnd ++
      (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++
       expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) := by
    conv => lhs; rw [show reps = kEnd + (1 + (reps - kEnd - 1)) by omega,
                     expandAffineRepeatAux_split, expandAffineRepeatAux_split]
    simp [expandAffineRepeatAux]
  -- Helper: `sliceSegsX` on `L_pref ++ (copy_kEnd ++ L_suf)` when `xEnd = W_pref + xRemEnd`:
  have hwkEnd : segsOptWidth (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) = some (wc.scale ((kEnd : Int) * a)) := by
    rw [segsOptWidth_shiftSegs, hwc]; rfl
  -- First strip the trailing `L_suf` using `sliceSegsX_append_cases`:
  have hstrip_suf : ∀ (uLo : Option DyadPos) (uLen : DyadPos),
      (optAddRight uLo uLen).cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt →
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++ expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) uLo uLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) uLo uLen := by
    intro uLo uLen hule
    have ha := sliceSegsX_append_cases (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base)
      (expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) (wc.scale ((kEnd : Int) * a)) hwkEnd uLo uLen
    cases hc : (optAddRight uLo uLen).cmp (wc.scale ((kEnd : Int) * a)) with
    | gt => exact absurd hc hule
    | lt | eq => rw [hc] at ha; exact ha
  refine ⟨hk_lt, hrem_le, ?_, ?_, ?_⟩
  · -- Case 1: `xLen < xRemEnd`
    intro hlt
    rw [hL_split]
    cases hk0 : kEnd with
    | zero =>
      subst hk0
      simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      simp only [expandAffineRepeatAux, List.nil_append]
      have hlo_eq : xLo = some (xRemEnd.sub xLen) := by
        cases xLo with
        | none =>
          simp only [xEnd, optAddRight] at hinv; rw [hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
        | some lo =>
          simp only [xEnd, optAddRight] at hinv
          congr 1; rw [hinv, DyadPos.add_comm lo xLen, DyadPos.add_sub_left]
      rw [hlo_eq]; apply hstrip_suf
      simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)]; exact hrem_le
    | succ m =>
      subst hk0
      obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPref := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
        simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
      have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
      have hlo_some : ∃ lo, xLo = some lo ∧ lo = wPref.add (xRemEnd.sub xLen) := by
        cases xLo with
        | none =>
          exfalso; simp only [xEnd, optAddRight] at hinv
          have hlt1 : xRemEnd.cmp xLen = .lt := by
            rw [← hinv, DyadPos.add_comm]; exact DyadPos.cmp_lt_add_right xRemEnd wPref
          rw [DyadPos.cmp_flip_lt_gt hlt] at hlt1; cases hlt1
        | some lo =>
          refine ⟨lo, rfl, ?_⟩
          simp only [xEnd, optAddRight] at hinv
          have hsub : xRemEnd = (xRemEnd.sub xLen).add xLen := (DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)).symm
          rw [hsub, ← DyadPos.add_assoc] at hinv
          rw [DyadPos.add_comm lo xLen, DyadPos.add_comm (wPref.add (xRemEnd.sub xLen)) xLen] at hinv
          exact (DyadPos.add_left_cancel hinv).symm
      rcases hlo_some with ⟨lo, rfl, hlo_eq⟩
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base ++ expandAffineRepeatAux base a b (m + 1 + 1) (reps - (m + 1) - 1))
        wPref hwp_eq (some lo) xLen
      have hgt_lo : lo.cmp wPref = .gt := by rw [hlo_eq]; exact DyadPos.cmp_gt_add_left wPref _
      have hsub_lo : lo.sub wPref = xRemEnd.sub xLen := by rw [hlo_eq]; exact DyadPos.add_sub_left wPref _
      simp only [optAddRight] at ha
      have hEnd' : (lo.add xLen).cmp wPref = .gt := hEnd_gt
      rw [hEnd', hgt_lo, hsub_lo] at ha; rw [ha]
      apply hstrip_suf; simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)]; exact hrem_le
  · -- Case 2: `xLen = xRemEnd`
    intro heq
    have hx_eq : xLen = xRemEnd := (DyadPos.cmp_eq_iff _ _).mp heq
    rw [hL_split]
    cases hk0 : kEnd with
    | zero =>
      subst hk0; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      simp only [expandAffineRepeatAux, List.nil_append]
      have hlo_none : xLo = none := by
        cases xLo with
        | none => rfl
        | some lo =>
          exfalso; simp only [xEnd, optAddRight, hx_eq] at hinv
          have hlt := DyadPos.cmp_lt_add_right xRemEnd lo
          rw [DyadPos.add_comm, ← hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
      rw [hlo_none]; apply hstrip_suf; simp only [optAddRight, hx_eq]; exact hrem_le
    | succ m =>
      subst hk0
      obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPref := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
        simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
      have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
      have hlo_some : xLo = some wPref := by
        cases xLo with
        | none =>
          exfalso; simp only [xEnd, optAddRight, hx_eq] at hinv
          have hlt := DyadPos.cmp_lt_add_right xRemEnd wPref
          rw [DyadPos.add_comm xRemEnd wPref, hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
        | some lo =>
          simp only [xEnd, optAddRight, hx_eq] at hinv
          rw [DyadPos.add_comm lo xRemEnd, DyadPos.add_comm wPref xRemEnd] at hinv
          rw [DyadPos.add_left_cancel hinv]
      rw [hlo_some]
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base ++ expandAffineRepeatAux base a b (m + 1 + 1) (reps - (m + 1) - 1))
        wPref hwp_eq (some wPref) xLen
      have hEnd' : (optAddRight (some wPref) xLen).cmp wPref = .gt := by
        simp only [optAddRight]; exact DyadPos.cmp_gt_add_left wPref xLen
      rw [hEnd'] at ha; dsimp only at ha; rw [DyadPos.cmp_self_eq] at ha; rw [ha]
      apply hstrip_suf; simp only [optAddRight, hx_eq]; exact hrem_le
  · -- Case 3: `xLen > xRemEnd`
    intro hgt
    have hk_pos : 1 ≤ kEnd := by
      cases hk0 : kEnd with
      | succ _ => omega
      | zero =>
        exfalso; subst hk0; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
        cases xLo with
        | none => simp only [xEnd, optAddRight] at hinv; rw [hinv, DyadPos.cmp_self_eq] at hgt; cases hgt
        | some lo =>
          simp only [xEnd, optAddRight] at hinv
          have hlt := DyadPos.cmp_lt_add_right xLen lo
          rw [DyadPos.add_comm xLen lo, ← hinv, hgt] at hlt; cases hlt
    refine ⟨hk_pos, ?_⟩
    let kPrev := kEnd - 1
    let wPrev := wc.scale ((kPrev : Int) * a)
    let xBefore := xLen.sub xRemEnd
    obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a hk_pos
    rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
    have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 kEnd) = some wPref := by
      rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
      simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
    have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
    have hsub_end : xEnd.sub wPref = xRemEnd := by rw [← hinv]; exact DyadPos.add_sub_left wPref xRemEnd
    -- First split `expandAffineRepeatAux base a b 0 reps` at `wPref`!
    have hlo_lt_pref : match xLo with
        | none => xLen = wPref.add xRemEnd ∧ xBefore = wPref
        | some lo => lo.cmp wPref = .lt ∧ wPref.sub lo = xBefore := by
      cases xLo with
      | none =>
        simp only [xEnd, optAddRight] at hinv
        refine ⟨hinv.symm, ?_⟩
        dsimp only [xBefore]; rw [← hinv, DyadPos.add_comm, DyadPos.add_sub_left]
      | some lo =>
        simp only [xEnd, optAddRight] at hinv
        have hxsum : xBefore.add xRemEnd = xLen := DyadPos.sub_add_cancel hgt
        have hlo_add : lo.add xBefore = wPref := by
          apply DyadPos.add_left_cancel (a := xRemEnd)
          rw [DyadPos.add_comm xRemEnd (lo.add xBefore), DyadPos.add_assoc, hxsum, DyadPos.add_comm xRemEnd wPref, hinv]
        refine ⟨by rw [← hlo_add]; exact DyadPos.cmp_lt_add_right lo xBefore,
                by rw [← hlo_add]; exact DyadPos.add_sub_left lo xBefore⟩
    have hsplit_kEnd : sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd := by
      rw [hL_split]
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 kEnd)
        (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++ expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1))
        wPref hwp_eq xLo xLen
      rw [hEnd_gt] at ha; dsimp only at ha
      cases xLo with
      | none =>
        dsimp only [xEnd, optAddRight] at ha hlo_lt_pref hsub_end
        rw [ha, hsub_end, hstrip_suf none xRemEnd hrem_le, hlo_lt_pref.2, sliceSegsX_full hwp_eq]
      | some lo =>
        dsimp only [xEnd, optAddRight] at ha hlo_lt_pref hsub_end
        rw [hlo_lt_pref.1] at ha; dsimp only at ha
        rw [ha, hlo_lt_pref.2, hsub_end, hstrip_suf none xRemEnd hrem_le]
    -- Also rewrite `expandAffineRepeatAux base a b 0 kEnd = expandAffineRepeatAux base a b 0 kPrev ++ copy_kPrev`!
    have hpref_split : expandAffineRepeatAux base a b 0 kEnd =
        expandAffineRepeatAux base a b 0 kPrev ++ shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base := by
      conv => lhs; rw [show kEnd = kPrev + 1 by omega, expandAffineRepeatAux_split]
      simp [expandAffineRepeatAux]
    have hwkPrev : segsOptWidth (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) = some wPrev := by
      rw [segsOptWidth_shiftSegs, hwc]; rfl
    -- Now compare `xBefore` vs `wPrev`!
    have hpref_end : optAddRight xLo xBefore = wPref := by
      cases xLo with
      | none => exact hlo_lt_pref.2
      | some lo =>
        simp only [optAddRight]; rw [← hlo_lt_pref.2, DyadPos.add_comm]
        exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo_lt_pref.1)
    have hpref_cases :
        (xBefore.cmp wPrev = .lt →
          sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore =
          sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) (some (wPrev.sub xBefore)) xBefore) ∧
        (xBefore.cmp wPrev = .eq →
          sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore =
          sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) none wPrev) ∧
        (xBefore.cmp wPrev = .gt →
          (splitSegsByX (sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore) (xBefore.sub wPrev)).2 =
          shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) := by
      rw [hpref_split]
      cases hkp0 : kPrev with
      | zero =>
        simp only [expandAffineRepeatAux, List.nil_append]
        have hw_eq : wPref = wPrev := by
          rw [hpref_split] at hwp_eq; rw [hkp0] at hwp_eq; simp only [expandAffineRepeatAux, List.nil_append] at hwp_eq
          have hwk0 : segsOptWidth (shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) base) = some wPrev := by
            rw [← hkp0]; exact hwkPrev
          rw [hwk0] at hwp_eq; injection hwp_eq with hEq; exact hEq.symm
        refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
        · cases xLo with
          | none => simp only [optAddRight] at hpref_end; rw [hpref_end, hw_eq, DyadPos.cmp_self_eq] at hlt_b; cases hlt_b
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_w : lo = wPrev.sub xBefore := by
              rw [← hw_eq, ← hpref_end, DyadPos.add_comm, DyadPos.add_sub_left]
            rw [hlo_w]
        · have hx_eq := (DyadPos.cmp_eq_iff _ _).mp heq_b
          cases xLo with
          | none => rw [hx_eq]
          | some lo =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right xBefore lo
            rw [DyadPos.add_comm, hpref_end, hw_eq, hx_eq, DyadPos.cmp_self_eq] at hlt; cases hlt
        · exfalso
          cases xLo with
          | none => simp only [optAddRight] at hpref_end; rw [hpref_end, hw_eq, DyadPos.cmp_self_eq] at hgt_b; cases hgt_b
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right xBefore lo
            rw [DyadPos.add_comm xBefore lo, hpref_end, hw_eq, hgt_b] at hlt; cases hlt
      | succ m =>
        obtain ⟨wPP, hwPP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
        have hwPP_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPP := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPP]
          simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
        have hwkM : segsOptWidth (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) = some wPrev := by
          rw [← hkp0]; exact hwkPrev
        have hw_sum : wPP.add wPrev = wPref := by
          rw [hpref_split] at hwp_eq
          have h1 : expandAffineRepeatAux base a b 0 kPrev = expandAffineRepeatAux base a b 0 (m + 1) := by rw [hkp0]
          rw [h1, segsOptWidth_append, hwPP_eq, hwkPrev] at hwp_eq
          simp only [optAddPos, Option.some.injEq] at hwp_eq; exact hwp_eq
        have hEnd_gtPP : (optAddRight xLo xBefore).cmp wPP = .gt := by
          rw [hpref_end, ← hw_sum]; exact DyadPos.cmp_gt_add_left wPP wPrev
        have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
          (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) wPP hwPP_eq xLo xBefore
        rw [hEnd_gtPP] at ha; dsimp only at ha
        refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
        · cases xLo with
          | none =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right wPrev wPP
            rw [DyadPos.add_comm, hw_sum, ← hpref_end, DyadPos.cmp_flip_lt_gt hlt_b] at hlt; cases hlt
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_eq : lo = wPP.add (wPrev.sub xBefore) := by
              apply DyadPos.add_left_cancel (a := xBefore)
              rw [DyadPos.add_comm xBefore lo, hpref_end, ← hw_sum,
                  DyadPos.add_comm xBefore (wPP.add (wPrev.sub xBefore)), DyadPos.add_assoc,
                  DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_b)]
            have hgt_lo : lo.cmp wPP = .gt := by rw [hlo_eq]; exact DyadPos.cmp_gt_add_left wPP _
            dsimp only at ha; rw [hgt_lo] at ha; dsimp only at ha; rw [ha, hlo_eq, DyadPos.add_sub_left]
        · have hx_eq := (DyadPos.cmp_eq_iff _ _).mp heq_b
          cases xLo with
          | none =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right wPrev wPP
            rw [DyadPos.add_comm, hw_sum, ← hpref_end, hx_eq, DyadPos.cmp_self_eq] at hlt; cases hlt
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_eq : lo = wPP := by
              apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev lo, ← hx_eq, hpref_end, hx_eq, DyadPos.add_comm wPrev wPP, hw_sum]
            dsimp only at ha; rw [hlo_eq, DyadPos.cmp_self_eq] at ha; dsimp only at ha; rw [hlo_eq, ha, hx_eq]
        · have hsp_add := splitSegsByX_sliceSegsX_add
            (expandAffineRepeatAux base a b 0 (m + 1) ++ shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base)
            xLo (xBefore.sub wPrev) wPrev
          rw [DyadPos.sub_add_cancel hgt_b] at hsp_add
          rw [hsp_add]; dsimp only
          have hlo2 : optAddPos xLo (some (xBefore.sub wPrev)) = some wPP := by
            cases xLo with
            | none =>
              simp only [optAddPos, optAddRight] at hpref_end ⊢
              congr 1; apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev (xBefore.sub wPrev), DyadPos.sub_add_cancel hgt_b, hpref_end, DyadPos.add_comm, hw_sum]
            | some lo =>
              simp only [optAddPos, optAddRight] at hpref_end ⊢
              congr 1; apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev (lo.add (xBefore.sub wPrev)), DyadPos.add_assoc,
                  DyadPos.sub_add_cancel hgt_b, hpref_end, DyadPos.add_comm, hw_sum]
          rw [hlo2]
          have ha2 := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
            (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) wPP hwPP_eq (some wPP) wPrev
          simp only [optAddRight, DyadPos.cmp_gt_add_left, DyadPos.cmp_self_eq] at ha2
          rw [ha2, sliceSegsX_full hwkM]
    refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
    · rw [hsplit_kEnd]; exact congrArg (· ++ _) (hpref_cases.1 hlt_b)
    · rw [hsplit_kEnd]; exact congrArg (· ++ _) (hpref_cases.2.1 heq_b)
    · rw [hsplit_kEnd]
      have hxb_lt : (xBefore.sub wPrev).cmp xBefore = .lt := by
        have hlt := DyadPos.cmp_lt_add_right (xBefore.sub wPrev) wPrev
        rwa [DyadPos.sub_add_cancel hgt_b] at hlt
      have happ := splitSegsByX_append (sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore)
        (sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) (xBefore.sub wPrev)
      rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ; rw [hxb_lt] at happ
      rw [happ]; dsimp only
      exact congrArg (· ++ _) (hpref_cases.2.2 hgt_b)

def queryConstSlopeRule (rules : List SegRule) (spans : List SegSpan) (tags : List SlopeTag) :
    Nat → Nat → Int → Int → Option DyadPos → DyadPos → Option Int
  | 0, _, _, _, _, _ => none
  | fuel + 1, idx, da, db, xLo, xLen =>
    match tags[idx]? with
    | some (.uniform s) => some (s + db)
    | some .empty | none => none
    | some .mixed =>
      match spans[idx]? with
      | some (some wIdx, _) =>
        if xLo.isNone && xLen == wIdx.scale da then none
        else
          match rules[idx]? with
          | some (.shift c da' db') =>
            queryConstSlopeRule rules spans tags fuel c (da + da') (db + db') xLo xLen
          | some (.geomRun dx0 a s0 b len) =>
            if len = 0 then none
            else
              let xEnd := optAddRight xLo xLen
              let w0 := dx0.scale da
              let (kEnd, xRemEnd, _) := findGeomCopy w0 w0 a 0 len xEnd none
              match xLen.cmp xRemEnd with
              | .gt => none
              | _   => some (s0 + db + (kEnd : Int) * b)
          | some (.repeat c reps) =>
            if reps = 0 then none
            else
              match spans[c]? with
              | some (some wc, _) =>
                let wc' := wc.scale da
                let xEnd := optAddRight xLo xLen
                let (_, xRemEnd, _) := findGeomCopy wc' wc' 0 0 reps xEnd none
                match xLen.cmp xRemEnd with
                | .lt => queryConstSlopeRule rules spans tags fuel c da db (some (xRemEnd.sub xLen)) xLen
                | .eq => queryConstSlopeRule rules spans tags fuel c da db none xLen
                | .gt =>
                  let xBefore := xLen.sub xRemEnd
                  match xBefore.cmp wc' with
                  | .gt => none
                  | .eq =>
                    match queryConstSlopeRule rules spans tags fuel c da db none wc',
                          queryConstSlopeRule rules spans tags fuel c da db none xRemEnd with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
                  | .lt =>
                    match queryConstSlopeRule rules spans tags fuel c da db (some (wc'.sub xBefore)) xBefore,
                          queryConstSlopeRule rules spans tags fuel c da db none xRemEnd with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
              | _ => none
          | some (.affineRepeat c a b reps) =>
            if reps = 0 then none
            else
              match spans[c]? with
              | some (some wc, _) =>
                let wc' := wc.scale da
                let xEnd := optAddRight xLo xLen
                let (kEnd, xRemEnd, _) := findGeomCopy wc' wc' a 0 reps xEnd none
                match xLen.cmp xRemEnd with
                | .lt =>
                  queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b)
                    (some (xRemEnd.sub xLen)) xLen
                | .eq =>
                  queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b)
                    none xLen
                | .gt =>
                  if kEnd = 0 then none
                  else
                    let kPrev := kEnd - 1
                    let wPrev := wc.scale (da + (kPrev : Int) * a)
                    let xBefore := xLen.sub xRemEnd
                    match xBefore.cmp wPrev with
                    | .gt => none
                    | .eq =>
                      match queryConstSlopeRule rules spans tags fuel c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) none wPrev,
                            queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd with
                      | some s1, some s2 => if s1 = s2 then some s1 else none
                      | _, _ => none
                    | .lt =>
                      match queryConstSlopeRule rules spans tags fuel c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (some (wPrev.sub xBefore)) xBefore,
                            queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd with
                      | some s1, some s2 => if s1 = s2 then some s1 else none
                      | _, _ => none
              | _ => none
          | some (.cat l r) =>
            match spans[l]? with
            | some (none, _) => queryConstSlopeRule rules spans tags fuel r da db xLo xLen
            | some (some wl0, _) =>
              let wl' := wl0.scale da
              let xEnd := optAddRight xLo xLen
              match xEnd.cmp wl' with
              | .lt | .eq => queryConstSlopeRule rules spans tags fuel l da db xLo xLen
              | .gt =>
                match xLo with
                | none =>
                  match queryConstSlopeRule rules spans tags fuel l da db none wl',
                        queryConstSlopeRule rules spans tags fuel r da db none (xEnd.sub wl') with
                  | some s1, some s2 => if s1 = s2 then some s1 else none
                  | _, _ => none
                | some lo =>
                  match lo.cmp wl' with
                  | .gt => queryConstSlopeRule rules spans tags fuel r da db (some (lo.sub wl')) xLen
                  | .eq => queryConstSlopeRule rules spans tags fuel r da db none xLen
                  | .lt =>
                    match queryConstSlopeRule rules spans tags fuel l da db (some lo) (wl'.sub lo),
                          queryConstSlopeRule rules spans tags fuel r da db none (xEnd.sub wl') with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
            | none => none
          | _ => none
      | _ => none

def queryConstSlopeGlobal (G : SegSLP) (spans : List SegSpan) (tags : List SlopeTag)
    (xLo : Option DyadPos) (xLen : DyadPos) : Option Int :=
  match spans[G.root]? with
  | some (some w1, _) =>
    let xEnd := optAddRight xLo xLen
    match xEnd.cmp w1 with
    | .lt | .eq => queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 xLo xLen
    | .gt =>
      match xLo with
      | none =>
        match queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 none w1 with
        | some 0 => some 0
        | _ => none
      | some lo =>
        match lo.cmp w1 with
        | .gt | .eq => some 0
        | .lt =>
          match queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) with
          | some 0 => some 0
          | _ => none
  | _ => some 0

theorem merge_query_spec {q1 q2 : Option Int} {s1 s2 : List Seg}
    (hne1 : s1 ≠ []) (hne2 : s2 ≠ [])
    (hq1 : (∀ sl, q1 = some sl → ∀ seg ∈ s1, seg.logSlope = sl) ∧ (q1 = none → 1 ≤ countSlopeChanges s1))
    (hq2 : (∀ sl, q2 = some sl → ∀ seg ∈ s2, seg.logSlope = sl) ∧ (q2 = none → 1 ≤ countSlopeChanges s2)) :
    let q := match q1, q2 with | some a, some b => if a = b then some a else none | _, _ => none
    (∀ sl, q = some sl → ∀ seg ∈ s1 ++ s2, seg.logSlope = sl) ∧
    (q = none → 1 ≤ countSlopeChanges (s1 ++ s2)) := by
  cases q1 with
  | none =>
    refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
    have h1 := hq1.2 rfl; have ha := countSlopeChanges_append s1 s2; omega
  | some a =>
    cases q2 with
    | none =>
      refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
      have h2 := hq2.2 rfl; have ha := countSlopeChanges_append s1 s2; omega
    | some b =>
      dsimp only
      by_cases he : a = b
      · subst he; simp only [↓reduceIte]
        refine ⟨fun sl hsl seg hm => ?_, fun h => by cases h⟩
        injection hsl with hEq; subst hEq
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hq1.1 a rfl seg hm1
        · exact hq2.1 a rfl seg hm2
      · simp only [he, ↓reduceIte]
        refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
        cases s1 with
        | nil => exact absurd rfl hne1
        | cons u us =>
          cases s2 with
          | nil => exact absurd rfl hne2
          | cons v vs =>
            apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
              (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
            rw [hq1.1 a rfl u (List.Mem.head _), hq2.1 b rfl v (List.Mem.head _)]; exact he

theorem queryConstSlopeRule_spec (rules : List SegRule) (hwf : SegRulesWF rules) :
    ∀ (fuel idx : Nat) (da db : Int) (xLo : Option DyadPos) (xLen w : DyadPos),
      idx < rules.length → idx < fuel →
      segsOptWidth (expandRule rules idx) = some w →
      (optAddRight xLo xLen).cmp (w.scale da) ≠ .gt →
      let q := queryConstSlopeRule rules (buildSpans rules) (buildTags rules) fuel idx da db xLo xLen
      let S := sliceSegsX (shiftSegs da db (expandRule rules idx)) xLo xLen
      (∀ s, q = some s → ∀ seg ∈ S, seg.logSlope = s) ∧
      (q = none → 1 ≤ countSlopeChanges S) := by
  have hsp := buildSpans_sound rules hwf
  have htg := buildTags_sound rules hwf
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro idx da db xLo xLen w hi hf hw hle
    obtain ⟨t, hgt, hst⟩ := htg.2 idx hi
    unfold queryConstSlopeRule; rw [hgt]
    have hw_sh : segsOptWidth (shiftSegs da db (expandRule rules idx)) = some (w.scale da) := by
      rw [segsOptWidth_shiftSegs, hw]; rfl
    cases t with
    | empty =>
      simp only [SlopeTagSpec] at hst; rw [hst] at hw; cases hw
    | uniform s0 =>
      simp only [SlopeTagSpec] at hst
      refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
      injection hs with hEq; subst hEq
      have hall : ∀ u ∈ shiftSegs da db (expandRule rules idx), u.logSlope = s0 + db := fun u hu => by
        rcases mem_shiftSegs_iff.mp hu with ⟨v, hv, rfl⟩; simp [hst.2 v hv]
      exact all_slope_sliceSegsX_of_le hw_sh hall xLo xLen hle seg hm
    | mixed =>
      simp only [SlopeTagSpec] at hst
      rw [hsp.2 idx hi, hw]; dsimp only
      by_cases hfull : xLo.isNone && xLen == w.scale da
      · simp only [hfull, ↓reduceIte]
        have hlo_n : xLo = none := by cases xLo <;> simp at hfull ⊢
        have hlen_w : xLen = w.scale da := by
          have h2 : (xLen == w.scale da) = true := by rw [hlo_n] at hfull; simpa using hfull
          exact eq_of_beq h2
        subst hlo_n; subst hlen_w
        refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
        rw [sliceSegsX_full hw_sh, countSlopeChanges_shiftSegs]; exact hst
      · simp only [hfull]
        rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        have hexp := expandRule_eq_of_wf hwf hi
        cases hr : rules[idx]'hi with
        | empty => rw [hr] at hexp; rw [hexp] at hw; cases hw
        | single s => rw [hr] at hexp; rw [hexp] at hst; simp [countSlopeChanges, countSlopeChangesAux] at hst
        | shift c da' db' =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [segsOptWidth_shiftSegs] at hw
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [hwc] at hw; cases hw
          | some wc =>
            rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
            rw [DyadPos.scale_add_exp] at hle
            have hle' : (optAddRight xLo xLen).cmp (wc.scale (da + da')) ≠ .gt := by
              rwa [show da + da' = da' + da by omega]
            rw [shiftSegs_comp]
            exact ih c (da + da') (db + db') xLo xLen wc (by omega) (by omega) hwc hle'
        | geomRun dx0 a s0 b len =>
          rw [hr] at hexp; dsimp only at hexp ⊢; rw [hexp] at hw hst ⊢
          have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
          simp only [hlen_ne, ↓reduceIte]
          rw [expandGeomRunAux_eq_affineRepeat] at hw hst ⊢
          rw [shiftSegs_expandAffineRepeatAux]
          have hb_ne : b ≠ 0 := by
            intro hb0; subst hb0
            have h1 : ∀ u ∈ ([⟨dx0, s0⟩] : List Seg), u.logSlope = s0 := fun u hu => by
              cases hu with | head => rfl | tail _ h => cases h
            have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero h1 a 0 len)
            omega
          have hwtot : geomSumSpec (dx0.scale da) a len = some (w.scale da) := by
            rw [segsOptWidth_expandAffineRepeatAux] at hw
            simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
            rw [geomSumSpec_scale]
            cases hg : geomSumSpec dx0 a len with
            | none => rw [hg] at hw; cases hw
            | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
          have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db [⟨dx0, s0⟩]) a b len
            (dx0.scale da) (w.scale da) rfl (by omega) hwtot xLo xLen hle
          dsimp only at hdec ⊢
          generalize hres : findGeomCopy (dx0.scale da) (dx0.scale da) a 0 len (optAddRight xLo xLen) none = res at hdec ⊢
          rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
          have hall_copy : ∀ k (seg : Seg), seg ∈ shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) →
              seg.logSlope = s0 + db + (k : Int) * b := fun k seg hm => by
            simp only [shiftSegs, List.map_cons, List.map_nil] at hm
            cases hm with | head => rfl | tail _ h => cases h
          have hwk : ∀ k, segsOptWidth (shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) =
              some ((dx0.scale da).scale ((k : Int) * a)) := fun k => by
            simp only [shiftSegs, List.map_cons, List.map_nil, segsOptWidth, optAddPos]
          cases hc : xLen.cmp xRemEnd with
          | lt =>
            rw [hdec.2.2.1 hc]
            refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
            injection hs with hEq; subst hEq
            have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp ((dx0.scale da).scale ((kEnd : Int) * a)) ≠ .gt := by
              simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)]; exact hdec.2.1
            exact all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) _ _ hle_sub seg hm
          | eq =>
            rw [hdec.2.2.2.1 hc]
            refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
            injection hs with hEq; subst hEq
            have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
            exact all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) none xLen (by simp only [optAddRight, hx_eq]; exact hdec.2.1) seg hm
          | gt =>
            refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
            obtain ⟨hk_pos, hgt_c⟩ := hdec.2.2.2.2 hc
            let kPrev := kEnd - 1
            let wPrev := (dx0.scale da).scale ((kPrev : Int) * a)
            let xBefore := xLen.sub xRemEnd
            have hne_end := sliceSegsX_ne_nil (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd
            have hall_end : ∀ seg ∈ sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd,
                seg.logSlope = s0 + db + (kEnd : Int) * b :=
              all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) none xRemEnd hdec.2.1
            have hne_sl : s0 + db + (kPrev : Int) * b ≠ s0 + db + (kEnd : Int) * b := by
              have : (kEnd : Int) * b = (kPrev : Int) * b + b := by
                rw [show kEnd = kPrev + 1 by omega, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
              omega
            cases hcb : xBefore.cmp wPrev with
            | lt =>
              rw [hgt_c.1 hcb]
              have hne_prev := sliceSegsX_ne_nil (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) (some (wPrev.sub xBefore)) xBefore
              have hle_prev : (optAddRight (some (wPrev.sub xBefore)) xBefore).cmp wPrev ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
              have hall_prev := all_slope_sliceSegsX_of_le (hwk kPrev) (hall_copy kPrev) (some (wPrev.sub xBefore)) xBefore hle_prev
              cases hp1 : sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) (some (wPrev.sub xBefore)) xBefore with
              | nil => exact absurd hp1 hne_prev
              | cons u us =>
                cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
                | nil => exact absurd hp2 hne_end
                | cons v vs =>
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_prev u (by rw [hp1]; exact List.Mem.head _), hall_end v (by rw [hp2]; exact List.Mem.head _)]
                  exact hne_sl
            | eq =>
              rw [hgt_c.2.1 hcb]
              have hne_prev := sliceSegsX_ne_nil (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none wPrev
              have hall_prev := all_slope_sliceSegsX_of_le (hwk kPrev) (hall_copy kPrev) none wPrev
                (by simp only [optAddRight, wPrev, DyadPos.cmp_self_eq]; intro h; cases h)
              cases hp1 : sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none wPrev with
              | nil => exact absurd hp1 hne_prev
              | cons u us =>
                cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
                | nil => exact absurd hp2 hne_end
                | cons v vs =>
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_prev u (by rw [hp1]; exact List.Mem.head _), hall_end v (by rw [hp2]; exact List.Mem.head _)]
                  exact hne_sl
            | gt =>
              have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db [⟨dx0, s0⟩]) a b 0 len) xLo xLen) (xBefore.sub wPrev)
              rw [hgt_c.2.2 hcb] at hsp_le
              cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
              | nil => exact absurd hp2 hne_end
              | cons v vs =>
                rw [hp2] at hsp_le
                have hpos : 1 ≤ countSlopeChanges (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) ++ v :: vs) := by
                  let u : Seg := ⟨(dx0.scale da).scale ((kPrev : Int) * a), s0 + db + (kPrev : Int) * b⟩
                  have hu : u ∈ shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) := by
                    simp only [shiftSegs, List.map_cons, List.map_nil]; exact List.Mem.head _
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ hu) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_end v (by rw [hp2]; exact List.Mem.head _)]; exact hne_sl
                dsimp only [kPrev] at hpos; omega
        | «repeat» c reps =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw hst ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only; rw [shiftSegs_expandAffineRepeatAux]
            have hwtot : geomSumSpec (wc.scale da) 0 reps = some (w.scale da) := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hw_sh_c : segsOptWidth (shiftSegs da db (expandRule rules c)) = some (wc.scale da) := by
              rw [segsOptWidth_shiftSegs, hwc]; rfl
            have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db (expandRule rules c)) 0 0 reps
              (wc.scale da) (w.scale da) hw_sh_c (by omega) hwtot xLo xLen hle
            dsimp only at hdec ⊢
            generalize hres : findGeomCopy (wc.scale da) (wc.scale da) 0 0 reps (optAddRight xLo xLen) none = res at hdec ⊢
            rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
            simp only [Int.mul_zero, DyadPos.scale_zero, shiftSegs_zero] at hdec
            cases hc : xLen.cmp xRemEnd with
            | lt =>
              rw [hdec.2.2.1 hc]
              have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp (wc.scale da) ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)]; exact hdec.2.1
              exact ih c da db (some (xRemEnd.sub xLen)) xLen wc (by omega) (by omega) hwc hle_sub
            | eq =>
              rw [hdec.2.2.2.1 hc]
              have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
              exact ih c da db none xLen wc (by omega) (by omega) hwc (by simp only [optAddRight, hx_eq]; exact hdec.2.1)
            | gt =>
              obtain ⟨_, hgt_c⟩ := hdec.2.2.2.2 hc
              let xBefore := xLen.sub xRemEnd
              cases hcb : xBefore.cmp (wc.scale da) with
              | lt =>
                rw [hgt_c.1 hcb]
                have hle1 : (optAddRight (some ((wc.scale da).sub xBefore)) xBefore).cmp (wc.scale da) ≠ .gt := by
                  simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c da db (some ((wc.scale da).sub xBefore)) xBefore wc (by omega) (by omega) hwc hle1)
                  (ih c da db none xRemEnd wc (by omega) (by omega) hwc hdec.2.1)
              | eq =>
                rw [hgt_c.2.1 hcb]
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c da db none (wc.scale da) wc (by omega) (by omega) hwc (by simp [optAddRight, DyadPos.cmp_self_eq]))
                  (ih c da db none xRemEnd wc (by omega) (by omega) hwc hdec.2.1)
              | gt =>
                refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
                have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db (expandRule rules c)) 0 0 0 reps) xLo xLen) (xBefore.sub (wc.scale da))
                rw [hgt_c.2.2 hcb] at hsp_le
                have hc_mixed : 1 ≤ countSlopeChanges (expandRule rules c) := by
                  obtain ⟨tc, _, hsc⟩ := htg.2 c (by omega)
                  cases tc with
                  | empty => simp only [SlopeTagSpec] at hsc; rw [hsc] at hwc; cases hwc
                  | uniform s0 =>
                    exfalso; simp only [SlopeTagSpec] at hsc
                    have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero hsc.2 0 0 reps)
                    dsimp only at hst; omega
                  | mixed => exact hsc
                have happ := countSlopeChanges_append (shiftSegs da db (expandRule rules c)) (sliceSegsX (shiftSegs da db (expandRule rules c)) none xRemEnd)
                rw [countSlopeChanges_shiftSegs] at happ; omega
        | affineRepeat c a b reps =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw hst ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only; rw [shiftSegs_expandAffineRepeatAux]
            have hwtot : geomSumSpec (wc.scale da) a reps = some (w.scale da) := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hw_sh_c : segsOptWidth (shiftSegs da db (expandRule rules c)) = some (wc.scale da) := by
              rw [segsOptWidth_shiftSegs, hwc]; rfl
            have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db (expandRule rules c)) a b reps
              (wc.scale da) (w.scale da) hw_sh_c (by omega) hwtot xLo xLen hle
            dsimp only at hdec ⊢
            generalize hres : findGeomCopy (wc.scale da) (wc.scale da) a 0 reps (optAddRight xLo xLen) none = res at hdec ⊢
            rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
            have hsh_eq : ∀ k, shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db (expandRule rules c)) =
                shiftSegs (da + (k : Int) * a) (db + (k : Int) * b) (expandRule rules c) := fun k => by
              rw [shiftSegs_comp, Int.add_comm ((k : Int) * a) da, Int.add_comm ((k : Int) * b) db]
            have hwk_eq : ∀ k, (wc.scale da).scale ((k : Int) * a) = wc.scale (da + (k : Int) * a) := fun k =>
              DyadPos.scale_add_exp wc da ((k : Int) * a)
            cases hc : xLen.cmp xRemEnd with
            | lt =>
              rw [hdec.2.2.1 hc, hsh_eq kEnd]
              have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp (wc.scale (da + (kEnd : Int) * a)) ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc), ← hwk_eq kEnd]; exact hdec.2.1
              exact ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (some (xRemEnd.sub xLen)) xLen wc (by omega) (by omega) hwc hle_sub
            | eq =>
              rw [hdec.2.2.2.1 hc, hsh_eq kEnd]
              have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
              exact ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xLen wc (by omega) (by omega) hwc
                (by simp only [optAddRight, hx_eq, ← hwk_eq kEnd]; exact hdec.2.1)
            | gt =>
              obtain ⟨hk_pos, hgt_c⟩ := hdec.2.2.2.2 hc
              have hk_ne : kEnd ≠ 0 := by omega
              simp only [hk_ne, ↓reduceIte]
              let kPrev := kEnd - 1
              let wPrev := wc.scale (da + (kPrev : Int) * a)
              let xBefore := xLen.sub xRemEnd
              rw [hwk_eq kPrev] at hgt_c
              cases hcb : xBefore.cmp wPrev with
              | lt =>
                rw [hgt_c.1 hcb, hsh_eq kPrev, hsh_eq kEnd]
                have hle1 : (optAddRight (some (wPrev.sub xBefore)) xBefore).cmp wPrev ≠ .gt := by
                  simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (some (wPrev.sub xBefore)) xBefore wc (by omega) (by omega) hwc hle1)
                  (ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd wc (by omega) (by omega) hwc (by rw [← hwk_eq kEnd]; exact hdec.2.1))
              | eq =>
                rw [hgt_c.2.1 hcb, hsh_eq kPrev, hsh_eq kEnd]
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) none wPrev wc (by omega) (by omega) hwc
                    (by simp only [optAddRight, wPrev, DyadPos.cmp_self_eq]; intro h; cases h))
                  (ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd wc (by omega) (by omega) hwc (by rw [← hwk_eq kEnd]; exact hdec.2.1))
              | gt =>
                refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
                have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db (expandRule rules c)) a b 0 reps) xLo xLen) (xBefore.sub wPrev)
                rw [hgt_c.2.2 hcb, hsh_eq kPrev, hsh_eq kEnd] at hsp_le
                obtain ⟨tc, _, hsc⟩ := htg.2 c (by omega)
                cases tc with
                | empty => simp only [SlopeTagSpec] at hsc; rw [hsc] at hwc; cases hwc
                | mixed =>
                  have happ := countSlopeChanges_append (shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (expandRule rules c))
                    (sliceSegsX (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) none xRemEnd)
                  rw [countSlopeChanges_shiftSegs] at happ; simp only [SlopeTagSpec] at hsc; omega
                | uniform s0 =>
                  simp only [SlopeTagSpec] at hsc
                  have hb_ne : b ≠ 0 := by
                    intro hb0; subst hb0
                    have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero hsc.2 a 0 reps)
                    dsimp only at hst; omega
                  have hall_k : ∀ k seg, seg ∈ shiftSegs (da + (k : Int) * a) (db + (k : Int) * b) (expandRule rules c) →
                      seg.logSlope = s0 + (db + (k : Int) * b) := fun k seg hm => by
                    rcases mem_shiftSegs_iff.mp hm with ⟨t, ht, rfl⟩; simp [hsc.2 t ht]
                  have hw_kEnd : segsOptWidth (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) =
                      some (wc.scale (da + (kEnd : Int) * a)) := by rw [segsOptWidth_shiftSegs, hwc]; rfl
                  have hall_end := all_slope_sliceSegsX_of_le hw_kEnd (hall_k kEnd) none xRemEnd (by rw [← hwk_eq kEnd]; exact hdec.2.1)
                  have hne_end := sliceSegsX_ne_nil (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) none xRemEnd
                  cases hbase : expandRule rules c with
                  | nil => exact absurd hbase hsc.1
                  | cons t ts =>
                    cases hend : sliceSegsX (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (t :: ts)) none xRemEnd with
                    | nil => rw [hbase] at hne_end; exact absurd hend hne_end
                    | cons v vs =>
                      let u : Seg := ⟨t.dx.scale (da + (kPrev : Int) * a), t.logSlope + (db + (kPrev : Int) * b)⟩
                      have hu : u ∈ shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (t :: ts) := by
                        simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
                      have hv_sl : v.logSlope = s0 + (db + (kEnd : Int) * b) := by
                        rw [hbase] at hall_end; exact hall_end v (by rw [hend]; exact List.Mem.head _)
                      have hu_sl : u.logSlope = s0 + (db + (kPrev : Int) * b) := by
                        dsimp only [u]; rw [hsc.2 t (by rw [hbase]; exact List.Mem.head _)]
                      have hne_sl : u.logSlope ≠ v.logSlope := by
                        rw [hu_sl, hv_sl]
                        have : (kEnd : Int) * b = (kPrev : Int) * b + b := by
                          rw [show kEnd = kPrev + 1 by omega, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
                        omega
                      rw [hbase, hend] at hsp_le
                      have hpos := countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                        (List.mem_append_left (v :: vs) hu)
                        (List.mem_append_right (shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (t :: ts)) (List.Mem.head vs))
                        hne_sl
                      omega
        | cat l r =>
          rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [hsp.2 l (by omega), shiftSegs_append]
          cases hwl : segsOptWidth (expandRule rules l) with
          | none =>
            rw [(segsOptWidth_none_iff _).mp hwl, shiftSegs, List.map_nil, List.nil_append]
            rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
            exact ih r da db xLo xLen w (by omega) (by omega) hw hle
          | some wl0 =>
            have hw_sh_l : segsOptWidth (shiftSegs da db (expandRule rules l)) = some (wl0.scale da) := by
              rw [segsOptWidth_shiftSegs, hwl]; rfl
            have ha := sliceSegsX_append_cases (shiftSegs da db (expandRule rules l))
              (shiftSegs da db (expandRule rules r)) (wl0.scale da) hw_sh_l xLo xLen
            dsimp only
            cases hEnd : (optAddRight xLo xLen).cmp (wl0.scale da) with
            | lt | eq =>
              rw [hEnd] at ha; rw [ha]
              exact ih l da db xLo xLen wl0 (by omega) (by omega) hwl (by rw [hEnd]; intro c; cases c)
            | gt =>
              rw [hEnd] at ha
              rw [segsOptWidth_append, hwl] at hw
              cases hwr : segsOptWidth (expandRule rules r) with
              | none =>
                exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw; exact hle hEnd
              | some wr0 =>
                rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                rw [DyadPos.scale_add] at hle
                have hle_sub : ((optAddRight xLo xLen).sub (wl0.scale da)).cmp (wr0.scale da) ≠ .gt := by
                  rw [DyadPos.cmp_sub_iff hEnd]; exact hle
                cases xLo with
                | none =>
                  dsimp only [optAddRight] at ha hle_sub ⊢
                  rw [ha, ← sliceSegsX_full hw_sh_l]
                  exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                    (ih l da db none (wl0.scale da) wl0 (by omega) (by omega) hwl (by simp [optAddRight, DyadPos.cmp_self_eq]))
                    (ih r da db none (xLen.sub (wl0.scale da)) wr0 (by omega) (by omega) hwr hle_sub)
                | some lo =>
                  dsimp only [optAddRight] at ha hle_sub ⊢
                  cases hlo : lo.cmp (wl0.scale da) with
                  | gt =>
                    rw [hlo] at ha; rw [ha]
                    have hle_r : (optAddRight (some (lo.sub (wl0.scale da))) xLen).cmp (wr0.scale da) ≠ .gt := by
                      simp only [optAddRight, ← DyadPos.add_sub_right hlo]; exact hle_sub
                    exact ih r da db (some (lo.sub (wl0.scale da))) xLen wr0 (by omega) (by omega) hwr hle_r
                  | eq =>
                    rw [hlo] at ha; rw [ha]
                    have hlo_eq := (DyadPos.cmp_eq_iff _ _).mp hlo
                    have hle_r : xLen.cmp (wr0.scale da) ≠ .gt := by
                      rw [hlo_eq, DyadPos.add_sub_left] at hle_sub; exact hle_sub
                    exact ih r da db none xLen wr0 (by omega) (by omega) hwr hle_r
                  | lt =>
                    rw [hlo] at ha; rw [ha]
                    have hle_l : (optAddRight (some lo) ((wl0.scale da).sub lo)).cmp (wl0.scale da) ≠ .gt := by
                      simp only [optAddRight, DyadPos.add_comm lo, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo), DyadPos.cmp_self_eq]
                      intro c; cases c
                    exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                      (ih l da db (some lo) ((wl0.scale da).sub lo) wl0 (by omega) (by omega) hwl hle_l)
                      (ih r da db none ((lo.add xLen).sub (wl0.scale da)) wr0 (by omega) (by omega) hwr hle_sub)

theorem queryConstSlopeGlobal_spec (G : SegSLP) (xLo : Option DyadPos) (xLen : DyadPos) :
    let q := queryConstSlopeGlobal G (buildSpans G.rules) (buildTags G.rules) xLo xLen
    let S := sliceSegsX G.expand xLo xLen
    (∀ s, q = some s → ∀ seg ∈ S, seg.logSlope = s) ∧
    (q = none → 1 ≤ countSlopeChanges S) := by
  have hsp := buildSpans_sound G.rules G.wf
  unfold queryConstSlopeGlobal SegSLP.expand; rw [hsp.2 G.root G.hroot]
  cases hw : segsOptWidth (expandRule G.rules G.root) with
  | none =>
    rw [(segsOptWidth_none_iff _).mp hw]
    refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
    injection hs with hEq; subst hEq
    cases xLo <;> (simp only [sliceSegsX, splitSegsByX, cutPrefixByX, segsOptWidth] at hm; cases hm with | head => rfl | tail _ h => cases h)
  | some w1 =>
    dsimp only
    cases hEnd : (optAddRight xLo xLen).cmp w1 with
    | lt | eq =>
      have h := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 xLo xLen w1 G.hroot (by omega) hw
        (by rw [DyadPos.scale_zero, hEnd]; intro c; cases c)
      rw [shiftSegs_zero] at h; exact h
    | gt =>
      cases xLo with
      | none =>
        simp only [optAddRight] at hEnd
        have hS : sliceSegsX (expandRule G.rules G.root) none xLen =
            expandRule G.rules G.root ++ [⟨xLen.sub w1, 0⟩] := by
          simp only [sliceSegsX, cutPrefixByX, hw, hEnd]
        rw [hS]
        have hq := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 none w1 w1 G.hroot (by omega) hw
          (by simp [optAddRight, DyadPos.scale_zero, DyadPos.cmp_self_eq])
        rw [shiftSegs_zero, sliceSegsX_full hw] at hq
        have htriv : (∀ sl, (some (0 : Int)) = some sl → ∀ seg ∈ ([⟨xLen.sub w1, 0⟩] : List Seg), seg.logSlope = sl) ∧
            ((some (0 : Int)) = none → 1 ≤ countSlopeChanges ([⟨xLen.sub w1, 0⟩] : List Seg)) :=
          ⟨(fun sl hsl seg hm => by injection hsl with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h),
           (fun h => by cases h)⟩
        have hne1 : expandRule G.rules G.root ≠ [] := fun h => by rw [h] at hw; cases hw
        have hm := merge_query_spec hne1 (by simp) hq htriv
        cases hqr : queryConstSlopeRule G.rules (buildSpans G.rules) (buildTags G.rules) (G.root + 1) G.root 0 0 none w1 with
        | none =>
          rw [hqr] at hm; exact ⟨(fun _ h => by cases h), fun _ => hm.2 rfl⟩
        | some s =>
          rw [hqr] at hm
          by_cases hs0 : s = 0
          · subst hs0; simp only [↓reduceIte] at hm; exact hm
          · simp only [hs0, ↓reduceIte] at hm
            cases s with
            | ofNat n =>
              cases n with
              | zero => exact absurd rfl hs0
              | succ _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
            | negSucc _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
      | some lo =>
        simp only [optAddRight] at hEnd
        dsimp only
        cases hlo : lo.cmp w1 with
        | gt | eq =>
          dsimp only
          have hge := (segsOptWidth_splitSegsByX _ lo w1 hw).2.2 (by rw [hlo]; intro c; cases c)
          simp only [sliceSegsX, hge, cutPrefixByX, segsOptWidth]
          refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
          injection hs with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h
        | lt =>
          dsimp only
          have hw2 := (segsOptWidth_splitSegsByX _ lo w1 hw).2.1 hlo
          have hgt_rem : xLen.cmp (w1.sub lo) = .gt := by
            have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          have hS : sliceSegsX (expandRule G.rules G.root) (some lo) xLen =
              sliceSegsX (expandRule G.rules G.root) (some lo) (w1.sub lo) ++ [⟨xLen.sub (w1.sub lo), 0⟩] := by
            simp only [sliceSegsX, cutPrefixByX, hw2, hgt_rem, DyadPos.cmp_self_eq]
            have hge := (segsOptWidth_splitSegsByX _ (w1.sub lo) (w1.sub lo) hw2).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
            rw [hge]
          rw [hS]
          have hle_l : (optAddRight (some lo) (w1.sub lo)).cmp (w1.scale 0) ≠ .gt := by
            simp only [optAddRight, DyadPos.scale_zero, DyadPos.add_comm lo,
                       DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo), DyadPos.cmp_self_eq]; intro c; cases c
          have hq := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) w1 G.hroot (by omega) hw hle_l
          rw [shiftSegs_zero] at hq
          have htriv : (∀ sl, (some (0 : Int)) = some sl → ∀ seg ∈ ([⟨xLen.sub (w1.sub lo), 0⟩] : List Seg), seg.logSlope = sl) ∧
              ((some (0 : Int)) = none → 1 ≤ countSlopeChanges ([⟨xLen.sub (w1.sub lo), 0⟩] : List Seg)) :=
            ⟨(fun sl hsl seg hm => by injection hsl with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h),
             (fun h => by cases h)⟩
          have hm := merge_query_spec (sliceSegsX_ne_nil _ _ _) (by simp) hq htriv
          cases hqr : queryConstSlopeRule G.rules (buildSpans G.rules) (buildTags G.rules) (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) with
          | none => rw [hqr] at hm; exact ⟨(fun _ h => by cases h), fun _ => hm.2 rfl⟩
          | some s =>
            rw [hqr] at hm
            by_cases hs0 : s = 0
            · subst hs0; simp only [↓reduceIte] at hm; exact hm
            · simp only [hs0, ↓reduceIte] at hm
              cases s with
              | ofNat n =>
                cases n with
                | zero => exact absurd rfl hs0
                | succ _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
              | negSucc _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩

-- =============================================================================
-- Exact Compressed DAG Domain Splitting (`splitRuleByXAux`) & Slicing (`sliceRuleByXAux`)
-- =============================================================================

def splitRuleByXAux (origRules : List SegRule) (spans : List SegSpan) :
    Nat → List SegRule → Nat → DyadPos → List SegRule × Nat × Nat
  | 0, cur, _, _ => let n := cur.length; (cur ++ [.empty], n, n)
  | fuel + 1, cur, idx, xCut =>
    match origRules[idx]? with
    | none | some .empty => let n := cur.length; (cur ++ [.empty], n, n)
    | some (.single s) =>
      let n := cur.length
      match xCut.cmp s.dx with
      | .lt => (cur ++ [.single ⟨xCut, s.logSlope⟩, .single ⟨s.dx.sub xCut, s.logSlope⟩], n, n + 1)
      | _ => (cur ++ [.empty], idx, n)
    | some (.geomRun dx0 a s0 b len) =>
      let n := cur.length
      if len = 0 then (cur ++ [.empty], n, n)
      else
        let (k, xRem, _) := findGeomCopy dx0 dx0 a 0 len xCut none
        let wk := dx0.scale ((k : Int) * a)
        let sk := s0 + (k : Int) * b
        match xRem.cmp wk with
        | .lt =>
          let extra : List SegRule :=
            [ .geomRun dx0 a s0 b k
            , .single ⟨xRem, sk⟩
            , .cat n (n + 1)
            , .single ⟨wk.sub xRem, sk⟩
            , .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1)
            , .cat (n + 3) (n + 4) ]
          (cur ++ extra, n + 2, n + 5)
        | _ =>
          let extra : List SegRule :=
            [ .geomRun dx0 a s0 b (k + 1)
            , .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1) ]
          (cur ++ extra, n, n + 1)
    | some (.shift c da db) =>
      let (cur1, l1, r1) := splitRuleByXAux origRules spans fuel cur c (xCut.scale (-da))
      let n := cur1.length
      (cur1 ++ [.shift l1 da db, .shift r1 da db], n, n + 1)
    | some (.repeat c reps) =>
      let n0 := cur.length
      if reps = 0 then (cur ++ [.empty], n0, n0)
      else
        match spans[c]? with
        | some (some wc, _) =>
          let (k, xRem, _) := findGeomCopy wc wc 0 0 reps xCut none
          match xRem.cmp wc with
          | .lt =>
            let (cur1, cl, cr) := splitRuleByXAux origRules spans fuel cur c xRem
            let n := cur1.length
            let extra : List SegRule :=
              [ .repeat c k, .cat n cl, .repeat c (reps - k - 1), .cat cr (n + 2) ]
            (cur1 ++ extra, n + 1, n + 3)
          | _ =>
            let extra : List SegRule := [.repeat c (k + 1), .repeat c (reps - k - 1)]
            (cur ++ extra, n0, n0 + 1)
        | _ => (cur ++ [.empty], n0, n0)
    | some (.affineRepeat c a b reps) =>
      let n0 := cur.length
      if reps = 0 then (cur ++ [.empty], n0, n0)
      else
        match spans[c]? with
        | some (some wc, _) =>
          let (k, xRem, _) := findGeomCopy wc wc a 0 reps xCut none
          let wk := wc.scale ((k : Int) * a)
          match xRem.cmp wk with
          | .lt =>
            let (cur1, cl, cr) := splitRuleByXAux origRules spans fuel cur c (xRem.scale (-((k : Int) * a)))
            let n := cur1.length
            let extra : List SegRule :=
              [ .affineRepeat c a b k
              , .shift cl ((k : Int) * a) ((k : Int) * b)
              , .cat n (n + 1)
              , .shift cr ((k : Int) * a) ((k : Int) * b)
              , .affineRepeat c a b (reps - k - 1)
              , .shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b)
              , .cat (n + 3) (n + 5) ]
            (cur1 ++ extra, n + 2, n + 6)
          | _ =>
            let extra : List SegRule :=
              [ .affineRepeat c a b (k + 1)
              , .affineRepeat c a b (reps - k - 1)
              , .shift (n0 + 1) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) ]
            (cur ++ extra, n0, n0 + 2)
        | _ => (cur ++ [.empty], n0, n0)
    | some (.cat l r) =>
      match spans[l]? with
      | some (none, _) => splitRuleByXAux origRules spans fuel cur r xCut
      | some (some wl, _) =>
        match xCut.cmp wl with
        | .lt =>
          let (cur1, ll, lr) := splitRuleByXAux origRules spans fuel cur l xCut
          let n := cur1.length
          (cur1 ++ [.cat lr r], ll, n)
        | .eq => (cur, l, r)
        | .gt =>
          let (cur1, rl, rr) := splitRuleByXAux origRules spans fuel cur r (xCut.sub wl)
          let n := cur1.length
          (cur1 ++ [.cat l rl], n, rr)
      | none => let n := cur.length; (cur ++ [.empty], n, n)

theorem splitRuleByXAux_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules) :
    ∀ (fuel : Nat) (cur : List SegRule) (idx : Nat) (xCut W : DyadPos),
      (∃ ext, cur = origRules ++ ext) →
      SegRulesWF cur →
      idx < origRules.length → idx < fuel →
      segsOptWidth (expandRule origRules idx) = some W →
      xCut.cmp W = .lt →
      let res := splitRuleByXAux origRules (buildSpans origRules) fuel cur idx xCut
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
      expandRule res.1 res.2.1 = (splitSegsByX (expandRule origRules idx) xCut).1 ∧
      expandRule res.1 res.2.2 = (splitSegsByX (expandRule origRules idx) xCut).2 ∧
      res.1.length ≤ cur.length + 7 * (ruleDepth origRules idx + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur idx xCut W hpre hwfC hi hf hw hlt
    have hcur_len : origRules.length ≤ cur.length := by rcases hpre with ⟨ext, rfl⟩; simp
    have hM_ge : ∀ r ∈ origRules, r.repsOf ≤ cur.foldl (fun acc x => max acc x.repsOf) 1 := by
      intro r hr; rcases hpre with ⟨ext, rfl⟩
      exact foldl_max_mem (origRules ++ ext) 1 r (List.mem_append_left ext hr)
    unfold splitRuleByXAux
    rw [List.getElem?_eq_getElem hi]
    have hrwf := hwfO idx hi
    have hexp := expandRule_eq_of_wf hwfO hi
    have hdep := ruleDepth_eq_of_wf hwfO hi
    have hrm := hM_ge (origRules[idx]'hi) (List.getElem_mem hi)
    cases hr : origRules[idx]'hi with
    | empty => rw [hr] at hexp; rw [hexp] at hw; cases hw
    | single s =>
      rw [hr] at hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      rw [hexp] at hw ⊢; simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [hlt]; dsimp only
      let extra : List SegRule := [.single ⟨xCut, s.logSlope⟩, .single ⟨s.dx.sub xCut, s.logSlope⟩]
      have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
        rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> trivial)
      have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur extra (fun r hr' => by
          have h1 := foldl_max_ge cur 1
          simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl <;> exact h1)
      have hg0 : (cur ++ extra)[cur.length]? = some (.single ⟨xCut, s.logSlope⟩) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
      have hg1 : (cur ++ extra)[cur.length + 1]? = some (.single ⟨s.dx.sub xCut, s.logSlope⟩) := by
        rw [List.getElem?_append_right (by omega)]; simp [extra]
      refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
      · rw [expandRule_eq_of_getElem? hwf' hg0]; simp [splitSegsByX, hlt]
      · rw [expandRule_eq_of_getElem? hwf' hg1]; simp [splitSegsByX, hlt]
    | geomRun dx0 a s0 b len =>
      rw [hr] at hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      rw [hexp] at hw ⊢
      have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
      simp only [hlen_ne, ↓reduceIte]
      rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
      have hwtot : geomSumSpec dx0 a len = some W := by
        rw [segsOptWidth_expandAffineRepeatAux] at hw; simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
        cases hg : geomSumSpec dx0 a len with
        | none => rw [hg] at hw; cases hw
        | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
      have hspG := splitSegsByX_expandAffineRepeatAux [⟨dx0, s0⟩] a b len dx0 W xCut rfl (by omega) hwtot hlt
      dsimp only at hspG ⊢
      generalize hres : findGeomCopy dx0 dx0 a 0 len xCut none = res at hspG ⊢
      rcases res with ⟨k, xRem, _⟩; dsimp only at hspG ⊢
      obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspG
      have h1 := foldl_max_ge cur 1
      have hrem_cmp_scale : (xRem.scale (-((k : Int) * a))).cmp dx0 = xRem.cmp (dx0.scale ((k : Int) * a)) := by
        have h := DyadPos.cmp_scale xRem (dx0.scale ((k : Int) * a)) (-((k : Int) * a))
        rw [DyadPos.scale_add_exp, show (k : Int) * a + -((k : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
      cases hcx : xRem.cmp (dx0.scale ((k : Int) * a)) with
      | gt => exact absurd hcx hrem_le
      | lt =>
        let n := cur.length
        let extra : List SegRule :=
          [ .geomRun dx0 a s0 b k, .single ⟨xRem, s0 + (k : Int) * b⟩, .cat n (n + 1),
            .single ⟨(dx0.scale ((k : Int) * a)).sub xRem, s0 + (k : Int) * b⟩,
            .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1),
            .cat (n + 3) (n + 4) ]
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by simp [extra] at hj; omega) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> simp [extra, SegRule.wf, n])
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
        have hg : ∀ j < 6, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
          rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
          have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
          rw [expandRule_eq_of_getElem? hwf' h0, expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
          rw [expandGeomRunAux_eq_affineRepeat]; congr 1
          simp only [splitSegsByX, hrem_cmp_scale, hcx, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp,
                     show -((k : Int) * a) + (k : Int) * a = 0 by omega, DyadPos.scale_zero]
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 5 (by omega))]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega)), expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]
          dsimp only; congr 1
          · simp only [splitSegsByX, hrem_cmp_scale, hcx, shiftSegs, List.map_cons, List.map_nil]
            congr 1; congr 1
            have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt (by rw [hrem_cmp_scale]; exact hcx)) ((k : Int) * a)
            rw [DyadPos.scale_add_exp, show -((k : Int) * a) + (k : Int) * a = 0 by omega, DyadPos.scale_zero] at hsub
            exact hsub
          · rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
                shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
      | eq =>
        let n := cur.length
        let extra : List SegRule :=
          [ .geomRun dx0 a s0 b (k + 1),
            .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1) ]
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> trivial)
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
        have hg : ∀ j < 2, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
          rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
        · rw [hsp_eq]; dsimp only
          have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
          rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
          rw [expandGeomRunAux_eq_affineRepeat, expandAffineRepeatAux_split]
          simp only [Nat.zero_add, expandAffineRepeatAux, List.append_nil, splitSegsByX, hrem_cmp_scale, hcx]
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
          simp only [splitSegsByX, hrem_cmp_scale, hcx]
          rw [show shiftSegs ((k : Int) * a) ((k : Int) * b) [] = [] from rfl, List.nil_append]
          rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
              shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
    | shift c da db =>
      rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      rw [segsOptWidth_shiftSegs] at hw
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [hwc] at hw; cases hw
      | some wc =>
        rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
        have hlt_c : (xCut.scale (-da)).cmp wc = .lt := by
          have hsc := DyadPos.cmp_scale xCut (wc.scale da) (-da)
          rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
          rw [hsc]; exact hlt
        have hrec := ih cur c (xCut.scale (-da)) wc hpre hwfC (by omega) (by omega) hwc hlt_c
        dsimp only at hrec ⊢
        generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (xCut.scale (-da)) = res at hrec ⊢
        rcases res with ⟨cur1, l1, r1⟩; dsimp only at hrec ⊢
        obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hr1, hexpL, hexpR, hlen1⟩ := hrec
        let n := cur1.length
        let extra : List SegRule := [.shift l1 da db, .shift r1 da db]
        have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> (simp [extra, SegRule.wf]; omega))
        have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur1 extra (fun r hr' => by
            have h1 := foldl_max_ge cur1 1
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> exact h1)
        have hg0 : (cur1 ++ extra)[n]? = some (.shift l1 da db) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
        have hg1 : (cur1 ++ extra)[n + 1]? = some (.shift r1 da db) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
        refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                by simp, by simp, ?_, ?_, ?_⟩
        · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwf1 extra l1 hl1, hexpL, splitSegsByX_shiftSegs]
        · rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_append_prefix hwf1 extra r1 hr1, hexpR, splitSegsByX_shiftSegs]
        · simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega
    | «repeat» c reps =>
      rw [hr] at hrwf hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
      simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
      | some wc =>
        dsimp only
        have hwtot : geomSumSpec wc 0 reps = some W := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
          cases hg : geomSumSpec wc 0 reps with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
        have hspA := splitSegsByX_expandAffineRepeatAux (expandRule origRules c) 0 0 reps wc W xCut hwc (by omega) hwtot hlt
        dsimp only at hspA ⊢
        generalize hres : findGeomCopy wc wc 0 0 reps xCut none = res at hspA ⊢
        rcases res with ⟨k, xRem, _⟩; dsimp only at hspA ⊢
        simp only [Int.mul_zero, Int.neg_zero, DyadPos.scale_zero, shiftSegs_zero] at hspA
        obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspA
        cases hcx : xRem.cmp wc with
        | gt => exact absurd hcx hrem_le
        | lt =>
          have hrec := ih cur c xRem wc hpre hwfC (by omega) (by omega) hwc hcx
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c xRem = res1 at hrec ⊢
          rcases res1 with ⟨cur1, cl, cr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hcl, hcr, hexpL, hexpR, hlen1⟩ := hrec
          have hc_lt1 : c < cur1.length := by rw [he1]; simp; omega
          have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
          have hexpC1 : expandRule cur1 c = expandRule origRules c := by
            rcases hpre1 with ⟨e0, he0⟩; rw [he0]; exact expandRule_append_prefix hwfO e0 c (by omega)
          let n := cur1.length
          let extra : List SegRule := [.repeat c k, .cat n cl, .repeat c (reps - k - 1), .cat cr (n + 2)]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by simp [extra] at hj; omega) with rfl | rfl | rfl | rfl <;>
              (simp [extra, SegRule.wf, n]; omega))
          have hM1 : reps ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
            have hmem : (origRules[idx]'hi) ∈ cur1 := by
              rw [he1]; rcases hpre with ⟨e0, rfl⟩
              exact List.mem_append_left e1 (List.mem_append_left e0 (List.getElem_mem hi))
            have hm := foldl_max_mem cur1 1 _ hmem
            rw [hr] at hm; exact hm
          have h1 := foldl_max_ge cur1 1
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl
              · exact Nat.le_trans (show k ≤ reps by omega) hM1
              · exact h1
              · exact Nat.le_trans (show reps - k - 1 ≤ reps by omega) hM1
              · exact h1)
          have hg : ∀ j < 4, (cur1 ++ extra)[n + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n + j - cur1.length = j by omega]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cl hcl, hexpL]
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cr hcr, hexpR]
        | eq =>
          let n0 := cur.length
          let extra : List SegRule := [.repeat c (k + 1), .repeat c (reps - k - 1)]
          have hc_lt : c < cur.length := by omega
          have hexpC : expandRule cur c = expandRule origRules c := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> (simp [extra, SegRule.wf]; omega))
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
          have hg0 : (cur ++ extra)[n0]? = some (.repeat c (k + 1)) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n0 + 1]? = some (.repeat c (reps - k - 1)) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n0]
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) xRem wc hwc).2.2 (by rw [hcx]; intro hc; cases hc)
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, expandAffineRepeatAux_split]
            simp [expandAffineRepeatAux, shiftSegs_zero]
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, List.nil_append]
    | affineRepeat c a b reps =>
      rw [hr] at hrwf hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
      simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
      | some wc =>
        dsimp only
        have hwtot : geomSumSpec wc a reps = some W := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
          cases hg : geomSumSpec wc a reps with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
        have hspA := splitSegsByX_expandAffineRepeatAux (expandRule origRules c) a b reps wc W xCut hwc (by omega) hwtot hlt
        dsimp only at hspA ⊢
        generalize hres : findGeomCopy wc wc a 0 reps xCut none = res at hspA ⊢
        rcases res with ⟨k, xRem, _⟩; dsimp only at hspA ⊢
        obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspA
        have hsc_cmp : (xRem.scale (-((k : Int) * a))).cmp wc = xRem.cmp (wc.scale ((k : Int) * a)) := by
          have h := DyadPos.cmp_scale xRem (wc.scale ((k : Int) * a)) (-((k : Int) * a))
          rw [DyadPos.scale_add_exp, show (k : Int) * a + -((k : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
        cases hcx : xRem.cmp (wc.scale ((k : Int) * a)) with
        | gt => exact absurd hcx hrem_le
        | lt =>
          have hlt_c : (xRem.scale (-((k : Int) * a))).cmp wc = .lt := by rw [hsc_cmp]; exact hcx
          have hrec := ih cur c (xRem.scale (-((k : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc hlt_c
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (xRem.scale (-((k : Int) * a))) = res1 at hrec ⊢
          rcases res1 with ⟨cur1, cl, cr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hcl, hcr, hexpL, hexpR, hlen1⟩ := hrec
          have hc_lt1 : c < cur1.length := by rw [he1]; simp; omega
          have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
          have hexpC1 : expandRule cur1 c = expandRule origRules c := by
            rcases hpre1 with ⟨e0, he0⟩; rw [he0]; exact expandRule_append_prefix hwfO e0 c (by omega)
          let n := cur1.length
          let extra : List SegRule :=
            [ .affineRepeat c a b k, .shift cl ((k : Int) * a) ((k : Int) * b), .cat n (n + 1),
              .shift cr ((k : Int) * a) ((k : Int) * b), .affineRepeat c a b (reps - k - 1),
              .shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b), .cat (n + 3) (n + 5) ]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by simp [extra] at hj; omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [extra, SegRule.wf, n]; try omega))
          have hM1 : reps ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
            have hmem : (origRules[idx]'hi) ∈ cur1 := by
              rw [he1]; rcases hpre with ⟨e0, rfl⟩
              exact List.mem_append_left e1 (List.mem_append_left e0 (List.getElem_mem hi))
            have hm := foldl_max_mem cur1 1 _ hmem
            rw [hr] at hm; exact hm
          have h1 := foldl_max_ge cur1 1
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Nat.le_trans (show k ≤ reps by omega) hM1
              · exact h1
              · exact h1
              · exact h1
              · exact Nat.le_trans (show reps - k - 1 ≤ reps by omega) hM1
              · exact h1
              · exact h1)
          have hg : ∀ j < 7, (cur1 ++ extra)[n + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n + j - cur1.length = j by omega]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0, expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cl hcl, hexpL]
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 6 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega)), expandRule_eq_of_getElem? hwf' (hg 5 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cr hcr, hexpR]
        | eq =>
          let n0 := cur.length
          let extra : List SegRule :=
            [ .affineRepeat c a b (k + 1), .affineRepeat c a b (reps - k - 1),
              .shift (n0 + 1) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) ]
          have hc_lt : c < cur.length := by omega
          have hexpC : expandRule cur c = expandRule origRules c := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp [extra] at hj; omega) with rfl | rfl | rfl <;> (simp [extra, SegRule.wf, n0]; try omega))
          have h1 := foldl_max_ge cur 1
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
          have hg : ∀ j < 3, (cur ++ extra)[n0 + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n0 + j - cur.length = j by omega]
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (xRem.scale (-((k : Int) * a))) wc hwc).2.2
            (by rw [hsc_cmp, hcx]; intro hc; cases hc)
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq, hge]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, expandAffineRepeatAux_split]
            simp [expandAffineRepeatAux]
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC]
            simp [shiftSegs]
    | cat l r =>
      rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      rw [hsp.2 l (by omega)]
      have happ := splitSegsByX_append (expandRule origRules l) (expandRule origRules r) xCut
      cases hwl : segsOptWidth (expandRule origRules l) with
      | none =>
        rw [hwl] at happ; rw [happ]; rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
        dsimp only
        have hrec := ih cur r xCut W hpre hwfC (by omega) (by omega) hw hlt
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
        have hlen := hrec.2.2.2.2.2.2.2; rw [hdep]; omega
      | some wl =>
        rw [hwl] at happ; dsimp only at happ ⊢
        cases hcmp : xCut.cmp wl with
        | lt =>
          rw [hcmp] at happ; dsimp only at happ
          have hrec := ih cur l xCut wl hpre hwfC (by omega) (by omega) hwl hcmp
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur l xCut = res1 at hrec ⊢
          rcases res1 with ⟨cur1, ll, lr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hll, hlr, hexpL, hexpR, hlen1⟩ := hrec
          have hr_lt1 : r < cur1.length := by rw [he1]; simp; omega
          have hexpR1 : expandRule cur1 r = expandRule origRules r := by
            rcases hpre with ⟨e0, rfl⟩; rw [he1, List.append_assoc]; exact expandRule_append_prefix hwfO (e0 ++ e1) r (by omega)
          let n := cur1.length
          let extra : List SegRule := [.cat lr r]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; simp [extra, SegRule.wf]; omega)
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun x hx => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur1 1)
          have hg0 : (cur1 ++ extra)[n]? = some (.cat lr r) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp; omega, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [happ, expandRule_append_prefix hwf1 extra ll hll, hexpL]
          · rw [happ, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra lr hlr,
                expandRule_append_prefix hwf1 extra r hr_lt1, hexpR, hexpR1]
        | eq =>
          rw [hcmp] at happ; dsimp only at happ
          have hexpL : expandRule cur l = expandRule origRules l := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 l (by omega)
          have hexpR : expandRule cur r = expandRule origRules r := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 r (by omega)
          have hll := hrwf.1; have hrr := hrwf.2
          dsimp only
          refine ⟨⟨[], by simp⟩, hwfC, Nat.le_refl _, by omega, by omega, by rw [happ, hexpL], by rw [happ, hexpR], by omega⟩
        | gt =>
          rw [hcmp] at happ; dsimp only at happ
          rw [segsOptWidth_append, hwl] at hw
          cases hwr : segsOptWidth (expandRule origRules r) with
          | none =>
            exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
            rw [hcmp] at hlt; cases hlt
          | some wr =>
            rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
            have hlt_r : (xCut.sub wl).cmp wr = .lt := by rw [DyadPos.cmp_sub_iff hcmp]; exact hlt
            have hrec := ih cur r (xCut.sub wl) wr hpre hwfC (by omega) (by omega) hwr hlt_r
            dsimp only at hrec ⊢
            generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur r (xCut.sub wl) = res1 at hrec ⊢
            rcases res1 with ⟨cur1, rl, rr⟩; dsimp only at hrec ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hrl, hrr, hexpL, hexpR, hlen1⟩ := hrec
            have hl_lt1 : l < cur1.length := by rw [he1]; simp; omega
            have hexpL1 : expandRule cur1 l = expandRule origRules l := by
              rcases hpre with ⟨e0, rfl⟩; rw [he1, List.append_assoc]; exact expandRule_append_prefix hwfO (e0 ++ e1) l (by omega)
            let n := cur1.length
            let extra : List SegRule := [.cat l rl]
            have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; simp [extra, SegRule.wf]; omega)
            have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur1 extra (fun x hx => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur1 1)
            have hg0 : (cur1 ++ extra)[n]? = some (.cat l rl) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                    by simp, by simp; omega, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
            · rw [happ, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
              rw [expandRule_append_prefix hwf1 extra l hl_lt1,
                  expandRule_append_prefix hwf1 extra rl hrl, hexpL1, hexpL]
            · rw [happ, expandRule_append_prefix hwf1 extra rr hrr, hexpR]

-- Two-cut slice decomposition of `expandAffineRepeatAux` for `sliceRuleByXAux`:
theorem sliceSegsX_expandAffineRepeatAux_twoCuts (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot lo xLen : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot) (hlt : (lo.add xLen).cmp wTot = .lt) :
    let res1 := findGeomCopy wc wc a 0 reps lo none
    let res2 := findGeomCopy wc wc a 0 reps (lo.add xLen) none
    let k1 := res1.1; let r1 := res1.2.1
    let k2 := res2.1; let r2 := res2.2.1
    k1 ≤ k2 ∧ k2 < reps ∧
    r1.cmp (wc.scale ((k1 : Int) * a)) ≠ .gt ∧
    r2.cmp (wc.scale ((k2 : Int) * a)) ≠ .gt ∧
    (k1 = k2 →
      r1.cmp r2 = .lt ∧ r2.sub r1 = xLen ∧
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      shiftSegs ((k1 : Int) * a) ((k1 : Int) * b)
        (sliceSegsX base (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))))) ∧
    (k1 < k2 →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 ++
      shiftSegs (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (k2 - k1 - 1)) ++
      shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX base (r2.scale (-((k2 : Int) * a)))).1) := by
  have hlt_lo : lo.cmp wTot = .lt := DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right lo xLen) hlt
  have hsp1 := splitSegsByX_expandAffineRepeatAux base a b reps wc wTot lo hwc hreps hwtot hlt_lo
  have hsp2 := splitSegsByX_expandAffineRepeatAux base a b reps wc wTot (lo.add xLen) hwc hreps hwtot hlt
  have hinv1 := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 lo none
  have hinv2 := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 (lo.add xLen) none
  dsimp only [findGeomCopy] at hsp1 hsp2 hinv1 hinv2 ⊢
  generalize hres1 : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 lo none = res1 at hsp1 hinv1 ⊢
  generalize hres2 : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 (lo.add xLen) none = res2 at hsp2 hinv2 ⊢
  rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩
  dsimp only at hsp1 hsp2 hinv1 hinv2 ⊢
  obtain ⟨hk1_lt, hr1_le, hsp1_eq⟩ := hsp1
  obtain ⟨hk2_lt, hr2_le, hsp2_eq⟩ := hsp2
  simp only [geomSumSpec, optAddPos] at hinv1 hinv2
  -- Prove `k1 ≤ k2`: if `k2 < k1`, then `lo + xLen ≤ geomSum(k2 + 1) ≤ geomSum(k1) < lo`, contradiction!
  have hgeom_mono : ∀ m1 m2 (d1 d2 : DyadPos), m1 < m2 → geomSumSpec wc a m1 = some d1 → geomSumSpec wc a m2 = some d2 → d1.cmp d2 = .lt := by
    intro m1 m2 d1 d2 hltm h1 h2
    rw [show m2 = m1 + (m2 - m1) by omega, geomSumSpec_add, h1] at h2
    obtain ⟨dR, hdR⟩ := geomSumSpec_some_of_pos wc a (n := m2 - m1) (by omega)
    rw [hdR] at h2; simp only [optScalePos, optAddPos, Option.some.injEq] at h2
    rw [← h2]; exact DyadPos.cmp_lt_add_right d1 _
  have hgeom_le : ∀ m1 m2 (d1 d2 : DyadPos), m1 ≤ m2 → geomSumSpec wc a m1 = some d1 → geomSumSpec wc a m2 = some d2 → d1.cmp d2 ≠ .gt := by
    intro m1 m2 d1 d2 hlem h1 h2
    by_cases he : m1 = m2
    · subst he; rw [h1] at h2; injection h2 with hEq; subst hEq; rw [DyadPos.cmp_self_eq]; intro c; cases c
    · rw [hgeom_mono m1 m2 d1 d2 (by omega) h1 h2]; intro c; cases c
  have hlt_lo_end : lo.cmp (lo.add xLen) = .lt := DyadPos.cmp_lt_add_right lo xLen
  have hk_le : k1 ≤ k2 := by
    by_cases hle : k1 ≤ k2
    · exact hle
    · exfalso
      have hk2_lt_k1 : k2 + 1 ≤ k1 := by omega
      obtain ⟨d1, hd1⟩ := geomSumSpec_some_of_pos wc a (n := k1) (by omega)
      obtain ⟨d2, hd2⟩ := geomSumSpec_some_of_pos wc a (n := k2 + 1) (by omega)
      have hlo_gt_d1 : d1.cmp lo = .lt := by
        rw [hd1] at hinv1; simp only [Option.some.injEq] at hinv1
        rw [← hinv1]; exact DyadPos.cmp_lt_add_right d1 r1
      have hend_le_d2 : (lo.add xLen).cmp d2 ≠ .gt := by
        cases hk2z : k2 with
        | zero =>
          subst hk2z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv2 hd2
          simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr2_le hd2
          rw [← hinv2, ← hd2]; exact hr2_le
        | succ m2 =>
          obtain ⟨d2', hd2'⟩ := geomSumSpec_some_of_pos wc a (n := m2 + 1) (by omega)
          rw [hk2z] at hinv2 hd2; rw [hd2'] at hinv2
          rw [show geomSumSpec wc a (m2 + 1 + 1) = optAddPos (geomSumSpec wc a (m2 + 1)) (some (wc.scale (((m2 + 1 : Nat) : Int) * a))) from rfl, hd2'] at hd2
          simp only [optAddPos, Option.some.injEq] at hinv2 hd2
          rw [← hinv2, ← hd2, DyadPos.cmp_add_left, ← hk2z]; exact hr2_le
      have h1 := DyadPos.cmp_le_lt_trans (hgeom_le (k2 + 1) k1 d2 d1 hk2_lt_k1 hd2 hd1) hlo_gt_d1
      have h2 := DyadPos.cmp_lt_trans h1 hlt_lo_end
      exact hend_le_d2 (DyadPos.cmp_flip_lt_gt h2)
  have hwtot_ar : segsOptWidth (expandAffineRepeatAux base a b 0 reps) = some wTot := by
    rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwtot]; simp [optScalePos, DyadPos.scale_zero]
  have hslice_eq : sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      (splitSegsByX (splitSegsByX (expandAffineRepeatAux base a b 0 reps) (lo.add xLen)).1 lo).2 := by
    have hw2 := (segsOptWidth_splitSegsByX _ lo wTot hwtot_ar).2.1 hlt_lo
    have hlt_rem : xLen.cmp (wTot.sub lo) = .lt := by
      have hs : lo.add (wTot.sub lo) = wTot := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hlt
    simp only [sliceSegsX, cutPrefixByX_of_le hw2 (by rw [hlt_rem]; intro c; cases c)]
    exact (splitSegsByX_slice_eq _ lo xLen).1.symm
  refine ⟨hk_le, hk2_lt, hr1_le, hr2_le, ?_, ?_⟩
  · intro heqk; subst heqk
    have hr12 : r1.add xLen = r2 := by
      cases hk1z : k1 with
      | zero =>
        subst hk1z; simp only [geomSumSpec, Option.some.injEq] at hinv1 hinv2
        rw [hinv1, hinv2]
      | succ m =>
        obtain ⟨dP, hdP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
        rw [hk1z] at hinv1 hinv2; rw [hdP] at hinv1 hinv2
        simp only [Option.some.injEq] at hinv1 hinv2
        apply DyadPos.add_left_cancel (a := dP)
        rw [← DyadPos.add_assoc, hinv1, hinv2]
    have hr1_lt_r2 : r1.cmp r2 = .lt := by rw [← hr12]; exact DyadPos.cmp_lt_add_right r1 xLen
    have hr2_sub : r2.sub r1 = xLen := by rw [← hr12]; exact DyadPos.add_sub_left r1 xLen
    refine ⟨hr1_lt_r2, hr2_sub, ?_⟩
    rw [hslice_eq, hsp2_eq]; dsimp only
    have hsp_inner : (splitSegsByX (shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r2.scale (-((k1 : Int) * a)))).1) r1).2 =
        shiftSegs ((k1 : Int) * a) ((k1 : Int) * b)
          (sliceSegsX base (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))) := by
      rw [splitSegsByX_shiftSegs]; dsimp only; congr 1
      have hsc_add : (r1.scale (-((k1 : Int) * a))).add (xLen.scale (-((k1 : Int) * a))) = r2.scale (-((k1 : Int) * a)) := by
        rw [← DyadPos.scale_add, hr12]
      rw [← hsc_add, (splitSegsByX_slice_eq base _ _).1]
      have hlt_r1_w : (r1.scale (-((k1 : Int) * a))).cmp wc = .lt := by
        have h1 := DyadPos.cmp_lt_le_trans hr1_lt_r2 hr2_le
        have hsc := DyadPos.cmp_scale r1 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
        rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
        rw [hsc]; exact h1
      have hw_rem := (segsOptWidth_splitSegsByX base (r1.scale (-((k1 : Int) * a))) wc hwc).2.1 hlt_r1_w
      have hle_x : (xLen.scale (-((k1 : Int) * a))).cmp (wc.sub (r1.scale (-((k1 : Int) * a)))) ≠ .gt := by
        have hs : (r1.scale (-((k1 : Int) * a))).add (wc.sub (r1.scale (-((k1 : Int) * a)))) = wc := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_r1_w)
        rw [← DyadPos.cmp_add_left (r1.scale (-((k1 : Int) * a))) _ _, hs, hsc_add]
        have hsc := DyadPos.cmp_scale r2 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
        rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
        rw [hsc]; exact hr2_le
      exact (cutPrefixByX_of_le hw_rem hle_x).symm
    cases hk1z : k1 with
    | zero =>
      subst hk1z; simp only [geomSumSpec, Option.some.injEq] at hinv1
      simp only [expandAffineRepeatAux, List.nil_append, hinv1] at hsp_inner ⊢; exact hsp_inner
    | succ m =>
      obtain ⟨dP, hdP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hk1z] at hinv1; rw [hdP] at hinv1; simp only [Option.some.injEq] at hinv1
      have hwdP : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some dP := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hdP]; simp [optScalePos, DyadPos.scale_zero]
      have happ := splitSegsByX_append (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) (splitSegsByX base (r2.scale (-(((m + 1 : Nat) : Int) * a)))).1) lo
      rw [hwdP] at happ; dsimp only at happ
      have hgt_lo : lo.cmp dP = .gt := by rw [← hinv1]; exact DyadPos.cmp_gt_add_left dP r1
      have hsub_lo : lo.sub dP = r1 := by rw [← hinv1]; exact DyadPos.add_sub_left dP r1
      rw [hgt_lo, hsub_lo] at happ; rw [hk1z] at hsp_inner; rw [happ]; exact hsp_inner
  · intro hlt_k
    rw [hslice_eq, hsp2_eq]; dsimp only
    obtain ⟨wK2, hwK2⟩ := geomSumSpec_some_of_pos wc a (n := k2) (by omega)
    have hwk2_ar : segsOptWidth (expandAffineRepeatAux base a b 0 k2) = some wK2 := by
      rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwK2]; simp [optScalePos, DyadPos.scale_zero]
    have hlo_le_wK2 : lo.cmp wK2 ≠ .gt := by
      obtain ⟨wK1s, hwK1s⟩ := geomSumSpec_some_of_pos wc a (n := k1 + 1) (by omega)
      have hlo_le_k1s : lo.cmp wK1s ≠ .gt := by
        cases hk1z : k1 with
        | zero =>
          subst hk1z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK1s
          simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr1_le hwK1s
          rw [← hinv1, ← hwK1s]; exact hr1_le
        | succ m1 =>
          obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
          rw [hk1z] at hinv1 hwK1s; rw [hd1'] at hinv1
          rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK1s
          simp only [optAddPos, Option.some.injEq] at hinv1 hwK1s
          rw [← hinv1, ← hwK1s, DyadPos.cmp_add_left, ← hk1z]; exact hr1_le
      exact DyadPos.cmp_le_trans hlo_le_k1s (hgeom_le (k1 + 1) k2 wK1s wK2 (by omega) hwK1s hwK2)
    have happ := splitSegsByX_append (expandAffineRepeatAux base a b 0 k2)
      (shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX base (r2.scale (-((k2 : Int) * a)))).1) lo
    rw [hwk2_ar] at happ; dsimp only at happ
    cases hlo_k2 : lo.cmp wK2 with
    | gt => exact absurd hlo_k2 hlo_le_wK2
    | eq =>
      rw [hlo_k2] at happ; rw [happ]; dsimp only
      have hlo_eq_wK2 := (DyadPos.cmp_eq_iff lo wK2).mp hlo_k2
      have hk2_eq : k2 = k1 + 1 := by
        by_cases he : k2 = k1 + 1
        · exact he
        · exfalso
          obtain ⟨wK1s, hwK1s⟩ := geomSumSpec_some_of_pos wc a (n := k1 + 1) (by omega)
          have hlt_w := hgeom_mono (k1 + 1) k2 wK1s wK2 (by omega) hwK1s hwK2
          have hlo_le_k1s : lo.cmp wK1s ≠ .gt := by
            cases hk1z : k1 with
            | zero =>
              subst hk1z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK1s
              simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr1_le hwK1s
              rw [← hinv1, ← hwK1s]; exact hr1_le
            | succ m1 =>
              obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
              rw [hk1z] at hinv1 hwK1s; rw [hd1'] at hinv1
              rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK1s
              simp only [optAddPos, Option.some.injEq] at hinv1 hwK1s
              rw [← hinv1, ← hwK1s, DyadPos.cmp_add_left, ← hk1z]; exact hr1_le
          have hlt2 := DyadPos.cmp_le_lt_trans hlo_le_k1s hlt_w
          rw [hlo_eq_wK2, DyadPos.cmp_self_eq] at hlt2; cases hlt2
      have hr1_eq : r1 = wc.scale ((k1 : Int) * a) := by
        cases hk1z : k1 with
        | zero =>
          subst hk1z; rw [hk2_eq] at hwK2
          simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK2
          rw [hinv1, hlo_eq_wK2, ← hwK2]
        | succ m1 =>
          obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
          rw [hk2_eq, hk1z] at hwK2; rw [hk1z] at hinv1; rw [hd1'] at hinv1
          rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK2
          simp only [optAddPos, Option.some.injEq] at hinv1 hwK2
          apply DyadPos.add_left_cancel (a := d1'); rw [hinv1, hlo_eq_wK2, ← hwK2]
      have hge1 : (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 = [] := by
        have hsc : r1.scale (-((k1 : Int) * a)) = wc := by
          rw [hr1_eq, DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero]
        rw [hsc]; have := (segsOptWidth_splitSegsByX base wc wc hwc).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
        rw [this]
      rw [hge1, show k2 - k1 - 1 = 0 by omega]; simp [shiftSegs, expandAffineRepeatAux]
    | lt =>
      rw [hlo_k2] at happ; rw [happ]; dsimp only
      have hsplit_ar : expandAffineRepeatAux base a b 0 reps =
          expandAffineRepeatAux base a b 0 k2 ++ expandAffineRepeatAux base a b k2 (reps - k2) := by
        conv => lhs; rw [show reps = k2 + (reps - k2) by omega, expandAffineRepeatAux_split]; simp
      have happ_r := splitSegsByX_append (expandAffineRepeatAux base a b 0 k2) (expandAffineRepeatAux base a b k2 (reps - k2)) lo
      rw [hwk2_ar] at happ_r; dsimp only at happ_r; rw [hlo_k2, ← hsplit_ar, hsp1_eq] at happ_r
      have h2eq : (splitSegsByX (expandAffineRepeatAux base a b 0 k2) lo).2 ++ expandAffineRepeatAux base a b k2 (reps - k2) =
          (shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 ++
           shiftSegs (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (k2 - k1 - 1))) ++
          expandAffineRepeatAux base a b k2 (reps - k2) := by
        have htmp := congrArg Prod.snd happ_r; dsimp only at htmp
        rw [← htmp, List.append_assoc]; congr 1
        rw [shiftSegs_expandAffineRepeatAux_offset, shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero, Nat.add_zero]
        conv => lhs; rw [show reps - k1 - 1 = (k2 - k1 - 1) + (reps - k2) by omega, expandAffineRepeatAux_split]
        rw [show k1 + 1 + (k2 - k1 - 1) = k2 by omega]
      have hcancel := List.append_cancel_right h2eq
      rw [hcancel]

-- =============================================================================
-- Part 1B: Compressed `sliceRuleByXAux`, `extractSliceXGlobal`, & Symmetric `compSegSLP_sym`
-- =============================================================================

def sliceRuleByXAux (origRules : List SegRule) (spans : List (Option DyadPos × Option DyadPos)) :
    Nat → List SegRule → Nat → Option DyadPos → DyadPos → List SegRule × Nat
  | 0, cur, idx, _, _ => (cur, idx)
  | fuel + 1, cur, idx, xLo, xLen =>
    match spans[idx]? with
    | some (some wTot, _) =>
      match xLo with
      | none =>
        match xLen.cmp wTot with
        | .lt =>
          let (cur1, lIdx, _) := splitRuleByXAux origRules spans (fuel + 1) cur idx xLen
          (cur1, lIdx)
        | _ => (cur, idx)
      | some lo =>
        match (lo.add xLen).cmp wTot with
        | .lt =>
          match origRules[idx]? with
          | some (.single s) =>
            (cur ++ [.single ⟨xLen, s.logSlope⟩], cur.length)
          | some (.geomRun dx0 a s0 b len) =>
            if len = 0 then (cur, idx)
            else
              let (k1, r1, _) := findGeomCopy dx0 dx0 a 0 len lo none
              let (k2, r2, _) := findGeomCopy dx0 dx0 a 0 len (lo.add xLen) none
              if k1 = k2 then
                (cur ++ [.single ⟨xLen, s0 + (k1 : Int) * b⟩], cur.length)
              else
                let n := cur.length
                let leftR : SegRule :=
                  match r1.cmp (dx0.scale ((k1 : Int) * a)) with
                  | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
                  | _ => .empty
                let midR : SegRule :=
                  .geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                           (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)
                let rightR : SegRule := .single ⟨r2, s0 + (k2 : Int) * b⟩
                (cur ++ [leftR, midR, rightR, .cat n (n + 1), .cat (n + 3) (n + 2)], n + 4)
          | some (.shift c da db) =>
            let (cur1, subIdx) := sliceRuleByXAux origRules spans fuel cur c (some (lo.scale (-da))) (xLen.scale (-da))
            (cur1 ++ [.shift subIdx da db], cur1.length)
          | some (.repeat c reps) =>
            if reps = 0 then (cur, idx)
            else
              match spans[c]? with
              | some (some wc, _) =>
                let (k1, r1, _) := findGeomCopy wc wc 0 0 reps lo none
                let (k2, r2, _) := findGeomCopy wc wc 0 0 reps (lo.add xLen) none
                if k1 = k2 then
                  sliceRuleByXAux origRules spans fuel cur c (some r1) xLen
                else
                  let p1 : List SegRule × Nat :=
                    match r1.cmp wc with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel cur c r1
                      (x.1, x.2.2)
                    | _ => (cur ++ [.empty], cur.length)
                  let p2 : List SegRule × Nat :=
                    match r2.cmp wc with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel p1.1 c r2
                      (x.1, x.2.1)
                    | _ => (p1.1, c)
                  let n := p2.1.length
                  (p2.1 ++ [.repeat c (k2 - k1 - 1), .cat p1.2 n, .cat (n + 1) p2.2], n + 2)
              | _ => (cur, idx)
          | some (.affineRepeat c a b reps) =>
            if reps = 0 then (cur, idx)
            else
              match spans[c]? with
              | some (some wc, _) =>
                let (k1, r1, _) := findGeomCopy wc wc a 0 reps lo none
                let (k2, r2, _) := findGeomCopy wc wc a 0 reps (lo.add xLen) none
                if k1 = k2 then
                  let (cur1, subIdx) :=
                    sliceRuleByXAux origRules spans fuel cur c (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))
                  (cur1 ++ [.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)], cur1.length)
                else
                  let p1 : List SegRule × Nat :=
                    match r1.cmp (wc.scale ((k1 : Int) * a)) with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel cur c (r1.scale (-((k1 : Int) * a)))
                      (x.1 ++ [.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                    | _ => (cur ++ [.empty], cur.length)
                  let p2 : List SegRule × Nat :=
                    match r2.cmp (wc.scale ((k2 : Int) * a)) with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel p1.1 c (r2.scale (-((k2 : Int) * a)))
                      (x.1 ++ [.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                    | _ => (p1.1 ++ [.shift c ((k2 : Int) * a) ((k2 : Int) * b)], p1.1.length)
                  let n := p2.1.length
                  (p2.1 ++ [.affineRepeat c a b (k2 - k1 - 1),
                            .shift n (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b),
                            .cat p1.2 (n + 1), .cat (n + 2) p2.2], n + 3)
              | _ => (cur, idx)
          | some (.cat l r) =>
            match spans[l]? with
            | some (none, _) => sliceRuleByXAux origRules spans fuel cur r (some lo) xLen
            | some (some wl, _) =>
              match (lo.add xLen).cmp wl with
              | .lt | .eq => sliceRuleByXAux origRules spans fuel cur l (some lo) xLen
              | .gt =>
                match lo.cmp wl with
                | .gt => sliceRuleByXAux origRules spans fuel cur r (some (lo.sub wl)) xLen
                | .eq =>
                  let (cur1, rL, _) := splitRuleByXAux origRules spans fuel cur r xLen
                  (cur1, rL)
                | .lt =>
                  let (cur1, _, lR) := splitRuleByXAux origRules spans fuel cur l lo
                  let (cur2, rL, _) := splitRuleByXAux origRules spans fuel cur1 r ((lo.add xLen).sub wl)
                  (cur2 ++ [.cat lR rL], cur2.length)
            | _ => (cur, idx)
          | _ => (cur, idx)
        | _ =>
          let (cur1, _, rIdx) := splitRuleByXAux origRules spans (fuel + 1) cur idx lo
          (cur1, rIdx)
    | _ => (cur, idx)

theorem sliceRuleByXAux_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules)
    (fuel : Nat) :
    ∀ (cur : List SegRule) (idx : Nat) (xLo : Option DyadPos) (xLen W : DyadPos),
      (∃ ext, cur = origRules ++ ext) →
      SegRulesWF cur →
      idx < origRules.length →
      idx < fuel →
      segsOptWidth (expandRule origRules idx) = some W →
      (optAddRight xLo xLen).cmp W ≠ .gt →
      let res := sliceRuleByXAux origRules (buildSpans origRules) fuel cur idx xLo xLen
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2 < res.1.length ∧
      expandRule res.1 res.2 = sliceSegsX (expandRule origRules idx) xLo xLen ∧
      res.1.length ≤ cur.length + 14 * (ruleDepth origRules idx + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur idx xLo xLen W hpre hwfC hi hf hw hle
    have hcur_len : origRules.length ≤ cur.length := by rcases hpre with ⟨ext, rfl⟩; simp
    have hget : origRules[idx]? = some origRules[idx] := List.getElem?_eq_getElem hi
    dsimp only [sliceRuleByXAux]
    rw [hsp.2 idx hi, hw]; dsimp only
    cases xLo with
    | none =>
      dsimp only [optAddRight] at hle ⊢
      cases hcmp : xLen.cmp W with
      | gt => exact absurd hcmp hle
      | eq =>
        dsimp only
        have hxEq : xLen = W := (DyadPos.cmp_eq_iff xLen W).mp hcmp
        have hexp : expandRule cur idx = expandRule origRules idx := by
          rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 idx hi
        refine ⟨⟨[], by simp⟩, hwfC, Nat.le_refl _, by omega, ?_, by omega⟩
        rw [hexp, hxEq, sliceSegsX_full hw]
      | lt =>
        dsimp only
        have hspl := splitRuleByXAux_spec origRules hwfO (fuel + 1) cur idx xLen W hpre hwfC hi hf hw hcmp
        dsimp only at hspl ⊢
        generalize hs : splitRuleByXAux origRules (buildSpans origRules) (fuel + 1) cur idx xLen = res1 at hspl ⊢
        rcases res1 with ⟨cur1, lIdx, rIdx⟩; dsimp only at hspl ⊢
        obtain ⟨hpre1, hwf1, hmax1, hl1, _, hexpL, _, hlen1⟩ := hspl
        refine ⟨hpre1, hwf1, hmax1, hl1, ?_, by omega⟩
        rw [hexpL]; exact (cutPrefixByX_of_le hw hle).symm
    | some lo =>
      dsimp only [optAddRight] at hle ⊢
      cases hEnd : (lo.add xLen).cmp W with
      | gt => exact absurd hEnd hle
      | eq =>
        dsimp only
        have hEndEq : lo.add xLen = W := (DyadPos.cmp_eq_iff _ _).mp hEnd
        have hlt_lo : lo.cmp W = .lt := by rw [← hEndEq]; exact DyadPos.cmp_lt_add_right lo xLen
        have hspl := splitRuleByXAux_spec origRules hwfO (fuel + 1) cur idx lo W hpre hwfC hi hf hw hlt_lo
        dsimp only at hspl ⊢
        generalize hs : splitRuleByXAux origRules (buildSpans origRules) (fuel + 1) cur idx lo = res1 at hspl ⊢
        rcases res1 with ⟨cur1, lIdx, rIdx⟩; dsimp only at hspl ⊢
        obtain ⟨hpre1, hwf1, hmax1, _, hr1, _, hexpR, hlen1⟩ := hspl
        refine ⟨hpre1, hwf1, hmax1, hr1, ?_, by omega⟩
        rw [hexpR]
        have hwR := (segsOptWidth_splitSegsByX (expandRule origRules idx) lo W hw).2.1 hlt_lo
        have hsub : W.sub lo = xLen := by rw [← hEndEq]; exact DyadPos.add_sub_left lo xLen
        rw [hsub] at hwR
        exact (cutPrefixByX_full hwR).symm
      | lt =>
        dsimp only; rw [hget]
        have hrwf := hwfO idx hi
        have hdep := ruleDepth_eq_of_wf hwfO hi
        have hexp := expandRule_eq_of_wf hwfO hi
        have hM_idx : origRules[idx].repsOf ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
          rcases hpre with ⟨ext, rfl⟩
          exact foldl_max_mem (origRules ++ ext) 1 _ (List.mem_append_left ext (List.getElem_mem hi))
        cases hr : origRules[idx]'hi with
        | empty => rw [hr] at hexp; dsimp only at hexp; rw [hexp] at hw; cases hw
        | single s =>
          rw [hr] at hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          rw [hexp] at hw ⊢
          have hsW : s.dx = W := by simp [segsOptWidth, optAddPos] at hw; exact hw
          subst hsW
          have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur [SegRule.single ⟨xLen, s.logSlope⟩] (fun r hr' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
          have hg0 : (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩])[cur.length]? = some (.single ⟨xLen, s.logSlope⟩) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨⟨[SegRule.single ⟨xLen, s.logSlope⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hlt_lo : lo.cmp s.dx = .lt := DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right lo xLen) hEnd
          have hlt_x : xLen.cmp (s.dx.sub lo) = .lt := by
            have hs : lo.add (s.dx.sub lo) = s.dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          simp only [sliceSegsX, splitSegsByX, hlt_lo, cutPrefixByX, segsOptWidth, optAddPos, hlt_x]
        | geomRun dx0 a s0 b len =>
          rw [hr] at hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          rw [hexp] at hw ⊢
          have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
          simp only [hlen_ne, ↓reduceIte]
          rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
          have hwtot : geomSumSpec dx0 a len = some W := by
            rw [segsOptWidth_expandAffineRepeatAux] at hw
            simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
            cases hg : geomSumSpec dx0 a len with
            | none => rw [hg] at hw; cases hw
            | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
          have htc := sliceSegsX_expandAffineRepeatAux_twoCuts [⟨dx0, s0⟩] a b len dx0 W lo xLen rfl (by omega) hwtot hEnd
          dsimp only at htc ⊢
          generalize hres1 : findGeomCopy dx0 dx0 a 0 len lo none = res1 at htc ⊢
          generalize hres2 : findGeomCopy dx0 dx0 a 0 len (lo.add xLen) none = res2 at htc ⊢
          rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
          obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
          have h1 := foldl_max_ge cur 1
          by_cases heqk : k1 = k2
          · simp only [heqk, ↓reduceIte]
            obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame heqk
            let extra : List SegRule := [.single ⟨xLen, s0 + (k2 : Int) * b⟩]
            have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; trivial)
            have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
            have hg0 : (cur ++ extra)[cur.length]? = some (.single ⟨xLen, s0 + (k2 : Int) * b⟩) := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [hslice, heqk]
            have hlt_r1 : (r1.scale (-((k2 : Int) * a))).cmp dx0 = .lt := by
              have hlt1 := DyadPos.cmp_lt_le_trans hr1_lt_r2 hr2_le
              have hsc := DyadPos.cmp_scale r1 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
              rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hlt1
            have hle_x : (xLen.scale (-((k2 : Int) * a))).cmp (dx0.sub (r1.scale (-((k2 : Int) * a)))) ≠ .gt := by
              have hs1 : (r1.scale (-((k2 : Int) * a))).add (dx0.sub (r1.scale (-((k2 : Int) * a)))) = dx0 := by
                rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_r1)
              have hs2 : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
              rw [← DyadPos.cmp_add_left (r1.scale (-((k2 : Int) * a))) _ _, hs1, ← DyadPos.scale_add, hs2]
              have hsc := DyadPos.cmp_scale r2 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
              rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hr2_le
            have hsc_x : (xLen.scale (-((k2 : Int) * a))).scale ((k2 : Int) * a) = xLen := by
              rw [DyadPos.scale_add_exp, show -((k2 : Int) * a) + (k2 : Int) * a = 0 by omega, DyadPos.scale_zero]
            simp only [sliceSegsX, splitSegsByX, hlt_r1, cutPrefixByX, segsOptWidth, optAddPos]
            cases hxc : (xLen.scale (-((k2 : Int) * a))).cmp (dx0.sub (r1.scale (-((k2 : Int) * a)))) with
            | gt => exact absurd hxc hle_x
            | lt =>
              simp only [shiftSegs, List.map_cons, List.map_nil, hsc_x]
            | eq =>
              have heq_x := (DyadPos.cmp_eq_iff _ _).mp hxc
              simp only [shiftSegs, List.map_cons, List.map_nil, ← heq_x, hsc_x]
          · simp only [heqk, ↓reduceIte]
            have hlt_k : k1 < k2 := by omega
            have hslice := hdiff hlt_k
            let n := cur.length
            let leftR : SegRule :=
              match r1.cmp (dx0.scale ((k1 : Int) * a)) with
              | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
              | _ => .empty
            let midR : SegRule :=
              .geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                       (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)
            let rightR : SegRule := .single ⟨r2, s0 + (k2 : Int) * b⟩
            let extra : List SegRule := [leftR, midR, rightR, .cat n (n + 1), .cat (n + 3) (n + 2)]
            have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by simp [extra] at hj; omega) with
                rfl | rfl | rfl | rfl | rfl
              · dsimp only [extra, List.getElem_cons_zero, leftR]; cases r1.cmp (dx0.scale ((k1 : Int) * a)) <;> trivial
              · trivial
              · trivial
              · simp [extra, SegRule.wf, n]
              · simp [extra, SegRule.wf, n])
            have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                rcases hr' with rfl | rfl | rfl | rfl | rfl
                · dsimp only [leftR]; cases r1.cmp (dx0.scale ((k1 : Int) * a)) <;> exact h1
                · exact Nat.le_trans (show k2 - k1 - 1 ≤ len by omega) hM_idx
                · exact h1
                · exact h1
                · exact h1)
            have hg : ∀ j < 5, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
              rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
            refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
            rw [hslice]
            rw [expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
            have h0 : (cur ++ extra)[n]? = some leftR := by
              have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
            have h1g : (cur ++ extra)[n + 1]? = some (SegRule.geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)) := hg 1 (by omega)
            have h2g : (cur ++ extra)[n + 2]? = some (SegRule.single ⟨r2, s0 + (k2 : Int) * b⟩) := hg 2 (by omega)
            rw [expandRule_eq_of_getElem? hwf' h1g, expandRule_eq_of_getElem? hwf' h2g]; dsimp only
            congr 1
            · congr 1
              · have hsc1 : (r1.scale (-((k1 : Int) * a))).cmp dx0 = r1.cmp (dx0.scale ((k1 : Int) * a)) := by
                  have h := DyadPos.cmp_scale r1 (dx0.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                  rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
                have hleft_eq : leftR = match r1.cmp (dx0.scale ((k1 : Int) * a)) with
                    | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
                    | _ => .empty := rfl
                cases hc1 : r1.cmp (dx0.scale ((k1 : Int) * a)) with
                | gt => exact absurd hc1 hr1_le
                | eq =>
                  rw [hc1] at hleft_eq; dsimp only at hleft_eq
                  rw [hleft_eq] at h0
                  rw [expandRule_eq_of_getElem? hwf' h0]; simp [splitSegsByX, hsc1, hc1, shiftSegs]
                | lt =>
                  rw [hc1] at hleft_eq; dsimp only at hleft_eq
                  rw [hleft_eq] at h0
                  rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
                  simp only [splitSegsByX, hsc1, hc1, shiftSegs, List.map_cons, List.map_nil]
                  congr 1; congr 1
                  have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt (by rw [hsc1]; exact hc1)) ((k1 : Int) * a)
                  rw [DyadPos.scale_add_exp, show -((k1 : Int) * a) + (k1 : Int) * a = 0 by omega, DyadPos.scale_zero] at hsub
                  exact hsub
              · rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
                    shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
            · have hsc2 : (r2.scale (-((k2 : Int) * a))).cmp dx0 = r2.cmp (dx0.scale ((k2 : Int) * a)) := by
                have h := DyadPos.cmp_scale r2 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              cases hc2 : r2.cmp (dx0.scale ((k2 : Int) * a)) with
              | gt => exact absurd hc2 hr2_le
              | lt =>
                simp only [splitSegsByX, hsc2, hc2, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp,
                           show -((k2 : Int) * a) + (k2 : Int) * a = 0 by omega, DyadPos.scale_zero]
              | eq =>
                have hr2_eq := (DyadPos.cmp_eq_iff _ _).mp hc2
                have hsp2 : (splitSegsByX [⟨dx0, s0⟩] (r2.scale (-((k2 : Int) * a)))).1 = [⟨dx0, s0⟩] := by
                  simp only [splitSegsByX, hsc2, hc2]
                rw [hsp2]; simp only [shiftSegs, List.map_cons, List.map_nil, hr2_eq]
        | shift c da db =>
          rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [segsOptWidth_shiftSegs] at hw
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [hwc] at hw; cases hw
          | some wc =>
            rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
            have hle_c : (optAddRight (some (lo.scale (-da))) (xLen.scale (-da))).cmp wc ≠ .gt := by
              dsimp only [optAddRight]; rw [← DyadPos.scale_add]
              have hsc := DyadPos.cmp_scale (lo.add xLen) (wc.scale da) (-da)
              rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hle
            have hrec := ih cur c (some (lo.scale (-da))) (xLen.scale (-da)) wc hpre hwfC (by omega) (by omega) hwc hle_c
            dsimp only at hrec ⊢
            generalize hsub : sliceRuleByXAux origRules (buildSpans origRules) fuel cur c (some (lo.scale (-da))) (xLen.scale (-da)) = res1 at hrec ⊢
            rcases res1 with ⟨cur1, subIdx⟩; dsimp only at hrec ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsub_lt, hexpSub, hlen1⟩ := hrec
            let extra : List SegRule := [.shift subIdx da db]
            have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; simp [extra, SegRule.wf]; omega)
            have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur1 extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
            have hg0 : (cur1 ++ extra)[cur1.length]? = some (.shift subIdx da db) := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                    by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra subIdx hsub_lt, hexpSub]
            exact (sliceSegsX_shiftSegs da db (expandRule origRules c) (some lo) xLen wc hwc hle).symm
        | «repeat» c reps =>
          rw [hr] at hrwf hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only
            have hwtot : geomSumSpec wc 0 reps = some W := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
            have htc := sliceSegsX_expandAffineRepeatAux_twoCuts (expandRule origRules c) 0 0 reps wc W lo xLen hwc (by omega) hwtot hEnd
            dsimp only at htc ⊢
            generalize hres1 : findGeomCopy wc wc 0 0 reps lo none = res1 at htc ⊢
            generalize hres2 : findGeomCopy wc wc 0 0 reps (lo.add xLen) none = res2 at htc ⊢
            rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
            simp only [Int.mul_zero, Int.neg_zero, DyadPos.scale_zero, shiftSegs_zero] at htc
            obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
            by_cases heqk : k1 = k2
            · simp only [heqk, ↓reduceIte]
              obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame heqk
              have hle_c : (optAddRight (some r1) xLen).cmp wc ≠ .gt := by
                dsimp only [optAddRight]
                have hs : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
                rw [hs]; exact hr2_le
              have hrec := ih cur c (some r1) xLen wc hpre hwfC (by omega) (by omega) hwc hle_c
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hslice]; exact hrec.2.2.2.2.1, ?_⟩
              have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
            · simp only [heqk, ↓reduceIte]
              have hlt_k : k1 < k2 := by omega
              have hslice := hdiff hlt_k
              have hl_spec :
                  let p1 : List SegRule × Nat := match r1.cmp wc with
                            | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c r1; (x.1, x.2.2)
                            | _ => (cur ++ [SegRule.empty], cur.length)
                  (∃ e1, p1.1 = cur ++ e1) ∧ SegRulesWF p1.1 ∧
                  p1.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p1.2 < p1.1.length ∧
                  expandRule p1.1 p1.2 = (splitSegsByX (expandRule origRules c) r1).2 ∧
                  p1.1.length ≤ cur.length + 7 * (ruleDepth origRules c + 1) := by
                cases hc1 : r1.cmp wc with
                | gt => exact absurd hc1 hr1_le
                | lt =>
                  dsimp only
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur c r1 wc hpre hwfC (by omega) (by omega) hwc hc1
                  exact ⟨hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.2.1, hsp1.2.2.2.2.2.2.2⟩
                | eq =>
                  dsimp only
                  have hwf1 : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; trivial)
                  have hmax1 : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur [SegRule.empty] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
                  have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) r1 wc hwc).2.2 (by rw [hc1]; intro h; cases h)
                  refine ⟨⟨[SegRule.empty], rfl⟩, hwf1, hmax1, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf1 hg0, hge]
              dsimp only at hl_spec ⊢
              generalize hp1 : (match r1.cmp wc with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c r1; (x.1, x.2.2)
                | _ => (cur ++ [SegRule.empty], cur.length)) = p1 at hl_spec ⊢
              rcases p1 with ⟨cur1, lIdx⟩; dsimp only at hl_spec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl_lt1, hexpL1, hlen1⟩ := hl_spec
              have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
              have hr_spec :
                  let p2 : List SegRule × Nat := match r2.cmp wc with
                            | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c r2; (x.1, x.2.1)
                            | _ => (cur1, c)
                  (∃ e2, p2.1 = cur1 ++ e2) ∧ SegRulesWF p2.1 ∧
                  p2.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p2.2 < p2.1.length ∧
                  expandRule p2.1 p2.2 = (splitSegsByX (expandRule origRules c) r2).1 ∧
                  p2.1.length ≤ cur1.length + 7 * (ruleDepth origRules c + 1) := by
                cases hc2 : r2.cmp wc with
                | gt => exact absurd hc2 hr2_le
                | lt =>
                  dsimp only
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 c r2 wc hpre1 hwf1 (by omega) (by omega) hwc hc2
                  obtain ⟨a1, a2, a3, a4, _, a6, _, a8⟩ := hsp2
                  exact ⟨a1, a2, a3, a4, a6, a8⟩
                | eq =>
                  dsimp only
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) r2 wc hwc).2.2 (by rw [hc2]; intro h; cases h)
                  have hc_lt1 : c < cur1.length := by rcases hpre1 with ⟨e0, rfl⟩; simp; omega
                  have hexpC1 : expandRule cur1 c = expandRule origRules c := by
                    rcases hpre1 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
                  refine ⟨⟨[], by simp⟩, hwf1, Nat.le_refl _, hc_lt1, ?_, by omega⟩
                  rw [hexpC1, hge]
              dsimp only at hr_spec ⊢
              generalize hp2 : (match r2.cmp wc with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c r2; (x.1, x.2.1)
                | _ => (cur1, c)) = p2 at hr_spec ⊢
              rcases p2 with ⟨cur2, rIdx⟩; dsimp only at hr_spec ⊢
              obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hr_lt2, hexpR2, hlen2⟩ := hr_spec
              have hpre2 : ∃ ext, cur2 = origRules ++ ext := by rcases hpre1 with ⟨e0, rfl⟩; exact ⟨e0 ++ e2, by rw [he2, List.append_assoc]⟩
              have hc_lt2 : c < cur2.length := by rcases hpre2 with ⟨e0, rfl⟩; simp; omega
              have hl_lt2 : lIdx < cur2.length := by rw [he2]; simp; omega
              have hexpL2 : expandRule cur2 lIdx = (splitSegsByX (expandRule origRules c) r1).2 := by
                rw [he2, expandRule_append_prefix hwf1 e2 lIdx hl_lt1, hexpL1]
              have hexpC2 : expandRule cur2 c = expandRule origRules c := by
                rcases hpre2 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
              let n := cur2.length
              let extra : List SegRule := [.repeat c (k2 - k1 - 1), .cat lIdx n, .cat (n + 1) rIdx]
              have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp [extra] at hj; omega) with rfl | rfl | rfl <;>
                  (simp [extra, SegRule.wf, n]; try omega))
              have hM2 : reps ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := by
                rcases hpre2 with ⟨e0, rfl⟩
                have hm := foldl_max_mem (origRules ++ e0) 1 _ (List.mem_append_left e0 (List.getElem_mem hi))
                rw [hr] at hm; exact hm
              have h1_2 := foldl_max_ge cur2 1
              have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur2 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl | rfl
                  · exact Nat.le_trans (show k2 - k1 - 1 ≤ reps by omega) hM2
                  · exact h1_2
                  · exact h1_2)
              have hg : ∀ j < 3, (cur2 ++ extra)[n + j]? = extra[j]? := fun j _ => by
                rw [List.getElem?_append_right (by omega), show n + j - cur2.length = j by omega]
              refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, n, he2, he1, List.append_assoc]⟩, hwf',
                      Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                      by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice]
              rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
              have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
              rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
              rw [expandRule_append_prefix hwf2 extra lIdx hl_lt2, hexpL2,
                  expandRule_append_prefix hwf2 extra c hc_lt2, hexpC2,
                  expandRule_append_prefix hwf2 extra rIdx hr_lt2, hexpR2]
        | affineRepeat c a b reps =>
          rw [hr] at hrwf hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only
            have hwtot : geomSumSpec wc a reps = some W := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
            have htc := sliceSegsX_expandAffineRepeatAux_twoCuts (expandRule origRules c) a b reps wc W lo xLen hwc (by omega) hwtot hEnd
            dsimp only at htc ⊢
            generalize hres1 : findGeomCopy wc wc a 0 reps lo none = res1 at htc ⊢
            generalize hres2 : findGeomCopy wc wc a 0 reps (lo.add xLen) none = res2 at htc ⊢
            rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
            obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
            by_cases heqk : k1 = k2
            · subst heqk; simp only [↓reduceIte]
              obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame rfl
              have hle_c : (optAddRight (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))).cmp wc ≠ .gt := by
                dsimp only [optAddRight]; rw [← DyadPos.scale_add]
                have hs : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
                rw [hs]
                have hsc := DyadPos.cmp_scale r2 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
                rw [hsc]; exact hr2_le
              have hrec := ih cur c (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc hle_c
              dsimp only at hrec ⊢
              generalize hsub : sliceRuleByXAux origRules (buildSpans origRules) fuel cur c
                  (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))) = res1 at hrec ⊢
              rcases res1 with ⟨cur1, subIdx⟩; dsimp only at hrec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsub_lt, hexpSub, hlen1⟩ := hrec
              let extra : List SegRule := [.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)]
              have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
                have : j = 0 := by simp [extra] at hj; omega
                subst this; simp [extra, SegRule.wf]; omega)
              have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur1 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
              have hg0 : (cur1 ++ extra)[cur1.length]? = some (.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)) := by
                rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
              refine ⟨⟨e1 ++ extra, by simp only [extra, he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                      by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
              rw [expandRule_append_prefix hwf1 extra subIdx hsub_lt, hexpSub]
            · simp only [heqk, ↓reduceIte]
              have hlt_k : k1 < k2 := by omega
              have hslice := hdiff hlt_k
              have hsc1 : (r1.scale (-((k1 : Int) * a))).cmp wc = r1.cmp (wc.scale ((k1 : Int) * a)) := by
                have h := DyadPos.cmp_scale r1 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              have hsc2 : (r2.scale (-((k2 : Int) * a))).cmp wc = r2.cmp (wc.scale ((k2 : Int) * a)) := by
                have h := DyadPos.cmp_scale r2 (wc.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              have hl_spec :
                  let p1 : List SegRule × Nat := match r1.cmp (wc.scale ((k1 : Int) * a)) with
                            | .lt =>
                              let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a)))
                              (x.1 ++ [SegRule.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                            | _ => (cur ++ [SegRule.empty], cur.length)
                  (∃ e1, p1.1 = cur ++ e1) ∧ SegRulesWF p1.1 ∧
                  p1.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p1.2 < p1.1.length ∧
                  expandRule p1.1 p1.2 = shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a)))).2 ∧
                  p1.1.length ≤ cur.length + 7 * (ruleDepth origRules c + 1) + 1 := by
                cases hc1 : r1.cmp (wc.scale ((k1 : Int) * a)) with
                | gt => exact absurd hc1 hr1_le
                | lt =>
                  dsimp only
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur c (r1.scale (-((k1 : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc (by rw [hsc1]; exact hc1)
                  dsimp only at hsp1 ⊢
                  generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a))) = res1 at hsp1 ⊢
                  rcases res1 with ⟨c1, cl1, cr1⟩; dsimp only at hsp1 ⊢
                  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, hcr1, _, hexpR1, hlen1⟩ := hsp1
                  have hwf1' : SegRulesWF (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)]) := segRulesWF_append_extra hwf1 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax1' : (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ c1.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound c1 [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge c1 1)
                  have hg0 : (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)])[c1.length]? = some (SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  refine ⟨⟨e1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)], by simp only [he1, List.append_assoc]⟩, hwf1',
                          Nat.le_trans hmax1' hmax1, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf1' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf1 _ cr1 hcr1, hexpR1]
                | eq =>
                  dsimp only
                  have hwf1 : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; trivial)
                  have hmax1 : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur [SegRule.empty] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
                  have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a))) wc hwc).2.2
                    (by rw [hsc1, hc1]; intro h; cases h)
                  refine ⟨⟨[SegRule.empty], rfl⟩, hwf1, hmax1, by simp, ?_, by simp⟩
                  rw [expandRule_eq_of_getElem? hwf1 hg0, hge]; rfl
              dsimp only at hl_spec ⊢
              generalize hp1 : (match r1.cmp (wc.scale ((k1 : Int) * a)) with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a)))
                         (x.1 ++ [SegRule.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                | _ => (cur ++ [SegRule.empty], cur.length)) = p1 at hl_spec ⊢
              rcases p1 with ⟨cur1, lIdx⟩; dsimp only at hl_spec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl_lt1, hexpL1, hlen1⟩ := hl_spec
              have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
              have hr_spec :
                  let p2 : List SegRule × Nat := match r2.cmp (wc.scale ((k2 : Int) * a)) with
                            | .lt =>
                              let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a)))
                              (x.1 ++ [SegRule.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                            | _ => (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], cur1.length)
                  (∃ e2, p2.1 = cur1 ++ e2) ∧ SegRulesWF p2.1 ∧
                  p2.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p2.2 < p2.1.length ∧
                  expandRule p2.1 p2.2 = shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX (expandRule origRules c) (r2.scale (-((k2 : Int) * a)))).1 ∧
                  p2.1.length ≤ cur1.length + 7 * (ruleDepth origRules c + 1) + 1 := by
                cases hc2 : r2.cmp (wc.scale ((k2 : Int) * a)) with
                | gt => exact absurd hc2 hr2_le
                | lt =>
                  dsimp only
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 c (r2.scale (-((k2 : Int) * a))) wc hpre1 hwf1 (by omega) (by omega) hwc (by rw [hsc2]; exact hc2)
                  dsimp only at hsp2 ⊢
                  generalize hs2 : splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a))) = res2 at hsp2 ⊢
                  rcases res2 with ⟨c2, cl2, cr2⟩; dsimp only at hsp2 ⊢
                  obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hcl2, _, hexpL2, _, hlen2⟩ := hsp2
                  have hwf2' : SegRulesWF (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)]) := segRulesWF_append_extra hwf2 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax2' : (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ c2.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound c2 [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge c2 1)
                  have hg0 : (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)])[c2.length]? = some (SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  refine ⟨⟨e2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)], by simp only [he2, List.append_assoc]⟩, hwf2',
                          Nat.le_trans hmax2' hmax2, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf2' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf2 _ cl2 hcl2, hexpL2]
                | eq =>
                  dsimp only
                  have hc_lt1 : c < cur1.length := by rcases hpre1 with ⟨e0, rfl⟩; simp; omega
                  have hexpC1 : expandRule cur1 c = expandRule origRules c := by
                    rcases hpre1 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
                  have hwf2 : SegRulesWF (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)]) := segRulesWF_append_extra hwf1 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax2 : (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur1 [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
                  have hg0 : (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)])[cur1.length]? = some (SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (r2.scale (-((k2 : Int) * a))) wc hwc).2.2
                    (by rw [hsc2, hc2]; intro h; cases h)
                  refine ⟨⟨[SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], rfl⟩, hwf2, hmax2, by simp, ?_, by simp⟩
                  rw [expandRule_eq_of_getElem? hwf2 hg0]; dsimp only
                  rw [expandRule_append_prefix hwf1 _ c hc_lt1, hexpC1, hge]
              dsimp only at hr_spec ⊢
              generalize hp2 : (match r2.cmp (wc.scale ((k2 : Int) * a)) with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a)))
                         (x.1 ++ [SegRule.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                | _ => (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], cur1.length)) = p2 at hr_spec ⊢
              rcases p2 with ⟨cur2, rIdx⟩; dsimp only at hr_spec ⊢
              obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hr_lt2, hexpR2, hlen2⟩ := hr_spec
              have hpre2 : ∃ ext, cur2 = origRules ++ ext := by rcases hpre1 with ⟨e0, rfl⟩; exact ⟨e0 ++ e2, by rw [he2, List.append_assoc]⟩
              have hc_lt2 : c < cur2.length := by rcases hpre2 with ⟨e0, rfl⟩; simp; omega
              have hl_lt2 : lIdx < cur2.length := by rw [he2]; simp; omega
              have hexpL2 : expandRule cur2 lIdx = shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a)))).2 := by
                rw [he2, expandRule_append_prefix hwf1 e2 lIdx hl_lt1, hexpL1]
              have hexpC2 : expandRule cur2 c = expandRule origRules c := by
                rcases hpre2 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
              let n := cur2.length
              let extra : List SegRule :=
                [ .affineRepeat c a b (k2 - k1 - 1),
                  .shift n (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b),
                  .cat lIdx (n + 1), .cat (n + 2) rIdx ]
              have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by simp [extra] at hj; omega) with rfl | rfl | rfl | rfl <;>
                  (simp [extra, SegRule.wf, n]; try omega))
              have hM2 : reps ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := by
                rcases hpre2 with ⟨e0, rfl⟩
                have hm := foldl_max_mem (origRules ++ e0) 1 _ (List.mem_append_left e0 (List.getElem_mem hi))
                rw [hr] at hm; exact hm
              have h1_2 := foldl_max_ge cur2 1
              have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur2 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl | rfl | rfl
                  · exact Nat.le_trans (show k2 - k1 - 1 ≤ reps by omega) hM2
                  · exact h1_2
                  · exact h1_2
                  · exact h1_2)
              have hg : ∀ j < 4, (cur2 ++ extra)[n + j]? = extra[j]? := fun j _ => by
                rw [List.getElem?_append_right (by omega), show n + j - cur2.length = j by omega]
              refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, n, he2, he1, List.append_assoc]⟩, hwf',
                      Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                      by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice]
              rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
              have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
              rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
              rw [expandRule_append_prefix hwf2 extra lIdx hl_lt2, hexpL2,
                  expandRule_append_prefix hwf2 extra c hc_lt2, hexpC2,
                  expandRule_append_prefix hwf2 extra rIdx hr_lt2, hexpR2]
        | cat l r =>
          rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [hsp.2 l (by omega)]
          cases hwl : segsOptWidth (expandRule origRules l) with
          | none =>
            dsimp only
            rw [(segsOptWidth_none_iff _).mp hwl, List.nil_append] at hw ⊢
            have hrec := ih cur r (some lo) xLen W hpre hwfC (by omega) (by omega) hw hle
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
          | some wl =>
            dsimp only
            have hcas := sliceSegsX_append_cases (expandRule origRules l) (expandRule origRules r) wl hwl (some lo) xLen
            dsimp only [optAddRight] at hcas
            cases hEw : (lo.add xLen).cmp wl with
            | lt | eq =>
              rw [hEw] at hcas; dsimp only at hcas ⊢
              have hrec := ih cur l (some lo) xLen wl hpre hwfC (by omega) (by omega) hwl (by dsimp only [optAddRight]; rw [hEw]; intro c; cases c)
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hcas]; exact hrec.2.2.2.2.1, ?_⟩
              have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
            | gt =>
              rw [hEw] at hcas; dsimp only at hcas ⊢
              rw [segsOptWidth_append, hwl] at hw
              cases hwr : segsOptWidth (expandRule origRules r) with
              | none =>
                exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                rw [hEw] at hEnd; cases hEnd
              | some wr =>
                rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                cases hlo_wl : lo.cmp wl with
                | gt =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hle_r : (optAddRight (some (lo.sub wl)) xLen).cmp wr ≠ .gt := by
                    dsimp only [optAddRight]
                    rw [← DyadPos.add_sub_right hlo_wl, DyadPos.cmp_sub_iff hEw, hEnd]; intro c; cases c
                  have hrec := ih cur r (some (lo.sub wl)) xLen wr hpre hwfC (by omega) (by omega) hwr hle_r
                  refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hcas]; exact hrec.2.2.2.2.1, ?_⟩
                  have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
                | eq =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hlo_eq : lo = wl := (DyadPos.cmp_eq_iff _ _).mp hlo_wl
                  have hlt_x : xLen.cmp wr = .lt := by
                    rw [← DyadPos.cmp_add_left wl xLen wr]; conv => lhs; arg 1; rw [← hlo_eq]
                    exact hEnd
                  have hspR := splitRuleByXAux_spec origRules hwfO fuel cur r xLen wr hpre hwfC (by omega) (by omega) hwr hlt_x
                  dsimp only at hspR ⊢
                  generalize hs : splitRuleByXAux origRules (buildSpans origRules) fuel cur r xLen = res1 at hspR ⊢
                  rcases res1 with ⟨cur1, rL, rR⟩; dsimp only at hspR ⊢
                  obtain ⟨hpre1, hwf1, hmax1, hrL, _, hexpL, _, hlen1⟩ := hspR
                  refine ⟨hpre1, hwf1, hmax1, hrL, ?_, by rw [hdep]; omega⟩
                  rw [hcas, hexpL]; exact (cutPrefixByX_of_le hwr (by rw [hlt_x]; intro c; cases c)).symm
                | lt =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur l lo wl hpre hwfC (by omega) (by omega) hwl hlo_wl
                  dsimp only at hsp1 ⊢
                  generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) fuel cur l lo = res1 at hsp1 ⊢
                  rcases res1 with ⟨cur1, lL, lR⟩; dsimp only at hsp1 ⊢
                  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, hlR, _, hexpLR, hlen1⟩ := hsp1
                  have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
                  have hlt_r : ((lo.add xLen).sub wl).cmp wr = .lt := by rw [DyadPos.cmp_sub_iff hEw]; exact hEnd
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 r ((lo.add xLen).sub wl) wr hpre1 hwf1 (by omega) (by omega) hwr hlt_r
                  dsimp only at hsp2 ⊢
                  generalize hs2 : splitRuleByXAux origRules (buildSpans origRules) fuel cur1 r ((lo.add xLen).sub wl) = res2 at hsp2 ⊢
                  rcases res2 with ⟨cur2, rL, rR⟩; dsimp only at hsp2 ⊢
                  obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hrL, _, hexpRL, _, hlen2⟩ := hsp2
                  have hlR_lt2 : lR < cur2.length := by rw [he2]; simp; omega
                  let extra : List SegRule := [.cat lR rL]
                  have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                    have : j = 0 := by simp [extra] at hj; omega
                    subst this; simp [extra, SegRule.wf]; omega)
                  have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur2 extra (fun x hx => by
                      simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur2 1)
                  have hg0 : (cur2 ++ extra)[cur2.length]? = some (.cat lR rL) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
                  refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, he2, he1, List.append_assoc]⟩, hwf',
                          Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                          by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
                  rw [hcas, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf2 extra lR hlR_lt2,
                      he2, expandRule_append_prefix hwf1 e2 lR hlR, hexpLR,
                      ← he2, expandRule_append_prefix hwf2 extra rL hrL, hexpRL]
                  congr 1
                  · have hw1r := (segsOptWidth_splitSegsByX (expandRule origRules l) lo wl hwl).2.1 hlo_wl
                    exact (cutPrefixByX_full hw1r).symm
                  · exact (cutPrefixByX_of_le hwr (by rw [hlt_r]; intro c; cases c)).symm

def extractSliceXGlobal (origRules : List SegRule) (spans : List (Option DyadPos × Option DyadPos))
    (root : Nat) (cur : List SegRule) (xLo : Option DyadPos) (xLen : DyadPos) : List SegRule × Nat :=
  match spans[root]? with
  | some (some wTot, _) =>
    match (optAddRight xLo xLen).cmp wTot with
    | .lt | .eq => sliceRuleByXAux origRules spans origRules.length cur root xLo xLen
    | .gt =>
      match xLo with
      | none =>
        let n := cur.length
        (cur ++ [.single ⟨xLen.sub wTot, 0⟩, .cat root n], n + 1)
      | some lo =>
        match lo.cmp wTot with
        | .lt =>
          let (cur1, _, tailIdx) := splitRuleByXAux origRules spans origRules.length cur root lo
          let n := cur1.length
          (cur1 ++ [.single ⟨(lo.add xLen).sub wTot, 0⟩, .cat tailIdx n], n + 1)
        | _ => (cur ++ [.single ⟨xLen, 0⟩], cur.length)
  | _ => (cur ++ [.single ⟨xLen, 0⟩], cur.length)

theorem extractSliceXGlobal_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules)
    (root : Nat) (hroot : root < origRules.length)
    (cur : List SegRule) (hpre : ∃ ext, cur = origRules ++ ext) (hwfC : SegRulesWF cur)
    (xLo : Option DyadPos) (xLen : DyadPos) :
    let res := extractSliceXGlobal origRules (buildSpans origRules) root cur xLo xLen
    (∃ ext, res.1 = cur ++ ext) ∧
    SegRulesWF res.1 ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    res.2 < res.1.length ∧
    expandRule res.1 res.2 = sliceSegsX (expandRule origRules root) xLo xLen ∧
    res.1.length ≤ cur.length + 14 * (ruleDepth origRules root + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  have h1 := foldl_max_ge cur 1
  dsimp only [extractSliceXGlobal]
  rw [hsp.2 root hroot]
  cases hw : segsOptWidth (expandRule origRules root) with
  | none =>
    dsimp only
    have hnil := (segsOptWidth_none_iff _).mp hw
    have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, 0⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; trivial)
    have hmax' : (cur ++ [SegRule.single ⟨xLen, 0⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
      foldl_max_append_bound cur [SegRule.single ⟨xLen, 0⟩] (fun r hr' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
    have hg0 : (cur ++ [SegRule.single ⟨xLen, 0⟩])[cur.length]? = some (SegRule.single ⟨xLen, 0⟩) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    refine ⟨⟨[SegRule.single ⟨xLen, 0⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
    rw [expandRule_eq_of_getElem? hwf' hg0, hnil]
    cases xLo <;> rfl
  | some wTot =>
    dsimp only
    cases hEnd : (optAddRight xLo xLen).cmp wTot with
    | lt | eq =>
      dsimp only
      exact sliceRuleByXAux_spec origRules hwfO origRules.length cur root xLo xLen wTot
        hpre hwfC hroot hroot hw (by rw [hEnd]; intro c; cases c)
    | gt =>
      dsimp only
      cases xLo with
      | none =>
        dsimp only [optAddRight] at hEnd ⊢
        let n := cur.length
        let extra : List SegRule := [.single ⟨xLen.sub wTot, 0⟩, .cat root n]
        have hroot_c : root < cur.length := by rcases hpre with ⟨e0, rfl⟩; simp; omega
        have hexpR : expandRule cur root = expandRule origRules root := by
          rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 root hroot
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
          · trivial
          · simp [extra, SegRule.wf, n]; omega)
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> exact h1)
        have hg0 : (cur ++ extra)[n]? = some (.single ⟨xLen.sub wTot, 0⟩) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra, n]
        have hg1 : (cur ++ extra)[n + 1]? = some (.cat root n) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
        rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
        rw [expandRule_append_prefix hwfC extra root hroot_c, hexpR, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
        simp only [sliceSegsX, cutPrefixByX, hw, hEnd]
      | some lo =>
        dsimp only [optAddRight] at hEnd ⊢
        cases hlo : lo.cmp wTot with
        | lt =>
          dsimp only
          have hsp1 := splitRuleByXAux_spec origRules hwfO origRules.length cur root lo wTot hpre hwfC hroot hroot hw hlo
          dsimp only at hsp1 ⊢
          generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) origRules.length cur root lo = res1 at hsp1 ⊢
          rcases res1 with ⟨cur1, _, tailIdx⟩; dsimp only at hsp1 ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, htail, _, hexpT, hlen1⟩ := hsp1
          let n := cur1.length
          let extra : List SegRule := [.single ⟨(lo.add xLen).sub wTot, 0⟩, .cat tailIdx n]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · trivial
            · simp [extra, SegRule.wf, n]; omega)
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl <;> exact foldl_max_ge cur1 1)
          have hg0 : (cur1 ++ extra)[n]? = some (.single ⟨(lo.add xLen).sub wTot, 0⟩) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra, n]
          have hg1 : (cur1 ++ extra)[n + 1]? = some (.cat tailIdx n) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_append_prefix hwf1 extra tailIdx htail, hexpT, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hwT := (segsOptWidth_splitSegsByX (expandRule origRules root) lo wTot hw).2.1 hlo
          have hgt_x : xLen.cmp (wTot.sub lo) = .gt := by
            have hs : lo.add (wTot.sub lo) = wTot := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          simp only [sliceSegsX, cutPrefixByX, hwT, hgt_x]
          rw [DyadPos.sub_sub_right hlo hgt_x]
        | eq | gt =>
          dsimp only
          have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, 0⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ [SegRule.single ⟨xLen, 0⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur [SegRule.single ⟨xLen, 0⟩] (fun r hr' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
          have hg0 : (cur ++ [SegRule.single ⟨xLen, 0⟩])[cur.length]? = some (SegRule.single ⟨xLen, 0⟩) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨⟨[SegRule.single ⟨xLen, 0⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules root) lo wTot hw).2.2 (by rw [hlo]; intro c; cases c)
          simp only [sliceSegsX, hge]; rfl

-- =============================================================================
-- Part 1C: Full Symmetric `SegSLP ∘ SegSLP` Composition (`compSegSLP_sym`)
-- =============================================================================

theorem optScalePos_comp (e1 e2 : Int) (o : Option DyadPos) :
    optScalePos e1 (optScalePos e2 o) = optScalePos (e1 + e2) o := by
  cases o with
  | none => rfl
  | some d => simp only [optScalePos, DyadPos.scale_add_exp]; congr 2; omega

theorem shiftSegs_expandGeomRunAux (da db : Int) (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    shiftSegs da db (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale da) a (s0 + db) b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [expandGeomRunAux, shiftSegs, List.map_cons, DyadPos.scale_add_exp]
    congr 1
    · congr 1
      · congr 1; omega
      · omega
    · exact ih (j + 1)

theorem segsOptHeight_of_all_slope (l : List Seg) (sl : Int) :
    ∀ w : DyadPos, segsOptWidth l = some w → (∀ s ∈ l, s.logSlope = sl) →
      segsOptHeight l = some (w.scale sl) := by
  induction l with
  | nil => intro _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w hw hall
    have hs : s.logSlope = sl := hall s (List.Mem.head _)
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      simp only [segsOptHeight, optAddPos, hs]
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      have hhr := ih wr hwr (fun t ht => hall t (List.Mem.tail _ ht))
      simp only [segsOptHeight, hhr, optAddPos, hs, DyadPos.scale_add]

theorem evalPtAux_shiftSegs (da db : Int) (l : List Seg) :
    ∀ (w u : DyadPos), segsOptWidth l = some w → u.cmp (w.scale da) ≠ .gt →
      evalPtAux (shiftSegs da db l) u none = (evalPtAux l (u.scale (-da)) none).scale (da + db) := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w u hw hle
    have hsc_cmp : (u.scale (-da)).cmp s.dx = u.cmp (s.dx.scale da) := by
      have h := DyadPos.cmp_scale u (s.dx.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at h; exact h
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [show shiftSegs da db [s] = [⟨s.dx.scale da, s.logSlope + db⟩] from rfl]
      rw [evalPtAux_head_le ⟨s.dx.scale da, s.logSlope + db⟩ [] u hle,
          evalPtAux_head_le s [] (u.scale (-da)) (by rw [hsc_cmp]; exact hle)]
      dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      rw [show shiftSegs da db (s :: rest) = ⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest from rfl]
      cases hc : u.cmp (s.dx.scale da) with
      | lt | eq =>
        rw [evalPtAux_head_le ⟨s.dx.scale da, s.logSlope + db⟩ _ u (by rw [hc]; intro c; cases c),
            evalPtAux_head_le s rest (u.scale (-da)) (by rw [hsc_cmp, hc]; intro c; cases c)]
        dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
      | gt =>
        have hsum1 : (s.dx.scale da).add (u.sub (s.dx.scale da)) = u := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        have hgt2 : (u.scale (-da)).cmp s.dx = .gt := by rw [hsc_cmp]; exact hc
        have hsum2 : s.dx.add ((u.scale (-da)).sub s.dx) = u.scale (-da) := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt2
        have hle_r : (u.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hc, ← DyadPos.scale_add]; exact hle
        have hsub_sc : (u.sub (s.dx.scale da)).scale (-da) = (u.scale (-da)).sub s.dx := by
          have hs := DyadPos.sub_scale hc (-da)
          rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hs
          exact hs.symm
        conv => lhs; rw [← hsum1]
        conv => rhs; arg 1; rw [← hsum2]
        rw [evalPtAux_head_gt, evalPtAux_head_gt, DyadPos.scale_add]
        congr 1
        · dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
        · rw [ih wr (u.sub (s.dx.scale da)) hwr hle_r, hsub_sc]

theorem segsOptHeight_splitSegsByX (l : List Seg) :
    ∀ xCut : DyadPos, optAddPos (segsOptHeight (splitSegsByX l xCut).1) (segsOptHeight (splitSegsByX l xCut).2) = segsOptHeight l := by
  induction l with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro xCut
    simp only [splitSegsByX]
    cases hc : xCut.cmp s.dx with
    | lt =>
      simp only [segsOptHeight, optAddPos]
      have hsum : xCut.add (s.dx.sub xCut) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)
      cases segsOptHeight rest with
      | none => simp only [← DyadPos.scale_add, hsum]
      | some hr => simp only [← DyadPos.add_assoc, ← DyadPos.scale_add, hsum]
    | eq =>
      simp only [segsOptHeight, optAddPos]
    | gt =>
      have hrec := ih (xCut.sub s.dx)
      dsimp only [segsOptHeight]
      rw [← hrec]
      cases segsOptHeight (splitSegsByX rest (xCut.sub s.dx)).1 <;>
        cases segsOptHeight (splitSegsByX rest (xCut.sub s.dx)).2 <;>
        simp [optAddPos, DyadPos.add_assoc]

theorem evalPtAux_of_gt_width {l : List Seg} {w h u : DyadPos}
    (hw : segsOptWidth l = some w) (hh : segsOptHeight l = some h) (hgt : u.cmp w = .gt) :
    evalPtAux l u none = h.add (u.sub w) := by
  have happ := evalPtAux_append_split l [] u none
  rw [List.append_nil, hw] at happ; dsimp only at happ; rw [hgt, hh] at happ
  exact happ

theorem evalPtAux_sliceSegsX_add_left (l : List Seg) (xLo : Option DyadPos) (h1 h2 y : DyadPos)
    (hy : y.cmp h1 ≠ .gt) :
    evalPtAux (sliceSegsX l xLo (h1.add h2)) y none = evalPtAux (sliceSegsX l xLo h1) y none := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have happ := evalPtAux_append_split (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).1
    (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).2 y none
  rw [evalPtAux_splitSegsByX, hsp] at happ; dsimp only at happ
  rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ
  cases hc : y.cmp h1 with
  | gt => exact absurd hc hy
  | lt | eq => rw [hc] at happ; exact happ

theorem evalPtAux_sliceSegsX_add_right (l : List Seg) (xLo : Option DyadPos) (h1 h2 hOut1 y : DyadPos)
    (hh1 : segsOptHeight (sliceSegsX l xLo h1) = some hOut1) :
    evalPtAux (sliceSegsX l xLo (h1.add h2)) (h1.add y) none =
    hOut1.add (evalPtAux (sliceSegsX l (optAddPos xLo (some h1)) h2) y none) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have happ := evalPtAux_append_split (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).1
    (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).2 (h1.add y) none
  rw [evalPtAux_splitSegsByX, hsp] at happ; dsimp only at happ
  rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ
  rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hh1] at happ
  simp only [optAddPos] at happ
  rw [happ, evalPtAux_yAcc_eq _ y (some hOut1)]; rfl

theorem segsOptHeight_sliceSegsX_add (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    segsOptHeight (sliceSegsX l xLo (h1.add h2)) =
    optAddPos (segsOptHeight (sliceSegsX l xLo h1)) (segsOptHeight (sliceSegsX l (optAddPos xLo (some h1)) h2)) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have hh := segsOptHeight_splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1
  rw [hsp] at hh; exact hh.symm

theorem binSplit_budget_bound {K KL KR D DL DR B : Nat}
    (hK : 1 ≤ K) (hsum : KL + KR ≤ K) (hDL : DL < D) (hDR : DR < D) (hB : 3 ≤ B) :
    (2 + KL * (5 * DL + B)) + (2 + KR * (5 * DR + B)) + 1 ≤ 2 + K * (5 * D + B) := by
  have h1 : 5 * DL + B + 5 ≤ 5 * D + B := by omega
  have h2 : 5 * DR + B + 5 ≤ 5 * D + B := by omega
  by_cases h0 : KL + KR = 0
  · have hKL : KL = 0 := by omega
    have hKR : KR = 0 := by omega
    subst hKL; subst hKR
    have hM : 3 ≤ 5 * D + B := by omega
    have hKM : 1 * (5 * D + B) ≤ K * (5 * D + B) := Nat.mul_le_mul_right _ hK
    omega
  · have hL : KL * (5 * DL + B) + 5 * KL ≤ KL * (5 * D + B) := by
      calc KL * (5 * DL + B) + 5 * KL = KL * (5 * DL + B + 5) := by rw [Nat.mul_add KL (5 * DL + B) 5, Nat.mul_comm KL 5]
      _ ≤ KL * (5 * D + B) := Nat.mul_le_mul_left KL h1
    have hR : KR * (5 * DR + B) + 5 * KR ≤ KR * (5 * D + B) := by
      calc KR * (5 * DR + B) + 5 * KR = KR * (5 * DR + B + 5) := by rw [Nat.mul_add KR (5 * DR + B) 5, Nat.mul_comm KR 5]
      _ ≤ KR * (5 * D + B) := Nat.mul_le_mul_left KR h2
    have hS : (KL + KR) * (5 * D + B) ≤ K * (5 * D + B) := Nat.mul_le_mul_right _ hsum
    rw [Nat.add_mul] at hS
    omega

/-- Semantic invariant for a single composed slice `outSegs` representing `G1 ∘ L2` on `yLo`. -/
def CompSymSem (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) (outSegs : List Seg) : Prop :=
  segsOptWidth outSegs = segsOptWidth L2 ∧
  ∀ w2 h2 : DyadPos, segsOptWidth L2 = some w2 → segsOptHeight L2 = some h2 →
    segsOptHeight outSegs = segsOptHeight (sliceSegsX G1.expand yLo h2) ∧
    ∀ u : DyadPos, u.cmp w2 ≠ .gt →
      evalPtAux outSegs u none = evalPtAux (sliceSegsX G1.expand yLo h2) (evalPtAux L2 u none) none

def taskSlopeBreaks (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) : Nat :=
  match segsOptHeight L2 with
  | none => 0
  | some h2 => countSlopeChanges (sliceSegsX G1.expand yLo h2)

theorem compSymSem_nil (G1 : SegSLP) (yLo : Option DyadPos) :
    CompSymSem G1 [] yLo [] :=
  ⟨rfl, fun _ _ hw => by simp [segsOptWidth] at hw⟩

theorem compSymSem_const_slope (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) (s : Int)
    (hconst : ∀ h2, segsOptHeight L2 = some h2 → ∀ seg ∈ sliceSegsX G1.expand yLo h2, seg.logSlope = s) :
    CompSymSem G1 L2 yLo (shiftSegs 0 s L2) := by
  refine ⟨by rw [segsOptWidth_shiftSegs]; cases segsOptWidth L2 <;> simp [optScalePos, DyadPos.scale_zero], ?_⟩
  intro w2 h2 hw2 hh2
  have hall := hconst h2 hh2
  refine ⟨?_, ?_⟩
  · rw [segsOptHeight_shiftSegs, hh2, segsOptHeight_of_all_slope _ s h2 (segsOptWidth_sliceSegsX _ _ _) hall]
    simp [optScalePos]
  · intro u hu
    rw [evalPtAux_shiftSegs 0 s L2 w2 u hw2 (by rw [DyadPos.scale_zero]; exact hu)]
    simp only [Int.neg_zero, Int.zero_add, DyadPos.scale_zero]
    have hle_h := evalPtAux_le_height L2 w2 h2 u hw2 hh2 hu
    exact (evalPtAux_of_all_slope (sliceSegsX G1.expand yLo h2) s h2 (evalPtAux L2 u none)
      (segsOptWidth_sliceSegsX _ _ _) hall hle_h).symm

theorem compSymSem_single (G1 : SegSLP) (dx : DyadPos) (sl : Int) (yLo : Option DyadPos) :
    CompSymSem G1 [⟨dx, sl⟩] yLo (shiftSegs (-sl) sl (sliceSegsX G1.expand yLo (dx.scale sl))) := by
  refine ⟨?_, ?_⟩
  · rw [segsOptWidth_shiftSegs, segsOptWidth_sliceSegsX]
    simp only [segsOptWidth, optAddPos, optScalePos, DyadPos.scale_add_exp,
               show sl + -sl = 0 by omega, DyadPos.scale_zero]
  · intro w2 h2 hw2 hh2
    simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw2; subst hw2
    simp only [segsOptHeight, optAddPos, Option.some.injEq] at hh2; subst hh2
    refine ⟨?_, ?_⟩
    · rw [segsOptHeight_shiftSegs, show -sl + sl = 0 by omega]
      cases segsOptHeight (sliceSegsX G1.expand yLo (dx.scale sl)) <;> simp [optScalePos, DyadPos.scale_zero]
    · intro u hu
      have hsc_w : (dx.scale sl).scale (-sl) = dx := by
        rw [DyadPos.scale_add_exp, show sl + -sl = 0 by omega, DyadPos.scale_zero]
      rw [evalPtAux_shiftSegs (-sl) sl _ (dx.scale sl) u (segsOptWidth_sliceSegsX _ _ _) (by rw [hsc_w]; exact hu)]
      rw [evalPtAux_head_le ⟨dx, sl⟩ [] u hu]
      simp only [Int.neg_neg, show -sl + sl = 0 by omega, DyadPos.scale_zero]

theorem compSymSem_append (G1 : SegSLP) (La Lb outA outB : List Seg) (yLo : Option DyadPos)
    (hA : CompSymSem G1 La yLo outA)
    (hB : CompSymSem G1 Lb (optAddPos yLo (segsOptHeight La)) outB) :
    CompSymSem G1 (La ++ Lb) yLo (outA ++ outB) := by
  refine ⟨by rw [segsOptWidth_append, segsOptWidth_append, hA.1, hB.1], ?_⟩
  intro w2 h2 hw2 hh2
  cases hwa : segsOptWidth La with
  | none =>
    have hna := (segsOptWidth_none_iff La).mp hwa; subst hna
    have hnoa : outA = [] := (segsOptWidth_none_iff outA).mp (by rw [hA.1, hwa])
    subst hnoa
    simp only [segsOptHeight, optAddPos_none_right] at hB
    simp only [List.nil_append] at hw2 hh2 ⊢
    exact hB.2 w2 h2 hw2 hh2
  | some wa =>
    have hnea : La ≠ [] := fun h => by rw [h] at hwa; cases hwa
    obtain ⟨ha, hha⟩ := segsOptHeight_some_of_ne_nil hnea
    cases hwb : segsOptWidth Lb with
    | none =>
      have hnb := (segsOptWidth_none_iff Lb).mp hwb; subst hnb
      have hnob : outB = [] := (segsOptWidth_none_iff outB).mp (by rw [hB.1, hwb])
      subst hnob
      simp only [List.append_nil] at hw2 hh2 ⊢
      exact hA.2 w2 h2 hw2 hh2
    | some wb =>
      have hneb : Lb ≠ [] := fun h => by rw [h] at hwb; cases hwb
      obtain ⟨hb, hhb⟩ := segsOptHeight_some_of_ne_nil hneb
      rw [segsOptWidth_append, hwa, hwb] at hw2; simp only [optAddPos, Option.some.injEq] at hw2; subst hw2
      rw [segsOptHeight_append, hha, hhb] at hh2; simp only [optAddPos, Option.some.injEq] at hh2; subst hh2
      rw [hha] at hB
      obtain ⟨hhOutA, hevA⟩ := hA.2 wa ha hwa hha
      obtain ⟨hhOutB, hevB⟩ := hB.2 wb hb hwb hhb
      refine ⟨?_, ?_⟩
      · rw [segsOptHeight_append, hhOutA, hhOutB, segsOptHeight_sliceSegsX_add]
      · intro u hu
        have hwoA : segsOptWidth outA = some wa := by rw [hA.1, hwa]
        have happ_out := evalPtAux_append_split outA outB u none
        have happ_in := evalPtAux_append_split La Lb u none
        rw [hwoA] at happ_out; rw [hwa] at happ_in; dsimp only at happ_out happ_in
        cases hc : u.cmp wa with
        | lt | eq =>
          have hle_a : u.cmp wa ≠ .gt := by rw [hc]; intro c; cases c
          rw [hc] at happ_out happ_in; rw [happ_out, happ_in]
          rw [hevA u hle_a]
          exact (evalPtAux_sliceSegsX_add_left G1.expand yLo ha hb (evalPtAux La u none)
            (evalPtAux_le_height La wa ha u hwa hha hle_a)).symm
        | gt =>
          have hle_b : (u.sub wa).cmp wb ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hu
          obtain ⟨hOutA, hhOA⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand yLo ha)
          rw [hc, hhOutA, hhOA] at happ_out; rw [hc, hha] at happ_in
          simp only [optAddPos] at happ_out happ_in
          rw [happ_out, happ_in, evalPtAux_yAcc_eq outB _ (some hOutA), evalPtAux_yAcc_eq Lb _ (some ha)]
          rw [hevB (u.sub wa) hle_b]
          exact (evalPtAux_sliceSegsX_add_right G1.expand yLo ha hb hOutA (evalPtAux Lb (u.sub wa) none) hhOA).symm

theorem taskSlopeBreaks_append_le (G1 : SegSLP) (La Lb : List Seg) (yLo : Option DyadPos) :
    taskSlopeBreaks G1 La yLo + taskSlopeBreaks G1 Lb (optAddPos yLo (segsOptHeight La)) ≤
    taskSlopeBreaks G1 (La ++ Lb) yLo := by
  unfold taskSlopeBreaks
  cases hha : segsOptHeight La with
  | none =>
    have hna := (segsOptHeight_none_iff La).mp hha; subst hna
    simp [optAddPos_none_right]
  | some ha =>
    cases hhb : segsOptHeight Lb with
    | none =>
      have hnb := (segsOptHeight_none_iff Lb).mp hhb; subst hnb
      simp [hha]
    | some hb =>
      rw [segsOptHeight_append, hha, hhb]; dsimp only [optAddPos]
      exact countSlopeChanges_sliceSegsX_add_le G1.expand yLo ha hb

inductive SymTask where
  | rule (idx2 : Nat) (da2 db2 : Int)
  | geomRange (dx0 : DyadPos) (a s0 b da2 db2 : Int) (jStart cnt : Nat)
  | repRange (c2 : Nat) (da2 db2 : Int) (cnt : Nat)
  | affRepRange (c2 : Nat) (a b da2 db2 : Int) (jStart cnt : Nat)

def SymTask.depth (rules2 : List SegRule) : SymTask → Nat
  | .rule idx2 _ _ => symTreeDepth rules2 idx2
  | .geomRange _ _ _ _ _ _ _ cnt => ceilLog2 cnt
  | .repRange c2 _ _ cnt => ceilLog2 cnt + 1 + symTreeDepth rules2 c2
  | .affRepRange c2 _ _ _ _ _ cnt => ceilLog2 cnt + 1 + symTreeDepth rules2 c2

def SymTask.expand (rules2 : List SegRule) : SymTask → List Seg
  | .rule idx2 da2 db2 => shiftSegs da2 db2 (expandRule rules2 idx2)
  | .geomRange dx0 a s0 b da2 db2 jStart cnt => shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt)
  | .repRange c2 da2 db2 cnt => shiftSegs da2 db2 (expandAffineRepeatAux (expandRule rules2 c2) 0 0 0 cnt)
  | .affRepRange c2 a b da2 db2 jStart cnt => shiftSegs da2 db2 (expandAffineRepeatAux (expandRule rules2 c2) a b jStart cnt)

def SymTask.optHeight (spans2 : List SegSpan) : SymTask → Option DyadPos
  | .rule idx2 da2 db2 =>
    match spans2[idx2]? with
    | some (_, h) => optScalePos (da2 + db2) h
    | none => none
  | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
    geomSumSpec (dx0.scale (s0 + da2 + db2 + (jStart : Int) * (a + b))) (a + b) cnt
  | .repRange c2 da2 db2 cnt =>
    match spans2[c2]? with
    | some (_, some hc) => geomSumSpec (hc.scale (da2 + db2)) 0 cnt
    | _ => none
  | .affRepRange c2 a b da2 db2 jStart cnt =>
    match spans2[c2]? with
    | some (_, some hc) => geomSumSpec (hc.scale (da2 + db2 + (jStart : Int) * (a + b))) (a + b) cnt
    | _ => none

def SymTask.wf (rules2 : List SegRule) (maxR : Nat) : SymTask → Prop
  | .rule idx2 _ _ => idx2 < rules2.length
  | .geomRange _ _ _ _ _ _ _ cnt => cnt ≤ maxR
  | .repRange c2 _ _ cnt => c2 < rules2.length ∧ cnt ≤ maxR
  | .affRepRange c2 _ _ _ _ _ cnt => c2 < rules2.length ∧ cnt ≤ maxR

theorem SymTask.optHeight_sound (G2 : SegSLP) (task : SymTask) (hwf : task.wf G2.rules G2.maxReps) :
    task.optHeight (buildSpans G2.rules) = segsOptHeight (task.expand G2.rules) := by
  have hsp := buildSpans_sound G2.rules G2.wf
  cases task with
  | rule idx2 da2 db2 =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 idx2 hwf, segsOptHeight_shiftSegs]
  | geomRange dx0 a s0 b da2 db2 jStart cnt =>
    simp only [SymTask.optHeight, SymTask.expand, segsOptHeight_shiftSegs,
               expandGeomRunAux_eq_affineRepeat, segsOptHeight_expandAffineRepeatAux,
               segsOptHeight, optAddPos]
    rw [geomSumSpec_scale, geomSumSpec_scale, optScalePos_comp, optScalePos_comp]
    congr 1; omega
  | repRange c2 da2 db2 cnt =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 c2 hwf.1, segsOptHeight_shiftSegs,
               segsOptHeight_expandAffineRepeatAux, Int.add_zero, Int.mul_zero]
    cases segsOptHeight (expandRule G2.rules c2) with
    | none => rfl
    | some hc =>
      dsimp only
      rw [geomSumSpec_scale, optScalePos_comp, Int.add_zero]
  | affRepRange c2 a b da2 db2 jStart cnt =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 c2 hwf.1, segsOptHeight_shiftSegs,
               segsOptHeight_expandAffineRepeatAux]
    cases segsOptHeight (expandRule G2.rules c2) with
    | none => rfl
    | some hc =>
      dsimp only
      rw [geomSumSpec_scale, optScalePos_comp]

def compSymAux (G1 G2 : SegSLP) (spans1 spans2 : List SegSpan) (tags1 : List SlopeTag) :
    Nat → List SegRule → SymTask → Option DyadPos → List SegRule × Nat
  | 0, cur, _, _ => (cur, 0)
  | fuel + 1, cur, task, yLo =>
    match task.optHeight spans2 with
    | none => (cur ++ [SegRule.empty], cur.length)
    | some hCur =>
      match queryConstSlopeGlobal G1 spans1 tags1 yLo hCur with
      | some s =>
        match task with
        | .rule idx2 da2 db2 =>
          (cur ++ [SegRule.shift (G1.size + idx2) da2 (db2 + s)], cur.length)
        | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
          (cur ++ [SegRule.geomRun (dx0.scale (da2 + (jStart : Int) * a)) a
                                   (s0 + db2 + (jStart : Int) * b + s) b cnt], cur.length)
        | .repRange c2 da2 db2 cnt =>
          let n := cur.length
          (cur ++ [SegRule.repeat (G1.size + c2) cnt, SegRule.shift n da2 (db2 + s)], n + 1)
        | .affRepRange c2 a b da2 db2 jStart cnt =>
          let n := cur.length
          (cur ++ [SegRule.affineRepeat (G1.size + c2) a b cnt,
                   SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)], n + 1)
      | none =>
        match task with
        | .rule idx2 da2 db2 =>
          match G2.rules[idx2]? with
          | some (.single seg) =>
            let sl := seg.logSlope + db2
            let p := extractSliceXGlobal G1.rules spans1 G1.root cur yLo hCur
            (p.1 ++ [SegRule.shift p.2 (-sl) sl], p.1.length)
          | some (.geomRun dx0 a s0 b len) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.geomRange dx0 a s0 b da2 db2 0 len) yLo
          | some (.shift c da' db') =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule c (da2 + da') (db2 + db')) yLo
          | some (.repeat c reps) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.repRange c da2 db2 reps) yLo
          | some (.affineRepeat c a b reps) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.affRepRange c a b da2 db2 0 reps) yLo
          | some (.cat l r) =>
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule l da2 db2) yLo
            let yMid := optAddPos yLo ((SymTask.rule l da2 db2).optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 (.rule r da2 db2) yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
          | _ => (cur ++ [SegRule.empty], cur.length)
        | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            let sl := s0 + db2 + (jStart : Int) * b
            let p := extractSliceXGlobal G1.rules spans1 G1.root cur yLo hCur
            (p.1 ++ [SegRule.shift p.2 (-sl) sl], p.1.length)
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.geomRange dx0 a s0 b da2 db2 jStart mid
            let tR := SymTask.geomRange dx0 a s0 b da2 db2 (jStart + mid) rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
        | .repRange c2 da2 db2 cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule c2 da2 db2) yLo
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.repRange c2 da2 db2 mid
            let tR := SymTask.repRange c2 da2 db2 rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
        | .affRepRange c2 a b da2 db2 jStart cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur
              (.rule c2 (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b)) yLo
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.affRepRange c2 a b da2 db2 jStart mid
            let tR := SymTask.affRepRange c2 a b da2 db2 (jStart + mid) rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)

-- Modular helper for single-segment leaf emission in `compSymAux_spec`:
private theorem compSym_leaf_step (G1 : SegSLP) (cur : List SegRule) (hwfC : SegRulesWF cur)
    (hpre1 : ∃ ext, cur = G1.rules ++ ext) (yLo : Option DyadPos) (dx : DyadPos) (sl : Int)
    (D : Nat) (hK : 1 ≤ countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl))) :
    let p := extractSliceXGlobal G1.rules (buildSpans G1.rules) G1.root cur yLo (dx.scale sl)
    let cur' := p.1 ++ [SegRule.shift p.2 (-sl) sl]
    (∃ ext, cur' = cur ++ ext) ∧
    SegRulesWF cur' ∧
    cur'.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    p.1.length < cur'.length ∧
    CompSymSem G1 [⟨dx, sl⟩] yLo (expandRule cur' p.1.length) ∧
    cur'.length ≤ cur.length + 2 + countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl)) *
      (5 * D + (14 * (G1.dagDepth + 1) + 1)) := by
  have hex := extractSliceXGlobal_spec G1.rules G1.wf G1.root G1.hroot cur hpre1 hwfC yLo (dx.scale sl)
  dsimp only at hex ⊢
  generalize hp : extractSliceXGlobal G1.rules (buildSpans G1.rules) G1.root cur yLo (dx.scale sl) = p at hex ⊢
  rcases p with ⟨cur1, slIdx⟩; dsimp only at hex ⊢
  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsl_lt, hexpSl, hlen1⟩ := hex
  have hwf' : SegRulesWF (cur1 ++ [SegRule.shift slIdx (-sl) sl]) := segRulesWF_append_extra hwf1 (fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp [SegRule.wf]; omega)
  have hmax' : (cur1 ++ [SegRule.shift slIdx (-sl) sl]).foldl (fun acc r => max acc r.repsOf) 1 ≤
      cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
    foldl_max_append_bound cur1 [SegRule.shift slIdx (-sl) sl] (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge cur1 1)
  have hg0 : (cur1 ++ [SegRule.shift slIdx (-sl) sl])[cur1.length]? = some (SegRule.shift slIdx (-sl) sl) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨⟨e1 ++ [SegRule.shift slIdx (-sl) sl], by simp only [he1, List.append_assoc]⟩, hwf',
          Nat.le_trans hmax' hmax1, by simp, ?_, ?_⟩
  · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
    rw [expandRule_append_prefix hwf1 _ slIdx hsl_lt, hexpSl]
    exact compSymSem_single G1 dx sl yLo
  · have hmul : 1 * (5 * D + (14 * (G1.dagDepth + 1) + 1)) ≤
        countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl)) * (5 * D + (14 * (G1.dagDepth + 1) + 1)) :=
      Nat.mul_le_mul_right _ hK
    have hdep_eq : ruleDepth G1.rules G1.root = G1.dagDepth := rfl
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

-- Modular helper for binary-split / `.cat` combination in `compSymAux_spec`:
private theorem compSym_cat_step (G1 : SegSLP) (cur cur1 cur2 : List SegRule) (outL outR : Nat)
    (La Lb : List Seg) (yLo : Option DyadPos) (D DL DR : Nat)
    (hDL : DL < D) (hDR : DR < D) (hK : 1 ≤ taskSlopeBreaks G1 (La ++ Lb) yLo)
    (he1 : ∃ e1, cur1 = cur ++ e1) (hwf1 : SegRulesWF cur1)
    (hmax1 : cur1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1)
    (hl1 : outL < cur1.length) (hsemL : CompSymSem G1 La yLo (expandRule cur1 outL))
    (hlen1 : cur1.length ≤ cur.length + 2 + taskSlopeBreaks G1 La yLo * (5 * DL + (14 * (G1.dagDepth + 1) + 1)))
    (he2 : ∃ e2, cur2 = cur1 ++ e2) (hwf2 : SegRulesWF cur2)
    (hmax2 : cur2.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1)
    (hr2 : outR < cur2.length) (hsemR : CompSymSem G1 Lb (optAddPos yLo (segsOptHeight La)) (expandRule cur2 outR))
    (hlen2 : cur2.length ≤ cur1.length + 2 + taskSlopeBreaks G1 Lb (optAddPos yLo (segsOptHeight La)) * (5 * DR + (14 * (G1.dagDepth + 1) + 1))) :
    let cur' := cur2 ++ [SegRule.cat outL outR]
    (∃ ext, cur' = cur ++ ext) ∧
    SegRulesWF cur' ∧
    cur'.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    cur2.length < cur'.length ∧
    CompSymSem G1 (La ++ Lb) yLo (expandRule cur' cur2.length) ∧
    cur'.length ≤ cur.length + 2 + taskSlopeBreaks G1 (La ++ Lb) yLo * (5 * D + (14 * (G1.dagDepth + 1) + 1)) := by
  rcases he1 with ⟨e1, rfl⟩; rcases he2 with ⟨e2, rfl⟩
  have hl2 : outL < (cur ++ e1 ++ e2).length := by simp only [List.length_append] at hl1 ⊢; omega
  have hwf' : SegRulesWF (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR]) := segRulesWF_append_extra hwf2 (fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp only [List.getElem_cons_zero, SegRule.wf]; simp only [List.length_append] at hl1 hr2 ⊢; omega)
  have hmax' : (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR]).foldl (fun acc r => max acc r.repsOf) 1 ≤
      (cur ++ e1 ++ e2).foldl (fun acc r => max acc r.repsOf) 1 :=
    foldl_max_append_bound (cur ++ e1 ++ e2) [SegRule.cat outL outR] (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge _ 1)
  have hg0 : (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR])[(cur ++ e1 ++ e2).length]? = some (SegRule.cat outL outR) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨⟨e1 ++ e2 ++ [SegRule.cat outL outR], by simp only [List.append_assoc]⟩, hwf',
          Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_, ?_⟩
  · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
    rw [expandRule_append_prefix hwf2 _ outL hl2, expandRule_append_prefix hwf1 e2 outL hl1,
        expandRule_append_prefix hwf2 _ outR hr2]
    exact compSymSem_append G1 La Lb _ _ yLo hsemL hsemR
  · have hsum := taskSlopeBreaks_append_le G1 La Lb yLo
    have hbud := binSplit_budget_bound hK hsum hDL hDR (show 3 ≤ 14 * (G1.dagDepth + 1) + 1 by omega)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 hlen2 ⊢
    omega

theorem compSymAux_spec (G1 G2 : SegSLP) (fuel : Nat) :
    ∀ (cur : List SegRule) (task : SymTask) (yLo : Option DyadPos),
      (∃ ext, cur = (G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)) ++ ext) →
      SegRulesWF cur →
      task.wf G2.rules G2.maxReps →
      task.depth G2.rules < fuel →
      let res := compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur task yLo
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2 < res.1.length ∧
      CompSymSem G1 (task.expand G2.rules) yLo (expandRule res.1 res.2) ∧
      res.1.length ≤ cur.length + 2 +
        taskSlopeBreaks G1 (task.expand G2.rules) yLo * (5 * task.depth G2.rules + (14 * (G1.dagDepth + 1) + 1)) := by
  let comb0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
  have hwf0 : SegRulesWF comb0 := segRulesWF_append_shifted G1.wf G2.wf
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur task yLo hpre hwfC htwf hf
    have hpre1 : ∃ ext, cur = G1.rules ++ ext := by
      rcases hpre with ⟨ext, rfl⟩
      exact ⟨G2.rules.map (SegRule.shiftIdx G1.size) ++ ext, by simp only [List.append_assoc]⟩
    have hcomb_len : G1.size + G2.size ≤ cur.length := by
      rcases hpre with ⟨ext, rfl⟩; simp [SegSLP.size]
    have hexp2 : ∀ j < G2.rules.length, expandRule cur (G1.size + j) = expandRule G2.rules j := by
      intro j hj
      rcases hpre with ⟨ext, rfl⟩
      rw [expandRule_append_prefix hwf0 ext (G1.size + j) (by simp [comb0, SegSLP.size]; omega)]
      exact expandRule_append_shifted_right G1.wf G2.wf j hj
    have hM2_le : G2.maxReps ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
      rcases hpre with ⟨ext, rfl⟩
      have h1 := foldl_max_ge (G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size) ++ ext) 1
      rw [List.foldl_append, List.foldl_append, foldl_max_map_shiftIdx]
      have hge1 : 1 ≤ G1.rules.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge G1.rules 1
      have hmono : ∀ (l : List SegRule) (a b : Nat), a ≤ b →
          l.foldl (fun acc r => max acc r.repsOf) a ≤ l.foldl (fun acc r => max acc r.repsOf) b := by
        intro l; induction l with
        | nil => intro a b h; exact h
        | cons x xs ihl => intro a b h; exact ihl (max a x.repsOf) (max b x.repsOf) (by omega)
      exact Nat.le_trans (hmono G2.rules 1 _ hge1) (foldl_max_ge ext _)
    have h1 := foldl_max_ge cur 1
    dsimp only [compSymAux]
    rw [task.optHeight_sound G2 htwf]
    cases hh : segsOptHeight (task.expand G2.rules) with
    | none =>
      dsimp only
      have hnil := (segsOptHeight_none_iff _).mp hh
      have hwf' : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; trivial)
      have hmax' : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur [SegRule.empty] (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h1)
      have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      refine ⟨⟨[SegRule.empty], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
      rw [expandRule_eq_of_getElem? hwf' hg0, hnil]; exact compSymSem_nil G1 yLo
    | some hCur =>
      dsimp only
      have hqspec := queryConstSlopeGlobal_spec G1 yLo hCur
      dsimp only at hqspec
      cases hq : queryConstSlopeGlobal G1 (buildSpans G1.rules) (buildTags G1.rules) yLo hCur with
      | some s =>
        dsimp only
        have hall : ∀ h2, segsOptHeight (task.expand G2.rules) = some h2 →
            ∀ seg ∈ sliceSegsX G1.expand yLo h2, seg.logSlope = s := by
          intro h2 hh2; rw [hh] at hh2; injection hh2 with hEq; subst hEq
          exact hqspec.1 s hq
        have hsem_fast := compSymSem_const_slope G1 (task.expand G2.rules) yLo s hall
        cases task with
        | rule idx2 da2 db2 =>
          dsimp only [SymTask.wf] at htwf
          let extra : List SegRule := [SegRule.shift (G1.size + idx2) da2 (db2 + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega)
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h1)
          have hg0 : (cur ++ extra)[cur.length]? = some (SegRule.shift (G1.size + idx2) da2 (db2 + s)) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + idx2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 idx2 htwf]
          have hsh : shiftSegs da2 (db2 + s) (expandRule G2.rules idx2) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandRule G2.rules idx2)) := by
            rw [shiftSegs_comp]; congr 1 <;> omega
          rw [hsh]; exact hsem_fast
        | geomRange dx0 a s0 b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf] at htwf
          let extra : List SegRule :=
            [SegRule.geomRun (dx0.scale (da2 + (jStart : Int) * a)) a (s0 + db2 + (jStart : Int) * b + s) b cnt]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
              exact Nat.le_trans htwf hM2_le)
          have hg0 : (cur ++ extra)[cur.length]? = extra[0]? := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only [extra]
          have hsh : expandGeomRunAux (dx0.scale (da2 + (jStart : Int) * a)) a (s0 + db2 + (jStart : Int) * b + s) b 0 cnt =
              shiftSegs 0 s (shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt)) := by
            rw [shiftSegs_comp, shiftSegs_expandGeomRunAux]
            have hoff := expandGeomRunAux_offset (dx0.scale (0 + da2)) a (s0 + (s + db2)) b jStart 0 cnt
            rw [Nat.add_zero] at hoff; rw [← hoff, DyadPos.scale_add_exp]
            congr 1
            · congr 1; omega
            · omega
          rw [hsh]; exact hsem_fast
        | repRange c2 da2 db2 cnt =>
          dsimp only [SymTask.wf] at htwf
          let n := cur.length
          let extra : List SegRule := [SegRule.repeat (G1.size + c2) cnt, SegRule.shift n da2 (db2 + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega
            · simp [extra, SegRule.wf, n])
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact Nat.le_trans htwf.2 hM2_le
              · exact h1)
          have hg0 : (cur ++ extra)[n]? = some (SegRule.repeat (G1.size + c2) cnt) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n + 1]? = some (SegRule.shift n da2 (db2 + s)) := by
            rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + c2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 c2 htwf.1]
          have hsh : shiftSegs da2 (db2 + s) (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt)) := by
            rw [shiftSegs_comp]; congr 1 <;> omega
          rw [hsh]; exact hsem_fast
        | affRepRange c2 a b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf] at htwf
          let n := cur.length
          let extra : List SegRule :=
            [SegRule.affineRepeat (G1.size + c2) a b cnt,
             SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega
            · simp [extra, SegRule.wf, n])
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact Nat.le_trans htwf.2 hM2_le
              · exact h1)
          have hg0 : (cur ++ extra)[n]? = some (SegRule.affineRepeat (G1.size + c2) a b cnt) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n + 1]? = some (SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)) := by
            rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + c2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 c2 htwf.1]
          have hsh : shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)
                (expandAffineRepeatAux (expandRule G2.rules c2) a b 0 cnt) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart cnt)) := by
            have hoff := shiftSegs_expandAffineRepeatAux_offset (expandRule G2.rules c2) a b jStart 0 cnt
            rw [Nat.add_zero] at hoff; rw [← hoff, shiftSegs_comp, shiftSegs_comp]
            congr 1 <;> omega
          rw [hsh]; exact hsem_fast
      | none =>
        dsimp only
        have hK_pos : 1 ≤ countSlopeChanges (sliceSegsX G1.expand yLo hCur) := hqspec.2 hq
        have hTB_eq : taskSlopeBreaks G1 (task.expand G2.rules) yLo = countSlopeChanges (sliceSegsX G1.expand yLo hCur) := by
          unfold taskSlopeBreaks; rw [hh]
        cases task with
        | rule idx2 da2 db2 =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          rw [List.getElem?_eq_getElem htwf]
          have hrwf2 := G2.wf idx2 htwf
          have hexpR := expandRule_eq_of_wf G2.wf htwf
          have hdepR := symTreeDepth_eq_of_wf G2.wf htwf
          have hreps_le : (G2.rules[idx2]'htwf).repsOf ≤ G2.maxReps :=
            foldl_max_mem G2.rules 1 _ (List.getElem_mem htwf)
          cases hr2 : G2.rules[idx2]'htwf with
          | empty =>
            rw [hr2] at hexpR; rw [hexpR] at hh; simp [shiftSegs, segsOptHeight] at hh
          | single seg =>
            dsimp only
            rw [hr2] at hexpR hdepR; rw [hexpR] at hh hTB_eq ⊢
            dsimp only [symTreeDepthStep] at hdepR
            simp only [shiftSegs, List.map_cons, List.map_nil, segsOptHeight, optAddPos, Option.some.injEq] at hh
            rw [hTB_eq, hdepR]; subst hh
            exact compSym_leaf_step G1 cur hwfC hpre1 yLo (seg.dx.scale da2) (seg.logSlope + db2) 0 hK_pos
          | geomRun dx0 a s0 b len =>
            rw [hr2] at hexpR hdepR hreps_le; dsimp only [symTreeDepthStep, SegRule.repsOf] at hexpR hdepR hreps_le
            have hrec := ih cur (.geomRange dx0 a s0 b da2 db2 0 len) yLo hpre hwfC hreps_le (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_d : ceilLog2 len ≤ symTreeDepth G2.rules idx2 := by omega
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b 0 len)) yLo)
              (show 5 * ceilLog2 len + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | shift c da' db' =>
            rw [hr2] at hrwf2 hexpR hdepR; dsimp only [SegRule.wf, symTreeDepthStep] at hrwf2 hexpR hdepR
            have hrec := ih cur (.rule c (da2 + da') (db2 + db')) yLo hpre hwfC (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hsh_eq : shiftSegs da2 db2 (expandRule G2.rules idx2) = shiftSegs (da2 + da') (db2 + db') (expandRule G2.rules c) := by
              rw [hexpR, shiftSegs_comp]
            rw [hsh_eq]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs (da2 + da') (db2 + db') (expandRule G2.rules c)) yLo)
              (show 5 * symTreeDepth G2.rules c + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | «repeat» c reps =>
            rw [hr2] at hrwf2 hexpR hdepR hreps_le; dsimp only [SegRule.wf, symTreeDepthStep, SegRule.repsOf] at hrwf2 hexpR hdepR hreps_le
            have hrec := ih cur (.repRange c da2 db2 reps) yLo hpre hwfC ⟨by omega, hreps_le⟩ (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c) 0 0 0 reps)) yLo)
              (show 5 * (ceilLog2 reps + 1 + symTreeDepth G2.rules c) + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | affineRepeat c a b reps =>
            rw [hr2] at hrwf2 hexpR hdepR hreps_le; dsimp only [SegRule.wf, symTreeDepthStep, SegRule.repsOf] at hrwf2 hexpR hdepR hreps_le
            have hrec := ih cur (.affRepRange c a b da2 db2 0 reps) yLo hpre hwfC ⟨by omega, hreps_le⟩ (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c) a b 0 reps)) yLo)
              (show 5 * (ceilLog2 reps + 1 + symTreeDepth G2.rules c) + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | cat l r =>
            rw [hr2] at hrwf2 hexpR hdepR; dsimp only [SegRule.wf, symTreeDepthStep] at hrwf2 hdepR
            have hL := ih cur (.rule l da2 db2) yLo hpre hwfC (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur (.rule l da2 db2) yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : (SymTask.rule l da2 db2).optHeight (buildSpans G2.rules) = segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l)) :=
              SymTask.optHeight_sound G2 (.rule l da2 db2) (by dsimp [SymTask.wf]; omega)
            rw [hyMid]
            have hR := ih cur1 (.rule r da2 db2) (optAddPos yLo (segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l))))
              hpre_cur1 hwf1 (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 (.rule r da2 db2)
                (optAddPos yLo (segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l)))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandRule G2.rules idx2) =
                shiftSegs da2 db2 (expandRule G2.rules l) ++ shiftSegs da2 db2 (expandRule G2.rules r) := by
              rw [hexpR, shiftSegs_append]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR _ _ yLo
              (symTreeDepth G2.rules idx2) (symTreeDepth G2.rules l) (symTreeDepth G2.rules r)
              (by omega) (by omega) (by omega) ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1
              he2 hwf2 hmax2 hr2' hsemR hlen2
        | geomRange dx0 a s0 b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hex1 : shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart 1) =
                [⟨dx0.scale (da2 + (jStart : Int) * a), s0 + db2 + (jStart : Int) * b⟩] := by
              simp only [expandGeomRunAux, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp]
              congr 1; congr 1
              · congr 1; omega
              · omega
            rw [hex1] at hh hTB_eq ⊢
            simp only [segsOptHeight, optAddPos, Option.some.injEq] at hh
            rw [hTB_eq]; subst hh
            exact compSym_leaf_step G1 cur hwfC hpre1 yLo (dx0.scale (da2 + (jStart : Int) * a))
              (s0 + db2 + (jStart : Int) * b) (ceilLog2 1) hK_pos
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.geomRange dx0 a s0 b da2 db2 jStart mid
            let tR := SymTask.geomRange dx0 a s0 b da2 db2 (jStart + mid) rem
            have hDL : ceilLog2 mid < ceilLog2 cnt := Nat.lt_of_succ_le (ceilLog2_div2_succ_le hge2)
            have hDR : ceilLog2 rem < ceilLog2 cnt := Nat.lt_of_succ_le (ceilLog2_sub_div2_succ_le hge2)
            have hL := ih cur tL yLo hpre hwfC (by dsimp [tL, SymTask.wf, mid]; omega) (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL (by dsimp [tL, SymTask.wf, mid]; omega)
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 (by dsimp [tR, SymTask.wf, rem]; omega) (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, expandGeomRunAux_eq_affineRepeat, expandGeomRunAux_eq_affineRepeat, expandGeomRunAux_eq_affineRepeat]
              rw [show cnt = mid + rem by omega, expandAffineRepeatAux_split]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt) (ceilLog2 mid) (ceilLog2 rem) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2
        | repRange c2 da2 db2 cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hrec := ih cur (.rule c2 da2 db2) yLo hpre hwfC htwf.1 (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hex1 : expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 1 = expandRule G2.rules c2 := by
              simp [expandAffineRepeatAux, shiftSegs_zero]
            rw [hex1]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandRule G2.rules c2)) yLo)
              (show 5 * symTreeDepth G2.rules c2 + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * (ceilLog2 1 + 1 + symTreeDepth G2.rules c2) + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.repRange c2 da2 db2 mid
            let tR := SymTask.repRange c2 da2 db2 rem
            have hDL : ceilLog2 mid + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [mid]; have := ceilLog2_div2_succ_le hge2; omega
            have hDR : ceilLog2 rem + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [rem, mid]; have := ceilLog2_sub_div2_succ_le hge2; omega
            have hL := ih cur tL yLo hpre hwfC ⟨htwf.1, by dsimp [mid]; omega⟩ (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL ⟨htwf.1, by dsimp [mid]; omega⟩
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 ⟨htwf.1, by dsimp [rem]; omega⟩ (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, show cnt = mid + rem by omega, expandAffineRepeatAux_split]
              have h0 : expandAffineRepeatAux (expandRule G2.rules c2) 0 0 (0 + mid) rem =
                  expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 rem := by
                have hoff := shiftSegs_expandAffineRepeatAux_offset (expandRule G2.rules c2) 0 0 mid 0 rem
                rw [Nat.add_zero, Int.mul_zero, shiftSegs_zero] at hoff
                rw [Nat.zero_add, ← hoff]
              rw [h0]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 mid + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 rem + 1 + symTreeDepth G2.rules c2) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2
        | affRepRange c2 a b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hrec := ih cur (.rule c2 (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b)) yLo hpre hwfC htwf.1 (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hex1 : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart 1) =
                shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b) (expandRule G2.rules c2) := by
              simp only [expandAffineRepeatAux, List.append_nil, shiftSegs_comp]
            rw [hex1]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b) (expandRule G2.rules c2)) yLo)
              (show 5 * symTreeDepth G2.rules c2 + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * (ceilLog2 1 + 1 + symTreeDepth G2.rules c2) + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.affRepRange c2 a b da2 db2 jStart mid
            let tR := SymTask.affRepRange c2 a b da2 db2 (jStart + mid) rem
            have hDL : ceilLog2 mid + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [mid]; have := ceilLog2_div2_succ_le hge2; omega
            have hDR : ceilLog2 rem + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [rem, mid]; have := ceilLog2_sub_div2_succ_le hge2; omega
            have hL := ih cur tL yLo hpre hwfC ⟨htwf.1, by dsimp [mid]; omega⟩ (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL ⟨htwf.1, by dsimp [mid]; omega⟩
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 ⟨htwf.1, by dsimp [rem]; omega⟩ (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, show cnt = mid + rem by omega, expandAffineRepeatAux_split]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 mid + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 rem + 1 + symTreeDepth G2.rules c2) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2

/-- Compressed overlap break count `K_comp(G1, G2)` on the active image `[0, H(G2)]` of `G2`. -/
def symOverlapBreaks (G1 G2 : SegSLP) : Nat :=
  match segsOptHeight G2.expand with
  | none => 0
  | some h2 => countSlopeChanges (sliceSegsX G1.expand none h2)

/-- Full symmetric `SegSLP ∘ SegSLP` composition (ZERO unrolling of `G1` or `G2`!). -/
def compSegSLP_sym_raw (G1 G2 : SegSLP) : List SegRule × Nat :=
  let spans1 := buildSpans G1.rules
  let spans2 := buildSpans G2.rules
  let tags1 := buildTags G1.rules
  match spans2[G2.root]? with
  | some (_, some h2) =>
    let cur0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
    let pBody := compSymAux G1 G2 spans1 spans2 tags1 (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none
    match spans1[G1.root]? with
    | some (some w1, _) =>
      match h2.cmp w1 with
      | .lt =>
        let pTail := splitRuleByXAux G1.rules spans1 G1.size pBody.1 G1.root h2
        (pTail.1 ++ [SegRule.cat pBody.2 pTail.2.2], pTail.1.length)
      | _ => pBody
    | _ => pBody
  | _ => (G1.rules, G1.root)

theorem compSegSLP_sym_raw_spec (G1 G2 : SegSLP) :
    let res := compSegSLP_sym_raw G1 G2
    SegRulesWF res.1 ∧
    res.2 < res.1.length ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps ∧
    res.1.length ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
      symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
    (∀ x : DyadPos, evalPtAux (expandRule res.1 res.2) x none =
      evalPtAux G1.expand (evalPtAux G2.expand x none) none) := by
  have hsp1 := buildSpans_sound G1.rules G1.wf
  have hsp2 := buildSpans_sound G2.rules G2.wf
  dsimp only [compSegSLP_sym_raw]
  rw [hsp2.2 G2.root G2.hroot]
  cases hh2 : segsOptHeight (expandRule G2.rules G2.root) with
  | none =>
    dsimp only
    have hnil2 := (segsOptHeight_none_iff _).mp hh2
    refine ⟨G1.wf, G1.hroot, Nat.le_max_left _ _, by dsimp [SegSLP.size]; omega, ?_⟩
    intro x; simp only [SegSLP.expand, hnil2, evalPtAux]
  | some h2 =>
    dsimp only
    have hne2 : G2.expand ≠ [] := fun h => by simp only [SegSLP.expand] at h; rw [h] at hh2; cases hh2
    obtain ⟨w2, hw2⟩ := segsOptWidth_some_of_ne_nil hne2
    let cur0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
    have hwf0 : SegRulesWF cur0 := segRulesWF_append_shifted G1.wf G2.wf
    have hmax0 : cur0.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps := by
      simp only [cur0, List.foldl_append, foldl_max_map_shiftIdx]
      have hgen : ∀ (l : List SegRule) (init : Nat),
          l.foldl (fun acc r => max acc r.repsOf) init ≤ max init (l.foldl (fun acc r => max acc r.repsOf) 1) := by
        intro l; induction l with
        | nil => intro init; simp; omega
        | cons x xs ih =>
          intro init; simp only [List.foldl_cons]
          have h1 := ih (max init x.repsOf)
          have h2 : xs.foldl (fun acc r => max acc r.repsOf) 1 ≤ xs.foldl (fun acc r => max acc r.repsOf) (max 1 x.repsOf) := by
            have hm : ∀ (ls : List SegRule) (a b : Nat), a ≤ b →
                ls.foldl (fun acc r => max acc r.repsOf) a ≤ ls.foldl (fun acc r => max acc r.repsOf) b := by
              intro ls; induction ls with
              | nil => intro _ _ h; exact h
              | cons y ys ihl => intro a b h; exact ihl (max a y.repsOf) (max b y.repsOf) (by omega)
            exact hm xs 1 (max 1 x.repsOf) (by omega)
          have hx : x.repsOf ≤ xs.foldl (fun acc r => max acc r.repsOf) (max 1 x.repsOf) :=
            Nat.le_trans (by omega) (foldl_max_ge xs (max 1 x.repsOf))
          omega
      exact hgen G2.rules (G1.rules.foldl (fun acc r => max acc r.repsOf) 1)
    have hbody := compSymAux_spec G1 G2 (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none
      ⟨[], by simp [cur0]⟩ hwf0 G2.hroot (by dsimp [SymTask.depth, SegSLP.symDepth]; omega)
    dsimp only at hbody ⊢
    generalize hpB : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules)
        (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none = pBody at hbody ⊢
    rcases pBody with ⟨curB, bodyIdx⟩; dsimp only at hbody ⊢
    obtain ⟨⟨eB, heB⟩, hwfB, hmaxB, hbody_lt, hsemB, hlenB⟩ := hbody
    simp only [SymTask.expand, shiftSegs_zero, SymTask.depth] at hsemB hlenB
    have hTB_eq : taskSlopeBreaks G1 G2.expand none = symOverlapBreaks G1 G2 := by
      unfold taskSlopeBreaks symOverlapBreaks SegSLP.expand; rfl
    change CompSymSem G1 G2.expand none (expandRule curB bodyIdx) at hsemB
    rw [show expandRule G2.rules G2.root = G2.expand from rfl] at hlenB
    rw [hTB_eq] at hlenB
    have hlen_cur0 : cur0.length = G1.size + G2.size := by simp [cur0, SegSLP.size]
    obtain ⟨hhBody, hevBody⟩ := hsemB.2 w2 h2 hw2 hh2
    have hwBody : segsOptWidth (expandRule curB bodyIdx) = some w2 := by rw [hsemB.1, hw2]
    have hev_le : ∀ x : DyadPos, x.cmp w2 ≠ .gt →
        evalPtAux (expandRule curB bodyIdx) x none = evalPtAux G1.expand (evalPtAux G2.expand x none) none := by
      intro x hx
      rw [hevBody x hx]
      exact evalPtAux_sliceSegsX G1.expand none h2 (evalPtAux G2.expand x none) (evalPtAux_le_height G2.expand w2 h2 x hw2 hh2 hx)
    have hcase_no_tail : (∀ h1, segsOptWidth G1.expand = some h1 → h2.cmp h1 ≠ .lt) →
        SegRulesWF curB ∧ bodyIdx < curB.length ∧
        curB.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps ∧
        curB.length ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
          symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
        (∀ x : DyadPos, evalPtAux (expandRule curB bodyIdx) x none =
          evalPtAux G1.expand (evalPtAux G2.expand x none) none) := by
      intro hge
      refine ⟨hwfB, hbody_lt, Nat.le_trans hmaxB hmax0, ?_, ?_⟩
      · rw [show symTreeDepth G2.rules G2.root = G2.symDepth from rfl, ← Nat.add_assoc] at hlenB
        omega
      · intro x
        cases hxw : x.cmp w2 with
        | lt | eq => exact hev_le x (by rw [hxw]; intro c; cases c)
        | gt =>
          obtain ⟨hB, hhB⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand none h2)
          rw [evalPtAux_of_gt_width hwBody (by rw [hhBody]; exact hhB) hxw,
              evalPtAux_of_gt_width hw2 hh2 hxw]
          cases hw1 : segsOptWidth G1.expand with
          | none =>
            have hnil1 := (segsOptWidth_none_iff _).mp hw1
            rw [hnil1] at hhB ⊢
            simp only [sliceSegsX, cutPrefixByX, segsOptWidth, segsOptHeight, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hhB
            subst hhB; rfl
          | some w1 =>
            have hne1 : G1.expand ≠ [] := fun h => by rw [h] at hw1; cases hw1
            obtain ⟨h1, hh1⟩ := segsOptHeight_some_of_ne_nil hne1
            have hge1 := hge w1 hw1
            cases hc21 : h2.cmp w1 with
            | lt => exact absurd hc21 hge1
            | eq =>
              have heq21 := (DyadPos.cmp_eq_iff h2 w1).mp hc21
              subst heq21
              rw [sliceSegsX_full hw1, hh1] at hhB; injection hhB with hEq; subst hEq
              rw [evalPtAux_of_gt_width hw1 hh1 (DyadPos.cmp_gt_add_left h2 (x.sub w2)), DyadPos.add_sub_left]
            | gt =>
              have hS : sliceSegsX G1.expand none h2 = G1.expand ++ [⟨h2.sub w1, 0⟩] := by
                simp only [sliceSegsX, cutPrefixByX, hw1, hc21]
              rw [hS, segsOptHeight_append, hh1] at hhB
              simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hhB
              subst hhB
              have hgt_sum : (h2.add (x.sub w2)).cmp w1 = .gt :=
                DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc21) (DyadPos.cmp_lt_add_right h2 (x.sub w2)))
              rw [evalPtAux_of_gt_width hw1 hh1 hgt_sum, DyadPos.add_sub_right hc21, DyadPos.add_assoc]
    rw [hsp1.2 G1.root G1.hroot]
    cases hw1 : segsOptWidth (expandRule G1.rules G1.root) with
    | none =>
      dsimp only
      exact hcase_no_tail (fun w1 hw1' => by change segsOptWidth (expandRule G1.rules G1.root) = some w1 at hw1'; rw [hw1] at hw1'; cases hw1')
    | some w1 =>
      dsimp only
      cases hc21 : h2.cmp w1 with
      | eq | gt =>
        dsimp only
        exact hcase_no_tail (fun w1' hw1' => by
          change segsOptWidth (expandRule G1.rules G1.root) = some w1' at hw1'
          rw [hw1] at hw1'; injection hw1' with hEq; subst hEq; rw [hc21]; intro c; cases c)
      | lt =>
        dsimp only
        have hpre1B : ∃ ext, curB = G1.rules ++ ext :=
          ⟨G2.rules.map (SegRule.shiftIdx G1.size) ++ eB, by rw [heB]; simp only [cur0, List.append_assoc]⟩
        have hspl := splitRuleByXAux_spec G1.rules G1.wf G1.size curB G1.root h2 w1
          hpre1B hwfB G1.hroot G1.hroot hw1 hc21
        dsimp only at hspl ⊢
        generalize hpT : splitRuleByXAux G1.rules (buildSpans G1.rules) G1.size curB G1.root h2 = pTail at hspl ⊢
        rcases pTail with ⟨curT, _, tailIdx⟩; dsimp only at hspl ⊢
        obtain ⟨⟨eT, heT⟩, hwfT, hmaxT, _, htail_lt, _, hexpT, hlenT⟩ := hspl
        have hbody_ltT : bodyIdx < curT.length := by rw [heT]; simp; omega
        have hwf' : SegRulesWF (curT ++ [SegRule.cat bodyIdx tailIdx]) := segRulesWF_append_extra hwfT (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; omega)
        have hmax' : (curT ++ [SegRule.cat bodyIdx tailIdx]).foldl (fun acc r => max acc r.repsOf) 1 ≤
            curT.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound curT [SegRule.cat bodyIdx tailIdx] (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge curT 1)
        have hg0 : (curT ++ [SegRule.cat bodyIdx tailIdx])[curT.length]? = some (SegRule.cat bodyIdx tailIdx) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨hwf', by simp, Nat.le_trans hmax' (Nat.le_trans hmaxT (Nat.le_trans hmaxB hmax0)), ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          rw [show ruleDepth G1.rules G1.root = G1.dagDepth from rfl] at hlenT
          rw [show symTreeDepth G2.rules G2.root = G2.symDepth from rfl, ← Nat.add_assoc] at hlenB
          omega
        · intro x
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfT _ bodyIdx hbody_ltT,
              heT, expandRule_append_prefix hwfB eT bodyIdx hbody_lt,
              ← heT, expandRule_append_prefix hwfT _ tailIdx htail_lt, hexpT]
          have happ := evalPtAux_append_split (expandRule curB bodyIdx) (splitSegsByX (expandRule G1.rules G1.root) h2).2 x none
          rw [hwBody] at happ; dsimp only at happ
          cases hxw : x.cmp w2 with
          | lt | eq =>
            rw [hxw] at happ; rw [happ]
            exact hev_le x (by rw [hxw]; intro c; cases c)
          | gt =>
            have hS_eq : sliceSegsX G1.expand none h2 = (splitSegsByX G1.expand h2).1 :=
              cutPrefixByX_of_le hw1 (by rw [hc21]; intro c; cases c)
            obtain ⟨hB, hhB⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand none h2)
            rw [hxw, hhBody, hhB] at happ; simp only [optAddPos] at happ
            rw [happ, evalPtAux_yAcc_eq _ (x.sub w2) (some hB), evalPtAux_of_gt_width hw2 hh2 hxw]
            have happ1 := evalPtAux_append_split (splitSegsByX G1.expand h2).1 (splitSegsByX G1.expand h2).2 (h2.add (x.sub w2)) none
            rw [evalPtAux_splitSegsByX] at happ1
            have hw1l := (segsOptWidth_splitSegsByX G1.expand h2 w1 hw1).1 (by rw [hc21]; intro c; cases c)
            rw [hw1l] at happ1; dsimp only at happ1
            rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, ← hS_eq, hhB] at happ1
            simp only [optAddPos] at happ1
            rw [happ1, evalPtAux_yAcc_eq _ (x.sub w2) (some hB)]; rfl

def compSegSLP_sym (G1 G2 : SegSLP) : SegSLP :=
  let res := compSegSLP_sym_raw G1 G2
  have h := compSegSLP_sym_raw_spec G1 G2
  ⟨res.1, h.1, res.2, h.2.1⟩

/-- Headline Theorem 1A: Full Symmetric `SegSLP ∘ SegSLP` Composition Soundness (ZERO unrolling!). -/
theorem theorem_compSegSLP_sym_sound (G1 G2 : SegSLP) :
    (compSegSLP_sym G1 G2).toPA = G2.toPA.comp G1.toPA ∧
    ∀ x : DyadPos, evalSegSLP (compSegSLP_sym G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
  have hspec := compSegSLP_sym_raw_spec G1 G2
  have heval : ∀ x : DyadPos, (compSegSLP_sym G1 G2).toPA.evalPt x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
    intro x
    simp only [SegSLP.toPA, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs]
    exact hspec.2.2.2.2 x
  have hpa : (compSegSLP_sym G1 G2).toPA = G2.toPA.comp G1.toPA := by
    apply theorem_pa_ext_of_evalPt
    intro x; rw [theorem_comp_evalPt]; exact heval x
  refine ⟨hpa, fun x => ?_⟩
  rw [theorem_evalSegSLP_sound, heval]

/-- Headline Theorem 1B: Compressed Size & `maxReps` Preservation for Symmetric `compSegSLP_sym`! -/
theorem theorem_compSegSLP_sym_size_and_reps (G1 G2 : SegSLP) :
    (compSegSLP_sym G1 G2).size ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
      symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
    (compSegSLP_sym G1 G2).maxReps ≤ max G1.maxReps G2.maxReps ∧
    G2.symDepth ≤ (G2.dagDepth + 1) * (log2Nat (G2.maxReps + 1) + 3) := by
  have hspec := compSegSLP_sym_raw_spec G1 G2
  exact ⟨hspec.2.2.2.1, hspec.2.2.1, symTreeDepth_le_dagDepth_mul_log G2⟩

/-! ============================================================================
    PART 2: `OrbitBox` Invariant-Subinterval Family & Automatic `O(1)` `.affineRepeat`
            Self-Squaring (`trySelfSquareOrbitBox`, `compSegSLP_sym_auto`, `compSegSLP_self_square_O1`)
    ============================================================================ -/

private theorem int_succ_mul (m : Nat) (s : Int) : ((m + 1 : Nat) : Int) * s = (m : Int) * s + s := by
  rw [Int.natCast_add, Int.add_mul]; simp

private theorem int_neg_add_self (x : Int) : -x + x = 0 := by omega

theorem DyadPos.add_self_eq_scale_one (d : DyadPos) : d.add d = d.scale 1 := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.add_eqv d d) ?_
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  simp only [DyadInt.add, DyadInt.ofDyadPos, DyadPos.scale, DyadPos.mant, Int.le_refl, ↓reduceIte,
             Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one] at he1 he2 ⊢
  have hsp : (d.exp + 1 - e).toNat = (d.exp - e).toNat + 1 := by omega
  rw [hsp, Nat.pow_succ, Int.natCast_mul, Int.add_mul, ← Int.mul_assoc]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h2]; omega

theorem DyadPos.scale_lt_of_lt_exp (d : DyadPos) {e1 e2 : Int} (h : e1 < e2) :
    (d.scale e1).cmp (d.scale e2) = .lt := by
  have hsc := DyadPos.cmp_scale d (d.scale (e2 - e1)) e1
  rw [DyadPos.scale_add_exp, show e2 - e1 + e1 = e2 by omega] at hsc
  rw [hsc]
  have hpow : ∀ m : Nat, d.cmp (d.scale ((m + 1 : Nat) : Int)) = .lt := by
    intro m; induction m with
    | zero =>
      change d.cmp (d.scale 1) = .lt
      rw [← DyadPos.add_self_eq_scale_one]
      exact DyadPos.cmp_lt_add_right d d
    | succ k ih =>
      have hstep : d.scale ((k + 1 + 1 : Nat) : Int) = (d.scale ((k + 1 : Nat) : Int)).scale 1 := by
        rw [DyadPos.scale_add_exp]; congr 1
      rw [hstep, ← DyadPos.add_self_eq_scale_one]
      exact DyadPos.cmp_lt_trans ih (DyadPos.cmp_lt_add_right _ _)
  have hge : ∃ m : Nat, e2 - e1 = ((m + 1 : Nat) : Int) := ⟨(e2 - e1).toNat - 1, by omega⟩
  rcases hge with ⟨m, hm⟩
  rw [hm]; exact hpow m

/-- Invariant-subinterval `OrbitBox` specification:
    `G_B = [⟨lo, 0⟩, ⟨x0, +s⟩] ++ B ++ [⟨2 * H(B), -1⟩]` with `s ≥ 1` and `W(B) + x0 = 2^s * x0`. -/
structure OrbitBox where
  core  : SegSLP
  lo    : DyadPos
  x0    : DyadPos
  s     : Int
  hs    : 1 ≤ s
  wb    : DyadPos
  hb    : DyadPos
  hwb   : segsOptWidth core.expand = some wb
  hhb   : segsOptHeight core.expand = some hb
  hbox  : wb.add x0 = x0.scale s

def orbitBoxP2 (B : List Seg) (s : Int) (m : Nat) : List Seg :=
  shiftSegs (-((m : Int) * s)) ((m : Int) * s) (expandAffineRepeatAux B s (-(s + 1)) 0 (m + 1))

theorem orbitBoxP2_succ (B : List Seg) (s : Int) (m : Nat) :
    orbitBoxP2 B s (m + 1) =
    shiftSegs (-(((m + 1 : Nat) : Int) * s)) (((m + 1 : Nat) : Int) * s) B ++
    shiftSegs 0 (-1) (orbitBoxP2 B s m) := by
  unfold orbitBoxP2
  rw [show m + 1 + 1 = 1 + (m + 1) by omega, expandAffineRepeatAux_split, shiftSegs_append]
  congr 1
  · simp [expandAffineRepeatAux, shiftSegs_zero]
  · have hoff := shiftSegs_expandAffineRepeatAux_offset B s (-(s + 1)) 1 0 (m + 1)
    rw [Nat.add_zero] at hoff; rw [← hoff, shiftSegs_comp, shiftSegs_comp]
    congr 1
    · rw [int_succ_mul m s]; omega
    · rw [int_succ_mul m s]; omega

theorem orbitBoxP2_width (B : List Seg) (wb x0 : DyadPos) (s : Int)
    (hwb : segsOptWidth B = some wb) (hbox : wb.add x0 = x0.scale s) :
    ∀ m : Nat, ∃ wP2 : DyadPos,
      segsOptWidth (orbitBoxP2 B s m) = some wP2 ∧
      (x0.scale (-((m : Int) * s))).add wP2 = x0.scale s := by
  intro m; induction m with
  | zero =>
    refine ⟨wb, ?_, ?_⟩
    · simp only [orbitBoxP2, Int.natCast_zero, Int.zero_mul, Int.neg_zero, shiftSegs_zero,
                 expandAffineRepeatAux, List.append_nil, hwb]
    · simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero]
      rw [DyadPos.add_comm]; exact hbox
  | succ k ih =>
    rcases ih with ⟨wPrev, hwPrev, hsumPrev⟩
    refine ⟨(wb.scale (-(((k + 1 : Nat) : Int) * s))).add wPrev, ?_, ?_⟩
    · rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, hwb,
          segsOptWidth_shiftSegs, hwPrev]
      simp [optScalePos, optAddPos, DyadPos.scale_zero]
    · rw [← DyadPos.add_assoc, ← DyadPos.scale_add, DyadPos.add_comm x0 wb, hbox,
          DyadPos.scale_add_exp, int_succ_mul k s, show s + -((k : Int) * s + s) = -((k : Int) * s) by omega]
      exact hsumPrev

theorem orbitBoxP2_height (B : List Seg) (hb : DyadPos) (s : Int)
    (hhb : segsOptHeight B = some hb) :
    ∀ m : Nat, ∃ hP2 : DyadPos,
      segsOptHeight (orbitBoxP2 B s m) = some hP2 ∧
      hP2.add (hb.scale (-(m : Int))) = hb.scale 1 := by
  intro m; induction m with
  | zero =>
    refine ⟨hb, ?_, ?_⟩
    · simp only [orbitBoxP2, Int.natCast_zero, Int.zero_mul, Int.neg_zero, shiftSegs_zero,
                 expandAffineRepeatAux, List.append_nil, hhb]
    · simp only [Int.natCast_zero, Int.neg_zero, DyadPos.scale_zero]
      exact DyadPos.add_self_eq_scale_one hb
  | succ k ih =>
    rcases ih with ⟨hPrev, hhPrev, hsumPrev⟩
    refine ⟨hb.add (hPrev.scale (-1)), ?_, ?_⟩
    · rw [orbitBoxP2_succ, segsOptHeight_append, segsOptHeight_shiftSegs, hhb,
          segsOptHeight_shiftSegs, hhPrev]
      simp only [optScalePos, optAddPos, int_neg_add_self, Int.zero_add, DyadPos.scale_zero]
    · rw [DyadPos.add_assoc,
          show hb.scale (-(((k + 1 : Nat) : Int))) = (hb.scale (-(k : Int))).scale (-1) by
            rw [DyadPos.scale_add_exp]; congr 1; omega,
          ← DyadPos.scale_add, hsumPrev, DyadPos.scale_add_exp,
          show (1 : Int) + -1 = 0 by omega, DyadPos.scale_zero]
      exact DyadPos.add_self_eq_scale_one hb

/-- Constant-size (`box.core.size + 8` rules!) `SegSLP` encoding `G_B^n` for ANY `n ≥ 1`. -/
def orbitBoxRules (box : OrbitBox) (n : Nat) : List SegRule :=
  let k := box.core.size
  let m : Nat := n - 1
  box.core.rules ++
    [ .single ⟨box.lo, 0⟩,
      .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
      .affineRepeat box.core.root box.s (-(box.s + 1)) n,
      .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
      .single ⟨box.hb.scale 1, -(n : Int)⟩,
      .cat k (k + 1),
      .cat (k + 5) (k + 3),
      .cat (k + 6) (k + 4) ]

theorem orbitBoxRules_wf (box : OrbitBox) (n : Nat) : SegRulesWF (orbitBoxRules box n) := by
  unfold orbitBoxRules
  have hroot := box.core.hroot
  exact segRulesWF_append_extra box.core.wf (fun j hj => by
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
    | 2, _ => exact Nat.lt_trans hroot (by simp)
    | 3, _ => simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]; omega
    | 4, _ => trivial
    | 5, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | 6, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | 7, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | _ + 8, hj => simp at hj; omega)

def orbitBoxSegSLP (box : OrbitBox) (n : Nat) : SegSLP :=
  ⟨orbitBoxRules box n, orbitBoxRules_wf box n, box.core.size + 7,
   by simp [orbitBoxRules, SegSLP.size]⟩

theorem orbitBoxSegSLP_size (box : OrbitBox) (n : Nat) :
    (orbitBoxSegSLP box n).size = box.core.size + 8 := by
  simp [orbitBoxSegSLP, SegSLP.size, orbitBoxRules]

theorem orbitBoxSegSLP_maxReps (box : OrbitBox) (n : Nat) :
    (orbitBoxSegSLP box n).maxReps ≤ max box.core.maxReps n := by
  unfold SegSLP.maxReps orbitBoxSegSLP orbitBoxRules
  have h1 : 1 ≤ max box.core.maxReps n := Nat.le_trans (foldl_max_ge box.core.rules 1) (Nat.le_max_left _ _)
  rw [List.foldl_append]
  have hgen : ∀ (extra : List SegRule) (init : Nat),
      init ≤ max box.core.maxReps n → (∀ r ∈ extra, r.repsOf ≤ max box.core.maxReps n) →
      extra.foldl (fun acc r => max acc r.repsOf) init ≤ max box.core.maxReps n := by
    intro extra; induction extra with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hall
      simp only [List.foldl_cons]
      have hx := hall x (List.Mem.head _)
      exact ih (max init x.repsOf) (by omega) (fun r hr => hall r (List.Mem.tail _ hr))
  refine hgen _ _ (Nat.le_max_left _ _) (fun r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [SegRule.repsOf]; omega)

theorem orbitBoxSegSLP_expand (box : OrbitBox) (m : Nat) :
    (orbitBoxSegSLP box (m + 1)).expand =
    ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) ++
    [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩] := by
  unfold SegSLP.expand orbitBoxSegSLP
  have hwf := orbitBoxRules_wf box (m + 1)
  let k := box.core.size
  let extra : List SegRule :=
    [ .single ⟨box.lo, 0⟩,
      .single ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩,
      .affineRepeat box.core.root box.s (-(box.s + 1)) (m + 1),
      .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
      .single ⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩,
      .cat k (k + 1),
      .cat (k + 5) (k + 3),
      .cat (k + 6) (k + 4) ]
  have hrules : orbitBoxRules box (m + 1) = box.core.rules ++ extra := by
    simp [orbitBoxRules, extra, k]
  dsimp only; rw [hrules] at hwf ⊢
  have hg : ∀ j < 8, (box.core.rules ++ extra)[k + j]? = extra[j]? := fun j _ => by
    rw [List.getElem?_append_right (by simp [k, SegSLP.size]), show k + j - box.core.rules.length = j by simp [k, SegSLP.size]]
  have h0 : (box.core.rules ++ extra)[k]? = some (.single ⟨box.lo, 0⟩) := by
    have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have h1 : (box.core.rules ++ extra)[k + 1]? = some (.single ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩) := hg 1 (by omega)
  have h2 : (box.core.rules ++ extra)[k + 2]? = some (.affineRepeat box.core.root box.s (-(box.s + 1)) (m + 1)) := hg 2 (by omega)
  have h3 : (box.core.rules ++ extra)[k + 3]? = some (.shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s)) := hg 3 (by omega)
  have h4 : (box.core.rules ++ extra)[k + 4]? = some (.single ⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩) := hg 4 (by omega)
  have h5 : (box.core.rules ++ extra)[k + 5]? = some (.cat k (k + 1)) := hg 5 (by omega)
  have h6 : (box.core.rules ++ extra)[k + 6]? = some (.cat (k + 5) (k + 3)) := hg 6 (by omega)
  have h7 : (box.core.rules ++ extra)[k + 7]? = some (.cat (k + 6) (k + 4)) := hg 7 (by omega)
  rw [expandRule_eq_of_getElem? hwf h7]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h6, expandRule_eq_of_getElem? hwf h4]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h5, expandRule_eq_of_getElem? hwf h3]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h0, expandRule_eq_of_getElem? hwf h1, expandRule_eq_of_getElem? hwf h2]; dsimp only
  rw [expandRule_append_prefix box.core.wf extra box.core.root box.core.hroot]
  rfl

theorem orbitBoxSegSLP_width_height (box : OrbitBox) (m : Nat) :
    segsOptWidth (orbitBoxSegSLP box (m + 1)).expand = some ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) ∧
    segsOptHeight (orbitBoxSegSLP box (m + 1)).expand = some ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) := by
  rw [orbitBoxSegSLP_expand]
  obtain ⟨wP2, hwP2, hsumW⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP2, hhP2, hsumH⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  constructor
  · rw [segsOptWidth_append, segsOptWidth_append, hwP2]
    simp only [segsOptWidth, optAddPos, DyadPos.add_assoc, hsumW]
  · rw [segsOptHeight_append, segsOptHeight_append, hhP2]
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s,
               show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega,
               show (1 : Int) + -((m + 1 : Nat) : Int) = -(m : Int) by omega,
               DyadPos.add_assoc, hsumH]

/-- Exact piecewise evaluation of `G_B^{m+1}` across its 4 canonical blocks (reused for `G_B ∘ G_B^n = G_B^{n+1}`). -/
private theorem orbitBox_eval_decomp (box : OrbitBox) (m : Nat) (x : DyadPos) :
    let P2 := orbitBoxP2 box.core.expand box.s m
    let W := (box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)
    let w1 := box.x0.scale (-((m : Int) * box.s))
    (x.cmp box.lo ≠ .gt → evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = x) ∧
    (∀ u : DyadPos, x = box.lo.add u → u.cmp w1 ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = box.lo.add (u.scale (((m + 1 : Nat) : Int) * box.s))) ∧
    (∀ wP2 u : DyadPos, segsOptWidth P2 = some wP2 → x = (box.lo.add w1).add u → u.cmp wP2 ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = (box.lo.add (box.x0.scale box.s)).add (evalPtAux P2 u none)) ∧
    (∀ hP2 u : DyadPos, segsOptHeight P2 = some hP2 → x = (box.lo.add (box.x0.scale box.s)).add u → u.cmp (box.hb.scale 1) ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none =
        ((box.lo.add (box.x0.scale box.s)).add hP2).add (u.scale (-((m + 1 : Nat) : Int)))) ∧
    (x.cmp W = .gt → evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = x) := by
  dsimp only
  obtain ⟨wP20, hwP20, hsumW⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP20, hhP20, hsumH⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  have hW_exp : segsOptWidth ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) = some (box.lo.add (box.x0.scale box.s)) := by
    rw [segsOptWidth_append, hwP20]; simp only [segsOptWidth, optAddPos, DyadPos.add_assoc, hsumW]
  have hH_exp : segsOptHeight ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) = some ((box.lo.add (box.x0.scale box.s)).add hP20) := by
    rw [segsOptHeight_append, hhP20]
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s, show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega]
  have hprefix_w : segsOptWidth ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] : List Seg) =
      some (box.lo.add (box.x0.scale (-((m : Int) * box.s)))) := by simp [segsOptWidth, optAddPos]
  have hprefix_h : segsOptHeight ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] : List Seg) =
      some (box.lo.add (box.x0.scale box.s)) := by
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s, show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hle
    rw [orbitBoxSegSLP_expand, List.append_assoc, List.cons_append, evalPtAux_head_le _ _ x hle, DyadPos.scale_zero]
  · intro u hx hu; subst hx
    rw [orbitBoxSegSLP_expand, List.append_assoc, List.cons_append, evalPtAux_head_gt, DyadPos.scale_zero]
    rw [List.cons_append, evalPtAux_head_le _ _ u hu]
  · intro wP2 u hwP2 hx hu; subst hx
    rw [hwP20] at hwP2; injection hwP2 with hEq; subst hEq
    have hle_tot : ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u).cmp (box.lo.add (box.x0.scale box.s)) ≠ .gt := by
      rw [DyadPos.add_assoc, DyadPos.cmp_add_left, ← hsumW, DyadPos.cmp_add_left]; exact hu
    rw [orbitBoxSegSLP_expand]
    have happ1 := evalPtAux_append_split
      ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++ orbitBoxP2 box.core.expand box.s m)
      [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩]
      ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u) none
    rw [hW_exp] at happ1; dsimp only at happ1
    cases hc : ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u).cmp (box.lo.add (box.x0.scale box.s)) with
    | gt => exact absurd hc hle_tot
    | lt | eq =>
      rw [hc] at happ1; rw [happ1]
      have happ2 := evalPtAux_append_split [⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩]
        (orbitBoxP2 box.core.expand box.s m) ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u) none
      rw [hprefix_w] at happ2; dsimp only at happ2
      rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hprefix_h] at happ2
      simp only [optAddPos] at happ2
      rw [happ2, evalPtAux_yAcc_eq _ u (some (box.lo.add (box.x0.scale box.s)))]; rfl
  · intro hP2 u hhP2 hx hu; subst hx
    rw [hhP20] at hhP2; injection hhP2 with hEq; subst hEq
    rw [orbitBoxSegSLP_expand]
    have happ := evalPtAux_append_split
      ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++ orbitBoxP2 box.core.expand box.s m)
      [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩]
      ((box.lo.add (box.x0.scale box.s)).add u) none
    rw [hW_exp] at happ; dsimp only at happ
    rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hH_exp] at happ
    simp only [optAddPos] at happ
    rw [happ, evalPtAux_yAcc_eq _ u (some ((box.lo.add (box.x0.scale box.s)).add hP20)),
        evalPtAux_head_le _ _ u hu]; rfl
  · intro hgt
    obtain ⟨hW, hH⟩ := orbitBoxSegSLP_width_height box m
    rw [evalPtAux_of_gt_width hW hH hgt, DyadPos.add_comm]
    exact DyadPos.sub_add_cancel hgt

/-- Exact step composition law: `G_B ∘ G_B^{m+1} = G_B^{m+2}` (ZERO unrolling of `B`!). -/
theorem orbitBoxSegSLP_comp_succ (box : OrbitBox) (m : Nat) :
    (orbitBoxSegSLP box (m + 1)).toPA.comp (orbitBoxSegSLP box 1).toPA =
    (orbitBoxSegSLP box (m + 2)).toPA := by
  apply theorem_pa_ext_of_evalPt
  intro x
  rw [theorem_comp_evalPt]
  simp only [SegSLP.toPA, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs]
  obtain ⟨wP2m, hwP2m, hsumWm⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP2m, hhP2m, hsumHm⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  obtain ⟨wP2s, hwP2s, hsumWs⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox (m + 1)
  obtain ⟨hP2s, hhP2s, hsumHs⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb (m + 1)
  have hB1_w : segsOptWidth (orbitBoxP2 box.core.expand box.s 0) = some box.wb := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero, box.hwb]
  have hB1_h : segsOptHeight (orbitBoxP2 box.core.expand box.s 0) = some box.hb := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero, box.hhb]
  have hB1_eq : orbitBoxP2 box.core.expand box.s 0 = box.core.expand := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero]
  have hdec1 := orbitBox_eval_decomp box 0
  have hdecM := orbitBox_eval_decomp box m
  have hdecS := orbitBox_eval_decomp box (m + 1)
  -- Case split on x across the 4 exact domain intervals of G_B^{m+2}:
  cases hlo : x.cmp box.lo with
  | lt | eq =>
    have hle : x.cmp box.lo ≠ .gt := by rw [hlo]; intro c; cases c
    rw [(hdecM x).1 hle, (hdec1 x).1 hle, (hdecS x).1 hle]
  | gt =>
    let u0 := x.sub box.lo
    have hx0 : x = box.lo.add u0 := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hlo).symm
    let w1s := box.x0.scale (-(((m + 1 : Nat) : Int) * box.s))
    let w1m := box.x0.scale (-((m : Int) * box.s))
    have hw1_step : w1s.add (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) = w1m := by
      dsimp only [w1s, w1m]
      rw [← DyadPos.scale_add, DyadPos.add_comm box.x0 box.wb, box.hbox, DyadPos.scale_add_exp, int_succ_mul m box.s]
      congr 1; omega
    cases hu1 : u0.cmp w1s with
    | lt | eq =>
      have hle_s : u0.cmp w1s ≠ .gt := by rw [hu1]; intro c; cases c
      have hlt_m : u0.cmp w1m = .lt := by
        rw [← hw1_step]; exact DyadPos.cmp_le_lt_trans hle_s (DyadPos.cmp_lt_add_right w1s _)
      rw [(hdecM x).2.1 u0 hx0 (by rw [hlt_m]; intro c; cases c)]
      rw [(hdecS x).2.1 u0 hx0 hle_s]
      have hle_x0 : (u0.scale (((m + 1 : Nat) : Int) * box.s)).cmp (box.x0.scale (-(((0 : Nat) : Int) * box.s))) ≠ .gt := by
        simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero]
        have hsc := DyadPos.cmp_scale u0 w1s (((m + 1 : Nat) : Int) * box.s)
        dsimp only [w1s] at hsc
        rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero] at hsc
        rw [hsc]; exact hle_s
      rw [(hdec1 _).2.1 _ rfl hle_x0]
      rw [DyadPos.scale_add_exp, show ((0 + 1 : Nat) : Int) = 1 from rfl, Int.one_mul, int_succ_mul (m + 1) box.s]
    | gt =>
      cases hu2 : u0.cmp w1m with
      | lt | eq =>
        -- Copy 0 of P2(m+1): `x = lo + w1s + v` with `v ≤ wb * 2^{-(m+1)s}`
        have hle_m : u0.cmp w1m ≠ .gt := by rw [hu2]; intro c; cases c
        let v := u0.sub w1s
        have hu0_v : u0 = w1s.add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu1).symm
        have hv_le_c0 : v.cmp (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) ≠ .gt := by
          rw [← DyadPos.cmp_add_left w1s, ← hu0_v, hw1_step]; exact hle_m
        have hv_le_p2s : v.cmp wP2s ≠ .gt := by
          have hw_split : wP2s = (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add wP2m := by
            have hw2 := hwP2s
            rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, box.hwb,
                segsOptWidth_shiftSegs, hwP2m] at hw2
            simp only [optScalePos, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hw2
            exact hw2.symm
          rw [hw_split]; exact DyadPos.cmp_le_trans hv_le_c0 (by rw [DyadPos.cmp_lt_add_right]; intro c; cases c)
        have hxv : x = (box.lo.add w1s).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
        rw [(hdecM x).2.1 u0 hx0 hle_m, (hdecS x).2.2.1 wP2s v hwP2s hxv hv_le_p2s]
        have hu_sc : u0.scale (((m + 1 : Nat) : Int) * box.s) = box.x0.add (v.scale (((m + 1 : Nat) : Int) * box.s)) := by
          rw [hu0_v, DyadPos.scale_add]; dsimp only [w1s]
          rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero]
        have hv_sc_le : (v.scale (((m + 1 : Nat) : Int) * box.s)).cmp box.wb ≠ .gt := by
          have hsc := DyadPos.cmp_scale v (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) (((m + 1 : Nat) : Int) * box.s)
          rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero] at hsc
          rw [hsc]; exact hv_le_c0
        have hy_eq : box.lo.add (u0.scale (((m + 1 : Nat) : Int) * box.s)) =
            (box.lo.add (box.x0.scale (-(((0 : Nat) : Int) * box.s)))).add (v.scale (((m + 1 : Nat) : Int) * box.s)) := by
          simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero, hu_sc, DyadPos.add_assoc]
        rw [(hdec1 _).2.2.1 box.wb _ hB1_w hy_eq hv_sc_le, hB1_eq]
        congr 1
        have happ := evalPtAux_append_split
          (shiftSegs (-(((m + 1 : Nat) : Int) * box.s)) (((m + 1 : Nat) : Int) * box.s) box.core.expand)
          (shiftSegs 0 (-1) (orbitBoxP2 box.core.expand box.s m)) v none
        rw [← orbitBoxP2_succ, segsOptWidth_shiftSegs, box.hwb] at happ; dsimp only [optScalePos] at happ
        cases hvc : v.cmp (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) with
        | gt => exact absurd hvc hv_le_c0
        | lt | eq =>
          rw [hvc] at happ; rw [happ]
          rw [evalPtAux_shiftSegs _ _ box.core.expand box.wb v box.hwb hv_le_c0]
          simp only [Int.neg_neg, int_neg_add_self, DyadPos.scale_zero]
      | gt =>
        cases hu3 : u0.cmp (box.x0.scale box.s) with
        | lt | eq =>
          -- Copies 1..m+1 of P2(m+1) = shiftSegs 0 (-1) (P2(m)):
          have hle_xs : u0.cmp (box.x0.scale box.s) ≠ .gt := by rw [hu3]; intro c; cases c
          let v := u0.sub w1m
          have hu0_v : u0 = w1m.add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu2).symm
          have hv_le_p2m : v.cmp wP2m ≠ .gt := by
            rw [← DyadPos.cmp_add_left w1m, ← hu0_v, hsumWm]; exact hle_xs
          have hxv_m : x = (box.lo.add w1m).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
          have hxv_s : x = (box.lo.add w1s).add ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v) := by
            rw [hx0, hu0_v, ← hw1_step, DyadPos.add_assoc, DyadPos.add_assoc]
          have hw_split : wP2s = (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add wP2m := by
            have hw2 := hwP2s
            rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, box.hwb,
                segsOptWidth_shiftSegs, hwP2m] at hw2
            simp only [optScalePos, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hw2
            exact hw2.symm
          have hv_le_p2s : ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v).cmp wP2s ≠ .gt := by
            rw [hw_split, DyadPos.cmp_add_left]; exact hv_le_p2m
          rw [(hdecM x).2.2.1 wP2m v hwP2m hxv_m hv_le_p2m]
          rw [(hdecS x).2.2.1 wP2s _ hwP2s hxv_s hv_le_p2s]
          have hev_le_h1 : (evalPtAux (orbitBoxP2 box.core.expand box.s m) v none).cmp (box.hb.scale 1) ≠ .gt := by
            have h1 := evalPtAux_le_height _ wP2m hP2m v hwP2m hhP2m hv_le_p2m
            have hlt2 : hP2m.cmp (box.hb.scale 1) = .lt := by rw [← hsumHm]; exact DyadPos.cmp_lt_add_right hP2m _
            have hlt3 := DyadPos.cmp_le_lt_trans h1 hlt2
            rw [hlt3]; intro c; cases c
          rw [(hdec1 _).2.2.2.1 box.hb _ hB1_h rfl hev_le_h1]
          have happ := evalPtAux_append_split
            (shiftSegs (-(((m + 1 : Nat) : Int) * box.s)) (((m + 1 : Nat) : Int) * box.s) box.core.expand)
            (shiftSegs 0 (-1) (orbitBoxP2 box.core.expand box.s m))
            ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v) none
          rw [← orbitBoxP2_succ, segsOptWidth_shiftSegs, box.hwb] at happ; dsimp only [optScalePos] at happ
          rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, segsOptHeight_shiftSegs, box.hhb] at happ
          simp only [optScalePos, int_neg_add_self, DyadPos.scale_zero, optAddPos] at happ
          rw [happ, evalPtAux_yAcc_eq _ v (some box.hb)]
          rw [evalPtAux_shiftSegs 0 (-1) _ wP2m v hwP2m (by rw [DyadPos.scale_zero]; exact hv_le_p2m)]
          simp only [optAddRight, Int.neg_zero, Int.zero_add, DyadPos.scale_zero, DyadPos.add_assoc,
                     show -((0 + 1 : Nat) : Int) = -1 from rfl]
        | gt =>
          -- Right contraction block `[lo + x0*2^s, lo + x0*2^s + 2*hb]` or trailing ray `> W`:
          let v := u0.sub (box.x0.scale box.s)
          have hu0_v : u0 = (box.x0.scale box.s).add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu3).symm
          have hxv : x = (box.lo.add (box.x0.scale box.s)).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
          cases hv2 : v.cmp (box.hb.scale 1) with
          | lt | eq =>
            have hle_2hb : v.cmp (box.hb.scale 1) ≠ .gt := by rw [hv2]; intro c; cases c
            rw [(hdecM x).2.2.2.1 hP2m v hhP2m hxv hle_2hb]
            rw [(hdecS x).2.2.2.1 hP2s v hhP2s hxv hle_2hb]
            have hsum_le : (hP2m.add (v.scale (-((m + 1 : Nat) : Int)))).cmp (box.hb.scale 1) ≠ .gt := by
              rw [← hsumHm, DyadPos.cmp_add_left]
              have hsc := DyadPos.cmp_scale v (box.hb.scale 1) (-((m + 1 : Nat) : Int))
              rw [DyadPos.scale_add_exp, show (1 : Int) + -((m + 1 : Nat) : Int) = -(m : Int) by omega] at hsc
              rw [hsc]; exact hle_2hb
            have hy_eq : ((box.lo.add (box.x0.scale box.s)).add hP2m).add (v.scale (-((m + 1 : Nat) : Int))) =
                (box.lo.add (box.x0.scale box.s)).add (hP2m.add (v.scale (-((m + 1 : Nat) : Int)))) :=
              DyadPos.add_assoc _ _ _
            rw [(hdec1 _).2.2.2.1 box.hb _ hB1_h hy_eq hsum_le]
            have hh_split : hP2s = box.hb.add (hP2m.scale (-1)) := by
              have hh2 := hhP2s
              rw [orbitBoxP2_succ, segsOptHeight_append, segsOptHeight_shiftSegs, box.hhb,
                  segsOptHeight_shiftSegs, hhP2m] at hh2
              simp only [optScalePos, optAddPos, int_neg_add_self, Int.zero_add, DyadPos.scale_zero, Option.some.injEq] at hh2
              exact hh2.symm
            rw [hh_split, show -((0 + 1 : Nat) : Int) = -1 from rfl, DyadPos.scale_add, DyadPos.scale_add_exp]
            simp only [show -((m + 1 : Nat) : Int) + -1 = -((m + 2 : Nat) : Int) by omega, DyadPos.add_assoc]
          | gt =>
            have hgt_W : x.cmp ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) = .gt := by
              rw [hxv, DyadPos.cmp_add_left]; exact hv2
            rw [(hdecM x).2.2.2.2 hgt_W, (hdec1 x).2.2.2.2 hgt_W, (hdecS x).2.2.2.2 hgt_W]

/-- Additive power-closure law for `OrbitBox`: `G_B^{n1} ∘ G_B^{n2} = G_B^{n1 + n2}`! -/
theorem theorem_orbitBox_comp_add (box : OrbitBox) :
    ∀ n1 n2 : Nat, 1 ≤ n1 → 1 ≤ n2 →
      (orbitBoxSegSLP box n1).toPA.comp (orbitBoxSegSLP box n2).toPA =
      (orbitBoxSegSLP box (n1 + n2)).toPA := by
  intro n1 n2 h1 h2
  induction n2 with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rcases (show ∃ m, n1 = m + 1 from ⟨n1 - 1, by omega⟩) with ⟨m, rfl⟩
      exact orbitBoxSegSLP_comp_succ box m
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hstep : (orbitBoxSegSLP box (k' + 2)).toPA =
          (orbitBoxSegSLP box (k' + 1)).toPA.comp (orbitBoxSegSLP box 1).toPA :=
        (orbitBoxSegSLP_comp_succ box k').symm
      rw [hstep, ← theorem_pa_comp_assoc, ih hk1]
      rcases (show ∃ m, n1 + (k' + 1) = m + 1 from ⟨n1 + k', by omega⟩) with ⟨m, hm⟩
      rw [hm, show n1 + (k' + 2) = m + 2 by omega]
      exact orbitBoxSegSLP_comp_succ box m

/-- Automatic `O(1)` `.affineRepeat` OrbitBox self-squaring detector (exact Lean mirror of Python `try_detect_orbit_box_self_square`). -/
def trySelfSquareOrbitBox (G : SegSLP) : Option SegSLP :=
  match G.rules[G.root]? with
  | some (.cat idx6 idx4) =>
    match G.rules[idx6]?, G.rules[idx4]? with
    | some (.cat idx5 idx3), some (.single sR) =>
      match G.rules[idx5]?, G.rules[idx3]? with
      | some (.cat idx0 idx1), some (.shift idx2 daSh dbSh) =>
        match G.rules[idx0]?, G.rules[idx1]?, G.rules[idx2]? with
        | some (.single sLo), some (.single sExp), some (.affineRepeat c a b n) =>
          if hcond :
              sLo.logSlope = 0 ∧ 1 ≤ a ∧ 1 ≤ n ∧ b = -(a + 1) ∧
              daSh = -(((n - 1 : Nat) : Int) * a) ∧ dbSh = ((n - 1 : Nat) : Int) * a ∧
              sExp.logSlope = (n : Int) * a ∧ sR.logSlope = -(n : Int) ∧ c < G.rules.length then
            let spans := buildSpans G.rules
            match hsp : spans[c]? with
            | some (some wb, some hb) =>
              let x0 := sExp.dx.scale (((n - 1 : Nat) : Int) * a)
              if hbox : wb.add x0 = x0.scale a ∧ sR.dx = hb.scale 1 then
                let prefRules := G.rules.take (c + 1)
                have hpref_len : prefRules.length = c + 1 := List.length_take_of_le (by omega)
                have hpref_wf : SegRulesWF prefRules := fun i hi => by
                  have hi' : i < G.rules.length := by omega
                  rw [List.getElem_take]; exact G.wf i hi'
                let coreG : SegSLP := ⟨prefRules, hpref_wf, c, by omega⟩
                have hpref_eq : G.rules = prefRules ++ G.rules.drop (c + 1) := (List.take_append_drop (c + 1) G.rules).symm
                have hcore_exp : coreG.expand = expandRule G.rules c := by
                  unfold SegSLP.expand; dsimp only [coreG]
                  have hex := expandRule_append_prefix hpref_wf (G.rules.drop (c + 1)) c (by omega)
                  rw [← hpref_eq] at hex; exact hex.symm
                have hsp_c := (buildSpans_sound G.rules G.wf).2 c hcond.2.2.2.2.2.2.2.2
                have hwb_c : segsOptWidth coreG.expand = some wb := by
                  rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1; exact congrArg Prod.fst h1
                have hhb_c : segsOptHeight coreG.expand = some hb := by
                  rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1; exact congrArg Prod.snd h1
                let box : OrbitBox := ⟨coreG, sLo.dx, x0, a, hcond.2.1, wb, hb, hwb_c, hhb_c, hbox.1⟩
                some (orbitBoxSegSLP box (2 * n))
              else none
            | _ => none
          else none
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  | _ => none

theorem trySelfSquareOrbitBox_sound (G G2 : SegSLP) (h : trySelfSquareOrbitBox G = some G2) :
    G2.toPA = G.toPA.comp G.toPA ∧
    G2.size ≤ G.size + 4 ∧
    G2.maxReps ≤ 2 * G.maxReps := by
  unfold trySelfSquareOrbitBox at h
  have hrg := G.hroot
  cases hroot : G.rules[G.root]? with
  | none => rw [hroot] at h; cases h
  | some rRoot =>
    rw [hroot] at h
    cases rRoot with
    | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
    | cat idx6 idx4 =>
      dsimp only at h
      have hwfRoot := G.wf G.root G.hroot
      rw [List.getElem?_eq_getElem G.hroot] at hroot; injection hroot with hRootEq
      rw [hRootEq] at hwfRoot; simp only [SegRule.wf] at hwfRoot
      cases h6 : G.rules[idx6]? with
      | none => rw [h6] at h; cases h
      | some r6 =>
        rw [h6] at h
        cases r6 with
        | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
        | cat idx5 idx3 =>
          cases h4 : G.rules[idx4]? with
          | none => rw [h4] at h; cases h
          | some r4 =>
            rw [h4] at h
            cases r4 with
            | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
            | single sR =>
              dsimp only at h
              have hwf6 := G.wf idx6 (by omega)
              rw [List.getElem?_eq_getElem (by omega : idx6 < G.rules.length)] at h6; injection h6 with h6Eq
              rw [h6Eq] at hwf6; simp only [SegRule.wf] at hwf6
              cases h5 : G.rules[idx5]? with
              | none => rw [h5] at h; cases h
              | some r5 =>
                rw [h5] at h
                cases r5 with
                | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
                | cat idx0 idx1 =>
                  cases h3 : G.rules[idx3]? with
                  | none => rw [h3] at h; cases h
                  | some r3 =>
                    rw [h3] at h
                    cases r3 with
                    | empty | single _ | geomRun _ _ _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                    | shift idx2 daSh dbSh =>
                      dsimp only at h
                      have hwf3 := G.wf idx3 (by omega)
                      rw [List.getElem?_eq_getElem (by omega : idx3 < G.rules.length)] at h3; injection h3 with h3Eq
                      rw [h3Eq] at hwf3; simp only [SegRule.wf] at hwf3
                      cases h0 : G.rules[idx0]? with
                      | none => rw [h0] at h; cases h
                      | some r0 =>
                        rw [h0] at h
                        cases r0 with
                        | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                        | single sLo =>
                          cases h1 : G.rules[idx1]? with
                          | none => rw [h1] at h; cases h
                          | some r1 =>
                            rw [h1] at h
                            cases r1 with
                            | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                            | single sExp =>
                              cases h2 : G.rules[idx2]? with
                              | none => rw [h2] at h; cases h
                              | some r2 =>
                                rw [h2] at h
                                cases r2 with
                                | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | cat _ _ => cases h
                                | affineRepeat c a b n =>
                                  dsimp only at h
                                  have hwf2 := G.wf idx2 (by omega)
                                  have hi2 : idx2 < G.rules.length := by omega
                                  rw [List.getElem?_eq_getElem hi2] at h2; injection h2 with h2Eq
                                  rw [h2Eq] at hwf2; simp only [SegRule.wf] at hwf2
                                  split at h
                                  · rename_i hcond
                                    split at h
                                    · rename_i wb hb hsp
                                      split at h
                                      · rename_i hbox
                                        injection h with hG2; subst hG2
                                        -- Reconstruct exact `box` and show `G.expand = (orbitBoxSegSLP box n).expand`!
                                        obtain ⟨hlo0, ha1, hn1, hb_eq, hda_eq, hdb_eq, hsexp, hsr, hc_lt⟩ := hcond
                                        obtain ⟨hbox_w, hrdx⟩ := hbox
                                        have hcore_max : (G.rules.take (c + 1)).foldl (fun acc r => max acc r.repsOf) 1 ≤ G.maxReps := by
                                          unfold SegSLP.maxReps
                                          conv => rhs; rw [← List.take_append_drop (c + 1) G.rules, List.foldl_append]
                                          exact foldl_max_ge (G.rules.drop (c + 1)) _
                                        have hn_le_M : n ≤ G.maxReps := by
                                          have hm := foldl_max_mem G.rules 1 _ (List.getElem_mem hi2)
                                          rw [h2Eq] at hm; exact hm
                                        have hsz : (G.rules.take (c + 1)).length + 8 ≤ G.size + 4 := by
                                          rw [List.length_take_of_le (by omega)]; unfold SegSLP.size
                                          have := G.hroot; omega
                                        have hpref_len : (G.rules.take (c + 1)).length = c + 1 := List.length_take_of_le (by omega)
                                        have hpref_wf : SegRulesWF (G.rules.take (c + 1)) := fun i hi => by
                                          have : i < G.rules.length := by omega
                                          rw [List.getElem_take]; exact G.wf i this
                                        let coreG : SegSLP := ⟨G.rules.take (c + 1), hpref_wf, c, by omega⟩
                                        have hcore_exp : coreG.expand = expandRule G.rules c := by
                                          unfold SegSLP.expand; dsimp only [coreG]
                                          have hex := expandRule_append_prefix hpref_wf (G.rules.drop (c + 1)) c (by omega)
                                          rw [List.take_append_drop] at hex; exact hex.symm
                                        have hsp_c := (buildSpans_sound G.rules G.wf).2 c hc_lt
                                        have hwb_c : segsOptWidth coreG.expand = some wb := by
                                          rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1'; exact congrArg Prod.fst h1'
                                        have hhb_c : segsOptHeight coreG.expand = some hb := by
                                          rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1'; exact congrArg Prod.snd h1'
                                        let box' : OrbitBox := ⟨coreG, sLo.dx, sExp.dx.scale (((n - 1 : Nat) : Int) * a),
                                          a, ha1, wb, hb, hwb_c, hhb_c, hbox_w⟩
                                        have hG_exp : G.expand = (orbitBoxSegSLP box' n).expand := by
                                          have hm_eq : n = (n - 1) + 1 := by omega
                                          conv => rhs; rw [hm_eq, orbitBoxSegSLP_expand]
                                          unfold SegSLP.expand
                                          have hr7 : G.rules[G.root]? = some (.cat idx6 idx4) := by rw [List.getElem?_eq_getElem G.hroot, hRootEq]
                                          have hr6 : G.rules[idx6]? = some (.cat idx5 idx3) := by rw [List.getElem?_eq_getElem (by omega), h6Eq]
                                          have hr3 : G.rules[idx3]? = some (.shift idx2 daSh dbSh) := by rw [List.getElem?_eq_getElem (by omega), h3Eq]
                                          have hr2 : G.rules[idx2]? = some (.affineRepeat c a b n) := by rw [List.getElem?_eq_getElem hi2, h2Eq]
                                          rw [expandRule_eq_of_getElem? G.wf hr7]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf hr6, expandRule_eq_of_getElem? G.wf h4]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf h5, expandRule_eq_of_getElem? G.wf hr3]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf h0, expandRule_eq_of_getElem? G.wf h1,
                                              expandRule_eq_of_getElem? G.wf hr2]; dsimp only
                                          change ([sLo] ++ [sExp] ++ shiftSegs daSh dbSh (expandAffineRepeatAux (expandRule G.rules c) a b 0 n)) ++ [sR] = _
                                          dsimp only [box']
                                          have hcore_exp' : expandRule coreG.rules coreG.root = expandRule G.rules c := hcore_exp
                                          rcases sLo with ⟨loDx, loSl⟩
                                          rcases sExp with ⟨expDx, expSl⟩
                                          rcases sR with ⟨rDx, rSl⟩
                                          dsimp only at hlo0 hsexp hsr hrdx ⊢
                                          rw [hcore_exp', hlo0, hb_eq, hda_eq, hdb_eq, hsexp, hsr, hrdx]
                                          have hsExp_dx : (expDx.scale (((n - 1 : Nat) : Int) * a)).scale (-(((n - 1 : Nat) : Int) * a)) = expDx := by
                                            rw [DyadPos.scale_add_exp, show (((n - 1 : Nat) : Int) * a) + -(((n - 1 : Nat) : Int) * a) = 0 by omega, DyadPos.scale_zero]
                                          simp only [orbitBoxP2, hsExp_dx, List.cons_append, List.nil_append]
                                          rw [show ((n - 1 + 1 : Nat) : Int) = (n : Int) by omega]
                                          rw [show n - 1 + 1 = n by omega]
                                        have hG_pa : G.toPA = (orbitBoxSegSLP box' n).toPA := by
                                          unfold SegSLP.toPA; simp only [hG_exp]
                                        refine ⟨?_, ?_, ?_⟩
                                        · rw [hG_pa, theorem_orbitBox_comp_add box' n n hn1 hn1, show n + n = 2 * n by omega]
                                        · rw [orbitBoxSegSLP_size]; exact hsz
                                        · refine Nat.le_trans (orbitBoxSegSLP_maxReps _ (2 * n)) ?_
                                          dsimp only [SegSLP.maxReps]
                                          unfold SegSLP.maxReps at hcore_max hn_le_M
                                          omega
                                      · cases h
                                    · cases h
                                  · cases h

/-- Full symmetric `SegSLP ∘ SegSLP` with automatic `O(1)` `.affineRepeat` periodic-orbit self-squaring! -/
def compSegSLP_sym_auto (G1 G2 : SegSLP) : SegSLP :=
  if G1.rules = G2.rules ∧ G1.root = G2.root then
    match trySelfSquareOrbitBox G1 with
    | some Gsq => Gsq
    | none => compSegSLP_sym G1 G2
  else compSegSLP_sym G1 G2

theorem theorem_compSegSLP_sym_auto_sound (G1 G2 : SegSLP) :
    (compSegSLP_sym_auto G1 G2).toPA = G2.toPA.comp G1.toPA ∧
    ∀ x : DyadPos, evalSegSLP (compSegSLP_sym_auto G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
  unfold compSegSLP_sym_auto
  split
  · rename_i heq
    have hpa_eq : G2.toPA = G1.toPA := by
      unfold SegSLP.toPA SegSLP.expand; rcases heq with ⟨h1, h2⟩; congr 1; simp only [h1, h2]
    cases hsq : trySelfSquareOrbitBox G1 with
    | none => exact theorem_compSegSLP_sym_sound G1 G2
    | some Gsq =>
      have hs := (trySelfSquareOrbitBox_sound G1 Gsq hsq).1
      refine ⟨by rw [hs, hpa_eq], fun x => ?_⟩
      rw [theorem_evalSegSLP_sound, hs, theorem_comp_evalPt, hpa_eq]
  · exact theorem_compSegSLP_sym_sound G1 G2

/-- Iterated automatic self-squaring via `compSegSLP_sym_auto G G`. -/
def iterAutoSelfSquare (G : SegSLP) : Nat → SegSLP
  | 0 => G
  | k + 1 => compSegSLP_sym_auto (iterAutoSelfSquare G k) (iterAutoSelfSquare G k)

/-- Exact `O(1)` rule closure of `trySelfSquareOrbitBox` on `orbitBoxSegSLP box n` (ZERO extra rules when `core.root + 1 = core.size`!). -/
theorem trySelfSquareOrbitBox_hits_orbitBox (box : OrbitBox) (n : Nat) (hn : 1 ≤ n) :
    ∃ Gsq : SegSLP,
      trySelfSquareOrbitBox (orbitBoxSegSLP box n) = some Gsq ∧
      Gsq.toPA = (orbitBoxSegSLP box (2 * n)).toPA ∧
      Gsq.size ≤ box.core.size + 8 ∧
      Gsq.maxReps ≤ max box.core.maxReps (2 * n) := by
  let G := orbitBoxSegSLP box n
  let k := box.core.size
  let m : Nat := n - 1
  have hm1 : n = m + 1 := by omega
  have hrules : G.rules = box.core.rules ++
      [ .single ⟨box.lo, 0⟩,
        .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
        .affineRepeat box.core.root box.s (-(box.s + 1)) n,
        .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
        .single ⟨box.hb.scale 1, -(n : Int)⟩,
        .cat k (k + 1),
        .cat (k + 5) (k + 3),
        .cat (k + 6) (k + 4) ] := rfl
  have hg : ∀ j < 8, G.rules[k + j]? =
      ([ .single ⟨box.lo, 0⟩,
         .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
         .affineRepeat box.core.root box.s (-(box.s + 1)) n,
         .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
         .single ⟨box.hb.scale 1, -(n : Int)⟩,
         .cat k (k + 1),
         .cat (k + 5) (k + 3),
         .cat (k + 6) (k + 4) ] : List SegRule)[j]? := fun j _ => by
    rw [hrules, List.getElem?_append_right (by simp [k, SegSLP.size]), show k + j - box.core.rules.length = j by simp [k, SegSLP.size]]
  have h0 : G.rules[k]? = some (.single ⟨box.lo, 0⟩) := by have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have h1 := hg 1 (by omega); have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
  have h4 := hg 4 (by omega); have h5 := hg 5 (by omega); have h6 := hg 6 (by omega); have h7 := hg 7 (by omega)
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2 h3 h4 h5 h6 h7
  have hsp_c : (buildSpans G.rules)[box.core.root]? = some (some box.wb, some box.hb) := by
    rw [(buildSpans_sound G.rules G.wf).2 box.core.root (by rw [hrules]; simp; have := box.core.hroot; omega)]
    rw [hrules, expandRule_append_prefix box.core.wf _ box.core.root box.core.hroot]
    have hwb := box.hwb; have hhb := box.hhb; unfold SegSLP.expand at hwb hhb
    rw [hwb, hhb]
  have hx0_back : (box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s) = box.x0 := by
    rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero]
  have hcond : (0 : Int) = 0 ∧ 1 ≤ box.s ∧ 1 ≤ n ∧ -(box.s + 1) = -(box.s + 1) ∧
      -((m : Int) * box.s) = -((m : Int) * box.s) ∧ ((m : Int) * box.s) = ((m : Int) * box.s) ∧
      (n : Int) * box.s = (n : Int) * box.s ∧ -(n : Int) = -(n : Int) ∧ box.core.root < G.rules.length :=
    ⟨rfl, box.hs, hn, rfl, rfl, rfl, rfl, rfl, by rw [hrules]; simp; have := box.core.hroot; omega⟩
  have hbox_cond : box.wb.add ((box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s)) =
      ((box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s)).scale box.s ∧
      box.hb.scale 1 = box.hb.scale 1 := ⟨by rw [hx0_back]; exact box.hbox, rfl⟩
  have hres : ∃ Gsq : SegSLP, trySelfSquareOrbitBox G = some Gsq ∧
      Gsq.size = box.core.root + 9 ∧ Gsq.maxReps ≤ max box.core.maxReps (2 * n) := by
    unfold trySelfSquareOrbitBox
    have hrootG : G.root = k + 7 := rfl
    rw [hrootG, h7]; dsimp only
    rw [h6, h4]; dsimp only
    rw [h5, h3]; dsimp only
    rw [h0, h1, h2]; dsimp only
    rw [dif_pos hcond]
    split
    · rename_i wb' hb' hsp'
      rw [hsp_c] at hsp'; injection hsp' with hEqP
      have hwb_eq : wb' = box.wb := Option.some.inj (congrArg Prod.fst hEqP).symm
      have hhb_eq : hb' = box.hb := Option.some.inj (congrArg Prod.snd hEqP).symm
      subst hwb_eq; subst hhb_eq
      rw [dif_pos hbox_cond]
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [orbitBoxSegSLP_size]; dsimp only [SegSLP.size]
        rw [List.length_take_of_le (by rw [hrules]; simp; have := box.core.hroot; omega)]
      · refine Nat.le_trans (orbitBoxSegSLP_maxReps _ (2 * n)) ?_
        dsimp only [SegSLP.maxReps]
        have htake_le : (G.rules.take (box.core.root + 1)).foldl (fun acc r => max acc r.repsOf) 1 ≤ box.core.maxReps := by
          have htake_eq : G.rules.take (box.core.root + 1) = box.core.rules.take (box.core.root + 1) := by
            rw [hrules, List.take_append_of_le_length (by have := box.core.hroot; omega)]
          rw [htake_eq]; unfold SegSLP.maxReps
          conv => rhs; rw [← List.take_append_drop (box.core.root + 1) box.core.rules, List.foldl_append]
          exact foldl_max_ge (box.core.rules.drop (box.core.root + 1)) _
        unfold SegSLP.maxReps at htake_le
        omega
    · rename_i hnone
      exfalso; exact hnone box.wb box.hb hsp_c
  rcases hres with ⟨Gsq, hGsq, hGsq_sz, hGsq_max⟩
  have hsound := trySelfSquareOrbitBox_sound G Gsq hGsq
  refine ⟨Gsq, hGsq, ?_, ?_, hGsq_max⟩
  · rw [hsound.1, theorem_orbitBox_comp_add box n n hn hn, show n + n = 2 * n by omega]
  · have := box.core.hroot; unfold SegSLP.size at *; omega

/-- Headline Theorem 2 (`compSegSLP_self_square_O1`):
    Automatic `O(1)` `.affineRepeat` self-squaring along an invariant `OrbitBox` sub-interval!
    Composing `G_B^n` with itself `k` consecutive times via `compSegSLP_sym_auto` keeps DAG size
    CONSTANT (`≤ box.core.size + 8`, ZERO doubling!), proves exact `G_B^{n * 2^k}` soundness, and
    evaluates any dyadic point in `DetPolyRAM` steps linear in `box.core.size + 8` and `log2(n) + k`! -/
theorem compSegSLP_self_square_O1 (box : OrbitBox) (n : Nat) (hn : 1 ≤ n) :
    ∀ k : Nat,
      let Gk := iterAutoSelfSquare (orbitBoxSegSLP box n) k
      Gk.toPA = (orbitBoxSegSLP box (n * 2 ^ k)).toPA ∧
      Gk.size ≤ box.core.size + 8 ∧
      (∀ x : DyadPos, evalSegSLP Gk x = (orbitBoxSegSLP box (n * 2 ^ k)).toPA.evalPt x) := by
  intro k
  -- Stronger invariant: `Gk` is itself an `orbitBoxSegSLP` of an equivalent `OrbitBox` with `size ≤ box.core.size + 8`!
  have hstrong : ∀ k : Nat, ∃ box' : OrbitBox,
      iterAutoSelfSquare (orbitBoxSegSLP box n) k = orbitBoxSegSLP box' (n * 2 ^ k) ∧
      box'.core.size ≤ box.core.size ∧
      (orbitBoxSegSLP box' (n * 2 ^ k)).toPA = (orbitBoxSegSLP box (n * 2 ^ k)).toPA := by
    intro k; induction k with
    | zero => exact ⟨box, by simp [iterAutoSelfSquare], Nat.le_refl _, rfl⟩
    | succ k ih =>
      rcases ih with ⟨box', hEq, hSz, hPA⟩
      have hn2k : 1 ≤ n * 2 ^ k := by have := Nat.one_le_two_pow (n := k); exact Nat.mul_pos hn this
      have hhit := trySelfSquareOrbitBox_hits_orbitBox box' (n * 2 ^ k) hn2k
      -- Inspect `trySelfSquareOrbitBox (orbitBoxSegSLP box' (n * 2^k))` to extract its `OrbitBox`:
      dsimp only [iterAutoSelfSquare, compSegSLP_sym_auto]
      rw [hEq, if_pos ⟨rfl, rfl⟩]
      rcases hhit with ⟨Gsq, hGsq, hGsqPA, hGsqSz, _⟩
      rw [hGsq]
      -- Construct `box''` directly as the prefix-trimmed `box'` matching `Gsq`:
      let Gcur := orbitBoxSegSLP box' (n * 2 ^ k)
      have hGsq_form : ∃ box'' : OrbitBox,
          Gsq = orbitBoxSegSLP box'' (2 * (n * 2 ^ k)) ∧ box''.core.size ≤ box'.core.size := by
        unfold trySelfSquareOrbitBox at hGsq
        let k' := box'.core.size
        let m' := n * 2 ^ k - 1
        have hrules : Gcur.rules = box'.core.rules ++
            [ .single ⟨box'.lo, 0⟩,
              .single ⟨box'.x0.scale (-((m' : Int) * box'.s)), ((n * 2 ^ k : Nat) : Int) * box'.s⟩,
              .affineRepeat box'.core.root box'.s (-(box'.s + 1)) (n * 2 ^ k),
              .shift (k' + 2) (-((m' : Int) * box'.s)) ((m' : Int) * box'.s),
              .single ⟨box'.hb.scale 1, -((n * 2 ^ k : Nat) : Int)⟩,
              .cat k' (k' + 1),
              .cat (k' + 5) (k' + 3),
              .cat (k' + 6) (k' + 4) ] := rfl
        have hg : ∀ j < 8, Gcur.rules[k' + j]? =
            ([ .single ⟨box'.lo, 0⟩,
               .single ⟨box'.x0.scale (-((m' : Int) * box'.s)), ((n * 2 ^ k : Nat) : Int) * box'.s⟩,
               .affineRepeat box'.core.root box'.s (-(box'.s + 1)) (n * 2 ^ k),
               .shift (k' + 2) (-((m' : Int) * box'.s)) ((m' : Int) * box'.s),
               .single ⟨box'.hb.scale 1, -((n * 2 ^ k : Nat) : Int)⟩,
               .cat k' (k' + 1),
               .cat (k' + 5) (k' + 3),
               .cat (k' + 6) (k' + 4) ] : List SegRule)[j]? := fun j _ => by
          rw [hrules, List.getElem?_append_right (by simp [k', SegSLP.size]), show k' + j - box'.core.rules.length = j by simp [k', SegSLP.size]]
        have h0 : Gcur.rules[k']? = some (.single ⟨box'.lo, 0⟩) := by have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
        have h1 := hg 1 (by omega); have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
        have h4 := hg 4 (by omega); have h5 := hg 5 (by omega); have h6 := hg 6 (by omega); have h7 := hg 7 (by omega)
        dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2 h3 h4 h5 h6 h7
        have hrootC : Gcur.root = k' + 7 := rfl
        have hGsq' : trySelfSquareOrbitBox Gcur = some Gsq := hGsq
        unfold trySelfSquareOrbitBox at hGsq'
        rw [hrootC, h7] at hGsq'; dsimp only at hGsq'
        rw [h6, h4] at hGsq'; dsimp only at hGsq'
        rw [h5, h3] at hGsq'; dsimp only at hGsq'
        rw [h0, h1, h2] at hGsq'; dsimp only at hGsq'
        split at hGsq'
        · split at hGsq'
          · split at hGsq'
            · injection hGsq' with hEqG; subst hEqG
              refine ⟨_, rfl, ?_⟩
              dsimp only [SegSLP.size]
              rw [List.length_take_of_le (by rw [hrules]; simp; have := box'.core.hroot; omega)]
              have := box'.core.hroot; omega
            · cases hGsq'
          · cases hGsq'
        · cases hGsq'
      rcases hGsq_form with ⟨box'', hGsqEq, hSz''⟩
      have hpow : 2 * (n * 2 ^ k) = n * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 (n * 2 ^ k), Nat.mul_assoc]
      have hpow_add : n * 2 ^ k + n * 2 ^ k = n * 2 ^ (k + 1) := by
        rw [← Nat.two_mul, hpow]
      rw [hpow] at hGsqEq hGsqPA
      refine ⟨box'', hGsqEq, Nat.le_trans hSz'' hSz, ?_⟩
      rw [← hGsqEq, hGsqPA]
      have h1 := theorem_orbitBox_comp_add box' (n * 2 ^ k) (n * 2 ^ k) hn2k hn2k
      have h2 := theorem_orbitBox_comp_add box (n * 2 ^ k) (n * 2 ^ k) hn2k hn2k
      rw [hpow_add] at h1 h2
      rw [← h1, hPA, h2]
  rcases hstrong k with ⟨box', hEq, hSz, hPA⟩
  refine ⟨by rw [hEq, hPA], ?_, fun x => by rw [theorem_evalSegSLP_sound, hEq, hPA]⟩
  rw [hEq, orbitBoxSegSLP_size]; omega

/-! ============================================================================
    PART 3: Exact `SegSLP` Lower Bound (`nzSlopeDiffs`) & Formal Refutation of
            `dd_amp_quot_segslp ≤ 3` and `dd_amp_quot_segslp = O(log u)`
    ============================================================================ -/

/-- All non-zero adjacent log-slope jumps in a segment list. -/
def nzSlopeDiffs : List Seg → List Int
  | [] => []
  | [_] => []
  | s1 :: s2 :: rest =>
    if s2.logSlope - s1.logSlope = 0 then nzSlopeDiffs (s2 :: rest)
    else (s2.logSlope - s1.logSlope) :: nzSlopeDiffs (s2 :: rest)

def optFirstSlope : List Seg → Option Int
  | [] => none
  | s :: _ => some s.logSlope

def optLastSlope : List Seg → Option Int
  | [] => none
  | [s] => some s.logSlope
  | _ :: s2 :: rest => optLastSlope (s2 :: rest)

theorem optFirstSlope_shiftSegs (da db : Int) (l : List Seg) :
    optFirstSlope (shiftSegs da db l) = (optFirstSlope l).map (· + db) := by
  cases l <;> rfl

theorem optLastSlope_shiftSegs (da db : Int) (l : List Seg) :
    optLastSlope (shiftSegs da db l) = (optLastSlope l).map (· + db) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih

theorem nzSlopeDiffs_shiftSegs (da db : Int) (l : List Seg) :
    nzSlopeDiffs (shiftSegs da db l) = nzSlopeDiffs l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      dsimp only [shiftSegs, List.map_cons, nzSlopeDiffs]
      have hdiff : (y.logSlope + db) - (x.logSlope + db) = y.logSlope - x.logSlope := by omega
      rw [hdiff]
      by_cases h0 : y.logSlope - x.logSlope = 0
      · rw [if_pos h0, if_pos h0]; exact ih
      · rw [if_neg h0, if_neg h0]; exact congrArg _ ih

theorem nzSlopeDiffs_append (l1 l2 : List Seg) :
    ∀ d ∈ nzSlopeDiffs (l1 ++ l2),
      d ∈ nzSlopeDiffs l1 ∨ d ∈ nzSlopeDiffs l2 ∨
      ∃ sl sf, optLastSlope l1 = some sl ∧ optFirstSlope l2 = some sf ∧ d = sf - sl := by
  induction l1 with
  | nil => intro d hd; exact Or.inr (Or.inl hd)
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro d hd
      cases l2 with
      | nil => simp [nzSlopeDiffs] at hd
      | cons y ys =>
        dsimp only [List.cons_append, List.nil_append, nzSlopeDiffs] at hd
        by_cases h0 : y.logSlope - x.logSlope = 0
        · rw [if_pos h0] at hd; exact Or.inr (Or.inl hd)
        · rw [if_neg h0] at hd
          cases hd with
          | head => exact Or.inr (Or.inr ⟨x.logSlope, y.logSlope, rfl, rfl, rfl⟩)
          | tail _ ht => exact Or.inr (Or.inl ht)
    | cons y ys =>
      intro d hd
      dsimp only [List.cons_append, nzSlopeDiffs] at hd ⊢
      by_cases h0 : y.logSlope - x.logSlope = 0
      · rw [if_pos h0] at hd ⊢
        exact ih d hd
      · rw [if_neg h0] at hd ⊢
        cases hd with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ ht =>
          rcases ih d ht with h1 | h2 | h3
          · exact Or.inl (List.Mem.tail _ h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)

theorem nzSlopeDiffs_append_left (l1 l2 : List Seg) :
    ∀ d ∈ nzSlopeDiffs l1, d ∈ nzSlopeDiffs (l1 ++ l2) := by
  induction l1 with
  | nil => intro _ hd; cases hd
  | cons x xs ih =>
    cases xs with
    | nil => intro _ hd; cases hd
    | cons y ys =>
      intro d hd
      dsimp only [List.cons_append, nzSlopeDiffs] at hd ⊢
      by_cases h0 : y.logSlope - x.logSlope = 0
      · rw [if_pos h0] at hd ⊢; exact ih d hd
      · rw [if_neg h0] at hd ⊢
        cases hd with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (ih d ht)

theorem nzSlopeDiffs_append_right (l1 l2 : List Seg) :
    ∀ d ∈ nzSlopeDiffs l2, d ∈ nzSlopeDiffs (l1 ++ l2) := by
  induction l1 with
  | nil => intro _ hd; exact hd
  | cons x xs ih =>
    intro d hd
    cases xs with
    | nil =>
      cases l2 with
      | nil => cases hd
      | cons y ys =>
        dsimp only [List.cons_append, List.nil_append, nzSlopeDiffs]
        by_cases h0 : y.logSlope - x.logSlope = 0
        · rw [if_pos h0]; exact hd
        · rw [if_neg h0]; exact List.Mem.tail _ hd
    | cons y ys =>
      dsimp only [List.cons_append, nzSlopeDiffs]
      by_cases h0 : y.logSlope - x.logSlope = 0
      · rw [if_pos h0]; exact ih d hd
      · rw [if_neg h0]; exact List.Mem.tail _ (ih d hd)

theorem nzSlopeDiffs_mergeAdjAux (cur : Seg) (rest : List Seg) :
    nzSlopeDiffs (mergeAdjAux cur rest) = nzSlopeDiffs (cur :: rest) := by
  induction rest generalizing cur with
  | nil => rfl
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h, ih ⟨cur.dx.add y.dx, cur.logSlope⟩]
      dsimp only [nzSlopeDiffs]
      have h0 : y.logSlope - cur.logSlope = 0 := by omega
      rw [if_pos h0]
      cases ys with
      | nil => rfl
      | cons z zs => dsimp only [nzSlopeDiffs]; rw [h]
    · rw [if_neg h]
      rcases mergeAdjAux_head_slope y ys with ⟨z, zs, hmz, hsz⟩
      have hrec := ih y
      rw [hmz] at hrec ⊢
      dsimp only [nzSlopeDiffs]
      have hne1 : z.logSlope - cur.logSlope ≠ 0 := by omega
      have hne2 : y.logSlope - cur.logSlope ≠ 0 := by omega
      rw [if_neg hne1, if_neg hne2, hsz, hrec]

theorem nzSlopeDiffs_mergeAdj (l : List Seg) : nzSlopeDiffs (mergeAdj l) = nzSlopeDiffs l := by
  cases l with | nil => rfl | cons x xs => exact nzSlopeDiffs_mergeAdjAux x xs

theorem nzSlopeDiffs_dropTrailZero_sub (l : List Seg) :
    ∀ d ∈ nzSlopeDiffs (dropTrailZero l), d ∈ nzSlopeDiffs l := by
  induction l with
  | nil => intro _ hd; exact hd
  | cons x xs ih =>
    intro d hd
    unfold dropTrailZero at hd
    cases hdt : dropTrailZero xs with
    | nil =>
      rw [hdt] at hd; by_cases h0 : x.logSlope = 0 <;> simp [h0, nzSlopeDiffs] at hd
    | cons y ys =>
      rw [hdt] at hd
      cases xs with
      | nil => simp [dropTrailZero] at hdt
      | cons z zs =>
        have hyz : y = z := dropTrailZero_head_eq hdt
        subst hyz
        dsimp only [nzSlopeDiffs] at hd ⊢
        by_cases h0 : y.logSlope - x.logSlope = 0
        · rw [if_pos h0] at hd ⊢; rw [← hdt] at hd; exact ih d hd
        · rw [if_neg h0] at hd ⊢
          cases hd with
          | head => exact List.Mem.head _
          | tail _ ht => rw [← hdt] at ht; exact List.Mem.tail _ (ih d ht)

theorem nzSlopeDiffs_simplifySegs_sub (l : List Seg) :
    ∀ d ∈ nzSlopeDiffs (simplifySegs l), d ∈ nzSlopeDiffs l := by
  intro d hd
  rw [← nzSlopeDiffs_mergeAdj l]
  exact nzSlopeDiffs_dropTrailZero_sub (mergeAdj l) d hd

theorem nzSlopeDiffs_expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    ∀ d ∈ nzSlopeDiffs (expandGeomRunAux dx0 a s0 b j n), d = b := by
  induction n generalizing j with
  | zero => intro _ hd; simp [expandGeomRunAux, nzSlopeDiffs] at hd
  | succ k ih =>
    cases k with
    | zero => intro _ hd; simp [expandGeomRunAux, nzSlopeDiffs] at hd
    | succ k' =>
      intro d hd
      dsimp only [expandGeomRunAux, nzSlopeDiffs] at hd
      have hdiff : (s0 + ((j + 1 : Nat) : Int) * b) - (s0 + (j : Int) * b) = b := by
        rw [int_succ_mul j b]; omega
      rw [hdiff] at hd
      by_cases h0 : b = 0
      · rw [if_pos h0] at hd; exact ih (j + 1) d hd
      · rw [if_neg h0] at hd
        cases hd with
        | head => rfl
        | tail _ ht => exact ih (j + 1) d ht

theorem optFirstSlope_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) (hn : 1 ≤ n) :
    optFirstSlope (expandAffineRepeatAux base a b j n) =
    (optFirstSlope base).map (· + (j : Int) * b) := by
  cases n with
  | zero => omega
  | succ k =>
    cases base with
    | nil =>
      simp only [optFirstSlope, Option.map]
      clear hn
      induction k generalizing j with
      | zero => rfl
      | succ m ih => exact ih (j + 1)
    | cons s rest => rfl

theorem nzSlopeDiffs_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    ∀ d ∈ nzSlopeDiffs (expandAffineRepeatAux base a b j n),
      d ∈ nzSlopeDiffs base ∨
      ∃ sf sl, optFirstSlope base = some sf ∧ optLastSlope base = some sl ∧ d = sf + b - sl := by
  induction n generalizing j with
  | zero => intro _ hd; simp [expandAffineRepeatAux, nzSlopeDiffs] at hd
  | succ k ih =>
    intro d hd
    dsimp only [expandAffineRepeatAux] at hd
    rcases nzSlopeDiffs_append _ _ d hd with h1 | h2 | h3
    · rw [nzSlopeDiffs_shiftSegs] at h1; exact Or.inl h1
    · exact ih (j + 1) d h2
    · rcases h3 with ⟨sl', sf', hsl', hsf', rfl⟩
      cases k with
      | zero => simp [expandAffineRepeatAux, optFirstSlope] at hsf'
      | succ k' =>
        rw [optLastSlope_shiftSegs] at hsl'
        rw [optFirstSlope_expandAffineRepeatAux base a b (j + 1) (k' + 1) (by omega)] at hsf'
        cases hfb : optFirstSlope base with
        | none => rw [hfb] at hsf'; cases hsf'
        | some sf =>
          cases hlb : optLastSlope base with
          | none => rw [hlb] at hsl'; cases hsl'
          | some sl =>
            rw [hfb] at hsf'; rw [hlb] at hsl'
            simp only [Option.map, Option.some.injEq] at hsf' hsl'
            subst hsf'; subst hsl'
            refine Or.inr ⟨sf, sl, rfl, rfl, ?_⟩
            rw [int_succ_mul j b]; omega

/-- Each `SegRule` in a DAG introduces AT MOST ONE new non-zero adjacent slope difference. -/
def ruleDiffOpt (rules : List SegRule) (idx : Nat) : Option Int :=
  match rules[idx]? with
  | some (.geomRun _ _ _ b _) => some b
  | some (.repeat c _) =>
    match optFirstSlope (expandRule rules c), optLastSlope (expandRule rules c) with
    | some sf, some sl => some (sf - sl)
    | _, _ => none
  | some (.affineRepeat c _ b _) =>
    match optFirstSlope (expandRule rules c), optLastSlope (expandRule rules c) with
    | some sf, some sl => some (sf + b - sl)
    | _, _ => none
  | some (.cat l r) =>
    match optLastSlope (expandRule rules l), optFirstSlope (expandRule rules r) with
    | some sl, some sf => some (sf - sl)
    | _, _ => none
  | _ => none

def ruleDiffPoolAux (rules : List SegRule) : Nat → List Int
  | 0 => []
  | k + 1 =>
    match ruleDiffOpt rules k with
    | none => ruleDiffPoolAux rules k
    | some d => d :: ruleDiffPoolAux rules k

theorem ruleDiffPoolAux_length_le (rules : List SegRule) (k : Nat) :
    (ruleDiffPoolAux rules k).length ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    unfold ruleDiffPoolAux
    cases ruleDiffOpt rules m <;> simp <;> omega

theorem ruleDiffPoolAux_mono (rules : List SegRule) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    ∀ d ∈ ruleDiffPoolAux rules k1, d ∈ ruleDiffPoolAux rules k2 := by
  induction hle with
  | refl => intro _ h; exact h
  | step _ ih =>
    intro d hd; have h1 := ih d hd
    unfold ruleDiffPoolAux; cases ruleDiffOpt rules _
    · exact h1
    · exact List.Mem.tail _ h1

theorem mem_ruleDiffPoolAux_of_opt (rules : List SegRule) {i k : Nat} (hlt : i < k) {d : Int}
    (hopt : ruleDiffOpt rules i = some d) : d ∈ ruleDiffPoolAux rules k := by
  have h1 : d ∈ ruleDiffPoolAux rules (i + 1) := by
    unfold ruleDiffPoolAux; rw [hopt]; exact List.Mem.head _
  exact ruleDiffPoolAux_mono rules (by omega) d h1

theorem expandRule_nzSlopeDiffs_in_pool (rules : List SegRule) (hwf : SegRulesWF rules) :
    ∀ idx < rules.length, ∀ d ∈ nzSlopeDiffs (expandRule rules idx),
      d ∈ ruleDiffPoolAux rules (idx + 1) := by
  intro idx; induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hi d hd
    rw [expandRule_eq_of_wf hwf hi] at hd
    have hrwf := hwf idx hi
    have hget : rules[idx]? = some (rules[idx]'hi) := List.getElem?_eq_getElem hi
    cases hr : rules[idx]'hi with
    | empty => rw [hr] at hd; simp [nzSlopeDiffs] at hd
    | single _ => rw [hr] at hd; simp [nzSlopeDiffs] at hd
    | geomRun dx0 a s0 b len =>
      rw [hr] at hd; dsimp only at hd
      have hdb := nzSlopeDiffs_expandGeomRunAux dx0 a s0 b 0 len d hd
      subst hdb
      exact mem_ruleDiffPoolAux_of_opt rules (Nat.lt_succ_self idx) (by unfold ruleDiffOpt; rw [hget, hr])
    | shift c da db =>
      rw [hr] at hrwf hd; dsimp only [SegRule.wf] at hrwf hd
      rw [nzSlopeDiffs_shiftSegs] at hd
      exact ruleDiffPoolAux_mono rules (by omega) d (ih c hrwf (by omega) d hd)
    | «repeat» c reps =>
      rw [hr] at hrwf hd; dsimp only [SegRule.wf] at hrwf hd
      rcases nzSlopeDiffs_expandAffineRepeatAux _ 0 0 0 reps d hd with h1 | ⟨sf, sl, hsf, hsl, rfl⟩
      · exact ruleDiffPoolAux_mono rules (by omega) d (ih c hrwf (by omega) d h1)
      · rw [Int.add_zero]
        exact mem_ruleDiffPoolAux_of_opt rules (Nat.lt_succ_self idx)
          (by unfold ruleDiffOpt; rw [hget, hr]; dsimp only; rw [hsf, hsl])
    | affineRepeat c a b reps =>
      rw [hr] at hrwf hd; dsimp only [SegRule.wf] at hrwf hd
      rcases nzSlopeDiffs_expandAffineRepeatAux _ a b 0 reps d hd with h1 | ⟨sf, sl, hsf, hsl, rfl⟩
      · exact ruleDiffPoolAux_mono rules (by omega) d (ih c hrwf (by omega) d h1)
      · exact mem_ruleDiffPoolAux_of_opt rules (Nat.lt_succ_self idx)
          (by unfold ruleDiffOpt; rw [hget, hr]; dsimp only; rw [hsf, hsl])
    | cat l r =>
      rw [hr] at hrwf hd; dsimp only [SegRule.wf] at hrwf hd
      rcases nzSlopeDiffs_append _ _ d hd with h1 | h2 | ⟨sl, sf, hsl, hsf, rfl⟩
      · exact ruleDiffPoolAux_mono rules (by omega) d (ih l hrwf.1 (by omega) d h1)
      · exact ruleDiffPoolAux_mono rules (by omega) d (ih r hrwf.2 (by omega) d h2)
      · exact mem_ruleDiffPoolAux_of_opt rules (Nat.lt_succ_self idx)
          (by unfold ruleDiffOpt; rw [hget, hr]; dsimp only; rw [hsl, hsf])

/-- Constructive `List Int` pigeonhole (ZERO `Classical.choice`!). -/
def listEraseInt (a : Int) : List Int → List Int
  | [] => []
  | x :: xs => if x = a then xs else x :: listEraseInt a xs

theorem listEraseInt_length {a : Int} {ys : List Int} (h : a ∈ ys) :
    (listEraseInt a ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases h
  | cons y rest ih =>
    unfold listEraseInt
    by_cases he : y = a
    · rw [if_pos he]; rfl
    · rw [if_neg he]
      cases h with
      | head => exact absurd rfl he
      | tail _ ht => simp only [List.length_cons]; have := ih ht; omega

theorem mem_listEraseInt_of_ne {a x : Int} {ys : List Int} (h : x ∈ ys) (hne : x ≠ a) :
    x ∈ listEraseInt a ys := by
  induction ys with
  | nil => cases h
  | cons y rest ih =>
    unfold listEraseInt
    by_cases he : y = a
    · rw [if_pos he]
      cases h with
      | head => exact absurd he hne
      | tail _ ht => exact ht
    · rw [if_neg he]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

theorem nodup_length_le_of_subset :
    ∀ (xs ys : List Int), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs; induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys hnd hsub
    have ha_not_in : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_in : a ∈ ys := hsub a (List.Mem.head _)
    have hlen := listEraseInt_length ha_in
    have hsub' : ∀ x ∈ rest, x ∈ listEraseInt a ys := fun x hx =>
      mem_listEraseInt_of_ne (hsub x (List.Mem.tail _ hx)) (fun hEq => ha_not_in (hEq ▸ hx))
    have hrec := ih (listEraseInt a ys) hnd_r hsub'
    simp only [List.length_cons]; omega

/-- Headline Theorem 3A (`theorem_segSlp_distinct_nzSlopeDiffs_le_size`):
    ANY pairwise-distinct list of non-zero adjacent log-slope jumps occurring in `G.toPA.segs`
    has length `≤ G.size` (even with `.geomRun`, `.repeat`, `.affineRepeat`, `.shift`, `.cat`!). -/
theorem theorem_segSlp_distinct_nzSlopeDiffs_le_size (G : SegSLP) (targets : List Int)
    (hnd : targets.Nodup) (hsub : ∀ d ∈ targets, d ∈ nzSlopeDiffs G.toPA.segs) :
    targets.length ≤ G.size := by
  have hpool : ∀ d ∈ targets, d ∈ ruleDiffPoolAux G.rules G.size := fun d hd =>
    ruleDiffPoolAux_mono G.rules (by unfold SegSLP.size; exact G.hroot) d
      (expandRule_nzSlopeDiffs_in_pool G.rules G.wf G.root G.hroot d
        (nzSlopeDiffs_simplifySegs_sub G.expand d (hsub d hd)))
  exact Nat.le_trans (nodup_length_le_of_subset targets (ruleDiffPoolAux G.rules G.size) hnd hpool)
    (ruleDiffPoolAux_length_le G.rules G.size)

-- Canonical `[F, F]` bump-chain family proving `Ω(m)` `SegSLP` lower bound & `dd_amp_quot_segslp` refutation!
def bumpUnit (k : Nat) : List Seg :=
  let p : Int := ((k + 1 : Nat) : Int)
  [⟨DyadPos.one, 0⟩, ⟨DyadPos.one.scale (-p), p⟩, ⟨DyadPos.one, -p⟩]

def bumpChain : Nat → List Seg
  | 0 => []
  | m + 1 => bumpChain m ++ bumpUnit m

theorem bumpUnit_width_eq_height (k : Nat) :
    segsOptWidth (bumpUnit k) = segsOptHeight (bumpUnit k) := by
  unfold bumpUnit
  simp only [segsOptWidth, segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
             int_neg_add_self, DyadPos.add_comm (DyadPos.one.scale (-((k + 1 : Nat) : Int))) DyadPos.one]

theorem bumpChain_width_eq_height (m : Nat) :
    segsOptWidth (bumpChain m) = segsOptHeight (bumpChain m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [bumpChain, segsOptWidth_append, segsOptHeight_append, ih, bumpUnit_width_eq_height]

theorem bumpChain_canonical (m : Nat) : CanonicalSegs (bumpChain m) := by
  have hne : ∀ m : Nat, optLastSlope (bumpChain m) ≠ some 0 := by
    intro m; cases m with
    | zero => simp [bumpChain, optLastSlope]
    | succ k =>
      have hlast : ∀ (l : List Seg) (s : Seg), optLastSlope (l ++ [s]) = some s.logSlope := by
        intro l s; induction l with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => exact ih
      have hbc : bumpChain (k + 1) = (bumpChain k ++ [⟨DyadPos.one, 0⟩, ⟨DyadPos.one.scale (-((k + 1 : Nat) : Int)), ((k + 1 : Nat) : Int)⟩]) ++
          [⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩] := by simp [bumpChain, bumpUnit]
      rw [hbc, hlast]; dsimp only; intro h; injection h with h0; omega
  have hadj_app : ∀ (l1 l2 : List Seg), AdjacentDistinct (l1.map (·.logSlope)) → AdjacentDistinct (l2.map (·.logSlope)) →
      (∀ sl sf, optLastSlope l1 = some sl → optFirstSlope l2 = some sf → sl ≠ sf) →
      AdjacentDistinct ((l1 ++ l2).map (·.logSlope)) := by
    intro l1; induction l1 with
    | nil => intro _ _ h2 _; exact h2
    | cons x xs ih =>
      intro l2 h1 h2 hseam
      cases xs with
      | nil =>
        cases l2 with
        | nil => simp [AdjacentDistinct]
        | cons y ys =>
          simp only [List.cons_append, List.nil_append, List.map_cons, AdjacentDistinct]
          exact ⟨hseam x.logSlope y.logSlope rfl rfl, h2⟩
      | cons y ys =>
        simp only [List.cons_append, List.map_cons, AdjacentDistinct] at h1 ⊢
        exact ⟨h1.1, ih l2 h1.2 h2 (fun sl sf hsl hsf => hseam sl sf hsl hsf)⟩
  have hcanon_of : ∀ l : List Seg, AdjacentDistinct (l.map (·.logSlope)) → optLastSlope l ≠ some 0 → CanonicalSegs l := by
    intro l; induction l with
    | nil => intro _ _; simp [CanonicalSegs, slopesOf, AdjacentDistinct]
    | cons x xs ih =>
      intro hadj hlast
      cases xs with
      | nil =>
        unfold CanonicalSegs slopesOf; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct]
        exact ⟨fun h0 => hlast (by simp [optLastSlope, h0]), trivial⟩
      | cons y ys =>
        unfold CanonicalSegs slopesOf at ih ⊢
        simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hadj ⊢
        exact ⟨hadj.1, ih hadj.2 hlast⟩
  have hadj : ∀ m : Nat, AdjacentDistinct ((bumpChain m).map (·.logSlope)) := by
    intro m; induction m with
    | zero => simp [bumpChain, AdjacentDistinct]
    | succ k ih =>
      apply hadj_app (bumpChain k) (bumpUnit k) ih
      · simp only [bumpUnit, List.map_cons, List.map_nil, AdjacentDistinct]
        exact ⟨by omega, by omega, trivial⟩
      · intro sl sf hsl hsf
        simp only [bumpUnit, optFirstSlope, Option.some.injEq] at hsf; subst hsf
        intro hEq; subst hEq; exact hne k hsl
  exact hcanon_of (bumpChain m) (hadj m) (hne m)

def bumpChainPA (m : Nat) : PAHomeo := ⟨bumpChain m, bumpChain_canonical m⟩

theorem segsDelta_add_width_eqv_height (l : List Seg) :
    ((segsDelta l).add (optDyadInt (segsOptWidth l))).eqv (optDyadInt (segsOptHeight l)) := by
  have hfold : ∀ (ls : List Seg) (acc : DyadInt),
      (ls.foldl (fun a s => a.add (segDelta s)) acc).eqv (acc.add (segsDelta ls)) := by
    intro ls; induction ls with
    | nil => intro acc; unfold segsDelta; simp only [List.foldl_nil]; exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv acc)
    | cons s rest ih =>
      intro acc
      have h1 := ih (acc.add (segDelta s))
      have h2 := ih (DyadInt.zero.add (segDelta s))
      refine DyadInt.eqv_trans h1 ?_
      refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv acc (segDelta s) (segsDelta rest)) ?_
      apply DyadInt.add_congr (DyadInt.eqv_refl acc)
      exact DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)) (DyadInt.eqv_refl _)) (DyadInt.eqv_symm h2)
  induction l with
  | nil => exact DyadInt.eqv_refl DyadInt.zero
  | cons s rest ih =>
    have hstep : (segsDelta (s :: rest)).eqv ((segDelta s).add (segsDelta rest)) := by
      unfold segsDelta; simp only [List.foldl_cons]
      exact DyadInt.eqv_trans (hfold rest (DyadInt.zero.add (segDelta s)))
        (DyadInt.add_congr (DyadInt.add_zero_left_eqv _) (DyadInt.eqv_refl _))
    have hoptW : (optDyadInt (segsOptWidth (s :: rest))).eqv
        ((DyadInt.ofDyadPos s.dx).add (optDyadInt (segsOptWidth rest))) := by
      simp only [segsOptWidth]
      cases segsOptWidth rest with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv _)
      | some w => exact DyadPos.add_eqv s.dx w
    have hoptH : (optDyadInt (segsOptHeight (s :: rest))).eqv
        ((DyadInt.ofDyadPos (s.dx.scale s.logSlope)).add (optDyadInt (segsOptHeight rest))) := by
      simp only [segsOptHeight]
      cases segsOptHeight rest with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv _)
      | some h => exact DyadPos.add_eqv (s.dx.scale s.logSlope) h
    refine DyadInt.eqv_trans (DyadInt.add_congr hstep hoptW) ?_
    have hcancel : (((segDelta s).add (segsDelta rest)).add ((DyadInt.ofDyadPos s.dx).add (optDyadInt (segsOptWidth rest)))).eqv
        ((DyadInt.ofDyadPos (s.dx.scale s.logSlope)).add ((segsDelta rest).add (optDyadInt (segsOptWidth rest)))) := by
      rw [DyadInt.eqv_iff_common]; intro e he1 he2
      simp only [segDelta, DyadInt.add_exp, DyadInt.neg] at he1 he2
      have h1 := DyadInt.add_val_at ((segDelta s).add (segsDelta rest))
        ((DyadInt.ofDyadPos s.dx).add (optDyadInt (segsOptWidth rest))) e (by simp only [segDelta, DyadInt.add_exp, DyadInt.neg]; omega)
      have h1a := DyadInt.add_val_at (segDelta s) (segsDelta rest) e (by simp only [segDelta, DyadInt.add_exp, DyadInt.neg]; omega)
      have h1aa := DyadInt.add_val_at (DyadInt.ofDyadPos (s.dx.scale s.logSlope)) (DyadInt.ofDyadPos s.dx).neg e (by simp only [DyadInt.neg]; omega)
      have h1b := DyadInt.add_val_at (DyadInt.ofDyadPos s.dx) (optDyadInt (segsOptWidth rest)) e (by omega)
      have h2 := DyadInt.add_val_at (DyadInt.ofDyadPos (s.dx.scale s.logSlope)) ((segsDelta rest).add (optDyadInt (segsOptWidth rest))) e (by simp only [DyadInt.add_exp]; omega)
      have h2b := DyadInt.add_val_at (segsDelta rest) (optDyadInt (segsOptWidth rest)) e (by omega)
      rw [h1.2, h1a.2, h1b.2, h2.2, h2b.2]
      unfold segDelta
      rw [h1aa.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
    exact DyadInt.eqv_trans hcancel (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) ih) (DyadInt.eqv_symm hoptH))

theorem segsDelta_eqv_zero_of_width_eq_height {l : List Seg} (h : segsOptWidth l = segsOptHeight l) :
    (segsDelta l).eqv (DyadInt.ofInt 0) := by
  have h1 := segsDelta_add_width_eqv_height l
  rw [h] at h1
  rw [DyadInt.eqv_iff_common] at h1 ⊢
  intro e hea _
  let m := min e (optDyadInt (segsOptHeight l)).exp
  have hm1 := h1 m (by rw [DyadInt.add_exp]; omega) (by omega)
  have hv := DyadInt.add_val_at (segsDelta l) (optDyadInt (segsOptHeight l)) m (by omega)
  rw [hv.2] at hm1
  have h0 : (segsDelta l).num * ((2 ^ ((segsDelta l).exp - m).toNat : Nat) : Int) = 0 := by omega
  have hsplit : ((segsDelta l).exp - m).toNat = ((segsDelta l).exp - e).toNat + (e - m).toNat := by omega
  rw [hsplit, int_pow2_add, ← Int.mul_assoc] at h0
  have hz : (segsDelta l).num * ((2 ^ ((segsDelta l).exp - e).toNat : Nat) : Int) = 0 :=
    int_mul_pow2_cancel_right (by simpa [Int.zero_mul] using h0)
  simp only [DyadInt.ofInt, Int.zero_mul]; exact hz

theorem bumpChainPA_ab_zero (m : Nat) :
    (bumpChainPA m).ab = abZero ∧ HasIntDelta (bumpChainPA m) := by
  have hhead : (match bumpChain m with | [] => (0 : Int) | s :: _ => s.logSlope) = 0 := by
    induction m with
    | zero => rfl
    | succ k ih =>
      cases hk : bumpChain k with
      | nil => simp [bumpChain, hk, bumpUnit]
      | cons s rest => simp [bumpChain, hk] at ih ⊢; exact ih
  have h0 := segsDelta_eqv_zero_of_width_eq_height (bumpChain_width_eq_height m)
  have hfl : (segsDelta (bumpChain m)).toFloorInt = 0 := DyadInt.eqv_ofInt_toFloorInt h0
  exact ⟨by unfold PAHomeo.ab abZero bumpChainPA; dsimp only; rw [hhead, hfl], ⟨0, h0⟩⟩

/-- Every bump step `bumpStepPA m` is a 3-segment `[F, F]` homeomorphism! -/
def bumpStepSegs (m : Nat) : List Seg :=
  let w0 : DyadPos := match segsOptWidth (bumpChain m) with | none => DyadPos.one | some w => w.add DyadPos.one
  let p : Int := ((m + 1 : Nat) : Int)
  [⟨w0, 0⟩, ⟨DyadPos.one.scale (-p), p⟩, ⟨DyadPos.one, -p⟩]

theorem bumpStepSegs_canonical (m : Nat) : CanonicalSegs (bumpStepSegs m) := by
  unfold bumpStepSegs CanonicalSegs slopesOf
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct]
  refine ⟨by omega, by omega, by omega, trivial⟩

def bumpStepPA (m : Nat) : PAHomeo := ⟨bumpStepSegs m, bumpStepSegs_canonical m⟩

theorem bumpStepPA_ab_zero (m : Nat) :
    (bumpStepPA m).ab = abZero ∧ HasIntDelta (bumpStepPA m) := by
  have hwh : segsOptWidth (bumpStepSegs m) = segsOptHeight (bumpStepSegs m) := by
    unfold bumpStepSegs
    simp only [segsOptWidth, segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_neg_add_self, DyadPos.add_comm (DyadPos.one.scale (-((m + 1 : Nat) : Int))) DyadPos.one]
  have h0 := segsDelta_eqv_zero_of_width_eq_height hwh
  have hfl : (segsDelta (bumpStepSegs m)).toFloorInt = 0 := DyadInt.eqv_ofInt_toFloorInt h0
  exact ⟨by unfold PAHomeo.ab abZero bumpStepPA; dsimp only; rw [hfl]; rfl, ⟨0, h0⟩⟩

theorem bumpChainPA_comp_step (m : Nat) :
    (bumpChainPA m).comp (bumpStepPA m) = bumpChainPA (m + 1) := by
  apply theorem_pa_ext_of_evalPt; intro x
  rw [theorem_comp_evalPt]
  unfold PAHomeo.evalPt bumpChainPA bumpStepPA; dsimp only
  cases hw : segsOptWidth (bumpChain m) with
  | none =>
    have hnil := (segsOptWidth_none_iff _).mp hw
    simp only [bumpChain, bumpStepSegs, hnil, List.nil_append, evalPtAux]; rfl
  | some wm =>
    have hh : segsOptHeight (bumpChain m) = some wm := by rw [← bumpChain_width_eq_height m, hw]
    have happ := evalPtAux_append_split (bumpChain m) (bumpUnit m) x none
    rw [hw] at happ; dsimp only at happ
    cases hcx : x.cmp wm with
    | lt | eq =>
      have hle : x.cmp wm ≠ .gt := by rw [hcx]; intro c; cases c
      rw [hcx] at happ; rw [show bumpChain (m + 1) = bumpChain m ++ bumpUnit m from rfl, happ]
      have hy_le : (evalPtAux (bumpChain m) x none).cmp (wm.add DyadPos.one) ≠ .gt := by
        have h1 := evalPtAux_le_height (bumpChain m) wm wm x hw hh hle
        have hlt := DyadPos.cmp_le_lt_trans h1 (DyadPos.cmp_lt_add_right wm DyadPos.one)
        rw [hlt]; intro c; cases c
      unfold bumpStepSegs; rw [hw]; dsimp only
      rw [evalPtAux_head_le _ _ _ hy_le, DyadPos.scale_zero]
    | gt =>
      rw [hcx, hh] at happ; simp only [optAddPos] at happ
      rw [show bumpChain (m + 1) = bumpChain m ++ bumpUnit m from rfl, happ,
          evalPtAux_of_gt_width hw hh hcx, evalPtAux_yAcc_eq (bumpUnit m) (x.sub wm) (some wm)]
      dsimp only [optAddRight]
      unfold bumpStepSegs bumpUnit; rw [hw]; dsimp only
      cases hc1 : (x.sub wm).cmp DyadPos.one with
      | lt | eq =>
        have hle1 : (x.sub wm).cmp DyadPos.one ≠ .gt := by rw [hc1]; intro c; cases c
        have hle2 : (wm.add (x.sub wm)).cmp (wm.add DyadPos.one) ≠ .gt := by rw [DyadPos.cmp_add_left]; exact hle1
        rw [evalPtAux_head_le _ _ _ hle2, evalPtAux_head_le _ _ _ hle1, DyadPos.scale_zero, DyadPos.scale_zero]
      | gt =>
        have hgt2 : (wm.add (x.sub wm)).cmp (wm.add DyadPos.one) = .gt := by rw [DyadPos.cmp_add_left]; exact hc1
        have hsub2 : (wm.add (x.sub wm)).sub (wm.add DyadPos.one) = (x.sub wm).sub DyadPos.one := by
          apply DyadPos.add_left_cancel (a := wm.add DyadPos.one)
          have hL : (wm.add DyadPos.one).add ((wm.add (x.sub wm)).sub (wm.add DyadPos.one)) = wm.add (x.sub wm) := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt2
          have hR : DyadPos.one.add ((x.sub wm).sub DyadPos.one) = x.sub wm := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc1
          rw [hL, DyadPos.add_assoc, hR]
        have hsum1 : DyadPos.one.add ((x.sub wm).sub DyadPos.one) = x.sub wm := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc1
        have hsum2 : (wm.add DyadPos.one).add ((x.sub wm).sub DyadPos.one) = wm.add (x.sub wm) := by
          rw [DyadPos.add_assoc, hsum1]
        conv => lhs; rw [← hsum2]
        conv => rhs; arg 2; rw [← hsum1]
        rw [evalPtAux_head_gt, evalPtAux_head_gt, DyadPos.scale_zero, DyadPos.scale_zero, DyadPos.add_assoc]

/-- Exact `Ω(m)` lower bound on ANY `SegSLP` realizing `bumpChainPA m`! -/
theorem theorem_bumpChain_segslp_lower_bound (m : Nat) (G : SegSLP) (h : G.toPA = bumpChainPA m) :
    m ≤ G.size := by
  let targets : List Int := (List.range m).map (fun j => ((j + 1 : Nat) : Int))
  have hlen : targets.length = m := by simp [targets]
  have hnd : targets.Nodup := by
    have hinj : ∀ a b : Nat, ((a + 1 : Nat) : Int) = ((b + 1 : Nat) : Int) → a = b := fun a b hab => by omega
    have hmap_nd : ∀ l : List Nat, l.Nodup → (l.map (fun j => ((j + 1 : Nat) : Int))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hn; rw [List.nodup_cons] at hn; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hn.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hxy⟩
        exact hn.1 (hinj y x hxy ▸ hy)
    exact hmap_nd (List.range m) List.nodup_range
  have hmem_unit : ∀ j : Nat, ((j + 1 : Nat) : Int) ∈ nzSlopeDiffs (bumpUnit j) := by
    intro j; unfold bumpUnit nzSlopeDiffs; dsimp only
    have hne : ((j + 1 : Nat) : Int) - 0 ≠ 0 := by omega
    rw [if_neg hne, Int.sub_zero]; exact List.Mem.head _
  have hmem_chain : ∀ m j : Nat, j < m → ((j + 1 : Nat) : Int) ∈ nzSlopeDiffs (bumpChain m) := by
    intro m; induction m with
    | zero => intro _ hj; omega
    | succ k ih =>
      intro j hj
      by_cases hjk : j < k
      · exact nzSlopeDiffs_append_left (bumpChain k) (bumpUnit k) _ (ih j hjk)
      · have hEq : j = k := by omega
        subst hEq; exact nzSlopeDiffs_append_right (bumpChain j) (bumpUnit j) _ (hmem_unit j)
  have hsub : ∀ d ∈ targets, d ∈ nzSlopeDiffs G.toPA.segs := by
    intro d hd; rw [h]
    rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩
    exact hmem_chain m j (List.mem_range.mp hj)
  have hle := theorem_segSlp_distinct_nzSlopeDiffs_le_size G targets hnd hsub
  rw [hlen] at hle; exact hle

/-- Constructive `SegSLP` realizing `bumpChainPA m` with exact size `6 * m + 1` (`+6` per step, `maxReps = 1`). -/
def bumpChainSegSLP : Nat → SegSLP
  | 0 => ⟨[.empty], fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; trivial, 0, by simp⟩
  | k + 1 =>
    let G := bumpChainSegSLP k
    let n := G.size
    let p : Int := ((k + 1 : Nat) : Int)
    let extra : List SegRule :=
      [ .single ⟨DyadPos.one, 0⟩,
        .single ⟨DyadPos.one.scale (-p), p⟩,
        .single ⟨DyadPos.one, -p⟩,
        .cat n (n + 1),
        .cat (n + 3) (n + 2),
        .cat G.root (n + 4) ]
    have hwf' : SegRulesWF (G.rules ++ extra) := segRulesWF_append_extra G.wf (fun j hj => by
      match j, hj with
      | 0, _ => trivial
      | 1, _ => trivial
      | 2, _ => trivial
      | 3, _ =>
        simp only [extra, List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, n, SegSLP.size]
        exact ⟨by omega, by omega⟩
      | 4, _ =>
        simp only [extra, List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, n, SegSLP.size]
        exact ⟨by omega, by omega⟩
      | 5, _ =>
        simp only [extra, List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, n, SegSLP.size]
        have := G.hroot; exact ⟨by omega, by omega⟩
      | _ + 6, hj => simp [extra] at hj; omega)
    ⟨G.rules ++ extra, hwf', n + 5, by simp [extra, n, SegSLP.size]⟩

theorem bumpChainSegSLP_expand (m : Nat) : (bumpChainSegSLP m).expand = bumpChain m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    let G := bumpChainSegSLP k
    let n := G.size
    let p : Int := ((k + 1 : Nat) : Int)
    let extra : List SegRule :=
      [ .single ⟨DyadPos.one, 0⟩,
        .single ⟨DyadPos.one.scale (-p), p⟩,
        .single ⟨DyadPos.one, -p⟩,
        .cat n (n + 1),
        .cat (n + 3) (n + 2),
        .cat G.root (n + 4) ]
    have hg : ∀ j < 6, (G.rules ++ extra)[n + j]? = extra[j]? := fun j _ => by
      rw [List.getElem?_append_right (by simp [n, SegSLP.size]), show n + j - G.rules.length = j by simp [n, SegSLP.size]]
    have hwf' : SegRulesWF (G.rules ++ extra) := (bumpChainSegSLP (k + 1)).wf
    have h0 : (G.rules ++ extra)[n]? = some (.single ⟨DyadPos.one, 0⟩) := by
      have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
    have h1 : (G.rules ++ extra)[n + 1]? = some (.single ⟨DyadPos.one.scale (-p), p⟩) := hg 1 (by omega)
    have h2 : (G.rules ++ extra)[n + 2]? = some (.single ⟨DyadPos.one, -p⟩) := hg 2 (by omega)
    have h3 : (G.rules ++ extra)[n + 3]? = some (.cat n (n + 1)) := hg 3 (by omega)
    have h4 : (G.rules ++ extra)[n + 4]? = some (.cat (n + 3) (n + 2)) := hg 4 (by omega)
    have h5 : (G.rules ++ extra)[n + 5]? = some (.cat G.root (n + 4)) := hg 5 (by omega)
    change expandRule (G.rules ++ extra) (n + 5) = bumpChain k ++ bumpUnit k
    rw [expandRule_eq_of_getElem? hwf' h5]; dsimp only
    rw [expandRule_append_prefix G.wf extra G.root G.hroot,
        expandRule_eq_of_getElem? hwf' h4]; dsimp only
    rw [expandRule_eq_of_getElem? hwf' h3, expandRule_eq_of_getElem? hwf' h2]; dsimp only
    rw [expandRule_eq_of_getElem? hwf' h0, expandRule_eq_of_getElem? hwf' h1]; dsimp only
    change G.expand ++ bumpUnit k = bumpChain k ++ bumpUnit k
    rw [ih]

theorem bumpChainSegSLP_toPA_and_size (m : Nat) :
    (bumpChainSegSLP m).toPA = bumpChainPA m ∧
    (bumpChainSegSLP m).size = 6 * m + 1 ∧
    (bumpChainSegSLP m).maxReps = 1 := by
  have hpa : (bumpChainSegSLP m).toPA = bumpChainPA m := by
    apply PAHomeo.ext
    simp only [SegSLP.toPA, bumpChainSegSLP_expand, bumpChainPA]
    exact simplifySegs_of_canonical (bumpChain m) (bumpChain_canonical m)
  have hsz_all : ∀ k : Nat, (bumpChainSegSLP k).size = 6 * k + 1 := by
    intro k; induction k with
    | zero => rfl
    | succ j ih =>
      change ((bumpChainSegSLP j).rules ++ _).length = 6 * (j + 1) + 1
      rw [List.length_append]; simp only [List.length_cons, List.length_nil]
      unfold SegSLP.size at ih; omega
  have hmr_all : ∀ k : Nat, (bumpChainSegSLP k).maxReps = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ j ih =>
      have hge := foldl_max_ge (bumpChainSegSLP (j + 1)).rules 1
      have hle : (bumpChainSegSLP (j + 1)).maxReps ≤ (bumpChainSegSLP j).maxReps := by
        change ((bumpChainSegSLP j).rules ++ _).foldl (fun acc r => max acc r.repsOf) 1 ≤
               (bumpChainSegSLP j).rules.foldl (fun acc r => max acc r.repsOf) 1
        apply foldl_max_append_bound
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [SegRule.repsOf]; exact foldl_max_ge (bumpChainSegSLP j).rules 1)
      unfold SegSLP.maxReps at hle ih ⊢
      omega
  exact ⟨hpa, hsz_all m, hmr_all m⟩

/-- Constructive 5-rule `SegSLP` realizing every `[F, F]` bump step `bumpStepPA m`. -/
def bumpStepSegSLP (m : Nat) : SegSLP :=
  let w0 : DyadPos := match segsOptWidth (bumpChain m) with | none => DyadPos.one | some w => w.add DyadPos.one
  let p : Int := ((m + 1 : Nat) : Int)
  let rs : List SegRule :=
    [ .single ⟨w0, 0⟩,
      .single ⟨DyadPos.one.scale (-p), p⟩,
      .single ⟨DyadPos.one, -p⟩,
      .cat 0 1,
      .cat 3 2 ]
  ⟨rs, fun i hi => by
    match i, hi with
    | 0, _ => trivial
    | 1, _ => trivial
    | 2, _ => trivial
    | 3, _ => exact ⟨by omega, by omega⟩
    | 4, _ => exact ⟨by omega, by omega⟩
    | _ + 5, hi => simp [rs] at hi; omega,
    4, by simp [rs]⟩

theorem bumpStepSegSLP_toPA_and_size (m : Nat) :
    (bumpStepSegSLP m).toPA = bumpStepPA m ∧
    (bumpStepSegSLP m).size = 5 ∧
    (bumpStepSegSLP m).maxReps = 1 := by
  have hexp : (bumpStepSegSLP m).expand = bumpStepSegs m := by
    unfold SegSLP.expand bumpStepSegSLP bumpStepSegs
    dsimp only
    rfl
  refine ⟨?_, rfl, rfl⟩
  apply PAHomeo.ext
  simp only [SegSLP.toPA, hexp, bumpStepPA]
  exact simplifySegs_of_canonical (bumpStepSegs m) (bumpStepSegs_canonical m)

theorem theorem_bumpChain_exact_segslp_bounds (m : Nat) :
    (∀ G : SegSLP, G.toPA = bumpChainPA m → m ≤ G.size) ∧
    (bumpChainSegSLP m).toPA = bumpChainPA m ∧
    (bumpChainSegSLP m).size = 6 * m + 1 ∧
    (bumpStepSegSLP m).toPA = bumpStepPA m ∧
    (bumpStepSegSLP m).size = 5 :=
  ⟨theorem_bumpChain_segslp_lower_bound m,
   (bumpChainSegSLP_toPA_and_size m).1,
   (bumpChainSegSLP_toPA_and_size m).2.1,
   (bumpStepSegSLP_toPA_and_size m).1,
   (bumpStepSegSLP_toPA_and_size m).2.1⟩

/-! ============================================================================
    PART 4: Constructive Zero-`Classical.choice` Two-Tier Symmetric Quotient
            `DetPolyRAM` Capstone (`SegSLP.inv`, `SegSLP.lift`, `QuotDeriv`, `ddMul`,
            `SymDag`, & `track52b_symmetric_segslp_and_siege_master`)
    ============================================================================ -/

-- =============================================================================
-- 4A. Constructive `SegSLP.inv` & `SegSLP.lift` (Exact Size, Reps, & Soundness)
-- =============================================================================

def SegRule.inv : SegRule → SegRule
  | .empty => .empty
  | .single s => .single ⟨s.dx.scale s.logSlope, -s.logSlope⟩
  | .geomRun dx0 a s0 b len => .geomRun (dx0.scale s0) (a + b) (-s0) (-b) len
  | .shift c da db => .shift c (da + db) (-db)
  | .repeat c reps => .repeat c reps
  | .affineRepeat c a b reps => .affineRepeat c (a + b) (-b) reps
  | .cat l r => .cat l r

theorem SegRule.inv_wf {bound : Nat} {r : SegRule} (h : r.wf bound) : r.inv.wf bound := by
  cases r <;> exact h

theorem SegRule.inv_repsOf (r : SegRule) : r.inv.repsOf = r.repsOf := by
  cases r <;> rfl

def SegSLP.inv (G : SegSLP) : SegSLP :=
  ⟨G.rules.map SegRule.inv,
   fun i hi => by
     rw [List.length_map] at hi
     rw [List.getElem_map]
     exact SegRule.inv_wf (G.wf i hi),
   G.root,
   by rw [List.length_map]; exact G.hroot⟩

theorem invSegs_append (l1 l2 : List Seg) :
    invSegs (l1 ++ l2) = invSegs l1 ++ invSegs l2 := by
  unfold invSegs; exact List.map_append

theorem invSegs_shiftSegs (da db : Int) (l : List Seg) :
    invSegs (shiftSegs da db l) = shiftSegs (da + db) (-db) (invSegs l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [invSegs, shiftSegs, List.map_cons] at ih ⊢
    rw [ih]; congr 1; congr 1
    · rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    · omega

theorem invSegs_expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    invSegs (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale s0) (a + b) (-s0) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    unfold expandGeomRunAux invSegs
    simp only [List.map_cons]
    congr 1
    · congr 1
      · rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp, Int.mul_add]; congr 1; omega
      · rw [Int.mul_neg]; omega
    · exact ih (j + 1)

theorem invSegs_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    invSegs (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (invSegs base) (a + b) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    unfold expandAffineRepeatAux
    rw [invSegs_append, invSegs_shiftSegs, ih (j + 1)]
    congr 1
    have h1 : (j : Int) * a + (j : Int) * b = (j : Int) * (a + b) := by rw [Int.mul_add]
    have h2 : -((j : Int) * b) = (j : Int) * (-b) := by rw [Int.mul_neg]
    rw [h1, h2]

theorem invSegs_mergeAdjAux (cur : Seg) (rest : List Seg) :
    invSegs (mergeAdjAux cur rest) =
    mergeAdjAux ⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ (invSegs rest) := by
  induction rest generalizing cur with
  | nil => rfl
  | cons y ys ih =>
    unfold mergeAdjAux invSegs
    simp only [List.map_cons]
    by_cases h : cur.logSlope = y.logSlope
    · have hn : -cur.logSlope = -y.logSlope := by omega
      rw [if_pos h, if_pos hn]
      have hrec := ih ⟨cur.dx.add y.dx, cur.logSlope⟩
      dsimp only at hrec
      rw [DyadPos.scale_add, h] at hrec
      dsimp only [invSegs] at hrec
      rw [← h] at hrec ⊢
      exact hrec
    · have hn : -cur.logSlope ≠ -y.logSlope := by omega
      rw [if_neg h, if_neg hn]
      simp only [List.map_cons]
      exact congrArg _ (ih y)

theorem invSegs_mergeAdj (l : List Seg) : invSegs (mergeAdj l) = mergeAdj (invSegs l) := by
  cases l with
  | nil => rfl
  | cons x xs => exact invSegs_mergeAdjAux x xs

theorem invSegs_dropTrailZero (l : List Seg) : invSegs (dropTrailZero l) = dropTrailZero (invSegs l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold invSegs dropTrailZero
    simp only [List.map_cons]
    dsimp only [invSegs] at ih
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih; simp only [List.map_nil] at ih
      rw [← ih]
      by_cases h0 : x.logSlope = 0
      · have hn0 : -x.logSlope = 0 := by omega
        rw [if_pos h0, if_pos hn0]; rfl
      · have hn0 : -x.logSlope ≠ 0 := by omega
        rw [if_neg h0, if_neg hn0]; rfl
    | cons y ys =>
      rw [hd] at ih; simp only [List.map_cons] at ih
      rw [← ih]; rfl

theorem invSegs_simplifySegs (l : List Seg) : invSegs (simplifySegs l) = simplifySegs (invSegs l) := by
  unfold simplifySegs
  rw [invSegs_dropTrailZero, invSegs_mergeAdj]

theorem expandRule_map_inv (rules : List SegRule) (hwf : SegRulesWF rules) :
    ∀ idx < rules.length, expandRule (rules.map SegRule.inv) idx = invSegs (expandRule rules idx) := by
  have hwf_inv : SegRulesWF (rules.map SegRule.inv) := fun i hi => by
    rw [List.length_map] at hi; rw [List.getElem_map]; exact SegRule.inv_wf (hwf i hi)
  intro idx; induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hi
    have hi' : idx < (rules.map SegRule.inv).length := by rw [List.length_map]; exact hi
    rw [expandRule_eq_of_wf hwf_inv hi', expandRule_eq_of_wf hwf hi]
    rw [List.getElem_map]
    have hrwf := hwf idx hi
    cases hr : rules[idx]'hi with
    | empty => rfl
    | single s => rfl
    | geomRun dx0 a s0 b len =>
      exact (invSegs_expandGeomRunAux dx0 a s0 b 0 len).symm
    | shift c da db =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega), invSegs_shiftSegs]
    | «repeat» c reps =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega)]
      simpa using (invSegs_expandAffineRepeatAux (expandRule rules c) 0 0 0 reps).symm
    | affineRepeat c a b reps =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega), invSegs_expandAffineRepeatAux]
    | cat l r =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih l hrwf.1 (by omega), ih r hrwf.2 (by omega), invSegs_append]

theorem theorem_segSlp_inv_sound (G : SegSLP) :
    G.inv.toPA = G.toPA.inv ∧ G.inv.size = G.size ∧ G.inv.maxReps = G.maxReps := by
  have hpa : G.inv.toPA = G.toPA.inv := by
    apply PAHomeo.ext
    simp only [SegSLP.toPA, PAHomeo.inv, SegSLP.expand, SegSLP.inv]
    rw [expandRule_map_inv G.rules G.wf G.root G.hroot]
    rw [invSegs_simplifySegs, simplifySegs_of_canonical _ (simplifySegs_canonical _)]
  have hsz : G.inv.size = G.size := by simp [SegSLP.inv, SegSLP.size]
  have hmr : G.inv.maxReps = G.maxReps := by
    unfold SegSLP.maxReps SegSLP.inv; dsimp only
    have hgen : ∀ (l : List SegRule) (acc : Nat),
        (l.map SegRule.inv).foldl (fun a r => max a r.repsOf) acc =
        l.foldl (fun a r => max a r.repsOf) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, SegRule.inv_repsOf]
        exact ih _
    exact hgen G.rules 1
  exact ⟨hpa, hsz, hmr⟩

/-- Constructive `SegSLP.lift`: prepends the unit identity segment `[⟨1, 0⟩]` in `+2` rules! -/
def SegSLP.lift (G : SegSLP) : SegSLP :=
  let n := G.size
  let extra : List SegRule := [.single ⟨DyadPos.one, 0⟩, .cat n G.root]
  have hwf' : SegRulesWF (G.rules ++ extra) := segRulesWF_append_extra G.wf (fun j hj => by
    match j, hj with
    | 0, _ => trivial
    | 1, _ =>
      simp only [extra, List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, n, SegSLP.size]
      have := G.hroot; exact ⟨by omega, by omega⟩
    | _ + 2, hj => simp [extra] at hj; omega)
  ⟨G.rules ++ extra, hwf', n + 1, by simp [extra, n, SegSLP.size]⟩

theorem theorem_segSlp_lift_sound (G : SegSLP) :
    G.lift.toPA = G.toPA.lift ∧ G.lift.size = G.size + 2 ∧ G.lift.maxReps = G.maxReps := by
  let n := G.size
  let extra : List SegRule := [.single ⟨DyadPos.one, 0⟩, .cat n G.root]
  have hg0 : (G.rules ++ extra)[n]? = some (.single ⟨DyadPos.one, 0⟩) := by
    rw [List.getElem?_append_right (by simp [n, SegSLP.size]), show n - G.rules.length = 0 by simp [n, SegSLP.size]]; rfl
  have hg1 : (G.rules ++ extra)[n + 1]? = some (.cat n G.root) := by
    rw [List.getElem?_append_right (by simp [n, SegSLP.size]), show n + 1 - G.rules.length = 1 by simp [n, SegSLP.size]]; rfl
  have hexp : G.lift.expand = ⟨DyadPos.one, 0⟩ :: G.expand := by
    have hwf' : SegRulesWF (G.rules ++ extra) := G.lift.wf
    change expandRule (G.rules ++ extra) (n + 1) = ⟨DyadPos.one, 0⟩ :: G.expand
    rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
    rw [expandRule_eq_of_getElem? hwf' hg0, expandRule_append_prefix G.wf extra G.root G.hroot]; rfl
  have hpa : G.lift.toPA = G.toPA.lift := by
    apply theorem_pa_ext_of_evalPt; intro x
    simp only [SegSLP.toPA, PAHomeo.lift, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs, hexp]
    unfold evalPtAux
    cases x.cmp DyadPos.one with
    | lt | eq => rfl
    | gt =>
      dsimp only
      rw [evalPtAux_yAcc_eq G.expand, evalPtAux_yAcc_eq (simplifySegs G.expand), theorem_evalPtAux_simplifySegs]
  have hsz : G.lift.size = G.size + 2 := by simp [SegSLP.lift, SegSLP.size]
  have hmr : G.lift.maxReps = G.maxReps := by
    have hge : G.maxReps ≤ G.lift.maxReps := by
      unfold SegSLP.maxReps SegSLP.lift; dsimp only
      rw [List.foldl_append]; exact foldl_max_ge _ _
    have hle : G.lift.maxReps ≤ G.maxReps := by
      unfold SegSLP.maxReps SegSLP.lift; dsimp only
      apply foldl_max_append_bound
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (simp only [SegRule.repsOf]; exact foldl_max_ge G.rules 1)
    omega
  exact ⟨hpa, hsz, hmr⟩

-- =============================================================================
-- 4B. `CompMeasure`, `QuotDeriv`, `ddAmpM`, Two-Tier `ddMul`, & Formal Refutation
-- =============================================================================

structure CompMeasure where
  mu      : PAHomeo → Nat
  c_comp  : Nat
  hc_pos  : 1 ≤ c_comp
  hmu_pos : ∀ f, 1 ≤ mu f
  hinv    : ∀ f, mu f.inv ≤ mu f + 1
  hlift   : ∀ f, mu f.lift ≤ mu f + 2
  hcomp   : ∀ h g, h.ab = abZero → g.ab = abZero →
              mu (h.comp g) ≤ c_comp * (mu h + mu g)

inductive QuotDeriv where
  | atom (f : PAHomeo)
  | inv  (t : QuotDeriv)
  | lift (t : QuotDeriv)
  | comp (t1 t2 : QuotDeriv)

def QuotDeriv.eval : QuotDeriv → PAHomeo
  | .atom f => f
  | .inv t => t.eval.inv
  | .lift t => t.eval.lift
  | .comp t1 t2 => t1.eval.comp t2.eval

def QuotDeriv.height : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.height + 1
  | .lift t => t.height + 1
  | .comp t1 t2 => max t1.height t2.height + 1

def QuotDeriv.allCompAbZero : QuotDeriv → Prop
  | .atom _ => True
  | .inv t => t.allCompAbZero
  | .lift t => t.allCompAbZero
  | .comp t1 t2 => t1.eval.ab = abZero ∧ t2.eval.ab = abZero ∧ t1.allCompAbZero ∧ t2.allCompAbZero

def QuotDeriv.allAtomsBounded (M : CompMeasure) (B : Nat) : QuotDeriv → Prop
  | .atom f => M.mu f ≤ B
  | .inv t => t.allAtomsBounded M B
  | .lift t => t.allAtomsBounded M B
  | .comp t1 t2 => t1.allAtomsBounded M B ∧ t2.allAtomsBounded M B

/-- Strict amplification depth `dd_amp_quot_M`: counts every `[F, F]` composition step
    where `mu(t1 ∘ t2) > max(mu(t1), mu(t2))`. -/
def QuotDeriv.ddAmpM (M : CompMeasure) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddAmpM M
  | .lift t => t.ddAmpM M
  | .comp t1 t2 =>
    let d := max (t1.ddAmpM M) (t2.ddAmpM M)
    if M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) then d + 1 else d

/-- Two-tier multiplicative amplification depth `dd_mul(M, delta)`:
    ONLY increments when `mu(t1 ∘ t2) > max(mu(t1), mu(t2)) + delta`. -/
def QuotDeriv.ddMul (M : CompMeasure) (delta : Nat) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddMul M delta
  | .lift t => t.ddMul M delta
  | .comp t1 t2 =>
    let d := max (t1.ddMul M delta) (t2.ddMul M delta)
    if M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta then d + 1 else d

/-- Canonical linear `[F, F]` chain derivation realizing `bumpChainPA m` in `m` steps. -/
def bumpChainDeriv : Nat → QuotDeriv
  | 0 => .atom PAHomeo.id
  | k + 1 => .comp (bumpChainDeriv k) (.atom (bumpStepPA k))

theorem bumpChainDeriv_eval (m : Nat) : (bumpChainDeriv m).eval = bumpChainPA m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [bumpChainDeriv, QuotDeriv.eval, ih]
    exact bumpChainPA_comp_step k

theorem bumpChainDeriv_allCompAbZero (m : Nat) : (bumpChainDeriv m).allCompAbZero := by
  induction m with
  | zero => trivial
  | succ k ih =>
    simp only [bumpChainDeriv, QuotDeriv.allCompAbZero, bumpChainDeriv_eval]
    exact ⟨(bumpChainPA_ab_zero k).1, (bumpStepPA_ab_zero k).1, ih, trivial⟩

theorem bumpChainDeriv_height (m : Nat) : (bumpChainDeriv m).height = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [bumpChainDeriv, QuotDeriv.height, ih]

/-- Headline Theorem 3 (`theorem_refute_const_and_log_dd_amp_segslp`):
    Formal refutation of BOTH `dd_amp_quot_segslp ≤ 3` AND `dd_amp_quot_segslp = O(log u)`!
    For ANY `SegSLP`-faithful compression measure `M` with `O(1)` additive step bound `delta_step ≥ 1`
    and leaf bound `B_leaf` on `bumpStepPA k`, `(bumpChainDeriv m).ddAmpM M` grows as `Ω(m)`! -/
theorem theorem_refute_const_and_log_dd_amp_segslp
    (M : CompMeasure) (B_leaf delta_step : Nat) (hdelta : 1 ≤ delta_step)
    (hfaith : ∀ m, ∃ G : SegSLP, G.toPA = bumpChainPA m ∧ G.size ≤ M.mu (bumpChainPA m))
    (hleaf_id : M.mu PAHomeo.id ≤ B_leaf)
    (hleaf_step : ∀ k, M.mu (bumpStepPA k) ≤ B_leaf)
    (hstep : ∀ k, M.mu (bumpChainPA (k + 1)) ≤ M.mu (bumpChainPA k) + delta_step) :
    (∀ m, m ≤ B_leaf + delta_step * (bumpChainDeriv m).ddAmpM M) ∧
    (∃ m, 4 ≤ (bumpChainDeriv m).ddAmpM M) ∧
    (∀ C K : Nat, ∃ m, C * log2Nat (m + 1) + K < (bumpChainDeriv m).ddAmpM M) := by
  have hupper : ∀ m, M.mu (bumpChainPA m) ≤ B_leaf + delta_step * (bumpChainDeriv m).ddAmpM M := by
    intro m; induction m with
    | zero =>
      simp only [bumpChainDeriv, QuotDeriv.ddAmpM, Nat.mul_zero, Nat.add_zero]
      exact hleaf_id
    | succ k ih =>
      unfold bumpChainDeriv QuotDeriv.ddAmpM
      simp only [QuotDeriv.eval, bumpChainDeriv_eval, bumpChainPA_comp_step]
      have hmz : max ((bumpChainDeriv k).ddAmpM M) ((QuotDeriv.atom (bumpStepPA k)).ddAmpM M) =
          (bumpChainDeriv k).ddAmpM M := by change max _ 0 = _; omega
      rw [hmz]
      by_cases hgt : M.mu (bumpChainPA (k + 1)) > max (M.mu (bumpChainPA k)) (M.mu (bumpStepPA k))
      · rw [if_pos hgt]
        have hs := hstep k
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [if_neg hgt]
        have hst := hleaf_step k
        omega
  have hlin : ∀ m, m ≤ B_leaf + delta_step * (bumpChainDeriv m).ddAmpM M := by
    intro m
    rcases hfaith m with ⟨G, hG, hGle⟩
    have hlb := theorem_bumpChain_segslp_lower_bound m G hG
    exact Nat.le_trans hlb (Nat.le_trans hGle (hupper m))
  refine ⟨hlin, ?_, ?_⟩
  · refine ⟨B_leaf + 4 * delta_step, ?_⟩
    have h1 := hlin (B_leaf + 4 * delta_step)
    have h2 : delta_step * 4 ≤ delta_step * (bumpChainDeriv (B_leaf + 4 * delta_step)).ddAmpM M := by
      rw [Nat.mul_comm delta_step 4]; omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · intro C K
    rcases linear_beats_log2 (delta_step * C) (delta_step * K + B_leaf) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 := hlin m
    have hmul : delta_step * (C * log2Nat (m + 1) + K) < delta_step * (bumpChainDeriv m).ddAmpM M := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Headline Theorem 4 (`theorem_bumpChain_ddMul_zero`):
    Under the EXACT SAME additive step bound `delta_step`, the two-tier multiplicative depth
    `ddMul M delta_step` is IDENTICALLY `0` on the entire `bumpChainDeriv` family! -/
theorem theorem_bumpChain_ddMul_zero
    (M : CompMeasure) (delta_step : Nat)
    (hstep : ∀ k, M.mu (bumpChainPA (k + 1)) ≤ M.mu (bumpChainPA k) + delta_step) :
    ∀ m, (bumpChainDeriv m).ddMul M delta_step = 0 := by
  intro m; induction m with
  | zero => rfl
  | succ k ih =>
    unfold bumpChainDeriv QuotDeriv.ddMul
    simp only [QuotDeriv.eval, bumpChainDeriv_eval, bumpChainPA_comp_step, ih]
    have hmz : max 0 ((QuotDeriv.atom (bumpStepPA k)).ddMul M delta_step) = 0 := rfl
    rw [hmz]
    have hle : ¬ (M.mu (bumpChainPA (k + 1)) > max (M.mu (bumpChainPA k)) (M.mu (bumpStepPA k)) + delta_step) := by
      have hs := hstep k; omega
    rw [if_neg hle]

-- =============================================================================
-- 4C. Two-Tier Quotient Size Theorem, Executable `SymDag`, & `DetPolyRAM` Capstone
-- =============================================================================

/-- Headline Theorem 5 (`theorem_two_tier_quotient_dd_mul_bound`):
    Two-tier Highway #2 size bound separating `O(1)` additive drift (`height * max 2 delta`)
    from genuine multiplicative amplification (`(2 * M.c_comp) ^ (t.ddMul M delta)`). -/
theorem theorem_two_tier_quotient_dd_mul_bound
    (M : CompMeasure) (delta B : Nat) (t : QuotDeriv)
    (hab : t.allCompAbZero) (hat : t.allAtomsBounded M B) :
    M.mu t.eval ≤ (B + t.height * max 2 delta) * (2 * M.c_comp) ^ (t.ddMul M delta) := by
  let D := max 2 delta
  let C := 2 * M.c_comp
  have hD2 : 2 ≤ D := Nat.le_max_left 2 delta
  have hDd : delta ≤ D := Nat.le_max_right 2 delta
  have hC_pos : 1 ≤ C := by have := M.hc_pos; omega
  have hpow_pos : ∀ k : Nat, 1 ≤ C ^ k := fun k => Nat.one_le_pow k C hC_pos
  have hpow_mono : ∀ {a b : Nat}, a ≤ b → C ^ a ≤ C ^ b := fun h => Nat.pow_le_pow_right hC_pos h
  induction t with
  | atom f =>
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMul, Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact hat
  | inv t1 ih =>
    have hrec := ih hab hat
    have hi := M.hinv t1.eval
    have h1le : 1 ≤ D * C ^ (t1.ddMul M delta) := by
      have hp := hpow_pos (t1.ddMul M delta)
      calc 1 = 1 * 1 := rfl
        _ ≤ D * C ^ (t1.ddMul M delta) := Nat.mul_le_mul (by omega) hp
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMul]
    have heq : (B + (t1.height + 1) * D) * C ^ (t1.ddMul M delta) =
        (B + t1.height * D) * C ^ (t1.ddMul M delta) + D * C ^ (t1.ddMul M delta) := by
      rw [Nat.add_mul t1.height 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
    change M.mu t1.eval.inv ≤ (B + (t1.height + 1) * D) * C ^ (t1.ddMul M delta)
    rw [heq]
    exact Nat.le_trans hi (Nat.add_le_add hrec h1le)
  | lift t1 ih =>
    have hrec := ih hab hat
    have hl := M.hlift t1.eval
    have h2le : 2 ≤ D * C ^ (t1.ddMul M delta) := by
      have hp := hpow_pos (t1.ddMul M delta)
      calc 2 = 2 * 1 := rfl
        _ ≤ D * C ^ (t1.ddMul M delta) := Nat.mul_le_mul hD2 hp
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMul]
    have heq : (B + (t1.height + 1) * D) * C ^ (t1.ddMul M delta) =
        (B + t1.height * D) * C ^ (t1.ddMul M delta) + D * C ^ (t1.ddMul M delta) := by
      rw [Nat.add_mul t1.height 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
    change M.mu t1.eval.lift ≤ (B + (t1.height + 1) * D) * C ^ (t1.ddMul M delta)
    rw [heq]
    exact Nat.le_trans hl (Nat.add_le_add hrec h2le)
  | comp t1 t2 ih1 ih2 =>
    rcases hab with ⟨hab1, hab2, hcz1, hcz2⟩
    rcases hat with ⟨hat1, hat2⟩
    have hrec1 := ih1 hcz1 hat1
    have hrec2 := ih2 hcz2 hat2
    let hm := max t1.height t2.height
    let dm := max (t1.ddMul M delta) (t2.ddMul M delta)
    have hle1 : M.mu t1.eval ≤ (B + hm * D) * C ^ dm :=
      Nat.le_trans hrec1 (Nat.mul_le_mul
        (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_max_left _ _)) B)
        (hpow_mono (Nat.le_max_left _ _)))
    have hle2 : M.mu t2.eval ≤ (B + hm * D) * C ^ dm :=
      Nat.le_trans hrec2 (Nat.mul_le_mul
        (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_max_right _ _)) B)
        (hpow_mono (Nat.le_max_right _ _)))
    have hmax_le : max (M.mu t1.eval) (M.mu t2.eval) ≤ (B + hm * D) * C ^ dm :=
      Nat.max_le.mpr ⟨hle1, hle2⟩
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMul]
    by_cases hgt : M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta
    · rw [if_pos hgt]
      have hcmp := M.hcomp t1.eval t2.eval hab1 hab2
      have hsum : M.mu t1.eval + M.mu t2.eval ≤ 2 * ((B + hm * D) * C ^ dm) := by omega
      have hmul : M.c_comp * (M.mu t1.eval + M.mu t2.eval) ≤ (B + hm * D) * C ^ (dm + 1) := by
        have h1 := Nat.mul_le_mul_left M.c_comp hsum
        have heq : M.c_comp * (2 * ((B + hm * D) * C ^ dm)) = (B + hm * D) * C ^ (dm + 1) := by
          rw [Nat.pow_succ]
          dsimp only [C]
          rw [← Nat.mul_assoc M.c_comp 2, Nat.mul_comm M.c_comp 2, Nat.mul_comm (2 * M.c_comp),
              Nat.mul_assoc (B + hm * D)]
        rwa [heq] at h1
      have hgrow : (B + hm * D) * C ^ (dm + 1) ≤ (B + (hm + 1) * D) * C ^ (dm + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_succ hm)) B)
      exact Nat.le_trans hcmp (Nat.le_trans hmul hgrow)
    · rw [if_neg hgt]
      have hdle : delta ≤ D * C ^ dm := by
        have hp := hpow_pos dm
        calc delta = delta * 1 := (Nat.mul_one delta).symm
          _ ≤ D * C ^ dm := Nat.mul_le_mul hDd hp
      have hbound : M.mu (t1.eval.comp t2.eval) ≤ (B + hm * D) * C ^ dm + D * C ^ dm := by omega
      have heq : (B + (hm + 1) * D) * C ^ dm = (B + hm * D) * C ^ dm + D * C ^ dm := by
        rw [Nat.add_mul hm 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
      change M.mu (t1.eval.comp t2.eval) ≤ (B + (hm + 1) * D) * C ^ dm
      rw [heq]; exact hbound

/-- Constructive executable symmetric `SegSLP` DAG (`compSegSLP_sym_auto` at every `.compSym` node). -/
inductive SymDag where
  | atom    (G : SegSLP)
  | inv     (d : SymDag)
  | lift    (d : SymDag)
  | compSym (d1 d2 : SymDag)

def SymDag.evalDag : SymDag → SegSLP
  | .atom G => G
  | .inv d => d.evalDag.inv
  | .lift d => d.evalDag.lift
  | .compSym d1 d2 => compSegSLP_sym_auto d2.evalDag d1.evalDag

def SymDag.toQuotDeriv : SymDag → QuotDeriv
  | .atom G => .atom G.toPA
  | .inv d => .inv d.toQuotDeriv
  | .lift d => .lift d.toQuotDeriv
  | .compSym d1 d2 => .comp d1.toQuotDeriv d2.toQuotDeriv

theorem theorem_symDag_sound (d : SymDag) :
    d.evalDag.toPA = d.toQuotDeriv.eval ∧
    (∀ x : DyadPos, evalSegSLP d.evalDag x = d.toQuotDeriv.eval.evalPt x) := by
  have hpa : d.evalDag.toPA = d.toQuotDeriv.eval := by
    induction d with
    | atom G => rfl
    | inv d ih =>
      simp only [SymDag.evalDag, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_segSlp_inv_sound d.evalDag).1, ih]
    | lift d ih =>
      simp only [SymDag.evalDag, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_segSlp_lift_sound d.evalDag).1, ih]
    | compSym d1 d2 ih1 ih2 =>
      simp only [SymDag.evalDag, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_compSegSLP_sym_auto_sound d2.evalDag d1.evalDag).1, ih1, ih2]
  exact ⟨hpa, fun x => by rw [theorem_evalSegSLP_sound, hpa]⟩

theorem pow_le_pow2_log2 (a k : Nat) : a ^ k ≤ 2 ^ (k * (log2Nat a + 1)) := by
  have hlt : a ≤ 2 ^ (log2Nat a + 1) := Nat.le_of_lt (pow2_log2Nat_succ_gt a)
  have hp := Nat.pow_le_pow_left hlt k
  rwa [← Nat.pow_mul, Nat.mul_comm (log2Nat a + 1) k] at hp

theorem pow2_mul_log2Nat_le (m u : Nat) : 2 ^ (m * log2Nat (u + 1)) ≤ (u + 1) ^ m := by
  rw [Nat.mul_comm m (log2Nat (u + 1)), Nat.pow_mul]
  exact Nat.pow_le_pow_left (pow2_log2Nat_le (by omega)) m

theorem pow_base_clog_add_const_le (C c K u : Nat) :
    C ^ (c * log2Nat (u + 1) + K) ≤ C ^ K * (u + 1) ^ (c * (log2Nat C + 1)) := by
  rw [Nat.pow_add, Nat.mul_comm (C ^ (c * log2Nat (u + 1))) (C ^ K)]
  apply Nat.mul_le_mul_left
  have h1 := pow_le_pow2_log2 C (c * log2Nat (u + 1))
  have heq : c * log2Nat (u + 1) * (log2Nat C + 1) = (c * (log2Nat C + 1)) * log2Nat (u + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (log2Nat (u + 1)) (log2Nat C + 1), ← Nat.mul_assoc]
  rw [heq] at h1
  exact Nat.le_trans h1 (pow2_mul_log2Nat_le (c * (log2Nat C + 1)) u)

/-- Headline Theorem 6 (`theorem_symmetric_segslp_quotient_detPolyRAM`):
    Constructive Zero-`Classical.choice` Highway #2 Two-Tier Symmetric Quotient `DetPolyRAM` Capstone!
    Whenever a `[F, F]` quotient derivation has logarithmic two-tier multiplicative depth
    `t.ddMul M delta ≤ c * log2Nat (u + 1) + K`, its `SegSLP` realization evaluates any dyadic point
    in EXPLICIT polynomial RAM time in `(B, t.height, delta, u + 1, log2(maxR + 1))`! -/
theorem theorem_symmetric_segslp_quotient_detPolyRAM
    (M : CompMeasure) (delta B u c K maxR : Nat)
    (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f ∧ G.size ≤ M.mu f ∧ G.maxReps ≤ maxR })
    (t : QuotDeriv) (hab : t.allCompAbZero) (hat : t.allAtomsBounded M B)
    (hdd : t.ddMul M delta ≤ c * log2Nat (u + 1) + K) :
    let G := (realize t.eval).val
    let polySize := (B + t.height * max 2 delta) * ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
    G.toPA = t.eval ∧
    (∀ x : DyadPos, evalSegSLP G x = t.eval.evalPt x) ∧
    G.size ≤ polySize ∧
    G.totalEvalSteps ≤ 4 * polySize * (log2Nat (maxR + 1) + 2) + 1 := by
  dsimp only
  let r := realize t.eval
  let G := r.val
  have hGpa : G.toPA = t.eval := r.property.1
  have hGsz : G.size ≤ M.mu t.eval := r.property.2.1
  have hGmr : G.maxReps ≤ maxR := r.property.2.2
  have hC_pos : 1 ≤ 2 * M.c_comp := by have := M.hc_pos; omega
  have hqt := theorem_two_tier_quotient_dd_mul_bound M delta B t hab hat
  have hpow1 : (2 * M.c_comp) ^ (t.ddMul M delta) ≤ (2 * M.c_comp) ^ (c * log2Nat (u + 1) + K) :=
    Nat.pow_le_pow_right hC_pos hdd
  have hpow2 := pow_base_clog_add_const_le (2 * M.c_comp) c K u
  have hsz_poly : G.size ≤ (B + t.height * max 2 delta) * ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1))) :=
    Nat.le_trans hGsz (Nat.le_trans hqt (Nat.mul_le_mul_left _ (Nat.le_trans hpow1 hpow2)))
  have heval_cost := theorem_evalSegSLP_polyram_cost G
  have hlog_mr : log2Nat (G.maxReps + 1) + 2 ≤ log2Nat (maxR + 1) + 2 :=
    Nat.add_le_add_right (log2Nat_mono (Nat.add_le_add_right hGmr 1)) 2
  have hsteps : G.totalEvalSteps ≤
      4 * ((B + t.height * max 2 delta) * ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))) *
      (log2Nat (maxR + 1) + 2) + 1 := by
    have hmul1 : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) ≤
        4 * ((B + t.height * max 2 delta) * ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))) *
        (log2Nat (maxR + 1) + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz_poly) hlog_mr
    omega
  exact ⟨hGpa, fun x => by rw [theorem_evalSegSLP_sound, hGpa], hsz_poly, hsteps⟩

/-- Direct executable `SymDag` corollary (ZERO external `realize` oracle — evaluates `d.evalDag` directly!). -/
theorem theorem_symDag_quotient_detPolyRAM
    (M : CompMeasure) (delta B u c K maxR : Nat)
    (d : SymDag)
    (hab : d.toQuotDeriv.allCompAbZero)
    (hat : d.toQuotDeriv.allAtomsBounded M B)
    (hdd : d.toQuotDeriv.ddMul M delta ≤ c * log2Nat (u + 1) + K)
    (hsz_le : d.evalDag.size ≤ M.mu d.toQuotDeriv.eval)
    (hmr_le : d.evalDag.maxReps ≤ maxR) :
    let polySize := (B + d.toQuotDeriv.height * max 2 delta) *
      ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
    d.evalDag.toPA = d.toQuotDeriv.eval ∧
    (∀ x : DyadPos, evalSegSLP d.evalDag x = d.toQuotDeriv.eval.evalPt x) ∧
    d.evalDag.size ≤ polySize ∧
    d.evalDag.totalEvalSteps ≤ 4 * polySize * (log2Nat (maxR + 1) + 2) + 1 := by
  dsimp only
  have hsd := theorem_symDag_sound d
  have hC_pos : 1 ≤ 2 * M.c_comp := by have := M.hc_pos; omega
  have hqt := theorem_two_tier_quotient_dd_mul_bound M delta B d.toQuotDeriv hab hat
  have hpow1 : (2 * M.c_comp) ^ (d.toQuotDeriv.ddMul M delta) ≤ (2 * M.c_comp) ^ (c * log2Nat (u + 1) + K) :=
    Nat.pow_le_pow_right hC_pos hdd
  have hpow2 := pow_base_clog_add_const_le (2 * M.c_comp) c K u
  have hsz_poly : d.evalDag.size ≤ (B + d.toQuotDeriv.height * max 2 delta) *
      ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1))) :=
    Nat.le_trans hsz_le (Nat.le_trans hqt (Nat.mul_le_mul_left _ (Nat.le_trans hpow1 hpow2)))
  have heval_cost := theorem_evalSegSLP_polyram_cost d.evalDag
  have hlog_mr : log2Nat (d.evalDag.maxReps + 1) + 2 ≤ log2Nat (maxR + 1) + 2 :=
    Nat.add_le_add_right (log2Nat_mono (Nat.add_le_add_right hmr_le 1)) 2
  have hsteps : d.evalDag.totalEvalSteps ≤
      4 * ((B + d.toQuotDeriv.height * max 2 delta) *
        ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))) *
      (log2Nat (maxR + 1) + 2) + 1 := by
    have hmul1 : 4 * d.evalDag.size * (log2Nat (d.evalDag.maxReps + 1) + 2) ≤
        4 * ((B + d.toQuotDeriv.height * max 2 delta) *
          ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))) *
        (log2Nat (maxR + 1) + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz_poly) hlog_mr
    omega
  exact ⟨hsd.1, hsd.2, hsz_poly, hsteps⟩

-- =============================================================================
-- 4D. Grand Track 52B Master Capstone Theorem
-- =============================================================================

/-- Grand Master Capstone for Track 52B (`s8s10-cdd101`):
    Bundles all headline machine-checked theorems in a single standalone `Init`-only Lean `4.24.0` package! -/
theorem track52b_symmetric_segslp_and_siege_master :
    -- (1) Symmetric `compSegSLP_sym` exact soundness (ZERO expansion of `G2.toPA.pieces`)
    (∀ G1 G2 : SegSLP,
      (compSegSLP_sym G1 G2).toPA = G2.toPA.comp G1.toPA ∧
      ∀ x : DyadPos, evalSegSLP (compSegSLP_sym G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x)) ∧
    -- (2) Symmetric `compSegSLP_sym` exact compressed size, `maxReps`, & logarithmic `symDepth` bound
    (∀ G1 G2 : SegSLP,
      (compSegSLP_sym G1 G2).size ≤
        G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
          symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
      (compSegSLP_sym G1 G2).maxReps ≤ max G1.maxReps G2.maxReps ∧
      G2.symDepth ≤ (G2.dagDepth + 1) * (log2Nat (G2.maxReps + 1) + 3)) ∧
    -- (3) Auto-folding `compSegSLP_sym_auto` exact soundness + `O(1)` `.affineRepeat` self-squaring closure
    (∀ G1 G2 : SegSLP,
      (compSegSLP_sym_auto G1 G2).toPA = G2.toPA.comp G1.toPA ∧
      ∀ x : DyadPos, evalSegSLP (compSegSLP_sym_auto G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x)) ∧
    (∀ (box : OrbitBox) (n : Nat), 1 ≤ n → ∀ k : Nat,
      let Gk := iterAutoSelfSquare (orbitBoxSegSLP box n) k
      Gk.toPA = (orbitBoxSegSLP box (n * 2 ^ k)).toPA ∧
      Gk.size ≤ box.core.size + 8 ∧
      (∀ x : DyadPos, evalSegSLP Gk x = (orbitBoxSegSLP box (n * 2 ^ k)).toPA.evalPt x)) ∧
    -- (4) Exact `SegSLP` lower & upper bounds on `bumpChainPA`
    (∀ m : Nat,
      (∀ G : SegSLP, G.toPA = bumpChainPA m → m ≤ G.size) ∧
      (bumpChainSegSLP m).toPA = bumpChainPA m ∧
      (bumpChainSegSLP m).size = 6 * m + 1 ∧
      (bumpStepSegSLP m).toPA = bumpStepPA m ∧
      (bumpStepSegSLP m).size = 5) ∧
    -- (5) Formal refutation of `dd_amp_quot_segslp ≤ 3` & `O(log u)` + simultaneous `ddMul = 0` rescue
    (∀ (M : CompMeasure) (B_leaf delta_step : Nat), 1 ≤ delta_step →
      (∀ m, ∃ G : SegSLP, G.toPA = bumpChainPA m ∧ G.size ≤ M.mu (bumpChainPA m)) →
      M.mu PAHomeo.id ≤ B_leaf →
      (∀ k, M.mu (bumpStepPA k) ≤ B_leaf) →
      (∀ k, M.mu (bumpChainPA (k + 1)) ≤ M.mu (bumpChainPA k) + delta_step) →
      (∃ m, 4 ≤ (bumpChainDeriv m).ddAmpM M) ∧
      (∀ C K : Nat, ∃ m, C * log2Nat (m + 1) + K < (bumpChainDeriv m).ddAmpM M) ∧
      (∀ m, (bumpChainDeriv m).ddMul M delta_step = 0)) ∧
    -- (6) Executable `SymDag` soundness & Two-Tier Quotient `DetPolyRAM` bound
    (∀ d : SymDag, d.evalDag.toPA = d.toQuotDeriv.eval ∧
      (∀ x : DyadPos, evalSegSLP d.evalDag x = d.toQuotDeriv.eval.evalPt x)) ∧
    (∀ (M : CompMeasure) (delta B u c K maxR : Nat)
      (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f ∧ G.size ≤ M.mu f ∧ G.maxReps ≤ maxR })
      (t : QuotDeriv), t.allCompAbZero → t.allAtomsBounded M B →
      t.ddMul M delta ≤ c * log2Nat (u + 1) + K →
      let G := (realize t.eval).val
      let polySize := (B + t.height * max 2 delta) * ((2 * M.c_comp) ^ K * (u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
      G.toPA = t.eval ∧
      (∀ x : DyadPos, evalSegSLP G x = t.eval.evalPt x) ∧
      G.size ≤ polySize ∧
      G.totalEvalSteps ≤ 4 * polySize * (log2Nat (maxR + 1) + 2) + 1) := by
  refine ⟨theorem_compSegSLP_sym_sound,
          theorem_compSegSLP_sym_size_and_reps,
          theorem_compSegSLP_sym_auto_sound,
          compSegSLP_self_square_O1,
          theorem_bumpChain_exact_segslp_bounds,
          fun M B_leaf delta_step hd hfaith hid hst hstep => ?_,
          theorem_symDag_sound,
          theorem_symmetric_segslp_quotient_detPolyRAM⟩
  have href := theorem_refute_const_and_log_dd_amp_segslp M B_leaf delta_step hd hfaith hid hst hstep
  exact ⟨href.2.1, href.2.2, theorem_bumpChain_ddMul_zero M delta_step hstep⟩

end S8S10.SymmetricSegSLPCompositionAndSiege
