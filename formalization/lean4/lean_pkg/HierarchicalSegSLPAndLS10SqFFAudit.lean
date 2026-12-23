/-!
# Sprint 50 — Track 50B (Candidate 101 / s8s10-cdd101):
# Non-Periodic Binary-Ruler Cantor `[F, F]` Refutation of Flat `SegBlock` ([证伪]/[机证]),
# Full Hierarchical `SegSLP` Quotient Upgrade & Constructive `DetPolyRAM` Evaluation ([机证]),
# and Exact Algebraic Resolution of `45F OpNet` vs `LS10FusedNet` `SqFF` Divergence ([机证])

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external imports
- ZERO forbidden escape-hatch tokens or custom assumptions
- ZERO `Classical.choice` on all constructive hierarchical `SegSLP`, `DetPolyRAM`, and `LS10` `Beta` theorems!
-/

namespace S8S10.HierarchicalSegSLPAndLS10SqFFAudit

/-! ============================================================================
    PART 0: Constructive Utilities, Exact `DyadPos` / `DyadInt`, & `45F` `PAHomeo`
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

/-- Constructive exponential dominance: `2^k` strictly beats every polynomial `C * (k + 1)^d`. -/
theorem pow2_beats_poly (C d : Nat) : ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k := by
  let s := C + d + 2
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
        rw [Nat.add_mul s 1 (s + 2), Nat.one_mul]; omega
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
          subst hm1; decide
        · have ihm := ih (by omega)
          have hpow2 : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := by
            rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ]
          have hstep : (m + 1 + 1) * (m + 1 + 2) ≤ 2 * ((m + 1) * (m + 2)) := by
            have h1 : m + 1 + 2 ≤ 2 * (m + 1) := by omega
            have h2 := Nat.mul_le_mul_left (m + 2) h1
            have h3 : (m + 2) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 2)) := by
              rw [Nat.mul_comm (m + 2), Nat.mul_assoc, Nat.mul_comm (m + 1)]
            rw [show m + 1 + 1 = m + 2 by omega]; omega
          omega
    omega
  have hpow_d : (k + 1) ^ d ≤ (2 ^ (s + 2)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hbase) d
  have hC_lt : C < 2 ^ (s + 2) := by
    have h1 : s < k + 1 := by
      have : 1 * (s + 2) ≤ (d + 1) * (s + 2) := Nat.mul_le_mul_right (s + 2) (by omega)
      omega
    omega
  have h1 : C * (k + 1) ^ d ≤ C * (2 ^ (s + 2)) ^ d := Nat.mul_le_mul_left C hpow_d
  have hpos : 0 < (2 ^ (s + 2)) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
  have h2 : C * (2 ^ (s + 2)) ^ d < 2 ^ (s + 2) * (2 ^ (s + 2)) ^ d :=
    Nat.mul_lt_mul_of_pos_right hC_lt hpos
  have h3 : 2 ^ (s + 2) * (2 ^ (s + 2)) ^ d = (2 ^ (s + 2)) ^ (d + 1) := by
    rw [Nat.pow_succ (2 ^ (s + 2)) d, Nat.mul_comm]
  rw [hpow_mul, ← h3]; exact Nat.lt_of_le_of_lt h1 h2

-- Exact `45F` `DyadPos` & `DyadInt`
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

def stripTwos (m : Nat) (e : Int) : DyadPos :=
  stripTwosAux m m e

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

def DyadInt.add (a b : DyadInt) : DyadInt :=
  if a.exp ≥ b.exp then
    ⟨a.num * (2 ^ (a.exp - b.exp).toNat : Nat) + b.num, b.exp⟩
  else
    ⟨a.num + b.num * (2 ^ (b.exp - a.exp).toNat : Nat), a.exp⟩

def DyadInt.ofDyadPos (d : DyadPos) : DyadInt := ⟨(d.mant : Int), d.exp⟩
def DyadInt.neg (a : DyadInt) : DyadInt := ⟨-a.num, a.exp⟩
def DyadInt.ofInt (z : Int) : DyadInt := ⟨z, 0⟩
def DyadInt.scale (a : DyadInt) (s : Int) : DyadInt := ⟨a.num, a.exp + s⟩

def DyadInt.toFloorInt (a : DyadInt) : Int :=
  if 0 ≤ a.exp then
    a.num * (2 ^ a.exp.toNat : Nat)
  else
    a.num / (2 ^ (-a.exp).toNat : Nat)

def DyadInt.eqv (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) = b.num
  else
    a.num = b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

def DyadInt.le (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) ≤ b.num
  else
    a.num ≤ b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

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
  rw [DyadInt.eqv_iff_common] at h ⊢
  intro e heb hea; exact (h e hea heb).symm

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
  intro e he1 he2
  rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a1 b1 e he1
  have h2 := DyadInt.add_val_at a2 b2 e he2
  rw [h1.2, h2.2]
  have ha' := ha e (by omega) (by omega)
  have hb' := hb e (by omega) (by omega)
  omega

theorem DyadInt.add_comm_eqv (a b : DyadInt) : (a.add b).eqv (b.add a) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  rw [DyadInt.add_exp] at he1 he2
  rw [(DyadInt.add_val_at a b e he1).2, (DyadInt.add_val_at b a e he2).2]; omega

theorem DyadInt.add_assoc_eqv (a b c : DyadInt) : ((a.add b).add c).eqv (a.add (b.add c)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  rw [DyadInt.add_exp, DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at (a.add b) c e (by rw [DyadInt.add_exp]; omega)
  have h1a := DyadInt.add_val_at a b e (by omega)
  have h2 := DyadInt.add_val_at a (b.add c) e (by rw [DyadInt.add_exp]; omega)
  have h2b := DyadInt.add_val_at b c e (by omega)
  rw [h1.2, h1a.2, h2.2, h2b.2]; omega

theorem DyadInt.add_zero_left_eqv (a : DyadInt) : (DyadInt.zero.add a).eqv a := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _
  rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at DyadInt.zero a e he1).2]; simp [DyadInt.zero]

theorem DyadInt.add_zero_right_eqv (a : DyadInt) : (a.add DyadInt.zero).eqv a :=
  DyadInt.eqv_trans (DyadInt.add_comm_eqv a DyadInt.zero) (DyadInt.add_zero_left_eqv a)

theorem DyadInt.add_neg_eqv (a : DyadInt) : (a.add a.neg).eqv DyadInt.zero := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _
  rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at a a.neg e he1).2]
  simp only [DyadInt.neg, DyadInt.zero, Int.zero_mul, Int.neg_mul]; omega

theorem DyadInt.neg_congr {a b : DyadInt} (h : a.eqv b) : a.neg.eqv b.neg := by
  rw [DyadInt.eqv_iff_common] at h ⊢
  intro e ha hb; simp only [DyadInt.neg, Int.neg_mul]; have := h e ha hb; omega

theorem DyadInt.neg_add_eqv (a b : DyadInt) : (a.add b).neg.eqv (a.neg.add b.neg) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp at he1
  rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b e he1
  have h2 := DyadInt.add_val_at a.neg b.neg e he2
  simp only [DyadInt.neg, Int.neg_mul] at h2 ⊢
  rw [h1.2, h2.2]; omega

theorem DyadInt.scale_congr {a b : DyadInt} (s : Int) (h : a.eqv b) : (a.scale s).eqv (b.scale s) := by
  rw [DyadInt.eqv_iff_common] at h ⊢
  intro e ha hb; simp only [DyadInt.scale] at ha hb ⊢
  have h' := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h'

theorem DyadInt.scale_add_eqv (a b : DyadInt) (s : Int) :
    ((a.add b).scale s).eqv ((a.scale s).add (b.scale s)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp + s at he1
  rw [DyadInt.add_exp] at he1 he2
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
  unfold DyadInt.eqv DyadInt.ofInt at h
  unfold DyadInt.toFloorInt
  by_cases h0 : 0 ≤ a.exp
  · have hge : a.exp ≥ 0 := by omega
    simp only [hge, ↓reduceIte, Int.sub_zero] at h
    simp only [h0, ↓reduceIte]; exact h
  · have hge : ¬ (a.exp ≥ 0) := by omega
    simp only [hge, ↓reduceIte, Int.zero_sub] at h
    simp only [h0, ↓reduceIte]; rw [h]
    have hpos : ((2 ^ (-a.exp).toNat : Nat) : Int) ≠ 0 := by
      have := int_pow2_pos (-a.exp).toNat; omega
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
      refine DyadInt.eqv_trans hrec ?_
      unfold DyadInt.eqv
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

theorem stripTwosAux_odd (fuel m : Nat) (e : Int) (hm : 0 < m) (hodd : m % 2 = 1) (hfl : m ≤ fuel) :
    stripTwosAux fuel m e = ⟨m / 2, e⟩ := by
  cases fuel with
  | zero => omega
  | succ f =>
    unfold stripTwosAux
    have hne : m ≠ 0 := by omega
    have hnev : m % 2 ≠ 0 := by omega
    simp [hne, hnev]

theorem stripTwos_odd (m : Nat) (e : Int) (hm : 0 < m) (hodd : m % 2 = 1) :
    stripTwos m e = ⟨m / 2, e⟩ := stripTwosAux_odd m m e hm hodd (Nat.le_refl m)

theorem stripTwos_double_odd (m : Nat) (e : Int) (hm : 0 < m) (hodd : m % 2 = 1) :
    stripTwos (2 * m) e = ⟨m / 2, e + 1⟩ := by
  unfold stripTwos
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  conv => lhs; rw [h2m]; unfold stripTwosAux
  have hne : 2 * m - 1 + 1 ≠ 0 := by omega
  have hev : (2 * m - 1 + 1) % 2 = 0 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  simp only [hne, hev, ↓reduceIte, hdiv]
  exact stripTwosAux_odd (2 * m - 1) m (e + 1) hm hodd (by omega)

theorem DyadPos.eq_of_eqv {a b : DyadPos}
    (h : (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b)) : a = b := by
  unfold DyadInt.eqv DyadInt.ofDyadPos at h
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h
    by_cases heq : a.exp = b.exp
    · have h0 : (a.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one] at h
      have hm : a.mant = b.mant := Int.ofNat.inj h
      unfold DyadPos.mant at hm
      cases a; cases b; simp only at heq hm; congr <;> omega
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
  · simp only [hge, ↓reduceIte] at h
    exfalso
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
  · simp only [hge, ↓reduceIte] at h ⊢
    rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]
  · simp only [hge, ↓reduceIte] at h ⊢
    rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]

theorem DyadPos.cmp_gt_sub_eqv {a b : DyadPos} (h : a.cmp b = .gt) :
    (DyadInt.ofDyadPos (a.sub b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b).neg) := by
  unfold DyadPos.cmp at h; unfold DyadPos.sub DyadInt.add DyadInt.neg DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := (Nat.compare_eq_gt).mp h
    have hs := stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp (by omega)
    refine DyadInt.eqv_trans hs ?_; unfold DyadInt.eqv
    have hr : b.exp ≥ b.exp := by omega
    simp only [hr, ↓reduceIte]
    have h0 : (b.exp - b.exp).toNat = 0 := by omega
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
    simp only [hr, ↓reduceIte]
    have h0 : (a.exp - a.exp).toNat = 0 := by omega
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
  rw [DyadInt.eqv_iff_common] at ha hb
  rw [DyadInt.lt_iff_common] at h ⊢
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
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega

theorem DyadPos.cmp_gt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .gt ↔ (DyadInt.ofDyadPos b).lt (DyadInt.ofDyadPos a) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos; dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hmin : min b.exp a.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]
    have hmin : min b.exp a.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega

-- Exact `45F` `Seg`, `CanonicalSegs`, & `PAHomeo`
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

theorem mergeAdjAux_length_le (cur : Seg) (rest : List Seg) :
    (mergeAdjAux cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]; have := ih ⟨cur.dx.add y.dx, cur.logSlope⟩; simp; omega
    · rw [if_neg h]; have := ih y; simp; omega

theorem mergeAdj_length_le (l : List Seg) : (mergeAdj l).length ≤ l.length := by
  cases l with | nil => simp [mergeAdj] | cons x xs => simpa [mergeAdj] using mergeAdjAux_length_le x xs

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

def dropTrailZero : List Seg → List Seg
  | [] => []
  | x :: xs =>
    match dropTrailZero xs with
    | [] => if x.logSlope = 0 then [] else [x]
    | ys => x :: ys

theorem dropTrailZero_length_le (l : List Seg) : (dropTrailZero l).length ≤ l.length := by
  induction l with
  | nil => simp [dropTrailZero]
  | cons x xs ih =>
    unfold dropTrailZero
    cases h : dropTrailZero xs with
    | nil => by_cases h0 : x.logSlope = 0 <;> simp [h0]
    | cons y ys => rw [h] at ih; simp at ih ⊢; omega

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

def simplifySegs (l : List Seg) : List Seg := dropTrailZero (mergeAdj l)

theorem simplifySegs_length_le (l : List Seg) : (simplifySegs l).length ≤ l.length :=
  Nat.le_trans (dropTrailZero_length_le _) (mergeAdj_length_le l)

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
def PAHomeo.xSq  : PAHomeo :=
  ⟨[⟨DyadPos.two, -2⟩, ⟨DyadPos.one, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩

def PAHomeo.pieces (g : PAHomeo) : Nat := g.segs.length + 1

def invSegs (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale s.logSlope, -s.logSlope⟩)

def PAHomeo.inv (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (invSegs g.segs), simplifySegs_canonical _⟩

theorem PAHomeo.pieces_inv_le (g : PAHomeo) : g.inv.pieces ≤ g.pieces := by
  unfold PAHomeo.pieces PAHomeo.inv; dsimp only
  have h1 := simplifySegs_length_le (invSegs g.segs)
  have h2 : (invSegs g.segs).length = g.segs.length := List.length_map _
  omega

def PAHomeo.lift (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs), simplifySegs_canonical _⟩

theorem PAHomeo.pieces_lift_le (g : PAHomeo) : g.lift.pieces ≤ g.pieces + 1 := by
  unfold PAHomeo.pieces PAHomeo.lift; dsimp only
  have h1 := simplifySegs_length_le (⟨DyadPos.one, 0⟩ :: g.segs)
  simp only [List.length_cons] at h1; omega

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

theorem compAuxFuel_length_le (fuel : Nat) :
    ∀ hs gs : List Seg, (compAuxFuel fuel hs gs).length ≤ hs.length + gs.length := by
  induction fuel with
  | zero => intro hs gs; simp [compAuxFuel]
  | succ fuel ih =>
    intro hs gs
    cases hs with
    | nil => simp [compAuxFuel]
    | cons h hs =>
      cases gs with
      | nil => simp [compAuxFuel]
      | cons g gs =>
        unfold compAuxFuel; dsimp only
        cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt => have := ih hs (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs); simp at this ⊢; omega
        | eq => have := ih hs gs; simp; omega
        | gt => have := ih (⟨h.dx.sub (g.dx.scale (-h.logSlope)), h.logSlope⟩ :: hs) gs; simp at this ⊢; omega

def PAHomeo.comp (h g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (compAux h.segs g.segs), simplifySegs_canonical _⟩

theorem PAHomeo.pieces_comp_rcm_zero (h g : PAHomeo) :
    (PAHomeo.comp h g).pieces + 1 ≤ h.pieces + g.pieces := by
  unfold PAHomeo.pieces PAHomeo.comp compAux; dsimp only
  have h1 := simplifySegs_length_le (compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs)
  have h2 := compAuxFuel_length_le (h.segs.length + g.segs.length) h.segs g.segs
  omega

def PAHomeo.xBridge (w : PAHomeo) : PAHomeo :=
  PAHomeo.comp (PAHomeo.lift w) PAHomeo.xGen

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

theorem headSlope_compAuxFuel (fuel : Nat) (hs gs : List Seg) (hfl : hs.length + gs.length ≤ fuel) :
    headSlope (compAuxFuel fuel hs gs) = headSlope hs + headSlope gs := by
  cases hs with
  | nil => cases fuel <;> simp [compAuxFuel, headSlope]
  | cons h hs' =>
    cases gs with
    | nil => cases fuel with | zero => simp at hfl | succ _ => simp [compAuxFuel, headSlope]
    | cons g gs' =>
      cases fuel with
      | zero => simp at hfl
      | succ _ => unfold compAuxFuel; dsimp only; cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx <;> rfl

theorem PAHomeo.ab0_comp (h g : PAHomeo) : (PAHomeo.comp h g).ab.1 = h.ab.1 + g.ab.1 := by
  change headSlope (simplifySegs (compAux h.segs g.segs)) = headSlope h.segs + headSlope g.segs
  rw [headSlope_simplifySegs]
  exact headSlope_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs (Nat.le_refl _)

theorem PAHomeo.ab0_inv (g : PAHomeo) : g.inv.ab.1 = -g.ab.1 := by
  change headSlope (simplifySegs (invSegs g.segs)) = -headSlope g.segs
  rw [headSlope_simplifySegs]; cases g.segs <;> rfl

theorem PAHomeo.ab0_lift (g : PAHomeo) : g.lift.ab.1 = 0 := by
  change headSlope (simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs)) = 0
  rw [headSlope_simplifySegs]; rfl

theorem theorem_lift_ff_pieces_eq (g : PAHomeo) (h0 : g.ab.1 = 0) : g.lift.pieces = g.pieces := by
  unfold PAHomeo.lift PAHomeo.pieces simplifySegs; dsimp only
  cases hs : g.segs with
  | nil => simp [mergeAdj, mergeAdjAux, dropTrailZero]
  | cons s rest =>
    have hs0 : s.logSlope = 0 := by unfold PAHomeo.ab at h0; rw [hs] at h0; exact h0
    have hcanon : CanonicalSegs (s :: rest) := hs ▸ g.canonical
    have hrest_ne : rest ≠ [] := by
      intro hem; subst hem; unfold CanonicalSegs slopesOf AdjacentDistinct at hcanon; simp [hs0] at hcanon
    cases hrest : rest with
    | nil => exact absurd hrest hrest_ne
    | cons b bs =>
      subst hrest
      have hne_sb : (0 : Int) ≠ b.logSlope := by
        unfold CanonicalSegs slopesOf AdjacentDistinct at hcanon
        simp only [List.map_cons, List.cons_append] at hcanon; rw [hs0] at hcanon; exact hcanon.1
      have hcan_new : CanonicalSegs (⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs) := by
        unfold CanonicalSegs slopesOf at hcanon ⊢
        simp only [List.map_cons, List.cons_append] at hcanon ⊢; exact ⟨hne_sb, hcanon.2⟩
      have hstep : dropTrailZero (mergeAdj (⟨DyadPos.one, 0⟩ :: s :: b :: bs)) =
                   simplifySegs (⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs) := by
        change dropTrailZero (mergeAdjAux ⟨DyadPos.one, 0⟩ (s :: b :: bs)) =
               dropTrailZero (mergeAdjAux ⟨DyadPos.one.add s.dx, 0⟩ (b :: bs))
        conv => lhs; unfold mergeAdjAux
        rw [if_pos hs0.symm]
      rw [hstep, simplifySegs_of_canonical _ hcan_new]; simp

theorem foldl_add_shift (l : List Seg) (acc : DyadInt) :
    (l.foldl (fun a s => a.add (segDelta s)) acc).eqv (acc.add (segsDelta l)) := by
  induction l generalizing acc with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv acc)
  | cons s rest ih =>
    simp only [segsDelta, List.foldl_cons]
    have h1 := ih (acc.add (segDelta s))
    have h2 := ih (DyadInt.zero.add (segDelta s))
    have h3 : (DyadInt.zero.add (segDelta s)).eqv (segDelta s) := DyadInt.add_zero_left_eqv _
    have h4 := DyadInt.add_congr (DyadInt.eqv_refl acc) (DyadInt.add_congr h3 (DyadInt.eqv_refl (segsDelta rest)))
    exact DyadInt.eqv_trans h1
      (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
        (DyadInt.eqv_trans (DyadInt.eqv_symm h4)
          (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm h2))))

theorem segsDelta_cons (s : Seg) (rest : List Seg) :
    (segsDelta (s :: rest)).eqv ((segDelta s).add (segsDelta rest)) := by
  unfold segsDelta; simp only [List.foldl_cons]
  exact DyadInt.eqv_trans (foldl_add_shift rest _)
    (DyadInt.add_congr (DyadInt.add_zero_left_eqv _) (DyadInt.eqv_refl _))

theorem segsDelta_append (l1 l2 : List Seg) :
    (segsDelta (l1 ++ l2)).eqv ((segsDelta l1).add (segsDelta l2)) := by
  induction l1 with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
  | cons s rest ih =>
    simp only [List.cons_append]
    exact DyadInt.eqv_trans (segsDelta_cons s (rest ++ l2))
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) ih)
        (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv _ _ _))
          (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons s rest)) (DyadInt.eqv_refl _))))

theorem segDelta_zero_slope (dx : DyadPos) : (segDelta ⟨dx, 0⟩).eqv DyadInt.zero := by
  unfold segDelta DyadPos.scale; simp; exact DyadInt.add_neg_eqv _

theorem segDelta_add_same_slope (dx1 dx2 : DyadPos) (s : Int) :
    (segDelta ⟨dx1.add dx2, s⟩).eqv ((segDelta ⟨dx1, s⟩).add (segDelta ⟨dx2, s⟩)) := by
  unfold segDelta
  have hadd := DyadPos.add_eqv dx1 dx2
  have hsc : (DyadInt.ofDyadPos ((dx1.add dx2).scale s)).eqv
             ((DyadInt.ofDyadPos (dx1.scale s)).add (DyadInt.ofDyadPos (dx2.scale s))) := by
    have h1 : DyadInt.ofDyadPos ((dx1.add dx2).scale s) = (DyadInt.ofDyadPos (dx1.add dx2)).scale s := rfl
    rw [h1]; exact DyadInt.eqv_trans (DyadInt.scale_congr s hadd) (DyadInt.scale_add_eqv _ _ s)
  have hneg : (DyadInt.ofDyadPos (dx1.add dx2)).neg.eqv
              ((DyadInt.ofDyadPos dx1).neg.add (DyadInt.ofDyadPos dx2).neg) :=
    DyadInt.eqv_trans (DyadInt.neg_congr hadd) (DyadInt.neg_add_eqv _ _)
  refine DyadInt.eqv_trans (DyadInt.add_congr hsc hneg) ?_
  let a := DyadInt.ofDyadPos (dx1.scale s); let b := DyadInt.ofDyadPos (dx2.scale s)
  let c := (DyadInt.ofDyadPos dx1).neg; let d := (DyadInt.ofDyadPos dx2).neg
  exact DyadInt.eqv_trans (DyadInt.add_assoc_eqv a b (c.add d))
    (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b c d)))
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv b c) (DyadInt.eqv_refl d)))
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv c b d))
          (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a c (b.add d))))))

theorem segsDelta_mergeAdjAux (cur : Seg) (rest : List Seg) :
    (segsDelta (mergeAdjAux cur rest)).eqv (segsDelta (cur :: rest)) := by
  induction rest generalizing cur with
  | nil => exact DyadInt.eqv_refl _
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]
      have hsame : (segDelta ⟨cur.dx.add y.dx, cur.logSlope⟩).eqv ((segDelta cur).add (segDelta y)) := by
        cases cur; cases y; dsimp only at h; subst h; exact segDelta_add_same_slope _ _ _
      exact DyadInt.eqv_trans (ih _)
        (DyadInt.eqv_trans (segsDelta_cons _ ys)
          (DyadInt.eqv_trans (DyadInt.add_congr hsame (DyadInt.eqv_refl _))
            (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
              (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (segsDelta_cons y ys)))
                (DyadInt.eqv_symm (segsDelta_cons cur (y :: ys)))))))
    · rw [if_neg h]
      exact DyadInt.eqv_trans (segsDelta_cons cur _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (ih y))
          (DyadInt.eqv_symm (segsDelta_cons cur (y :: ys))))

theorem segsDelta_mergeAdj (l : List Seg) : (segsDelta (mergeAdj l)).eqv (segsDelta l) := by
  cases l with | nil => exact DyadInt.eqv_refl _ | cons x xs => exact segsDelta_mergeAdjAux x xs

theorem segsDelta_dropTrailZero (l : List Seg) : (segsDelta (dropTrailZero l)).eqv (segsDelta l) := by
  induction l with
  | nil => exact DyadInt.eqv_refl _
  | cons x xs ih =>
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih; by_cases h0 : x.logSlope = 0
      · simp only [h0, ↓reduceIte]
        have hx0 : (segDelta x).eqv DyadInt.zero := by cases x; dsimp only at h0; subst h0; exact segDelta_zero_slope _
        exact DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_zero_left_eqv DyadInt.zero))
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_symm hx0) ih) (DyadInt.eqv_symm (segsDelta_cons x xs)))
      · simp only [h0, ↓reduceIte]
        exact DyadInt.eqv_trans (segsDelta_cons x [])
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) ih) (DyadInt.eqv_symm (segsDelta_cons x xs)))
    | cons y ys =>
      rw [hd] at ih
      exact DyadInt.eqv_trans (segsDelta_cons x (y :: ys))
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) ih) (DyadInt.eqv_symm (segsDelta_cons x xs)))

theorem segsDelta_simplifySegs (l : List Seg) : (segsDelta (simplifySegs l)).eqv (segsDelta l) :=
  DyadInt.eqv_trans (segsDelta_dropTrailZero _) (segsDelta_mergeAdj l)

theorem segsDelta_invSegs (l : List Seg) : (segsDelta (invSegs l)).eqv (segsDelta l).neg := by
  induction l with
  | nil => exact DyadInt.eqv_refl _
  | cons s rest ih =>
    simp only [invSegs, List.map_cons]
    have hseg : (segDelta ⟨s.dx.scale s.logSlope, -s.logSlope⟩).eqv (segDelta s).neg := by
      unfold segDelta DyadPos.scale
      have h0 : s.dx.exp + s.logSlope + -s.logSlope = s.dx.exp := by omega
      rw [h0]
      exact DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _)
          (by unfold DyadInt.neg; simp only [Int.neg_neg]; exact DyadInt.eqv_refl _))
          (DyadInt.eqv_symm (DyadInt.neg_add_eqv _ _)))
    exact DyadInt.eqv_trans (segsDelta_cons _ _)
      (DyadInt.eqv_trans (DyadInt.add_congr hseg ih)
        (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.neg_add_eqv _ _))
          (DyadInt.neg_congr (DyadInt.eqv_symm (segsDelta_cons s rest)))))

theorem segsDelta_compAuxFuel (fuel : Nat) :
    ∀ hs gs : List Seg, (segsDelta (compAuxFuel fuel hs gs)).eqv ((segsDelta hs).add (segsDelta gs)) := by
  have hrearr4 : ∀ (a b c d : DyadInt), ((a.add b).add (c.add d)).eqv ((a.add c).add (b.add d)) := fun a b c d =>
    DyadInt.eqv_trans (DyadInt.add_assoc_eqv a b (c.add d))
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b c d)))
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv b c) (DyadInt.eqv_refl d)))
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv c b d))
            (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a c (b.add d))))))
  have hrearr4r : ∀ (a b c d : DyadInt), (a.add (b.add (c.add d))).eqv ((a.add c).add (b.add d)) := fun a b c d =>
    DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a b (c.add d))) (hrearr4 a b c d)
  have hrearr4l : ∀ (a b c d : DyadInt), (a.add ((c.add b).add d)).eqv ((a.add c).add (b.add d)) := fun a b c d =>
    DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv c b) (DyadInt.eqv_refl d)))
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv b c d)) (hrearr4r a b c d))
  have hcancel_mid : ∀ (x y z : DyadInt), ((x.add y.neg).add (z.add x.neg)).eqv (z.add y.neg) := fun x y z =>
    DyadInt.eqv_trans (hrearr4 x y.neg z x.neg)
      (DyadInt.eqv_trans (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv x z) (DyadInt.eqv_refl _)) (hrearr4 z x y.neg x.neg))
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv x)) (DyadInt.add_zero_right_eqv _)))
  induction fuel with
  | zero => intro hs gs; simp only [compAuxFuel]; exact segsDelta_append hs gs
  | succ fuel ih =>
    intro hs gs
    cases hs with
    | nil => simp only [compAuxFuel]; exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
    | cons h hs' =>
      cases gs with
      | nil => simp only [compAuxFuel]; exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv _)
      | cons g gs' =>
        unfold compAuxFuel; dsimp only
        have hscale_add : ∀ (d : DyadPos) (s1 s2 : Int), (d.scale s1).scale s2 = d.scale (s1 + s2) := by
          intro d s1 s2; unfold DyadPos.scale; simp [Int.add_assoc]
        cases hcmp : DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          have hrec := ih hs' (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs')
          have hsub := DyadPos.cmp_lt_sub_eqv hcmp
          have hsc_sub : (DyadInt.ofDyadPos ((g.dx.sub (h.dx.scale h.logSlope)).scale g.logSlope)).eqv
              ((DyadInt.ofDyadPos (g.dx.scale g.logSlope)).add (DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))).neg) := by
            have h1 : DyadInt.ofDyadPos ((g.dx.sub (h.dx.scale h.logSlope)).scale g.logSlope) =
                      (DyadInt.ofDyadPos (g.dx.sub (h.dx.scale h.logSlope))).scale g.logSlope := rfl
            rw [h1]
            refine DyadInt.eqv_trans (DyadInt.scale_congr g.logSlope hsub)
              (DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ g.logSlope)
                (DyadInt.add_congr (DyadInt.eqv_refl _) ?_))
            change (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg.scale g.logSlope |>.eqv _
            rw [← hscale_add]; exact DyadInt.eqv_refl _
          have hneg_sub : (DyadInt.ofDyadPos (g.dx.sub (h.dx.scale h.logSlope))).neg.eqv
              ((DyadInt.ofDyadPos g.dx).neg.add (DyadInt.ofDyadPos (h.dx.scale h.logSlope))) :=
            DyadInt.eqv_trans (DyadInt.neg_congr hsub) (DyadInt.eqv_trans (DyadInt.neg_add_eqv _ _)
              (DyadInt.add_congr (DyadInt.eqv_refl _) (by unfold DyadInt.neg; simp; exact DyadInt.eqv_refl _)))
          have htele : ((segDelta ⟨h.dx, h.logSlope + g.logSlope⟩).add
                        (segDelta ⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩)).eqv
                       ((segDelta h).add (segDelta g)) := by
            refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_congr hsc_sub hneg_sub)) ?_
            let x := DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))
            let y := DyadInt.ofDyadPos h.dx; let z := DyadInt.ofDyadPos (g.dx.scale g.logSlope)
            let w := DyadInt.ofDyadPos g.dx; let u := DyadInt.ofDyadPos (h.dx.scale h.logSlope)
            change ((x.add y.neg).add ((z.add x.neg).add (w.neg.add u))).eqv ((u.add y.neg).add (z.add w.neg))
            exact DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv _ _ _))
              (DyadInt.eqv_trans (DyadInt.add_congr (hcancel_mid x y z) (DyadInt.add_comm_eqv w.neg u))
                (DyadInt.eqv_trans (hrearr4 z y.neg u w.neg)
                  (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv z u) (DyadInt.eqv_refl _)) (hrearr4 u z y.neg w.neg))))
          exact DyadInt.eqv_trans (segsDelta_cons _ _)
            (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans hrec (DyadInt.add_congr (DyadInt.eqv_refl _) (segsDelta_cons _ gs'))))
              (DyadInt.eqv_trans (hrearr4r _ _ _ _)
                (DyadInt.eqv_trans (DyadInt.add_congr htele (DyadInt.eqv_refl _))
                  (DyadInt.eqv_trans (hrearr4 _ _ _ _)
                    (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs')))))))
        | eq =>
          have hrec := ih hs' gs'
          have heq_dy := DyadPos.cmp_eq_eqv hcmp
          have hsc_eq : (DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))).eqv
                        (DyadInt.ofDyadPos (g.dx.scale g.logSlope)) := by
            rw [← hscale_add]; exact DyadInt.scale_congr g.logSlope heq_dy
          have htele : (segDelta ⟨h.dx, h.logSlope + g.logSlope⟩).eqv ((segDelta h).add (segDelta g)) :=
            DyadInt.eqv_trans (DyadInt.add_congr hsc_eq (DyadInt.eqv_refl _))
              (DyadInt.eqv_trans (DyadInt.eqv_symm (hcancel_mid _ _ _))
                (DyadInt.eqv_symm (DyadInt.add_congr (DyadInt.add_congr heq_dy (DyadInt.eqv_refl _)) (DyadInt.eqv_refl _))))
          exact DyadInt.eqv_trans (segsDelta_cons _ _)
            (DyadInt.eqv_trans (DyadInt.add_congr htele hrec)
              (DyadInt.eqv_trans (hrearr4 _ _ _ _)
                (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs')))))
        | gt =>
          let dxUsed := g.dx.scale (-h.logSlope)
          have hrec := ih (⟨h.dx.sub dxUsed, h.logSlope⟩ :: hs') gs'
          have hgt_dx : h.dx.cmp dxUsed = Ordering.gt := by
            unfold DyadPos.cmp at hcmp ⊢
            change (if (h.dx.scale h.logSlope).exp ≥ g.dx.exp then _ else _) = Ordering.gt at hcmp
            dsimp only [dxUsed, DyadPos.scale, DyadPos.mant] at hcmp ⊢
            have he1 : h.dx.exp + h.logSlope - g.dx.exp = h.dx.exp - (g.dx.exp + -h.logSlope) := by omega
            have he2 : g.dx.exp - (h.dx.exp + h.logSlope) = g.dx.exp + -h.logSlope - h.dx.exp := by omega
            by_cases hc : h.dx.exp ≥ g.dx.exp + -h.logSlope
            · have hc' : h.dx.exp + h.logSlope ≥ g.dx.exp := by omega
              simp only [hc', ↓reduceIte] at hcmp; simp only [hc, ↓reduceIte]; rwa [he1] at hcmp
            · have hc' : ¬ (h.dx.exp + h.logSlope ≥ g.dx.exp) := by omega
              simp only [hc', ↓reduceIte] at hcmp; simp only [hc, ↓reduceIte]; rwa [he2] at hcmp
          have hsub := DyadPos.cmp_gt_sub_eqv hgt_dx
          have hdx_sc : dxUsed.scale (h.logSlope + g.logSlope) = g.dx.scale g.logSlope := by
            dsimp only [dxUsed]; rw [hscale_add]; unfold DyadPos.scale
            have : -h.logSlope + (h.logSlope + g.logSlope) = g.logSlope := by omega
            rw [this]
          have hdx_h : dxUsed.scale h.logSlope = g.dx := by
            dsimp only [dxUsed]; rw [hscale_add]; unfold DyadPos.scale
            have : -h.logSlope + h.logSlope = 0 := by omega
            rw [this]; cases g.dx; simp
          have hsc_sub : (DyadInt.ofDyadPos ((h.dx.sub dxUsed).scale h.logSlope)).eqv
              ((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg) := by
            have h1 : DyadInt.ofDyadPos ((h.dx.sub dxUsed).scale h.logSlope) =
                      (DyadInt.ofDyadPos (h.dx.sub dxUsed)).scale h.logSlope := rfl
            rw [h1]
            refine DyadInt.eqv_trans (DyadInt.scale_congr h.logSlope hsub)
              (DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ h.logSlope) (DyadInt.add_congr (DyadInt.eqv_refl _) ?_))
            have : (DyadInt.ofDyadPos dxUsed).neg.scale h.logSlope = (DyadInt.ofDyadPos (dxUsed.scale h.logSlope)).neg := rfl
            rw [this, hdx_h]; exact DyadInt.eqv_refl _
          have hneg_sub : (DyadInt.ofDyadPos (h.dx.sub dxUsed)).neg.eqv
              ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed)) :=
            DyadInt.eqv_trans (DyadInt.neg_congr hsub) (DyadInt.eqv_trans (DyadInt.neg_add_eqv _ _)
              (DyadInt.add_congr (DyadInt.eqv_refl _) (by unfold DyadInt.neg; simp; exact DyadInt.eqv_refl _)))
          have htele : ((segDelta ⟨dxUsed, h.logSlope + g.logSlope⟩).add
                        (segDelta ⟨h.dx.sub dxUsed, h.logSlope⟩)).eqv
                       ((segDelta h).add (segDelta g)) := by
            refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_congr hsc_sub hneg_sub)) ?_
            unfold segDelta; rw [hdx_sc]
            let z := DyadInt.ofDyadPos (g.dx.scale g.logSlope); let x := DyadInt.ofDyadPos dxUsed
            let u := DyadInt.ofDyadPos (h.dx.scale h.logSlope); let w := DyadInt.ofDyadPos g.dx
            let y := DyadInt.ofDyadPos h.dx
            change ((z.add x.neg).add ((u.add w.neg).add (y.neg.add x))).eqv ((u.add y.neg).add (z.add w.neg))
            have p3 : ((z.add x.neg).add (y.neg.add x)).eqv (z.add y.neg) :=
              DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_comm_eqv y.neg x))
                (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (hcancel_mid x y z))
            exact DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_comm_eqv _ _))
              (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv _ _ _))
                (DyadInt.eqv_trans (DyadInt.add_congr p3 (DyadInt.eqv_refl _))
                  (DyadInt.eqv_trans (hrearr4 z y.neg u w.neg)
                    (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv z u) (DyadInt.eqv_refl _)) (hrearr4 u z y.neg w.neg)))))
          exact DyadInt.eqv_trans (segsDelta_cons _ _)
            (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans hrec (DyadInt.add_congr (segsDelta_cons _ hs') (DyadInt.eqv_refl _))))
              (DyadInt.eqv_trans (hrearr4l _ _ _ _)
                (DyadInt.eqv_trans (DyadInt.add_congr htele (DyadInt.eqv_refl _))
                  (DyadInt.eqv_trans (hrearr4 _ _ _ _)
                    (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs')))))))

def HasIntDelta (g : PAHomeo) : Prop :=
  ∃ z : Int, (segsDelta g.segs).eqv (DyadInt.ofInt z)

theorem HasIntDelta.eqv_ab2 {g : PAHomeo} (h : HasIntDelta g) :
    (segsDelta g.segs).eqv (DyadInt.ofInt g.ab.2) := by
  rcases h with ⟨z, hz⟩
  have hfl : g.ab.2 = z := DyadInt.eqv_ofInt_toFloorInt hz
  rw [hfl]; exact hz

theorem hasIntDelta_id   : HasIntDelta PAHomeo.id   := ⟨0, DyadInt.eqv_refl _⟩
theorem hasIntDelta_xGen : HasIntDelta PAHomeo.xGen := ⟨-1, by unfold DyadInt.eqv; decide⟩
theorem hasIntDelta_xInv : HasIntDelta PAHomeo.xInv := ⟨1, by unfold DyadInt.eqv; decide⟩

theorem hasIntDelta_inv {g : PAHomeo} (hg : HasIntDelta g) :
    HasIntDelta g.inv ∧ g.inv.ab = abNeg g.ab := by
  have hi : (segsDelta g.inv.segs).eqv (DyadInt.ofInt (-g.ab.2)) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_invSegs g.segs)
        (DyadInt.eqv_trans (DyadInt.neg_congr hg.eqv_ab2) (DyadInt.ofInt_neg_eqv g.ab.2)))
  exact ⟨⟨-g.ab.2, hi⟩, Prod.ext (PAHomeo.ab0_inv g) (DyadInt.eqv_ofInt_toFloorInt hi)⟩

theorem hasIntDelta_lift {g : PAHomeo} (hg : HasIntDelta g) :
    HasIntDelta g.lift ∧ g.lift.ab = (0, g.ab.2) := by
  have hl : (segsDelta g.lift.segs).eqv (DyadInt.ofInt g.ab.2) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_cons ⟨DyadPos.one, 0⟩ g.segs)
        (DyadInt.eqv_trans (DyadInt.add_congr (segDelta_zero_slope DyadPos.one) hg.eqv_ab2)
          (DyadInt.add_zero_left_eqv _)))
  exact ⟨⟨g.ab.2, hl⟩, Prod.ext (PAHomeo.ab0_lift g) (DyadInt.eqv_ofInt_toFloorInt hl)⟩

theorem hasIntDelta_comp {h g : PAHomeo} (hh : HasIntDelta h) (hg : HasIntDelta g) :
    HasIntDelta (PAHomeo.comp h g) ∧ (PAHomeo.comp h g).ab = abAdd h.ab g.ab := by
  have hc : (segsDelta (PAHomeo.comp h g).segs).eqv (DyadInt.ofInt (h.ab.2 + g.ab.2)) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_compAuxFuel _ h.segs g.segs)
        (DyadInt.eqv_trans (DyadInt.add_congr hh.eqv_ab2 hg.eqv_ab2) (DyadInt.ofInt_add_eqv h.ab.2 g.ab.2)))
  exact ⟨⟨h.ab.2 + g.ab.2, hc⟩, Prod.ext (PAHomeo.ab0_comp h g) (DyadInt.eqv_ofInt_toFloorInt hc)⟩

def optDyadInt : Option DyadPos → DyadInt
  | none => DyadInt.zero
  | some y => DyadInt.ofDyadPos y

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


/-! ============================================================================
    PART 1 (PILLAR 1A — `[证伪]` + `[机证]`):
    NON-PERIODIC BINARY-RULER CANTOR `[F, F]` FAMILY `rulerFF k` EXPONENTIALLY
    REFUTES FLAT PERIODIC-BLOCK `SegBlock` (`HasPSlpBound`)!
    ============================================================================ -/

/-- Flat periodic-block `SegBlock` from Sprint 48B / 49B (TREE with NO shared non-terminals!). -/
inductive SegBlock where
  | empty
  | single       (s : Seg)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (len : Nat)
  | affineRepeat (blk : SegBlock) (a : Int) (b : Int) (reps : Nat)
  | concat       (l r : SegBlock)
  deriving DecidableEq, Repr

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

theorem invSegs_shiftSegs (da db : Int) (l : List Seg) :
    invSegs (shiftSegs da db l) = shiftSegs (da + db) (-db) (invSegs l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, invSegs, List.map_cons] at ih ⊢
    rw [ih]; congr 1; unfold DyadPos.scale; dsimp only; congr 1
    · congr 1; omega
    · omega

def expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => ⟨dx0.scale ((j : Int) * a), s0 + (j : Int) * b⟩ :: expandGeomRunAux dx0 a s0 b (j + 1) n

def expandAffineRepeatAux (base : List Seg) (a b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) n

def SegBlock.expand : SegBlock → List Seg
  | .empty => []
  | .single s => [s]
  | .geomRun dx0 a s0 b len => expandGeomRunAux dx0 a s0 b 0 len
  | .affineRepeat blk a b reps => expandAffineRepeatAux blk.expand a b 0 reps
  | .concat l r => l.expand ++ r.expand

def SegBlock.size : SegBlock → Nat
  | .empty => 0
  | .single _ => 1
  | .geomRun _ _ _ _ _ => 1
  | .affineRepeat blk _ _ _ => blk.size + 1
  | .concat l r => l.size + r.size

def SegBlock.toPA (B : SegBlock) : PAHomeo :=
  ⟨simplifySegs B.expand, simplifySegs_canonical _⟩

def HasPSlpBound (g : PAHomeo) (k : Nat) : Prop :=
  ∃ B : SegBlock, B.toPA = g ∧ B.size + 1 ≤ k

/-! ### 1A. Binary-Ruler Cantor `[F, F]` Family `rulerFF k` (`[机证]`) -/

/-- Exact 3-segment zero-delta `[F, F]` bump of peak slope `m ≥ 1`:
    `[(1/4, 0), (2^{-m}, +m), (1, -m)]` (exact `segsDelta = 0`, canonical slopes `[0, m, -m]`). -/
def rulerBump (m : Nat) : List Seg :=
  [⟨⟨0, -2⟩, 0⟩, ⟨⟨0, -(m : Int)⟩, (m : Int)⟩, ⟨DyadPos.one, -(m : Int)⟩]

theorem segsDelta_rulerBump (m : Nat) : (segsDelta (rulerBump m)).eqv DyadInt.zero := by
  have h1 : (segDelta ⟨⟨0, -2⟩, 0⟩).eqv DyadInt.zero := segDelta_zero_slope _
  have h23 : ((segDelta ⟨⟨0, -(m : Int)⟩, (m : Int)⟩).add (segDelta ⟨DyadPos.one, -(m : Int)⟩)).eqv DyadInt.zero := by
    unfold segDelta DyadPos.scale DyadPos.one
    have hm1 : -(m : Int) + (m : Int) = 0 := by omega
    have hm2 : (0 : Int) + -(m : Int) = -(m : Int) := by omega
    rw [hm1, hm2]
    let a : DyadInt := DyadInt.ofDyadPos ⟨0, 0⟩
    let b : DyadInt := DyadInt.ofDyadPos ⟨0, -(m : Int)⟩
    change ((a.add b.neg).add (b.add a.neg)).eqv DyadInt.zero
    have p1 := DyadInt.add_assoc_eqv a b.neg (b.add a.neg)
    have p2 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b.neg b a.neg))
    have p3 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.eqv_trans (DyadInt.add_comm_eqv b.neg b) (DyadInt.add_neg_eqv b)) (DyadInt.eqv_refl a.neg))
    have p4 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_zero_left_eqv a.neg)
    exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p3 (DyadInt.eqv_trans p4 (DyadInt.add_neg_eqv a))))
  unfold rulerBump
  refine DyadInt.eqv_trans (segsDelta_cons _ _)
    (DyadInt.eqv_trans (DyadInt.add_congr h1 (DyadInt.eqv_trans (segsDelta_cons _ _)
      (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans (segsDelta_cons _ _) (DyadInt.add_zero_right_eqv _)))))
      (DyadInt.eqv_trans (DyadInt.add_zero_left_eqv _) h23))

/-- Exact binary-ruler Cantor integer word: `R_0 = []`, `R_{k+1} = R_k ++ [k+1] ++ R_k`. -/
def rulerSeq : Nat → List Nat
  | 0 => []
  | k + 1 => rulerSeq k ++ [k + 1] ++ rulerSeq k

theorem rulerSeq_length (k : Nat) : (rulerSeq k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rulerSeq; rw [List.length_append, List.length_append, ih]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]; simp; omega

theorem rulerSeq_bounds (k : Nat) : ∀ x ∈ rulerSeq k, 1 ≤ x ∧ x ≤ k := by
  induction k with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx; unfold rulerSeq at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | rfl) | h2
    · have := ih x h1; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · have := ih x h2; exact ⟨by omega, by omega⟩

/-- **`[机证]` Exact Square-Freeness of Binary-Ruler Cantor Word `rulerSeq k` (5-line induction!)**:
    NO non-empty contiguous square `u ++ u` can EVER occur inside `rulerSeq k`! -/
theorem theorem_rulerSeq_square_free (k : Nat) :
    ∀ (p u s : List Nat), rulerSeq k = p ++ u ++ u ++ s → u = [] := by
  induction k with
  | zero =>
    intro p u s h; unfold rulerSeq at h
    cases u with | nil => rfl | cons _ _ => simp at h
  | succ k ih =>
    intro p u s h
    by_cases hu : u = []
    · exact hu
    · exfalso
      have hlen_u : 1 ≤ u.length := by cases u with | nil => exact absurd rfl hu | cons _ _ => simp
      unfold rulerSeq at h
      have hmid_idx : (rulerSeq k ++ [k + 1] ++ rulerSeq k)[(rulerSeq k).length]? = some (k + 1) := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hnot_in : ∀ x ∈ rulerSeq k, x ≠ k + 1 := fun x hx => by
        have := rulerSeq_bounds k x hx; omega
      by_cases hL : p.length + u.length + u.length ≤ (rulerSeq k).length
      · -- `u ++ u` lies completely inside the left `rulerSeq k`!
        have htake := congrArg (List.take (rulerSeq k).length) h
        rw [List.append_assoc (rulerSeq k), List.take_left] at htake
        have hlen_puu : (p ++ u ++ u).length ≤ (rulerSeq k).length := by simp; omega
        have htake_r : List.take (rulerSeq k).length ((p ++ u ++ u) ++ s) =
            (p ++ u ++ u) ++ List.take ((rulerSeq k).length - (p ++ u ++ u).length) s := by
          rw [List.take_append, List.take_of_length_le hlen_puu]
        rw [htake_r] at htake
        exact hu (ih p u _ htake)
      · by_cases hR : (rulerSeq k).length + 1 ≤ p.length
        · -- `u ++ u` lies completely inside the right `rulerSeq k`!
          have hdrop := congrArg (List.drop ((rulerSeq k).length + 1)) h
          have hdrop_l : List.drop ((rulerSeq k).length + 1) (rulerSeq k ++ [k + 1] ++ rulerSeq k) = rulerSeq k := by
            have hl : (rulerSeq k ++ [k + 1]).length = (rulerSeq k).length + 1 := by simp
            rw [← hl, List.drop_left]
          have hdrop_r : List.drop ((rulerSeq k).length + 1) (p ++ u ++ u ++ s) =
              List.drop ((rulerSeq k).length + 1) p ++ u ++ u ++ s := by
            rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length hR]
            simp [List.append_assoc]
          rw [hdrop_l, hdrop_r] at hdrop
          exact hu (ih _ u s hdrop)
        · -- `u ++ u` straddles the unique middle `k + 1`! Hence `k + 1 ∈ u`, so `k + 1` occurs TWICE!
          have hidx_in : p.length ≤ (rulerSeq k).length ∧ (rulerSeq k).length < p.length + u.length + u.length := by omega
          have hget := congrArg (fun l => l[(rulerSeq k).length]?) h
          dsimp only at hget
          rw [hmid_idx] at hget
          have hmem_uu : k + 1 ∈ u ++ u := by
            have h1 : (p ++ (u ++ u) ++ s)[(rulerSeq k).length]? = (u ++ u)[(rulerSeq k).length - p.length]? := by
              rw [List.append_assoc, List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by simp; omega)]
            rw [List.append_assoc p u u] at hget
            rw [h1] at hget
            exact List.mem_of_getElem? hget.symm
          have hmem_u : k + 1 ∈ u := by
            simp only [List.mem_append, or_self] at hmem_uu; exact hmem_uu
          -- Decompose `u = u1 ++ (k + 1) :: u2` -> two distinct indices in `rulerSeq (k+1)` equal `k+1`!
          rcases List.append_of_mem hmem_u with ⟨u1, u2, rfl⟩
          let idx1 := p.length + u1.length
          let idx2 := p.length + (u1 ++ (k + 1) :: u2).length + u1.length
          have hne_idx : idx1 ≠ idx2 := by simp [idx1, idx2]
          have hget1 : (rulerSeq k ++ [k + 1] ++ rulerSeq k)[idx1]? = some (k + 1) := by
            rw [h]
            have : p ++ (u1 ++ (k + 1) :: u2) ++ (u1 ++ (k + 1) :: u2) ++ s =
                   (p ++ u1) ++ (k + 1) :: (u2 ++ u1 ++ (k + 1) :: u2 ++ s) := by simp [List.append_assoc]
            rw [this, List.getElem?_append_right (by simp [idx1])]
            simp [idx1]
          have hget2 : (rulerSeq k ++ [k + 1] ++ rulerSeq k)[idx2]? = some (k + 1) := by
            rw [h]
            have : p ++ (u1 ++ (k + 1) :: u2) ++ (u1 ++ (k + 1) :: u2) ++ s =
                   (p ++ (u1 ++ (k + 1) :: u2) ++ u1) ++ (k + 1) :: (u2 ++ s) := by simp [List.append_assoc]
            have hle2 : (p ++ (u1 ++ (k + 1) :: u2) ++ u1).length ≤ idx2 := by simp [idx2]; omega
            have hsub2 : idx2 - (p ++ (u1 ++ (k + 1) :: u2) ++ u1).length = 0 := by simp [idx2]; omega
            rw [this, List.getElem?_append_right hle2, hsub2]; rfl
          -- Both `idx1` and `idx2` must equal `(rulerSeq k).length` because `k + 1 ∉ rulerSeq k`!
          have heq_mid : ∀ idx, (rulerSeq k ++ [k + 1] ++ rulerSeq k)[idx]? = some (k + 1) →
              idx = (rulerSeq k).length := by
            intro idx hgi
            by_cases hlt : idx < (rulerSeq k).length
            · rw [List.append_assoc, List.getElem?_append_left hlt] at hgi
              exact absurd rfl (hnot_in (k + 1) (List.mem_of_getElem? hgi))
            · by_cases hgt : (rulerSeq k).length < idx
              · rw [List.getElem?_append_right (by simp; omega)] at hgi
                exact absurd rfl (hnot_in (k + 1) (List.mem_of_getElem? hgi))
              · omega
          exact hne_idx ((heq_mid idx1 hget1).trans (heq_mid idx2 hget2).symm)

theorem theorem_rulerSeq_adj_ne (k : Nat) (p s : List Nat) (a b : Nat)
    (h : rulerSeq k = p ++ [a, b] ++ s) : a ≠ b := by
  intro hab; subst hab
  have hsq : rulerSeq k = p ++ [a] ++ [a] ++ s := by simpa [List.append_assoc] using h
  have := theorem_rulerSeq_square_free k p [a] s hsq
  cases this

def expandRulerBumps : List Nat → List Seg
  | [] => []
  | m :: ms => rulerBump m ++ expandRulerBumps ms

theorem expandRulerBumps_append (l1 l2 : List Nat) :
    expandRulerBumps (l1 ++ l2) = expandRulerBumps l1 ++ expandRulerBumps l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => simp [expandRulerBumps, ih, List.append_assoc]

theorem expandRulerBumps_length (l : List Nat) : (expandRulerBumps l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [expandRulerBumps, rulerBump, ih]; omega

theorem expandRulerBumps_canonical (l : List Nat) (hpos : ∀ x ∈ l, 1 ≤ x) :
    CanonicalSegs (expandRulerBumps l) := by
  induction l with
  | nil => simp [expandRulerBumps, CanonicalSegs, slopesOf, AdjacentDistinct]
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x (List.Mem.head xs)
    have hrec := ih (fun y hy => hpos y (List.Mem.tail x hy))
    unfold CanonicalSegs slopesOf expandRulerBumps rulerBump at hrec ⊢
    cases xs with
    | nil =>
      simp only [expandRulerBumps, List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct]
      exact ⟨by omega, by omega, by omega, trivial⟩
    | cons y ys =>
      simp only [expandRulerBumps, rulerBump, List.cons_append, List.nil_append, List.map_cons] at hrec ⊢
      exact ⟨by omega, by omega, by omega, hrec⟩

theorem segsDelta_expandRulerBumps (l : List Nat) : (segsDelta (expandRulerBumps l)).eqv DyadInt.zero := by
  induction l with
  | nil => exact DyadInt.eqv_refl _
  | cons x xs ih =>
    unfold expandRulerBumps
    exact DyadInt.eqv_trans (segsDelta_append _ _)
      (DyadInt.eqv_trans (DyadInt.add_congr (segsDelta_rulerBump x) ih) (DyadInt.add_zero_left_eqv _))

def rulerSegs (k : Nat) : List Seg := expandRulerBumps (rulerSeq k)

theorem rulerSegs_length (k : Nat) : (rulerSegs k).length = 3 * (2 ^ k - 1) := by
  unfold rulerSegs; rw [expandRulerBumps_length, rulerSeq_length]

theorem rulerSegs_canonical (k : Nat) : CanonicalSegs (rulerSegs k) :=
  expandRulerBumps_canonical (rulerSeq k) (fun x hx => (rulerSeq_bounds k x hx).1)

/-- Exact non-periodic binary-ruler Cantor `[F, F]` family `rulerFF k : PAHomeo`! -/
def rulerFF (k : Nat) : PAHomeo := ⟨rulerSegs k, rulerSegs_canonical k⟩

theorem theorem_rulerFF_exact (k : Nat) :
    HasIntDelta (rulerFF k) ∧ (rulerFF k).ab = abZero ∧ (rulerFF k).pieces = 3 * (2 ^ k - 1) + 1 := by
  have hd : (segsDelta (rulerSegs k)).eqv (DyadInt.ofInt 0) := segsDelta_expandRulerBumps (rulerSeq k)
  have hab1 : (rulerFF k).ab.1 = 0 := by
    change headSlope (expandRulerBumps (rulerSeq k)) = 0
    cases rulerSeq k with
    | nil => rfl
    | cons _ _ => rfl
  exact ⟨⟨0, hd⟩, Prod.ext hab1 (DyadInt.eqv_ofInt_toFloorInt hd),
         by unfold PAHomeo.pieces rulerFF; rw [rulerSegs_length]⟩

/-! ### 1B. Slope-Word Combinatorics of `rulerSegs k` & Ironclad Flat `SegBlock` Lower Bound (`[证伪]` + `[机证]`) -/

def rulerSlopes (k : Nat) : List Int := (rulerSegs k).map (·.logSlope)

def expandRulerSlopes : List Nat → List Int
  | [] => []
  | m :: ms => [0, (m : Int), -(m : Int)] ++ expandRulerSlopes ms

theorem rulerSlopes_eq_expand (k : Nat) : rulerSlopes k = expandRulerSlopes (rulerSeq k) := by
  unfold rulerSlopes rulerSegs
  have h : ∀ l : List Nat, (expandRulerBumps l).map (·.logSlope) = expandRulerSlopes l := by
    intro l; induction l with
    | nil => rfl
    | cons m ms ih => simp [expandRulerBumps, rulerBump, expandRulerSlopes, ih]
  exact h (rulerSeq k)

theorem expandRulerSlopes_length (l : List Nat) : (expandRulerSlopes l).length = 3 * l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [expandRulerSlopes, ih]; omega

theorem expandRulerSlopes_getElem? (l : List Nat) (i : Nat) (hi : i < 3 * l.length) :
    ∃ m : Nat, l[i / 3]? = some m ∧
      (expandRulerSlopes l)[i]? =
        some (if i % 3 = 0 then (0 : Int) else if i % 3 = 1 then (m : Int) else -(m : Int)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    unfold expandRulerSlopes
    match i with
    | 0 => exact ⟨x, rfl, rfl⟩
    | 1 => exact ⟨x, rfl, rfl⟩
    | 2 => exact ⟨x, rfl, rfl⟩
    | j + 3 =>
      have hj : j < 3 * xs.length := by simp at hi; omega
      rcases ih j hj with ⟨m, hm, hget⟩
      refine ⟨m, ?_, ?_⟩
      · have hdiv : (j + 3) / 3 = j / 3 + 1 := by omega
        rw [hdiv]; exact hm
      · have hmod : (j + 3) % 3 = j % 3 := by omega
        rw [hmod]; exact hget

theorem rulerSlopes_getElem? (k i : Nat) (hi : i < (rulerSlopes k).length) :
    ∃ m : Nat, (rulerSeq k)[i / 3]? = some m ∧ 1 ≤ m ∧
      (rulerSlopes k)[i]? =
        some (if i % 3 = 0 then (0 : Int) else if i % 3 = 1 then (m : Int) else -(m : Int)) := by
  rw [rulerSlopes_eq_expand] at hi ⊢
  rw [expandRulerSlopes_length] at hi
  rcases expandRulerSlopes_getElem? (rulerSeq k) i hi with ⟨m, hm, hg⟩
  exact ⟨m, hm, (rulerSeq_bounds k m (List.mem_of_getElem? hm)).1, hg⟩

theorem rulerSeq_getElem?_adj_ne (k q : Nat) {m1 m2 : Nat}
    (h1 : (rulerSeq k)[q]? = some m1) (h2 : (rulerSeq k)[q + 1]? = some m2) : m1 ≠ m2 := by
  have hlt1 : q < (rulerSeq k).length := by
    by_cases hc : q < (rulerSeq k).length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  have hlt2 : q + 1 < (rulerSeq k).length := by
    by_cases hc : q + 1 < (rulerSeq k).length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h2; cases h2
  have hsplit : rulerSeq k = List.take q (rulerSeq k) ++ [m1, m2] ++ List.drop (q + 2) (rulerSeq k) := by
    have ht1 := List.take_append_drop q (rulerSeq k)
    have hd1 : List.drop q (rulerSeq k) = m1 :: List.drop (q + 1) (rulerSeq k) := by
      have := List.drop_eq_getElem_cons hlt1
      have hm1 : (rulerSeq k)[q] = m1 := by
        rw [List.getElem?_eq_getElem hlt1] at h1; injection h1
      rw [hm1] at this; exact this
    have hd2 : List.drop (q + 1) (rulerSeq k) = m2 :: List.drop (q + 2) (rulerSeq k) := by
      have := List.drop_eq_getElem_cons hlt2
      have hm2 : (rulerSeq k)[q + 1] = m2 := by
        rw [List.getElem?_eq_getElem hlt2] at h2; injection h2
      rw [hm2] at this; exact this
    conv => lhs; rw [← ht1]
    rw [hd1, hd2]; simp [List.append_assoc]
  exact theorem_rulerSeq_adj_ne k _ _ m1 m2 hsplit

/-- Contiguous sublist predicate `IsFactor u w` (`w = p ++ u ++ s`). -/
def IsFactor {α : Type} (u w : List α) : Prop :=
  ∃ p s : List α, w = p ++ u ++ s

theorem isFactor_trans {α : Type} {a b c : List α} (h1 : IsFactor a b) (h2 : IsFactor b c) :
    IsFactor a c := by
  rcases h1 with ⟨p1, s1, rfl⟩
  rcases h2 with ⟨p2, s2, rfl⟩
  exact ⟨p2 ++ p1, s1 ++ s2, by simp [List.append_assoc]⟩

theorem isFactor_append_left {α : Type} (a b : List α) : IsFactor a (a ++ b) :=
  ⟨[], b, by simp⟩

theorem isFactor_append_right {α : Type} (a b : List α) : IsFactor b (a ++ b) :=
  ⟨a, [], by simp⟩

theorem isFactor_getElem? {α : Type} {u w : List α} (h : IsFactor u w) :
    ∃ off : Nat, off + u.length ≤ w.length ∧ ∀ j < u.length, w[off + j]? = u[j]? := by
  rcases h with ⟨p, s, rfl⟩
  refine ⟨p.length, by simp, fun j hj => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hsub : p.length + j - p.length = j := by omega
  rw [hsub, List.getElem?_append_left hj]

/-- Helper: NO 3 consecutive slopes in `rulerSlopes k` form an arithmetic progression `s1 - s0 = s2 - s1`! -/
theorem rulerSlopes_no_arith3 (k : Nat) (s0 s1 s2 : Int)
    (hfac : IsFactor [s0, s1, s2] (rulerSlopes k)) : s1 - s0 ≠ s2 - s1 := by
  rcases isFactor_getElem? hfac with ⟨off, hle, hget⟩
  simp only [List.length_cons, List.length_nil] at hle hget
  rcases rulerSlopes_getElem? k off (by omega) with ⟨m0, hm0, hpos0, hg0⟩
  rcases rulerSlopes_getElem? k (off + 1) (by omega) with ⟨m1, hm1, hpos1, hg1⟩
  rcases rulerSlopes_getElem? k (off + 2) (by omega) with ⟨m2, hm2, hpos2, hg2⟩
  have e0 := hget 0 (by omega); simp at e0; rw [hg0] at e0; injection e0 with hs0
  have e1 := hget 1 (by omega); simp at e1; rw [hg1] at e1; injection e1 with hs1
  have e2 := hget 2 (by omega); simp at e2; rw [hg2] at e2; injection e2 with hs2
  by_cases r0 : off % 3 = 0
  · have r1 : (off + 1) % 3 = 1 := by omega
    have r2 : (off + 2) % 3 = 2 := by omega
    have d01 : (off + 1) / 3 = off / 3 := by omega
    have d02 : (off + 2) / 3 = off / 3 := by omega
    rw [d01, hm0] at hm1; injection hm1 with h01
    rw [d02, hm0] at hm2; injection hm2 with h02
    simp only [r0, r1, r2, ↓reduceIte] at hs0 hs1 hs2
    omega
  · by_cases r1 : off % 3 = 1
    · have r1' : (off + 1) % 3 = 2 := by omega
      have r2' : (off + 2) % 3 = 0 := by omega
      have d01 : (off + 1) / 3 = off / 3 := by omega
      rw [d01, hm0] at hm1; injection hm1 with h01
      simp only [r1, r1', r2', ↓reduceIte] at hs0 hs1 hs2
      omega
    · have r2 : off % 3 = 2 := by omega
      have r1' : (off + 1) % 3 = 0 := by omega
      have r2' : (off + 2) % 3 = 1 := by omega
      have d02 : (off + 2) / 3 = off / 3 + 1 := by omega
      rw [d02] at hm2
      have hne := rulerSeq_getElem?_adj_ne k (off / 3) hm0 hm2
      simp only [r2, r1', r2', ↓reduceIte] at hs0 hs1 hs2
      omega

/-- Helper: NO 5-element factor `[s0, s1, s0 + b, s1 + b, s0 + 2*b]` exists in `rulerSlopes k`! -/
theorem rulerSlopes_no_step2_arith3 (k : Nat) (s0 s1 b : Int)
    (hfac : IsFactor [s0, s1, s0 + b, s1 + b, s0 + 2 * b] (rulerSlopes k)) : False := by
  rcases isFactor_getElem? hfac with ⟨off, hle, hget⟩
  simp only [List.length_cons, List.length_nil] at hle hget
  rcases rulerSlopes_getElem? k off (by omega) with ⟨m0, hm0, hpos0, hg0⟩
  rcases rulerSlopes_getElem? k (off + 2) (by omega) with ⟨m2, hm2, hpos2, hg2⟩
  rcases rulerSlopes_getElem? k (off + 4) (by omega) with ⟨m4, hm4, hpos4, hg4⟩
  have e0 := hget 0 (by omega); simp at e0; rw [hg0] at e0; injection e0 with hs0
  have e2 := hget 2 (by omega); simp at e2; rw [hg2] at e2; injection e2 with hs2
  have e4 := hget 4 (by omega); simp at e4; rw [hg4] at e4; injection e4 with hs4
  by_cases r0 : off % 3 = 0
  · have r2 : (off + 2) % 3 = 2 := by omega
    have r4 : (off + 4) % 3 = 1 := by omega
    simp only [r0, r2, r4, ↓reduceIte] at hs0 hs2 hs4; omega
  · by_cases r1 : off % 3 = 1
    · have r2 : (off + 2) % 3 = 0 := by omega
      have r4 : (off + 4) % 3 = 2 := by omega
      have d04 : (off + 4) / 3 = off / 3 + 1 := by omega
      rw [d04] at hm4
      have hne := rulerSeq_getElem?_adj_ne k (off / 3) hm0 hm4
      simp only [r1, r2, r4, ↓reduceIte] at hs0 hs2 hs4; omega
    · have r2 : off % 3 = 2 := by omega
      have r2' : (off + 2) % 3 = 1 := by omega
      have r4 : (off + 4) % 3 = 0 := by omega
      simp only [r2, r2', r4, ↓reduceIte] at hs0 hs2 hs4; omega

/-- Helper: NO contiguous square `v ++ v` (`v ≠ []`) exists in `rulerSlopes k`! -/
theorem rulerSlopes_no_square (k : Nat) (v : List Int) (hv : v ≠ [])
    (hfac : IsFactor (v ++ v) (rulerSlopes k)) : False := by
  rcases isFactor_getElem? hfac with ⟨off, hle, hget⟩
  have hlen_v : 1 ≤ v.length := by cases v with | nil => exact absurd rfl hv | cons _ _ => simp
  have hlen_vv : (v ++ v).length = 2 * v.length := by simp; omega
  rw [hlen_vv] at hle hget
  -- First prove `v.length % 3 = 0` using period-3 sign classes `(0, +, -)`!
  have hmod3 : v.length % 3 = 0 := by
    rcases rulerSlopes_getElem? k off (by omega) with ⟨m0, _, hpos0, hg0⟩
    rcases rulerSlopes_getElem? k (off + v.length) (by omega) with ⟨m1, _, hpos1, hg1⟩
    have e0 := hget 0 (by omega)
    have e1 := hget v.length (by omega)
    have ev0 : (v ++ v)[0]? = v[0]? := List.getElem?_append_left (by omega)
    have ev1 : (v ++ v)[v.length]? = v[0]? := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [ev0, Nat.add_zero] at e0; rw [ev1] at e1
    have heq := (hg0.symm.trans e0).trans (e1.symm.trans hg1)
    injection heq with hval
    by_cases r0 : off % 3 = 0 <;> by_cases r1 : (off + v.length) % 3 = 0 <;>
    by_cases s0 : off % 3 = 1 <;> by_cases s1 : (off + v.length) % 3 = 1 <;>
    simp only [r0, r1, s0, s1, ↓reduceIte] at hval <;> omega
  -- Hence `v.length = 3 * t` with `t ≥ 1`! Extract a contiguous square `W ++ W` in `rulerSeq k`!
  let t := v.length / 3
  have ht : 1 ≤ t := by omega
  have h3t : v.length = 3 * t := by omega
  -- Find the first index `j0 ∈ {0, 1, 2}` with `(off + j0) % 3 = 1` (the `+m` peak slot!).
  -- Note `off + j0 + 3 * r < off + 3 * t` for all `0 ≤ r < t`!
  let j0 := (4 - off % 3) % 3
  have hj0_lt : j0 < 3 := by omega
  have hj0_mod : (off + j0) % 3 = 1 := by omega
  let q0 := (off + j0) / 3
  have hq0_bound : q0 + 2 * t ≤ (rulerSeq k).length := by
    have hlen_rs : (rulerSlopes k).length = 3 * (rulerSeq k).length := by
      rw [rulerSlopes_eq_expand, expandRulerSlopes_length]
    omega
  -- Prove `(rulerSeq k)[q0 + r]? = (rulerSeq k)[q0 + t + r]?` for every `r < t`!
  have hseq_eq : ∀ r < t, (rulerSeq k)[q0 + r]? = (rulerSeq k)[q0 + t + r]? := by
    intro r hr
    let i1 := j0 + 3 * r
    let i2 := j0 + 3 * (t + r)
    have hi1 : i1 < v.length := by omega
    have hi2 : i2 = v.length + i1 := by omega
    have ho1 : off + i1 < (rulerSlopes k).length := by omega
    have ho2 : off + i2 < (rulerSlopes k).length := by omega
    rcases rulerSlopes_getElem? k (off + i1) ho1 with ⟨m1, hm1, _, hg1⟩
    rcases rulerSlopes_getElem? k (off + i2) ho2 with ⟨m2, hm2, _, hg2⟩
    have e1 := hget i1 (by omega)
    have e2 := hget i2 (by omega)
    have ev1 : (v ++ v)[i1]? = v[i1]? := List.getElem?_append_left hi1
    have ev2 : (v ++ v)[i2]? = v[i1]? := by
      rw [hi2, List.getElem?_append_right (by omega)]; simp
    rw [ev1] at e1; rw [ev2] at e2
    have heq := (hg1.symm.trans e1).trans (e2.symm.trans hg2)
    injection heq with hval
    have hm1_mod : (off + i1) % 3 = 1 := by omega
    have hm2_mod : (off + i2) % 3 = 1 := by omega
    simp only [hm1_mod, hm2_mod, ↓reduceIte] at hval
    have hmeq : m1 = m2 := by omega
    have hd1 : (off + i1) / 3 = q0 + r := by omega
    have hd2 : (off + i2) / 3 = q0 + t + r := by omega
    rw [hd1] at hm1; rw [hd2] at hm2; rw [hm1, hm2, hmeq]
  -- Assemble `W := (rulerSeq k).drop q0 |>.take t` and prove `W ++ W` is a factor of `rulerSeq k`!
  let W := ((rulerSeq k).drop q0).take t
  let W2 := ((rulerSeq k).drop (q0 + t)).take t
  have hW_len : W.length = t := by simp [W]; omega
  have hW2_len : W2.length = t := by simp [W2]; omega
  have hW_eq : W = W2 := by
    apply List.ext_getElem?
    intro r
    by_cases hr : r < t
    · simp only [W, W2, List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop]
      exact hseq_eq r hr
    · rw [List.getElem?_eq_none (by rw [hW_len]; omega), List.getElem?_eq_none (by rw [hW2_len]; omega)]
  have hsplit : rulerSeq k = (rulerSeq k).take q0 ++ W ++ W ++ (rulerSeq k).drop (q0 + 2 * t) := by
    have h1 := List.take_append_drop q0 (rulerSeq k)
    have h2 := List.take_append_drop t ((rulerSeq k).drop q0)
    have h3 := List.take_append_drop t ((rulerSeq k).drop (q0 + t))
    have hd1 : ((rulerSeq k).drop q0).drop t = (rulerSeq k).drop (q0 + t) := by
      rw [List.drop_drop, Nat.add_comm]
    have hd2 : ((rulerSeq k).drop (q0 + t)).drop t = (rulerSeq k).drop (q0 + 2 * t) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hd1] at h2; rw [hd2] at h3
    conv => lhs; rw [← h1, ← h2, ← h3]
    change List.take q0 (rulerSeq k) ++ (W ++ (W2 ++ List.drop (q0 + 2 * t) (rulerSeq k))) = _
    rw [← hW_eq]; simp [List.append_assoc]
  have hnil := theorem_rulerSeq_square_free k _ W _ hsplit
  rw [hnil] at hW_len; simp at hW_len; omega

/-- Helper: NO affine-shifted repeat `v ++ v.map (· + b)` with `v.length ≥ 3` exists in `rulerSlopes k`! -/
theorem rulerSlopes_no_affine_square_ge3 (k : Nat) (v : List Int) (b : Int) (hv : 3 ≤ v.length)
    (hfac : IsFactor (v ++ v.map (· + b)) (rulerSlopes k)) : False := by
  by_cases hb0 : b = 0
  · subst hb0
    have hmap : v.map (· + (0 : Int)) = v := by
      induction v with | nil => rfl | cons x xs ih => simp
    rw [hmap] at hfac
    exact rulerSlopes_no_square k v (by cases v with | nil => simp at hv | cons _ _ => simp) hfac
  · rcases isFactor_getElem? hfac with ⟨off, hle, hget⟩
    have hlen_m : (v.map (· + b)).length = v.length := List.length_map _
    have hlen_tot : (v ++ v.map (· + b)).length = 2 * v.length := by rw [List.length_append, hlen_m]; omega
    rw [hlen_tot] at hle hget
    -- For ANY `j < 3`, `w[off + v.length + j] = w[off + j] + b`!
    have hshift : ∀ j < 3, ∃ s1 s2 : Int,
        (rulerSlopes k)[off + j]? = some s1 ∧
        (rulerSlopes k)[off + v.length + j]? = some s2 ∧ s2 = s1 + b := by
      intro j hj
      have hjv : j < v.length := by omega
      have e1 := hget j (by omega)
      have e2 := hget (v.length + j) (by omega)
      rw [List.getElem?_append_left hjv] at e1
      rw [List.getElem?_append_right (by omega), show v.length + j - v.length = j from by omega, List.getElem?_map] at e2
      cases hgv : v[j]? with
      | none => rw [List.getElem?_eq_none_iff] at hgv; omega
      | some x =>
        rw [hgv] at e1 e2; simp only [Option.map] at e2
        have hassoc : off + (v.length + j) = off + v.length + j := by omega
        rw [hassoc] at e2
        exact ⟨x, x + b, e1, e2, rfl⟩
    -- Pick the index `j0 < 3` with `(off + j0) % 3 = 0` (`s1 = 0`), `j1 < 3` with `% 3 = 1` (`s1 > 0`), `j2 < 3` with `% 3 = 2` (`s1 < 0`)!
    let j0 := (3 - off % 3) % 3
    let j1 := (4 - off % 3) % 3
    let j2 := (5 - off % 3) % 3
    rcases hshift j0 (by omega) with ⟨a0, b0, ha0, hb0', heq0⟩
    rcases hshift j1 (by omega) with ⟨a1, b1, ha1, hb1', heq1⟩
    rcases hshift j2 (by omega) with ⟨a2, b2, ha2, hb2', heq2⟩
    rcases rulerSlopes_getElem? k (off + j0) (by omega) with ⟨_, _, _, g0a⟩
    rcases rulerSlopes_getElem? k (off + v.length + j0) (by omega) with ⟨m0b, _, hp0b, g0b⟩
    rcases rulerSlopes_getElem? k (off + j1) (by omega) with ⟨m1a, _, hp1a, g1a⟩
    rcases rulerSlopes_getElem? k (off + v.length + j1) (by omega) with ⟨m1b, _, hp1b, g1b⟩
    rcases rulerSlopes_getElem? k (off + j2) (by omega) with ⟨m2a, _, hp2a, g2a⟩
    rcases rulerSlopes_getElem? k (off + v.length + j2) (by omega) with ⟨m2b, _, hp2b, g2b⟩
    rw [ha0] at g0a; injection g0a with v0a; rw [hb0'] at g0b; injection g0b with v0b
    rw [ha1] at g1a; injection g1a with v1a; rw [hb1'] at g1b; injection g1b with v1b
    rw [ha2] at g2a; injection g2a with v2a; rw [hb2'] at g2b; injection g2b with v2b
    have r0a : (off + j0) % 3 = 0 := by omega
    have r1a : (off + j1) % 3 = 1 := by omega
    have r2a : (off + j2) % 3 = 2 := by omega
    simp only [r0a, ↓reduceIte] at v0a
    simp only [r1a, ↓reduceIte] at v1a
    simp only [show ¬((off + j2) % 3 = 0) by omega, show ¬((off + j2) % 3 = 1) by omega, ↓reduceIte] at v2a
    by_cases mv0 : v.length % 3 = 0
    · have r0b : (off + v.length + j0) % 3 = 0 := by omega
      simp only [r0b, ↓reduceIte] at v0b; omega
    · by_cases mv1 : v.length % 3 = 1
      · have r0b : (off + v.length + j0) % 3 = 1 := by omega
        have r1b : (off + v.length + j1) % 3 = 2 := by omega
        simp only [r0b, ↓reduceIte] at v0b
        simp only [show ¬((off + v.length + j1) % 3 = 0) by omega, show ¬((off + v.length + j1) % 3 = 1) by omega, ↓reduceIte] at v1b
        omega
      · have r0b : (off + v.length + j0) % 3 = 2 := by omega
        have r2b : (off + v.length + j2) % 3 = 1 := by omega
        simp only [show ¬((off + v.length + j0) % 3 = 0) by omega, show ¬((off + v.length + j0) % 3 = 1) by omega, ↓reduceIte] at v0b
        simp only [r2b, ↓reduceIte] at v2b
        omega

/-! ### 1C. `mergeAdj` Slope-Collapse Algebra (`mergeSlopes`) & Full `SegBlock` Lower Bound (`[证伪]` + `[机证]`) -/

/-- Exact deduplicated slope list of `mergeAdj l`: `mergeSlopes (l.map logSlope) = (mergeAdj l).map logSlope`! -/
def mergeSlopesAux (c : Int) : List Int → List Int
  | [] => [c]
  | y :: ys => if c = y then mergeSlopesAux c ys else c :: mergeSlopesAux y ys

def mergeSlopes : List Int → List Int
  | [] => []
  | x :: xs => mergeSlopesAux x xs

theorem mergeSlopesAux_head (c : Int) (xs : List Int) :
    ∃ z zs, mergeSlopesAux c xs = z :: zs ∧ z = c := by
  induction xs generalizing c with
  | nil => exact ⟨c, [], rfl, rfl⟩
  | cons w ws ih =>
    unfold mergeSlopesAux
    by_cases hw : c = w
    · rw [if_pos hw]; exact ih c
    · rw [if_neg hw]; exact ⟨c, mergeSlopesAux w ws, rfl, rfl⟩

theorem mergeAdj_map_logSlope (l : List Seg) :
    (mergeAdj l).map (·.logSlope) = mergeSlopes (l.map (·.logSlope)) := by
  have haux : ∀ (cur : Seg) (rest : List Seg),
      (mergeAdjAux cur rest).map (·.logSlope) = mergeSlopesAux cur.logSlope (rest.map (·.logSlope)) := by
    intro cur rest; induction rest generalizing cur with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, mergeAdjAux, mergeSlopesAux]
      by_cases h : cur.logSlope = y.logSlope
      · simp only [h, ↓reduceIte]; exact ih ⟨cur.dx.add y.dx, y.logSlope⟩
      · simp only [h, ↓reduceIte, List.map_cons]; exact congrArg (cur.logSlope :: ·) (ih y)
  cases l with | nil => rfl | cons x xs => exact haux x xs

theorem mergeSlopesAux_shift (c b : Int) (xs : List Int) :
    mergeSlopesAux (c + b) (xs.map (· + b)) = (mergeSlopesAux c xs).map (· + b) := by
  induction xs generalizing c with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, mergeSlopesAux]
    by_cases h : c = y
    · subst h; simp only [↓reduceIte]; exact ih c
    · have hb : ¬ (c + b = y + b) := by omega
      simp only [h, hb, ↓reduceIte, List.map_cons]; exact congrArg ((c + b) :: ·) (ih y)

theorem mergeSlopes_shift (b : Int) (l : List Int) :
    mergeSlopes (l.map (· + b)) = (mergeSlopes l).map (· + b) := by
  cases l with | nil => rfl | cons x xs => exact mergeSlopesAux_shift x b xs

/-- Exact composition law of `mergeSlopes`: `mergeSlopes (l1 ++ l2)` glues `mergeSlopes l1` and `mergeSlopes l2`
    with at most 1 overlapping element at the seam! Hence BOTH `mergeSlopes l1` and `mergeSlopes l2` are
    EXACT contiguous factors of `mergeSlopes (l1 ++ l2)`! -/
theorem mergeSlopes_append_glue (l1 l2 : List Int) :
    (mergeSlopes (l1 ++ l2) = mergeSlopes l1 ++ mergeSlopes l2) ∨
    (∃ a mid b, mergeSlopes l1 = a ++ [mid] ∧ mergeSlopes l2 = mid :: b ∧
                mergeSlopes (l1 ++ l2) = a ++ [mid] ++ b) := by
  have haux : ∀ (c : Int) (xs l2 : List Int),
      (mergeSlopesAux c (xs ++ l2) = mergeSlopesAux c xs ++ mergeSlopes l2) ∨
      (∃ a mid b, mergeSlopesAux c xs = a ++ [mid] ∧ mergeSlopes l2 = mid :: b ∧
                  mergeSlopesAux c (xs ++ l2) = a ++ [mid] ++ b) := by
    intro c xs l2
    induction xs generalizing c with
    | nil =>
      simp only [List.nil_append, mergeSlopesAux]
      cases l2 with
      | nil => left; rfl
      | cons y ys =>
        simp only [mergeSlopesAux, mergeSlopes]
        by_cases h : c = y
        · subst h; simp only [↓reduceIte]
          rcases mergeSlopesAux_head c ys with ⟨z, zs, hmz, hzc⟩
          rw [hzc] at hmz
          right; exact ⟨[], c, zs, rfl, hmz, by simpa using hmz⟩
        · simp only [h, ↓reduceIte]; left; rfl
    | cons x xs ih =>
      simp only [List.cons_append, mergeSlopesAux]
      by_cases h : c = x
      · subst h; simp only [↓reduceIte]; exact ih c
      · simp only [h, ↓reduceIte]
        rcases ih x with h1 | ⟨a, mid, b, ha, hb, htot⟩
        · left; rw [h1]; rfl
        · right; exact ⟨c :: a, mid, b, by rw [ha]; rfl, hb, by rw [htot]; simp⟩
  cases l1 with
  | nil => left; rfl
  | cons x xs => exact haux x xs l2

theorem mergeSlopes_append_factors (l1 l2 : List Int) :
    IsFactor (mergeSlopes l1) (mergeSlopes (l1 ++ l2)) ∧
    IsFactor (mergeSlopes l2) (mergeSlopes (l1 ++ l2)) ∧
    (mergeSlopes (l1 ++ l2)).length ≤ (mergeSlopes l1).length + (mergeSlopes l2).length := by
  rcases mergeSlopes_append_glue l1 l2 with h1 | ⟨a, mid, b, h1, h2, htot⟩
  · rw [h1]
    exact ⟨isFactor_append_left _ _, isFactor_append_right _ _, by rw [List.length_append]; exact Nat.le_refl _⟩
  · rw [htot]
    refine ⟨⟨[], b, by simp [h1]⟩, ⟨a, [], by simp [h2, List.append_assoc]⟩, ?_⟩
    rw [h1, h2]; simp

theorem mergeSlopes_idempotent (l : List Int) : mergeSlopes (mergeSlopes l) = mergeSlopes l := by
  have haux : ∀ (c : Int) (xs : List Int),
      mergeSlopes (mergeSlopesAux c xs) = mergeSlopesAux c xs := by
    intro c xs; induction xs generalizing c with
    | nil => rfl
    | cons x xs ih =>
      unfold mergeSlopesAux
      by_cases h : c = x
      · rw [if_pos h]; exact ih c
      · rw [if_neg h]
        have hrec := ih x
        rcases mergeSlopesAux_head x xs with ⟨z, zs, hmz, hzx⟩
        subst hzx
        rw [hmz] at hrec ⊢
        simp only [mergeSlopes, mergeSlopesAux, h, ↓reduceIte] at hrec ⊢
        exact congrArg (c :: ·) hrec
  cases l with | nil => rfl | cons x xs => exact haux x xs

theorem mergeSlopes_append_left_id (l1 l2 : List Int) :
    mergeSlopes (mergeSlopes l1 ++ l2) = mergeSlopes (l1 ++ l2) := by
  have haux : ∀ (c : Int) (xs l2 : List Int),
      mergeSlopes (mergeSlopesAux c xs ++ l2) = mergeSlopesAux c (xs ++ l2) := by
    intro c xs l2; induction xs generalizing c with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, mergeSlopesAux]
      by_cases h : c = x
      · subst h; simp only [↓reduceIte]; exact ih c
      · simp only [h, ↓reduceIte, List.cons_append]
        rcases mergeSlopesAux_head x xs with ⟨z, zs, hmz, hzx⟩
        rw [hzx] at hmz
        have hrec := ih x
        rw [hmz] at hrec ⊢
        simp only [List.cons_append, mergeSlopes, mergeSlopesAux, h, ↓reduceIte] at hrec ⊢
        exact congrArg (c :: ·) hrec
  cases l1 with | nil => rfl | cons x xs => exact haux x xs l2

/-- Direct clean proof of `mergeSlopes_append_right_clean` by induction on `l1`! -/
theorem mergeSlopes_append_right_clean (l1 l2 : List Int) :
    mergeSlopes (l1 ++ mergeSlopes l2) = mergeSlopes (l1 ++ l2) := by
  have haux : ∀ (c : Int) (xs : List Int),
      mergeSlopesAux c (xs ++ mergeSlopes l2) = mergeSlopesAux c (xs ++ l2) := by
    intro c xs; induction xs generalizing c with
    | nil =>
      simp only [List.nil_append]
      cases l2 with
      | nil => rfl
      | cons y ys =>
        rcases mergeSlopesAux_head y ys with ⟨z, zs, hmz, hzy⟩
        rw [hzy] at hmz
        have hid := mergeSlopes_idempotent (y :: ys)
        simp only [mergeSlopes, hmz] at hid ⊢
        simp only [mergeSlopesAux]
        by_cases hcy : c = y
        · subst hcy; simp only [↓reduceIte]
          exact hid.trans hmz.symm
        · simp only [hcy, ↓reduceIte]
          exact congrArg (c :: ·) (hid.trans hmz.symm)
    | cons x xs ih =>
      simp only [List.cons_append, mergeSlopesAux]
      by_cases h : c = x
      · subst h; simp only [↓reduceIte]; exact ih c
      · simp only [h, ↓reduceIte]; exact congrArg (c :: ·) (ih x)
  cases l1 with
  | nil => exact mergeSlopes_idempotent l2
  | cons x xs => exact haux x xs

theorem mergeSlopes_adjDistinct (l : List Int) : AdjacentDistinct (mergeSlopes l) := by
  have haux : ∀ (c : Int) (xs : List Int), AdjacentDistinct (mergeSlopesAux c xs) := by
    intro c xs; induction xs generalizing c with
    | nil => trivial
    | cons x xs ih =>
      unfold mergeSlopesAux; by_cases h : c = x
      · rw [if_pos h]; exact ih c
      · rw [if_neg h]
        have hrec := ih x
        rcases mergeSlopesAux_head x xs with ⟨z, zs, hmz, hzx⟩
        subst hzx
        rw [hmz] at hrec ⊢; exact ⟨h, hrec⟩
  cases l with | nil => trivial | cons x xs => exact haux x xs

/-- Bound on `mergeSlopes` of a `geomRun` inside `rulerSlopes k`: AT MOST 2 slopes! -/
theorem rulerSlopes_geomRun_le2 (k : Nat) (dx0 : DyadPos) (a s0 b : Int) (len : Nat)
    (hfac : IsFactor (mergeSlopes ((expandGeomRunAux dx0 a s0 b 0 len).map (·.logSlope))) (rulerSlopes k)) :
    (mergeSlopes ((expandGeomRunAux dx0 a s0 b 0 len).map (·.logSlope))).length ≤ 2 := by
  by_cases hb0 : b = 0
  · subst hb0
    have hall : ∀ j n, mergeSlopes ((expandGeomRunAux dx0 a s0 0 j n).map (·.logSlope)) =
        if n = 0 then [] else [s0] := by
      intro j n; induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        unfold expandGeomRunAux; simp only [List.map_cons, Int.mul_zero, Int.add_zero]
        cases n with
        | zero => rfl
        | succ m =>
          have h1 := ih (j + 1)
          simp only [Nat.add_eq_zero, Nat.one_ne_zero, and_false, ↓reduceIte] at h1
          have hstep : mergeSlopes (s0 :: (expandGeomRunAux dx0 a s0 0 (j + 1) (m + 1)).map (·.logSlope)) =
                       mergeSlopes ([s0] ++ mergeSlopes ((expandGeomRunAux dx0 a s0 0 (j + 1) (m + 1)).map (·.logSlope))) :=
            (mergeSlopes_append_right_clean [s0] _).symm
          rw [hstep, h1]; simp [mergeSlopes, mergeSlopesAux]
    rw [hall 0 len]; split <;> simp
  · -- `b ≠ 0`: all consecutive elements are distinct, so `mergeSlopes` is identity!
    have hdistinct : ∀ j n, mergeSlopes ((expandGeomRunAux dx0 a s0 b j n).map (·.logSlope)) =
        (expandGeomRunAux dx0 a s0 b j n).map (·.logSlope) := by
      intro j n; induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        cases n with
        | zero => rfl
        | succ m =>
          have hrec := ih (j + 1)
          change mergeSlopesAux (s0 + (j : Int) * b)
            ((s0 + ((j + 1 : Nat) : Int) * b) :: (expandGeomRunAux dx0 a s0 b (j + 2) m).map (·.logSlope)) = _
          unfold mergeSlopesAux
          have hne : s0 + (j : Int) * b ≠ s0 + ((j + 1 : Nat) : Int) * b := by
            have : ((j + 1 : Nat) : Int) * b = (j : Int) * b + b := by
              rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
            omega
          rw [if_neg hne]; exact congrArg ((s0 + (j : Int) * b) :: ·) hrec
    rw [hdistinct 0 len] at hfac ⊢
    cases len with
    | zero => simp [expandGeomRunAux]
    | succ n1 =>
      cases n1 with
      | zero => simp [expandGeomRunAux]
      | succ n2 =>
        cases n2 with
        | zero => simp [expandGeomRunAux]
        | succ n3 =>
          exfalso
          -- First 3 elements form an arithmetic progression `s0, s0 + b, s0 + 2*b`!
          have hpref : IsFactor [s0 + (0 : Int) * b, s0 + (1 : Int) * b, s0 + (2 : Int) * b]
              ((expandGeomRunAux dx0 a s0 b 0 (n3 + 3)).map (·.logSlope)) :=
            ⟨[], (expandGeomRunAux dx0 a s0 b 3 n3).map (·.logSlope), by simp [expandGeomRunAux]⟩
          have h3 := isFactor_trans hpref hfac
          exact rulerSlopes_no_arith3 k _ _ _ h3 (by omega)

/-- Bound on `mergeSlopes` of an `affineRepeat blk a b reps` (`reps ≥ 2`) inside `rulerSlopes k`:
    AT MOST 4 slopes (completely killing ANY periodic-block compression of `rulerFF k`!)! -/
theorem rulerSlopes_affineRepeat_ge2_le4 (k : Nat) (base : List Seg) (a b : Int) (reps : Nat)
    (hreps : 2 ≤ reps)
    (hfac : IsFactor (mergeSlopes ((expandAffineRepeatAux base a b 0 reps).map (·.logSlope))) (rulerSlopes k)) :
    (mergeSlopes ((expandAffineRepeatAux base a b 0 reps).map (·.logSlope))).length ≤ 4 := by
  let L := mergeSlopes (base.map (·.logSlope))
  have hshift_map : ∀ da db (xs : List Seg),
      (shiftSegs da db xs).map (·.logSlope) = (xs.map (·.logSlope)).map (· + db) := by
    intro da db xs; induction xs with | nil => rfl | cons s rest ih => simp [shiftSegs]
  cases hL : L with
  | nil =>
    have hbase : base = [] := by
      cases base with
      | nil => rfl
      | cons s rest =>
        rcases mergeSlopesAux_head s.logSlope (rest.map (·.logSlope)) with ⟨z, zs, hmz, _⟩
        simp only [L, mergeSlopes, List.map_cons, hmz] at hL; cases hL
    subst hbase
    have hnil : ∀ j n, expandAffineRepeatAux [] a b j n = [] := by
      intro j n; induction n generalizing j with | zero => rfl | succ n ih => simp [expandAffineRepeatAux, shiftSegs, ih]
    rw [hnil 0 reps]; simp [mergeSlopes]
  | cons s0 rest0 =>
    cases rest0 with
    | nil =>
      -- `L = [s0]` (length 1)! So `expandAffineRepeatAux` collapses to the exact `geomRun` `[s0, s0+b, ..., s0+(reps-1)*b]`!
      have h1 : ∀ j n,
          mergeSlopes ((expandAffineRepeatAux base a b j n).map (·.logSlope)) =
          mergeSlopes ((expandGeomRunAux DyadPos.one 0 s0 b j n).map (·.logSlope)) := by
        intro j n; induction n generalizing j with
        | zero => rfl
        | succ n ih =>
          unfold expandAffineRepeatAux expandGeomRunAux
          simp only [List.map_append, List.map_cons, hshift_map]
          rw [← mergeSlopes_append_left_id, ← mergeSlopes_append_right_clean, ih (j + 1)]
          rw [mergeSlopes_shift]
          change mergeSlopes (L.map (· + (j : Int) * b) ++ _) = _
          rw [hL]; simp only [List.map_cons, List.map_nil, List.singleton_append]
          exact mergeSlopes_append_right_clean [s0 + (j : Int) * b] _
      rw [h1 0 reps] at hfac ⊢
      have := rulerSlopes_geomRun_le2 k DyadPos.one 0 s0 b reps hfac
      omega
    | cons s1 rest1 =>
      have hne01 : s0 ≠ s1 := by
        have hadj := mergeSlopes_adjDistinct (base.map (·.logSlope))
        change AdjacentDistinct L at hadj; rw [hL] at hadj; exact hadj.1
      cases rest1 with
      | nil =>
        -- `L = [s0, s1]` (length 2, `s0 ≠ s1`)!
        -- First 2 copies (`reps ≥ 2`) give `mergeSlopes ([s0, s1] ++ [s0+b, s1+b])`:
        have h2copy_fac : IsFactor (mergeSlopes ([s0, s1] ++ [s0 + b, s1 + b])) (rulerSlopes k) := by
          cases reps with
          | zero => omega
          | succ r1 =>
            cases r1 with
            | zero => omega
            | succ r2 =>
              have hsplit : (expandAffineRepeatAux base a b 0 (r2 + 2)).map (·.logSlope) =
                  ((base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                   (base.map (·.logSlope)).map (· + (1 : Int) * b)) ++
                  (expandAffineRepeatAux base a b 2 r2).map (·.logSlope) := by
                simp [expandAffineRepeatAux, hshift_map, List.append_assoc]
              rw [hsplit] at hfac
              have hf1 := isFactor_trans (mergeSlopes_append_factors _ _).1 hfac
              rw [← mergeSlopes_append_left_id, ← mergeSlopes_append_right_clean, mergeSlopes_shift, mergeSlopes_shift] at hf1
              change IsFactor (mergeSlopes (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b))) (rulerSlopes k) at hf1
              rw [hL] at hf1; simpa using hf1
        by_cases hb0 : b = 0
        · subst hb0; exfalso
          have hm : mergeSlopes ([s0, s1] ++ [s0 + 0, s1 + 0]) = [s0, s1] ++ [s0, s1] := by
            simp only [Int.add_zero, List.cons_append, List.nil_append, mergeSlopes, mergeSlopesAux]
            rw [if_neg hne01, if_neg hne01.symm, if_neg hne01]
          rw [hm] at h2copy_fac
          exact rulerSlopes_no_square k [s0, s1] (by simp) h2copy_fac
        · -- `b ≠ 0`: prove `reps = 2` (if `reps ≥ 3`, either `s1 = s0 + b` gives arith3, or `s1 ≠ s0 + b` gives step2_arith3!)
          cases reps with
          | zero => omega
          | succ r1 =>
            cases r1 with
            | zero => omega
            | succ r2 =>
              cases r2 with
              | zero =>
                -- `reps = 2`: total length is `≤ 4`!
                have hlen2 : (mergeSlopes ((expandAffineRepeatAux base a b 0 2).map (·.logSlope))).length ≤ 4 := by
                  have hsplit : (expandAffineRepeatAux base a b 0 2).map (·.logSlope) =
                      (base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                      (base.map (·.logSlope)).map (· + (1 : Int) * b) := by
                    simp [expandAffineRepeatAux, hshift_map]
                  rw [hsplit, ← mergeSlopes_append_left_id, ← mergeSlopes_append_right_clean, mergeSlopes_shift, mergeSlopes_shift]
                  have hlen_m : ∀ xs : List Int, (mergeSlopes xs).length ≤ xs.length := by
                    intro xs
                    have haux_le : ∀ (c : Int) (ys : List Int), (mergeSlopesAux c ys).length ≤ ys.length + 1 := by
                      intro c ys; induction ys generalizing c with
                      | nil => simp [mergeSlopesAux]
                      | cons z zs ihz =>
                        unfold mergeSlopesAux; by_cases hcz : c = z
                        · rw [if_pos hcz]; have := ihz c; simp; omega
                        · rw [if_neg hcz]; have := ihz z; simp; omega
                    cases xs with | nil => simp [mergeSlopes] | cons x xs => simpa [mergeSlopes] using haux_le x xs
                  have htot := hlen_m (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b))
                  have hlen_rhs : (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b)).length = 4 := by
                    rw [List.length_append, List.length_map, List.length_map, hL]; rfl
                  change (mergeSlopes (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b))).length ≤ 4
                  omega
                exact hlen2
              | succ r3 =>
                -- `reps ≥ 3`! Extract 3 copies `[s0, s1] ++ [s0+b, s1+b] ++ [s0+2b, s1+2b]`!
                exfalso
                have h3copy_fac : IsFactor (mergeSlopes ([s0, s1] ++ [s0 + b, s1 + b] ++ [s0 + 2 * b, s1 + 2 * b])) (rulerSlopes k) := by
                  have hsplit : (expandAffineRepeatAux base a b 0 (r3 + 3)).map (·.logSlope) =
                      (((base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                        (base.map (·.logSlope)).map (· + (1 : Int) * b)) ++
                       (base.map (·.logSlope)).map (· + (2 : Int) * b)) ++
                      (expandAffineRepeatAux base a b 3 r3).map (·.logSlope) := by
                    simp [expandAffineRepeatAux, hshift_map, List.append_assoc]
                  rw [hsplit] at hfac
                  have hc3 : mergeSlopes (((base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                                           (base.map (·.logSlope)).map (· + (1 : Int) * b)) ++
                                          (base.map (·.logSlope)).map (· + (2 : Int) * b)) =
                             mergeSlopes ([s0, s1] ++ [s0 + b, s1 + b] ++ [s0 + 2 * b, s1 + 2 * b]) := by
                    have h12 : mergeSlopes ((base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                                            (base.map (·.logSlope)).map (· + (1 : Int) * b)) =
                               mergeSlopes ([s0, s1] ++ [s0 + b, s1 + b]) := by
                      rw [← mergeSlopes_append_left_id, ← mergeSlopes_append_right_clean, mergeSlopes_shift, mergeSlopes_shift]
                      change mergeSlopes (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b)) = _
                      rw [hL]; simp
                    rw [← mergeSlopes_append_left_id, h12, mergeSlopes_append_left_id,
                        ← mergeSlopes_append_right_clean, mergeSlopes_shift]
                    change mergeSlopes (([s0, s1] ++ [s0 + b, s1 + b]) ++ L.map (· + (2 : Int) * b)) = _
                    rw [hL]; simp [Int.mul_comm]
                  have hf0 := isFactor_trans (mergeSlopes_append_factors _ _).1 hfac
                  rw [hc3] at hf0; exact hf0
                by_cases hmerge : s1 = s0 + b
                · subst hmerge
                  have hm : mergeSlopes ([s0, s0 + b] ++ [s0 + b, s0 + b + b] ++ [s0 + 2 * b, s0 + b + 2 * b]) =
                      [s0, s0 + b, s0 + 2 * b, s0 + 3 * b] := by
                    simp only [List.cons_append, List.nil_append, mergeSlopes, mergeSlopesAux]
                    have e1 : s0 + b + b = s0 + 2 * b := by omega
                    have e2 : s0 + b + 2 * b = s0 + 3 * b := by omega
                    have n1 : s0 ≠ s0 + b := by omega
                    have n2 : s0 + b ≠ s0 + 2 * b := by omega
                    have n3 : s0 + 2 * b ≠ s0 + 3 * b := by omega
                    simp only [e1, e2, n1, n2, n3, ↓reduceIte]
                  rw [hm] at h3copy_fac
                  have hf3 : IsFactor [s0, s0 + b, s0 + 2 * b] (rulerSlopes k) :=
                    isFactor_trans ⟨[], [s0 + 3 * b], rfl⟩ h3copy_fac
                  exact rulerSlopes_no_arith3 k s0 (s0 + b) (s0 + 2 * b) hf3 (by omega)
                · have hm : mergeSlopes ([s0, s1] ++ [s0 + b, s1 + b] ++ [s0 + 2 * b, s1 + 2 * b]) =
                      [s0, s1, s0 + b, s1 + b, s0 + 2 * b, s1 + 2 * b] := by
                    simp only [List.cons_append, List.nil_append, mergeSlopes, mergeSlopesAux]
                    rw [if_neg hne01, if_neg hmerge, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  rw [hm] at h3copy_fac
                  have hf5 : IsFactor [s0, s1, s0 + b, s1 + b, s0 + 2 * b] (rulerSlopes k) :=
                    isFactor_trans ⟨[], [s1 + 2 * b], rfl⟩ h3copy_fac
                  exact rulerSlopes_no_step2_arith3 k s0 s1 b hf5
      | cons s2 rest2 =>
        -- `L = s0 :: s1 :: s2 :: rest2` (length ≥ 3, `AdjacentDistinct L`)! IMPOSSIBLE for `reps ≥ 2`!
        exfalso
        have h2copy_fac : IsFactor (mergeSlopes (L ++ L.map (· + b))) (rulerSlopes k) := by
          cases reps with
          | zero => omega
          | succ r1 =>
            cases r1 with
            | zero => omega
            | succ r2 =>
              have hsplit : (expandAffineRepeatAux base a b 0 (r2 + 2)).map (·.logSlope) =
                  ((base.map (·.logSlope)).map (· + (0 : Int) * b) ++
                   (base.map (·.logSlope)).map (· + (1 : Int) * b)) ++
                  (expandAffineRepeatAux base a b 2 r2).map (·.logSlope) := by
                simp [expandAffineRepeatAux, hshift_map, List.append_assoc]
              rw [hsplit] at hfac
              have hf1 := isFactor_trans (mergeSlopes_append_factors _ _).1 hfac
              rw [← mergeSlopes_append_left_id, ← mergeSlopes_append_right_clean, mergeSlopes_shift, mergeSlopes_shift] at hf1
              have hm0 : L.map (· + (0 : Int) * b) = L := by
                clear hfac hf1; induction L with | nil => rfl | cons x xs ihx => simp
              have hm1 : L.map (· + (1 : Int) * b) = L.map (· + b) := by
                clear hfac hf1; induction L with | nil => rfl | cons x xs ihx => simp
              change IsFactor (mergeSlopes (L.map (· + (0 : Int) * b) ++ L.map (· + (1 : Int) * b))) (rulerSlopes k) at hf1
              rw [hm0, hm1] at hf1; exact hf1
        have hL_id : mergeSlopes L = L := mergeSlopes_idempotent _
        have hLb_id : mergeSlopes (L.map (· + b)) = L.map (· + b) := by
          rw [mergeSlopes_shift, hL_id]
        rcases mergeSlopes_append_glue L (L.map (· + b)) with hno_merge | ⟨a', mid, b', ha', hb', htot⟩
        · rw [hno_merge, hL_id, hLb_id] at h2copy_fac
          exact rulerSlopes_no_affine_square_ge3 k L b (by rw [hL]; simp) h2copy_fac
        · -- Boundary merge: `L = a' ++ [mid]` and `L.map (· + b) = mid :: b'`!
          -- Note `mid = s0 + b` (head of `L.map (· + b)`), and `a'` has length `L.length - 1 ≥ 2`!
          rw [hL_id] at ha'; rw [hLb_id] at hb'; rw [htot] at h2copy_fac
          -- Notice `a' ++ [mid] ++ b' = a' ++ (L.map (· + b)) = a' ++ (a'.map (· + b)) ++ [mid + b]`!
          have hmerge_eq : a' ++ [mid] ++ b' = (a' ++ a'.map (· + b)) ++ [mid + b] := by
            have h1 : [mid] ++ b' = L.map (· + b) := by rw [hb']; rfl
            rw [List.append_assoc, h1, ha', List.map_append]; simp [List.append_assoc]
          rw [hmerge_eq] at h2copy_fac
          have hfac_a : IsFactor (a' ++ a'.map (· + b)) (rulerSlopes k) :=
            isFactor_trans (isFactor_append_left _ _) h2copy_fac
          by_cases ha3 : 3 ≤ a'.length
          · exact rulerSlopes_no_affine_square_ge3 k a' b ha3 hfac_a
          · -- `a'.length = 2` (so `L.length = 3`, `a' = [s0, s1]`, `mid = s2 = s0 + b`)!
            have ha_len : a'.length = 2 := by
              have hlenL : L.length = a'.length + 1 := by rw [ha']; simp
              have hge3 : 3 ≤ L.length := by rw [hL]; simp
              omega
            cases a' with
            | nil => simp at ha_len
            | cons x0 r0 =>
              cases r0 with
              | nil => simp at ha_len
              | cons x1 r1 =>
                cases r1 with
                | cons _ _ => simp at ha_len
                | nil =>
                  have hmid_eq : mid = x0 + b := by
                    rw [ha'] at hb'; simp at hb'; exact hb'.1.symm
                  by_cases hb0 : b = 0
                  · subst hb0
                    have hm : [x0, x1] ++ [x0, x1].map (· + (0 : Int)) = [x0, x1] ++ [x0, x1] := by simp
                    rw [hm] at hfac_a
                    exact rulerSlopes_no_square k [x0, x1] (by simp) hfac_a
                  · -- `[x0, x1, x0 + b, x1 + b, x0 + 2*b]` is literally `h2copy_fac`!
                    rw [hmid_eq] at h2copy_fac
                    have hf5 : ([x0, x1] ++ [x0, x1].map (· + b)) ++ [x0 + b + b] =
                               [x0, x1, x0 + b, x1 + b, x0 + 2 * b] := by
                      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                      have : x0 + b + b = x0 + 2 * b := by omega
                      rw [this]
                    rw [hf5] at h2copy_fac
                    exact rulerSlopes_no_step2_arith3 k x0 x1 b h2copy_fac

/-- **`[机证]` Exact Linear Capacity Cap on EVERY Flat `SegBlock` Representing a Factor of `rulerSlopes k`**:
    Every `B : SegBlock` whose merged slope list lies inside `rulerSlopes k` satisfies
    `(mergeSlopes (B.expand.map logSlope)).length ≤ 4 * B.size`! -/
theorem theorem_segBlock_ruler_linear_cap (k : Nat) (B : SegBlock)
    (hfac : IsFactor (mergeSlopes (B.expand.map (·.logSlope))) (rulerSlopes k)) :
    (mergeSlopes (B.expand.map (·.logSlope))).length ≤ 4 * B.size := by
  induction B with
  | empty => simp [SegBlock.expand, SegBlock.size, mergeSlopes]
  | single s => simp [SegBlock.expand, SegBlock.size, mergeSlopes, mergeSlopesAux]
  | geomRun dx0 a s0 b len =>
    change IsFactor (mergeSlopes ((expandGeomRunAux dx0 a s0 b 0 len).map (·.logSlope))) (rulerSlopes k) at hfac
    change (mergeSlopes ((expandGeomRunAux dx0 a s0 b 0 len).map (·.logSlope))).length ≤ 4 * 1
    have := rulerSlopes_geomRun_le2 k dx0 a s0 b len hfac; omega
  | affineRepeat blk a b reps ih =>
    change IsFactor (mergeSlopes ((expandAffineRepeatAux blk.expand a b 0 reps).map (·.logSlope))) (rulerSlopes k) at hfac
    change (mergeSlopes ((expandAffineRepeatAux blk.expand a b 0 reps).map (·.logSlope))).length ≤ 4 * (blk.size + 1)
    by_cases h2 : 2 ≤ reps
    · have := rulerSlopes_affineRepeat_ge2_le4 k blk.expand a b reps h2 hfac; omega
    · cases reps with
      | zero => simp [expandAffineRepeatAux, mergeSlopes]
      | succ r =>
        have hr0 : r = 0 := by omega
        subst hr0
        have heq1 : (expandAffineRepeatAux blk.expand a b 0 1).map (·.logSlope) = blk.expand.map (·.logSlope) := by
          simp only [expandAffineRepeatAux, Int.natCast_zero, Int.zero_mul, shiftSegs_zero, List.append_nil]
        rw [heq1] at hfac ⊢
        have := ih hfac; omega
  | concat l r ihl ihr =>
    change IsFactor (mergeSlopes ((l.expand ++ r.expand).map (·.logSlope))) (rulerSlopes k) at hfac
    rw [List.map_append] at hfac
    have hf := mergeSlopes_append_factors (l.expand.map (·.logSlope)) (r.expand.map (·.logSlope))
    have hl := ihl (isFactor_trans hf.1 hfac)
    have hr := ihr (isFactor_trans hf.2.1 hfac)
    change (mergeSlopes ((l.expand ++ r.expand).map (·.logSlope))).length ≤ _
    rw [List.map_append]; simp [SegBlock.size]; omega

/-- Helper: if `dropTrailZero l` ends with a non-zero slope and `AdjacentDistinct (l.map logSlope)`,
    then `l` equals EITHER `dropTrailZero l` OR `dropTrailZero l ++ [lastZero]`. -/
theorem dropTrailZero_tail_cases (l : List Seg) (hadj : AdjacentDistinct (l.map (·.logSlope))) :
    l.map (·.logSlope) = (dropTrailZero l).map (·.logSlope) ∨
    l.map (·.logSlope) = (dropTrailZero l).map (·.logSlope) ++ [0] := by
  induction l with
  | nil => left; rfl
  | cons x xs ih =>
    have hadj_xs : AdjacentDistinct (xs.map (·.logSlope)) := by
      cases xs with | nil => trivial | cons _ _ => exact hadj.2
    have hrec := ih hadj_xs
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at hrec; simp only [List.map_nil, List.nil_append] at hrec
      rcases hrec with hxs_nil | hxs_z
      · have hxs_empty : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hxs_nil
        subst hxs_empty
        by_cases h0 : x.logSlope = 0
        · right; simp [h0]
        · left; simp [h0]
      · -- `xs.map logSlope = [0]`, so `x.logSlope ≠ 0` by `hadj`!
        have hxne : x.logSlope ≠ 0 := by
          cases xs with
          | nil => simp at hxs_z
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at hxs_z
            have h1 : x.logSlope ≠ y.logSlope := hadj.1
            omega
        right; simp [hxne, hxs_z]
    | cons y ys =>
      rw [hd] at hrec
      rcases hrec with h1 | h2
      · left; simp [h1]
      · right; simp [h2]

/-- **`[证伪]` + `[机证]` PILLAR 1A CROWN JEWEL — COMPLETE EXPONENTIAL REFUTATION OF FLAT PERIODIC-BLOCK `SegBlock` (`HasPSlpBound`)!**
    For EVERY `k : Nat` and EVERY flat `B : SegBlock` representing `rulerFF k ∈ [F, F]` (`B.toPA = rulerFF k`,
    even allowing arbitrary unsimplified duplicate slopes and nested `affineRepeat`s!),
      `3 * (2^k - 1) ≤ 4 * B.size`!
    Consequently, flat `SegBlock` (`HasPSlpBound`) CANNOT compress `rulerFF k` within ANY polynomial `C * (k + 1)^d`! -/
theorem theorem_flat_segBlock_refuted_by_rulerFF :
    (∀ k : Nat, ∀ B : SegBlock, B.toPA = rulerFF k → 3 * (2 ^ k - 1) ≤ 4 * B.size) ∧
    (¬ ∃ C d : Nat, ∀ k : Nat, HasPSlpBound (rulerFF k) (C * (k + 1) ^ d)) := by
  have hlb : ∀ k : Nat, ∀ B : SegBlock, B.toPA = rulerFF k → 3 * (2 ^ k - 1) ≤ 4 * B.size := by
    intro k B hto
    have hsegs : simplifySegs B.expand = rulerSegs k := congrArg PAHomeo.segs hto
    have hcases := dropTrailZero_tail_cases (mergeAdj B.expand) (mergeAdj_adjDistinct B.expand)
    change (mergeAdj B.expand).map (·.logSlope) = (simplifySegs B.expand).map (·.logSlope) ∨
           (mergeAdj B.expand).map (·.logSlope) = (simplifySegs B.expand).map (·.logSlope) ++ [0] at hcases
    rw [mergeAdj_map_logSlope, hsegs] at hcases
    -- Both `rulerSlopes k` and `rulerSlopes k ++ [0]` are EXACT prefixes (factors!) of `rulerSlopes (k + 1)`!
    have hpref : rulerSlopes (k + 1) = rulerSlopes k ++ [0, ((k + 1 : Nat) : Int), -((k + 1 : Nat) : Int)] ++ rulerSlopes k := by
      unfold rulerSlopes rulerSegs
      simp [rulerSeq, expandRulerBumps_append, expandRulerBumps, rulerBump, List.append_assoc]
    have hfac : IsFactor (mergeSlopes (B.expand.map (·.logSlope))) (rulerSlopes (k + 1)) := by
      rcases hcases with h1 | h2
      · rw [h1]; exact ⟨[], [0, ((k + 1 : Nat) : Int), -((k + 1 : Nat) : Int)] ++ rulerSlopes k, by rw [hpref]; simp [rulerSlopes, List.append_assoc]⟩
      · rw [h2]; exact ⟨[], [((k + 1 : Nat) : Int), -((k + 1 : Nat) : Int)] ++ rulerSlopes k, by rw [hpref]; simp [rulerSlopes, List.append_assoc]⟩
    have hcap := theorem_segBlock_ruler_linear_cap (k + 1) B hfac
    have hlen_ge : 3 * (2 ^ k - 1) ≤ (mergeSlopes (B.expand.map (·.logSlope))).length := by
      have hrlen : (rulerSlopes k).length = 3 * (2 ^ k - 1) := by
        unfold rulerSlopes; rw [List.length_map, rulerSegs_length]
      rcases hcases with h1 | h2
      · rw [h1]; change 3 * (2 ^ k - 1) ≤ (rulerSlopes k).length; omega
      · rw [h2, List.length_append]; change 3 * (2 ^ k - 1) ≤ (rulerSlopes k).length + 1; omega
    omega
  refine ⟨hlb, ?_⟩
  rintro ⟨C, d, hbound⟩
  rcases pow2_beats_poly (2 * C + 4) d with ⟨k, hk⟩
  rcases hbound k with ⟨B, hto, hsz⟩
  have h1 := hlb k B hto
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hmul : 4 * (C * (k + 1) ^ d) ≤ 2 * ((2 * C + 4) * (k + 1) ^ d) := by
    have hle : 4 * C ≤ 2 * (2 * C + 4) := by omega
    have := Nat.mul_le_mul_right ((k + 1) ^ d) hle
    rw [Nat.mul_assoc, Nat.mul_assoc] at this; exact this
  -- Note `3 * (2^k - 1) ≤ 4 * B.size ≤ 4 * (C * (k+1)^d) ≤ 2 * (2C + 4) * (k+1)^d < 2 * 2^k` -> contradiction for `k ≥ 2`!
  -- Actually `k = (d+1) * (2C+4+d+2+2) ≥ 8`, so `2^k ≥ 256` and `3*(2^k - 1) > 2 * 2^k`!
  have hk_big : 4 ≤ 2 ^ k := by
    have : 1 ≤ (k + 1) ^ d := Nat.one_le_pow d (k + 1) (by omega)
    have : 4 ≤ (2 * C + 4) * (k + 1) ^ d := by
      have h4 := Nat.mul_le_mul_right ((k + 1) ^ d) (show 4 ≤ 2 * C + 4 by omega)
      omega
    omega
  omega


/-! ============================================================================
    PART 2 (PILLAR 1B — `[机证]`):
    FULL HIERARCHICAL `SegSLP` (DAG OF PIECEWISE-AFFINE SEGMENT BLOCKS),
    LINEAR COMPRESSION OF `rulerFF k` & `fibFF k`, EXACT SOUND `O(size · log maxReps)`
    `DetPolyRAM` POINT EVALUATOR & COMPARATOR, AND CONSTRUCTIVE ZERO-`Classical.choice`
    QUOTIENT UPGRADE (`dd_amp_quot_gram ≤ O(log u) + PolyGramBaseBound ⇒ DetPolyRAM`)
    ============================================================================ -/

/-! ### 2A. `DyadPos` Algebraic Identities & Exact `evalPtAux` Splitting / Simplification Laws -/

theorem DyadPos.scale_zero (d : DyadPos) : d.scale 0 = d := by
  cases d; simp [DyadPos.scale]

theorem DyadPos.scale_add_exp (d : DyadPos) (s1 s2 : Int) :
    (d.scale s1).scale s2 = d.scale (s1 + s2) := by
  cases d; simp [DyadPos.scale, Int.add_assoc]

theorem DyadPos.add_comm (a b : DyadPos) : a.add b = b.add a :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv a b)
    (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.add_eqv b a))))

theorem DyadPos.add_assoc (a b c : DyadPos) : (a.add b).add c = a.add (b.add c) :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv _ _)
    (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv _ _) (DyadInt.eqv_refl _))
      (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))
          (DyadInt.eqv_symm (DyadPos.add_eqv _ _))))))

theorem DyadPos.scale_add (a b : DyadPos) (s : Int) :
    (a.add b).scale s = (a.scale s).add (b.scale s) := by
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

theorem DyadPos.cmp_scale (a b : DyadPos) (s : Int) : (a.scale s).cmp (b.scale s) = a.cmp b := by
  cases h : a.cmp b with
  | eq =>
    have heq := (DyadPos.cmp_eq_iff a b).mp h; subst heq; exact (DyadPos.cmp_eq_iff _ _).mpr rfl
  | lt =>
    exact (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr
      (DyadInt.scale_lt s ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h))
  | gt =>
    exact (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr
      (DyadInt.scale_lt s ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h))

theorem DyadPos.sub_scale {a b : DyadPos} (h : a.cmp b = .gt) (s : Int) :
    (a.scale s).sub (b.scale s) = (a.sub b).scale s := by
  have hs : (a.scale s).cmp (b.scale s) = .gt := by rw [DyadPos.cmp_scale, h]
  apply DyadPos.eq_of_eqv
  have h1 := DyadPos.cmp_gt_sub_eqv hs
  have h2 := DyadPos.cmp_gt_sub_eqv h
  refine DyadInt.eqv_trans h1 (DyadInt.eqv_symm ?_)
  change ((DyadInt.ofDyadPos (a.sub b)).scale s).eqv _
  exact DyadInt.eqv_trans (DyadInt.scale_congr s h2) (DyadInt.scale_add_eqv _ _ s)

theorem DyadPos.cmp_lt_add_right (a b : DyadPos) : a.cmp (a.add b) = .lt := by
  rw [DyadPos.cmp_lt_iff_dyadInt_lt]
  have h1 := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) (DyadInt.zero_lt_ofDyadPos b)
  exact DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_symm (DyadPos.add_eqv a b)) h1

theorem DyadPos.cmp_gt_add_left (a b : DyadPos) : (a.add b).cmp a = .gt := by
  rw [DyadPos.cmp_gt_iff_dyadInt_lt]
  exact (DyadPos.cmp_lt_iff_dyadInt_lt a (a.add b)).mp (DyadPos.cmp_lt_add_right a b)

theorem DyadPos.add_sub_left (a b : DyadPos) : (a.add b).sub a = b := by
  apply DyadPos.eq_of_eqv
  have hsub := DyadPos.cmp_gt_sub_eqv (DyadPos.cmp_gt_add_left a b)
  refine DyadInt.eqv_trans hsub ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv a b) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  exact DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv _)) (DyadInt.add_zero_right_eqv _)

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
    symm; apply (DyadPos.cmp_eq_iff _ _).mpr
    rw [← hxa, heq, DyadPos.add_comm]
  | lt =>
    symm; rw [DyadPos.cmp_lt_iff_dyadInt_lt]
    have hlt := (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hc
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) hlt
    have hl : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr hl (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hadd
  | gt =>
    symm; rw [DyadPos.cmp_gt_iff_dyadInt_lt]
    have hlt := (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hc
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) hlt
    have hr : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hr hadd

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

def optAddPos (a b : Option DyadPos) : Option DyadPos :=
  match a with
  | none => b
  | some x =>
    match b with
    | none => some x
    | some y => some (x.add y)

def optAddRight (a : Option DyadPos) (b : DyadPos) : DyadPos :=
  match a with
  | none => b
  | some x => x.add b

def optScalePos (s : Int) : Option DyadPos → Option DyadPos
  | none => none
  | some d => some (d.scale s)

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

theorem evalPtAux_yAcc_eq (segs : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux segs x yAcc = optAddRight yAcc (evalPtAux segs x none) := by
  apply DyadPos.eq_of_eqv
  have hsh := evalPtAux_yAcc_shift segs x yAcc
  cases yAcc with
  | none => exact DyadInt.eqv_trans hsh (DyadInt.add_zero_left_eqv _)
  | some y => exact DyadInt.eqv_trans hsh (DyadInt.eqv_symm (DyadPos.add_eqv y _))

/-- Exact same-slope segment merge invariance of `evalPtAux` (powers BOTH `simplifySegs` AND `comp` soundness!). -/
theorem evalPtAux_same_slope_merge (dx1 dx2 : DyadPos) (s : Int) (rest : List Seg)
    (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (⟨dx1.add dx2, s⟩ :: rest) x yAcc =
    evalPtAux (⟨dx1, s⟩ :: ⟨dx2, s⟩ :: rest) x yAcc := by
  unfold evalPtAux
  cases hc1 : DyadPos.cmp x dx1 with
  | lt =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt := by
      rw [DyadPos.cmp_lt_iff_dyadInt_lt]
      exact DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt x dx1).mp hc1)
        ((DyadPos.cmp_lt_iff_dyadInt_lt dx1 (dx1.add dx2)).mp (DyadPos.cmp_lt_add_right dx1 dx2))
    rw [hlt_tot]
  | eq =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt := by
      rw [DyadPos.cmp_lt_iff_dyadInt_lt]
      exact DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1)) (DyadInt.eqv_refl _)
        ((DyadPos.cmp_lt_iff_dyadInt_lt dx1 (dx1.add dx2)).mp (DyadPos.cmp_lt_add_right dx1 dx2))
    rw [hlt_tot]
  | gt =>
    dsimp only
    rw [← DyadPos.cmp_sub_iff hc1]
    conv => rhs; unfold evalPtAux
    cases hc2 : (x.sub dx1).cmp dx2 with
    | lt | eq =>
      dsimp only
      have hsub_add : (dx1.scale s).add ((x.sub dx1).scale s) = x.scale s := by
        rw [← DyadPos.scale_add, DyadPos.add_comm, DyadPos.sub_add_cancel hc1]
      cases yAcc with
      | none => exact hsub_add.symm
      | some y => dsimp only; rw [DyadPos.add_assoc, hsub_add]
    | gt =>
      dsimp only
      rw [DyadPos.sub_sub_eq_sub_add hc1 hc2, DyadPos.scale_add]
      cases yAcc with
      | none => rfl
      | some y => dsimp only; rw [DyadPos.add_assoc]

theorem evalPtAux_mergeAdjAux (cur : Seg) (rest : List Seg) :
    ∀ x yAcc, evalPtAux (mergeAdjAux cur rest) x yAcc = evalPtAux (cur :: rest) x yAcc := by
  induction rest generalizing cur with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro x yAcc; unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h, ih ⟨cur.dx.add y.dx, cur.logSlope⟩ x yAcc]
      cases cur; cases y; dsimp only at h; subst h
      exact evalPtAux_same_slope_merge _ _ _ ys x yAcc
    · rw [if_neg h]; unfold evalPtAux
      cases DyadPos.cmp x cur.dx with
      | lt | eq => rfl
      | gt => exact ih y (x.sub cur.dx) _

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
      have hnil : ∀ u acc, evalPtAux rest u acc = evalPtAux [] u acc := fun u acc => by
        rw [← ih u acc, hd]
      by_cases h0 : s.logSlope = 0
      · simp only [h0, ↓reduceIte]
        have htriv : evalPtAux (s :: rest) x yAcc = optAddRight yAcc x := by
          unfold evalPtAux
          cases hc : DyadPos.cmp x s.dx with
          | lt | eq =>
            dsimp only; rw [h0, DyadPos.scale_zero]; cases yAcc <;> rfl
          | gt =>
            dsimp only; rw [hnil, h0, DyadPos.scale_zero]; unfold evalPtAux
            cases yAcc with
            | none => dsimp only; rw [DyadPos.add_comm, DyadPos.sub_add_cancel hc]; rfl
            | some y => dsimp only; rw [DyadPos.add_assoc, DyadPos.add_comm s.dx, DyadPos.sub_add_cancel hc]; rfl
        rw [htriv]; unfold evalPtAux; cases yAcc <;> rfl
      · simp only [h0, ↓reduceIte]; unfold evalPtAux
        cases DyadPos.cmp x s.dx with
        | lt | eq => rfl
        | gt => exact (hnil (x.sub s.dx) _).symm
    | cons y ys =>
      unfold evalPtAux
      cases DyadPos.cmp x s.dx with
      | lt | eq => rfl
      | gt => dsimp only; rw [← hd, ih]

theorem theorem_evalPtAux_simplifySegs (l : List Seg) (x : DyadPos) :
    evalPtAux (simplifySegs l) x none = evalPtAux l x none := by
  unfold simplifySegs; rw [evalPtAux_dropTrailZero, evalPtAux_mergeAdj]

/-- Exact total domain width & total codomain height of a raw segment list. -/
def segsOptWidth : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some s.dx) (segsOptWidth rest)

def segsOptHeight : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some (s.dx.scale s.logSlope)) (segsOptHeight rest)

theorem segsOptWidth_append (l1 l2 : List Seg) :
    segsOptWidth (l1 ++ l2) = optAddPos (segsOptWidth l1) (segsOptWidth l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp [segsOptWidth, ih, optAddPos_assoc]

theorem segsOptHeight_append (l1 l2 : List Seg) :
    segsOptHeight (l1 ++ l2) = optAddPos (segsOptHeight l1) (segsOptHeight l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp [segsOptHeight, ih, optAddPos_assoc]

theorem segsOptWidth_shiftSegs (da db : Int) (l : List Seg) :
    segsOptWidth (shiftSegs da db l) = optScalePos da (segsOptWidth l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    unfold shiftSegs segsOptWidth; simp only [List.map_cons]
    change optAddPos (some (s.dx.scale da)) (segsOptWidth (shiftSegs da db rest)) = _
    rw [ih, optScalePos_add]; rfl

theorem segsOptHeight_shiftSegs (da db : Int) (l : List Seg) :
    segsOptHeight (shiftSegs da db l) = optScalePos (da + db) (segsOptHeight l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    unfold shiftSegs segsOptHeight; simp only [List.map_cons]
    change optAddPos (some ((s.dx.scale da).scale (s.logSlope + db))) (segsOptHeight (shiftSegs da db rest)) = _
    rw [ih, optScalePos_add]
    congr 1; simp only [optScalePos]; congr 1
    rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega

theorem segsOptWidth_none_iff (l : List Seg) : segsOptWidth l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptWidth]
  | cons s rest =>
    simp only [segsOptWidth, reduceCtorEq, iff_false]
    cases segsOptWidth rest <;> simp [optAddPos]

theorem segsOptHeight_none_iff (l : List Seg) : segsOptHeight l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptHeight]
  | cons s rest =>
    simp only [segsOptHeight, reduceCtorEq, iff_false]
    cases segsOptHeight rest <;> simp [optAddPos]

/-- Exact segment-list concatenation splitting theorem for `evalPtAux`! -/
theorem evalPtAux_append_split (l1 l2 : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      match segsOptWidth l1 with
      | none => evalPtAux (l1 ++ l2) x yAcc = evalPtAux l2 x yAcc
      | some w1 =>
        match x.cmp w1 with
        | .gt => evalPtAux (l1 ++ l2) x yAcc = evalPtAux l2 (x.sub w1) (optAddPos yAcc (segsOptHeight l1))
        | _   => evalPtAux (l1 ++ l2) x yAcc = evalPtAux l1 x yAcc := by
  induction l1 with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x yAcc
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr
      subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos, List.singleton_append]
      cases hc : x.cmp s.dx with
      | lt | eq => dsimp only; unfold evalPtAux; rw [hc]
      | gt => dsimp only; (conv => lhs; unfold evalPtAux); rw [hc]
    | some wr =>
      have hne : rest ≠ [] := fun h => by rw [h] at hr; cases hr
      cases hhr : segsOptHeight rest with
      | none => exact absurd ((segsOptHeight_none_iff rest).mp hhr) hne
      | some hr_val =>
        have hw_eq : segsOptWidth (s :: rest) = some (s.dx.add wr) := by
          simp [segsOptWidth, hr, optAddPos]
        have hh_eq : segsOptHeight (s :: rest) = some ((s.dx.scale s.logSlope).add hr_val) := by
          simp [segsOptHeight, hhr, optAddPos]
        rw [hw_eq, hh_eq]; dsimp only
        cases hc1 : x.cmp s.dx with
        | lt =>
          have hlt_tot : x.cmp (s.dx.add wr) = .lt := by
            rw [DyadPos.cmp_lt_iff_dyadInt_lt]
            exact DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt x s.dx).mp hc1)
              ((DyadPos.cmp_lt_iff_dyadInt_lt s.dx (s.dx.add wr)).mp (DyadPos.cmp_lt_add_right s.dx wr))
          rw [hlt_tot]; dsimp only
          simp only [List.cons_append, evalPtAux, hc1]
        | eq =>
          have hlt_tot : x.cmp (s.dx.add wr) = .lt := by
            rw [DyadPos.cmp_lt_iff_dyadInt_lt]
            exact DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1)) (DyadInt.eqv_refl _)
              ((DyadPos.cmp_lt_iff_dyadInt_lt s.dx (s.dx.add wr)).mp (DyadPos.cmp_lt_add_right s.dx wr))
          rw [hlt_tot]; dsimp only
          simp only [List.cons_append, evalPtAux, hc1]
        | gt =>
          have hsub_cmp := DyadPos.cmp_sub_iff (b := wr) hc1
          rw [← hsub_cmp]
          have hrec := ih (x.sub s.dx) (optAddPos yAcc (some (s.dx.scale s.logSlope)))
          rw [hr, hhr] at hrec; dsimp only at hrec
          cases hc2 : (x.sub s.dx).cmp wr with
          | lt | eq =>
            rw [hc2] at hrec; dsimp only at hrec ⊢
            simp only [List.cons_append]; unfold evalPtAux; rw [hc1]; dsimp only
            cases yAcc <;> exact hrec
          | gt =>
            rw [hc2] at hrec; dsimp only at hrec ⊢
            simp only [List.cons_append]; conv => lhs; unfold evalPtAux; rw [hc1]; dsimp only
            rw [← DyadPos.sub_sub_eq_sub_add hc1 hc2]
            cases yAcc <;> simpa [optAddPos, DyadPos.add_assoc] using hrec

theorem evalPtAux_shiftSegs_of_le (da db : Int) (l : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos) (w : DyadPos),
      segsOptWidth l = some w → x.cmp (w.scale da) ≠ .gt →
      evalPtAux (shiftSegs da db l) x yAcc =
      optAddRight yAcc ((evalPtAux l (x.scale (-da)) none).scale (da + db)) := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro x yAcc w hw hle
    have hcmp_s : x.cmp (s.dx.scale da) = (x.scale (-da)).cmp s.dx := by
      rw [← DyadPos.cmp_scale x (s.dx.scale da) (-da), DyadPos.scale_add_exp]
      have h0 : da + -da = 0 := by omega
      rw [h0, DyadPos.scale_zero]
    change evalPtAux (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) x yAcc = _
    conv => lhs; unfold evalPtAux
    rw [hcmp_s]
    cases hc : (x.scale (-da)).cmp s.dx with
    | lt | eq =>
      dsimp only
      have hsc : x.scale (s.logSlope + db) = ((x.scale (-da)).scale s.logSlope).scale (da + db) := by
        rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
      conv => rhs; arg 2; arg 1; unfold evalPtAux; rw [hc]
      rw [hsc]; cases yAcc <;> rfl
    | gt =>
      dsimp only
      cases hr : segsOptWidth rest with
      | none =>
        exfalso
        simp only [segsOptWidth, hr, optAddPos, Option.some.injEq] at hw
        subst hw; rw [← hcmp_s] at hc; exact hle hc
      | some wr =>
        simp only [segsOptWidth, hr, optAddPos, Option.some.injEq] at hw
        subst hw
        have hgt_da : x.cmp (s.dx.scale da) = .gt := by rw [hcmp_s, hc]
        have hle_rest : (x.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hgt_da, ← DyadPos.scale_add]; exact hle
        have hsub_sc : (x.sub (s.dx.scale da)).scale (-da) = (x.scale (-da)).sub s.dx := by
          rw [← DyadPos.sub_scale hgt_da (-da), DyadPos.scale_add_exp]
          have h0 : da + -da = 0 := by omega
          rw [h0, DyadPos.scale_zero]
        have hrec := ih (x.sub (s.dx.scale da))
          (match yAcc with | none => some ((s.dx.scale da).scale (s.logSlope + db)) | some y => some (y.add ((s.dx.scale da).scale (s.logSlope + db))))
          wr hr hle_rest
        rw [hrec, hsub_sc]
        conv => rhs; arg 2; arg 1; unfold evalPtAux; simp only [hc]
        rw [evalPtAux_yAcc_eq rest ((x.scale (-da)).sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp]
        have heq : da + (s.logSlope + db) = s.logSlope + (da + db) := by omega
        rw [heq]
        cases yAcc with
        | none => rfl
        | some y => simp [DyadPos.add_assoc]

/-! ### 2B. Exact Binary-Lifting Geometric Series `dyadGeomSum` & `findGeomCopy` (`O(log2(reps + 1))`!) -/

/-- Specification of geometric sum `w · (1 + 2^step + ... + 2^{(n-1)·step})`. -/
def geomSumSpec (w : DyadPos) (step : Int) : Nat → Option DyadPos
  | 0 => none
  | n + 1 => optAddPos (geomSumSpec w step n) (some (w.scale ((n : Int) * step)))

theorem geomSumSpec_add (w : DyadPos) (step : Int) (m k : Nat) :
    geomSumSpec w step (m + k) =
    optAddPos (geomSumSpec w step m) (optScalePos ((m : Int) * step) (geomSumSpec w step k)) := by
  induction k with
  | zero => simp [geomSumSpec, optScalePos, optAddPos_none_right]
  | succ k ih =>
    rw [← Nat.add_assoc]
    change optAddPos (geomSumSpec w step (m + k)) (some (w.scale (((m + k : Nat) : Int) * step))) =
           optAddPos (geomSumSpec w step m) (optScalePos ((m : Int) * step) (optAddPos (geomSumSpec w step k) (some (w.scale ((k : Int) * step)))))
    rw [ih, optScalePos_add, optAddPos_assoc]; congr 1
    simp only [optScalePos, DyadPos.scale_add_exp]; congr 1; congr 1
    rw [Int.natCast_add, Int.add_mul, Int.add_comm]

theorem geomSumSpec_scale (w : DyadPos) (step s : Int) (n : Nat) :
    geomSumSpec (w.scale s) step n = optScalePos s (geomSumSpec w step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold geomSumSpec; rw [ih, optScalePos_add]; congr 1
    simp only [optScalePos]; congr 1
    rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega

theorem geomSumSpec_some_of_pos (w : DyadPos) (step : Int) {n : Nat} (hn : 1 ≤ n) :
    ∃ d : DyadPos, geomSumSpec w step n = some d := by
  cases n with
  | zero => omega
  | succ m =>
    unfold geomSumSpec
    cases geomSumSpec w step m with
    | none => exact ⟨_, rfl⟩
    | some prev => exact ⟨_, rfl⟩

/-- Exact `2^j`-copy geometric sum computed in `j` additions (`O(j)`!). -/
def pow2GeomSum (w : DyadPos) (step : Int) : Nat → DyadPos
  | 0 => w
  | j + 1 =>
    let p := pow2GeomSum w step j
    p.add (p.scale (((2 ^ j : Nat) : Int) * step))

theorem pow2GeomSum_eq_spec (w : DyadPos) (step : Int) (j : Nat) :
    some (pow2GeomSum w step j) = geomSumSpec w step (2 ^ j) := by
  induction j with
  | zero => simp [pow2GeomSum, geomSumSpec, DyadPos.scale_zero, optAddPos]
  | succ j ih =>
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [h2, geomSumSpec_add, ← ih]; rfl

/-- Exact `O(log2(n + 1))` binary geometric sum via bit-decomposition of `n`. -/
def dyadGeomSumAux (w : DyadPos) (step : Int) : Nat → Nat → DyadPos → Nat → Option DyadPos
  | 0, _, _, _ => none
  | fuel + 1, n, curPow, curShift =>
    if n = 0 then none
    else
      let rest := dyadGeomSumAux w step fuel (n / 2) (curPow.add (curPow.scale ((curShift : Int) * step))) (2 * curShift)
      if n % 2 = 1 then
        optAddPos (some curPow) (optScalePos ((curShift : Int) * step) rest)
      else
        rest

def dyadGeomSum (w : DyadPos) (step : Int) (n : Nat) : Option DyadPos :=
  dyadGeomSumAux w step (log2Nat n + 2) n w 1

theorem dyadGeomSumAux_eq_spec (w : DyadPos) (step : Int) (fuel : Nat) :
    ∀ (n j : Nat), log2Nat n + 1 ≤ fuel →
      dyadGeomSumAux w step fuel n (pow2GeomSum w step j) (2 ^ j) =
      geomSumSpec w step (n * 2 ^ j) := by
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro n j hfl
    unfold dyadGeomSumAux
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
        rw [hnext_pow, hnext_2, hzero]
        simp only [Nat.one_mul, ↓reduceIte, optScalePos, optAddPos_none_right]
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
  have h := dyadGeomSumAux_eq_spec w step (log2Nat n + 2) n 0 (by omega)
  simpa [pow2GeomSum] using h

/-- Exact width & height of `expandAffineRepeatAux` and `expandGeomRunAux` match `geomSumSpec`! -/
theorem segsOptWidth_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptWidth (expandAffineRepeatAux base a b j n) =
    match segsOptWidth base with
    | none => none
    | some w => optScalePos ((j : Int) * a) (geomSumSpec w a n) := by
  induction n generalizing j with
  | zero => cases segsOptWidth base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    rw [segsOptWidth_append, segsOptWidth_shiftSegs, ih (j + 1)]
    cases hw : segsOptWidth base with
    | none => rfl
    | some w =>
      dsimp only
      rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]
      congr 1
      · simp [geomSumSpec, DyadPos.scale_zero, optAddPos, optScalePos]
      · cases hg : geomSumSpec w a n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1
          rw [DyadPos.scale_add_exp]; congr 1
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem segsOptHeight_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptHeight (expandAffineRepeatAux base a b j n) =
    match segsOptHeight base with
    | none => none
    | some h => optScalePos ((j : Int) * (a + b)) (geomSumSpec h (a + b) n) := by
  induction n generalizing j with
  | zero => cases segsOptHeight base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    rw [segsOptHeight_append, segsOptHeight_shiftSegs, ih (j + 1)]
    cases hh : segsOptHeight base with
    | none => rfl
    | some h =>
      dsimp only
      rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]
      congr 1
      · simp only [geomSumSpec, optAddPos, optScalePos, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero]
        congr 2; rw [Int.mul_add]
      · cases hg : geomSumSpec h (a + b) n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1
          rw [DyadPos.scale_add_exp]; congr 1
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
    rw [ih (j + 1), List.append_assoc]
    have hjm : j + 1 + m = j + (m + 1) := by omega
    rw [hjm]

/-- Exact `O(log2(reps + 1))` binary-lifting search for the unique copy `k < reps` containing `x`!
    Returns `(k, xRem_in_copy_k, yAcc_after_first_k_copies)` in strictly `O(log2(reps + 1))` steps! -/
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
      | _ =>
        liftCopyAux a b reps rest kAcc xRem yAcc
    else
      liftCopyAux a b reps rest kAcc xRem yAcc

def findGeomCopy (w h : DyadPos) (a b : Int) (reps : Nat) (x : DyadPos) (yAcc : Option DyadPos) :
    Nat × DyadPos × Option DyadPos :=
  liftCopyAux a b reps (buildPow2Table w h a b (log2Nat reps + 1)) 0 x yAcc

theorem pow2_log2Nat_succ_gt (n : Nat) : n < 2 ^ (log2Nat n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · cases n with
      | zero => simp [log2Nat_zero]
      | succ m =>
        cases m with | zero => simp [log2Nat_one] | succ _ => omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_step hge]
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / 2) hlt
      have hp : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        rw [show 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 by omega, Nat.pow_succ]; omega
      rw [hp]; omega

/-- Exact soundness of binary-lifting `liftCopyAux`: finds the UNIQUE `k < reps` and exact `(xRem, yAcc)`! -/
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
    have hsplit : reps - kAcc = 1 + (reps - kAcc - 1) := by omega
    rw [hsplit, expandAffineRepeatAux_split]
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
      have hbh_spec : some ((pow2GeomSum h (a + b) j).scale ((kAcc : Int) * (a + b))) =
                      geomSumSpec (h.scale ((kAcc : Int) * (a + b))) (a + b) (2 ^ j) := by
        rw [geomSumSpec_scale, ← pow2GeomSum_eq_spec h (a + b) j]; rfl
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
          intro d hd
          rw [DyadPos.cmp_sub_iff hcmp]
          have hmin_sum : min (reps - kAcc) (2 ^ (j + 1)) = 2 ^ j + min (reps - (kAcc + 2 ^ j)) (2 ^ j) := by
            rw [Nat.pow_succ]; omega
          have htot : geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ (j + 1))) =
                      some (((pow2GeomSum w a j).scale ((kAcc : Int) * a)).add d) := by
            rw [hmin_sum, geomSumSpec_add, ← hbw_spec, ← geomSumSpec_scale, DyadPos.scale_add_exp]
            have hexp : (kAcc : Int) * a + ((2 ^ j : Nat) : Int) * a = ((kAcc + 2 ^ j : Nat) : Int) * a := by
              rw [Int.natCast_add, Int.add_mul]
            rw [hexp, hd]; rfl
          exact hbound _ htot
        have hrec := ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a)))
          (optAddPos yAcc (some ((pow2GeomSum h (a + b) j).scale ((kAcc : Int) * (a + b)))))
          hfit hle_next
        refine ⟨hrec.1, hrec.2.1, fun base hw hh => ?_⟩
        have hsplit : reps - kAcc = 2 ^ j + (reps - (kAcc + 2 ^ j)) := by omega
        rw [hsplit, expandAffineRepeatAux_split]
        have hsp := evalPtAux_append_split (expandAffineRepeatAux base a b kAcc (2 ^ j))
          (expandAffineRepeatAux base a b (kAcc + 2 ^ j) (reps - (kAcc + 2 ^ j))) xRem yAcc
        simp only [segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux, hw, hh,
                   ← pow2GeomSum_eq_spec w a j, ← pow2GeomSum_eq_spec h (a + b) j, optScalePos, hcmp] at hsp
        rw [hsp]; exact hrec.2.2 base hw hh
    · simp only [hfit, ↓reduceIte]
      have hmin_eq : min (reps - kAcc) (2 ^ j) = min (reps - kAcc) (2 ^ (j + 1)) := by
        rw [Nat.pow_succ]; omega
      exact ih kAcc xRem yAcc hlt (fun d hd => hbound d (by rwa [← hmin_eq]))

/-! ### 2C. Exact Hierarchical `SegSLP` Structure, `toPA`, `inv`/`lift`/`SegBlock` Closures, & Verified `DetPolyRAM` Evaluator (`[机证]`) -/

/-- Exact rule in a hierarchical Straight-Line Program (`SegSLP` — acyclic DAG with shared non-terminals `cat l r`,
    affine rescaling `shift c da db`, geometric runs `geomRun`, and periodic-affine blocks `affineRepeat`)! -/
inductive SegRule where
  | empty
  | single       (s : Seg)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (len : Nat)
  | shift        (child : Nat) (da : Int) (db : Int)
  | affineRepeat (child : Nat) (a : Int) (b : Int) (reps : Nat)
  | cat          (left right : Nat)
  deriving DecidableEq, Repr

def SegRule.wf (bound : Nat) : SegRule → Prop
  | .empty | .single _ | .geomRun _ _ _ _ _ => True
  | .shift c _ _ | .affineRepeat c _ _ _ => c < bound
  | .cat l r => l < bound ∧ r < bound

def SegRule.repsOf : SegRule → Nat
  | .geomRun _ _ _ _ len => len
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

def SegSLP.maxReps (G : SegSLP) : Nat :=
  G.rules.foldl (fun acc r => max acc r.repsOf) 1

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

theorem SegSLP.repsOf_le_maxReps (G : SegSLP) {i : Nat} (hi : i < G.rules.length) :
    (G.rules[i]'hi).repsOf ≤ G.maxReps :=
  foldl_max_mem G.rules 1 _ (List.getElem_mem hi)

/-- Exact fuel-indexed DAG expansion of rule `idx` in `rules`. -/
def expandRuleFuel (rules : List SegRule) : Nat → Nat → List Seg
  | 0, _ => []
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => []
    | some .empty => []
    | some (.single s) => [s]
    | some (.geomRun dx0 a s0 b len) => expandGeomRunAux dx0 a s0 b 0 len
    | some (.shift c da db) => shiftSegs da db (expandRuleFuel rules fuel c)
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
    | .affineRepeat c a b reps => expandAffineRepeatAux (expandRule rules c) a b 0 reps
    | .cat l r' => expandRule rules l ++ expandRule rules r' := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [expandRule_eq_of_wf hwf hi]
  rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]
  cases r <;> rfl

theorem expandRule_append_prefix {rules : List SegRule} (hwf : SegRulesWF rules) (extra : List SegRule) :
    ∀ idx < rules.length, expandRule (rules ++ extra) idx = expandRule rules idx := by
  intro idx hi
  have hfuel : ∀ f idx', idx' < rules.length → idx' < f →
      expandRuleFuel (rules ++ extra) f idx' = expandRuleFuel rules f idx' := by
    intro f; induction f with
    | zero => intro _ _ h; omega
    | succ f ihf =>
      intro idx' hi' hf'
      unfold expandRuleFuel
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      have hrwf := hwf idx' hi'
      cases hr : rules[idx']'hi' with
      | empty | single _ | geomRun _ _ _ _ _ => rfl
      | shift c da db =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (shiftSegs da db) (ihf c (by omega) (by omega))
      | affineRepeat c a b reps =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ihf c (by omega) (by omega))
      | cat l r =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        rw [ihf l (by omega) (by omega), ihf r (by omega) (by omega)]
  exact hfuel (idx + 1) idx hi (by omega)

def SegSLP.expand (G : SegSLP) : List Seg := expandRule G.rules G.root

def SegSLP.toPA (G : SegSLP) : PAHomeo :=
  ⟨simplifySegs G.expand, simplifySegs_canonical _⟩

/-- Exact hierarchical `SegSLP` grammar-size bound predicate `HasSegSlpBound g k` (`P_gram(g) ≤ k`). -/
def HasSegSlpBound (g : PAHomeo) (k : Nat) : Prop :=
  ∃ G : SegSLP, G.toPA = g ∧ G.size ≤ k

/-! ### 2D. Exact Closure of `SegSLP` Under `inv`, `lift`, and Embedding of Flat `SegBlock` (`[机证]`) -/

def SegRule.inv : SegRule → SegRule
  | .empty => .empty
  | .single s => .single ⟨s.dx.scale s.logSlope, -s.logSlope⟩
  | .geomRun dx0 a s0 b len => .geomRun (dx0.scale s0) (a + b) (-s0) (-b) len
  | .shift c da db => .shift c (da + db) (-db)
  | .affineRepeat c a b reps => .affineRepeat c (a + b) (-b) reps
  | .cat l r => .cat l r

theorem SegRule.inv_wf (bound : Nat) (r : SegRule) : r.inv.wf bound ↔ r.wf bound := by
  cases r <;> simp [SegRule.inv, SegRule.wf]

theorem SegRule.inv_repsOf (r : SegRule) : r.inv.repsOf = r.repsOf := by
  cases r <;> rfl

def SegSLP.inv (G : SegSLP) : SegSLP where
  rules := G.rules.map SegRule.inv
  wf    := fun i hi => by
    have hi' : i < G.rules.length := by simpa using hi
    rw [List.getElem_map, SegRule.inv_wf]; exact G.wf i hi'
  root  := G.root
  hroot := by simpa using G.hroot

theorem invSegs_append (l1 l2 : List Seg) : invSegs (l1 ++ l2) = invSegs l1 ++ invSegs l2 :=
  List.map_append

theorem invSegs_expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    invSegs (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale s0) (a + b) (-s0) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux; simp only [invSegs, List.map_cons]
    unfold invSegs at ih; rw [ih (j + 1)]; congr 1
    unfold DyadPos.scale; dsimp only; congr 1
    · congr 1; have h1 : (j : Int) * (a + b) = (j : Int) * a + (j : Int) * b := Int.mul_add _ _ _; omega
    · have h2 : (j : Int) * (-b) = -((j : Int) * b) := Int.mul_neg _ _; omega

theorem invSegs_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    invSegs (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (invSegs base) (a + b) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    rw [invSegs_append, invSegs_shiftSegs, ih (j + 1)]
    rw [← Int.mul_add, ← Int.mul_neg]

theorem invSegs_mergeAdjAux (cur : Seg) (rest : List Seg) :
    invSegs (mergeAdjAux cur rest) =
    mergeAdjAux ⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ (invSegs rest) := by
  induction rest generalizing cur with
  | nil => rfl
  | cons y ys ih =>
    simp only [invSegs, List.map_cons, mergeAdjAux]
    by_cases h : cur.logSlope = y.logSlope
    · simp only [h, ↓reduceIte]
      have hsc : (cur.dx.add y.dx).scale y.logSlope = (cur.dx.scale y.logSlope).add (y.dx.scale y.logSlope) :=
        DyadPos.scale_add cur.dx y.dx y.logSlope
      rw [← hsc]; exact ih ⟨cur.dx.add y.dx, y.logSlope⟩
    · have hneg : ¬ (-cur.logSlope = -y.logSlope) := by omega
      simp only [h, hneg, ↓reduceIte, List.map_cons]
      exact congrArg (⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ :: ·) (ih y)

theorem invSegs_simplifySegs (l : List Seg) : invSegs (simplifySegs l) = simplifySegs (invSegs l) := by
  have hmerge : invSegs (mergeAdj l) = mergeAdj (invSegs l) := by
    cases l with | nil => rfl | cons x xs => exact invSegs_mergeAdjAux x xs
  have hdrop : ∀ xs, invSegs (dropTrailZero xs) = dropTrailZero (invSegs xs) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [invSegs, List.map_cons]; unfold dropTrailZero
      cases hd : dropTrailZero xs with
      | nil =>
        rw [hd] at ih; simp only [invSegs, List.map_nil] at ih; rw [← ih]
        by_cases h0 : x.logSlope = 0
        · simp [h0]
        · have hn0 : ¬ (-x.logSlope = 0) := by omega
          simp [h0, hn0]
      | cons y ys =>
        rw [hd] at ih; simp only [invSegs, List.map_cons] at ih; rw [← ih]; rfl
  unfold simplifySegs; rw [hdrop, hmerge]

theorem theorem_segSlp_inv_closure (G : SegSLP) :
    G.inv.toPA = G.toPA.inv ∧ G.inv.size = G.size ∧ G.inv.maxReps = G.maxReps := by
  have hexp : ∀ fuel idx, expandRuleFuel (G.rules.map SegRule.inv) fuel idx =
      invSegs (expandRuleFuel G.rules fuel idx) := by
    intro fuel; induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro idx; unfold expandRuleFuel; rw [List.getElem?_map]
      cases G.rules[idx]? with
      | none => rfl
      | some r =>
        cases r with
        | empty => rfl
        | single s => rfl
        | geomRun dx0 a s0 b len => exact (invSegs_expandGeomRunAux dx0 a s0 b 0 len).symm
        | shift c da db => simp only [Option.map, SegRule.inv, ih c, invSegs_shiftSegs]
        | affineRepeat c a b reps => simp only [Option.map, SegRule.inv, ih c, invSegs_expandAffineRepeatAux]
        | cat l r => simp only [Option.map, SegRule.inv, ih l, ih r, invSegs_append]
  have hto : G.inv.toPA = G.toPA.inv := by
    apply PAHomeo.ext
    change simplifySegs (expandRule (G.rules.map SegRule.inv) G.root) =
           simplifySegs (invSegs (simplifySegs (expandRule G.rules G.root)))
    unfold expandRule; rw [hexp, invSegs_simplifySegs]
    exact (simplifySegs_of_canonical _ (simplifySegs_canonical _)).symm
  have hmax : ∀ (l : List SegRule) (init : Nat),
      (l.map SegRule.inv).foldl (fun acc r => max acc r.repsOf) init =
      l.foldl (fun acc r => max acc r.repsOf) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons, SegRule.inv_repsOf]; exact ih _
  exact ⟨hto, List.length_map _, hmax G.rules 1⟩

theorem simplifySegs_cons_simplifySegs (x : Seg) (l : List Seg) :
    simplifySegs (x :: simplifySegs l) = simplifySegs (x :: l) := by
  have h1_aux : ∀ (xs : List Seg) (a u : Seg), mergeAdjAux a (mergeAdjAux u xs) = mergeAdjAux a (u :: xs) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons v vs ih =>
      intro a u
      change mergeAdjAux a (if u.logSlope = v.logSlope then mergeAdjAux ⟨u.dx.add v.dx, u.logSlope⟩ vs else u :: mergeAdjAux v vs) =
             (if a.logSlope = u.logSlope then mergeAdjAux ⟨a.dx.add u.dx, a.logSlope⟩ (v :: vs) else a :: mergeAdjAux u (v :: vs))
      by_cases huv : u.logSlope = v.logSlope
      · rw [if_pos huv, ih a ⟨u.dx.add v.dx, u.logSlope⟩]
        by_cases hau : a.logSlope = u.logSlope
        · rw [if_pos hau]
          change (if a.logSlope = u.logSlope then mergeAdjAux ⟨a.dx.add (u.dx.add v.dx), a.logSlope⟩ vs else _) =
                 (if a.logSlope = v.logSlope then mergeAdjAux ⟨(a.dx.add u.dx).add v.dx, a.logSlope⟩ vs else _)
          rw [if_pos hau, if_pos (by omega : a.logSlope = v.logSlope), DyadPos.add_assoc]
        · rw [if_neg hau]
          change (if a.logSlope = u.logSlope then _ else a :: mergeAdjAux ⟨u.dx.add v.dx, u.logSlope⟩ vs) =
                 a :: (if u.logSlope = v.logSlope then mergeAdjAux ⟨u.dx.add v.dx, u.logSlope⟩ vs else _)
          rw [if_neg hau, if_pos huv]
      · rw [if_neg huv]
        change (if a.logSlope = u.logSlope then mergeAdjAux ⟨a.dx.add u.dx, a.logSlope⟩ (mergeAdjAux v vs) else a :: mergeAdjAux u (mergeAdjAux v vs)) =
               (if a.logSlope = u.logSlope then mergeAdjAux ⟨a.dx.add u.dx, a.logSlope⟩ (v :: vs) else a :: mergeAdjAux u (v :: vs))
        by_cases hau : a.logSlope = u.logSlope
        · rw [if_pos hau, if_pos hau, ih ⟨a.dx.add u.dx, a.logSlope⟩ v]
        · rw [if_neg hau, if_neg hau, ih u v]
  have h1 : ∀ a xs, mergeAdjAux a (mergeAdj xs) = mergeAdjAux a xs := fun a xs => by
    cases xs with | nil => rfl | cons u us => exact h1_aux us a u
  have h2 : ∀ a xs, AdjacentDistinct (xs.map (·.logSlope)) →
      dropTrailZero (mergeAdjAux a (dropTrailZero xs)) = dropTrailZero (mergeAdjAux a xs) := by
    intro a xs hadj
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases hdy : dropTrailZero (y :: ys) with
      | nil =>
        have hys_empty : ys = [] ∧ y.logSlope = 0 := by
          unfold dropTrailZero at hdy
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy
            have hy0 : y.logSlope = 0 := by by_cases h0 : y.logSlope = 0; exact h0; simp [h0] at hdy
            cases ys with
            | nil => exact ⟨rfl, hy0⟩
            | cons z zs =>
              exfalso; have hne : y.logSlope ≠ z.logSlope := hadj.1
              unfold dropTrailZero at hys
              cases hzs : dropTrailZero zs with
              | nil =>
                rw [hzs] at hys
                by_cases h0 : z.logSlope = 0
                · omega
                · simp [h0] at hys
              | cons _ _ => rw [hzs] at hys; cases hys
          | cons _ _ => rw [hys] at hdy; cases hdy
        rcases hys_empty with ⟨rfl, hy0⟩
        change dropTrailZero [a] = dropTrailZero (if a.logSlope = y.logSlope then [⟨a.dx.add y.dx, a.logSlope⟩] else [a, y])
        by_cases hay : a.logSlope = y.logSlope
        · rw [if_pos hay]; simp [dropTrailZero, hay, hy0]
        · rw [if_neg hay]
          have ha0 : a.logSlope ≠ 0 := by omega
          simp [dropTrailZero, hy0, ha0]
      | cons w ws =>
        have hw : y = w := (dropTrailZero_head_eq hdy).symm; subst hw
        have hws : ws = dropTrailZero ys := by
          unfold dropTrailZero at hdy
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy
            by_cases h0 : y.logSlope = 0
            · simp [h0] at hdy
            · simp only [h0, ↓reduceIte] at hdy; injection hdy with _ h2'; exact h2'.symm
          | cons _ _ => rw [hys] at hdy; injection hdy with _ h2'; exact h2'.symm
        subst hws
        have hne_ys : ∀ (u : Seg) (us : List Seg), AdjacentDistinct ((u :: us).map (·.logSlope)) → mergeAdjAux u us = u :: us := by
          intro u us; induction us generalizing u with
          | nil => intro _; rfl
          | cons v vs ihv => intro ha'; unfold mergeAdjAux; rw [if_neg ha'.1]; exact congrArg (u :: ·) (ihv v ha'.2)
        have hcan_d := dropTrailZero_canonical (y :: ys) hadj; rw [hdy] at hcan_d
        have hstrip : ∀ zs : List Int, AdjacentDistinct (zs ++ [0]) → AdjacentDistinct zs := by
          intro zs; induction zs with | nil => intro _; trivial | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
        have hadj_d := hstrip _ hcan_d
        have hdrop_id : ∀ zs : List Seg, CanonicalSegs zs → dropTrailZero zs = zs := by
          intro zs; induction zs with
          | nil => intro _; rfl
          | cons u us ihu =>
            intro hc; cases us with
            | nil => unfold CanonicalSegs slopesOf AdjacentDistinct at hc; simp at hc; unfold dropTrailZero; simp [dropTrailZero, hc]
            | cons _ _ => unfold dropTrailZero; rw [ihu hc.2]
        change dropTrailZero (if a.logSlope = y.logSlope then mergeAdjAux ⟨a.dx.add y.dx, a.logSlope⟩ (dropTrailZero ys) else a :: mergeAdjAux y (dropTrailZero ys)) =
               dropTrailZero (if a.logSlope = y.logSlope then mergeAdjAux ⟨a.dx.add y.dx, a.logSlope⟩ ys else a :: mergeAdjAux y ys)
        by_cases hay : a.logSlope = y.logSlope
        · rw [if_pos hay, if_pos hay]
          rw [hne_ys ⟨a.dx.add y.dx, a.logSlope⟩ (dropTrailZero ys) (by simp only [List.map_cons, hay]; exact hadj_d),
              hne_ys ⟨a.dx.add y.dx, a.logSlope⟩ ys (by simp only [List.map_cons, hay]; exact hadj)]
          have hcan1 : CanonicalSegs (⟨a.dx.add y.dx, a.logSlope⟩ :: dropTrailZero ys) := by
            unfold CanonicalSegs slopesOf at hcan_d ⊢; simp only [List.map_cons, List.cons_append, hay] at hcan_d ⊢; exact hcan_d
          rw [hdrop_id _ hcan1]
          change _ = match dropTrailZero ys with | [] => if a.logSlope = 0 then [] else [Seg.mk (a.dx.add y.dx) a.logSlope] | zs => Seg.mk (a.dx.add y.dx) a.logSlope :: zs
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy; unfold dropTrailZero at hdy; rw [hys] at hdy
            by_cases h0 : y.logSlope = 0
            · simp [h0] at hdy
            · have ha0 : a.logSlope ≠ 0 := by omega
              simp [ha0]
          | cons _ _ => rfl
        · rw [if_neg hay, if_neg hay, hne_ys y (dropTrailZero ys) hadj_d, hne_ys y ys hadj]
          have hcan1 : CanonicalSegs (a :: y :: dropTrailZero ys) := by
            unfold CanonicalSegs slopesOf at hcan_d ⊢; simp only [List.map_cons, List.cons_append] at hcan_d ⊢; exact ⟨hay, hcan_d⟩
          rw [hdrop_id _ hcan1]
          change _ = match dropTrailZero (y :: ys) with | [] => if a.logSlope = 0 then [] else [a] | zs => a :: zs
          rw [hdy]
  unfold simplifySegs
  change dropTrailZero (mergeAdjAux x (dropTrailZero (mergeAdj l))) = dropTrailZero (mergeAdjAux x l)
  rw [h2 x (mergeAdj l) (mergeAdj_adjDistinct l), h1 x l]

def SegSLP.lift (G : SegSLP) : SegSLP where
  rules := G.rules ++ [.single ⟨DyadPos.one, 0⟩, .cat G.rules.length G.root]
  wf    := fun i hi => by
    have hlen : (G.rules ++ [SegRule.single ⟨DyadPos.one, 0⟩, SegRule.cat G.rules.length G.root]).length = G.rules.length + 2 := by simp
    by_cases h1 : i < G.rules.length
    · rw [List.getElem_append_left h1]; exact G.wf i h1
    · rw [List.getElem_append_right (by omega)]
      by_cases h2 : i = G.rules.length
      · subst h2; simp [SegRule.wf]
      · have h3 : i = G.rules.length + 1 := by omega
        subst h3; simp [SegRule.wf]; exact Nat.lt_trans G.hroot (by omega)
  root  := G.rules.length + 1
  hroot := by simp

theorem theorem_segSlp_lift_closure (G : SegSLP) :
    G.lift.toPA = G.toPA.lift ∧ G.lift.size = G.size + 2 ∧ G.lift.maxReps = G.maxReps := by
  have hto : G.lift.toPA = G.toPA.lift := by
    apply PAHomeo.ext
    change simplifySegs (expandRule G.lift.rules (G.rules.length + 1)) =
           simplifySegs (⟨DyadPos.one, 0⟩ :: simplifySegs (expandRule G.rules G.root))
    have hget_root : G.lift.rules[G.rules.length + 1]? = some (.cat G.rules.length G.root) := by
      unfold SegSLP.lift; dsimp only; rw [List.getElem?_append_right (by omega)]; simp
    rw [expandRule_eq_of_getElem? G.lift.wf hget_root]; dsimp only
    have hget_one : G.lift.rules[G.rules.length]? = some (.single ⟨DyadPos.one, 0⟩) := by
      unfold SegSLP.lift; dsimp only; rw [List.getElem?_append_right (by omega)]; simp
    have h1 : expandRule G.lift.rules G.rules.length = [⟨DyadPos.one, 0⟩] :=
      expandRule_eq_of_getElem? G.lift.wf hget_one
    have h2 : expandRule G.lift.rules G.root = expandRule G.rules G.root :=
      expandRule_append_prefix G.wf _ G.root G.hroot
    rw [h1, h2, List.singleton_append]
    exact (simplifySegs_cons_simplifySegs ⟨DyadPos.one, 0⟩ _).symm
  have hmax : G.lift.maxReps = G.maxReps := by
    unfold SegSLP.maxReps SegSLP.lift; dsimp only; rw [List.foldl_append]
    change max (max (G.rules.foldl (fun acc r => max acc r.repsOf) 1) 1) 1 = G.rules.foldl (fun acc r => max acc r.repsOf) 1
    have hge : 1 ≤ G.rules.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge G.rules 1
    rw [Nat.max_eq_left hge, Nat.max_eq_left hge]
  exact ⟨hto, by simp [SegSLP.lift, SegSLP.size], hmax⟩

/-- Exact linear embedding of EVERY flat `SegBlock` into hierarchical `SegSLP` (strict generalization!
    Drops redundant `.empty` leaves so `size ≤ 2 * B.size` for EVERY `B : SegBlock`, even with nested `.empty`!). -/
def embedSegBlockAux : SegBlock → List SegRule → List SegRule × Option Nat
  | .empty, acc => (acc, none)
  | .single s, acc => (acc ++ [.single s], some acc.length)
  | .geomRun dx0 a s0 b len, acc => (acc ++ [.geomRun dx0 a s0 b len], some acc.length)
  | .affineRepeat blk a b reps, acc =>
    match embedSegBlockAux blk acc with
    | (acc1, none) => (acc1, none)
    | (acc1, some id1) => (acc1 ++ [.affineRepeat id1 a b reps], some acc1.length)
  | .concat l r, acc =>
    match embedSegBlockAux l acc with
    | (acc1, none) => embedSegBlockAux r acc1
    | (acc1, some id1) =>
      match embedSegBlockAux r acc1 with
      | (acc2, none) => (acc2, some id1)
      | (acc2, some id2) => (acc2 ++ [.cat id1 id2], some acc2.length)

theorem embedSegBlockAux_sound (B : SegBlock) :
    ∀ acc : List SegRule, SegRulesWF acc →
      let p := embedSegBlockAux B acc
      (∃ ext, p.1 = acc ++ ext) ∧
      SegRulesWF p.1 ∧
      match p.2 with
      | none => p.1.length ≤ acc.length + 2 * B.size ∧ B.expand = []
      | some idx =>
        idx < p.1.length ∧
        1 ≤ B.size ∧
        p.1.length + 1 ≤ acc.length + 2 * B.size ∧
        expandRule p.1 idx = B.expand := by
  induction B with
  | empty =>
    intro acc hwf; simp only [embedSegBlockAux]
    exact ⟨⟨[], by simp⟩, hwf, by simp [SegBlock.size], rfl⟩
  | single s =>
    intro acc hwf; simp only [embedSegBlockAux]
    have hwf' : SegRulesWF (acc ++ [.single s]) := fun i hi => by
      by_cases h1 : i < acc.length
      · rw [List.getElem_append_left h1]; exact hwf i h1
      · rw [List.getElem_append_right (by omega)]; have : i = acc.length := by simp at hi; omega
        subst this; simp [SegRule.wf]
    refine ⟨⟨[.single s], rfl⟩, hwf', by simp, by simp [SegBlock.size], by simp [SegBlock.size], ?_⟩
    have hg : (acc ++ [.single s])[acc.length]? = some (.single s) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    exact expandRule_eq_of_getElem? hwf' hg
  | geomRun dx0 a s0 b len =>
    intro acc hwf; simp only [embedSegBlockAux]
    have hwf' : SegRulesWF (acc ++ [.geomRun dx0 a s0 b len]) := fun i hi => by
      by_cases h1 : i < acc.length
      · rw [List.getElem_append_left h1]; exact hwf i h1
      · rw [List.getElem_append_right (by omega)]; have : i = acc.length := by simp at hi; omega
        subst this; simp [SegRule.wf]
    refine ⟨⟨[.geomRun dx0 a s0 b len], rfl⟩, hwf', by simp, by simp [SegBlock.size], by simp [SegBlock.size], ?_⟩
    have hg : (acc ++ [.geomRun dx0 a s0 b len])[acc.length]? = some (.geomRun dx0 a s0 b len) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    exact expandRule_eq_of_getElem? hwf' hg
  | affineRepeat blk a b reps ih =>
    intro acc hwf
    have h1 := ih acc hwf
    generalize hres1 : embedSegBlockAux blk acc = p1 at h1 ⊢
    rcases p1 with ⟨acc1, opt1⟩
    dsimp only at h1
    rcases h1 with ⟨⟨ext1, hacc1⟩, hwf1, hopt1⟩
    simp only [embedSegBlockAux, hres1]
    cases opt1 with
    | none =>
      dsimp only at hopt1 ⊢
      rcases hopt1 with ⟨hlen1, hnil1⟩
      refine ⟨⟨ext1, hacc1⟩, hwf1, by simp [SegBlock.size]; omega, ?_⟩
      change expandAffineRepeatAux blk.expand a b 0 reps = []
      rw [hnil1]
      have hnil : ∀ j n, expandAffineRepeatAux [] a b j n = [] := by
        intro j n; induction n generalizing j with | zero => rfl | succ n ihn => simp [expandAffineRepeatAux, shiftSegs, ihn]
      exact hnil 0 reps
    | some id1 =>
      dsimp only at hopt1 ⊢
      rcases hopt1 with ⟨hid1, hpos1, hlen1, hexp1⟩
      have hwf2 : SegRulesWF (acc1 ++ [.affineRepeat id1 a b reps]) := fun i hi => by
        by_cases hlt : i < acc1.length
        · rw [List.getElem_append_left hlt]; exact hwf1 i hlt
        · rw [List.getElem_append_right (by omega)]
          have hi_eq : i = acc1.length := by simp at hi; omega
          subst hi_eq; simp [SegRule.wf]; exact hid1
      refine ⟨⟨ext1 ++ [.affineRepeat id1 a b reps], by rw [hacc1, List.append_assoc]⟩, hwf2, by simp,
              by simp [SegBlock.size], by simp [SegBlock.size]; omega, ?_⟩
      have hg : (acc1 ++ [.affineRepeat id1 a b reps])[acc1.length]? = some (.affineRepeat id1 a b reps) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [expandRule_eq_of_getElem? hwf2 hg]; dsimp only
      rw [expandRule_append_prefix hwf1 _ id1 hid1, hexp1]; rfl
  | concat l r ihl ihr =>
    intro acc hwf
    have h1 := ihl acc hwf
    generalize hres1 : embedSegBlockAux l acc = p1 at h1 ⊢
    rcases p1 with ⟨acc1, opt1⟩
    dsimp only at h1
    rcases h1 with ⟨⟨ext1, hacc1⟩, hwf1, hopt1⟩
    simp only [embedSegBlockAux, hres1]
    cases opt1 with
    | none =>
      dsimp only at hopt1 ⊢
      rcases hopt1 with ⟨hlen1, hnil1⟩
      have h2 := ihr acc1 hwf1
      generalize hres2 : embedSegBlockAux r acc1 = p2 at h2 ⊢
      rcases p2 with ⟨acc2, opt2⟩
      dsimp only at h2 ⊢
      rcases h2 with ⟨⟨ext2, hacc2⟩, hwf2, hopt2⟩
      refine ⟨⟨ext1 ++ ext2, by rw [hacc2, hacc1, List.append_assoc]⟩, hwf2, ?_⟩
      cases opt2 with
      | none =>
        dsimp only at hopt2 ⊢
        rcases hopt2 with ⟨hlen2, hnil2⟩
        exact ⟨by simp [SegBlock.size]; omega, by change l.expand ++ r.expand = []; rw [hnil1, hnil2]; rfl⟩
      | some id2 =>
        dsimp only at hopt2 ⊢
        rcases hopt2 with ⟨hid2, hpos2, hlen2, hexp2⟩
        exact ⟨hid2, by simp [SegBlock.size]; omega, by simp [SegBlock.size]; omega,
               by change expandRule acc2 id2 = l.expand ++ r.expand; rw [hnil1, hexp2]; rfl⟩
    | some id1 =>
      dsimp only at hopt1 ⊢
      rcases hopt1 with ⟨hid1, hpos1, hlen1, hexp1⟩
      have h2 := ihr acc1 hwf1
      generalize hres2 : embedSegBlockAux r acc1 = p2 at h2 ⊢
      rcases p2 with ⟨acc2, opt2⟩
      dsimp only at h2 ⊢
      rcases h2 with ⟨⟨ext2, hacc2⟩, hwf2, hopt2⟩
      have hid1' : id1 < acc2.length := by rw [hacc2]; simp at hid1 ⊢; omega
      cases opt2 with
      | none =>
        dsimp only at hopt2 ⊢
        rcases hopt2 with ⟨hlen2, hnil2⟩
        refine ⟨⟨ext1 ++ ext2, by rw [hacc2, hacc1, List.append_assoc]⟩, hwf2, hid1',
                by simp [SegBlock.size]; omega, by simp [SegBlock.size]; omega, ?_⟩
        change expandRule acc2 id1 = l.expand ++ r.expand
        rw [hacc2, expandRule_append_prefix hwf1 _ id1 hid1, hexp1, hnil2, List.append_nil]
      | some id2 =>
        dsimp only at hopt2 ⊢
        rcases hopt2 with ⟨hid2, hpos2, hlen2, hexp2⟩
        have hwf3 : SegRulesWF (acc2 ++ [.cat id1 id2]) := fun i hi => by
          by_cases hlt : i < acc2.length
          · rw [List.getElem_append_left hlt]; exact hwf2 i hlt
          · rw [List.getElem_append_right (by omega)]
            have hi_eq : i = acc2.length := by simp at hi; omega
            subst hi_eq; simp [SegRule.wf]; exact ⟨hid1', hid2⟩
        refine ⟨⟨ext1 ++ ext2 ++ [.cat id1 id2], by rw [hacc2, hacc1]; simp [List.append_assoc]⟩, hwf3, by simp,
                by simp [SegBlock.size]; omega, by simp [SegBlock.size]; omega, ?_⟩
        have hg : (acc2 ++ [.cat id1 id2])[acc2.length]? = some (.cat id1 id2) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [expandRule_eq_of_getElem? hwf3 hg]; dsimp only
        rw [expandRule_append_prefix hwf2 _ id1 hid1', expandRule_append_prefix hwf2 _ id2 hid2,
            hexp2, hacc2, expandRule_append_prefix hwf1 _ id1 hid1, hexp1]; rfl

theorem theorem_segSlp_embed_segBlock {g : PAHomeo} {k : Nat} (h : HasPSlpBound g k) :
    HasSegSlpBound g (2 * k + 1) := by
  rcases h with ⟨B, hpa, hsz⟩
  have he := embedSegBlockAux_sound B [] (fun i hi => by simp at hi)
  generalize hp : embedSegBlockAux B [] = p at he
  rcases p with ⟨rules, opt⟩
  dsimp only at he
  rcases he with ⟨_, hwf, hopt⟩
  cases opt with
  | none =>
    dsimp only at hopt
    rcases hopt with ⟨_, hnil⟩
    let G0 : SegSLP := ⟨[.empty], fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [SegRule.wf], 0, by simp⟩
    refine ⟨G0, ?_, by simp [G0, SegSLP.size]⟩
    apply PAHomeo.ext
    change simplifySegs (expandRule [.empty] 0) = g.segs
    have hpa' := congrArg PAHomeo.segs hpa
    change simplifySegs B.expand = g.segs at hpa'
    rw [hnil] at hpa'; exact hpa'
  | some root =>
    dsimp only at hopt
    rcases hopt with ⟨hroot, _, hlen, hexp⟩
    let G : SegSLP := ⟨rules, hwf, root, hroot⟩
    refine ⟨G, ?_, by simp [G, SegSLP.size] at hlen ⊢; omega⟩
    apply PAHomeo.ext
    change simplifySegs (expandRule rules root) = g.segs
    rw [hexp]; exact congrArg PAHomeo.segs hpa

/-! ### 2E. **`[机证]` EXPONENTIAL SEPARATION!** Hierarchical `SegSLP` Compresses BOTH `rulerFF k` AND `fibFF k` to STRICT LINEAR SIZE `O(k)`! -/

/-- Constructive `O(k)` hierarchical `SegSLP` for the binary-ruler Cantor `[F, F]` family `rulerFF k`!
    `size = 7 * k + 1` (vs flat `SegBlock` lower bound `≥ 3 * (2^k - 1) / 4`!). -/
def rulerFFRules : Nat → List SegRule
  | 0 => [.empty]
  | k + 1 =>
    let prev := rulerFFRules k
    let rPrev := 7 * k
    let b := 7 * k + 1
    prev ++
      [ .single ⟨⟨0, -2⟩, 0⟩
      , .single ⟨⟨0, -((k + 1 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩
      , .single ⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩
      , .cat b (b + 1)
      , .cat (b + 3) (b + 2)
      , .cat rPrev (b + 4)
      , .cat (b + 5) rPrev ]

theorem rulerFFRules_length (k : Nat) : (rulerFFRules k).length = 7 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold rulerFFRules; simp [ih]; omega

theorem rulerFFRules_wf (k : Nat) : SegRulesWF (rulerFFRules k) := by
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp [rulerFFRules] at hi; omega
    subst hi0; simp [rulerFFRules, SegRule.wf]
  | succ k ih =>
    intro i hi
    have hlen : (rulerFFRules k).length = 7 * k + 1 := rulerFFRules_length k
    have hi_bound : i < 7 * (k + 1) + 1 := by rw [← rulerFFRules_length (k + 1)]; exact hi
    by_cases hlt : i < (rulerFFRules k).length
    · change (rulerFFRules k ++ _)[i]'hi |>.wf i
      rw [List.getElem_append_left hlt]; exact ih i hlt
    · have hcases : i = 7 * k + 1 ∨ i = 7 * k + 2 ∨ i = 7 * k + 3 ∨ i = 7 * k + 4 ∨
                    i = 7 * k + 5 ∨ i = 7 * k + 6 ∨ i = 7 * k + 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change (rulerFFRules k ++ _)[7 * k + 1]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 2]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 3]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 4]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 5]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 6]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]
      · change (rulerFFRules k ++ _)[7 * k + 7]'hi |>.wf _; rw [List.getElem_append_right (by omega)]; simp [hlen, SegRule.wf]

def rulerFFSLP (k : Nat) : SegSLP :=
  ⟨rulerFFRules k, rulerFFRules_wf k, 7 * k, by rw [rulerFFRules_length]; omega⟩

theorem theorem_segSlp_compresses_rulerFF_linear (k : Nat) :
    (rulerFFSLP k).toPA = rulerFF k ∧
    (rulerFFSLP k).size = 7 * k + 1 ∧
    (rulerFFSLP k).maxReps = 1 ∧
    HasSegSlpBound (rulerFF k) (7 * k + 1) := by
  have hexp : expandRule (rulerFFRules k) (7 * k) = rulerSegs k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hwf := rulerFFRules_wf (k + 1)
      have hlen := rulerFFRules_length k
      let ext : List SegRule :=
        [ .single ⟨⟨0, -2⟩, 0⟩
        , .single ⟨⟨0, -((k + 1 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩
        , .single ⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩
        , .cat (7 * k + 1) (7 * k + 1 + 1)
        , .cat (7 * k + 1 + 3) (7 * k + 1 + 2)
        , .cat (7 * k) (7 * k + 1 + 4)
        , .cat (7 * k + 1 + 5) (7 * k) ]
      have heq_r : rulerFFRules (k + 1) = rulerFFRules k ++ ext := rfl
      have hget_ext : ∀ d, (rulerFFRules (k + 1))[7 * k + 1 + d]? = ext[d]? := fun d => by
        rw [heq_r, List.getElem?_append_right (by omega)]; congr 1; omega
      have hprev : expandRule (rulerFFRules (k + 1)) (7 * k) = rulerSegs k := by
        rw [heq_r, expandRule_append_prefix (rulerFFRules_wf k) ext (7 * k) (by omega), ih]
      have hs0 : expandRule (rulerFFRules (k + 1)) (7 * k + 1) = [⟨⟨0, -2⟩, 0⟩] :=
        expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 0)
      have hs1 : expandRule (rulerFFRules (k + 1)) (7 * k + 2) = [⟨⟨0, -((k + 1 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩] :=
        expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 1)
      have hs2 : expandRule (rulerFFRules (k + 1)) (7 * k + 3) = [⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩] :=
        expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 2)
      have hc1 : expandRule (rulerFFRules (k + 1)) (7 * k + 4) =
          [⟨⟨0, -2⟩, 0⟩, ⟨⟨0, -((k + 1 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩] := by
        rw [expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 3)]
        change expandRule (rulerFFRules (k + 1)) (7 * k + 1) ++ expandRule (rulerFFRules (k + 1)) (7 * k + 2) = _
        rw [hs0, hs1]; rfl
      have hc2 : expandRule (rulerFFRules (k + 1)) (7 * k + 5) = rulerBump (k + 1) := by
        rw [expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 4)]
        change expandRule (rulerFFRules (k + 1)) (7 * k + 4) ++ expandRule (rulerFFRules (k + 1)) (7 * k + 3) = _
        rw [hc1, hs2]; rfl
      have hc3 : expandRule (rulerFFRules (k + 1)) (7 * k + 6) = rulerSegs k ++ rulerBump (k + 1) := by
        rw [expandRule_eq_of_getElem? hwf (by simpa [ext] using hget_ext 5)]
        change expandRule (rulerFFRules (k + 1)) (7 * k) ++ expandRule (rulerFFRules (k + 1)) (7 * k + 5) = _
        rw [hprev, hc2]
      have hroot_g : (rulerFFRules (k + 1))[7 * (k + 1)]? = some (.cat (7 * k + 6) (7 * k)) := by
        have hidx : 7 * (k + 1) = 7 * k + 1 + 6 := by omega
        rw [hidx, hget_ext 6]; rfl
      rw [expandRule_eq_of_getElem? hwf hroot_g]; dsimp only
      rw [hc3, hprev]
      change rulerSegs k ++ rulerBump (k + 1) ++ rulerSegs k =
             expandRulerBumps (rulerSeq k ++ [k + 1] ++ rulerSeq k)
      simp [rulerSegs, expandRulerBumps_append, expandRulerBumps, List.append_assoc]
  have hto : (rulerFFSLP k).toPA = rulerFF k := by
    apply PAHomeo.ext
    change simplifySegs (expandRule (rulerFFRules k) (7 * k)) = rulerSegs k
    rw [hexp]; exact simplifySegs_of_canonical _ (rulerSegs_canonical k)
  have hmax : (rulerFFSLP k).maxReps = 1 := by
    have hgen : ∀ n, (rulerFFRules n).foldl (fun acc r => max acc r.repsOf) 1 = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => unfold rulerFFRules; rw [List.foldl_append, ihn]; rfl
    exact hgen k
  have hsz : (rulerFFSLP k).size = 7 * k + 1 := rulerFFRules_length k
  exact ⟨hto, hsz, hmax, ⟨rulerFFSLP k, hto, by omega⟩⟩

/-- Exact Fibonacci `[F, F]` family `fibFF k` (2 non-commuting `[F, F]` bumps, matching Python `FibFF(k)`!),
    compressed to `k + 10` rules (`+1` rule per Fibonacci step!) by hierarchical `SegSLP`! -/
def fibNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => fibNat (k + 1) + fibNat k

def fibSeq : Nat → List Nat
  | 0 => [1]
  | 1 => [2]
  | k + 2 => fibSeq (k + 1) ++ fibSeq k

theorem fibSeq_length (k : Nat) : (fibSeq k).length = fibNat k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      unfold fibSeq fibNat; rw [List.length_append, ih (j + 1) (by omega), ih j (by omega)]

theorem fibSeq_pos (k : Nat) : ∀ x ∈ fibSeq k, 1 ≤ x := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => intro x hx; simp [fibSeq] at hx; omega
    | 1 => intro x hx; simp [fibSeq] at hx; omega
    | j + 2 =>
      intro x hx; unfold fibSeq at hx; rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · exact ih (j + 1) (by omega) x h1
      · exact ih j (by omega) x h2

def fibFF (k : Nat) : PAHomeo :=
  ⟨expandRulerBumps (fibSeq k), expandRulerBumps_canonical (fibSeq k) (fibSeq_pos k)⟩

theorem theorem_fibFF_exact (k : Nat) :
    HasIntDelta (fibFF k) ∧ (fibFF k).ab = abZero ∧ (fibFF k).pieces = 3 * fibNat k + 1 := by
  have hd : (segsDelta (expandRulerBumps (fibSeq k))).eqv (DyadInt.ofInt 0) :=
    segsDelta_expandRulerBumps (fibSeq k)
  have hne : fibSeq k ≠ [] := by
    intro h; have hlen := fibSeq_length k; rw [h] at hlen
    have hpos : ∀ n, 1 ≤ fibNat n := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ihn =>
        match n with
        | 0 => simp [fibNat]
        | 1 => simp [fibNat]
        | j + 2 => unfold fibNat; have := ihn (j + 1) (by omega); have := ihn j (by omega); omega
    have := hpos k; simp at hlen; omega
  have hab1 : (fibFF k).ab.1 = 0 := by
    change headSlope (expandRulerBumps (fibSeq k)) = 0
    cases h : fibSeq k with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  exact ⟨⟨0, hd⟩, Prod.ext hab1 (DyadInt.eqv_ofInt_toFloorInt hd),
         by unfold PAHomeo.pieces fibFF; rw [expandRulerBumps_length, fibSeq_length]⟩

/-- Base 10 rules encoding `F_0 = rulerBump 1` (at idx `8`) and `F_1 = rulerBump 2` (at idx `9`). -/
def fibBaseRules : List SegRule :=
  [ .single ⟨⟨0, -2⟩, 0⟩, .single ⟨⟨0, -1⟩, 1⟩, .single ⟨DyadPos.one, -1⟩
  , .single ⟨⟨0, -2⟩, 0⟩, .single ⟨⟨0, -2⟩, 2⟩, .single ⟨DyadPos.one, -2⟩
  , .cat 0 1, .cat 3 4
  , .cat 6 2, .cat 7 5 ]

def fibFFRules : Nat → List SegRule
  | 0 => fibBaseRules
  | 1 => fibBaseRules
  | k + 2 => fibFFRules (k + 1) ++ [.cat (k + 9) (k + 8)]

theorem fibFFRules_length (k : Nat) : (fibFFRules k).length = if k = 0 then 10 else k + 9 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      unfold fibFFRules; rw [List.length_append, ih (j + 1) (by omega)]; simp

theorem fibFFRules_wf (k : Nat) : SegRulesWF (fibFFRules k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 =>
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
        simp [fibFFRules, fibBaseRules] at hi; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [fibFFRules, fibBaseRules, SegRule.wf]
    | j + 2 =>
      intro i hi; unfold fibFFRules
      have hlen : (fibFFRules (j + 1)).length = j + 10 := by rw [fibFFRules_length]; simp
      by_cases hlt : i < (fibFFRules (j + 1)).length
      · rw [List.getElem_append_left hlt]; exact ih (j + 1) (by omega) i hlt
      · rw [List.getElem_append_right (by omega)]
        have : i = j + 10 := by unfold fibFFRules at hi; simp [hlen] at hi; omega
        subst this; simp [hlen, SegRule.wf]

def fibFFSLP (k : Nat) : SegSLP :=
  ⟨fibFFRules k, fibFFRules_wf k, k + 8, by rw [fibFFRules_length]; split <;> omega⟩

theorem theorem_segSlp_compresses_fibFF_linear (k : Nat) :
    (fibFFSLP k).toPA = fibFF k ∧
    (fibFFSLP k).size ≤ k + 10 ∧
    (fibFFSLP k).maxReps = 1 ∧
    HasSegSlpBound (fibFF k) (k + 10) := by
  have hexp_all : ∀ n i, i ≤ n → expandRule (fibFFRules n) (i + 8) = expandRulerBumps (fibSeq i) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 =>
        intro i hi; have : i = 0 := by omega
        subst this; rfl
      | 1 =>
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      | j + 2 =>
        intro i hi
        have hlen : (fibFFRules (j + 1)).length = j + 10 := by rw [fibFFRules_length]; simp
        by_cases hlt : i ≤ j + 1
        · unfold fibFFRules
          rw [expandRule_append_prefix (fibFFRules_wf (j + 1)) _ (i + 8) (by omega)]
          exact ih (j + 1) (by omega) i hlt
        · have heq : i = j + 2 := by omega
          subst heq
          have hwf := fibFFRules_wf (j + 2)
          have hget : (fibFFRules (j + 2))[j + 2 + 8]? = some (.cat (j + 9) (j + 8)) := by
            unfold fibFFRules; rw [List.getElem?_append_right (by omega)]
            have : j + 2 + 8 - (fibFFRules (j + 1)).length = 0 := by omega
            simp [this]
          rw [expandRule_eq_of_getElem? hwf hget]
          change expandRule (fibFFRules (j + 2)) (j + 9) ++ expandRule (fibFFRules (j + 2)) (j + 8) = _
          unfold fibFFRules
          rw [expandRule_append_prefix (fibFFRules_wf (j + 1)) _ (j + 9) (by omega),
              expandRule_append_prefix (fibFFRules_wf (j + 1)) _ (j + 8) (by omega),
              ih (j + 1) (by omega) (j + 1) (by omega),
              ih (j + 1) (by omega) j (by omega)]
          change expandRulerBumps (fibSeq (j + 1)) ++ expandRulerBumps (fibSeq j) =
                 expandRulerBumps (fibSeq (j + 1) ++ fibSeq j)
          exact (expandRulerBumps_append _ _).symm
  have hto : (fibFFSLP k).toPA = fibFF k := by
    apply PAHomeo.ext
    change simplifySegs (expandRule (fibFFRules k) (k + 8)) = expandRulerBumps (fibSeq k)
    rw [hexp_all k k (Nat.le_refl k)]
    exact simplifySegs_of_canonical _ (expandRulerBumps_canonical _ (fibSeq_pos k))
  have hsz : (fibFFSLP k).size ≤ k + 10 := by
    unfold SegSLP.size fibFFSLP; dsimp only; rw [fibFFRules_length]; split <;> omega
  have hmax : (fibFFSLP k).maxReps = 1 := by
    have hgen : ∀ n, (fibFFRules n).foldl (fun acc r => max acc r.repsOf) 1 = 1 := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ihn =>
        match n with
        | 0 => rfl
        | 1 => rfl
        | j + 2 => unfold fibFFRules; rw [List.foldl_append, ihn (j + 1) (by omega)]; rfl
    exact hgen k
  exact ⟨hto, hsz, hmax, ⟨fibFFSLP k, hto, hsz⟩⟩

/-! ### 2F. Exact Verified `O(size · log(maxReps + 1))` `DetPolyRAM` Point Evaluator & Comparator on `SegSLP` (`[机证]`) -/

abbrev SegSpan := Option DyadPos × Option DyadPos

def computeRuleSpan (spans : List SegSpan) : SegRule → SegSpan
  | .empty => (none, none)
  | .single s => (some s.dx, some (s.dx.scale s.logSlope))
  | .geomRun dx0 a s0 b len => (dyadGeomSum dx0 a len, dyadGeomSum (dx0.scale s0) (a + b) len)
  | .shift c da db =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) => (optScalePos da w, optScalePos (da + db) h)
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

theorem buildSpansAux_prefix (rs : List SegRule) (acc : List SegSpan) :
    ∀ i < acc.length, (buildSpansAux rs acc)[i]? = acc[i]? := by
  induction rs generalizing acc with
  | nil => intro _ _; rfl
  | cons r rs ih =>
    intro i hi; unfold buildSpansAux
    rw [ih (acc ++ [computeRuleSpan acc r]) i (by simp; omega), List.getElem?_append_left hi]

theorem buildSpans_sound (rules : List SegRule) (hwf : SegRulesWF rules) :
    (buildSpans rules).length = rules.length ∧
    ∀ i < rules.length,
      (buildSpans rules)[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
  -- Prove invariant by generalizing suffix `rs` with prefix `pref ++ rs = rules`:
  have hgen : ∀ (rs pref : List SegRule) (acc : List SegSpan),
      pref ++ rs = rules →
      acc.length = pref.length →
      (∀ i < pref.length, acc[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i))) →
      ∀ i < rules.length, (buildSpansAux rs acc)[i]? =
        some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
    intro rs; induction rs with
    | nil =>
      intro pref acc heq hlen hacc i hi
      simp only [List.append_nil] at heq; subst heq; exact hacc i hi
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
        | single s => rfl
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
        subst heqi; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        simp [hspan_r]
  refine ⟨by unfold buildSpans; rw [buildSpansAux_length]; simp, fun i hi => ?_⟩
  exact hgen rules [] [] rfl rfl (fun _ h => by simp at h) i hi

/-- Single-branch top-down `DetPolyRAM` evaluator on hierarchical `SegSLP` (strictly decreasing `idx`,
    visits AT MOST ONE child per `cat`, uses `O(log2(reps + 1))` binary lifting per `affineRepeat`/`geomRun`!). -/
def evalRuleDown (rules : List SegRule) (spans : List SegSpan) :
    Nat → Nat → Int → Int → DyadPos → Option DyadPos → DyadPos
  | 0, _, _, _, xRem, yAcc => optAddRight yAcc xRem
  | fuel + 1, idx, da, db, xRem, yAcc =>
    match rules[idx]? with
    | none => optAddRight yAcc xRem
    | some .empty => optAddRight yAcc xRem
    | some (.single s) =>
      optAddRight yAcc (xRem.scale (s.logSlope + db))
    | some (.geomRun dx0 a s0 b len) =>
      if len = 0 then optAddRight yAcc xRem
      else
        let w0 := dx0.scale da
        let h0 := (dx0.scale s0).scale (da + db)
        let (k, xIn, yIn) := findGeomCopy w0 h0 a b len xRem yAcc
        optAddRight yIn (xIn.scale (s0 + db + (k : Int) * b))
    | some (.shift c da' db') =>
      evalRuleDown rules spans fuel c (da + da') (db + db') xRem yAcc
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

/-- Top-level verified `DetPolyRAM` point evaluator on hierarchical `SegSLP`! -/
def evalSegSLP (G : SegSLP) (x : DyadPos) : DyadPos :=
  let spans := buildSpans G.rules
  match spans[G.root]? with
  | some (some w, some h) =>
    match x.cmp w with
    | .gt => h.add (x.sub w)
    | _   => evalRuleDown G.rules spans (G.root + 1) G.root 0 0 x none
  | _ => x

/-- **`[机证]` EXACT SOUNDNESS OF HIERARCHICAL `SegSLP` POINT EVALUATOR (`evalSegSLP G x = G.toPA.evalPt x`)!** -/
theorem theorem_evalSegSLP_sound (G : SegSLP) (x : DyadPos) :
    evalSegSLP G x = G.toPA.evalPt x := by
  have hsp := buildSpans_sound G.rules G.wf
  -- Prove `evalRuleDown` equals `evalPtAux (shiftSegs da db (expandRule G.rules idx)) xRem yAcc`
  -- whenever `idx < G.rules.length`, `idx < fuel`, and `xRem ≤ W(idx) · 2^da`!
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
      unfold evalRuleDown
      rw [List.getElem?_eq_getElem hi]
      have hrwf := G.wf idx hi
      have hexp := expandRule_eq_of_wf G.wf hi
      cases hr : G.rules[idx]'hi with
      | empty =>
        rw [hr] at hexp; rw [hexp] at hw; simp [segsOptWidth] at hw
      | single s =>
        rw [hr] at hexp; rw [hexp] at hw ⊢
        simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
        unfold shiftSegs; simp only [List.map_cons, List.map_nil]; unfold evalPtAux
        cases hc : xRem.cmp (s.dx.scale da) with
        | gt => exact absurd hc hle
        | lt | eq => dsimp only; cases yAcc <;> rfl
      | geomRun dx0 a s0 b len =>
        rw [hr] at hexp; dsimp only at hexp ⊢; rw [hexp] at hw ⊢
        have hlen_ne : len ≠ 0 := by
          intro h0; subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
        simp only [hlen_ne, ↓reduceIte]
        have h_eq_ar : expandGeomRunAux dx0 a s0 b 0 len = expandAffineRepeatAux [⟨dx0, s0⟩] a b 0 len :=
          expandGeomRunAux_eq_affineRepeat dx0 a s0 b 0 len
        rw [h_eq_ar] at hw ⊢
        have hshift_ar : shiftSegs da db (expandAffineRepeatAux [⟨dx0, s0⟩] a b 0 len) =
            expandAffineRepeatAux [⟨dx0.scale da, s0 + db⟩] a b 0 len := by
          have hgen : ∀ j n, shiftSegs da db (expandAffineRepeatAux [⟨dx0, s0⟩] a b j n) =
              expandAffineRepeatAux [⟨dx0.scale da, s0 + db⟩] a b j n := by
            intro j n; induction n generalizing j with
            | zero => rfl
            | succ n ihn =>
              unfold expandAffineRepeatAux
              rw [shiftSegs_append, ihn (j + 1)]
              simp only [shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp]
              congr 2; congr 1; congr 1; omega; omega
          exact hgen 0 len
        rw [hshift_ar]
        have hw_spec : some (w.scale da) = geomSumSpec (dx0.scale da) a len := by
          rw [segsOptWidth_expandAffineRepeatAux] at hw
          simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
          rw [geomSumSpec_scale]
          cases hg : geomSumSpec dx0 a len with
          | none => rw [hg] at hw; cases hw
          | some d =>
            rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw
            rw [← hw]; rfl
        have hfind := liftCopyAux_sound (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b len
          (log2Nat len + 1) 0 xRem yAcc (by omega)
          (fun d hd => by
            have hmin : min (len - 0) (2 ^ (log2Nat len + 1)) = len := by
              have := pow2_log2Nat_succ_gt len; omega
            rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
            injection hd with hd'; subst hd'; exact hle)
        unfold findGeomCopy; dsimp only at hfind ⊢
        generalize hres : liftCopyAux a b len (buildPow2Table (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b (log2Nat len + 1)) 0 xRem yAcc = res at hfind ⊢
        rcases res with ⟨k, xIn, yIn⟩
        have hw1 : segsOptWidth [⟨dx0.scale da, s0 + db⟩] = some (dx0.scale da) := rfl
        have hh1 : segsOptHeight [⟨dx0.scale da, s0 + db⟩] = some ((dx0.scale s0).scale (da + db)) := by
          simp only [segsOptHeight, optAddPos, DyadPos.scale_add_exp]
          congr 1; congr 1; omega
        have hev := hfind.2.2 [⟨dx0.scale da, s0 + db⟩] hw1 hh1
        simp only [Nat.sub_zero] at hev; rw [hev]
        simp only [shiftSegs, List.map_cons, List.map_nil, evalPtAux]
        cases hc : xIn.cmp ((dx0.scale da).scale ((k : Int) * a)) with
        | gt => exact absurd hc hfind.2.1
        | lt | eq => dsimp only; cases yIn <;> rfl
      | shift c da' db' =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf
        rw [segsOptWidth_shiftSegs] at hw
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [hwc] at hw; cases hw
        | some wc =>
          rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
          rw [DyadPos.scale_add_exp] at hle
          have hle' : xRem.cmp (wc.scale (da + da')) ≠ .gt := by
            have : da' + da = da + da' := by omega
            rwa [← this]
          rw [ih c (da + da') (db + db') xRem yAcc wc (by omega) (by omega) hwc hle']
          have hcomp_sh : ∀ l, shiftSegs (da + da') (db + db') l = shiftSegs da db (shiftSegs da' db' l) := by
            intro l; induction l with
            | nil => rfl
            | cons s rest ihs =>
              unfold shiftSegs at ihs ⊢
              simp only [List.map_cons, ihs, DyadPos.scale_add_exp]
              congr 1; congr 1
              · congr 1; omega
              · omega
          exact congrArg (fun l => evalPtAux l xRem yAcc) (hcomp_sh _)
      | affineRepeat c a b reps =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf
        have hsp_c := hsp.2 c (by omega); rw [hsp_c]
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none =>
          rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
        | some wc =>
          have hne_c : expandRule G.rules c ≠ [] := fun h => by rw [h] at hwc; cases hwc
          cases hhc : segsOptHeight (expandRule G.rules c) with
          | none => exact absurd ((segsOptHeight_none_iff _).mp hhc) hne_c
          | some hc =>
            dsimp only
            have hreps_ne : reps ≠ 0 := by
              intro h0; subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
            simp only [hreps_ne, ↓reduceIte]
            have hshift_ar : shiftSegs da db (expandAffineRepeatAux (expandRule G.rules c) a b 0 reps) =
                expandAffineRepeatAux (shiftSegs da db (expandRule G.rules c)) a b 0 reps := by
              have hgen : ∀ j n, shiftSegs da db (expandAffineRepeatAux (expandRule G.rules c) a b j n) =
                  expandAffineRepeatAux (shiftSegs da db (expandRule G.rules c)) a b j n := by
                intro j n; induction n generalizing j with
                | zero => rfl
                | succ n ihn =>
                  unfold expandAffineRepeatAux; rw [shiftSegs_append, ihn (j + 1)]
                  congr 1
                  have hcomm : ∀ l, shiftSegs da db (shiftSegs ((j : Int) * a) ((j : Int) * b) l) =
                      shiftSegs ((j : Int) * a) ((j : Int) * b) (shiftSegs da db l) := by
                    intro l; induction l with
                    | nil => rfl
                    | cons s rest ihs =>
                      unfold shiftSegs at ihs ⊢
                      simp only [List.map_cons, ihs, DyadPos.scale_add_exp]
                      congr 1; congr 1
                      · congr 1; omega
                      · omega
                  exact hcomm _
              exact hgen 0 reps
            rw [hshift_ar]
            have hw_spec : some (w.scale da) = geomSumSpec (wc.scale da) a reps := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw
              rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d =>
                rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw
                rw [← hw]; rfl
            have hfind := liftCopyAux_sound (wc.scale da) (hc.scale (da + db)) a b reps
              (log2Nat reps + 1) 0 xRem yAcc (by omega)
              (fun d hd => by
                have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by
                  have := pow2_log2Nat_succ_gt reps; omega
                rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
                injection hd with hd'; subst hd'; exact hle)
            unfold findGeomCopy; dsimp only at hfind ⊢
            generalize hres : liftCopyAux a b reps (buildPow2Table (wc.scale da) (hc.scale (da + db)) a b (log2Nat reps + 1)) 0 xRem yAcc = res at hfind ⊢
            rcases res with ⟨k, xIn, yIn⟩
            have hw_sh : segsOptWidth (shiftSegs da db (expandRule G.rules c)) = some (wc.scale da) := by
              rw [segsOptWidth_shiftSegs, hwc]; rfl
            have hh_sh : segsOptHeight (shiftSegs da db (expandRule G.rules c)) = some (hc.scale (da + db)) := by
              rw [segsOptHeight_shiftSegs, hhc]; rfl
            have hev := hfind.2.2 (shiftSegs da db (expandRule G.rules c)) hw_sh hh_sh
            simp only [Nat.sub_zero] at hev; rw [hev]
            have hle_c : xIn.cmp (wc.scale (da + (k : Int) * a)) ≠ .gt := by
              rw [← DyadPos.scale_add_exp]; exact hfind.2.1
            rw [ih c (da + (k : Int) * a) (db + (k : Int) * b) xIn yIn wc (by omega) (by omega) hwc hle_c]
            have hcomp_sh : ∀ l, shiftSegs (da + (k : Int) * a) (db + (k : Int) * b) l =
                shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db l) := by
              intro l; induction l with
              | nil => rfl
              | cons s rest ihs =>
                unfold shiftSegs at ihs ⊢
                simp only [List.map_cons, ihs, DyadPos.scale_add_exp]
                congr 1; congr 1; omega
            exact congrArg (fun l => evalPtAux l xIn yIn) (hcomp_sh _)
      | cat l r =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf
        have hsp_l := hsp.2 l (by omega); rw [hsp_l]
        rw [shiftSegs_append]
        have hsplit := evalPtAux_append_split (shiftSegs da db (expandRule G.rules l))
          (shiftSegs da db (expandRule G.rules r)) xRem yAcc
        rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs] at hsplit
        cases hwl : segsOptWidth (expandRule G.rules l) with
        | none =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit
          rw [hsplit]
          rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
          exact ih r da db xRem yAcc w (by omega) (by omega) hw hle
        | some wl =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit; dsimp only at hsplit ⊢
          cases hcmp : xRem.cmp (wl.scale da) with
          | lt | eq =>
            rw [hcmp] at hsplit; dsimp only at hsplit ⊢
            rw [hsplit]
            exact ih l da db xRem yAcc wl (by omega) (by omega) hwl (by rw [hcmp]; intro hc; cases hc)
          | gt =>
            rw [hcmp] at hsplit; dsimp only at hsplit ⊢
            rw [hsplit]
            rw [segsOptWidth_append, hwl] at hw
            cases hwr : segsOptWidth (expandRule G.rules r) with
            | none =>
              exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw
              subst hw; exact hle hcmp
            | some wr =>
              rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
              have hle_r : (xRem.sub (wl.scale da)).cmp (wr.scale da) ≠ .gt := by
                rw [DyadPos.cmp_sub_iff hcmp, ← DyadPos.scale_add]; exact hle
              exact ih r da db (xRem.sub (wl.scale da))
                (optAddPos yAcc (optScalePos (da + db) (segsOptHeight (expandRule G.rules l))))
                wr (by omega) (by omega) hwr hle_r
  -- Finish top-level `evalSegSLP`:
  unfold evalSegSLP PAHomeo.evalPt SegSLP.toPA SegSLP.expand
  dsimp only
  rw [theorem_evalPtAux_simplifySegs, hsp.2 G.root G.hroot]
  cases hw : segsOptWidth (expandRule G.rules G.root) with
  | none =>
    have hnil := (segsOptWidth_none_iff _).mp hw; rw [hnil]; rfl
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

/-- Exact RAM step cost of bottom-up span table construction + top-down single-path evaluation on `SegSLP`. -/
def SegRule.stepCost : SegRule → Nat
  | .geomRun _ _ _ _ len => 2 * (log2Nat (len + 1) + 2)
  | .affineRepeat _ _ _ reps => 2 * (log2Nat (reps + 1) + 2)
  | _ => 1

def SegSLP.spanBuildSteps (G : SegSLP) : Nat :=
  G.rules.foldl (fun acc r => acc + r.stepCost) 0

def evalDownSteps (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => 1
    | some .empty | some (.single _) => 1
    | some (.geomRun _ _ _ _ len) => 2 * (log2Nat (len + 1) + 2)
    | some (.shift c _ _) => 1 + evalDownSteps rules fuel c
    | some (.affineRepeat c _ _ reps) => 2 * (log2Nat (reps + 1) + 2) + evalDownSteps rules fuel c
    | some (.cat l r) => 1 + max (evalDownSteps rules fuel l) (evalDownSteps rules fuel r)

def SegSLP.totalEvalSteps (G : SegSLP) : Nat :=
  G.spanBuildSteps + evalDownSteps G.rules (G.root + 1) G.root + 1

/-- **`[机证]` Exact `DetPolyRAM` Cost Bound on Hierarchical `SegSLP` Point Evaluation & Comparison**:
    For EVERY `G : SegSLP`, `G.totalEvalSteps ≤ 4 * G.size * (log2Nat (G.maxReps + 1) + 2) + 1`,
    AND exact point comparison `(evalSegSLP G1 x1).cmp (evalSegSLP G2 x2)` runs in
    `≤ 4 * (G1.size + G2.size) * (log2Nat (max G1.maxReps G2.maxReps + 1) + 2) + 3` RAM steps! -/
theorem theorem_evalSegSLP_polyram_cost (G : SegSLP) :
    G.totalEvalSteps ≤ 4 * G.size * (log2Nat (G.maxReps + 1) + 2) + 1 := by
  let perNode := 2 * (log2Nat (G.maxReps + 1) + 2)
  have hrule_le : ∀ r ∈ G.rules, r.stepCost ≤ perNode := by
    intro r hr
    have hrm : r.repsOf ≤ G.maxReps := foldl_max_mem G.rules 1 r hr
    cases r with
    | empty | single _ | shift _ _ _ | cat _ _ => simp [SegRule.stepCost, perNode]; omega
    | geomRun _ _ _ _ len =>
      have hm := log2Nat_mono (show len + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
    | affineRepeat _ _ _ reps =>
      have hm := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
  have hspan : G.spanBuildSteps ≤ G.size * perNode := by
    have hgen : ∀ (l : List SegRule) (acc : Nat),
        (∀ r ∈ l, r.stepCost ≤ perNode) →
        l.foldl (fun a r => a + r.stepCost) acc ≤ acc + l.length * perNode := by
      intro l; induction l with
      | nil => intro acc _; simp
      | cons x xs ih =>
        intro acc hall; simp only [List.foldl_cons, List.length_cons]
        have hx := hall x (List.Mem.head xs)
        have hrec := ih (acc + x.stepCost) (fun r hr => hall r (List.Mem.tail x hr))
        rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [SegSLP.spanBuildSteps, SegSLP.size] using hgen G.rules 0 hrule_le
  have hdown : ∀ (fuel idx : Nat), idx < G.rules.length →
      evalDownSteps G.rules fuel idx ≤ (idx + 1) * perNode := by
    intro fuel; induction fuel with
    | zero =>
      intro idx _
      have h1 : 1 ≤ perNode := by simp [perNode]; omega
      have h2 : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega)
      simp [evalDownSteps]; omega
    | succ fuel ih =>
      intro idx hi
      unfold evalDownSteps; rw [List.getElem?_eq_getElem hi]
      have hwf := G.wf idx hi
      have hrle := hrule_le _ (List.getElem_mem hi)
      cases hr : G.rules[idx]'hi with
      | empty | single _ =>
        dsimp only
        have : 1 ≤ perNode := by simp [perNode]; omega
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega)
        omega
      | geomRun _ _ _ _ len =>
        dsimp only
        rw [hr] at hrle; simp only [SegRule.stepCost] at hrle
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega)
        omega
      | shift c _ _ =>
        dsimp only
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; simp [perNode] at hrec hm ⊢; omega
      | affineRepeat c _ _ reps =>
        dsimp only
        rw [hr] at hwf hrle; simp only [SegRule.wf] at hwf; simp only [SegRule.stepCost] at hrle
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      | cat l r =>
        dsimp only
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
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

theorem theorem_evalSegSLP_compare_sound_and_cost (G1 G2 : SegSLP) (x1 x2 : DyadPos) :
    (evalSegSLP G1 x1).cmp (evalSegSLP G2 x2) = (G1.toPA.evalPt x1).cmp (G2.toPA.evalPt x2) ∧
    G1.totalEvalSteps + G2.totalEvalSteps + 1 ≤
      4 * (G1.size + G2.size) * (log2Nat (max G1.maxReps G2.maxReps + 1) + 2) + 3 := by
  refine ⟨by rw [theorem_evalSegSLP_sound G1 x1, theorem_evalSegSLP_sound G2 x2], ?_⟩
  have h1 := theorem_evalSegSLP_polyram_cost G1
  have h2 := theorem_evalSegSLP_polyram_cost G2
  have hm1 := log2Nat_mono (show G1.maxReps + 1 ≤ max G1.maxReps G2.maxReps + 1 by omega)
  have hm2 := log2Nat_mono (show G2.maxReps + 1 ≤ max G1.maxReps G2.maxReps + 1 by omega)
  have hp1 : 4 * G1.size * (log2Nat (G1.maxReps + 1) + 2) ≤
             4 * G1.size * (log2Nat (max G1.maxReps G2.maxReps + 1) + 2) :=
    Nat.mul_le_mul_left (4 * G1.size) (by omega)
  have hp2 : 4 * G2.size * (log2Nat (G2.maxReps + 1) + 2) ≤
             4 * G2.size * (log2Nat (max G1.maxReps G2.maxReps + 1) + 2) :=
    Nat.mul_le_mul_left (4 * G2.size) (by omega)
  rw [Nat.mul_add 4 G1.size G2.size, Nat.add_mul]; omega

/-! ### 2G. Constructive Zero-`Classical.choice` Quotient Upgrade (`dd_amp_quot_gram ⇒ DetPolyRAM`, `[机证]`) -/

/-- Abstract compressed piece-complexity measure `CompMeasure` on exact `PAHomeo`
    (instantiated by hierarchical `P_gram`, flat `P_slp`, or raw `pieces`!).
    Note `hLiftLe : ∀ g, mu g.lift ≤ mu g + 2` cleanly covers `SegSLP.lift` (`+2` rules)! -/
structure CompMeasure where
  mu      : PAHomeo → Nat
  hPos    : ∀ g, 1 ≤ mu g
  hId     : mu PAHomeo.id = 1
  hInv    : ∀ g, mu g.inv ≤ mu g
  hLiftFF : ∀ g, g.ab.1 = 0 → mu g.lift ≤ mu g
  hLiftLe : ∀ g, mu g.lift ≤ mu g + 2

def rawPieceMeasure : CompMeasure where
  mu      := PAHomeo.pieces
  hPos    := fun g => by unfold PAHomeo.pieces; omega
  hId     := rfl
  hInv    := PAHomeo.pieces_inv_le
  hLiftFF := fun g h0 => Nat.le_of_eq (theorem_lift_ff_pieces_eq g h0)
  hLiftLe := fun g => by have := PAHomeo.pieces_lift_le g; omega

inductive QuotDeriv where
  | base (g : PAHomeo) (hbase : g.ab ≠ abZero ∨ g = PAHomeo.id)
  | inv  (t : QuotDeriv)
  | lift (t : QuotDeriv)
  | cat  (l r : QuotDeriv)

def QuotDeriv.eval : QuotDeriv → PAHomeo
  | .base g _ => g
  | .inv t    => t.eval.inv
  | .lift t   => t.eval.lift
  | .cat l r  => PAHomeo.comp l.eval r.eval

def QuotDeriv.ddAmpM (M : CompMeasure) : QuotDeriv → Nat
  | .base _ _ => 0
  | .inv t    => t.ddAmpM M
  | .lift t   => t.ddAmpM M
  | .cat l r  =>
    let out := PAHomeo.comp l.eval r.eval
    let m := max (l.ddAmpM M) (r.ddAmpM M)
    if out.ab = abZero ∧ max (M.mu l.eval) (M.mu r.eval) < M.mu out then m + 1 else m

def QuotDeriv.NonFFCompBound (M : CompMeasure) (B : Nat) : QuotDeriv → Prop
  | .base g _ => g.ab ≠ abZero → M.mu g ≤ B
  | .inv t    => t.NonFFCompBound M B ∧ (t.eval.inv.ab ≠ abZero → M.mu t.eval.inv ≤ B)
  | .lift t   => t.NonFFCompBound M B ∧ (t.eval.lift.ab ≠ abZero → M.mu t.eval.lift ≤ B)
  | .cat l r  => l.NonFFCompBound M B ∧ r.NonFFCompBound M B ∧
                 ((PAHomeo.comp l.eval r.eval).ab ≠ abZero → M.mu (PAHomeo.comp l.eval r.eval) ≤ B)

theorem QuotDeriv.nonFFCompBound_root {M : CompMeasure} {B : Nat} {t : QuotDeriv}
    (hb : t.NonFFCompBound M B) (hne : t.eval.ab ≠ abZero) : M.mu t.eval ≤ B := by
  cases t with
  | base _ _ => exact hb hne
  | inv _    => exact hb.2 hne
  | lift _   => exact hb.2 hne
  | cat _ _  => exact hb.2.2 hne

def QuotDeriv.SubaddAtAmp (M : CompMeasure) (c_comp : Nat) : QuotDeriv → Prop
  | .base _ _ => True
  | .inv t    => t.SubaddAtAmp M c_comp
  | .lift t   => t.SubaddAtAmp M c_comp
  | .cat l r  =>
    l.SubaddAtAmp M c_comp ∧ r.SubaddAtAmp M c_comp ∧
    ((PAHomeo.comp l.eval r.eval).ab = abZero →
      max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval) →
      M.mu (PAHomeo.comp l.eval r.eval) ≤ c_comp * (M.mu l.eval + M.mu r.eval))

theorem theorem_compressed_quotient_dd_amp_bound
    (M : CompMeasure) (B c_comp : Nat) (hc : 1 ≤ c_comp) (t : QuotDeriv)
    (hb : t.NonFFCompBound M B) (hsub : t.SubaddAtAmp M c_comp) :
    M.mu t.eval ≤ (B + 2) * (2 * c_comp) ^ (t.ddAmpM M) := by
  induction t with
  | base g hbase =>
    simp only [QuotDeriv.eval, QuotDeriv.ddAmpM, Nat.pow_zero, Nat.mul_one]
    rcases hbase with hne | rfl
    · have := hb hne; omega
    · rw [M.hId]; omega
  | inv t' ih =>
    simp only [QuotDeriv.eval, QuotDeriv.ddAmpM]
    exact Nat.le_trans (M.hInv t'.eval) (ih hb.1 hsub)
  | lift t' ih =>
    simp only [QuotDeriv.eval, QuotDeriv.ddAmpM]
    by_cases hab1 : t'.eval.ab.1 = 0
    · exact Nat.le_trans (M.hLiftFF t'.eval hab1) (ih hb.1 hsub)
    · have hne : t'.eval.ab ≠ abZero := fun h => hab1 (congrArg Prod.fst h)
      have hpt : M.mu t'.eval ≤ B := QuotDeriv.nonFFCompBound_root hb.1 hne
      have hpl := M.hLiftLe t'.eval
      have hpow : 1 ≤ (2 * c_comp) ^ (t'.ddAmpM M) := Nat.one_le_pow _ _ (by omega)
      have hmul : (B + 2) * 1 ≤ (B + 2) * (2 * c_comp) ^ (t'.ddAmpM M) := Nat.mul_le_mul_left (B + 2) hpow
      omega
  | cat l r ihl ihr =>
    simp only [QuotDeriv.eval, QuotDeriv.ddAmpM]
    have hl := ihl hb.1 hsub.1
    have hr := ihr hb.2.1 hsub.2.1
    let m := max (l.ddAmpM M) (r.ddAmpM M)
    have hl' : M.mu l.eval ≤ (B + 2) * (2 * c_comp) ^ m :=
      Nat.le_trans hl (Nat.mul_le_mul_left (B + 2) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
    have hr' : M.mu r.eval ≤ (B + 2) * (2 * c_comp) ^ m :=
      Nat.le_trans hr (Nat.mul_le_mul_left (B + 2) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
    by_cases hcond : (PAHomeo.comp l.eval r.eval).ab = abZero ∧
                     max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval)
    · rw [if_pos hcond]
      have hsa := hsub.2.2 hcond.1 hcond.2
      have hsum : M.mu l.eval + M.mu r.eval ≤ 2 * ((B + 2) * (2 * c_comp) ^ m) := by omega
      have hmul := Nat.mul_le_mul_left c_comp hsum
      have hstep : c_comp * (2 * ((B + 2) * (2 * c_comp) ^ m)) = (B + 2) * (2 * c_comp) ^ (m + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc c_comp 2, Nat.mul_comm c_comp 2,
            Nat.mul_comm (2 * c_comp) ((B + 2) * (2 * c_comp) ^ m), Nat.mul_assoc]
      exact Nat.le_trans hsa (hstep ▸ hmul)
    · rw [if_neg hcond]
      by_cases hab : (PAHomeo.comp l.eval r.eval).ab = abZero
      · have hle : M.mu (PAHomeo.comp l.eval r.eval) ≤ max (M.mu l.eval) (M.mu r.eval) := by
          by_cases hlt : max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval)
          · exact False.elim (hcond ⟨hab, hlt⟩)
          · omega
        change M.mu (PAHomeo.comp l.eval r.eval) ≤ (B + 2) * (2 * c_comp) ^ m; omega
      · have hB := hb.2.2 hab
        have hpow : 1 ≤ (2 * c_comp) ^ m := Nat.one_le_pow _ _ (by omega)
        have hmul : (B + 2) * 1 ≤ (B + 2) * (2 * c_comp) ^ m := Nat.mul_le_mul_left (B + 2) hpow
        change M.mu (PAHomeo.comp l.eval r.eval) ≤ (B + 2) * (2 * c_comp) ^ m; omega

theorem theorem_compressed_quotient_log_dd_amp_detPolyRAM
    (M : CompMeasure) (B C_B d a c K u c_comp : Nat)
    (hc1 : 1 ≤ c_comp) (hca : c_comp ≤ 2 ^ a) (t : QuotDeriv)
    (hB_poly : B ≤ C_B * (u + 1) ^ d)
    (hnonFF : t.NonFFCompBound M B)
    (hsub : t.SubaddAtAmp M c_comp)
    (hdd : t.ddAmpM M ≤ c * log2Nat (u + 1) + K) :
    M.mu t.eval ≤ (C_B + 2) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d) := by
  have h1 := theorem_compressed_quotient_dd_amp_bound M B c_comp hc1 t hnonFF hsub
  have hbase : 2 * c_comp ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
  have hpow0 := Nat.pow_le_pow_left hbase (t.ddAmpM M)
  have hpow1 := Nat.pow_le_pow_right (Nat.one_le_pow (a + 1) 2 (by omega)) hdd
  have hpow2 : (2 ^ (a + 1)) ^ (c * log2Nat (u + 1) + K) =
               ((2 ^ log2Nat (u + 1)) ^ ((a + 1) * c)) * (2 ^ (a + 1)) ^ K := by
    rw [Nat.pow_add (2 ^ (a + 1)) (c * log2Nat (u + 1)) K]; congr 1
    rw [← Nat.pow_mul 2 (a + 1) (c * log2Nat (u + 1)), ← Nat.pow_mul 2 (log2Nat (u + 1)) ((a + 1) * c)]
    congr 1; rw [← Nat.mul_assoc (a + 1) c (log2Nat (u + 1)), Nat.mul_comm ((a + 1) * c) (log2Nat (u + 1))]
  have hpow_c := Nat.pow_le_pow_left (pow2_log2Nat_le (by omega : 1 ≤ u + 1)) ((a + 1) * c)
  have hpow_tot : (2 * c_comp) ^ (t.ddAmpM M) ≤ (u + 1) ^ ((a + 1) * c) * (2 ^ (a + 1)) ^ K := by
    refine Nat.le_trans hpow0 (Nat.le_trans hpow1 ?_); rw [hpow2]; exact Nat.mul_le_mul_right _ hpow_c
  have hu1 : 1 ≤ (u + 1) ^ d := Nat.one_le_pow d (u + 1) (by omega)
  have hB2 : B + 2 ≤ (C_B + 2) * (u + 1) ^ d := by rw [Nat.add_mul]; omega
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul hB2 hpow_tot)
  have hrearr : (C_B + 2) * (u + 1) ^ d * ((u + 1) ^ ((a + 1) * c) * (2 ^ (a + 1)) ^ K) =
                (C_B + 2) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d) := by
    rw [Nat.pow_add (u + 1) ((a + 1) * c) d, Nat.mul_assoc (C_B + 2) ((u + 1) ^ d),
        ← Nat.mul_assoc ((u + 1) ^ d) ((u + 1) ^ ((a + 1) * c)) ((2 ^ (a + 1)) ^ K),
        Nat.mul_comm ((u + 1) ^ d) ((u + 1) ^ ((a + 1) * c)),
        Nat.mul_comm ((u + 1) ^ ((a + 1) * c) * (u + 1) ^ d) ((2 ^ (a + 1)) ^ K),
        ← Nat.mul_assoc (C_B + 2)]
  rwa [hrearr] at h2

/-- **`[机证]` PILLAR 1B CROWN JEWEL — FULL HIERARCHICAL `SegSLP` QUOTIENT UPGRADE TO VERIFIED `DetPolyRAM`!**
    100% Constructive (ZERO `Classical.choice`!, ZERO `SqFF = 0` requirement!):
    Under `PolyGramBaseBound` + `SubaddAtAmp` + `dd_amp_quot_gram ≤ c * log2(u+1) + K` + poly bit-length `log2(maxReps+1)`:
      1. `G.toPA = t.eval`,
      2. `∀ x, evalSegSLP G x = t.eval.evalPt x` (EXACT VERIFIED POINT EVALUATION!),
      3. `G.totalEvalSteps ≤ 4 * (C_B + 2) * (2^(a+1))^K * (C_R + 2) * (u + 1)^((a+1)*c + d + r) + 1` (`DetPolyRAM`!). -/
theorem theorem_hierarchical_segSlp_log_dd_amp_detPolyRAM
    (M : CompMeasure) (B_nonFF C_B d a c K C_R r u c_comp : Nat)
    (hc1 : 1 ≤ c_comp) (hca : c_comp ≤ 2 ^ a)
    (t : QuotDeriv) (G : SegSLP)
    (hrep : G.toPA = t.eval)
    (hsz : G.size ≤ M.mu t.eval)
    (hlog : log2Nat (G.maxReps + 1) ≤ C_R * (u + 1) ^ r)
    (hB_poly : B_nonFF ≤ C_B * (u + 1) ^ d)
    (hnonFF : t.NonFFCompBound M B_nonFF)
    (hsub : t.SubaddAtAmp M c_comp)
    (hdd : t.ddAmpM M ≤ c * log2Nat (u + 1) + K) :
    G.toPA = t.eval ∧
    (∀ x : DyadPos, evalSegSLP G x = t.eval.evalPt x) ∧
    G.totalEvalSteps ≤ 4 * (C_B + 2) * (2 ^ (a + 1)) ^ K * (C_R + 2) * (u + 1) ^ ((a + 1) * c + d + r) + 1 := by
  refine ⟨hrep, fun x => by rw [theorem_evalSegSLP_sound G x, hrep], ?_⟩
  have h1 := theorem_evalSegSLP_polyram_cost G
  have h2 := theorem_compressed_quotient_log_dd_amp_detPolyRAM M B_nonFF C_B d a c K u c_comp hc1 hca t hB_poly hnonFF hsub hdd
  have hsz' := Nat.le_trans hsz h2
  have hur : 1 ≤ (u + 1) ^ r := Nat.one_le_pow r (u + 1) (by omega)
  have hlog' : log2Nat (G.maxReps + 1) + 2 ≤ (C_R + 2) * (u + 1) ^ r := by rw [Nat.add_mul]; omega
  have hmul : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) ≤
              4 * ((C_B + 2) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d)) * ((C_R + 2) * (u + 1) ^ r) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz') hlog'
  have hrearr :
      4 * ((C_B + 2) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d)) * ((C_R + 2) * (u + 1) ^ r) =
      4 * (C_B + 2) * (2 ^ (a + 1)) ^ K * (C_R + 2) * (u + 1) ^ ((a + 1) * c + d + r) := by
    rw [Nat.pow_add (u + 1) ((a + 1) * c + d) r]
    have hmul4 : ∀ X Y Z W : Nat, X * Y * (Z * W) = X * Z * (Y * W) := fun X Y Z W => by
      rw [Nat.mul_assoc X Y (Z * W), ← Nat.mul_assoc Y Z W, Nat.mul_comm Y Z,
          Nat.mul_assoc Z Y W, ← Nat.mul_assoc X Z (Y * W)]
    rw [← Nat.mul_assoc 4, ← Nat.mul_assoc 4, hmul4]
  rw [hrearr] at hmul; omega


/-! ============================================================================
    PART 3 (PILLAR 2 — `[机证]`):
    EXACT ALGEBRAIC RESOLUTION OF `45F OpNet` vs `LS10FusedNet` `SqFF` DIVERGENCE!
    - Exact functional composition & inversion laws on `45F` `PAHomeo` (`evalPt`)
    - Exact `xGenPowPA` closure & constant `SegSLP` compression (`≤ 3` rules)
    - Unconditional `ls10Beta` strict contraction at `x = 1` (`(ls10Beta w)(1) < 1`),
      fast-branch trapping of chained `ls10Beta^[k+1]`, and `slopeShiftDefect` law
    - Exact 8-step `a1Wire` divergence: `a1Wire op45Beta = gSq` (`P: 5→6→8`, `SqFF` fires!)
      vs `a1Wire ls10Beta = PAHomeo.id` (`P = 1`, `SqFF = 0` for ALL `SqPowFF(k)`!)
    - Grand Master Capstone (`track50b_hierarchical_segslp_and_ls10_sqff_master`)
    ============================================================================ -/

/-! ### 3A. Exact Functional Composition & Inverse Laws on `45F` `PAHomeo.evalPt` (`[机证]`) -/

theorem DyadPos.cmp_flip_lt_gt {a b : DyadPos} (h : a.cmp b = .lt) : b.cmp a = .gt :=
  (DyadPos.cmp_gt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h)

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
            dsimp only
            conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp dyH = x.cmp h.dx := DyadPos.cmp_scale x h.dx h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' (gRem :: gs') (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some dyH)]; simp only [optAddRight]
            conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left dyH _, DyadPos.add_sub_left dyH _]; dsimp only
            rw [DyadPos.scale_add_exp]
        | eq =>
          dsimp only
          have heq_g : h.dx.scale h.logSlope = g.dx := (DyadPos.cmp_eq_iff _ _).mp hcmp
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp h.dx with
          | lt | eq =>
            dsimp only
            conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp h.dx := by
              rw [← heq_g]; exact DyadPos.cmp_scale x h.dx h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' gs' (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some (h.dx.scale h.logSlope))]; simp only [optAddRight]
            rw [heq_g]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only
            rw [← heq_g, DyadPos.scale_add_exp]
        | gt =>
          dsimp only
          let dxUsed := g.dx.scale (-h.logSlope)
          let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
          have hdx_sc : dxUsed.scale h.logSlope = g.dx := by
            dsimp only [dxUsed]; rw [DyadPos.scale_add_exp]
            have : -h.logSlope + h.logSlope = 0 := by omega
            rw [this, DyadPos.scale_zero]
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
            dsimp only
            conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp dxUsed := by
              rw [← hdx_sc]; exact DyadPos.cmp_scale x dxUsed h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih (hRem :: hs') gs' (x.sub dxUsed) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq (hRem :: hs') (x.sub dxUsed) (some (dxUsed.scale h.logSlope))]; simp only [optAddRight]
            rw [hdx_sc]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only
            have hsc2 : dxUsed.scale (h.logSlope + g.logSlope) = g.dx.scale g.logSlope := by
              rw [← DyadPos.scale_add_exp, hdx_sc]
            rw [hsc2]

/-- **`[机证]` Exact Functional Composition Law on `45F` `PAHomeo.evalPt`**:
    `(PAHomeo.comp h g).evalPt x = g.evalPt (h.evalPt x)` for EVERY `h, g : PAHomeo` and `x : DyadPos`! -/
theorem theorem_comp_evalPt (h g : PAHomeo) (x : DyadPos) :
    (PAHomeo.comp h g).evalPt x = g.evalPt (h.evalPt x) := by
  unfold PAHomeo.evalPt PAHomeo.comp compAux; dsimp only
  rw [theorem_evalPtAux_simplifySegs]
  exact evalPtAux_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs x none (Nat.le_refl _)

theorem evalPtAux_invSegs_cancel (l : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux (invSegs l) (evalPtAux l x none) yAcc = optAddRight yAcc x := by
  induction l with
  | nil => intro x yAcc; unfold invSegs evalPtAux; cases yAcc <;> rfl
  | cons s rest ih =>
    intro x yAcc
    change evalPtAux (⟨s.dx.scale s.logSlope, -s.logSlope⟩ :: invSegs rest) (evalPtAux (s :: rest) x none) yAcc = _
    conv => lhs; arg 2; unfold evalPtAux
    cases hx : x.cmp s.dx with
    | lt | eq =>
      dsimp only; unfold evalPtAux
      rw [DyadPos.cmp_scale x s.dx s.logSlope, hx]; dsimp only
      rw [DyadPos.scale_add_exp, show s.logSlope + -s.logSlope = 0 by omega, DyadPos.scale_zero]
      cases yAcc <;> rfl
    | gt =>
      dsimp only
      rw [evalPtAux_yAcc_eq rest (x.sub s.dx) (some (s.dx.scale s.logSlope))]; simp only [optAddRight]
      unfold evalPtAux
      rw [DyadPos.cmp_gt_add_left (s.dx.scale s.logSlope) _, DyadPos.add_sub_left (s.dx.scale s.logSlope) _]
      dsimp only
      rw [DyadPos.scale_add_exp, show s.logSlope + -s.logSlope = 0 by omega, DyadPos.scale_zero]
      rw [ih (x.sub s.dx)]
      cases yAcc with
      | none => simp only [optAddRight]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hx
      | some y => simp only [optAddRight]; rw [DyadPos.add_assoc, DyadPos.add_comm s.dx, DyadPos.sub_add_cancel hx]

/-- **`[机证]` Exact Inverse-Cancellation Law on `45F` `PAHomeo` (`L · L⁻¹ = id` pointwise!)**:
    Explains the exact `26 / 26` mirror cancellations (`L = R⁻¹ ⇒ P_out = 1`) observed in the guided `LS10` siege! -/
theorem theorem_pa_inv_cancel_evalPt (g : PAHomeo) (x : DyadPos) :
    g.inv.evalPt (g.evalPt x) = x ∧ (PAHomeo.comp g g.inv).evalPt x = x := by
  have h1 : g.inv.evalPt (g.evalPt x) = x := by
    unfold PAHomeo.evalPt PAHomeo.inv; dsimp only
    rw [theorem_evalPtAux_simplifySegs]
    exact evalPtAux_invSegs_cancel g.segs x none
  exact ⟨h1, by rw [theorem_comp_evalPt, h1]⟩

theorem theorem_lift_evalPt_one (w : PAHomeo) : w.lift.evalPt DyadPos.one = DyadPos.one := by
  unfold PAHomeo.evalPt PAHomeo.lift; dsimp only
  rw [theorem_evalPtAux_simplifySegs]
  unfold evalPtAux
  have heq : DyadPos.one.cmp DyadPos.one = .eq := (DyadPos.cmp_eq_iff _ _).mpr rfl
  rw [heq]; rfl

theorem theorem_xGen_evalPt_one : PAHomeo.xGen.evalPt DyadPos.one = DyadPos.half := by decide

/-! ### 3B. Exact `xGenPowPA` Algebra, Constant `SegSLP` Size `≤ 3`, & `ls10Beta` vs `op45Beta` (`[机证]`) -/

def unitDescSegs : Nat → List Seg
  | 0 => []
  | k + 1 => ⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩ :: unitDescSegs k

def unitDescSegsShift (sh : Int) : Nat → List Seg
  | 0 => []
  | k + 1 => ⟨DyadPos.one, -((k + 1 : Nat) : Int) + sh⟩ :: unitDescSegsShift sh k

theorem unitDescSegs_length (k : Nat) : (unitDescSegs k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [unitDescSegs, ih]

theorem unitDescSegsShift_append (k n : Nat) :
    unitDescSegsShift (-(n : Int)) k ++ (if n = 0 then [] else ⟨DyadPos.one, -(n : Int)⟩ :: unitDescSegs (n - 1)) =
    unitDescSegs (k + n) := by
  induction k with
  | zero =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [unitDescSegsShift, List.nil_append, Nat.add_eq_zero,
                 Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.zero_add]; rfl
  | succ k ih =>
    simp only [unitDescSegsShift, List.cons_append, ih]
    have heq : k + 1 + n = (k + n) + 1 := by omega
    have hunf : unitDescSegs ((k + n) + 1) = ⟨DyadPos.one, -((k + n + 1 : Nat) : Int)⟩ :: unitDescSegs (k + n) := rfl
    rw [heq, hunf]
    have hs : -((k + 1 : Nat) : Int) + -(n : Int) = -((k + n + 1 : Nat) : Int) := by omega
    rw [hs]

def xGenPowSegs : Nat → List Seg
  | 0 => []
  | k + 1 => ⟨DyadPos.two, -((k + 1 : Nat) : Int)⟩ :: unitDescSegs k

theorem xGenPowSegs_length (m : Nat) : (xGenPowSegs m).length = m := by
  cases m with | zero => rfl | succ k => simp [xGenPowSegs, unitDescSegs_length]

theorem unitDescSegs_canonical (k : Nat) : CanonicalSegs (unitDescSegs k) := by
  induction k with
  | zero => simp [unitDescSegs, CanonicalSegs, slopesOf, AdjacentDistinct]
  | succ k ih =>
    unfold unitDescSegs CanonicalSegs slopesOf at ih ⊢
    cases k with
    | zero => simp [unitDescSegs, AdjacentDistinct]
    | succ k' =>
      simp only [unitDescSegs, List.map_cons, List.cons_append] at ih ⊢
      exact ⟨by omega, ih⟩

theorem xGenPowSegs_canonical (m : Nat) : CanonicalSegs (xGenPowSegs m) := by
  cases m with
  | zero => simp [xGenPowSegs, CanonicalSegs, slopesOf, AdjacentDistinct]
  | succ k =>
    unfold xGenPowSegs CanonicalSegs slopesOf
    have hc := unitDescSegs_canonical k
    unfold CanonicalSegs slopesOf at hc
    cases k with
    | zero => simp [unitDescSegs, AdjacentDistinct]
    | succ k' =>
      simp only [unitDescSegs, List.map_cons, List.cons_append] at hc ⊢
      exact ⟨by omega, hc⟩

def xGenPowPA (m : Nat) : PAHomeo := ⟨xGenPowSegs m, xGenPowSegs_canonical m⟩

theorem xGenPowPA_zero : xGenPowPA 0 = PAHomeo.id := PAHomeo.ext rfl
theorem xGenPowPA_one : xGenPowPA 1 = PAHomeo.xGen := PAHomeo.ext rfl
theorem xGenPowPA_pieces (m : Nat) : (xGenPowPA m).pieces = m + 1 := by
  unfold PAHomeo.pieces xGenPowPA; rw [xGenPowSegs_length]

def twoMinusPow2Neg (k : Nat) : DyadPos := ⟨2 ^ k - 1, -(k : Int)⟩

theorem twoMinusPow2Neg_mant (k : Nat) : (twoMinusPow2Neg k).mant = 2 ^ (k + 1) - 1 := by
  unfold DyadPos.mant twoMinusPow2Neg; dsimp only
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [Nat.pow_succ]; omega

theorem sub_two_pow2Neg (k : Nat) :
    DyadPos.two.sub (DyadPos.two.scale (-((k + 1 : Nat) : Int))) = twoMinusPow2Neg k := by
  unfold DyadPos.sub DyadPos.two DyadPos.scale
  have hge : (1 : Int) ≥ 1 + -((k + 1 : Nat) : Int) := by omega
  simp only [hge, ↓reduceIte, DyadPos.mant, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  have he1 : (1 - (1 + -((k + 1 : Nat) : Int))).toNat = k + 1 := by omega
  have he2 : 1 + -((k + 1 : Nat) : Int) = -(k : Int) := by omega
  rw [he1, he2]
  have hp : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  rw [stripTwos_odd (2 ^ (k + 1) - 1) (-(k : Int)) (by omega) hodd]
  unfold twoMinusPow2Neg; congr 1
  rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega

theorem sub_twoMinus_step (j : Nat) :
    (twoMinusPow2Neg (j + 1)).sub (DyadPos.one.scale (-((j + 1 : Nat) : Int))) = twoMinusPow2Neg j := by
  unfold DyadPos.sub DyadPos.one DyadPos.scale
  have hexp : (twoMinusPow2Neg (j + 1)).exp = -((j + 1 : Nat) : Int) := rfl
  simp only [hexp, Int.zero_add]
  have hge : -((j + 1 : Nat) : Int) ≥ -((j + 1 : Nat) : Int) := Int.le_refl _
  simp only [hge, ↓reduceIte]
  have h0 : (-((j + 1 : Nat) : Int) - -((j + 1 : Nat) : Int)).toNat = 0 := by omega
  rw [h0, Nat.pow_zero, Nat.mul_one]
  change stripTwos ((twoMinusPow2Neg (j + 1)).mant - 1) (-((j + 1 : Nat) : Int)) = twoMinusPow2Neg j
  rw [twoMinusPow2Neg_mant (j + 1)]
  have hp : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by omega)
  have h2m : 2 ^ (j + 2) - 1 - 1 = 2 * (2 ^ (j + 1) - 1) := by rw [Nat.pow_succ]; omega
  have hodd : (2 ^ (j + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
  have hpos : 0 < 2 ^ (j + 1) - 1 := by rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
  rw [h2m, stripTwos_double_odd (2 ^ (j + 1) - 1) (-((j + 1 : Nat) : Int)) hpos hodd]
  unfold twoMinusPow2Neg; congr 1
  · rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
  · omega

theorem cmp_pow2Neg_lt_twoMinus (j : Nat) :
    (DyadPos.one.scale (-((j + 1 : Nat) : Int))).cmp (twoMinusPow2Neg (j + 1)) = .lt := by
  unfold DyadPos.cmp DyadPos.one DyadPos.scale
  have hexp : (twoMinusPow2Neg (j + 1)).exp = -((j + 1 : Nat) : Int) := rfl
  simp only [hexp, Int.zero_add]
  have hge : -((j + 1 : Nat) : Int) ≥ -((j + 1 : Nat) : Int) := Int.le_refl _
  simp only [hge, ↓reduceIte]
  have h0 : (-((j + 1 : Nat) : Int) - -((j + 1 : Nat) : Int)).toNat = 0 := by omega
  rw [h0, Nat.pow_zero, Nat.mul_one]
  change compare 1 (twoMinusPow2Neg (j + 1)).mant = .lt
  rw [twoMinusPow2Neg_mant]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  exact (Nat.compare_eq_lt).mpr (by rw [Nat.pow_succ, Nat.pow_succ]; omega)

theorem compAuxFuel_unitDescSegs (fuel k : Nat) (s : Int) (gs' : List Seg)
    (hfl : k + 1 ≤ fuel) :
    compAuxFuel fuel (unitDescSegs k) (⟨twoMinusPow2Neg k, s⟩ :: gs') =
    unitDescSegsShift s k ++ ⟨DyadPos.one, s⟩ :: gs' := by
  induction k generalizing fuel with
  | zero => cases fuel with | zero => omega | succ f => rfl
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold unitDescSegs compAuxFuel; dsimp only
      rw [cmp_pow2Neg_lt_twoMinus j, sub_twoMinus_step j]; dsimp only
      rw [ih f (by omega)]; rfl

theorem theorem_xGenPowPA_comp_add (m n : Nat) :
    PAHomeo.comp (xGenPowPA m) (xGenPowPA n) = xGenPowPA (m + n) := by
  cases m with
  | zero =>
    rw [Nat.zero_add, xGenPowPA_zero]; apply PAHomeo.ext
    change simplifySegs (compAuxFuel (0 + (xGenPowSegs n).length) [] (xGenPowSegs n)) = xGenPowSegs n
    have hc : compAuxFuel (0 + (xGenPowSegs n).length) [] (xGenPowSegs n) = xGenPowSegs n := by
      rw [Nat.zero_add]; cases xGenPowSegs n with | nil => rfl | cons _ _ => rfl
    rw [hc]; exact simplifySegs_of_canonical _ (xGenPowSegs_canonical n)
  | succ k =>
    cases n with
    | zero =>
      rw [Nat.add_zero, xGenPowPA_zero]; apply PAHomeo.ext
      change simplifySegs (compAuxFuel ((xGenPowSegs (k + 1)).length + 0) (xGenPowSegs (k + 1)) []) = xGenPowSegs (k + 1)
      have hc : compAuxFuel ((xGenPowSegs (k + 1)).length + 0) (xGenPowSegs (k + 1)) [] = xGenPowSegs (k + 1) := by
        rw [Nat.add_zero]; simp [xGenPowSegs, compAuxFuel]
      rw [hc]; exact simplifySegs_of_canonical _ (xGenPowSegs_canonical (k + 1))
    | succ j =>
      apply PAHomeo.ext
      change simplifySegs (compAux (xGenPowSegs (k + 1)) (xGenPowSegs (j + 1))) = xGenPowSegs (k + 1 + (j + 1))
      unfold compAux; rw [xGenPowSegs_length, xGenPowSegs_length]
      have hfl : k + 1 + (j + 1) = (k + j + 1) + 1 := by omega
      rw [hfl]; unfold xGenPowSegs compAuxFuel; dsimp only
      have hcmp : (DyadPos.two.scale (-((k + 1 : Nat) : Int))).cmp DyadPos.two = .lt := by
        unfold DyadPos.cmp DyadPos.two DyadPos.scale
        have hnge : ¬ (1 + -((k + 1 : Nat) : Int) ≥ 1) := by omega
        simp only [hnge, ↓reduceIte, DyadPos.mant, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
        have he : (1 - (1 + -((k + 1 : Nat) : Int))).toNat = k + 1 := by omega
        rw [he]
        have hp : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
        exact (Nat.compare_eq_lt).mpr (by omega)
      rw [hcmp, sub_two_pow2Neg k]; dsimp only
      rw [compAuxFuel_unitDescSegs (k + j + 1) k (-((j + 1 : Nat) : Int)) (unitDescSegs j) (by omega)]
      have happ := unitDescSegsShift_append k (j + 1)
      simp only [Nat.add_eq_zero, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at happ
      rw [happ]
      have hsum : -((k + 1 : Nat) : Int) + -((j + 1 : Nat) : Int) = -((k + j + 1 + 1 : Nat) : Int) := by omega
      have hkj : k + (j + 1) = k + j + 1 := by omega
      rw [hsum, hkj]
      exact simplifySegs_of_canonical (xGenPowSegs (k + j + 2)) (xGenPowSegs_canonical (k + j + 2))

theorem theorem_xGenPowPA_ab_and_evalPt_one (m : Nat) :
    HasIntDelta (xGenPowPA m) ∧
    (xGenPowPA m).ab = (-(m : Int), -(m : Int)) ∧
    (xGenPowPA m).evalPt DyadPos.one = ⟨0, -(m : Int)⟩ := by
  have hab : HasIntDelta (xGenPowPA m) ∧ (xGenPowPA m).ab = (-(m : Int), -(m : Int)) := by
    induction m with
    | zero => rw [xGenPowPA_zero]; exact ⟨hasIntDelta_id, by decide⟩
    | succ k ih =>
      have hstep : xGenPowPA (k + 1) = PAHomeo.comp (xGenPowPA k) PAHomeo.xGen := by
        rw [← xGenPowPA_one, theorem_xGenPowPA_comp_add]
      rw [hstep]
      have hc := hasIntDelta_comp ih.1 hasIntDelta_xGen
      refine ⟨hc.1, ?_⟩
      rw [hc.2, ih.2]
      have hx : PAHomeo.xGen.ab = (-1, -1) := by decide
      rw [hx]; unfold abAdd; apply Prod.ext <;> dsimp only <;> omega
  have hev : (xGenPowPA m).evalPt DyadPos.one = ⟨0, -(m : Int)⟩ := by
    cases m with
    | zero => rfl
    | succ k =>
      unfold PAHomeo.evalPt xGenPowPA xGenPowSegs evalPtAux; dsimp only
      have hlt : DyadPos.one.cmp DyadPos.two = .lt := by decide
      rw [hlt]; rfl
  exact ⟨hab.1, hab.2, hev⟩

/-- **`[机证]` Constant `SegSLP` Compression `≤ 3` Rules for ALL `x_0^m` (`m ≥ 1`, Including `x_0^{2^k}`!)**: -/
theorem theorem_segSlp_compresses_xGenPow_const (m : Nat) (hm : 1 ≤ m) :
    HasSegSlpBound (xGenPowPA m) 3 := by
  cases m with
  | zero => omega
  | succ k =>
    let rules : List SegRule :=
      [ .single ⟨DyadPos.two, -((k + 1 : Nat) : Int)⟩
      , .geomRun DyadPos.one 0 (-(k : Int)) 1 k
      , .cat 0 1 ]
    have hwf : SegRulesWF rules := fun i hi => by
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by simp [rules] at hi; omega
      rcases hcases with rfl | rfl | rfl <;> simp [rules, SegRule.wf]
    let G : SegSLP := ⟨rules, hwf, 2, by simp [rules]⟩
    have hexp_run : ∀ (len j : Nat),
        expandGeomRunAux DyadPos.one 0 (-((j + len : Nat) : Int)) 1 j len = unitDescSegs len := by
      intro len; induction len with
      | zero => intro _; rfl
      | succ n ih =>
        intro j; unfold expandGeomRunAux unitDescSegs
        have hsc : DyadPos.one.scale ((j : Int) * 0) = DyadPos.one := by unfold DyadPos.one DyadPos.scale; simp
        have hsl : -((j + (n + 1) : Nat) : Int) + (j : Int) * 1 = -((n + 1 : Nat) : Int) := by omega
        rw [hsc, hsl]; congr 1
        have hstep : -((j + (n + 1) : Nat) : Int) = -(((j + 1) + n : Nat) : Int) := by omega
        rw [hstep]; exact ih (j + 1)
    have hrun_k : expandGeomRunAux DyadPos.one 0 (-(k : Int)) 1 0 k = unitDescSegs k := by
      simpa using hexp_run k 0
    refine ⟨G, ?_, by simp [G, rules, SegSLP.size]⟩
    apply PAHomeo.ext
    change simplifySegs (expandRule rules 2) = xGenPowSegs (k + 1)
    rw [expandRule_eq_of_getElem? hwf (show rules[2]? = some (.cat 0 1) by rfl)]; dsimp only
    rw [expandRule_eq_of_getElem? hwf (show rules[0]? = some (.single ⟨DyadPos.two, -((k + 1 : Nat) : Int)⟩) by rfl),
        expandRule_eq_of_getElem? hwf (show rules[1]? = some (.geomRun DyadPos.one 0 (-(k : Int)) 1 k) by rfl)]
    dsimp only; rw [hrun_k]
    exact simplifySegs_of_canonical _ (xGenPowSegs_canonical (k + 1))

/-! ### 3C. Exact `op45Beta` vs `ls10Beta` Operators, Contraction Law, Fast-Branch Trapping, & `A1` Divergence (`[机证]`) -/

/-- Exact `45F OpNet` `Beta` (`lam >< app`) wire operator: unconditionally `lift(w) · x_0` (`xBridge`). -/
def op45Beta (w : PAHomeo) : PAHomeo :=
  PAHomeo.comp w.lift PAHomeo.xGen

/-- Exact `LS10FusedNet` `Beta` (`lam >< app`) wire operator (`ls10_fused_proto.py` `step_pair`):
    branches piecewise on `w(1) ≤ 1` (`fast_branch: x_0 · w`, `slow_branch: lift(w) · x_0`)! -/
def ls10Beta (w : PAHomeo) : PAHomeo :=
  if (w.evalPt DyadPos.one).cmp DyadPos.one ≠ .gt then
    PAHomeo.comp PAHomeo.xGen w
  else
    PAHomeo.comp w.lift PAHomeo.xGen

/-- Slope-minus-shift abelian defect `Δ(g) := g.ab.1 - g.ab.2` (0 on `⟨x_0⟩` and `[F, F]`, `+1` on `x_1 · x_0`). -/
def slopeShiftDefect (g : PAHomeo) : Int := g.ab.1 - g.ab.2

/-- **`[机证]` Exact `⟨x_0⟩` Closure of `ls10Beta` vs Escape of `op45Beta`**:
    - `ls10Beta (x_0^m) = x_0^{m+1}` for ALL `m : Nat` (stays trapped inside abelian `⟨x_0⟩`, `Δ = 0`),
    - `op45Beta (x_0^1) = x_1 · x_0 ≠ x_0^2` (`Δ = +1`, escaping `⟨x_0⟩` at step 1!). -/
theorem theorem_ls10Beta_preserves_xGenPow (m : Nat) :
    ls10Beta (xGenPowPA m) = xGenPowPA (m + 1) ∧ slopeShiftDefect (xGenPowPA m) = 0 := by
  have hinfo := theorem_xGenPowPA_ab_and_evalPt_one m
  have hle : ((xGenPowPA m).evalPt DyadPos.one).cmp DyadPos.one ≠ .gt := by
    rw [hinfo.2.2]
    unfold DyadPos.cmp DyadPos.one DyadPos.mant
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have hnge : ¬ (-(m : Int) ≥ 0) := by omega
      simp only [hnge, ↓reduceIte]
      have hgt : 1 < 2 ^ (0 - -(m : Int)).toNat := by
        have hpos : 1 ≤ (0 - -(m : Int)).toNat := by omega
        have : 2 ≤ 2 ^ (0 - -(m : Int)).toNat := by
          have : (0 - -(m : Int)).toNat = ((0 - -(m : Int)).toNat - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; have := Nat.one_le_pow ((0 - -(m : Int)).toNat - 1) 2 (by omega); omega
        omega
      have hlt : compare 1 (1 * 2 ^ (0 - -(m : Int)).toNat) = .lt := (Nat.compare_eq_lt).mpr (by omega)
      simp only [Nat.mul_zero, Nat.zero_add, hlt]; intro hc; cases hc
  unfold ls10Beta; rw [if_pos hle, ← xGenPowPA_one, theorem_xGenPowPA_comp_add, Nat.add_comm]
  refine ⟨rfl, ?_⟩
  unfold slopeShiftDefect; rw [hinfo.2.1]; omega

theorem theorem_op45Beta_leaves_xGenPow :
    op45Beta (xGenPowPA 1) ≠ xGenPowPA 2 ∧ slopeShiftDefect (op45Beta (xGenPowPA 1)) = 1 := by
  have hdef : slopeShiftDefect (op45Beta (xGenPowPA 1)) = 1 := by
    unfold slopeShiftDefect op45Beta xGenPowPA xGenPowSegs unitDescSegs PAHomeo.lift PAHomeo.comp
    decide
  refine ⟨?_, hdef⟩
  intro heq
  have h0 := (theorem_ls10Beta_preserves_xGenPow 2).2
  rw [heq] at hdef; omega

/-- **`[机证]` UNCONDITIONAL STRICT CONTRACTION & DEFECT LAW OF `ls10Beta`**:
    For EVERY `w : PAHomeo` with `HasIntDelta w`:
    1. `(ls10Beta w)(1) < 1` UNCONDITIONALLY (on BOTH fast AND slow branches!),
    2. Fast branch (`w(1) ≤ 1`): `ab(ls10Beta w) = (w.ab.1 - 1, w.ab.2 - 1)` and `Δ(ls10Beta w) = Δ(w)` (defect conserved!),
    3. Slow branch (`w(1) > 1`): `ab(ls10Beta w) = (-1, w.ab.2 - 1)` and `Δ(ls10Beta w) = -w.ab.2`. -/
theorem theorem_ls10Beta_contraction_and_defect_law (w : PAHomeo) (hw : HasIntDelta w) :
    HasIntDelta (ls10Beta w) ∧
    ((ls10Beta w).evalPt DyadPos.one).cmp DyadPos.one = .lt ∧
    ((w.evalPt DyadPos.one).cmp DyadPos.one ≠ .gt →
      ls10Beta w = PAHomeo.comp PAHomeo.xGen w ∧
      (ls10Beta w).ab = (w.ab.1 - 1, w.ab.2 - 1) ∧
      slopeShiftDefect (ls10Beta w) = slopeShiftDefect w) ∧
    ((w.evalPt DyadPos.one).cmp DyadPos.one = .gt →
      ls10Beta w = PAHomeo.comp w.lift PAHomeo.xGen ∧
      (ls10Beta w).ab = (-1, w.ab.2 - 1) ∧
      slopeShiftDefect (ls10Beta w) = -w.ab.2) := by
  have hxab : PAHomeo.xGen.ab = (-1, -1) := by decide
  have hhalf_lt : DyadPos.half.cmp DyadPos.one = .lt := by decide
  by_cases hle : (w.evalPt DyadPos.one).cmp DyadPos.one ≠ .gt
  · have hls : ls10Beta w = PAHomeo.comp PAHomeo.xGen w := by unfold ls10Beta; rw [if_pos hle]
    have hc := hasIntDelta_comp hasIntDelta_xGen hw
    have hab : (ls10Beta w).ab = (w.ab.1 - 1, w.ab.2 - 1) := by
      rw [hls, hc.2, hxab]; unfold abAdd; apply Prod.ext <;> dsimp only <;> omega
    have hdef : slopeShiftDefect (ls10Beta w) = slopeShiftDefect w := by
      unfold slopeShiftDefect; rw [hab]; omega
    have hlt1 : ((ls10Beta w).evalPt DyadPos.one).cmp DyadPos.one = .lt := by
      rw [hls, theorem_comp_evalPt, theorem_xGen_evalPt_one]
      have hmono := theorem_pa_evalPt_strictMono w hhalf_lt
      rw [DyadPos.cmp_lt_iff_dyadInt_lt] at hmono ⊢
      cases hcmp : (w.evalPt DyadPos.one).cmp DyadPos.one with
      | gt => exact absurd hcmp hle
      | eq => exact DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadPos.cmp_eq_eqv hcmp) hmono
      | lt => exact DyadInt.lt_trans hmono ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hcmp)
    exact ⟨hls ▸ hc.1, hlt1, fun _ => ⟨hls, hab, hdef⟩, fun hgt => absurd hgt hle⟩
  · have hgt : (w.evalPt DyadPos.one).cmp DyadPos.one = .gt := by
      cases hc : (w.evalPt DyadPos.one).cmp DyadPos.one with
      | gt => rfl
      | lt | eq => exfalso; exact hle (by rw [hc]; intro c; cases c)
    have hls : ls10Beta w = PAHomeo.comp w.lift PAHomeo.xGen := by unfold ls10Beta; rw [if_neg hle]
    have hlift := hasIntDelta_lift hw
    have hxb := hasIntDelta_comp hlift.1 hasIntDelta_xGen
    have hab : (ls10Beta w).ab = (-1, w.ab.2 - 1) := by
      rw [hls, hxb.2, hlift.2, hxab]; unfold abAdd; apply Prod.ext <;> dsimp only <;> omega
    have hdef : slopeShiftDefect (ls10Beta w) = -w.ab.2 := by
      unfold slopeShiftDefect; rw [hab]; omega
    have hlt1 : ((ls10Beta w).evalPt DyadPos.one).cmp DyadPos.one = .lt := by
      rw [hls, theorem_comp_evalPt, theorem_lift_evalPt_one, theorem_xGen_evalPt_one]
      exact hhalf_lt
    exact ⟨hls ▸ hxb.1, hlt1, fun h => absurd hgt h, fun _ => ⟨hls, hab, hdef⟩⟩

/-- Iterated operator application `iterOp f k w = f^k(w)`. -/
def iterOp (f : PAHomeo → PAHomeo) : Nat → PAHomeo → PAHomeo
  | 0, w => w
  | k + 1, w => f (iterOp f k w)

/-- **`[机证]` Fast-Branch Trapping Law for Chained `ls10Beta`**:
    After ANY single `ls10Beta` step, EVERY subsequent chained `ls10Beta` (`ls10Beta^{k+1}(w)`)
    satisfies `evalPt 1 < 1`, stays strictly on the fast `x_0`-premultiplication branch, and
    preserves `slopeShiftDefect` identically for ALL `k : Nat`! -/
theorem theorem_ls10Beta_iter_traps_fast_branch (w : PAHomeo) (hw : HasIntDelta w) (k : Nat) :
    HasIntDelta (iterOp ls10Beta (k + 1) w) ∧
    ((iterOp ls10Beta (k + 1) w).evalPt DyadPos.one).cmp DyadPos.one = .lt ∧
    (iterOp ls10Beta (k + 1) w).ab = ((ls10Beta w).ab.1 - (k : Int), (ls10Beta w).ab.2 - (k : Int)) ∧
    slopeShiftDefect (iterOp ls10Beta (k + 1) w) = slopeShiftDefect (ls10Beta w) := by
  induction k with
  | zero =>
    have h1 := theorem_ls10Beta_contraction_and_defect_law w hw
    exact ⟨h1.1, h1.2.1, by simp [iterOp], rfl⟩
  | succ k ih =>
    have hstep := theorem_ls10Beta_contraction_and_defect_law (iterOp ls10Beta (k + 1) w) ih.1
    have hle : ((iterOp ls10Beta (k + 1) w).evalPt DyadPos.one).cmp DyadPos.one ≠ .gt := by
      rw [ih.2.1]; intro c; cases c
    have hfast := hstep.2.2.1 hle
    refine ⟨hstep.1, hstep.2.1, ?_, ?_⟩
    · change (ls10Beta (iterOp ls10Beta (k + 1) w)).ab = _
      rw [hfast.2.1, ih.2.2.1]; apply Prod.ext <;> dsimp only <;> omega
    · change slopeShiftDefect (ls10Beta (iterOp ls10Beta (k + 1) w)) = _
      rw [hfast.2.2, ih.2.2.2]

/-- Exact Sprint 49B `[F, F]` `SqFF` generator `g_sq` (`P = 5`, support `[1/4, 1/2]`, `P(g_sq²) = 6`, `P(g_sq⁴) = 8`). -/
def gSqSegs : List Seg :=
  [⟨⟨0, -2⟩, 0⟩, ⟨⟨0, -4⟩, 1⟩, ⟨⟨0, -4⟩, 0⟩, ⟨⟨0, -3⟩, -1⟩]

def gSq : PAHomeo := ⟨gSqSegs, by simp [gSqSegs, CanonicalSegs, slopesOf, AdjacentDistinct]⟩

/-- Exact 8-step `A1(d) = (((λp q. p) (λv. d) I) I)` active-wire algebra parameterized by `betaOp`! -/
def a1Wire (betaOp : PAHomeo → PAHomeo) : PAHomeo :=
  let b1  := betaOp PAHomeo.id
  let c22 := PAHomeo.comp b1.inv PAHomeo.xInv
  let b2  := betaOp PAHomeo.xGen
  let c25 := PAHomeo.comp c22 b2
  let b3  := betaOp c25
  let c28 := PAHomeo.comp PAHomeo.xInv b3
  PAHomeo.comp (PAHomeo.comp PAHomeo.xInv c28) PAHomeo.xGen

/-- Repeated self-squaring tower `iterSq g k = g^{2^k}` (modeling `SqPowFF(k)`!). -/
def iterSq (g : PAHomeo) : Nat → PAHomeo
  | 0 => g
  | k + 1 => PAHomeo.comp (iterSq g k) (iterSq g k)

/-- **`[机证]` PILLAR 2 CROWN JEWEL — EXACT ALGEBRAIC RESOLUTION OF `45F OpNet` vs `LS10FusedNet` `SqFF` DIVERGENCE!**
    On the EXACT same 8-step `A1` active wire (`SqPowFF(k)` / `SQ_LAMDUP_ORIG` engine):
    - Under `op45Beta` (`45F OpNet`): `a1Wire op45Beta = gSq ∈ [F, F]` with `P = 5`, `P(gSq²) = 6 > 5`, `P(gSq⁴) = 8 > 6` (`SqFF` fires!),
    - Under `ls10Beta` (`LS10FusedNet`): `a1Wire ls10Beta = PAHomeo.id`, so for EVERY `k : Nat`,
      `iterSq (a1Wire ls10Beta) k = PAHomeo.id` (`P = 1`, `SqFF = 0` for the ENTIRE `SqPowFF(k)` tower)! -/
theorem theorem_a1_45f_vs_ls10_exact_divergence :
    a1Wire op45Beta = gSq ∧
    HasIntDelta gSq ∧
    gSq.ab = abZero ∧
    gSq.pieces = 5 ∧
    (PAHomeo.comp gSq gSq).pieces = 6 ∧
    (iterSq gSq 2).pieces = 8 ∧
    a1Wire ls10Beta = PAHomeo.id ∧
    (∀ k : Nat, iterSq (a1Wire ls10Beta) k = PAHomeo.id ∧ (iterSq (a1Wire ls10Beta) k).pieces = 1) := by
  have h45 : a1Wire op45Beta = gSq := PAHomeo.ext (by decide)
  have hdg : HasIntDelta gSq := ⟨0, by unfold segsDelta gSq gSqSegs segDelta DyadInt.eqv; decide⟩
  have hab : gSq.ab = abZero := by decide
  have hp5 : gSq.pieces = 5 := by decide
  have hp6 : (PAHomeo.comp gSq gSq).pieces = 6 := by decide
  have hp8 : (iterSq gSq 2).pieces = 8 := by decide
  have hls : a1Wire ls10Beta = PAHomeo.id := PAHomeo.ext (by decide)
  have hid_sq : ∀ k : Nat, iterSq PAHomeo.id k = PAHomeo.id := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => unfold iterSq; rw [ih]; exact PAHomeo.ext (by decide)
  refine ⟨h45, hdg, hab, hp5, hp6, hp8, hls, fun k => ?_⟩
  rw [hls, hid_sq k]; exact ⟨rfl, rfl⟩

/-! ============================================================================
    GRAND MASTER CAPSTONE (TRACK 50B — `[证伪]` + `[机证]`):
    ============================================================================ -/

/-- **`[证伪]` + `[机证]` TRACK 50B GRAND MASTER THEOREM (`track50b_hierarchical_segslp_and_ls10_sqff_master`)**:
    1. **Pillar 1A (`[证伪]`/`[机证]`)**: Binary-ruler Cantor `[F, F]` family `rulerFF k` (`HasIntDelta`, `ab = (0,0)`,
       `pieces = 3(2^k - 1) + 1`) EXPONENTIALLY REFUTES flat periodic-block `SegBlock` (`3(2^k - 1) ≤ 4 · B.size`,
       `¬ ∃ C d, ∀ k, HasPSlpBound (rulerFF k) (C * (k+1)^d)`).
    2. **Pillar 1B (`[机证]`)**: Full hierarchical `SegSLP` strictly generalizes `SegBlock` (`HasPSlpBound g k → HasSegSlpBound g (2k+1)`),
       is closed under `inv` (0 overhead) and `lift` (`+2`), compresses `x_0^m` to `≤ 3`, compresses `rulerFF k` to `7k + 1`
       and `fibFF k` to `≤ k + 10`, supports exact verified `O(size · log(maxReps + 1))` `DetPolyRAM` point evaluation & comparison,
       and upgrades `48B/49B`'s constructive zero-`Classical.choice` quotient bound (`dd_amp_quot_gram ≤ c · log₂(u+1) + K ⇒ DetPolyRAM`).
    3. **Pillar 2 (`[机证]`)**: Exact algebraic resolution of `45F OpNet` vs `LS10FusedNet` `SqFF` divergence:
       `ls10Beta` preserves `⟨x_0⟩` (`ls10Beta (x_0^m) = x_0^{m+1}`), unconditionally contracts `1` (`(ls10Beta w)(1) < 1`),
       traps all chained `ls10Beta^{k+1}` in the defect-conserving fast branch, and collapses `A1` (`a1Wire op45Beta = gSq` with
       `P: 5→6→8` vs `a1Wire ls10Beta = id` with `iterSq = id, P = 1, SqFF = 0` for all `k`)! -/
theorem track50b_hierarchical_segslp_and_ls10_sqff_master :
    -- Pillar 1A: Exponential Refutation of Flat Periodic-Block `SegBlock` Inside `[F, F]`
    ((∀ k : Nat, HasIntDelta (rulerFF k) ∧ (rulerFF k).ab = abZero ∧ (rulerFF k).pieces = 3 * (2 ^ k - 1) + 1) ∧
     (∀ k : Nat, ∀ B : SegBlock, B.toPA = rulerFF k → 3 * (2 ^ k - 1) ≤ 4 * B.size) ∧
     (¬ ∃ C d : Nat, ∀ k : Nat, HasPSlpBound (rulerFF k) (C * (k + 1) ^ d))) ∧
    -- Pillar 1B: Full Hierarchical `SegSLP` Linear Compression, Embedding, & Verified `DetPolyRAM` Eval/Compare
    ((∀ k : Nat, HasSegSlpBound (rulerFF k) (7 * k + 1)) ∧
     (∀ k : Nat, HasIntDelta (fibFF k) ∧ (fibFF k).ab = abZero ∧ (fibFF k).pieces = 3 * fibNat k + 1 ∧ HasSegSlpBound (fibFF k) (k + 10)) ∧
     (∀ m : Nat, 1 ≤ m → HasSegSlpBound (xGenPowPA m) 3) ∧
     (∀ g k, HasPSlpBound g k → HasSegSlpBound g (2 * k + 1)) ∧
     (∀ (G : SegSLP) (x : DyadPos), evalSegSLP G x = G.toPA.evalPt x ∧ G.totalEvalSteps ≤ 4 * G.size * (log2Nat (G.maxReps + 1) + 2) + 1)) ∧
    -- Pillar 2: Exact Algebraic Resolution of `LS10FusedNet` vs `45F OpNet` `SqFF` Divergence
    ((∀ m : Nat, ls10Beta (xGenPowPA m) = xGenPowPA (m + 1) ∧ slopeShiftDefect (xGenPowPA m) = 0) ∧
     (op45Beta (xGenPowPA 1) ≠ xGenPowPA 2 ∧ slopeShiftDefect (op45Beta (xGenPowPA 1)) = 1) ∧
     (∀ (w : PAHomeo) (k : Nat), HasIntDelta w →
       ((iterOp ls10Beta (k + 1) w).evalPt DyadPos.one).cmp DyadPos.one = .lt ∧
       slopeShiftDefect (iterOp ls10Beta (k + 1) w) = slopeShiftDefect (ls10Beta w)) ∧
     (a1Wire op45Beta = gSq ∧ gSq.ab = abZero ∧ gSq.pieces = 5 ∧ (PAHomeo.comp gSq gSq).pieces = 6 ∧ (iterSq gSq 2).pieces = 8 ∧
      a1Wire ls10Beta = PAHomeo.id ∧ (∀ k : Nat, iterSq (a1Wire ls10Beta) k = PAHomeo.id ∧ (iterSq (a1Wire ls10Beta) k).pieces = 1))) := by
  refine ⟨⟨theorem_rulerFF_exact, theorem_flat_segBlock_refuted_by_rulerFF.1, theorem_flat_segBlock_refuted_by_rulerFF.2⟩,
          ⟨fun k => (theorem_segSlp_compresses_rulerFF_linear k).2.2.2,
           fun k => ⟨(theorem_fibFF_exact k).1, (theorem_fibFF_exact k).2.1, (theorem_fibFF_exact k).2.2,
                     (theorem_segSlp_compresses_fibFF_linear k).2.2.2⟩,
           theorem_segSlp_compresses_xGenPow_const,
           fun _ _ h => theorem_segSlp_embed_segBlock h,
           fun G x => ⟨theorem_evalSegSLP_sound G x, theorem_evalSegSLP_polyram_cost G⟩⟩,
          ⟨theorem_ls10Beta_preserves_xGenPow,
           theorem_op45Beta_leaves_xGenPow,
           fun w k hw => ⟨(theorem_ls10Beta_iter_traps_fast_branch w hw k).2.1,
                          (theorem_ls10Beta_iter_traps_fast_branch w hw k).2.2.2⟩,
           ⟨theorem_a1_45f_vs_ls10_exact_divergence.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.2.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.2.2.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.2.2.2.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.2.2.2.2.1,
            theorem_a1_45f_vs_ls10_exact_divergence.2.2.2.2.2.2.2⟩⟩⟩

end S8S10.HierarchicalSegSLPAndLS10SqFFAudit
