/-!
# Sprint 51 — Track 51B (Candidate 101 / s8s10-cdd101):
# Constructive Online `SegSLP` Composition (`compSegSLP`), Disjoint-Support & Overlap Accounting,
# Constant-Size `SegSLP` Compression of `w_A^{2^k}` / `w_mid^{2^k}`, and Pure-Kernel Certification
# of `LS10FusedNet SqFF >= 1` on `direct_utUA^3(KI_3)` (`astSize = 83`, `165` Steps)

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external dependencies (`Init`-only)
- ZERO forbidden escape-hatch tokens or custom assumptions
- ZERO `Classical.choice` on all constructive `SegSLP`, `compSegSLP`, `DetPolyRAM`, and `LS10Net` kernel theorems!
-/

namespace S8S10.SegSLPCompositionAndLS10UtUACrucible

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


/-! ============================================================================
    PART 1 (PILLAR 1 — `[机证]`):
    CONSTRUCTIVE ONLINE `SegSLP` COMPOSITION (`compSegSLP`), DISJOINT-SUPPORT
    COMMUTING SPLICING (`compSegSLPDisjoint`), INTERVAL SPLITTING BY OUTPUT
    HEIGHT (`splitRuleByY`), & EXACT BREAKPOINT-OVERLAP ACCOUNTING!
    ============================================================================ -/

/-! ### 1A. Exact Pointwise Extensionality of Canonical `PAHomeo` (`theorem_pa_ext_of_evalPt`) -/

theorem DyadPos.scale_inj {a : DyadPos} {s1 s2 : Int} (h : a.scale s1 = a.scale s2) : s1 = s2 := by
  cases a with | mk oh e =>
    unfold DyadPos.scale at h
    injection h with _ he
    omega

theorem DyadPos.add_left_cancel {a b c : DyadPos} (h : a.add b = a.add c) : b = c := by
  have hsub := congrArg (fun d => d.sub a) h
  dsimp only at hsub
  rwa [DyadPos.add_sub_left, DyadPos.add_sub_left] at hsub

theorem DyadPos.cmp_flip_gt_lt {a b : DyadPos} (h : a.cmp b = .gt) : b.cmp a = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h)

theorem DyadPos.cmp_lt_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c = .lt) :
    a.cmp c = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt a c).mpr
    (DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h1)
                      ((DyadPos.cmp_lt_iff_dyadInt_lt b c).mp h2))

theorem DyadPos.cmp_le_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c ≠ .gt) :
    a.cmp c ≠ .gt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq =>
    have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt =>
    cases hc2 : b.cmp c with
    | gt => exact absurd hc2 h2
    | eq =>
      have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; rw [hc1]; intro c; cases c
    | lt =>
      rw [DyadPos.cmp_lt_trans hc1 hc2]; intro c; cases c

theorem DyadPos.cmp_lt_le_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c ≠ .gt) :
    a.cmp c = .lt := by
  cases hc2 : b.cmp c with
  | gt => exact absurd hc2 h2
  | eq => have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; exact h1
  | lt => exact DyadPos.cmp_lt_trans h1 hc2

theorem DyadPos.cmp_le_lt_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c = .lt) :
    a.cmp c = .lt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt => exact DyadPos.cmp_lt_trans hc1 h2

theorem DyadPos.cmp_add_right_le {a b c : DyadPos} (h : a.cmp b ≠ .gt) :
    (a.add c).cmp (b.add c) ≠ .gt := by
  cases hc : a.cmp b with
  | gt => exact absurd hc h
  | eq =>
    have heq := (DyadPos.cmp_eq_iff a b).mp hc; subst heq
    rw [(DyadPos.cmp_eq_iff _ _).mpr rfl]; intro k; cases k
  | lt =>
    have hlt : (a.add c).cmp (b.add c) = .lt := by
      rw [DyadPos.cmp_lt_iff_dyadInt_lt]
      have h1 := (DyadPos.cmp_lt_iff_dyadInt_lt a b).mp hc
      have h2 := DyadInt.add_lt_add_left (DyadInt.ofDyadPos c) h1
      have hca : (DyadInt.ofDyadPos (a.add c)).eqv ((DyadInt.ofDyadPos c).add (DyadInt.ofDyadPos a)) :=
        DyadInt.eqv_trans (DyadPos.add_eqv a c) (DyadInt.add_comm_eqv _ _)
      have hcb : (DyadInt.ofDyadPos (b.add c)).eqv ((DyadInt.ofDyadPos c).add (DyadInt.ofDyadPos b)) :=
        DyadInt.eqv_trans (DyadPos.add_eqv b c) (DyadInt.add_comm_eqv _ _)
      exact DyadInt.lt_congr (DyadInt.eqv_symm hca) (DyadInt.eqv_symm hcb) h2
    rw [hlt]; intro k; cases k

theorem DyadPos.cmp_self_eq (a : DyadPos) : a.cmp a = .eq :=
  (DyadPos.cmp_eq_iff a a).mpr rfl

theorem evalPtAux_head_le (s : Seg) (rest : List Seg) (x : DyadPos) (hx : x.cmp s.dx ≠ .gt) :
    evalPtAux (s :: rest) x none = x.scale s.logSlope := by
  unfold evalPtAux
  cases hc : x.cmp s.dx with
  | gt => exact absurd hc hx
  | lt | eq => rfl

theorem evalPtAux_head_gt (s : Seg) (rest : List Seg) (y : DyadPos) :
    evalPtAux (s :: rest) (s.dx.add y) none = (s.dx.scale s.logSlope).add (evalPtAux rest y none) := by
  conv => lhs; unfold evalPtAux
  rw [DyadPos.cmp_gt_add_left s.dx y, DyadPos.add_sub_left s.dx y]
  dsimp only
  rw [evalPtAux_yAcc_eq rest y (some (s.dx.scale s.logSlope))]
  rfl

theorem canonical_cons_tail {s : Seg} {rest : List Seg} (hc : CanonicalSegs (s :: rest)) :
    CanonicalSegs rest := by
  unfold CanonicalSegs slopesOf at hc ⊢
  cases rest with
  | nil => simp [AdjacentDistinct]
  | cons t ts =>
    simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc ⊢
    exact hc.2

theorem canonical_cons_slope_ne_next {s t : Seg} {rest : List Seg}
    (hc : CanonicalSegs (s :: t :: rest)) : s.logSlope ≠ t.logSlope := by
  unfold CanonicalSegs slopesOf at hc
  simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc
  exact hc.1

theorem canonical_singleton_ne_zero {s : Seg} (hc : CanonicalSegs [s]) : s.logSlope ≠ 0 := by
  unfold CanonicalSegs slopesOf at hc
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct] at hc
  exact hc.1

/-- **`[机证]` Exact Pointwise Extensionality of Canonical `List Seg` / `PAHomeo`**:
    Two canonical `PAHomeo`s agreeing on EVERY `x : DyadPos` are structurally identical! -/
theorem canonical_eq_of_evalPtAux (l1 l2 : List Seg)
    (hc1 : CanonicalSegs l1) (hc2 : CanonicalSegs l2)
    (heq : ∀ x : DyadPos, evalPtAux l1 x none = evalPtAux l2 x none) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons s2 r2 =>
      have hs0 : s2.logSlope = 0 := by
        have h := heq s2.dx
        simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s2.dx.scale 0 = s2.dx.scale s2.logSlope := by rw [DyadPos.scale_zero]; exact h
        exact (DyadPos.scale_inj hsc).symm
      cases r2 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc2)
      | cons t2 r2' =>
        have hne := canonical_cons_slope_ne_next hc2
        have h := heq (s2.dx.add t2.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t2 r2' t2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h
        rw [hs0, DyadPos.scale_zero] at h
        have ht : t2.dx = t2.dx.scale t2.logSlope := DyadPos.add_left_cancel h
        have ht0 : t2.logSlope = 0 := by
          have : t2.dx.scale 0 = t2.dx.scale t2.logSlope := by rw [DyadPos.scale_zero]; exact ht
          exact (DyadPos.scale_inj this).symm
        exact absurd (hs0.trans ht0.symm) hne
  | cons s1 r1 ih =>
    cases l2 with
    | nil =>
      have hs0 : s1.logSlope = 0 := by
        have h := heq s1.dx
        simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s1.dx.scale s1.logSlope = s1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact h
        exact DyadPos.scale_inj hsc
      cases r1 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc1)
      | cons t1 r1' =>
        have hne := canonical_cons_slope_ne_next hc1
        have h := heq (s1.dx.add t1.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' t1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h
        rw [hs0, DyadPos.scale_zero] at h
        have ht : t1.dx.scale t1.logSlope = t1.dx := DyadPos.add_left_cancel h
        have ht0 : t1.logSlope = 0 := by
          have : t1.dx.scale t1.logSlope = t1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact ht
          exact DyadPos.scale_inj this
        exact absurd (hs0.trans ht0.symm) hne
    | cons s2 r2 =>
      -- Step 1: slopes agree on `min(s1.dx, s2.dx)`
      have hslope : s1.logSlope = s2.logSlope := by
        cases hcmp : s1.dx.cmp s2.dx with
        | lt | eq =>
          have h1 := evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s1.dx (by rw [hcmp]; intro c; cases c)
          have h := heq s1.dx; rw [h1, h2] at h
          exact DyadPos.scale_inj h
        | gt =>
          have h1 := evalPtAux_head_le s1 r1 s2.dx (by rw [DyadPos.cmp_flip_gt_lt hcmp]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h := heq s2.dx; rw [h1, h2] at h
          exact DyadPos.scale_inj h
      -- Step 2: widths must be equal (otherwise next slope contradicts `CanonicalSegs`!)
      have hdx : s1.dx = s2.dx := by
        cases hcmp : s1.dx.cmp s2.dx with
        | eq => exact (DyadPos.cmp_eq_iff s1.dx s2.dx).mp hcmp
        | lt =>
          exfalso
          have hgt : s2.dx.cmp s1.dx = .gt := DyadPos.cmp_flip_lt_gt hcmp
          let gap := s2.dx.sub s1.dx
          have hsum : s1.dx.add gap = s2.dx := by
            dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
          cases r1 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc1
            have h := heq s2.dx
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [hsum, evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, DyadPos.scale_add, ← hslope] at h
            have hgap := DyadPos.add_left_cancel h
            have h0 : s1.logSlope = 0 := by
              have : gap.scale 0 = gap.scale s1.logSlope := by rw [DyadPos.scale_zero]; exact hgap
              exact (DyadPos.scale_inj this).symm
            exact hne h0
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
              rw [← hsum, DyadPos.add_comm s1.dx d, DyadPos.add_comm s1.dx gap]
              exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s1.dx.add d)
            rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' d hd_le_t1,
                evalPtAux_head_le s2 r2 (s1.dx.add d) hxd_le, DyadPos.scale_add, ← hslope] at h
            have hsc := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj hsc).symm
        | gt =>
          exfalso
          let gap := s1.dx.sub s2.dx
          have hsum : s2.dx.add gap = s1.dx := by
            dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hcmp
          cases r2 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc2
            have h := heq s1.dx
            rw [evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [DyadPos.scale_add, hslope] at h
            have hgap := DyadPos.add_left_cancel h
            have h0 : s2.logSlope = 0 := by
              have : gap.scale s2.logSlope = gap.scale 0 := by rw [DyadPos.scale_zero]; exact hgap
              exact DyadPos.scale_inj this
            exact hne h0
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
              rw [← hsum, DyadPos.add_comm s2.dx d, DyadPos.add_comm s2.dx gap]
              exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s2.dx.add d)
            rw [evalPtAux_head_le s1 r1 (s2.dx.add d) hxd_le,
                evalPtAux_head_gt, evalPtAux_head_le t2 r2' d hd_le_t2, DyadPos.scale_add, hslope] at h
            have hsc := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj hsc)
      -- Step 3: `s1 = s2`, and tails agree on every `y` via `s1.dx.add y`!
      have hs_eq : s1 = s2 := by cases s1; cases s2; dsimp only at hdx hslope; rw [hdx, hslope]
      subst hs_eq
      congr 1
      apply ih r2 (canonical_cons_tail hc1) (canonical_cons_tail hc2)
      intro y
      have h := heq (s1.dx.add y)
      rw [evalPtAux_head_gt, evalPtAux_head_gt] at h
      exact DyadPos.add_left_cancel h

theorem theorem_pa_ext_of_evalPt (f g : PAHomeo) (h : ∀ x : DyadPos, f.evalPt x = g.evalPt x) :
    f = g :=
  PAHomeo.ext (canonical_eq_of_evalPtAux f.segs g.segs f.canonical g.canonical h)

theorem theorem_pa_comp_assoc (f g h : PAHomeo) :
    PAHomeo.comp (PAHomeo.comp f g) h = PAHomeo.comp f (PAHomeo.comp g h) := by
  apply theorem_pa_ext_of_evalPt; intro x
  simp only [theorem_comp_evalPt]

theorem theorem_pa_comp_id_left (g : PAHomeo) : PAHomeo.comp PAHomeo.id g = g := by
  apply theorem_pa_ext_of_evalPt; intro x
  rw [theorem_comp_evalPt]; rfl

theorem theorem_pa_comp_id_right (g : PAHomeo) : PAHomeo.comp g PAHomeo.id = g := by
  apply theorem_pa_ext_of_evalPt; intro x
  rw [theorem_comp_evalPt]; rfl

theorem evalPtAux_shiftSegs_x (da : Int) (l : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (shiftSegs da 0 l) x yAcc =
    optAddRight yAcc ((evalPtAux l (x.scale (-da)) none).scale da) := by
  induction l generalizing x yAcc with
  | nil =>
    simp only [shiftSegs, List.map_nil, evalPtAux, optAddRight]
    rw [DyadPos.scale_add_exp, show -da + da = 0 by omega, DyadPos.scale_zero]
  | cons s rest ih =>
    change evalPtAux (⟨s.dx.scale da, s.logSlope + 0⟩ :: shiftSegs da 0 rest) x yAcc = _
    rw [Int.add_zero]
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
      rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp, show -da + (s.logSlope + da) = s.logSlope by omega]
      cases yAcc <;> rfl
    | gt =>
      dsimp only
      have hgt_orig : x.cmp (s.dx.scale da) = .gt := by rw [hcmp, hc]
      have hsub : (x.sub (s.dx.scale da)).scale (-da) = (x.scale (-da)).sub s.dx := by
        rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp,
            show da + -da = 0 by omega, DyadPos.scale_zero]
      rw [ih (x.sub (s.dx.scale da)) _, hsub]
      rw [evalPtAux_yAcc_eq rest ((x.scale (-da)).sub s.dx) (some (s.dx.scale s.logSlope))]
      simp only [optAddRight]
      rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
          show s.logSlope + da = da + s.logSlope by omega]
      cases yAcc with
      | none => rfl
      | some y => simp only [DyadPos.add_assoc]

theorem evalPtAux_shiftSegs_inRange (da db : Int) (l : List Seg) :
    ∀ (w : DyadPos) (x : DyadPos) (yAcc : Option DyadPos),
      segsOptWidth l = some w →
      x.cmp (w.scale da) ≠ .gt →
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
        exfalso
        simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq
        exact hle hgt_orig
      | some wr =>
        simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq
        have hsub : (x.sub (s.dx.scale da)).scale (-da) = (x.scale (-da)).sub s.dx := by
          rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp,
              show da + -da = 0 by omega, DyadPos.scale_zero]
        have hle_rest : (x.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hgt_orig, ← DyadPos.scale_add]
          exact hle
        rw [ih wr (x.sub (s.dx.scale da)) _ hwr hle_rest, hsub]
        rw [evalPtAux_yAcc_eq rest ((x.scale (-da)).sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
            show s.logSlope + (da + db) = da + (s.logSlope + db) by omega]
        cases yAcc with
        | none => rfl
        | some y => simp only [DyadPos.add_assoc]

theorem segsOptWidth_none_iff_nil (l : List Seg) : segsOptWidth l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptWidth]
  | cons s rest =>
    simp only [segsOptWidth, List.cons_ne_nil, iff_false]
    cases segsOptWidth rest <;> intro h <;> cases h

theorem segsOptHeight_none_iff_nil (l : List Seg) : segsOptHeight l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptHeight]
  | cons s rest =>
    simp only [segsOptHeight, List.cons_ne_nil, iff_false]
    cases segsOptHeight rest <;> intro h <;> cases h

theorem segsOptWidth_some_of_ne_nil {l : List Seg} (hne : l ≠ []) :
    ∃ w, segsOptWidth l = some w := by
  cases hw : segsOptWidth l with
  | some w => exact ⟨w, rfl⟩
  | none => exact absurd ((segsOptWidth_none_iff_nil l).mp hw) hne

theorem segsOptHeight_some_of_ne_nil {l : List Seg} (hne : l ≠ []) :
    ∃ h, segsOptHeight l = some h := by
  cases hh : segsOptHeight l with
  | some h => exact ⟨h, rfl⟩
  | none => exact absurd ((segsOptHeight_none_iff_nil l).mp hh) hne

theorem evalPtAux_le_height (l : List Seg) :
    ∀ (w h x : DyadPos),
      segsOptWidth l = some w → segsOptHeight l = some h →
      x.cmp w ≠ .gt →
      (evalPtAux l x none).cmp h ≠ .gt := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h x hw hh hle
    unfold evalPtAux
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff_nil rest).mp hwr
      subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      cases hc : x.cmp s.dx with
      | gt => exact absurd hc hle
      | lt | eq =>
        dsimp only
        rw [DyadPos.cmp_scale x s.dx s.logSlope, hc]; intro c; cases c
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
        have h2 : (s.dx.scale s.logSlope).cmp ((s.dx.scale s.logSlope).add hr) = .lt :=
          DyadPos.cmp_lt_add_right _ _
        have hlt := DyadPos.cmp_le_lt_trans h1 h2
        rw [hlt]; intro c; cases c
      | gt =>
        dsimp only
        have hle' : (x.sub s.dx).cmp wr ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hc]; exact hle
        rw [evalPtAux_yAcc_eq rest (x.sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        have hrec := ih wr hr (x.sub s.dx) hwr hhr hle'
        rw [DyadPos.add_comm (s.dx.scale s.logSlope), DyadPos.add_comm (s.dx.scale s.logSlope)]
        exact DyadPos.cmp_add_right_le hrec

/-! ### 1B. `SegRule` DAG Relocation & Constructive Disjoint-Support `compSegSLPDisjoint` (`[机证]`) -/

def SegRule.shiftIdx (off : Nat) : SegRule → SegRule
  | .empty => .empty
  | .single s => .single s
  | .geomRun dx0 a s0 b len => .geomRun dx0 a s0 b len
  | .shift c da db => .shift (c + off) da db
  | .affineRepeat c a b reps => .affineRepeat (c + off) a b reps
  | .cat l r => .cat (l + off) (r + off)

theorem SegRule.shiftIdx_repsOf (off : Nat) (r : SegRule) : (r.shiftIdx off).repsOf = r.repsOf := by
  cases r <;> rfl

theorem SegRule.shiftIdx_wf {off bound : Nat} {r : SegRule} (h : r.wf bound) :
    (r.shiftIdx off).wf (bound + off) := by
  cases r with
  | empty | single _ | geomRun _ _ _ _ _ => trivial
  | shift c da db => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega
  | affineRepeat c a b reps => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega
  | cat l r => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega

theorem segRulesWF_append_shifted {r1 r2 : List SegRule} (h1 : SegRulesWF r1) (h2 : SegRulesWF r2) :
    SegRulesWF (r1 ++ r2.map (SegRule.shiftIdx r1.length)) := by
  intro i hi
  by_cases hlt : i < r1.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - r1.length < r2.length := by simp at hi; omega
    rw [List.getElem_map]
    have hwf := SegRule.shiftIdx_wf (off := r1.length) (h2 (i - r1.length) hj)
    have heq : i - r1.length + r1.length = i := by omega
    rwa [heq] at hwf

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
    | affineRepeat c a b reps =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ih c hwf_j (by omega))
    | cat l r =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm l r1.length, Nat.add_comm r r1.length]
      rw [ih l hwf_j.1 (by omega), ih r hwf_j.2 (by omega)]

theorem foldl_max_append_one (l1 l2 : List SegRule) :
    (l1 ++ l2).foldl (fun acc r => max acc r.repsOf) 1 =
    max (l1.foldl (fun acc r => max acc r.repsOf) 1) (l2.foldl (fun acc r => max acc r.repsOf) 1) := by
  have hgen : ∀ (xs : List SegRule) (a b : Nat),
      xs.foldl (fun acc r => max acc r.repsOf) (max a b) =
      max a (xs.foldl (fun acc r => max acc r.repsOf) b) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro a b; simp only [List.foldl_cons, Nat.max_assoc]; exact ih a (max b x.repsOf)
  rw [List.foldl_append]
  have hge : 1 ≤ l1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge l1 1
  have hmax1 : l1.foldl (fun acc r => max acc r.repsOf) 1 =
               max (l1.foldl (fun acc r => max acc r.repsOf) 1) 1 := (Nat.max_eq_left hge).symm
  conv => lhs; rw [hmax1]
  exact hgen l2 _ 1

theorem foldl_max_unit_rules (l : List SegRule) (h1 : ∀ r ∈ l, r.repsOf = 1) :
    l.foldl (fun acc r => max acc r.repsOf) 1 = 1 := by
  have hgen : ∀ (xs : List SegRule), (∀ r ∈ xs, r.repsOf = 1) →
      xs.foldl (fun acc r => max acc r.repsOf) 1 = 1 := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro h
      simp only [List.foldl_cons, h x (List.Mem.head rest), Nat.max_self]
      exact ih (fun r hr => h r (List.Mem.tail x hr))
  exact hgen l h1

theorem foldl_max_map_shiftIdx (l : List SegRule) (off init : Nat) :
    (l.map (SegRule.shiftIdx off)).foldl (fun acc r => max acc r.repsOf) init =
    l.foldl (fun acc r => max acc r.repsOf) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, SegRule.shiftIdx_repsOf]; exact ih _

/-- An interval-restricted `[F, F]` `SegSLP` supported strictly inside `[lo, hi]`:
    acts as identity on `(0, lo]` and `[hi, ∞)` and maps `[lo, hi]` onto `[lo, hi]` via `core`! -/
structure BoxedSegSLP where
  lo   : DyadPos
  hi   : DyadPos
  hlt  : lo.cmp hi = .lt
  core : SegSLP
  hw   : segsOptWidth core.expand = some (hi.sub lo)
  hh   : segsOptHeight core.expand = some (hi.sub lo)

def BoxedSegSLP.toSegSLP (B : BoxedSegSLP) : SegSLP where
  rules := B.core.rules ++ [.single ⟨B.lo, 0⟩, .cat B.core.rules.length B.core.root]
  wf    := fun i hi => by
    by_cases h1 : i < B.core.rules.length
    · rw [List.getElem_append_left h1]; exact B.core.wf i h1
    · by_cases h2 : i = B.core.rules.length
      · subst h2; rw [List.getElem_append_right (Nat.le_refl _)]; simp [SegRule.wf]
      · have h3 : i = B.core.rules.length + 1 := by simp at hi; omega
        subst h3; rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
        have hr := B.core.hroot; omega
  root  := B.core.rules.length + 1
  hroot := by simp

def BoxedSegSLP.toPA (B : BoxedSegSLP) : PAHomeo := B.toSegSLP.toPA

theorem BoxedSegSLP.toSegSLP_expand (B : BoxedSegSLP) :
    B.toSegSLP.expand = ⟨B.lo, 0⟩ :: B.core.expand := by
  unfold SegSLP.expand
  have hget_root : B.toSegSLP.rules[B.core.rules.length + 1]? =
                   some (.cat B.core.rules.length B.core.root) := by
    unfold BoxedSegSLP.toSegSLP; dsimp only; rw [List.getElem?_append_right (by omega)]; simp
  have hget_lo : B.toSegSLP.rules[B.core.rules.length]? =
                 some (.single ⟨B.lo, 0⟩) := by
    unfold BoxedSegSLP.toSegSLP; dsimp only; rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  change expandRule B.toSegSLP.rules (B.core.rules.length + 1) = _
  rw [expandRule_eq_of_getElem? B.toSegSLP.wf hget_root]; dsimp only
  rw [expandRule_eq_of_getElem? B.toSegSLP.wf hget_lo]
  have hpref : expandRule B.toSegSLP.rules B.core.root = expandRule B.core.rules B.core.root :=
    expandRule_append_prefix B.core.wf _ B.core.root B.core.hroot
  rw [hpref]; rfl

theorem BoxedSegSLP.evalPt_le_lo (B : BoxedSegSLP) (x : DyadPos) (hx : x.cmp B.lo ≠ .gt) :
    B.toPA.evalPt x = x := by
  unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
  rw [theorem_evalPtAux_simplifySegs, B.toSegSLP_expand, evalPtAux_head_le ⟨B.lo, 0⟩ _ x hx, DyadPos.scale_zero]

theorem BoxedSegSLP.evalPt_ge_hi (B : BoxedSegSLP) (x : DyadPos) (hx : x.cmp B.hi ≠ .lt) :
    B.toPA.evalPt x = x := by
  unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
  rw [theorem_evalPtAux_simplifySegs, B.toSegSLP_expand]
  have hgt_lo : x.cmp B.lo = .gt := by
    cases h : x.cmp B.hi with
    | lt => exact absurd h hx
    | eq => have he := (DyadPos.cmp_eq_iff x B.hi).mp h; subst he; exact DyadPos.cmp_flip_lt_gt B.hlt
    | gt => exact DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans B.hlt (DyadPos.cmp_flip_gt_lt h))
  have hsum_x : B.lo.add (x.sub B.lo) = x := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_lo
  have hsum_hi : B.lo.add (B.hi.sub B.lo) = B.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt B.hlt)
  conv => lhs; rw [← hsum_x]
  rw [evalPtAux_head_gt, DyadPos.scale_zero]
  cases h : x.cmp B.hi with
  | lt => exact absurd h hx
  | eq =>
    have he := (DyadPos.cmp_eq_iff x B.hi).mp h; subst he
    have hsp := evalPtAux_append_split B.core.expand [] (B.hi.sub B.lo) none
    simp only [List.append_nil, B.hw, DyadPos.cmp_self_eq] at hsp
    -- Use `evalPtAux` at exact right endpoint `hi - lo` equals `hi - lo`!
    have hend : ∀ (l : List Seg) (w h : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
        evalPtAux l w none = h := by
      intro l; induction l with
      | nil => intro _ _ hw; simp [segsOptWidth] at hw
      | cons s rest ih =>
        intro w h hw hh
        cases hwr : segsOptWidth rest with
        | none =>
          have hnil := (segsOptWidth_none_iff_nil rest).mp hwr; subst hnil
          simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
          injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
          rw [evalPtAux_head_le s [] s.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)]
        | some wr =>
          have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
          obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
          simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
          injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
          rw [evalPtAux_head_gt, ih wr hr hwr hhr]
    rw [hend B.core.expand (B.hi.sub B.lo) (B.hi.sub B.lo) B.hw B.hh, hsum_hi]
  | gt =>
    have hgt_sub : (x.sub B.lo).cmp (B.hi.sub B.lo) = .gt := by
      rw [DyadPos.cmp_sub_iff hgt_lo, hsum_hi]; exact h
    have hsp := evalPtAux_append_split B.core.expand [] (x.sub B.lo) none
    simp only [List.append_nil, B.hw, B.hh, hgt_sub, optAddPos, evalPtAux] at hsp
    have hadd_sub : (B.hi.sub B.lo).add ((x.sub B.lo).sub (B.hi.sub B.lo)) = x.sub B.lo := by
      rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_sub
    rw [hsp, hadd_sub, hsum_x]

theorem BoxedSegSLP.evalPt_in_range (B : BoxedSegSLP) (x : DyadPos)
    (hlo : B.lo.cmp x ≠ .gt) (hhi : x.cmp B.hi ≠ .gt) :
    B.lo.cmp (B.toPA.evalPt x) ≠ .gt ∧ (B.toPA.evalPt x).cmp B.hi ≠ .gt := by
  have h1 : B.toPA.evalPt B.lo = B.lo := B.evalPt_le_lo B.lo (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
  have h2 : B.toPA.evalPt B.hi = B.hi := B.evalPt_ge_hi B.hi (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
  constructor
  · cases h : B.lo.cmp x with
    | gt => exact absurd h hlo
    | eq => have he := (DyadPos.cmp_eq_iff _ _).mp h; subst he; rw [h1, DyadPos.cmp_self_eq]; intro c; cases c
    | lt => have hm := theorem_pa_evalPt_strictMono B.toPA h; rw [h1] at hm; rw [hm]; intro c; cases c
  · cases h : x.cmp B.hi with
    | gt => exact absurd h hhi
    | eq => have he := (DyadPos.cmp_eq_iff _ _).mp h; subst he; rw [h2, DyadPos.cmp_self_eq]; intro c; cases c
    | lt => have hm := theorem_pa_evalPt_strictMono B.toPA h; rw [h2] at hm; rw [hm]; intro c; cases c

theorem segsDelta_eqv_height_sub_width (l : List Seg) :
    ∀ (w h : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
      (segsDelta l).eqv ((DyadInt.ofDyadPos h).add (DyadInt.ofDyadPos w).neg) := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h hw hh
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff_nil rest).mp hwr; subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      exact DyadInt.eqv_trans (segsDelta_cons s []) (DyadInt.add_zero_right_eqv _)
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
      obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      have hih := ih wr hr hwr hhr
      let a := DyadInt.ofDyadPos (s.dx.scale s.logSlope)
      let c := (DyadInt.ofDyadPos s.dx).neg
      let b := DyadInt.ofDyadPos hr
      let d := (DyadInt.ofDyadPos wr).neg
      have hrearr : ((a.add c).add (b.add d)).eqv ((a.add b).add (c.add d)) :=
        DyadInt.eqv_trans (DyadInt.add_assoc_eqv a c (b.add d))
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv c b d)))
            (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv c b) (DyadInt.eqv_refl d)))
              (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv b c d))
                (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a b (c.add d))))))
      have h1 : (segsDelta (s :: rest)).eqv ((a.add c).add (b.add d)) :=
        DyadInt.eqv_trans (segsDelta_cons s rest) (DyadInt.add_congr (DyadInt.eqv_refl _) hih)
      have h2 : (a.add b).eqv (DyadInt.ofDyadPos ((s.dx.scale s.logSlope).add hr)) :=
        DyadInt.eqv_symm (DyadPos.add_eqv _ _)
      have h3 : (c.add d).eqv (DyadInt.ofDyadPos (s.dx.add wr)).neg :=
        DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.neg_add_eqv _ _))
          (DyadInt.neg_congr (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))
      exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans hrearr (DyadInt.add_congr h2 h3))

theorem segsDelta_zero_of_width_eq_height {l : List Seg} {w : DyadPos}
    (hw : segsOptWidth l = some w) (hh : segsOptHeight l = some w) :
    (segsDelta l).eqv DyadInt.zero :=
  DyadInt.eqv_trans (segsDelta_eqv_height_sub_width l w w hw hh) (DyadInt.add_neg_eqv _)

theorem hasIntDelta_and_abZero_of_segs {l : List Seg} {w : DyadPos}
    (h0 : headSlope l = 0) (hw : segsOptWidth l = some w) (hh : segsOptHeight l = some w) :
    let g : PAHomeo := ⟨simplifySegs l, simplifySegs_canonical l⟩
    HasIntDelta g ∧ g.ab = abZero := by
  intro g
  have hdz : (segsDelta g.segs).eqv DyadInt.zero :=
    DyadInt.eqv_trans (segsDelta_simplifySegs l) (segsDelta_zero_of_width_eq_height hw hh)
  have hint : HasIntDelta g := ⟨0, hdz⟩
  have hab1 : g.ab.1 = 0 := by
    change headSlope (simplifySegs l) = 0
    rw [headSlope_simplifySegs, h0]
  have hab2 : g.ab.2 = 0 := by
    change (segsDelta g.segs).toFloorInt = 0
    exact DyadInt.eqv_ofInt_toFloorInt (z := 0) hdz
  exact ⟨hint, Prod.ext hab1 hab2⟩

theorem BoxedSegSLP.hasIntDelta_and_abZero (B : BoxedSegSLP) :
    HasIntDelta B.toPA ∧ B.toPA.ab = abZero := by
  have hsum : B.lo.add (B.hi.sub B.lo) = B.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt B.hlt)
  have hw : segsOptWidth B.toSegSLP.expand = some B.hi := by
    rw [B.toSegSLP_expand]; simp only [segsOptWidth, B.hw, optAddPos, hsum]
  have hh : segsOptHeight B.toSegSLP.expand = some B.hi := by
    rw [B.toSegSLP_expand]; simp only [segsOptHeight, B.hh, DyadPos.scale_zero, optAddPos, hsum]
  have h0 : headSlope B.toSegSLP.expand = 0 := by rw [B.toSegSLP_expand]; rfl
  exact hasIntDelta_and_abZero_of_segs h0 hw hh

/-- Constructive `O(1)`-overhead disjoint-support `SegSLP` composition `compSegSLPDisjoint A B`:
    for `A` supported in `[a1, b1]` and `B` supported in `[a2, b2]` with `b1 ≤ a2`,
    splices `⟨a1, 0⟩ ++ A.core ++ (optional gap ⟨a2 - b1, 0⟩) ++ B.core` in `≤ A.core.size + B.core.size + 5` rules! -/
def compSegSLPDisjoint (A B : BoxedSegSLP) (_hdisj : A.hi.cmp B.lo ≠ .gt) : SegSLP :=
  let off := A.core.rules.length
  let base := A.core.rules ++ B.core.rules.map (SegRule.shiftIdx off)
  let hbase_wf : SegRulesWF base := segRulesWF_append_shifted A.core.wf B.core.wf
  let rA := A.core.root
  let rB := off + B.core.root
  let n0 := base.length
  match A.hi.cmp B.lo with
  | .eq =>
    let extra : List SegRule :=
      [ .single ⟨A.lo, 0⟩    -- n0
      , .cat n0 rA            -- n0 + 1
      , .cat (n0 + 1) rB ]    -- n0 + 2
    { rules := base ++ extra
      wf := fun i hi => by
        by_cases h0 : i < n0
        · rw [List.getElem_append_left h0]; exact hbase_wf i h0
        · by_cases h1 : i = n0
          · subst h1; rw [List.getElem_append_right (Nat.le_refl _)]; simp [extra, n0, SegRule.wf]
          · by_cases h2 : i = n0 + 1
            · subst h2; rw [List.getElem_append_right (by simp [n0])]
              have hrA : rA < n0 := Nat.lt_of_lt_of_le A.core.hroot (by simp [n0, base])
              simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
              simp only [n0] at hrA; omega
            · have h3 : i = n0 + 2 := by simp [extra, n0] at hi; omega
              subst h3; rw [List.getElem_append_right (by simp [n0])]
              have hrB : rB < n0 := by have := B.core.hroot; simp [n0, base, rB, off]; omega
              simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
              simp only [n0] at hrB; omega
      root := n0 + 2
      hroot := by simp [extra, n0] }
  | _ =>
    let gap := B.lo.sub A.hi
    let extra : List SegRule :=
      [ .single ⟨A.lo, 0⟩    -- n0
      , .single ⟨gap, 0⟩     -- n0 + 1
      , .cat n0 rA            -- n0 + 2
      , .cat (n0 + 2) (n0 + 1) -- n0 + 3
      , .cat (n0 + 3) rB ]    -- n0 + 4
    { rules := base ++ extra
      wf := fun i hi => by
        by_cases h0 : i < n0
        · rw [List.getElem_append_left h0]; exact hbase_wf i h0
        · by_cases h1 : i = n0
          · subst h1; rw [List.getElem_append_right (Nat.le_refl _)]; simp [extra, n0, SegRule.wf]
          · by_cases h2 : i = n0 + 1
            · subst h2; rw [List.getElem_append_right (by simp [n0])]
              simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
            · by_cases h3 : i = n0 + 2
              · subst h3; rw [List.getElem_append_right (by simp [n0])]
                have hrA : rA < n0 := Nat.lt_of_lt_of_le A.core.hroot (by simp [n0, base])
                simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
                simp only [n0] at hrA; omega
              · by_cases h4 : i = n0 + 3
                · subst h4; rw [List.getElem_append_right (by simp [n0])]
                  simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
                  omega
                · have h5 : i = n0 + 4 := by simp [extra, n0] at hi; omega
                  subst h5; rw [List.getElem_append_right (by simp [n0])]
                  have hrB : rB < n0 := by have := B.core.hroot; simp [n0, base, rB, off]; omega
                  simp only [extra, n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
                  simp only [n0] at hrB; omega
      root := n0 + 4
      hroot := by simp [extra, n0] }

theorem compSegSLPDisjoint_expand (A B : BoxedSegSLP) (hdisj : A.hi.cmp B.lo ≠ .gt) :
    (compSegSLPDisjoint A B hdisj).expand =
    match A.hi.cmp B.lo with
    | .eq => (⟨A.lo, 0⟩ :: A.core.expand) ++ B.core.expand
    | _   => (⟨A.lo, 0⟩ :: A.core.expand) ++ (⟨B.lo.sub A.hi, 0⟩ :: B.core.expand) := by
  unfold compSegSLPDisjoint SegSLP.expand; dsimp only
  let off := A.core.rules.length
  let base := A.core.rules ++ B.core.rules.map (SegRule.shiftIdx off)
  have hbase_wf : SegRulesWF base := segRulesWF_append_shifted A.core.wf B.core.wf
  have hrA_lt : A.core.root < base.length := Nat.lt_of_lt_of_le A.core.hroot (by simp [base])
  have hrB_lt : off + B.core.root < base.length := by have := B.core.hroot; simp [base, off]; omega
  have hexpA : expandRule base A.core.root = A.core.expand :=
    expandRule_append_prefix A.core.wf _ A.core.root A.core.hroot
  have hexpB : expandRule base (off + B.core.root) = B.core.expand :=
    expandRule_append_shifted_right A.core.wf B.core.wf B.core.root B.core.hroot
  cases hc : A.hi.cmp B.lo with
  | eq =>
    dsimp only
    let extra : List SegRule := [.single ⟨A.lo, 0⟩, .cat base.length A.core.root, .cat (base.length + 1) (off + B.core.root)]
    have hwf_all : SegRulesWF (base ++ extra) := (compSegSLPDisjoint A B hdisj).wf |> fun h => by
      unfold compSegSLPDisjoint at h; simp only [hc] at h; exact h
    have hget2 : (base ++ extra)[base.length + 2]? = some (.cat (base.length + 1) (off + B.core.root)) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget1 : (base ++ extra)[base.length + 1]? = some (.cat base.length A.core.root) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget0 : (base ++ extra)[base.length]? = some (.single ⟨A.lo, 0⟩) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
    rw [expandRule_eq_of_getElem? hwf_all hget2]; dsimp only
    rw [expandRule_eq_of_getElem? hwf_all hget1]; dsimp only
    rw [expandRule_eq_of_getElem? hwf_all hget0,
        expandRule_append_prefix hbase_wf extra A.core.root hrA_lt,
        expandRule_append_prefix hbase_wf extra (off + B.core.root) hrB_lt, hexpA, hexpB]
    rfl
  | lt | gt =>
    dsimp only
    let extra : List SegRule :=
      [.single ⟨A.lo, 0⟩, .single ⟨B.lo.sub A.hi, 0⟩, .cat base.length A.core.root,
       .cat (base.length + 2) (base.length + 1), .cat (base.length + 3) (off + B.core.root)]
    have hwf_all : SegRulesWF (base ++ extra) := (compSegSLPDisjoint A B hdisj).wf |> fun h => by
      unfold compSegSLPDisjoint at h; simp only [hc] at h; exact h
    have hget4 : (base ++ extra)[base.length + 4]? = some (.cat (base.length + 3) (off + B.core.root)) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget3 : (base ++ extra)[base.length + 3]? = some (.cat (base.length + 2) (base.length + 1)) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget2 : (base ++ extra)[base.length + 2]? = some (.cat base.length A.core.root) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget1 : (base ++ extra)[base.length + 1]? = some (.single ⟨B.lo.sub A.hi, 0⟩) := by
      rw [List.getElem?_append_right (by omega)]; simp [extra]
    have hget0 : (base ++ extra)[base.length]? = some (.single ⟨A.lo, 0⟩) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
    rw [expandRule_eq_of_getElem? hwf_all hget4]; dsimp only
    rw [expandRule_eq_of_getElem? hwf_all hget3]; dsimp only
    rw [expandRule_eq_of_getElem? hwf_all hget2]; dsimp only
    rw [expandRule_eq_of_getElem? hwf_all hget1, expandRule_eq_of_getElem? hwf_all hget0,
        expandRule_append_prefix hbase_wf extra A.core.root hrA_lt,
        expandRule_append_prefix hbase_wf extra (off + B.core.root) hrB_lt, hexpA, hexpB]
    simp only [List.cons_append, List.append_assoc]; rfl

/-- **`[机证]` PILLAR 1A HEADLINE — CONSTRUCTIVE DISJOINT-SUPPORT `compSegSLPDisjoint` SOUNDNESS,
    EXACT COMMUTATIVITY, & `O(1)`-OVERHEAD SIZE BOUND!**
    Given ANY two disjoint-support `BoxedSegSLP`s `A` on `[a1, b1]` and `B` on `[a2, b2]` (`b1 ≤ a2`):
    1. `(compSegSLPDisjoint A B).toPA = PAHomeo.comp A.toPA B.toPA`,
    2. `(compSegSLPDisjoint A B).toPA = PAHomeo.comp B.toPA A.toPA` (exact commutativity!),
    3. `∀ x, evalSegSLP (compSegSLPDisjoint A B) x = B.toPA.evalPt (A.toPA.evalPt x)`,
    4. `(compSegSLPDisjoint A B).size ≤ A.core.size + B.core.size + 5` and `maxReps ≤ max A.core.maxReps B.core.maxReps`,
    5. `HasIntDelta (compSegSLPDisjoint A B).toPA ∧ (compSegSLPDisjoint A B).toPA.ab = abZero`! -/
theorem theorem_compSegSLP_disjoint_sound_and_size (A B : BoxedSegSLP) (hdisj : A.hi.cmp B.lo ≠ .gt) :
    let G := compSegSLPDisjoint A B hdisj
    G.toPA = PAHomeo.comp A.toPA B.toPA ∧
    G.toPA = PAHomeo.comp B.toPA A.toPA ∧
    (∀ x : DyadPos, evalSegSLP G x = B.toPA.evalPt (A.toPA.evalPt x)) ∧
    G.size ≤ A.core.size + B.core.size + 5 ∧
    G.maxReps ≤ max A.core.maxReps B.core.maxReps ∧
    HasIntDelta G.toPA ∧
    G.toPA.ab = abZero := by
  intro G
  have hsumA : A.lo.add (A.hi.sub A.lo) = A.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt A.hlt)
  have hsumB : B.lo.add (B.hi.sub B.lo) = B.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt B.hlt)
  have hAw : segsOptWidth (⟨A.lo, 0⟩ :: A.core.expand) = some A.hi := by
    simp only [segsOptWidth, A.hw, optAddPos, hsumA]
  have hAh : segsOptHeight (⟨A.lo, 0⟩ :: A.core.expand) = some A.hi := by
    simp only [segsOptHeight, A.hh, DyadPos.scale_zero, optAddPos, hsumA]
  -- Pointwise equality `G.toPA.evalPt x = B.toPA.evalPt (A.toPA.evalPt x)` AND `= A.toPA.evalPt (B.toPA.evalPt x)`!
  have hptAB : ∀ x : DyadPos, G.toPA.evalPt x = B.toPA.evalPt (A.toPA.evalPt x) := by
    intro x
    unfold SegSLP.toPA PAHomeo.evalPt; dsimp only
    rw [theorem_evalPtAux_simplifySegs, compSegSLPDisjoint_expand]
    cases hcmp_ab : A.hi.cmp B.lo with
    | gt => exact absurd hcmp_ab hdisj
    | eq =>
      dsimp only
      have hab_eq : A.hi = B.lo := (DyadPos.cmp_eq_iff _ _).mp hcmp_ab
      have hsp := evalPtAux_append_split (⟨A.lo, 0⟩ :: A.core.expand) B.core.expand x none
      rw [hAw, hAh] at hsp; dsimp only at hsp
      cases hx : x.cmp A.hi with
      | lt | eq =>
        rw [hx] at hsp; rw [hsp]
        have hA_eq : evalPtAux (⟨A.lo, 0⟩ :: A.core.expand) x none = A.toPA.evalPt x := by
          unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
          rw [theorem_evalPtAux_simplifySegs, A.toSegSLP_expand]
        rw [hA_eq]
        have hle_A : (A.toPA.evalPt x).cmp B.lo ≠ .gt := by
          rw [← hab_eq]
          have hle_x : x.cmp A.hi ≠ .gt := by rw [hx]; intro c; cases c
          have h1 := evalPtAux_le_height (⟨A.lo, 0⟩ :: A.core.expand) A.hi A.hi x hAw hAh hle_x
          rwa [hA_eq] at h1
        exact (B.evalPt_le_lo (A.toPA.evalPt x) hle_A).symm
      | gt =>
        rw [hx] at hsp; rw [hsp]
        have hAx : evalPtAux A.toPA.segs x none = x := A.evalPt_ge_hi x (by rw [hx]; intro c; cases c)
        simp only [optAddPos]
        rw [hAx, evalPtAux_yAcc_eq B.core.expand (x.sub A.hi) (some A.hi)]
        simp only [optAddRight]
        unfold BoxedSegSLP.toPA SegSLP.toPA; dsimp only
        rw [theorem_evalPtAux_simplifySegs, B.toSegSLP_expand]
        have hgtB : x.cmp B.lo = .gt := by rw [← hab_eq, hx]
        have hsumx : B.lo.add (x.sub B.lo) = x := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgtB
        conv => rhs; rw [← hsumx]
        rw [evalPtAux_head_gt, DyadPos.scale_zero, hab_eq]
    | lt =>
      dsimp only
      have hgt_ba : B.lo.cmp A.hi = .gt := DyadPos.cmp_flip_lt_gt hcmp_ab
      have hgap : A.hi.add (B.lo.sub A.hi) = B.lo := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_ba
      have hsp := evalPtAux_append_split (⟨A.lo, 0⟩ :: A.core.expand) (⟨B.lo.sub A.hi, 0⟩ :: B.core.expand) x none
      rw [hAw, hAh] at hsp; dsimp only at hsp
      cases hx : x.cmp A.hi with
      | lt | eq =>
        rw [hx] at hsp; rw [hsp]
        have hA_eq : evalPtAux (⟨A.lo, 0⟩ :: A.core.expand) x none = A.toPA.evalPt x := by
          unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
          rw [theorem_evalPtAux_simplifySegs, A.toSegSLP_expand]
        rw [hA_eq]
        have hle_A : (A.toPA.evalPt x).cmp A.hi ≠ .gt := by
          have hle_x : x.cmp A.hi ≠ .gt := by rw [hx]; intro c; cases c
          have h1 := evalPtAux_le_height (⟨A.lo, 0⟩ :: A.core.expand) A.hi A.hi x hAw hAh hle_x
          rwa [hA_eq] at h1
        have hle_B : (A.toPA.evalPt x).cmp B.lo ≠ .gt :=
          DyadPos.cmp_le_trans hle_A (by rw [hcmp_ab]; intro c; cases c)
        exact (B.evalPt_le_lo (A.toPA.evalPt x) hle_B).symm
      | gt =>
        rw [hx] at hsp; rw [hsp]
        have hAx : evalPtAux A.toPA.segs x none = x := A.evalPt_ge_hi x (by rw [hx]; intro c; cases c)
        simp only [optAddPos]
        rw [hAx, evalPtAux_yAcc_eq _ (x.sub A.hi) (some A.hi)]; simp only [optAddRight]
        have hsum_x : A.hi.add (x.sub A.hi) = x := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hx
        cases hxb : (x.sub A.hi).cmp (B.lo.sub A.hi) with
        | lt | eq =>
          rw [evalPtAux_head_le ⟨B.lo.sub A.hi, 0⟩ _ (x.sub A.hi) (by rw [hxb]; intro c; cases c),
              DyadPos.scale_zero, hsum_x]
          have hleB : x.cmp B.lo ≠ .gt := by
            intro hgtB
            have : (x.sub A.hi).cmp (B.lo.sub A.hi) = .gt := by rw [DyadPos.cmp_sub_iff hx, hgap]; exact hgtB
            rw [this] at hxb; cases hxb
          exact (B.evalPt_le_lo x hleB).symm
        | gt =>
          have hgtB : x.cmp B.lo = .gt := by rw [DyadPos.cmp_sub_iff hx, hgap] at hxb; exact hxb
          have hsub2 : (x.sub A.hi).sub (B.lo.sub A.hi) = x.sub B.lo := by
            rw [DyadPos.sub_sub_eq_sub_add hx hxb, hgap]
          have hsub_add : (B.lo.sub A.hi).add (x.sub B.lo) = x.sub A.hi := by
            rw [← hsub2, DyadPos.add_comm]; exact DyadPos.sub_add_cancel hxb
          conv => lhs; arg 2; rw [← hsub_add]
          rw [evalPtAux_head_gt, DyadPos.scale_zero, ← DyadPos.add_assoc, hgap]
          unfold BoxedSegSLP.toPA SegSLP.toPA; dsimp only
          rw [theorem_evalPtAux_simplifySegs, B.toSegSLP_expand]
          have hsumxB : B.lo.add (x.sub B.lo) = x := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgtB
          conv => rhs; rw [← hsumxB]
          rw [evalPtAux_head_gt, DyadPos.scale_zero]
  have hptBA : ∀ x : DyadPos, B.toPA.evalPt (A.toPA.evalPt x) = A.toPA.evalPt (B.toPA.evalPt x) := by
    intro x
    cases hx : x.cmp A.hi with
    | lt | eq =>
      have hle_A : x.cmp A.hi ≠ .gt := by rw [hx]; intro c; cases c
      have hle_B : x.cmp B.lo ≠ .gt := DyadPos.cmp_le_trans hle_A hdisj
      have hBx : B.toPA.evalPt x = x := B.evalPt_le_lo x hle_B
      have hAx_le : (A.toPA.evalPt x).cmp A.hi ≠ .gt := by
        have hA_eq : A.toPA.evalPt x = evalPtAux (⟨A.lo, 0⟩ :: A.core.expand) x none := by
          unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
          rw [theorem_evalPtAux_simplifySegs, A.toSegSLP_expand]
        rw [hA_eq]; exact evalPtAux_le_height _ A.hi A.hi x hAw hAh hle_A
      have hAx_leB : (A.toPA.evalPt x).cmp B.lo ≠ .gt := DyadPos.cmp_le_trans hAx_le hdisj
      rw [hBx, B.evalPt_le_lo (A.toPA.evalPt x) hAx_leB]
    | gt =>
      have hAx : A.toPA.evalPt x = x := A.evalPt_ge_hi x (by rw [hx]; intro c; cases c)
      rw [hAx]
      -- Since `x > A.hi`, either `x ≤ B.lo` (so `B(x) = x > A.hi`) or `x > B.lo` (so `B(x) > B(B.lo) = B.lo ≥ A.hi`)!
      have hBx_gt : (B.toPA.evalPt x).cmp A.hi ≠ .lt := by
        cases hxb : x.cmp B.lo with
        | lt | eq =>
          rw [B.evalPt_le_lo x (by rw [hxb]; intro c; cases c), hx]; intro c; cases c
        | gt =>
          have h1 := theorem_pa_evalPt_strictMono B.toPA (DyadPos.cmp_flip_gt_lt hxb)
          rw [B.evalPt_le_lo B.lo (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h1
          have hgt := DyadPos.cmp_le_lt_trans hdisj h1
          rw [DyadPos.cmp_flip_lt_gt hgt]; intro c; cases c
      exact (A.evalPt_ge_hi (B.toPA.evalPt x) hBx_gt).symm
  have hAB : G.toPA = PAHomeo.comp A.toPA B.toPA := by
    apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt, hptAB]
  have hBA : G.toPA = PAHomeo.comp B.toPA A.toPA := by
    apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt, hptAB, hptBA]
  have hev : ∀ x : DyadPos, evalSegSLP G x = B.toPA.evalPt (A.toPA.evalPt x) := by
    intro x; rw [theorem_evalSegSLP_sound G x, hptAB]
  have hsz : G.size ≤ A.core.size + B.core.size + 5 := by
    unfold G compSegSLPDisjoint SegSLP.size
    cases A.hi.cmp B.lo <;> simp <;> omega
  have hmax : G.maxReps ≤ max A.core.maxReps B.core.maxReps := by
    unfold G compSegSLPDisjoint SegSLP.maxReps
    cases A.hi.cmp B.lo <;> dsimp only <;>
    · rw [foldl_max_append_one, foldl_max_append_one, foldl_max_map_shiftIdx]
      change max (max (A.core.rules.foldl (fun acc r => max acc r.repsOf) 1)
                      (B.core.rules.foldl (fun acc r => max acc r.repsOf) 1)) 1 ≤ _
      have h1 : 1 ≤ A.core.rules.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge A.core.rules 1
      omega
  have hab : HasIntDelta G.toPA ∧ G.toPA.ab = abZero := by
    rw [hAB]
    have hAab := A.hasIntDelta_and_abZero
    have hBab := B.hasIntDelta_and_abZero
    have hc := hasIntDelta_comp hAab.1 hBab.1
    refine ⟨hc.1, ?_⟩
    rw [hc.2, hAab.2, hBab.2]; rfl
  exact ⟨hAB, hBA, hev, hsz, hmax, hab.1, hab.2⟩

/-- Lift `compSegSLPDisjoint A B` back into a `BoxedSegSLP` on `[A.lo, B.hi]` for inductive chains! -/
def compBoxedDisjoint (A B : BoxedSegSLP) (hdisj : A.hi.cmp B.lo ≠ .gt) : BoxedSegSLP :=
  let off := A.core.rules.length
  let base := A.core.rules ++ B.core.rules.map (SegRule.shiftIdx off)
  let hbase_wf : SegRulesWF base := segRulesWF_append_shifted A.core.wf B.core.wf
  let rA := A.core.root
  let rB := off + B.core.root
  let n0 := base.length
  let core : SegSLP :=
    match A.hi.cmp B.lo with
    | .eq =>
      { rules := base ++ [.cat rA rB]
        wf := fun i hi => by
          by_cases h0 : i < n0
          · rw [List.getElem_append_left h0]; exact hbase_wf i h0
          · have h1 : i = n0 := by simp at hi; omega
            subst h1; rw [List.getElem_append_right (Nat.le_refl _)]
            have hrA : rA < n0 := Nat.lt_of_lt_of_le A.core.hroot (by simp [n0, base])
            have hrB : rB < n0 := by have := B.core.hroot; simp [n0, base, rB, off]; omega
            simp only [n0, Nat.sub_self, List.getElem_cons_zero, SegRule.wf]
            simp only [n0] at hrA hrB; exact ⟨hrA, hrB⟩
        root := n0
        hroot := by simp [n0] }
    | _ =>
      { rules := base ++ [.single ⟨B.lo.sub A.hi, 0⟩, .cat rA n0, .cat (n0 + 1) rB]
        wf := fun i hi => by
          by_cases h0 : i < n0
          · rw [List.getElem_append_left h0]; exact hbase_wf i h0
          · by_cases h1 : i = n0
            · subst h1; rw [List.getElem_append_right (Nat.le_refl _)]; simp [n0, SegRule.wf]
            · by_cases h2 : i = n0 + 1
              · subst h2; rw [List.getElem_append_right (by simp [n0])]
                have hrA : rA < n0 := Nat.lt_of_lt_of_le A.core.hroot (by simp [n0, base])
                simp only [n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
                simp only [n0] at hrA; omega
              · have h3 : i = n0 + 2 := by simp [n0] at hi; omega
                subst h3; rw [List.getElem_append_right (by simp [n0])]
                have hrB : rB < n0 := by have := B.core.hroot; simp [n0, base, rB, off]; omega
                simp only [n0, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]
                simp only [n0] at hrB; omega
        root := n0 + 2
        hroot := by simp [n0] }
  have hlt_ab : A.lo.cmp B.hi = .lt :=
    DyadPos.cmp_lt_trans (DyadPos.cmp_lt_le_trans A.hlt hdisj) B.hlt
  have hsumA : A.lo.add (A.hi.sub A.lo) = A.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt A.hlt)
  have hsumB : B.lo.add (B.hi.sub B.lo) = B.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt B.hlt)
  have hsumTot : A.lo.add (B.hi.sub A.lo) = B.hi := by
    rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_ab)
  have hexp_core : core.expand =
      match A.hi.cmp B.lo with
      | .eq => A.core.expand ++ B.core.expand
      | _   => A.core.expand ++ (⟨B.lo.sub A.hi, 0⟩ :: B.core.expand) := by
    have hrA_lt : rA < base.length := Nat.lt_of_lt_of_le A.core.hroot (by simp [base])
    have hrB_lt : rB < base.length := by have := B.core.hroot; simp [base, rB, off]; omega
    have hexpA : expandRule base rA = A.core.expand := expandRule_append_prefix A.core.wf _ A.core.root A.core.hroot
    have hexpB : expandRule base rB = B.core.expand := expandRule_append_shifted_right A.core.wf B.core.wf B.core.root B.core.hroot
    dsimp only [core]; cases hc : A.hi.cmp B.lo with
    | eq =>
      dsimp only [SegSLP.expand]
      have hwf_c : SegRulesWF (base ++ [.cat rA rB]) := core.wf |> fun h => by dsimp only [core] at h; rw [hc] at h; exact h
      have hget : (base ++ [.cat rA rB])[n0]? = some (.cat rA rB) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [expandRule_eq_of_getElem? hwf_c hget]; dsimp only
      rw [expandRule_append_prefix hbase_wf _ rA hrA_lt, expandRule_append_prefix hbase_wf _ rB hrB_lt, hexpA, hexpB]
      rfl
    | lt | gt =>
      dsimp only [SegSLP.expand]
      let ex : List SegRule := [.single ⟨B.lo.sub A.hi, 0⟩, .cat rA n0, .cat (n0 + 1) rB]
      have hwf_c : SegRulesWF (base ++ ex) := core.wf |> fun h => by dsimp only [core] at h; rw [hc] at h; exact h
      have hget2 : (base ++ ex)[n0 + 2]? = some (.cat (n0 + 1) rB) := by rw [List.getElem?_append_right (by omega)]; simp [ex, n0]
      have hget1 : (base ++ ex)[n0 + 1]? = some (.cat rA n0) := by rw [List.getElem?_append_right (by omega)]; simp [ex, n0]
      have hget0 : (base ++ ex)[n0]? = some (.single ⟨B.lo.sub A.hi, 0⟩) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex, n0]
      rw [expandRule_eq_of_getElem? hwf_c hget2]; dsimp only
      rw [expandRule_eq_of_getElem? hwf_c hget1]; dsimp only
      rw [expandRule_eq_of_getElem? hwf_c hget0,
          expandRule_append_prefix hbase_wf _ rA hrA_lt, expandRule_append_prefix hbase_wf _ rB hrB_lt, hexpA, hexpB]
      simp only [List.singleton_append, List.append_assoc]; rfl
  have hwh : segsOptWidth core.expand = some (B.hi.sub A.lo) ∧ segsOptHeight core.expand = some (B.hi.sub A.lo) := by
    rw [hexp_core]
    cases hc : A.hi.cmp B.lo with
    | gt => exact absurd hc hdisj
    | eq =>
      have hab : A.hi = B.lo := (DyadPos.cmp_eq_iff _ _).mp hc
      have hadd : (A.hi.sub A.lo).add (B.hi.sub B.lo) = B.hi.sub A.lo := by
        apply DyadPos.add_left_cancel (a := A.lo)
        rw [← DyadPos.add_assoc, hsumA, hab, hsumB, hsumTot]
      exact ⟨by rw [segsOptWidth_append, A.hw, B.hw]; simp [optAddPos, hadd],
             by rw [segsOptHeight_append, A.hh, B.hh]; simp [optAddPos, hadd]⟩
    | lt =>
      have hgap : A.hi.add (B.lo.sub A.hi) = B.lo := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)
      have hadd : (A.hi.sub A.lo).add ((B.lo.sub A.hi).add (B.hi.sub B.lo)) = B.hi.sub A.lo := by
        apply DyadPos.add_left_cancel (a := A.lo)
        rw [← DyadPos.add_assoc, hsumA, ← DyadPos.add_assoc, hgap, hsumB, hsumTot]
      exact ⟨by rw [segsOptWidth_append, A.hw]; simp [segsOptWidth, B.hw, optAddPos, hadd],
             by rw [segsOptHeight_append, A.hh]; simp [segsOptHeight, B.hh, DyadPos.scale_zero, optAddPos, hadd]⟩
  { lo := A.lo, hi := B.hi, hlt := hlt_ab, core := core, hw := hwh.1, hh := hwh.2 }

theorem compBoxedDisjoint_toPA_and_size (A B : BoxedSegSLP) (hdisj : A.hi.cmp B.lo ≠ .gt) :
    (compBoxedDisjoint A B hdisj).toPA = PAHomeo.comp A.toPA B.toPA ∧
    (compBoxedDisjoint A B hdisj).core.size ≤ A.core.size + B.core.size + 3 ∧
    (compBoxedDisjoint A B hdisj).core.maxReps ≤ max A.core.maxReps B.core.maxReps := by
  have h1 := theorem_compSegSLP_disjoint_sound_and_size A B hdisj
  have hto : (compBoxedDisjoint A B hdisj).toPA = (compSegSLPDisjoint A B hdisj).toPA := by
    apply PAHomeo.ext
    change simplifySegs (compBoxedDisjoint A B hdisj).toSegSLP.expand =
           simplifySegs (compSegSLPDisjoint A B hdisj).expand
    rw [(compBoxedDisjoint A B hdisj).toSegSLP_expand, compSegSLPDisjoint_expand]
    have hce : (compBoxedDisjoint A B hdisj).core.expand =
        match A.hi.cmp B.lo with
        | .eq => A.core.expand ++ B.core.expand
        | _   => A.core.expand ++ (⟨B.lo.sub A.hi, 0⟩ :: B.core.expand) := by
      unfold compBoxedDisjoint; dsimp only
      let off := A.core.rules.length
      let base := A.core.rules ++ B.core.rules.map (SegRule.shiftIdx off)
      have hbase_wf : SegRulesWF base := segRulesWF_append_shifted A.core.wf B.core.wf
      have hrA_lt : A.core.root < base.length := Nat.lt_of_lt_of_le A.core.hroot (by simp [base])
      have hrB_lt : off + B.core.root < base.length := by have := B.core.hroot; simp [base, off]; omega
      have hexpA : expandRule base A.core.root = A.core.expand := expandRule_append_prefix A.core.wf _ A.core.root A.core.hroot
      have hexpB : expandRule base (off + B.core.root) = B.core.expand := expandRule_append_shifted_right A.core.wf B.core.wf B.core.root B.core.hroot
      cases hc : A.hi.cmp B.lo with
      | eq =>
        dsimp only [SegSLP.expand]
        have hwf_c : SegRulesWF (base ++ [.cat A.core.root (off + B.core.root)]) :=
          (compBoxedDisjoint A B hdisj).core.wf |> fun h => by unfold compBoxedDisjoint at h; simp only [hc] at h; exact h
        have hget : (base ++ [.cat A.core.root (off + B.core.root)])[base.length]? = some (.cat A.core.root (off + B.core.root)) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [expandRule_eq_of_getElem? hwf_c hget]; dsimp only
        rw [expandRule_append_prefix hbase_wf _ A.core.root hrA_lt, expandRule_append_prefix hbase_wf _ (off + B.core.root) hrB_lt, hexpA, hexpB]
        rfl
      | lt | gt =>
        dsimp only [SegSLP.expand]
        let ex : List SegRule := [.single ⟨B.lo.sub A.hi, 0⟩, .cat A.core.root base.length, .cat (base.length + 1) (off + B.core.root)]
        have hwf_c : SegRulesWF (base ++ ex) :=
          (compBoxedDisjoint A B hdisj).core.wf |> fun h => by unfold compBoxedDisjoint at h; simp only [hc] at h; exact h
        have hget2 : (base ++ ex)[base.length + 2]? = some (.cat (base.length + 1) (off + B.core.root)) := by
          rw [List.getElem?_append_right (by omega)]; simp [ex]
        have hget1 : (base ++ ex)[base.length + 1]? = some (.cat A.core.root base.length) := by
          rw [List.getElem?_append_right (by omega)]; simp [ex]
        have hget0 : (base ++ ex)[base.length]? = some (.single ⟨B.lo.sub A.hi, 0⟩) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex]
        rw [expandRule_eq_of_getElem? hwf_c hget2]; dsimp only
        rw [expandRule_eq_of_getElem? hwf_c hget1]; dsimp only
        rw [expandRule_eq_of_getElem? hwf_c hget0,
            expandRule_append_prefix hbase_wf _ A.core.root hrA_lt, expandRule_append_prefix hbase_wf _ (off + B.core.root) hrB_lt, hexpA, hexpB]
        simp only [List.singleton_append, List.append_assoc]; rfl
    rw [hce]; cases A.hi.cmp B.lo <;> rfl
  have hsz : (compBoxedDisjoint A B hdisj).core.size ≤ A.core.size + B.core.size + 3 := by
    unfold compBoxedDisjoint SegSLP.size; dsimp only; cases A.hi.cmp B.lo <;> simp <;> omega
  have hmax : (compBoxedDisjoint A B hdisj).core.maxReps ≤ max A.core.maxReps B.core.maxReps := by
    unfold compBoxedDisjoint SegSLP.maxReps; dsimp only
    cases A.hi.cmp B.lo <;> dsimp only <;>
    · rw [foldl_max_append_one, foldl_max_append_one, foldl_max_map_shiftIdx]
      change max (max (A.core.rules.foldl (fun acc r => max acc r.repsOf) 1)
                      (B.core.rules.foldl (fun acc r => max acc r.repsOf) 1)) 1 ≤ _
      have h1 := foldl_max_ge A.core.rules 1; omega
  exact ⟨hto.trans h1.1, hsz, hmax⟩

/-- Inductive predicate for a sorted pairwise-disjoint list of `BoxedSegSLP`s (like `{L^{3j}(utUA)}^{e_j}`!). -/
inductive DisjointBoxChain : List BoxedSegSLP → Prop where
  | nil : DisjointBoxChain []
  | single (B : BoxedSegSLP) : DisjointBoxChain [B]
  | cons (A B : BoxedSegSLP) (rest : List BoxedSegSLP)
      (hdisj : A.hi.cmp B.lo ≠ .gt)
      (htail : DisjointBoxChain (B :: rest)) : DisjointBoxChain (A :: B :: rest)

def foldCompPA : List BoxedSegSLP → PAHomeo
  | [] => PAHomeo.id
  | B :: rest => PAHomeo.comp B.toPA (foldCompPA rest)

def sumCoreSizes : List BoxedSegSLP → Nat
  | [] => 0
  | B :: rest => B.core.size + sumCoreSizes rest

def maxCoreReps : List BoxedSegSLP → Nat
  | [] => 1
  | B :: rest => max B.core.maxReps (maxCoreReps rest)

/-- **`[机证]` Exact Linear-Size `SegSLP` Composition of ANY `m` Pairwise-Disjoint `BoxedSegSLP`s!** -/
theorem theorem_compSegSLP_disjoint_chain_linear :
    ∀ (bs : List BoxedSegSLP), DisjointBoxChain bs →
      ∃ G : SegSLP,
        G.toPA = foldCompPA bs ∧
        G.size ≤ sumCoreSizes bs + 3 * bs.length + 2 ∧
        G.maxReps ≤ maxCoreReps bs := by
  have hne : ∀ (bs : List BoxedSegSLP), DisjointBoxChain bs → bs ≠ [] →
      ∃ B : BoxedSegSLP,
        (match bs with | A :: _ => B.lo = A.lo | [] => True) ∧
        B.toPA = foldCompPA bs ∧
        B.core.size ≤ sumCoreSizes bs + 3 * bs.length ∧
        B.core.maxReps ≤ maxCoreReps bs := by
    intro bs hch
    induction hch with
    | nil => intro h; exact absurd rfl h
    | single B =>
      intro _
      refine ⟨B, rfl, ?_, by simp [sumCoreSizes], Nat.le_max_left _ _⟩
      unfold foldCompPA; exact (theorem_pa_comp_id_right B.toPA).symm
    | cons A B rest hdisj htail ih =>
      intro _
      obtain ⟨Btot, hlo, hpa, hsz, hmax⟩ := ih (by simp)
      dsimp only at hlo
      have hdisj' : A.hi.cmp Btot.lo ≠ .gt := by rw [hlo]; exact hdisj
      have hC := compBoxedDisjoint_toPA_and_size A Btot hdisj'
      refine ⟨compBoxedDisjoint A Btot hdisj', rfl, ?_, ?_, ?_⟩
      · change (compBoxedDisjoint A Btot hdisj').toPA = PAHomeo.comp A.toPA (foldCompPA (B :: rest))
        rw [hC.1, hpa]
      · simp only [sumCoreSizes, List.length_cons] at hsz ⊢; omega
      · simp only [maxCoreReps] at hmax ⊢; omega
  intro bs hch
  cases bs with
  | nil =>
    let G0 : SegSLP := ⟨[.empty], fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; trivial, 0, by simp⟩
    refine ⟨G0, ?_, by simp [G0, SegSLP.size, sumCoreSizes], by simp [G0, SegSLP.maxReps, maxCoreReps, SegRule.repsOf]⟩
    apply PAHomeo.ext; rfl
  | cons A rest =>
    obtain ⟨Btot, _, hpa, hsz, hmax⟩ := hne (A :: rest) hch (by simp)
    refine ⟨Btot.toSegSLP, hpa, ?_, ?_⟩
    · simp only [BoxedSegSLP.toSegSLP, SegSLP.size, List.length_append, List.length_cons, List.length_nil] at hsz ⊢
      omega
    · unfold BoxedSegSLP.toSegSLP SegSLP.maxReps; dsimp only
      rw [foldl_max_append_one]
      change max (Btot.core.rules.foldl (fun acc r => max acc r.repsOf) 1) 1 ≤ _
      have hge := foldl_max_ge Btot.core.rules 1
      unfold SegSLP.maxReps at hmax; omega

/-! ### Part 1B: Exact Codomain Interval Splitting `splitRuleByY` & General Online `compSegSLP` with Breakpoint-Overlap Accounting (`[机证]`) -/

theorem DyadPos.cmp_add_left (a b c : DyadPos) : (a.add b).cmp (a.add c) = b.cmp c := by
  rw [← DyadPos.cmp_sub_iff (DyadPos.cmp_gt_add_left a b), DyadPos.add_sub_left]

theorem DyadPos.add_sub_right {a b c : DyadPos} (h : a.cmp c = .gt) :
    (a.add b).sub c = (a.sub c).add b := by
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

/-- Exact geometric-sum conservation invariant of `liftCopyAux` (`geomSum(k) + xRem = x_init`). -/
theorem liftCopyAux_geomSum_eq (w h : DyadPos) (a b : Int) (reps : Nat) :
    ∀ (j kAcc : Nat) (xRem : DyadPos) (yAcc : Option DyadPos),
      let res := liftCopyAux a b reps (buildPow2Table w h a b j) kAcc xRem yAcc
      optAddPos (geomSumSpec w a res.1) (some res.2.1) = optAddPos (geomSumSpec w a kAcc) (some xRem) := by
  intro j; induction j with
  | zero => intro _ _ _; rfl
  | succ j ih =>
    intro kAcc xRem yAcc
    simp only [buildPow2Table, liftCopyAux]
    by_cases hfit : kAcc + 2 ^ j < reps
    · simp only [hfit, ↓reduceIte]
      cases hcmp : xRem.cmp ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) with
      | lt | eq => exact ih kAcc xRem yAcc
      | gt =>
        dsimp only
        rw [ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a))) _]
        rw [geomSumSpec_add, ← pow2GeomSum_eq_spec w a j]
        simp only [optScalePos, optAddPos_assoc]
        congr 1; simp only [optAddPos]
        rw [DyadPos.add_comm, DyadPos.sub_add_cancel hcmp]
    · simp only [hfit, ↓reduceIte]; exact ih kAcc xRem yAcc

/-- Exact codomain cut of a segment list at height `yCut`. -/
def splitSegsByY : List Seg → DyadPos → List Seg × List Seg
  | [], _ => ([], [])
  | s :: rest, yCut =>
    let h := s.dx.scale s.logSlope
    match yCut.cmp h with
    | .lt =>
      let s1 : Seg := ⟨yCut.scale (-s.logSlope), s.logSlope⟩
      let s2 : Seg := ⟨(h.sub yCut).scale (-s.logSlope), s.logSlope⟩
      ([s1], s2 :: rest)
    | .eq => ([s], rest)
    | .gt =>
      let (l1, l2) := splitSegsByY rest (yCut.sub h)
      (s :: l1, l2)

theorem evalPtAux_splitSegsByY (l : List Seg) :
    ∀ (yCut x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux ((splitSegsByY l yCut).1 ++ (splitSegsByY l yCut).2) x yAcc = evalPtAux l x yAcc := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro yCut x yAcc
    unfold splitSegsByY; dsimp only
    cases hc : yCut.cmp (s.dx.scale s.logSlope) with
    | lt =>
      dsimp only [List.singleton_append]
      have hgt : (s.dx.scale s.logSlope).cmp yCut = .gt := DyadPos.cmp_flip_lt_gt hc
      have hdx : (yCut.scale (-s.logSlope)).add (((s.dx.scale s.logSlope).sub yCut).scale (-s.logSlope)) = s.dx := by
        rw [← DyadPos.scale_add, DyadPos.add_comm, DyadPos.sub_add_cancel hgt,
            DyadPos.scale_add_exp, show s.logSlope + -s.logSlope = 0 by omega, DyadPos.scale_zero]
      rw [← evalPtAux_same_slope_merge, hdx]
    | eq => rfl
    | gt =>
      dsimp only [List.cons_append]
      unfold evalPtAux
      cases x.cmp s.dx with
      | lt | eq => rfl
      | gt => exact ih (yCut.sub (s.dx.scale s.logSlope)) (x.sub s.dx) _

theorem segsOptHeight_splitSegsByY (l : List Seg) :
    ∀ (yCut H : DyadPos), segsOptHeight l = some H →
      (yCut.cmp H ≠ .gt → segsOptHeight (splitSegsByY l yCut).1 = some yCut) ∧
      (yCut.cmp H = .lt → segsOptHeight (splitSegsByY l yCut).2 = some (H.sub yCut)) ∧
      (yCut.cmp H ≠ .lt → splitSegsByY l yCut = (l, [])) := by
  induction l with
  | nil => intro _ _ h; simp [segsOptHeight] at h
  | cons s rest ih =>
    intro yCut H hh
    let hs := s.dx.scale s.logSlope
    have hhs_def : s.dx.scale s.logSlope = hs := rfl
    cases hr : segsOptHeight rest with
    | none =>
      have hnil := (segsOptHeight_none_iff rest).mp hr; subst hnil
      simp only [segsOptHeight, optAddPos, Option.some.injEq] at hh; subst hh
      unfold splitSegsByY; dsimp only
      cases hc : yCut.cmp (s.dx.scale s.logSlope) with
      | lt =>
        dsimp only
        refine ⟨fun _ => ?_, fun _ => ?_, fun h => absurd rfl h⟩
        · simp only [segsOptHeight, optAddPos, DyadPos.scale_add_exp,
                     show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        · simp only [segsOptHeight, optAddPos, DyadPos.scale_add_exp,
                     show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
      | eq =>
        dsimp only
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        refine ⟨fun _ => by simp [segsOptHeight, optAddPos, heq], (fun h => by cases h), fun _ => rfl⟩
      | gt =>
        dsimp only
        refine ⟨fun h => absurd rfl h, (fun h => by cases h), fun _ => rfl⟩
    | some hrest =>
      simp only [segsOptHeight, hr, optAddPos, Option.some.injEq] at hh; subst hh
      unfold splitSegsByY; dsimp only
      cases hc : yCut.cmp (s.dx.scale s.logSlope) with
      | lt =>
        have hlt_tot : yCut.cmp ((s.dx.scale s.logSlope).add hrest) = .lt :=
          DyadPos.cmp_lt_trans hc (DyadPos.cmp_lt_add_right _ _)
        refine ⟨fun _ => ?_, fun _ => ?_, fun h => absurd hlt_tot h⟩
        · simp only [segsOptHeight, optAddPos, DyadPos.scale_add_exp,
                     show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        · simp only [segsOptHeight, hr, optAddPos, DyadPos.scale_add_exp,
                     show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
          congr 1
          exact (DyadPos.add_sub_right (DyadPos.cmp_flip_lt_gt hc)).symm
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        have hlt_tot : yCut.cmp ((s.dx.scale s.logSlope).add hrest) = .lt := by
          rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        refine ⟨fun _ => by simp [segsOptHeight, optAddPos, heq], fun _ => ?_, fun h => absurd hlt_tot h⟩
        rw [hr, heq, DyadPos.add_sub_left]
      | gt =>
        have hrec := ih (yCut.sub (s.dx.scale s.logSlope)) hrest hr
        have hcmp_tot : yCut.cmp ((s.dx.scale s.logSlope).add hrest) = (yCut.sub (s.dx.scale s.logSlope)).cmp hrest :=
          (DyadPos.cmp_sub_iff hc).symm
        refine ⟨fun hle => ?_, fun hlt => ?_, fun hge => ?_⟩
        · rw [hcmp_tot] at hle
          simp only [segsOptHeight, hrec.1 hle, optAddPos]
          congr 1; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        · rw [hcmp_tot] at hlt
          rw [hrec.2.1 hlt]
          have hgt_r : hrest.cmp (yCut.sub (s.dx.scale s.logSlope)) = .gt := DyadPos.cmp_flip_lt_gt hlt
          have hsub_eq : hrest.sub (yCut.sub (s.dx.scale s.logSlope)) = ((s.dx.scale s.logSlope).add hrest).sub yCut := by
            apply DyadPos.add_left_cancel (a := yCut)
            have h1 : yCut.add (((s.dx.scale s.logSlope).add hrest).sub yCut) = (s.dx.scale s.logSlope).add hrest := by
              rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt (by rwa [hcmp_tot]))
            have h2 : (s.dx.scale s.logSlope).add (yCut.sub (s.dx.scale s.logSlope)) = yCut := by
              rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
            have h3 : (yCut.sub (s.dx.scale s.logSlope)).add (hrest.sub (yCut.sub (s.dx.scale s.logSlope))) = hrest := by
              rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_r
            rw [h1]; conv => lhs; arg 1; rw [← h2]
            rw [DyadPos.add_assoc, h3]
          rw [hsub_eq]
        · rw [hcmp_tot] at hge
          rw [hrec.2.2 hge]

theorem splitSegsByY_append (l1 l2 : List Seg) (yCut : DyadPos) :
    match segsOptHeight l1 with
    | none => splitSegsByY (l1 ++ l2) yCut = splitSegsByY l2 yCut
    | some h1 =>
      match yCut.cmp h1 with
      | .lt => splitSegsByY (l1 ++ l2) yCut = ((splitSegsByY l1 yCut).1, (splitSegsByY l1 yCut).2 ++ l2)
      | .eq => splitSegsByY (l1 ++ l2) yCut = (l1, l2)
      | .gt => splitSegsByY (l1 ++ l2) yCut = (l1 ++ (splitSegsByY l2 (yCut.sub h1)).1, (splitSegsByY l2 (yCut.sub h1)).2) := by
  induction l1 generalizing yCut with
  | nil => rfl
  | cons s rest ih =>
    cases hr : segsOptHeight rest with
    | none =>
      have hnil := (segsOptHeight_none_iff rest).mp hr; subst hnil
      simp only [segsOptHeight, optAddPos, List.singleton_append]
      cases hc : yCut.cmp (s.dx.scale s.logSlope) with
      | lt => simp [splitSegsByY, hc]
      | eq => simp [splitSegsByY, hc]
      | gt => simp [splitSegsByY, hc]
    | some hrest =>
      simp only [segsOptHeight, hr, optAddPos, List.cons_append]
      cases hc1 : yCut.cmp (s.dx.scale s.logSlope) with
      | lt =>
        have hlt_tot : yCut.cmp ((s.dx.scale s.logSlope).add hrest) = .lt :=
          DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right _ _)
        rw [hlt_tot]; simp [splitSegsByY, hc1]
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc1
        have hlt_tot : yCut.cmp ((s.dx.scale s.logSlope).add hrest) = .lt := by
          rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        rw [hlt_tot]; simp [splitSegsByY, hc1]
      | gt =>
        have hrec := ih (yCut.sub (s.dx.scale s.logSlope))
        rw [hr] at hrec; dsimp only at hrec
        rw [← DyadPos.cmp_sub_iff hc1]
        cases hc2 : (yCut.sub (s.dx.scale s.logSlope)).cmp hrest with
        | lt =>
          rw [hc2] at hrec; dsimp only at hrec ⊢
          unfold splitSegsByY; simp only [hc1, hrec]
        | eq =>
          rw [hc2] at hrec; dsimp only at hrec ⊢
          unfold splitSegsByY; simp only [hc1, hrec]
        | gt =>
          rw [hc2] at hrec; dsimp only at hrec ⊢
          conv => lhs; unfold splitSegsByY
          simp only [hc1, hrec, DyadPos.sub_sub_eq_sub_add hc1 hc2]

theorem splitSegsByY_shiftSegs (da db : Int) (l : List Seg) :
    ∀ yCut : DyadPos,
      splitSegsByY (shiftSegs da db l) yCut =
      (shiftSegs da db (splitSegsByY l (yCut.scale (-(da + db)))).1,
       shiftSegs da db (splitSegsByY l (yCut.scale (-(da + db)))).2) := by
  induction l with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro yCut
    change splitSegsByY (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) yCut = _
    unfold splitSegsByY; dsimp only
    have hh_eq : (s.dx.scale da).scale (s.logSlope + db) = (s.dx.scale s.logSlope).scale (da + db) := by
      rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    have hcmp : yCut.cmp ((s.dx.scale da).scale (s.logSlope + db)) =
                (yCut.scale (-(da + db))).cmp (s.dx.scale s.logSlope) := by
      rw [hh_eq, ← DyadPos.cmp_scale yCut _ (-(da + db)), DyadPos.scale_add_exp,
          show da + db + -(da + db) = 0 by omega, DyadPos.scale_zero]
    rw [hcmp]
    cases hc : (yCut.scale (-(da + db))).cmp (s.dx.scale s.logSlope) with
    | lt =>
      dsimp only [shiftSegs, List.map_cons, List.map_nil]
      congr 1
      · congr 1; congr 1
        rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
      · congr 1; congr 1
        have hsub : ((s.dx.scale da).scale (s.logSlope + db)).sub yCut =
                    ((s.dx.scale s.logSlope).sub (yCut.scale (-(da + db)))).scale (da + db) := by
          have h1 := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt hc) (da + db)
          have h1l : ((s.dx.scale s.logSlope).scale (da + db)) = (s.dx.scale da).scale (s.logSlope + db) := hh_eq.symm
          have h1r : (yCut.scale (-(da + db))).scale (da + db) = yCut := by
            rw [DyadPos.scale_add_exp, show -(da + db) + (da + db) = 0 by omega, DyadPos.scale_zero]
          rw [h1l, h1r] at h1
          exact h1
        rw [hsub, DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    | eq => rfl
    | gt =>
      dsimp only
      have hsub : (yCut.sub ((s.dx.scale da).scale (s.logSlope + db))).scale (-(da + db)) =
                  (yCut.scale (-(da + db))).sub (s.dx.scale s.logSlope) := by
        have hgt_orig : yCut.cmp ((s.dx.scale da).scale (s.logSlope + db)) = .gt := by rw [hcmp, hc]
        rw [← DyadPos.sub_scale hgt_orig (-(da + db)), hh_eq, DyadPos.scale_add_exp,
            show da + db + -(da + db) = 0 by omega, DyadPos.scale_zero]
      rw [ih (yCut.sub ((s.dx.scale da).scale (s.logSlope + db))), hsub]; rfl

/-- Exact double-cut slice identity: splitting `L` at `y0 + dx` then taking the suffix after `y0`
    equals taking the suffix after `y0` then taking the prefix of height `dx`! -/
theorem splitSegsByY_slice_eq (l : List Seg) :
    ∀ (y0 dx : DyadPos),
      (splitSegsByY (splitSegsByY l (y0.add dx)).1 y0).2 = (splitSegsByY (splitSegsByY l y0).2 dx).1 ∧
      (splitSegsByY (splitSegsByY l y0).2 dx).2 = (splitSegsByY l (y0.add dx)).2 := by
  induction l with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro y0 dx
    let h := s.dx.scale s.logSlope
    have hh : s.dx.scale s.logSlope = h := rfl
    cases hc0 : y0.cmp h with
    | lt =>
      have hgt_hy0 : h.cmp y0 = .gt := DyadPos.cmp_flip_lt_gt hc0
      have hhy0_sum : y0.add (h.sub y0) = h := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_hy0
      have hcmp_sum : (y0.add dx).cmp h = dx.cmp (h.sub y0) := by
        conv => lhs; rw [← hhy0_sum]
        exact DyadPos.cmp_add_left y0 dx (h.sub y0)
      cases hc1 : (y0.add dx).cmp h with
      | lt =>
        have hdx_lt : dx.cmp (h.sub y0) = .lt := by rw [← hcmp_sum, hc1]
        have h1 : splitSegsByY (s :: rest) (y0.add dx) =
            ([⟨(y0.add dx).scale (-s.logSlope), s.logSlope⟩],
             ⟨(h.sub (y0.add dx)).scale (-s.logSlope), s.logSlope⟩ :: rest) := by
          unfold splitSegsByY; simp only [hh, hc1]
        have h2 : splitSegsByY (s :: rest) y0 =
            ([⟨y0.scale (-s.logSlope), s.logSlope⟩],
             ⟨(h.sub y0).scale (-s.logSlope), s.logSlope⟩ :: rest) := by
          unfold splitSegsByY; simp only [hh, hc0]
        rw [h1, h2]; dsimp only
        have hsc1 : ((y0.add dx).scale (-s.logSlope)).scale s.logSlope = y0.add dx := by
          rw [DyadPos.scale_add_exp, show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        have hsc2 : ((h.sub y0).scale (-s.logSlope)).scale s.logSlope = h.sub y0 := by
          rw [DyadPos.scale_add_exp, show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        have hlt_y0 : y0.cmp (y0.add dx) = .lt := DyadPos.cmp_lt_add_right y0 dx
        simp only [splitSegsByY, hsc1, hsc2, hlt_y0, hdx_lt, DyadPos.add_sub_left, DyadPos.sub_sub_inner hc1, and_self]
      | eq =>
        have hdx_eq : dx.cmp (h.sub y0) = .eq := by rw [← hcmp_sum, hc1]
        have h1 : splitSegsByY (s :: rest) (y0.add dx) = ([s], rest) := by
          conv => lhs; unfold splitSegsByY
          simp only [hh, hc1]
        have h2 : splitSegsByY (s :: rest) y0 =
            ([⟨y0.scale (-s.logSlope), s.logSlope⟩],
             ⟨(h.sub y0).scale (-s.logSlope), s.logSlope⟩ :: rest) := by
          conv => lhs; unfold splitSegsByY
          simp only [hh, hc0]
        rw [h1, h2]; dsimp only
        have hsc2 : ((h.sub y0).scale (-s.logSlope)).scale s.logSlope = h.sub y0 := by
          rw [DyadPos.scale_add_exp, show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        simp only [splitSegsByY, hh, hc0, hsc2, hdx_eq, and_self]
      | gt =>
        have hdx_gt : dx.cmp (h.sub y0) = .gt := by rw [← hcmp_sum, hc1]
        have h1 : splitSegsByY (s :: rest) (y0.add dx) =
            (s :: (splitSegsByY rest ((y0.add dx).sub h)).1, (splitSegsByY rest ((y0.add dx).sub h)).2) := by
          conv => lhs; unfold splitSegsByY
          simp only [hh, hc1]
        have h2 : splitSegsByY (s :: rest) y0 =
            ([⟨y0.scale (-s.logSlope), s.logSlope⟩],
             ⟨(h.sub y0).scale (-s.logSlope), s.logSlope⟩ :: rest) := by
          conv => lhs; unfold splitSegsByY
          simp only [hh, hc0]
        rw [h1, h2]; dsimp only
        have hsc2 : ((h.sub y0).scale (-s.logSlope)).scale s.logSlope = h.sub y0 := by
          rw [DyadPos.scale_add_exp, show -s.logSlope + s.logSlope = 0 by omega, DyadPos.scale_zero]
        simp only [splitSegsByY, hh, hc0, hsc2, hdx_gt, DyadPos.sub_sub_right hc0 hdx_gt, and_self]
    | eq =>
      have hy0_eq : y0 = h := (DyadPos.cmp_eq_iff _ _).mp hc0
      have h1 : splitSegsByY (s :: rest) (y0.add dx) =
          (s :: (splitSegsByY rest dx).1, (splitSegsByY rest dx).2) := by
        conv => lhs; unfold splitSegsByY
        simp only [hh, hy0_eq, DyadPos.cmp_gt_add_left, DyadPos.add_sub_left]
      have h2 : splitSegsByY (s :: rest) y0 = ([s], rest) := by
        conv => lhs; unfold splitSegsByY
        simp only [hh, hc0]
      rw [h1, h2]; dsimp only
      simp only [splitSegsByY, hh, hc0, and_self]
    | gt =>
      have hgt_sum : (y0.add dx).cmp h = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc0) (DyadPos.cmp_lt_add_right y0 dx))
      have h1 : splitSegsByY (s :: rest) (y0.add dx) =
          (s :: (splitSegsByY rest ((y0.sub h).add dx)).1, (splitSegsByY rest ((y0.sub h).add dx)).2) := by
        conv => lhs; unfold splitSegsByY
        simp only [hh, hgt_sum, DyadPos.add_sub_right hc0]
      have h2 : splitSegsByY (s :: rest) y0 =
          (s :: (splitSegsByY rest (y0.sub h)).1, (splitSegsByY rest (y0.sub h)).2) := by
        conv => lhs; unfold splitSegsByY
        simp only [hh, hc0]
      rw [h1, h2]; dsimp only
      have hrec := ih (y0.sub h) dx
      conv => lhs; arg 1; arg 1; unfold splitSegsByY
      simp only [hh, hc0]; exact hrec

/-- Exact shift identity for `expandAffineRepeatAux` (for suffix copies `k+1 .. reps-1`). -/
theorem shiftSegs_expandAffineRepeatAux_offset (base : List Seg) (a b : Int) (m j n : Nat) :
    shiftSegs ((m : Int) * a) ((m : Int) * b) (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux base a b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    rw [shiftSegs_append, ih (j + 1)]
    have hadd : m + (j + 1) = (m + j) + 1 := by omega
    rw [hadd]; congr 1
    clear ih hadd
    induction base with
    | nil => rfl
    | cons s rest ihr =>
      unfold shiftSegs at ihr ⊢; simp only [List.map_cons, ihr, DyadPos.scale_add_exp]
      congr 1; congr 1
      · congr 1; rw [Int.natCast_add, Int.add_mul]; omega
      · rw [Int.natCast_add, Int.add_mul]; omega

/-- Exact `expandGeomRunAux` shift identity for suffix copies `k+1 .. len-1`. -/
theorem expandGeomRunAux_offset (dx0 : DyadPos) (a s0 b : Int) (m j n : Nat) :
    expandGeomRunAux (dx0.scale ((m : Int) * a)) a (s0 + (m : Int) * b) b j n =
    expandGeomRunAux dx0 a s0 b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux
    rw [ih (j + 1), DyadPos.scale_add_exp]
    have hadd : m + (j + 1) = (m + j) + 1 := by omega
    rw [hadd]; congr 1; congr 1
    · congr 1; rw [Int.natCast_add, Int.add_mul]
    · rw [Int.natCast_add, Int.add_mul]; omega

/-- Exact codomain split of `expandAffineRepeatAux base a b 0 reps` via binary-lifting `findGeomCopy`! -/
theorem splitSegsByY_expandAffineRepeatAux (base : List Seg) (a b : Int) (reps : Nat)
    (hc hTot yCut : DyadPos)
    (hhc : segsOptHeight base = some hc)
    (hreps : 1 ≤ reps)
    (hhtot : geomSumSpec hc (a + b) reps = some hTot)
    (hlt : yCut.cmp hTot = .lt) :
    let res := findGeomCopy hc hc (a + b) 0 reps yCut none
    let k := res.1
    let yRem := res.2.1
    let sp := splitSegsByY base (yRem.scale (-((k : Int) * (a + b))))
    k < reps ∧
    yRem.cmp (hc.scale ((k : Int) * (a + b))) ≠ .gt ∧
    splitSegsByY (expandAffineRepeatAux base a b 0 reps) yCut =
      (expandAffineRepeatAux base a b 0 k ++ shiftSegs ((k : Int) * a) ((k : Int) * b) sp.1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) sp.2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
  have hfind := liftCopyAux_sound hc hc (a + b) 0 reps (log2Nat reps + 1) 0 yCut none (by omega)
    (fun d hd => by
      have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by
        have := pow2_log2Nat_succ_gt reps; omega
      rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, hhtot] at hd
      injection hd with hd'; subst hd'; rw [hlt]; intro c; cases c)
  have hinv := liftCopyAux_geomSum_eq hc hc (a + b) 0 reps (log2Nat reps + 1) 0 yCut none
  dsimp only [findGeomCopy] at hfind hinv ⊢
  generalize hres : liftCopyAux (a + b) 0 reps (buildPow2Table hc hc (a + b) 0 (log2Nat reps + 1)) 0 yCut none = res at hfind hinv ⊢
  rcases res with ⟨k, yRem, yAcc'⟩
  dsimp only at hfind hinv ⊢
  have hk_lt : k < reps := hfind.1
  have hyRem_le : yRem.cmp (hc.scale ((k : Int) * (a + b))) ≠ .gt := hfind.2.1
  refine ⟨hk_lt, hyRem_le, ?_⟩
  have hdeq : reps = k + (1 + (reps - k - 1)) := by omega
  conv => lhs; arg 1; rw [hdeq, expandAffineRepeatAux_split, expandAffineRepeatAux_split]
  have hcopy : expandAffineRepeatAux base a b (0 + k) 1 = shiftSegs ((k : Int) * a) ((k : Int) * b) base := by
    simp [expandAffineRepeatAux]
  have hsuf : expandAffineRepeatAux base a b (0 + k + 1) (reps - k - 1) =
              shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1)) := by
    rw [shiftSegs_expandAffineRepeatAux_offset]; simp
  rw [hcopy, hsuf]
  -- Split `copy_k ++ suf` at `yRem`:
  have hsp_mid : splitSegsByY (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
      shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) yRem =
      (shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY base (yRem.scale (-((k : Int) * (a + b))))).1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY base (yRem.scale (-((k : Int) * (a + b))))).2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
    have happ := splitSegsByY_append (shiftSegs ((k : Int) * a) ((k : Int) * b) base)
      (shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) yRem
    have hhk : segsOptHeight (shiftSegs ((k : Int) * a) ((k : Int) * b) base) = some (hc.scale ((k : Int) * (a + b))) := by
      rw [segsOptHeight_shiftSegs, hhc, ← Int.mul_add]; rfl
    rw [hhk] at happ; dsimp only at happ
    have hsh := splitSegsByY_shiftSegs ((k : Int) * a) ((k : Int) * b) base yRem
    rw [← Int.mul_add] at hsh
    cases hcy : yRem.cmp (hc.scale ((k : Int) * (a + b))) with
    | gt => exact absurd hcy hyRem_le
    | lt =>
      rw [hcy] at happ; rw [happ, hsh]
    | eq =>
      rw [hcy] at happ; rw [happ]
      have hge := (segsOptHeight_splitSegsByY (shiftSegs ((k : Int) * a) ((k : Int) * b) base) yRem _ hhk).2.2 (by rw [hcy]; intro c; cases c)
      rw [hsh] at hge
      injection hge with hL hR
      rw [hL, hR]; simp
  -- Now split `pref ++ (copy_k ++ suf)` at `yCut`:
  have hsp_pref := splitSegsByY_append (expandAffineRepeatAux base a b 0 k)
    (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
     shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) yCut
  rw [segsOptHeight_expandAffineRepeatAux, hhc] at hsp_pref
  simp only [Int.natCast_zero, Int.zero_mul] at hsp_pref
  cases hk0 : k with
  | zero =>
    subst hk0
    simp only [geomSumSpec, optScalePos] at hsp_pref hinv
    simp only [optAddPos, Option.some.injEq] at hinv
    subst hinv
    rw [hsp_pref, hsp_mid]; simp [expandAffineRepeatAux]
  | succ m =>
    subst hk0
    obtain ⟨hPref, hPref_eq⟩ := geomSumSpec_some_of_pos hc (a + b) (n := m + 1) (by omega)
    rw [hPref_eq] at hsp_pref hinv
    simp only [geomSumSpec, optScalePos, DyadPos.scale_zero, optAddPos, Option.some.injEq] at hsp_pref hinv
    have hgt_pref : yCut.cmp hPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left hPref yRem
    have hsub_pref : yCut.sub hPref = yRem := by rw [← hinv]; exact DyadPos.add_sub_left hPref yRem
    rw [hgt_pref, hsub_pref] at hsp_pref
    rw [hsp_pref, hsp_mid]

/-- Exact segment-list composition `compSegsWithList l hs` (`H ∘ l`), matching `PAHomeo.comp` pointwise! -/
def compSegsWithList (l : List Seg) : List Seg → List Seg
  | [] => l
  | h :: hrest =>
    match segsOptHeight l with
    | none => h :: hrest
    | some hl =>
      match h.dx.cmp hl with
      | .lt =>
        let sp := splitSegsByY l h.dx
        shiftSegs 0 h.logSlope sp.1 ++ compSegsWithList sp.2 hrest
      | .eq => shiftSegs 0 h.logSlope l ++ hrest
      | .gt => shiftSegs 0 h.logSlope l ++ (⟨h.dx.sub hl, h.logSlope⟩ :: hrest)

/-- **`[机证]` Exact pointwise soundness of `compSegsWithList` (`evalPtAux (compSegsWithList l hs) x = hs(l(x))`).** -/
theorem evalPtAux_compSegsWithList (hs : List Seg) :
    ∀ (l : List Seg) (x : DyadPos),
      evalPtAux (compSegsWithList l hs) x none = evalPtAux hs (evalPtAux l x none) none := by
  induction hs with
  | nil => intro _ _; rfl
  | cons h hrest ih =>
    intro l x
    unfold compSegsWithList
    cases hhl : segsOptHeight l with
    | none =>
      have hnil := (segsOptHeight_none_iff l).mp hhl; subst hnil; rfl
    | some hl =>
      have hne : l ≠ [] := fun hc => by rw [hc] at hhl; cases hhl
      cases hwl : segsOptWidth l with
      | none => exact absurd ((segsOptWidth_none_iff l).mp hwl) hne
      | some wl =>
        dsimp only
        cases hcmp : h.dx.cmp hl with
        | gt =>
          dsimp only
          have hsp := evalPtAux_append_split (shiftSegs 0 h.logSlope l) (⟨h.dx.sub hl, h.logSlope⟩ :: hrest) x none
          rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs, hwl, hhl] at hsp
          simp only [optScalePos, DyadPos.scale_zero, Int.zero_add, optAddPos] at hsp
          cases hx : x.cmp wl with
          | lt | eq =>
            rw [hx] at hsp; rw [hsp]
            have hle_x : x.cmp wl ≠ .gt := by rw [hx]; intro c; cases c
            rw [evalPtAux_shiftSegs_of_le 0 h.logSlope l x none wl hwl (by rwa [DyadPos.scale_zero])]
            simp only [optAddRight, Int.neg_zero, Int.zero_add, DyadPos.scale_zero]
            have hle_y : (evalPtAux l x none).cmp hl ≠ .gt := evalPtAux_le_height l wl hl x hwl hhl hle_x
            have hlt_y : (evalPtAux l x none).cmp h.dx = .lt :=
              DyadPos.cmp_le_lt_trans hle_y (DyadPos.cmp_flip_gt_lt hcmp)
            rw [evalPtAux_head_le h hrest _ (by rw [hlt_y]; intro c; cases c)]
          | gt =>
            rw [hx] at hsp; rw [hsp]
            have hlx : evalPtAux l x none = hl.add (x.sub wl) := by
              have h0 := evalPtAux_append_split l [] x none
              rw [List.append_nil, hwl, hhl] at h0; dsimp only at h0; rw [hx] at h0
              simpa [evalPtAux, optAddPos] using h0
            rw [hlx]
            have hdx_eq : hl.add (h.dx.sub hl) = h.dx := by
              rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hcmp
            conv => rhs; arg 1; change ⟨h.dx, h.logSlope⟩ :: hrest; rw [← hdx_eq]
            rw [evalPtAux_same_slope_merge, evalPtAux_head_gt, evalPtAux_yAcc_eq]; rfl
        | eq =>
          dsimp only
          have heq : h.dx = hl := (DyadPos.cmp_eq_iff _ _).mp hcmp
          have hsp := evalPtAux_append_split (shiftSegs 0 h.logSlope l) hrest x none
          rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs, hwl, hhl] at hsp
          simp only [optScalePos, DyadPos.scale_zero, Int.zero_add, optAddPos] at hsp
          cases hx : x.cmp wl with
          | lt | eq =>
            rw [hx] at hsp; rw [hsp]
            have hle_x : x.cmp wl ≠ .gt := by rw [hx]; intro c; cases c
            rw [evalPtAux_shiftSegs_of_le 0 h.logSlope l x none wl hwl (by rwa [DyadPos.scale_zero])]
            simp only [optAddRight, Int.neg_zero, Int.zero_add, DyadPos.scale_zero]
            have hle_y : (evalPtAux l x none).cmp h.dx ≠ .gt := by
              rw [heq]; exact evalPtAux_le_height l wl hl x hwl hhl hle_x
            rw [evalPtAux_head_le h hrest _ hle_y]
          | gt =>
            rw [hx] at hsp; rw [hsp]
            have hlx : evalPtAux l x none = h.dx.add (x.sub wl) := by
              have h0 := evalPtAux_append_split l [] x none
              rw [List.append_nil, hwl, hhl] at h0; dsimp only at h0; rw [hx, ← heq] at h0
              simpa [evalPtAux, optAddPos] using h0
            rw [hlx, ← heq, evalPtAux_head_gt, evalPtAux_yAcc_eq]; rfl
        | lt =>
          dsimp only
          have hsh := segsOptHeight_splitSegsByY l h.dx hl hhl
          have hh1 : segsOptHeight (splitSegsByY l h.dx).1 = some h.dx := hsh.1 (by rw [hcmp]; intro c; cases c)
          have hne1 : (splitSegsByY l h.dx).1 ≠ [] := fun hc => by rw [hc] at hh1; cases hh1
          cases hw1 : segsOptWidth (splitSegsByY l h.dx).1 with
          | none => exact absurd ((segsOptWidth_none_iff _).mp hw1) hne1
          | some w1 =>
            have hspL := evalPtAux_append_split (shiftSegs 0 h.logSlope (splitSegsByY l h.dx).1)
              (compSegsWithList (splitSegsByY l h.dx).2 hrest) x none
            rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs, hw1, hh1] at hspL
            simp only [optScalePos, DyadPos.scale_zero, Int.zero_add, optAddPos] at hspL
            have hspR := evalPtAux_append_split (splitSegsByY l h.dx).1 (splitSegsByY l h.dx).2 x none
            rw [evalPtAux_splitSegsByY] at hspR
            rw [hw1, hh1] at hspR; simp only [optAddPos] at hspR
            cases hx : x.cmp w1 with
            | lt | eq =>
              rw [hx] at hspL hspR; rw [hspL, hspR]
              have hle_x : x.cmp w1 ≠ .gt := by rw [hx]; intro c; cases c
              rw [evalPtAux_shiftSegs_of_le 0 h.logSlope _ x none w1 hw1 (by rwa [DyadPos.scale_zero])]
              simp only [optAddRight, Int.neg_zero, Int.zero_add, DyadPos.scale_zero]
              have hle_y := evalPtAux_le_height _ w1 h.dx x hw1 hh1 hle_x
              rw [evalPtAux_head_le h hrest _ hle_y]
            | gt =>
              rw [hx] at hspL hspR; rw [hspL, hspR]
              rw [evalPtAux_yAcc_eq (compSegsWithList _ hrest) (x.sub w1) (some (h.dx.scale h.logSlope)),
                  ih (splitSegsByY l h.dx).2 (x.sub w1)]
              rw [evalPtAux_yAcc_eq (splitSegsByY l h.dx).2 (x.sub w1) (some h.dx)]
              simp only [optAddRight]
              rw [evalPtAux_head_gt]

/-- Exact DAG depth of a rule in a well-formed `SegSLP`. -/
def ruleDepthFuel (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    match rules[idx]? with
    | some (.shift c _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.affineRepeat c _ _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.cat l r) => 1 + max (ruleDepthFuel rules fuel l) (ruleDepthFuel rules fuel r)
    | _ => 0

def ruleDepth (rules : List SegRule) (idx : Nat) : Nat :=
  ruleDepthFuel rules (idx + 1) idx

def SegSLP.dagDepth (G : SegSLP) : Nat :=
  ruleDepth G.rules G.root

theorem ruleDepthFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      ruleDepthFuel rules f1 idx = ruleDepthFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold ruleDepthFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | affineRepeat c _ _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

def ruleDepthStep (rules : List SegRule) : SegRule → Nat
  | .empty | .single _ | .geomRun _ _ _ _ _ => 0
  | .shift c _ _ => 1 + ruleDepth rules c
  | .affineRepeat c _ _ _ => 1 + ruleDepth rules c
  | .cat l r => 1 + max (ruleDepth rules l) (ruleDepth rules r)

theorem ruleDepth_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    ruleDepth rules idx = ruleDepthStep rules (rules[idx]'hi) := by
  conv => lhs; unfold ruleDepth ruleDepthFuel
  rw [List.getElem?_eq_getElem hi]
  have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    exact congrArg (1 + ·) (ruleDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | affineRepeat c _ _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    exact congrArg (1 + ·) (ruleDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    rw [ruleDepthFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        ruleDepthFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem ruleDepth_eq_of_getElem? {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} {r : SegRule}
    (h : rules[idx]? = some r) :
    ruleDepth rules idx = ruleDepthStep rules r := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [ruleDepth_eq_of_wf hwf hi]
  rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]

theorem ruleDepth_append_prefix {rules : List SegRule} (hwf : SegRulesWF rules) (extra : List SegRule) :
    ∀ idx < rules.length, ruleDepth (rules ++ extra) idx = ruleDepth rules idx := by
  intro idx hi
  have hfuel : ∀ f idx', idx' < rules.length → idx' < f →
      ruleDepthFuel (rules ++ extra) f idx' = ruleDepthFuel rules f idx' := by
    intro f; induction f with
    | zero => intro _ _ h; omega
    | succ f ihf =>
      intro idx' hi' hf'
      unfold ruleDepthFuel
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      have hrwf := hwf idx' hi'
      cases hr : rules[idx']'hi' with
      | empty | single _ | geomRun _ _ _ _ _ => rfl
      | shift c _ _ =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (1 + ·) (ihf c (by omega) (by omega))
      | affineRepeat c _ _ _ =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (1 + ·) (ihf c (by omega) (by omega))
      | cat l r =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        rw [ihf l (by omega) (by omega), ihf r (by omega) (by omega)]
  exact hfuel (idx + 1) idx hi (by omega)

/-- Helper lemma for `SegRulesWF (rules ++ extra)` when every rule in `extra` is well-formed at its offset. -/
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
    have heq : rules.length + (i - rules.length) = i := by omega
    rwa [heq] at h

/-- Helper lemma: `maxReps` bound on `rules ++ extra` when every rule in `extra` has `repsOf ≤ M`. -/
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
      have hx : x.repsOf ≤ acc := hb x (List.Mem.head _)
      rw [Nat.max_eq_left hx]
      exact ih acc (fun r hr => hb r (List.Mem.tail _ hr))
  rw [hgen extra _ hbound]
  exact Nat.le_refl _

/-- Exact constructive `SegSLP` codomain splitter `splitRuleByYAux`: splits rule `idx` at height `yCut`
    into `(cur', idxL, idxR)` in `≤ 7 * (dagDepth + 1)` new rules, preserving `maxReps` and keeping
    `ruleDepth cur' idxL ≤ 2 * ruleDepth orig idx + 1`! -/
def splitRuleByYAux (origRules : List SegRule) (spans : List SegSpan) :
    Nat → List SegRule → Nat → DyadPos → List SegRule × Nat × Nat
  | 0, cur, _, _ =>
    let n := cur.length
    (cur ++ [.empty], n, n)
  | fuel + 1, cur, idx, yCut =>
    match origRules[idx]? with
    | none | some .empty =>
      let n := cur.length
      (cur ++ [.empty], n, n)
    | some (.single s) =>
      let h := s.dx.scale s.logSlope
      let n := cur.length
      match yCut.cmp h with
      | .lt =>
        let s1 : Seg := ⟨yCut.scale (-s.logSlope), s.logSlope⟩
        let s2 : Seg := ⟨(h.sub yCut).scale (-s.logSlope), s.logSlope⟩
        (cur ++ [.single s1, .single s2], n, n + 1)
      | _ =>
        (cur ++ [.empty], idx, n)
    | some (.geomRun dx0 a s0 b len) =>
      let n := cur.length
      if len = 0 then (cur ++ [.empty], n, n)
      else
        let h0 := dx0.scale s0
        match dyadGeomSum h0 (a + b) len with
        | none => (cur ++ [.empty], n, n)
        | some hTot =>
          match yCut.cmp hTot with
          | .lt =>
            let res := findGeomCopy h0 h0 (a + b) 0 len yCut none
            let k := res.1
            let yRem := res.2.1
            let sk : Seg := ⟨dx0.scale ((k : Int) * a), s0 + (k : Int) * b⟩
            let hk := h0.scale ((k : Int) * (a + b))
            let suf := SegRule.geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1)
            match yRem.cmp hk with
            | .lt =>
              let pref := SegRule.geomRun dx0 a s0 b k
              let s1 : Seg := ⟨yRem.scale (-sk.logSlope), sk.logSlope⟩
              let s2 : Seg := ⟨(hk.sub yRem).scale (-sk.logSlope), sk.logSlope⟩
              (cur ++ [pref, .single s1, .cat n (n + 1), .single s2, suf, .cat (n + 3) (n + 4)], n + 2, n + 5)
            | _ =>
              let pref1 := SegRule.geomRun dx0 a s0 b (k + 1)
              (cur ++ [pref1, suf], n, n + 1)
          | _ =>
            (cur ++ [.empty], idx, n)
    | some (.shift c da db) =>
      let res := splitRuleByYAux origRules spans fuel cur c (yCut.scale (-(da + db)))
      let n := res.1.length
      (res.1 ++ [.shift res.2.1 da db, .shift res.2.2 da db], n, n + 1)
    | some (.affineRepeat c a b reps) =>
      let n0 := cur.length
      if reps = 0 then (cur ++ [.empty], n0, n0)
      else
        match spans[c]?, spans[idx]? with
        | some (_, some hc), some (_, some hTot) =>
          match yCut.cmp hTot with
          | .lt =>
            let gr := findGeomCopy hc hc (a + b) 0 reps yCut none
            let k := gr.1
            let yRem := gr.2.1
            let res := splitRuleByYAux origRules spans fuel cur c (yRem.scale (-((k : Int) * (a + b))))
            let n := res.1.length
            let pref := SegRule.affineRepeat c a b k
            let midL := SegRule.shift res.2.1 ((k : Int) * a) ((k : Int) * b)
            let idxL := SegRule.cat n (n + 1)
            let midR := SegRule.shift res.2.2 ((k : Int) * a) ((k : Int) * b)
            let suf0 := SegRule.affineRepeat c a b (reps - k - 1)
            let suf  := SegRule.shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b)
            let idxR := SegRule.cat (n + 3) (n + 5)
            (res.1 ++ [pref, midL, idxL, midR, suf0, suf, idxR], n + 2, n + 6)
          | _ =>
            (cur ++ [.empty], idx, n0)
        | _, _ => (cur ++ [.empty], n0, n0)
    | some (.cat l r) =>
      match spans[l]? with
      | some (_, none) =>
        splitRuleByYAux origRules spans fuel cur r yCut
      | some (_, some hl) =>
        match yCut.cmp hl with
        | .lt =>
          let res := splitRuleByYAux origRules spans fuel cur l yCut
          let n := res.1.length
          (res.1 ++ [.cat res.2.2 r], res.2.1, n)
        | .eq => (cur, l, r)
        | .gt =>
          let res := splitRuleByYAux origRules spans fuel cur r (yCut.sub hl)
          let n := res.1.length
          (res.1 ++ [.cat l res.2.1], n, res.2.2)
      | none =>
        let n := cur.length
        (cur ++ [.empty], n, n)

def splitRuleByY (rules : List SegRule) (idx : Nat) (yCut : DyadPos) : List SegRule × Nat × Nat :=
  splitRuleByYAux rules (buildSpans rules) (idx + 1) rules idx yCut

/-- **`[机证]` Complete 8-way correctness, size, depth, and `maxReps` invariant of `splitRuleByYAux`!** -/
theorem splitRuleByYAux_spec (origRules : List SegRule) (hwf0 : SegRulesWF origRules) :
    ∀ (fuel : Nat) (cur : List SegRule) (idx : Nat) (yCut : DyadPos),
      (∃ ex, cur = origRules ++ ex) →
      SegRulesWF cur →
      idx < origRules.length →
      idx < fuel →
      let res := splitRuleByYAux origRules (buildSpans origRules) fuel cur idx yCut
      (∃ ex', res.1 = cur ++ ex') ∧
      SegRulesWF res.1 ∧
      res.2.1 < res.1.length ∧
      res.2.2 < res.1.length ∧
      expandRule res.1 res.2.1 = (splitSegsByY (expandRule origRules idx) yCut).1 ∧
      expandRule res.1 res.2.2 = (splitSegsByY (expandRule origRules idx) yCut).2 ∧
      res.1.length ≤ cur.length + 7 * (ruleDepth origRules idx + 1) ∧
      ruleDepth res.1 res.2.1 ≤ 2 * ruleDepth origRules idx + 1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
  have hsp := buildSpans_sound origRules hwf0
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro cur idx yCut ⟨ex0, hcur_eq⟩ hwfc hi hf
    have hi_cur : idx < cur.length := by rw [hcur_eq]; simp; omega
    have h1_le_cur : 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur 1
    have hrep_orig : ∀ i (h : i < origRules.length),
        (origRules[i]'h).repsOf ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
      intro i h
      have hmem : origRules[i]'h ∈ cur := by rw [hcur_eq]; exact List.mem_append_left ex0 (List.getElem_mem h)
      exact foldl_max_mem cur 1 _ hmem
    unfold splitRuleByYAux
    rw [List.getElem?_eq_getElem hi]
    have hrwf := hwf0 idx hi
    have hexp0 := expandRule_eq_of_wf hwf0 hi
    have hdep0 := ruleDepth_eq_of_wf hwf0 hi
    have hexp_cur_orig : ∀ j < origRules.length, expandRule cur j = expandRule origRules j := by
      intro j hj; rw [hcur_eq]; exact expandRule_append_prefix hwf0 ex0 j hj
    have hdep_cur_orig : ∀ j < origRules.length, ruleDepth cur j = ruleDepth origRules j := by
      intro j hj; rw [hcur_eq]; exact ruleDepth_append_prefix hwf0 ex0 j hj
    cases hr : origRules[idx]'hi with
    | empty =>
      rw [hr] at hexp0 hdep0; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      have hwf' : SegRulesWF (cur ++ [.empty]) :=
        segRulesWF_append_extra hwfc (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; trivial)
      have hget : (cur ++ [.empty])[cur.length]? = some .empty := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      refine ⟨⟨[.empty], rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hget, hexp0]; rfl
      · rw [expandRule_eq_of_getElem? hwf' hget, hexp0]; rfl
      · rw [ruleDepth_eq_of_getElem? hwf' hget]; dsimp only [ruleDepthStep]; omega
      · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
    | single s =>
      rw [hr] at hexp0 hdep0; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      cases hc : yCut.cmp (s.dx.scale s.logSlope) with
      | lt =>
        dsimp only
        let s1 : Seg := ⟨yCut.scale (-s.logSlope), s.logSlope⟩
        let s2 : Seg := ⟨((s.dx.scale s.logSlope).sub yCut).scale (-s.logSlope), s.logSlope⟩
        have hwf' : SegRulesWF (cur ++ [.single s1, .single s2]) :=
          segRulesWF_append_extra hwfc (fun j hj => by
            have : j = 0 ∨ j = 1 := by simp at hj; omega
            rcases this with rfl | rfl <;> trivial)
        have hg0 : (cur ++ [.single s1, .single s2])[cur.length]? = some (.single s1) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        have hg1 : (cur ++ [.single s1, .single s2])[cur.length + 1]? = some (.single s2) := by
          rw [List.getElem?_append_right (by omega)]; simp
        refine ⟨⟨[.single s1, .single s2], rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
        · rw [expandRule_eq_of_getElem? hwf' hg0, hexp0]; simp [splitSegsByY, hc, s1]
        · rw [expandRule_eq_of_getElem? hwf' hg1, hexp0]; simp [splitSegsByY, hc, s2]
        · rw [ruleDepth_eq_of_getElem? hwf' hg0]; dsimp only [ruleDepthStep]; omega
        · exact foldl_max_append_bound cur _ (fun r h => by simp at h; rcases h with rfl | rfl <;> exact h1_le_cur)
      | eq | gt =>
        dsimp only
        have hwf' : SegRulesWF (cur ++ [.empty]) :=
          segRulesWF_append_extra hwfc (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
        have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨⟨[.empty], rfl⟩, hwf', by simp; omega, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
        · rw [expandRule_append_prefix hwfc [.empty] idx hi_cur, hexp_cur_orig idx hi, hexp0]
          simp [splitSegsByY, hc]
        · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0]; simp [splitSegsByY, hc]
        · rw [ruleDepth_append_prefix hwfc [.empty] idx hi_cur, hdep_cur_orig idx hi, hdep0]; omega
        · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
    | geomRun dx0 a s0 b len =>
      rw [hr] at hexp0 hdep0; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      have hlen_le : len ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
        have := hrep_orig idx hi; rw [hr] at this; exact this
      by_cases hlen0 : len = 0
      · subst hlen0; simp only [↓reduceIte]
        have hwf' : SegRulesWF (cur ++ [.empty]) :=
          segRulesWF_append_extra hwfc (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
        have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨⟨[.empty], rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
        · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0]; rfl
        · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0]; rfl
        · rw [ruleDepth_eq_of_getElem? hwf' hgn]; dsimp only [ruleDepthStep]; omega
        · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
      · simp only [hlen0, ↓reduceIte]
        rw [dyadGeomSum_eq_spec]
        obtain ⟨hTot, hTot_eq⟩ := geomSumSpec_some_of_pos (dx0.scale s0) (a + b) (n := len) (by omega)
        rw [hTot_eq]; dsimp only
        have hh_run : segsOptHeight (expandGeomRunAux dx0 a s0 b 0 len) = some hTot := by
          rw [expandGeomRunAux_eq_affineRepeat, segsOptHeight_expandAffineRepeatAux]
          simp only [segsOptHeight, optAddPos, Int.natCast_zero, Int.zero_mul, hTot_eq, optScalePos, DyadPos.scale_zero]
        cases hc : yCut.cmp hTot with
        | eq | gt =>
          dsimp only
          have hwf' : SegRulesWF (cur ++ [.empty]) :=
            segRulesWF_append_extra hwfc (fun j hj => by
              have : j = 0 := by simp at hj; omega
              subst this; trivial)
          have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          have hge := (segsOptHeight_splitSegsByY (expandGeomRunAux dx0 a s0 b 0 len) yCut hTot hh_run).2.2 (by rw [hc]; intro c; cases c)
          refine ⟨⟨[.empty], rfl⟩, hwf', by simp; omega, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
          · rw [expandRule_append_prefix hwfc [.empty] idx hi_cur, hexp_cur_orig idx hi, hexp0, hge]
          · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0, hge]
          · rw [ruleDepth_append_prefix hwfc [.empty] idx hi_cur, hdep_cur_orig idx hi, hdep0]; omega
          · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
        | lt =>
          dsimp only
          have hsp_ar := splitSegsByY_expandAffineRepeatAux [⟨dx0, s0⟩] a b len (dx0.scale s0) hTot yCut
            rfl (by omega) hTot_eq hc
          generalize hgr : findGeomCopy (dx0.scale s0) (dx0.scale s0) (a + b) 0 len yCut none = gr at hsp_ar ⊢
          rcases gr with ⟨k, yRem, yAcc'⟩
          dsimp only at hsp_ar ⊢
          have hk_lt : k < len := hsp_ar.1
          have hyRem_le : yRem.cmp ((dx0.scale s0).scale ((k : Int) * (a + b))) ≠ .gt := hsp_ar.2.1
          have hsp_eq := hsp_ar.2.2
          rw [← expandGeomRunAux_eq_affineRepeat] at hsp_eq
          have hsh_sp := splitSegsByY_shiftSegs ((k : Int) * a) ((k : Int) * b) [⟨dx0, s0⟩] yRem
          rw [← Int.mul_add] at hsh_sp
          have hsuf_eq : shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b)
              (expandAffineRepeatAux [⟨dx0, s0⟩] a b 0 (len - k - 1)) =
              expandGeomRunAux (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b 0 (len - k - 1) := by
            rw [shiftSegs_expandAffineRepeatAux_offset, ← expandGeomRunAux_eq_affineRepeat, expandGeomRunAux_offset]
          have hsk_h : (dx0.scale ((k : Int) * a)).scale (s0 + (k : Int) * b) = (dx0.scale s0).scale ((k : Int) * (a + b)) := by
            rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1
            rw [Int.mul_add]; omega
          cases hcy : yRem.cmp ((dx0.scale s0).scale ((k : Int) * (a + b))) with
          | lt =>
            dsimp only
            let pref := SegRule.geomRun dx0 a s0 b k
            let s1 : Seg := ⟨yRem.scale (-(s0 + (k : Int) * b)), s0 + (k : Int) * b⟩
            let s2 : Seg := ⟨(((dx0.scale s0).scale ((k : Int) * (a + b))).sub yRem).scale (-(s0 + (k : Int) * b)), s0 + (k : Int) * b⟩
            let suf := SegRule.geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1)
            let ex : List SegRule := [pref, .single s1, .cat cur.length (cur.length + 1), .single s2, suf, .cat (cur.length + 3) (cur.length + 4)]
            have hwf' : SegRulesWF (cur ++ ex) :=
              segRulesWF_append_extra hwfc (fun j hj => by
                have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by simp [ex] at hj; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex, pref, suf, SegRule.wf])
            have hg0 : (cur ++ ex)[cur.length]? = some pref := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex]
            have hg1 : (cur ++ ex)[cur.length + 1]? = some (.single s1) := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hg2 : (cur ++ ex)[cur.length + 2]? = some (.cat cur.length (cur.length + 1)) := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hg3 : (cur ++ ex)[cur.length + 3]? = some (.single s2) := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hg4 : (cur ++ ex)[cur.length + 4]? = some suf := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hg5 : (cur ++ ex)[cur.length + 5]? = some (.cat (cur.length + 3) (cur.length + 4)) := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hsp1_eq : (shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY [⟨dx0, s0⟩] (yRem.scale (-((k : Int) * (a + b))))).1,
                            shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY [⟨dx0, s0⟩] (yRem.scale (-((k : Int) * (a + b))))).2) =
                           ([s1], [s2]) := by
              rw [← hsh_sp]; unfold shiftSegs; simp only [List.map_cons, List.map_nil]
              unfold splitSegsByY; simp only [hsk_h, hcy]; rfl
            have hspL := congrArg Prod.fst hsp1_eq
            have hspR := congrArg Prod.snd hsp1_eq
            dsimp only at hspL hspR
            refine ⟨⟨ex, rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
            · rw [expandRule_eq_of_getElem? hwf' hg2]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' hg0, expandRule_eq_of_getElem? hwf' hg1, hexp0, hsp_eq]; dsimp only
              rw [hspL, ← expandGeomRunAux_eq_affineRepeat]
            · rw [expandRule_eq_of_getElem? hwf' hg5]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' hg3, expandRule_eq_of_getElem? hwf' hg4, hexp0, hsp_eq]; dsimp only
              rw [hspR, hsuf_eq]
            · rw [ruleDepth_eq_of_getElem? hwf' hg2]; dsimp only [ruleDepthStep]
              rw [ruleDepth_eq_of_getElem? hwf' hg0, ruleDepth_eq_of_getElem? hwf' hg1, hdep0]; dsimp only [ruleDepthStep, pref]; omega
            · exact foldl_max_append_bound cur ex (fun r h => by
                have hle : r.repsOf ≤ max 1 len := by
                  simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp only [pref, suf, SegRule.repsOf] <;> omega
                omega)
          | gt => exact absurd hcy hyRem_le
          | eq =>
            dsimp only
            let pref1 := SegRule.geomRun dx0 a s0 b (k + 1)
            let suf := SegRule.geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1)
            let ex : List SegRule := [pref1, suf]
            have hwf' : SegRulesWF (cur ++ ex) :=
              segRulesWF_append_extra hwfc (fun j hj => by
                have : j = 0 ∨ j = 1 := by simp [ex] at hj; omega
                rcases this with rfl | rfl <;> trivial)
            have hg0 : (cur ++ ex)[cur.length]? = some pref1 := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex]
            have hg1 : (cur ++ ex)[cur.length + 1]? = some suf := by rw [List.getElem?_append_right (by omega)]; simp [ex]
            have hsp1_eq : (shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY [⟨dx0, s0⟩] (yRem.scale (-((k : Int) * (a + b))))).1,
                            shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByY [⟨dx0, s0⟩] (yRem.scale (-((k : Int) * (a + b))))).2) =
                           ([⟨dx0.scale ((k : Int) * a), s0 + (k : Int) * b⟩], []) := by
              rw [← hsh_sp]; unfold shiftSegs; simp only [List.map_cons, List.map_nil]
              unfold splitSegsByY; simp only [hsk_h, hcy]
            have hspL := congrArg Prod.fst hsp1_eq
            have hspR := congrArg Prod.snd hsp1_eq
            dsimp only at hspL hspR
            refine ⟨⟨ex, rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
            · rw [expandRule_eq_of_getElem? hwf' hg0, hexp0, hsp_eq]; dsimp only [pref1]
              rw [hspL, expandGeomRunAux_eq_affineRepeat, expandAffineRepeatAux_split]
              congr 1; simp [expandAffineRepeatAux, shiftSegs]
            · rw [expandRule_eq_of_getElem? hwf' hg1, hexp0, hsp_eq]; dsimp only
              rw [hspR, List.nil_append, hsuf_eq]
            · rw [ruleDepth_eq_of_getElem? hwf' hg0, hdep0]; dsimp only [ruleDepthStep, pref1]; omega
            · exact foldl_max_append_bound cur ex (fun r h => by
                have hle : r.repsOf ≤ max 1 len := by
                  simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl <;> simp only [pref1, suf, SegRule.repsOf] <;> omega
                omega)
    | shift c da db =>
      rw [hr] at hrwf hexp0 hdep0; dsimp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      have hrec := ih cur c (yCut.scale (-(da + db))) ⟨ex0, hcur_eq⟩ hwfc (by omega) (by omega)
      generalize hres : splitRuleByYAux origRules (buildSpans origRules) fuel cur c (yCut.scale (-(da + db))) = res at hrec ⊢
      rcases res with ⟨cur1, cL, cR⟩
      rcases hrec with ⟨⟨ex1, hcur1_eq⟩, hwf1, hcL_lt, hcR_lt, hexpL, hexpR, hlen1, hdepL, hmax1⟩
      dsimp only at hcur1_eq hwf1 hcL_lt hcR_lt hexpL hexpR hlen1 hdepL hmax1 ⊢
      let ex2 : List SegRule := [.shift cL da db, .shift cR da db]
      have hwf' : SegRulesWF (cur1 ++ ex2) :=
        segRulesWF_append_extra hwf1 (fun j hj => by
          have : j = 0 ∨ j = 1 := by simp [ex2] at hj; omega
          rcases this with rfl | rfl <;> simp [ex2, SegRule.wf] <;> omega)
      have hg0 : (cur1 ++ ex2)[cur1.length]? = some (.shift cL da db) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex2]
      have hg1 : (cur1 ++ ex2)[cur1.length + 1]? = some (.shift cR da db) := by rw [List.getElem?_append_right (by omega)]; simp [ex2]
      refine ⟨⟨ex1 ++ ex2, by rw [hcur1_eq, List.append_assoc]⟩, hwf', by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
        rw [expandRule_append_prefix hwf1 ex2 cL hcL_lt, hexpL, hexp0, splitSegsByY_shiftSegs]
      · rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
        rw [expandRule_append_prefix hwf1 ex2 cR hcR_lt, hexpR, hexp0, splitSegsByY_shiftSegs]
      · simp only [ex2, List.length_append, List.length_cons, List.length_nil] at *; omega
      · rw [ruleDepth_eq_of_getElem? hwf' hg0]; dsimp only [ruleDepthStep]
        rw [ruleDepth_append_prefix hwf1 ex2 cL hcL_lt]; omega
      · have h1_le1 : 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur1 1
        exact Nat.le_trans (foldl_max_append_bound cur1 ex2 (fun r h => by
          simp only [ex2, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> exact h1_le1)) hmax1
    | affineRepeat c a b reps =>
      rw [hr] at hrwf hexp0 hdep0; dsimp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      have hreps_le : reps ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
        have := hrep_orig idx hi; rw [hr] at this; exact this
      by_cases hreps0 : reps = 0
      · subst hreps0; simp only [↓reduceIte]
        have hwf' : SegRulesWF (cur ++ [.empty]) :=
          segRulesWF_append_extra hwfc (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
        have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨⟨[.empty], rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
        · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0]; rfl
        · rw [expandRule_eq_of_getElem? hwf' hgn, hexp0]; rfl
        · rw [ruleDepth_eq_of_getElem? hwf' hgn]; dsimp only [ruleDepthStep]; omega
        · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
      · simp only [hreps0, ↓reduceIte]
        rw [hsp.2 c (by omega), hsp.2 idx hi]
        cases hhc : segsOptHeight (expandRule origRules c) with
        | none =>
          have hnil := (segsOptHeight_none_iff _).mp hhc
          have hexp_nil : expandRule origRules idx = [] := by
            rw [hexp0, hnil]
            have : ∀ j n, expandAffineRepeatAux [] a b j n = [] := by
              intro j n; induction n generalizing j with | zero => rfl | succ n ihn => simp [expandAffineRepeatAux, shiftSegs, ihn]
            exact this 0 reps
          dsimp only
          have hwf' : SegRulesWF (cur ++ [.empty]) :=
            segRulesWF_append_extra hwfc (fun j hj => by
              have : j = 0 := by simp at hj; omega
              subst this; trivial)
          have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨⟨[.empty], rfl⟩, hwf', by simp, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
          · rw [expandRule_eq_of_getElem? hwf' hgn, hexp_nil]; rfl
          · rw [expandRule_eq_of_getElem? hwf' hgn, hexp_nil]; rfl
          · rw [ruleDepth_eq_of_getElem? hwf' hgn]; dsimp only [ruleDepthStep]; omega
          · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
        | some hc =>
          obtain ⟨hTot, hTot_eq⟩ := geomSumSpec_some_of_pos hc (a + b) (n := reps) (by omega)
          have hh_idx : segsOptHeight (expandRule origRules idx) = some hTot := by
            rw [hexp0, segsOptHeight_expandAffineRepeatAux, hhc]
            simp only [Int.natCast_zero, Int.zero_mul, hTot_eq, optScalePos, DyadPos.scale_zero]
          rw [hh_idx]; dsimp only
          cases hcy : yCut.cmp hTot with
          | eq | gt =>
            dsimp only
            have hwf' : SegRulesWF (cur ++ [.empty]) :=
              segRulesWF_append_extra hwfc (fun j hj => by
                have : j = 0 := by simp at hj; omega
                subst this; trivial)
            have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp
            have hge := (segsOptHeight_splitSegsByY _ yCut hTot hh_idx).2.2 (by rw [hcy]; intro c; cases c)
            refine ⟨⟨[.empty], rfl⟩, hwf', by simp; omega, by simp, ?_, ?_, by simp; omega, ?_, ?_⟩
            · rw [expandRule_append_prefix hwfc [.empty] idx hi_cur, hexp_cur_orig idx hi, hge]
            · rw [expandRule_eq_of_getElem? hwf' hgn, hge]
            · rw [ruleDepth_append_prefix hwfc [.empty] idx hi_cur, hdep_cur_orig idx hi, hdep0]; omega
            · exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact h1_le_cur)
          | lt =>
            dsimp only
            have hsp_ar := splitSegsByY_expandAffineRepeatAux (expandRule origRules c) a b reps hc hTot yCut
              hhc (by omega) hTot_eq hcy
            generalize hgr : findGeomCopy hc hc (a + b) 0 reps yCut none = gr at hsp_ar ⊢
            rcases gr with ⟨k, yRem, yAcc'⟩
            dsimp only at hsp_ar ⊢
            have hk_lt : k < reps := hsp_ar.1
            have hsp_eq := hsp_ar.2.2
            have hrec := ih cur c (yRem.scale (-((k : Int) * (a + b)))) ⟨ex0, hcur_eq⟩ hwfc (by omega) (by omega)
            generalize hres : splitRuleByYAux origRules (buildSpans origRules) fuel cur c (yRem.scale (-((k : Int) * (a + b)))) = res at hrec ⊢
            rcases res with ⟨cur1, cL, cR⟩
            rcases hrec with ⟨⟨ex1, hcur1_eq⟩, hwf1, hcL_lt, hcR_lt, hexpL, hexpR, hlen1, hdepL, hmax1⟩
            dsimp only at hcur1_eq hwf1 hcL_lt hcR_lt hexpL hexpR hlen1 hdepL hmax1 ⊢
            have hc_lt1 : c < cur1.length := by rw [hcur1_eq, hcur_eq]; simp; omega
            let n := cur1.length
            let ex2 : List SegRule := [
              .affineRepeat c a b k,
              .shift cL ((k : Int) * a) ((k : Int) * b),
              .cat n (n + 1),
              .shift cR ((k : Int) * a) ((k : Int) * b),
              .affineRepeat c a b (reps - k - 1),
              .shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b),
              .cat (n + 3) (n + 5)
            ]
            have hwf' : SegRulesWF (cur1 ++ ex2) :=
              segRulesWF_append_extra hwf1 (fun j hj => by
                have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by simp [ex2] at hj; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex2, n, SegRule.wf] <;> omega)
            have hg0 : (cur1 ++ ex2)[n]? = some (.affineRepeat c a b k) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [ex2, n]
            have hg1 : (cur1 ++ ex2)[n + 1]? = some (.shift cL ((k : Int) * a) ((k : Int) * b)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hg2 : (cur1 ++ ex2)[n + 2]? = some (.cat n (n + 1)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hg3 : (cur1 ++ ex2)[n + 3]? = some (.shift cR ((k : Int) * a) ((k : Int) * b)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hg4 : (cur1 ++ ex2)[n + 4]? = some (.affineRepeat c a b (reps - k - 1)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hg5 : (cur1 ++ ex2)[n + 5]? = some (.shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hg6 : (cur1 ++ ex2)[n + 6]? = some (.cat (n + 3) (n + 5)) := by rw [List.getElem?_append_right (by omega)]; simp [ex2, n]
            have hexp_c1 : expandRule (cur1 ++ ex2) c = expandRule origRules c := by
              rw [expandRule_append_prefix hwf1 ex2 c hc_lt1, hcur1_eq, expandRule_append_prefix hwfc ex1 c (by omega), hexp_cur_orig c (by omega)]
            have hdep_c1 : ruleDepth (cur1 ++ ex2) c = ruleDepth origRules c := by
              rw [ruleDepth_append_prefix hwf1 ex2 c hc_lt1, hcur1_eq, ruleDepth_append_prefix hwfc ex1 c (by omega), hdep_cur_orig c (by omega)]
            have hreps_le1 : reps ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
              have hmem : origRules[idx]'hi ∈ cur1 := by
                rw [hcur1_eq, hcur_eq, List.append_assoc]; exact List.mem_append_left _ (List.getElem_mem hi)
              have := foldl_max_mem cur1 1 _ hmem; rw [hr] at this; exact this
            have h1_le1 : 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur1 1
            refine ⟨⟨ex1 ++ ex2, by rw [← List.append_assoc, ← hcur1_eq]⟩, hwf', by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
            · rw [expandRule_eq_of_getElem? hwf' hg2]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' hg0, expandRule_eq_of_getElem? hwf' hg1]; dsimp only
              rw [hexp_c1, expandRule_append_prefix hwf1 ex2 cL hcL_lt, hexpL, hexp0, hsp_eq]
            · rw [expandRule_eq_of_getElem? hwf' hg6]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' hg3, expandRule_eq_of_getElem? hwf' hg5]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' hg4]; dsimp only
              rw [hexp_c1, expandRule_append_prefix hwf1 ex2 cR hcR_lt, hexpR, hexp0, hsp_eq]
            · simp only [ex2, List.length_append, List.length_cons, List.length_nil] at *; omega
            · rw [ruleDepth_eq_of_getElem? hwf' hg2]; dsimp only [ruleDepthStep]
              rw [ruleDepth_eq_of_getElem? hwf' hg0, ruleDepth_eq_of_getElem? hwf' hg1]; dsimp only [ruleDepthStep]
              rw [hdep_c1, ruleDepth_append_prefix hwf1 ex2 cL hcL_lt]; omega
            · exact Nat.le_trans (foldl_max_append_bound cur1 ex2 (fun r h => by
                have hle : r.repsOf ≤ max 1 reps := by
                  simp only [ex2, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp only [SegRule.repsOf] <;> omega
                omega)) hmax1
    | cat l r =>
      rw [hr] at hrwf hexp0 hdep0; dsimp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep] at hdep0; dsimp only at hexp0 ⊢
      rw [hsp.2 l (by omega)]
      have hsp_app := splitSegsByY_append (expandRule origRules l) (expandRule origRules r) yCut
      cases hhl : segsOptHeight (expandRule origRules l) with
      | none =>
        rw [hhl] at hsp_app; dsimp only at hsp_app ⊢
        have hrec := ih cur r yCut ⟨ex0, hcur_eq⟩ hwfc (by omega) (by omega)
        rcases hrec with ⟨hex', hwf', hL, hR, hexpL, hexpR, hlen, hdepL, hmax⟩
        refine ⟨hex', hwf', hL, hR, ?_, ?_, by omega, by omega, hmax⟩
        · rw [hexpL, hexp0, hsp_app]
        · rw [hexpR, hexp0, hsp_app]
      | some hl =>
        rw [hhl] at hsp_app; dsimp only at hsp_app ⊢
        cases hcy : yCut.cmp hl with
        | lt =>
          rw [hcy] at hsp_app; dsimp only at hsp_app ⊢
          have hrec := ih cur l yCut ⟨ex0, hcur_eq⟩ hwfc (by omega) (by omega)
          generalize hres : splitRuleByYAux origRules (buildSpans origRules) fuel cur l yCut = res at hrec ⊢
          rcases res with ⟨cur1, lL, lR⟩
          rcases hrec with ⟨⟨ex1, hcur1_eq⟩, hwf1, hlL_lt, hlR_lt, hexpL, hexpR, hlen1, hdepL, hmax1⟩
          dsimp only at hcur1_eq hwf1 hlL_lt hlR_lt hexpL hexpR hlen1 hdepL hmax1 ⊢
          have hr_lt1 : r < cur1.length := by rw [hcur1_eq, hcur_eq]; simp; omega
          have hwf' : SegRulesWF (cur1 ++ [.cat lR r]) :=
            segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp at hj; omega
              subst this; simp [SegRule.wf]; omega)
          have hgn : (cur1 ++ [.cat lR r])[cur1.length]? = some (.cat lR r) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          have hexp_r1 : expandRule (cur1 ++ [.cat lR r]) r = expandRule origRules r := by
            rw [expandRule_append_prefix hwf1 _ r hr_lt1, hcur1_eq, expandRule_append_prefix hwfc ex1 r (by omega), hexp_cur_orig r (by omega)]
          have h1_le1 : 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur1 1
          refine ⟨⟨ex1 ++ [.cat lR r], by rw [hcur1_eq, List.append_assoc]⟩, hwf', by simp; omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · rw [expandRule_append_prefix hwf1 _ lL hlL_lt, hexpL, hexp0, hsp_app]
          · rw [expandRule_eq_of_getElem? hwf' hgn]; dsimp only
            rw [expandRule_append_prefix hwf1 _ lR hlR_lt, hexpR, hexp_r1, hexp0, hsp_app]
          · simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
          · rw [ruleDepth_append_prefix hwf1 _ lL hlL_lt]; omega
          · exact Nat.le_trans (foldl_max_append_bound cur1 [.cat lR r] (fun r h => by simp at h; subst h; exact h1_le1)) hmax1
        | eq =>
          rw [hcy] at hsp_app; dsimp only at hsp_app ⊢
          refine ⟨⟨[], by simp⟩, hwfc, by omega, by omega, ?_, ?_, by omega, ?_, Nat.le_refl _⟩
          · rw [hexp_cur_orig l (by omega), hexp0, hsp_app]
          · rw [hexp_cur_orig r (by omega), hexp0, hsp_app]
          · rw [hdep_cur_orig l (by omega)]; omega
        | gt =>
          rw [hcy] at hsp_app; dsimp only at hsp_app ⊢
          have hrec := ih cur r (yCut.sub hl) ⟨ex0, hcur_eq⟩ hwfc (by omega) (by omega)
          generalize hres : splitRuleByYAux origRules (buildSpans origRules) fuel cur r (yCut.sub hl) = res at hrec ⊢
          rcases res with ⟨cur1, rL, rR⟩
          rcases hrec with ⟨⟨ex1, hcur1_eq⟩, hwf1, hrL_lt, hrR_lt, hexpL, hexpR, hlen1, hdepL, hmax1⟩
          dsimp only at hcur1_eq hwf1 hrL_lt hrR_lt hexpL hexpR hlen1 hdepL hmax1 ⊢
          have hl_lt1 : l < cur1.length := by rw [hcur1_eq, hcur_eq]; simp; omega
          have hwf' : SegRulesWF (cur1 ++ [.cat l rL]) :=
            segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp at hj; omega
              subst this; simp [SegRule.wf]; omega)
          have hgn : (cur1 ++ [.cat l rL])[cur1.length]? = some (.cat l rL) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          have hexp_l1 : expandRule (cur1 ++ [.cat l rL]) l = expandRule origRules l := by
            rw [expandRule_append_prefix hwf1 _ l hl_lt1, hcur1_eq, expandRule_append_prefix hwfc ex1 l (by omega), hexp_cur_orig l (by omega)]
          have hdep_l1 : ruleDepth (cur1 ++ [.cat l rL]) l = ruleDepth origRules l := by
            rw [ruleDepth_append_prefix hwf1 _ l hl_lt1, hcur1_eq, ruleDepth_append_prefix hwfc ex1 l (by omega), hdep_cur_orig l (by omega)]
          have h1_le1 : 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur1 1
          refine ⟨⟨ex1 ++ [.cat l rL], by rw [hcur1_eq, List.append_assoc]⟩, hwf', by simp, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · rw [expandRule_eq_of_getElem? hwf' hgn]; dsimp only
            rw [hexp_l1, expandRule_append_prefix hwf1 _ rL hrL_lt, hexpL, hexp0, hsp_app]
          · rw [expandRule_append_prefix hwf1 _ rR hrR_lt, hexpR, hexp0, hsp_app]
          · simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
          · rw [ruleDepth_eq_of_getElem? hwf' hgn]; dsimp only [ruleDepthStep]
            rw [hdep_l1, ruleDepth_append_prefix hwf1 _ rL hrL_lt]; omega
          · exact Nat.le_trans (foldl_max_append_bound cur1 [.cat l rL] (fun r h => by simp at h; subst h; exact h1_le1)) hmax1

theorem splitRuleByY_spec (rules : List SegRule) (hwf : SegRulesWF rules) (idx : Nat) (hi : idx < rules.length) (yCut : DyadPos) :
    let res := splitRuleByY rules idx yCut
    (∃ ex, res.1 = rules ++ ex) ∧
    SegRulesWF res.1 ∧
    res.2.1 < res.1.length ∧
    res.2.2 < res.1.length ∧
    expandRule res.1 res.2.1 = (splitSegsByY (expandRule rules idx) yCut).1 ∧
    expandRule res.1 res.2.2 = (splitSegsByY (expandRule rules idx) yCut).2 ∧
    res.1.length ≤ rules.length + 7 * (ruleDepth rules idx + 1) ∧
    ruleDepth res.1 res.2.1 ≤ 2 * ruleDepth rules idx + 1 ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ rules.foldl (fun acc r => max acc r.repsOf) 1 :=
  splitRuleByYAux_spec rules hwf (idx + 1) rules idx yCut ⟨[], by simp⟩ hwf hi (by omega)

/-- Append a literal segment list `l` into a `SegSLP` rule table in `≤ 2 * l.length + 1` rules. -/
def appendSegList (cur : List SegRule) : List Seg → List SegRule × Nat
  | [] => (cur ++ [.empty], cur.length)
  | [s] => (cur ++ [.single s], cur.length)
  | s :: t :: rest =>
    let res := appendSegList cur (t :: rest)
    let n := res.1.length
    (res.1 ++ [.single s, .cat n res.2], n + 1)

theorem appendSegList_spec (l : List Seg) :
    ∀ (cur : List SegRule), SegRulesWF cur →
      let res := appendSegList cur l
      (∃ ex, res.1 = cur ++ ex) ∧
      SegRulesWF res.1 ∧
      res.2 < res.1.length ∧
      expandRule res.1 res.2 = l ∧
      res.1.length ≤ cur.length + 2 * l.length + 1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
  induction l with
  | nil =>
    intro cur hwfc
    have hwf' : SegRulesWF (cur ++ [.empty]) :=
      segRulesWF_append_extra hwfc (fun j hj => by
        have h0 : j = 0 := by simp at hj; exact hj
        subst h0; trivial)
    have hgn : (cur ++ [.empty])[cur.length]? = some .empty := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    refine ⟨⟨[.empty], rfl⟩, hwf', by simp [appendSegList], expandRule_eq_of_getElem? hwf' hgn, by simp [appendSegList], ?_⟩
    exact foldl_max_append_bound cur [.empty] (fun r h => by simp at h; subst h; exact foldl_max_ge cur 1)
  | cons s rest ih =>
    cases rest with
    | nil =>
      intro cur hwfc
      have hwf' : SegRulesWF (cur ++ [.single s]) :=
        segRulesWF_append_extra hwfc (fun j hj => by
          have h0 : j = 0 := by simp at hj; exact hj
          subst h0; trivial)
      have hgn : (cur ++ [.single s])[cur.length]? = some (.single s) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      refine ⟨⟨[.single s], rfl⟩, hwf', by simp [appendSegList], expandRule_eq_of_getElem? hwf' hgn, by simp [appendSegList], ?_⟩
      exact foldl_max_append_bound cur [.single s] (fun r h => by simp at h; subst h; exact foldl_max_ge cur 1)
    | cons t rs =>
      intro cur hwfc
      have hrec := ih cur hwfc
      unfold appendSegList; dsimp only at hrec ⊢
      generalize hres : appendSegList cur (t :: rs) = res at hrec ⊢
      rcases res with ⟨cur1, rIdx⟩
      rcases hrec with ⟨⟨ex1, hcur1_eq⟩, hwf1, hr_lt, hexp1, hlen1, hmax1⟩
      dsimp only at hcur1_eq hwf1 hr_lt hexp1 hlen1 hmax1 ⊢
      have hwf' : SegRulesWF (cur1 ++ [.single s, .cat cur1.length rIdx]) :=
        segRulesWF_append_extra hwf1 (fun j hj => by
          have : j = 0 ∨ j = 1 := by simp at hj; omega
          rcases this with rfl | rfl <;> simp [SegRule.wf] <;> omega)
      have hg0 : (cur1 ++ [.single s, .cat cur1.length rIdx])[cur1.length]? = some (.single s) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hg1 : (cur1 ++ [.single s, .cat cur1.length rIdx])[cur1.length + 1]? = some (.cat cur1.length rIdx) := by
        rw [List.getElem?_append_right (by omega)]; simp
      have h1_le1 : 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur1 1
      refine ⟨⟨ex1 ++ [.single s, .cat cur1.length rIdx], by rw [hcur1_eq, List.append_assoc]⟩,
              hwf', by simp, ?_, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
        rw [expandRule_eq_of_getElem? hwf' hg0, expandRule_append_prefix hwf1 _ rIdx hr_lt, hexp1]; rfl
      · simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
      · exact Nat.le_trans (foldl_max_append_bound cur1 _ (fun r h => by
          simp at h; rcases h with rfl | rfl <;> exact h1_le1)) hmax1

/-- Exact count of breakpoints of `hs` falling strictly inside `(0, rem)`! -/
def countBreaksBefore : List Seg → DyadPos → Nat
  | [], _ => 0
  | s :: rest, rem =>
    match s.dx.cmp rem with
    | .lt => 1 + countBreaksBefore rest (rem.sub s.dx)
    | _   => 0

/-- **`overlapBreaks G H`**: exact number of breakpoints of `H` strictly inside `G`'s active codomain `(0, H_G)`! -/
def overlapBreaks (G : SegSLP) (H : PAHomeo) : Nat :=
  match (buildSpans G.rules)[G.root]? with
  | some (_, some hG) => countBreaksBefore H.segs hG
  | _ => 0

def sliceStep (yLo : Option DyadPos) (cur1 : List SegRule) (prefHi : Nat) : List SegRule × Nat :=
  match yLo with
  | none => (cur1, prefHi)
  | some y0 =>
    let sp2 := splitRuleByY cur1 prefHi y0
    (sp2.1, sp2.2.2)

/-- Exact online `SegSLP` composition loop (`G ∘ H`) using at most 2 splits of original `G` per overlapping breakpoint! -/
def compOverlapLoop (gRoot : Nat) (yLo : Option DyadPos) (remIdx : Nat) (hRem : DyadPos)
    (cur : List SegRule) : List Seg → List SegRule × Nat
  | [] => (cur, remIdx)
  | h :: hrest =>
    match h.dx.cmp hRem with
    | .lt =>
      let yHi := optAddRight yLo h.dx
      let sp1 := splitRuleByY cur gRoot yHi
      let cur1 := sp1.1
      let prefHi := sp1.2.1
      let sufHi := sp1.2.2
      let sl := sliceStep yLo cur1 prefHi
      let cur2 := sl.1
      let sliceIdx := sl.2
      let shIdx := cur2.length
      let cur3 := cur2 ++ [.shift sliceIdx 0 h.logSlope]
      let tailRes := compOverlapLoop gRoot (some yHi) sufHi (hRem.sub h.dx) cur3 hrest
      let n := tailRes.1.length
      (tailRes.1 ++ [.cat shIdx tailRes.2], n)
    | .eq =>
      let shIdx := cur.length
      let cur1 := cur ++ [.shift remIdx 0 h.logSlope]
      let tRes := appendSegList cur1 hrest
      let n := tRes.1.length
      (tRes.1 ++ [.cat shIdx tRes.2], n)
    | .gt =>
      let shIdx := cur.length
      let cur1 := cur ++ [.shift remIdx 0 h.logSlope]
      let tRes := appendSegList cur1 (⟨h.dx.sub hRem, h.logSlope⟩ :: hrest)
      let n := tRes.1.length
      (tRes.1 ++ [.cat shIdx tRes.2], n)

theorem compOverlapLoop_spec (G : SegSLP) (hG : DyadPos)
    (hhG : segsOptHeight G.expand = some hG) :
    ∀ (hs : List Seg) (yLo : Option DyadPos) (remIdx : Nat) (hRem : DyadPos) (cur : List SegRule),
      (∃ ex, cur = G.rules ++ ex) →
      SegRulesWF cur →
      remIdx < cur.length →
      (match yLo with
       | none => expandRule cur remIdx = G.expand ∧ hRem = hG
       | some y0 => expandRule cur remIdx = (splitSegsByY G.expand y0).2 ∧ y0.add hRem = hG) →
      let res := compOverlapLoop G.root yLo remIdx hRem cur hs
      (∃ ex', res.1 = cur ++ ex') ∧
      SegRulesWF res.1 ∧
      res.2 < res.1.length ∧
      expandRule res.1 res.2 = compSegsWithList (expandRule cur remIdx) hs ∧
      res.1.length ≤ cur.length + 21 * (countBreaksBefore hs hRem) * (G.dagDepth + 2) + 2 * hs.length + 3 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
  intro hs; induction hs with
  | nil =>
    intro yLo remIdx hRem cur _ hwfc hrem_lt _
    unfold compOverlapLoop compSegsWithList countBreaksBefore
    exact ⟨⟨[], by simp⟩, hwfc, hrem_lt, rfl, by simp, Nat.le_refl _⟩
  | cons h hrest ih =>
    intro yLo remIdx hRem cur ⟨ex0, hcur_eq⟩ hwfc hrem_lt hinv
    have hrem_h : segsOptHeight (expandRule cur remIdx) = some hRem := by
      cases yLo with
      | none => rw [hinv.1, hinv.2]; exact hhG
      | some y0 =>
        rw [hinv.1]
        have hlt_y0 : y0.cmp hG = .lt := by rw [← hinv.2]; exact DyadPos.cmp_lt_add_right y0 hRem
        have hsub_y0 : hG.sub y0 = hRem := by rw [← hinv.2]; exact DyadPos.add_sub_left y0 hRem
        rw [(segsOptHeight_splitSegsByY G.expand y0 hG hhG).2.1 hlt_y0, hsub_y0]
    have hg_lt : G.root < cur.length := by rw [hcur_eq]; have := G.hroot; simp; omega
    have hg_exp : expandRule cur G.root = G.expand := by
      rw [hcur_eq]; exact expandRule_append_prefix G.wf ex0 G.root G.hroot
    have hg_dep : ruleDepth cur G.root = G.dagDepth := by
      rw [hcur_eq]; exact ruleDepth_append_prefix G.wf ex0 G.root G.hroot
    have h1_le_cur : 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur 1
    unfold compOverlapLoop compSegsWithList countBreaksBefore
    rw [hrem_h]; dsimp only
    cases hcmp : h.dx.cmp hRem with
    | eq =>
      dsimp only
      let cur1 := cur ++ [.shift remIdx 0 h.logSlope]
      have hwf1 : SegRulesWF cur1 :=
        segRulesWF_append_extra hwfc (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; exact hrem_lt)
      have hg_sh1 : cur1[cur.length]? = some (.shift remIdx 0 h.logSlope) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have ht := appendSegList_spec hrest cur1 hwf1
      generalize htres : appendSegList cur1 hrest = tRes at ht ⊢
      rcases tRes with ⟨cur2, tIdx⟩
      rcases ht with ⟨⟨ex2, hcur2_eq⟩, hwf2, ht_lt, ht_exp, ht_len, ht_max⟩
      dsimp only at hcur2_eq hwf2 ht_lt ht_exp ht_len ht_max ⊢
      have hsh_lt2 : cur.length < cur2.length := by rw [hcur2_eq]; simp [cur1]
      have hwf' : SegRulesWF (cur2 ++ [.cat cur.length tIdx]) :=
        segRulesWF_append_extra hwf2 (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; omega)
      have hgn : (cur2 ++ [.cat cur.length tIdx])[cur2.length]? = some (.cat cur.length tIdx) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have h1_le2 : 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur2 1
      have hmax1 : cur1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur _ (fun r hr => by simp at hr; subst hr; exact h1_le_cur)
      refine ⟨⟨[.shift remIdx 0 h.logSlope] ++ ex2 ++ [.cat cur.length tIdx], by rw [hcur2_eq]; simp [cur1, List.append_assoc]⟩,
              hwf', by simp, ?_, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hgn]; dsimp only
        rw [expandRule_append_prefix hwf2 _ cur.length hsh_lt2,
            expandRule_append_prefix hwf2 _ tIdx ht_lt, ht_exp, hcur2_eq,
            expandRule_append_prefix hwf1 ex2 cur.length (by simp [cur1]),
            expandRule_eq_of_getElem? hwf1 hg_sh1]; dsimp only
        rw [expandRule_append_prefix hwfc _ remIdx hrem_lt]
      · simp only [cur1, List.length_append, List.length_cons, List.length_nil] at ht_len ⊢; omega
      · exact Nat.le_trans (foldl_max_append_bound cur2 _ (fun r hr => by simp at hr; subst hr; exact h1_le2))
          (Nat.le_trans ht_max hmax1)
    | gt =>
      dsimp only
      let cur1 := cur ++ [.shift remIdx 0 h.logSlope]
      have hwf1 : SegRulesWF cur1 :=
        segRulesWF_append_extra hwfc (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; exact hrem_lt)
      have hg_sh1 : cur1[cur.length]? = some (.shift remIdx 0 h.logSlope) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have ht := appendSegList_spec (⟨h.dx.sub hRem, h.logSlope⟩ :: hrest) cur1 hwf1
      generalize htres : appendSegList cur1 (⟨h.dx.sub hRem, h.logSlope⟩ :: hrest) = tRes at ht ⊢
      rcases tRes with ⟨cur2, tIdx⟩
      rcases ht with ⟨⟨ex2, hcur2_eq⟩, hwf2, ht_lt, ht_exp, ht_len, ht_max⟩
      dsimp only at hcur2_eq hwf2 ht_lt ht_exp ht_len ht_max ⊢
      have hsh_lt2 : cur.length < cur2.length := by rw [hcur2_eq]; simp [cur1]
      have hwf' : SegRulesWF (cur2 ++ [.cat cur.length tIdx]) :=
        segRulesWF_append_extra hwf2 (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; omega)
      have hgn : (cur2 ++ [.cat cur.length tIdx])[cur2.length]? = some (.cat cur.length tIdx) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have h1_le2 : 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur2 1
      have hmax1 : cur1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur _ (fun r hr => by simp at hr; subst hr; exact h1_le_cur)
      refine ⟨⟨[.shift remIdx 0 h.logSlope] ++ ex2 ++ [.cat cur.length tIdx], by rw [hcur2_eq]; simp [cur1, List.append_assoc]⟩,
              hwf', by simp, ?_, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hgn]; dsimp only
        rw [expandRule_append_prefix hwf2 _ cur.length hsh_lt2,
            expandRule_append_prefix hwf2 _ tIdx ht_lt, ht_exp, hcur2_eq,
            expandRule_append_prefix hwf1 ex2 cur.length (by simp [cur1]),
            expandRule_eq_of_getElem? hwf1 hg_sh1]; dsimp only
        rw [expandRule_append_prefix hwfc _ remIdx hrem_lt]
      · simp only [cur1, List.length_append, List.length_cons, List.length_nil] at ht_len ⊢; omega
      · exact Nat.le_trans (foldl_max_append_bound cur2 _ (fun r hr => by simp at hr; subst hr; exact h1_le2))
          (Nat.le_trans ht_max hmax1)
    | lt =>
      dsimp only
      let yHi := optAddRight yLo h.dx
      have hsp1 := splitRuleByY_spec cur hwfc G.root hg_lt yHi
      generalize hsp1_eq : splitRuleByY cur G.root yHi = sp1 at hsp1 ⊢
      rcases sp1 with ⟨cur1, prefHi, sufHi⟩
      rcases hsp1 with ⟨⟨ex1, hcur1_eq⟩, hwf1, hpref_lt, hsuf_lt, hexp_pref, hexp_suf, hlen1, hdep_pref, hmax1⟩
      dsimp only at hcur1_eq hwf1 hpref_lt hsuf_lt hexp_pref hexp_suf hlen1 hdep_pref hmax1 ⊢
      rw [hg_exp] at hexp_pref hexp_suf
      rw [hg_dep] at hlen1 hdep_pref
      -- Analyze `(cur2, sliceIdx)` across `yLo = none` vs `yLo = some y0`:
      have hslice : ∃ ex2 : List SegRule,
          (sliceStep yLo cur1 prefHi).1 = cur1 ++ ex2 ∧
          SegRulesWF (sliceStep yLo cur1 prefHi).1 ∧
          (sliceStep yLo cur1 prefHi).2 < (sliceStep yLo cur1 prefHi).1.length ∧
          expandRule (sliceStep yLo cur1 prefHi).1 (sliceStep yLo cur1 prefHi).2 = (splitSegsByY (expandRule cur remIdx) h.dx).1 ∧
          (sliceStep yLo cur1 prefHi).1.length ≤ cur1.length + 14 * (G.dagDepth + 1) ∧
          (sliceStep yLo cur1 prefHi).1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
        cases yLo with
        | none =>
          dsimp only [sliceStep, yHi, optAddRight] at hexp_pref ⊢
          exact ⟨[], by simp, hwf1, hpref_lt, by rw [hexp_pref, hinv.1], by omega, Nat.le_refl _⟩
        | some y0 =>
          dsimp only [sliceStep, yHi, optAddRight] at hexp_pref ⊢
          have hsp2 := splitRuleByY_spec cur1 hwf1 prefHi hpref_lt y0
          generalize hsp2_eq : splitRuleByY cur1 prefHi y0 = sp2 at hsp2 ⊢
          rcases sp2 with ⟨cur2, _, sl⟩
          rcases hsp2 with ⟨⟨ex2, hcur2_eq⟩, hwf2, _, hsl_lt, _, hexp_sl, hlen2, _, hmax2⟩
          dsimp only at hcur2_eq hwf2 hsl_lt hexp_sl hlen2 hmax2 ⊢
          refine ⟨ex2, hcur2_eq, hwf2, hsl_lt, ?_, by omega, hmax2⟩
          rw [hexp_sl, hexp_pref, hinv.1]
          exact (splitSegsByY_slice_eq G.expand y0 h.dx).1
      generalize hsl_eq : sliceStep yLo cur1 prefHi = slPair at hslice ⊢
      rcases slPair with ⟨cur2, sliceIdx⟩
      rcases hslice with ⟨ex2, hcur2_eq, hwf2, hsl_lt, hexp_sl, hlen2, hmax2⟩
      dsimp only at hcur2_eq hwf2 hsl_lt hexp_sl hlen2 hmax2 ⊢
      let cur3 := cur2 ++ [.shift sliceIdx 0 h.logSlope]
      have hwf3 : SegRulesWF cur3 :=
        segRulesWF_append_extra hwf2 (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; exact hsl_lt)
      have hg_sh3 : cur3[cur2.length]? = some (.shift sliceIdx 0 h.logSlope) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hcur3_ext : ∃ ex3, cur3 = G.rules ++ ex3 :=
        ⟨ex0 ++ ex1 ++ ex2 ++ [.shift sliceIdx 0 h.logSlope], by simp [cur3, hcur2_eq, hcur1_eq, hcur_eq, List.append_assoc]⟩
      have hsuf_lt3 : sufHi < cur3.length := by simp [cur3, hcur2_eq]; omega
      have hsuf_exp3 : expandRule cur3 sufHi = (splitSegsByY G.expand yHi).2 := by
        rw [expandRule_append_prefix hwf2 _ sufHi (by rw [hcur2_eq]; simp; omega),
            hcur2_eq, expandRule_append_prefix hwf1 ex2 sufHi hsuf_lt, hexp_suf]
      have hnext_inv : expandRule cur3 sufHi = (splitSegsByY G.expand yHi).2 ∧ yHi.add (hRem.sub h.dx) = hG := by
        refine ⟨hsuf_exp3, ?_⟩
        have hsub_add : h.dx.add (hRem.sub h.dx) = hRem := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcmp)
        cases yLo with
        | none => dsimp only [yHi, optAddRight]; rw [hsub_add, hinv.2]
        | some y0 => dsimp only [yHi, optAddRight]; rw [DyadPos.add_assoc, hsub_add, hinv.2]
      have hrec := ih (some yHi) sufHi (hRem.sub h.dx) cur3 hcur3_ext hwf3 hsuf_lt3 hnext_inv
      generalize htail_eq : compOverlapLoop G.root (some yHi) sufHi (hRem.sub h.dx) cur3 hrest = tailRes at hrec ⊢
      rcases tailRes with ⟨cur4, tailIdx⟩
      rcases hrec with ⟨⟨ex4, hcur4_eq⟩, hwf4, htail_lt, hexp_tail, hlen4, hmax4⟩
      dsimp only at hcur4_eq hwf4 htail_lt hexp_tail hlen4 hmax4 ⊢
      have hsh_lt4 : cur2.length < cur4.length := by rw [hcur4_eq]; simp [cur3]
      have hwf' : SegRulesWF (cur4 ++ [.cat cur2.length tailIdx]) :=
        segRulesWF_append_extra hwf4 (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; omega)
      have hgn : (cur4 ++ [.cat cur2.length tailIdx])[cur4.length]? = some (.cat cur2.length tailIdx) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hsuf_eq_sp2 : expandRule cur3 sufHi = (splitSegsByY (expandRule cur remIdx) h.dx).2 := by
        rw [hsuf_exp3]
        cases yLo with
        | none => dsimp only [yHi, optAddRight]; rw [hinv.1]
        | some y0 => dsimp only [yHi, optAddRight]; rw [hinv.1]; exact (splitSegsByY_slice_eq G.expand y0 h.dx).2.symm
      have h1_le2 : 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur2 1
      have h1_le4 : 1 ≤ cur4.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge cur4 1
      have hmax3 : cur3.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur2 _ (fun r hr => by simp at hr; subst hr; exact h1_le2)
      refine ⟨⟨ex1 ++ ex2 ++ [.shift sliceIdx 0 h.logSlope] ++ ex4 ++ [.cat cur2.length tailIdx],
               by simp [hcur4_eq, cur3, hcur2_eq, hcur1_eq, List.append_assoc]⟩,
              hwf', by simp, ?_, ?_, ?_⟩
      · rw [expandRule_eq_of_getElem? hwf' hgn]; dsimp only
        rw [expandRule_append_prefix hwf4 _ cur2.length hsh_lt4,
            expandRule_append_prefix hwf4 _ tailIdx htail_lt, hexp_tail, hsuf_eq_sp2, hcur4_eq,
            expandRule_append_prefix hwf3 ex4 cur2.length (by simp [cur3]),
            expandRule_eq_of_getElem? hwf3 hg_sh3]; dsimp only
        rw [expandRule_append_prefix hwf2 _ sliceIdx hsl_lt, hexp_sl]
      · simp only [cur3, List.length_append, List.length_cons, List.length_nil] at hlen4 ⊢
        have hmul : 21 * (1 + countBreaksBefore hrest (hRem.sub h.dx)) * (G.dagDepth + 2) =
                    21 * (G.dagDepth + 2) + 21 * countBreaksBefore hrest (hRem.sub h.dx) * (G.dagDepth + 2) := by
          rw [Nat.mul_add 21, Nat.add_mul, Nat.mul_one]
        omega
      · exact Nat.le_trans (foldl_max_append_bound cur4 _ (fun r hr => by simp at hr; subst hr; exact h1_le4))
          (Nat.le_trans hmax4 (Nat.le_trans hmax3 (Nat.le_trans hmax2 hmax1)))

/-- Raw constructive online `SegSLP` composition `(G ∘ H)` producing `(rules', root')`. -/
def compSegSLPRaw (G : SegSLP) (H : PAHomeo) : List SegRule × Nat :=
  match (buildSpans G.rules)[G.root]? with
  | some (_, some hG) => compOverlapLoop G.root none G.root hG G.rules H.segs
  | _ => appendSegList G.rules H.segs

theorem compSegSLPRaw_spec (G : SegSLP) (H : PAHomeo) :
    let res := compSegSLPRaw G H
    SegRulesWF res.1 ∧
    res.2 < res.1.length ∧
    expandRule res.1 res.2 = compSegsWithList G.expand H.segs ∧
    res.1.length ≤ G.size + 21 * (overlapBreaks G H) * (G.dagDepth + 2) + 2 * H.pieces + 1 ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ G.maxReps := by
  have hsp := buildSpans_sound G.rules G.wf
  unfold compSegSLPRaw overlapBreaks
  rw [hsp.2 G.root G.hroot]; dsimp only
  cases hhG : segsOptHeight (expandRule G.rules G.root) with
  | none =>
    dsimp only
    have hnil := (segsOptHeight_none_iff _).mp hhG
    have hres := appendSegList_spec H.segs G.rules G.wf
    rcases hres with ⟨_, hwf', hr_lt, hexp', hlen', hmax'⟩
    refine ⟨hwf', hr_lt, ?_, ?_, hmax'⟩
    · rw [hexp']; change H.segs = compSegsWithList (expandRule G.rules G.root) H.segs
      rw [hnil]; cases H.segs <;> rfl
    · unfold SegSLP.size PAHomeo.pieces at *; omega
  | some hG =>
    dsimp only
    have hres := compOverlapLoop_spec G hG hhG H.segs none G.root hG G.rules
      ⟨[], by simp⟩ G.wf G.hroot ⟨rfl, rfl⟩
    rcases hres with ⟨_, hwf', hr_lt, hexp', hlen', hmax'⟩
    refine ⟨hwf', hr_lt, hexp', ?_, hmax'⟩
    unfold SegSLP.size PAHomeo.pieces at *; omega

/-- **`compSegSLP G H`**: Constructive online hierarchical `SegSLP` composition for ANY `G : SegSLP` and `H : PAHomeo`! -/
def compSegSLP (G : SegSLP) (H : PAHomeo) : SegSLP :=
  let res := compSegSLPRaw G H
  let h := compSegSLPRaw_spec G H
  ⟨res.1, h.1, res.2, h.2.1⟩

/-- **`[机证]` PILLAR 1B HEADLINE — CONSTRUCTIVE ONLINE `compSegSLP` SOUNDNESS & EXACT BREAKPOINT-OVERLAP BOUND!**
    For EVERY `G : SegSLP` and EVERY `H : PAHomeo`, with `K = overlapBreaks G H` (the exact count of
    breakpoints of `H` falling strictly inside `G`'s active codomain `(0, H_G)`):
    1. `(compSegSLP G H).toPA = PAHomeo.comp G.toPA H` (exact semantic soundness!),
    2. `∀ x, evalSegSLP (compSegSLP G H) x = H.evalPt (G.toPA.evalPt x)` (exact `DetPolyRAM` evaluator soundness!),
    3. `(compSegSLP G H).size ≤ G.size + 21 * K * (G.dagDepth + 2) + 2 * H.pieces + 1` (linear in `K` AND linear in `G.dagDepth`, zero `K^2` or `2^K` blowup!),
    4. `(compSegSLP G H).maxReps ≤ G.maxReps` (repeat counts NEVER grow!),
    5. Zero-overlap (`K = 0`) & single-break (`K ≤ 1`) sharp bounds immediately follow! -/
theorem theorem_compSegSLP_overlap_size_bound (G : SegSLP) (H : PAHomeo) :
    let GH := compSegSLP G H
    let K := overlapBreaks G H
    GH.toPA = PAHomeo.comp G.toPA H ∧
    (∀ x : DyadPos, evalSegSLP GH x = H.evalPt (G.toPA.evalPt x)) ∧
    GH.size ≤ G.size + 21 * K * (G.dagDepth + 2) + 2 * H.pieces + 1 ∧
    GH.maxReps ≤ G.maxReps ∧
    (K = 0 → GH.size ≤ G.size + 2 * H.pieces + 1) ∧
    (K ≤ 1 → GH.size ≤ G.size + 21 * G.dagDepth + 2 * H.pieces + 43) := by
  intro GH K
  have hspec := compSegSLPRaw_spec G H
  have hto : GH.toPA = PAHomeo.comp G.toPA H := by
    apply theorem_pa_ext_of_evalPt; intro x
    rw [theorem_comp_evalPt]
    unfold SegSLP.toPA PAHomeo.evalPt; dsimp only
    rw [theorem_evalPtAux_simplifySegs, theorem_evalPtAux_simplifySegs]
    change evalPtAux (expandRule (compSegSLPRaw G H).1 (compSegSLPRaw G H).2) x none =
           evalPtAux H.segs (evalPtAux G.expand x none) none
    rw [hspec.2.2.1, evalPtAux_compSegsWithList]
  have hev : ∀ x : DyadPos, evalSegSLP GH x = H.evalPt (G.toPA.evalPt x) := by
    intro x; rw [theorem_evalSegSLP_sound GH x, hto, theorem_comp_evalPt]
  have hsz : GH.size ≤ G.size + 21 * K * (G.dagDepth + 2) + 2 * H.pieces + 1 := hspec.2.2.2.1
  have hmax : GH.maxReps ≤ G.maxReps := hspec.2.2.2.2
  refine ⟨hto, hev, hsz, hmax, ?_, ?_⟩
  · intro h0; rw [h0] at hsz; simpa using hsz
  · intro h1
    have hmul : 21 * K * (G.dagDepth + 2) ≤ 21 * 1 * (G.dagDepth + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    omega

/-! ### Part 1C: Exact Closed-Form Period-2 `.affineRepeat` `SegSLP` for `wMid^n`, `wA^{2^k}`,
    `{L^{3j}(wA)}^{e_j}` Disjoint Family, & Formal `dd_amp_quot` Raw-vs-`SegSLP` Separation (`[机证]`) -/

def dyPow2 (e : Int) : DyadPos := ⟨0, e⟩
def dy3Pow2 (e : Int) : DyadPos := ⟨1, e⟩
def dy5Pow2 (e : Int) : DyadPos := ⟨2, e⟩

theorem dyPow2_scale (e s : Int) : (dyPow2 e).scale s = dyPow2 (e + s) := rfl
theorem dy3Pow2_scale (e s : Int) : (dy3Pow2 e).scale s = dy3Pow2 (e + s) := rfl
theorem dy5Pow2_scale (e s : Int) : (dy5Pow2 e).scale s = dy5Pow2 (e + s) := rfl

theorem dyPow2_add_self (e : Int) : (dyPow2 e).add (dyPow2 e) = dyPow2 (e + 1) := by
  have h0 : (dyPow2 0).add (dyPow2 0) = dyPow2 1 := by decide
  have h1 := DyadPos.scale_add (dyPow2 0) (dyPow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, Int.zero_add] at h1
  rw [← h1]; congr 1; omega

theorem dy3Pow2_add_self (e : Int) : (dy3Pow2 e).add (dy3Pow2 e) = dy3Pow2 (e + 1) := by
  have h0 : (dy3Pow2 0).add (dy3Pow2 0) = dy3Pow2 1 := by decide
  have h1 := DyadPos.scale_add (dy3Pow2 0) (dy3Pow2 0) e
  rw [h0] at h1; simp only [dy3Pow2_scale, Int.zero_add] at h1
  rw [← h1]; congr 1; omega

theorem dy5Pow2_add_self (e : Int) : (dy5Pow2 e).add (dy5Pow2 e) = dy5Pow2 (e + 1) := by
  have h0 : (dy5Pow2 0).add (dy5Pow2 0) = dy5Pow2 1 := by decide
  have h1 := DyadPos.scale_add (dy5Pow2 0) (dy5Pow2 0) e
  rw [h0] at h1; simp only [dy5Pow2_scale, Int.zero_add] at h1
  rw [← h1]; congr 1; omega

theorem dyPow2_add_half (e : Int) : (dyPow2 (e + 1)).add (dyPow2 e) = dy3Pow2 e := by
  have h0 : (dyPow2 1).add (dyPow2 0) = dy3Pow2 0 := by decide
  have h1 := DyadPos.scale_add (dyPow2 1) (dyPow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, dy3Pow2_scale, Int.zero_add] at h1
  rw [Int.add_comm 1 e] at h1; exact h1.symm

theorem dyPow2_add_dy3Pow2 (e : Int) : (dyPow2 e).add (dy3Pow2 e) = dyPow2 (e + 2) := by
  have h0 : (dyPow2 0).add (dy3Pow2 0) = dyPow2 2 := by decide
  have h1 := DyadPos.scale_add (dyPow2 0) (dy3Pow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, dy3Pow2_scale, Int.zero_add] at h1
  rw [← h1]; congr 1; omega

theorem dyPow2_add_dyPow2_succ2 (e : Int) : (dyPow2 (e + 2)).add (dyPow2 e) = dy5Pow2 e := by
  have h0 : (dyPow2 2).add (dyPow2 0) = dy5Pow2 0 := by decide
  have h1 := DyadPos.scale_add (dyPow2 2) (dyPow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, dy5Pow2_scale, Int.zero_add] at h1
  rw [Int.add_comm 2 e] at h1; exact h1.symm

theorem dyPow2_add_dy5Pow2 (e : Int) : (dyPow2 e).add (dy5Pow2 e) = dy3Pow2 (e + 1) := by
  have h0 : (dyPow2 0).add (dy5Pow2 0) = dy3Pow2 1 := by decide
  have h1 := DyadPos.scale_add (dyPow2 0) (dy5Pow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, dy5Pow2_scale, dy3Pow2_scale, Int.zero_add] at h1
  rw [← h1]; congr 1; omega

theorem dyPow2_succ_add_dy3Pow2 (e : Int) : (dyPow2 (e + 1)).add (dy3Pow2 e) = dy5Pow2 e := by
  have h0 : (dyPow2 1).add (dy3Pow2 0) = dy5Pow2 0 := by decide
  have h1 := DyadPos.scale_add (dyPow2 1) (dy3Pow2 0) e
  rw [h0] at h1; simp only [dyPow2_scale, dy3Pow2_scale, dy5Pow2_scale, Int.zero_add] at h1
  rw [Int.add_comm 1 e] at h1; exact h1.symm

/-- Exact `x`-axis rescaling `PAHomeo.shiftX d f` (`x ↦ 2^d · f(2^{-d} · x)`, preserving `CanonicalSegs`!).
    On `[0, 1]`-supported wires, `shiftX (-1)` is Thompson's `L`-conjugation (`x_0⁻¹ · f · x_0`)! -/
def PAHomeo.shiftX (d : Int) (f : PAHomeo) : PAHomeo where
  segs := shiftSegs d 0 f.segs
  canonical := by
    have hsl : slopesOf (shiftSegs d 0 f.segs) = slopesOf f.segs := by
      unfold slopesOf shiftSegs; rw [List.map_map]
      congr 1; apply List.map_congr_left
      intro s _; simp
    unfold CanonicalSegs; rw [hsl]; exact f.canonical

theorem evalPtAux_shiftSegs_zero_slope (d : Int) (l : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux (shiftSegs d 0 l) x yAcc = optAddRight yAcc ((evalPtAux l (x.scale (-d)) none).scale d) := by
  induction l with
  | nil =>
    intro x yAcc
    unfold shiftSegs evalPtAux
    rw [DyadPos.scale_add_exp, show -d + d = 0 by omega, DyadPos.scale_zero]
    cases yAcc <;> rfl
  | cons s rest ih =>
    intro x yAcc
    change evalPtAux (⟨s.dx.scale d, s.logSlope + 0⟩ :: shiftSegs d 0 rest) x yAcc = _
    conv => lhs; unfold evalPtAux
    conv => rhs; arg 2; arg 1; unfold evalPtAux
    have hcmp : x.cmp (s.dx.scale d) = (x.scale (-d)).cmp s.dx := by
      rw [← DyadPos.cmp_scale x (s.dx.scale d) (-d), DyadPos.scale_add_exp,
          show d + -d = 0 by omega, DyadPos.scale_zero]
    rw [hcmp]
    cases hc : (x.scale (-d)).cmp s.dx with
    | lt | eq =>
      dsimp only
      rw [Int.add_zero, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
          show -d + (s.logSlope + d) = s.logSlope by omega]
      cases yAcc <;> rfl
    | gt =>
      dsimp only
      have hgt : x.cmp (s.dx.scale d) = .gt := by rw [hcmp, hc]
      have hsub : (x.sub (s.dx.scale d)).scale (-d) = (x.scale (-d)).sub s.dx := by
        rw [← DyadPos.sub_scale hgt (-d), DyadPos.scale_add_exp,
            show d + -d = 0 by omega, DyadPos.scale_zero]
      rw [ih (x.sub (s.dx.scale d)) _, hsub, Int.add_zero,
          evalPtAux_yAcc_eq rest ((x.scale (-d)).sub s.dx) (some (s.dx.scale s.logSlope))]
      simp only [optAddRight]
      rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
          show d + s.logSlope = s.logSlope + d by omega]
      cases yAcc with
      | none => rfl
      | some y => simp only [DyadPos.add_assoc]

theorem theorem_pa_shiftX_evalPt (d : Int) (f : PAHomeo) (x : DyadPos) :
    (f.shiftX d).evalPt x = (f.evalPt (x.scale (-d))).scale d := by
  unfold PAHomeo.evalPt PAHomeo.shiftX; dsimp only
  exact evalPtAux_shiftSegs_zero_slope d f.segs x none

theorem theorem_pa_shiftX_comp (d : Int) (f g : PAHomeo) :
    (PAHomeo.comp f g).shiftX d = PAHomeo.comp (f.shiftX d) (g.shiftX d) := by
  apply theorem_pa_ext_of_evalPt; intro x
  rw [theorem_pa_shiftX_evalPt, theorem_comp_evalPt, theorem_comp_evalPt,
      theorem_pa_shiftX_evalPt, theorem_pa_shiftX_evalPt,
      DyadPos.scale_add_exp, show d + -d = 0 by omega, DyadPos.scale_zero]

/-- Exact positive power `paPow f n` (`f^n`) and iterated squaring `iterSq f k` (`f^{2^k}`). -/
def paPow (f : PAHomeo) : Nat → PAHomeo
  | 0 => PAHomeo.id
  | n + 1 => PAHomeo.comp (paPow f n) f

def iterSq (f : PAHomeo) : Nat → PAHomeo
  | 0 => f
  | k + 1 => PAHomeo.comp (iterSq f k) (iterSq f k)

theorem paPow_add (f : PAHomeo) (m n : Nat) :
    paPow f (m + n) = PAHomeo.comp (paPow f m) (paPow f n) := by
  induction n with
  | zero => exact (theorem_pa_comp_id_right (paPow f m)).symm
  | succ n ih =>
    rw [← Nat.add_assoc]
    change PAHomeo.comp (paPow f (m + n)) f = PAHomeo.comp (paPow f m) (PAHomeo.comp (paPow f n) f)
    rw [ih, theorem_pa_comp_assoc]

theorem iterSq_eq_paPow (f : PAHomeo) (k : Nat) : iterSq f k = paPow f (2 ^ k) := by
  induction k with
  | zero =>
    change f = PAHomeo.comp PAHomeo.id f
    apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl
  | succ k ih =>
    change PAHomeo.comp (iterSq f k) (iterSq f k) = paPow f (2 ^ (k + 1))
    rw [ih, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega, paPow_add]

theorem theorem_pa_shiftX_pow (d : Int) (f : PAHomeo) (n : Nat) :
    paPow (f.shiftX d) n = (paPow f n).shiftX d := by
  induction n with
  | zero => apply PAHomeo.ext; rfl
  | succ n ih =>
    change PAHomeo.comp (paPow (f.shiftX d) n) (f.shiftX d) = (PAHomeo.comp (paPow f n) f).shiftX d
    rw [ih, theorem_pa_shiftX_comp]

/-- Exact `wMid` wire (`P = 7`, `ab = (0,0)`, support `[1/4, 2]`) squared inside `LS10FusedNet` on `utDirectUA3KI3`! -/
def wMidCoreSegs1 : List Seg :=
  [⟨dyPow2 (-3), 1⟩, ⟨dyPow2 (-3), 2⟩, ⟨dyPow2 (-3), 1⟩, ⟨dyPow2 (-3), 0⟩, ⟨dy5Pow2 (-2), -1⟩]

def wMidSegs : List Seg := ⟨dyPow2 (-2), 0⟩ :: wMidCoreSegs1

def wMid : PAHomeo := ⟨wMidSegs, by simp [CanonicalSegs, slopesOf, wMidSegs, wMidCoreSegs1, AdjacentDistinct]⟩

/-- Exact `50D` `utUA` normal-form root wire `wA = L^3(wMid)` (`P = 7`, `ab = (0,0)`, support `[1/32, 1/4]`)! -/
def wA : PAHomeo := wMid.shiftX (-3)

/-- Exact closed-form segment list of `wMid^n` for ALL `n ≥ 2` (`2n + 4` finite segments = `2n + 5` pieces,
    expressed via a SINGLE period-2 `.affineRepeat` of length `n - 2`!). -/
def wMidPrefCore (n : Nat) : List Seg :=
  [⟨dyPow2 (-(n + 2 : Int)), (n : Int)⟩,
   ⟨dy3Pow2 (-(n + 3 : Int)), (n : Int) + 1⟩,
   ⟨dyPow2 (-(n + 3 : Int)), (n : Int)⟩]

def wMidMidBase (n : Nat) : List Seg :=
  [⟨dyPow2 (-(n + 1 : Int)), (n : Int) - 1⟩,
   ⟨dyPow2 (-(n + 2 : Int)), (n : Int) - 2⟩]

def wMidSuf (n : Nat) : List Seg :=
  [⟨dyPow2 (-4), 3 - (n : Int)⟩,
   ⟨dyPow2 (-3), 2 - (n : Int)⟩,
   ⟨dyPow2 (-3), 1 - (n : Int)⟩,
   ⟨dy5Pow2 (-2), -(n : Int)⟩]

def wMidPowCoreSegs (n : Nat) : List Seg :=
  wMidPrefCore n ++ expandAffineRepeatAux (wMidMidBase n) 1 (-2) 0 (n - 2) ++ wMidSuf n

def wMidPowSegs (n : Nat) : List Seg :=
  ⟨dyPow2 (-2), 0⟩ :: wMidPowCoreSegs n

/-- Exact height of `mid(n) ++ suf(n)` is CONSTANT `5/8 = dy5Pow2 (-3)` for ALL `n ≥ 2`! -/
theorem segsOptHeight_wMidMidSuf (m : Nat) :
    segsOptHeight (expandAffineRepeatAux (wMidMidBase (m + 2)) 1 (-2) 0 m ++ wMidSuf (m + 2)) =
    some (dy5Pow2 (-3)) := by
  have hbase_h : ∀ k : Nat, segsOptHeight (wMidMidBase (k + 2)) = some (dy5Pow2 (-4)) := by
    intro k
    simp only [wMidMidBase, segsOptHeight, dyPow2_scale, optAddPos]
    congr 1
    have e1 : -(((k + 2 : Nat) : Int) + 1) + (((k + 2 : Nat) : Int) - 1) = -2 := by omega
    have e2 : -(((k + 2 : Nat) : Int) + 2) + (((k + 2 : Nat) : Int) - 2) = -4 := by omega
    rw [e1, e2]; exact dyPow2_add_dyPow2_succ2 (-4)
  have hsuf_h : ∀ k : Nat, segsOptHeight (wMidSuf (k + 2)) = some (dy5Pow2 (-3 - (k : Int))) := by
    intro k
    simp only [wMidSuf, segsOptHeight, dyPow2_scale, dy5Pow2_scale, optAddPos]
    congr 1
    have e1 : (-4 : Int) + (3 - ((k + 2 : Nat) : Int)) = -3 - (k : Int) := by omega
    have e2 : (-3 : Int) + (2 - ((k + 2 : Nat) : Int)) = -3 - (k : Int) := by omega
    have e3 : (-3 : Int) + (1 - ((k + 2 : Nat) : Int)) = -4 - (k : Int) := by omega
    have e4 : (-2 : Int) + -((k + 2 : Nat) : Int) = -4 - (k : Int) := by omega
    rw [e1, e2, e3, e4]
    have hsum12 : (dyPow2 (-3 - (k : Int))).add (dyPow2 (-3 - (k : Int))) = dyPow2 (-2 - (k : Int)) := by
      have := dyPow2_add_self (-3 - (k : Int))
      have he : -3 - (k : Int) + 1 = -2 - (k : Int) := by omega
      rwa [he] at this
    have hsum34 : (dyPow2 (-4 - (k : Int))).add (dy5Pow2 (-4 - (k : Int))) = dy3Pow2 (-3 - (k : Int)) := by
      have := dyPow2_add_dy5Pow2 (-4 - (k : Int))
      have he : -4 - (k : Int) + 1 = -3 - (k : Int) := by omega
      rwa [he] at this
    rw [← DyadPos.add_assoc, hsum12, hsum34]
    have he : (-2 : Int) - (k : Int) = (-3 - (k : Int)) + 1 := by omega
    rw [he]; exact dyPow2_succ_add_dy3Pow2 (-3 - (k : Int))
  have hgeom : ∀ k : Nat, optAddPos (geomSumSpec (dy5Pow2 (-4)) (-1) k) (some (dy5Pow2 (-3 - (k : Int)))) = some (dy5Pow2 (-3)) := by
    intro k; induction k with
    | zero => simp [geomSumSpec, optAddPos]
    | succ k ih =>
      unfold geomSumSpec
      rw [optAddPos_assoc]
      have hpair : optAddPos (some ((dy5Pow2 (-4)).scale ((k : Int) * (-1)))) (some (dy5Pow2 (-3 - ((k + 1 : Nat) : Int)))) =
                   some (dy5Pow2 (-3 - (k : Int))) := by
        simp only [optAddPos, dy5Pow2_scale]; congr 1
        have ea : (-4 : Int) + (k : Int) * (-1) = -4 - (k : Int) := by omega
        have eb : -3 - ((k + 1 : Nat) : Int) = -4 - (k : Int) := by omega
        have ec : -4 - (k : Int) + 1 = -3 - (k : Int) := by omega
        rw [ea, eb, dy5Pow2_add_self, ec]
      rw [hpair]; exact ih
  rw [segsOptHeight_append, segsOptHeight_expandAffineRepeatAux, hbase_h m, hsuf_h m]
  simp only [Int.natCast_zero, Int.zero_mul]
  have hsc : optScalePos 0 (geomSumSpec (dy5Pow2 (-4)) (1 + -2) m) = geomSumSpec (dy5Pow2 (-4)) (-1) m := by
    change optScalePos 0 (geomSumSpec (dy5Pow2 (-4)) (-1) m) = geomSumSpec (dy5Pow2 (-4)) (-1) m
    cases geomSumSpec (dy5Pow2 (-4)) (-1) m with
    | none => rfl
    | some d => simp [optScalePos, DyadPos.scale_zero]
  rw [hsc]; exact hgeom m

/-- Exact core width & height of `wMidPowCoreSegs n` (`n ≥ 2`) both equal `7/4 = (dyPow2 1).sub (dyPow2 (-2))`! -/
theorem segsOptWidthHeight_wMidPowCore (n : Nat) (hn : 2 ≤ n) :
    segsOptWidth (wMidPowCoreSegs n) = some ⟨3, -2⟩ ∧
    segsOptHeight (wMidPowCoreSegs n) = some ⟨3, -2⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hpref_w : segsOptWidth (wMidPrefCore (m + 2)) = some (dy3Pow2 (-(m + 4 : Int))) := by
    simp only [wMidPrefCore, segsOptWidth, optAddPos]; congr 1
    have h1 : (dy3Pow2 (-(((m + 2 : Nat) : Int) + 3))).add (dyPow2 (-(((m + 2 : Nat) : Int) + 3))) =
              dyPow2 (-(((m + 2 : Nat) : Int) + 1)) := by
      rw [DyadPos.add_comm, dyPow2_add_dy3Pow2]; congr 1
    rw [h1]
    have e : -(((m + 2 : Nat) : Int) + 1) = -(((m + 2 : Nat) : Int) + 2) + 1 := by omega
    rw [DyadPos.add_comm, e, dyPow2_add_half]; congr 1
  have hbase_w : segsOptWidth (wMidMidBase (m + 2)) = some (dy3Pow2 (-(m + 4 : Int))) := by
    simp only [wMidMidBase, segsOptWidth, optAddPos]; congr 1
    have e : -(((m + 2 : Nat) : Int) + 1) = -(((m + 2 : Nat) : Int) + 2) + 1 := by omega
    rw [e, dyPow2_add_half]; congr 1
  have htel : ∀ (e : Int) (k : Nat),
      optAddPos (some (dy3Pow2 e)) (geomSumSpec (dy3Pow2 e) 1 k) = some (dy3Pow2 (e + (k : Int))) := by
    intro e k; induction k with
    | zero => simp [geomSumSpec, optAddPos]
    | succ k ih =>
      unfold geomSumSpec
      rw [← optAddPos_assoc, ih]
      simp only [optAddPos, dy3Pow2_scale, Int.mul_one]
      congr 1; rw [dy3Pow2_add_self]; congr 1; omega
  have hsuf_w : segsOptWidth (wMidSuf (m + 2)) = some ⟨12, -4⟩ := by
    simp only [wMidSuf, segsOptWidth, optAddPos]; decide
  have hw : segsOptWidth (wMidPowCoreSegs (m + 2)) = some ⟨3, -2⟩ := by
    unfold wMidPowCoreSegs
    rw [segsOptWidth_append, segsOptWidth_append, hpref_w, segsOptWidth_expandAffineRepeatAux, hbase_w, hsuf_w]
    simp only [Nat.add_sub_cancel, Int.natCast_zero, Int.zero_mul]
    have hsc : optScalePos 0 (geomSumSpec (dy3Pow2 (-(m + 4 : Int))) 1 m) = geomSumSpec (dy3Pow2 (-(m + 4 : Int))) 1 m := by
      cases geomSumSpec (dy3Pow2 (-(m + 4 : Int))) 1 m with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
    rw [hsc, htel]
    have he : -(m + 4 : Int) + (m : Int) = -4 := by omega
    rw [he]; decide
  have hpref_h : segsOptHeight (wMidPrefCore (m + 2)) = some ⟨4, -3⟩ := by
    simp only [wMidPrefCore, segsOptHeight, dyPow2_scale, dy3Pow2_scale, optAddPos]
    have e1 : -(((m + 2 : Nat) : Int) + 2) + ((m + 2 : Nat) : Int) = -2 := by omega
    have e2 : -(((m + 2 : Nat) : Int) + 3) + (((m + 2 : Nat) : Int) + 1) = -2 := by omega
    have e3 : -(((m + 2 : Nat) : Int) + 3) + ((m + 2 : Nat) : Int) = -3 := by omega
    rw [e1, e2, e3]; decide
  have hh : segsOptHeight (wMidPowCoreSegs (m + 2)) = some ⟨3, -2⟩ := by
    unfold wMidPowCoreSegs
    rw [List.append_assoc, segsOptHeight_append, hpref_h]
    have hms := segsOptHeight_wMidMidSuf m
    simp only [Nat.add_sub_cancel]
    rw [hms]; decide
  exact ⟨hw, hh⟩

/-- Exact canonicality of `wMidPowSegs n` (`n ≥ 2`): strictly adjacent-distinct slopes ending in `-n ≠ 0`! -/
theorem canonical_wMidPowSegs (n : Nat) (hn : 2 ≤ n) : CanonicalSegs (wMidPowSegs n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmid_suf : ∀ (len j : Nat) (t0 : Seg) (ts : List Seg),
      ((m + 2 : Nat) : Int) - 2 * ((j + len : Nat) : Int) ≠ t0.logSlope →
      AdjacentDistinct ((t0 :: ts).map (·.logSlope) ++ [0]) →
      AdjacentDistinct (((expandAffineRepeatAux (wMidMidBase (m + 2)) 1 (-2) j len ++ (t0 :: ts)).map (·.logSlope)) ++ [0]) := by
    intro len; induction len with
    | zero => intro _ _ _ _ ht; simpa [expandAffineRepeatAux] using ht
    | succ len ih =>
      intro j t0 ts hne ht
      unfold expandAffineRepeatAux wMidMidBase shiftSegs
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_append]
      have hne1 : ((m + 2 : Nat) : Int) - 1 + (j : Int) * (-2) ≠ ((m + 2 : Nat) : Int) - 2 + (j : Int) * (-2) := by omega
      have hrec := ih (j + 1) t0 ts (by omega) ht
      simp only [List.map_append] at hrec ⊢
      cases len with
      | zero =>
        simp only [expandAffineRepeatAux, List.nil_append, List.map_nil, List.map_cons, List.cons_append] at hrec ⊢
        exact ⟨hne1, by omega, hrec⟩
      | succ len' =>
        unfold expandAffineRepeatAux at hrec ⊢
        unfold wMidMidBase at hrec
        unfold shiftSegs at hrec ⊢
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hrec ⊢
        exact ⟨hne1, by omega, hrec⟩
  have hsuf_ad : AdjacentDistinct ((wMidSuf (m + 2)).map (·.logSlope) ++ [0]) := by
    unfold wMidSuf AdjacentDistinct; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  have hms := hmid_suf m 0 ⟨dyPow2 (-4), 3 - ((m + 2 : Nat) : Int)⟩
    [⟨dyPow2 (-3), 2 - ((m + 2 : Nat) : Int)⟩, ⟨dyPow2 (-3), 1 - ((m + 2 : Nat) : Int)⟩, ⟨dy5Pow2 (-2), -((m + 2 : Nat) : Int)⟩]
    (by dsimp only; omega) hsuf_ad
  unfold CanonicalSegs slopesOf wMidPowSegs wMidPowCoreSegs wMidPrefCore
  simp only [Nat.add_sub_cancel, List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.map_append]
  cases m with
  | zero =>
    simp only [expandAffineRepeatAux, List.nil_append, List.map_nil] at hms ⊢
    unfold wMidSuf
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hms ⊢
    exact ⟨by omega, by omega, by omega, by omega, hms⟩
  | succ m' =>
    unfold expandAffineRepeatAux wMidMidBase shiftSegs at hms ⊢
    unfold wMidSuf
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_append, List.append_assoc] at hms ⊢
    exact ⟨by omega, by omega, by omega, by omega, hms⟩

def wMidPowPA (n : Nat) (hn : 2 ≤ n) : PAHomeo :=
  ⟨wMidPowSegs n, canonical_wMidPowSegs n hn⟩

theorem wMidPowPA_pieces (n : Nat) (hn : 2 ≤ n) : (wMidPowPA n hn).pieces = 2 * n + 5 := by
  have hlen_ar : ∀ (b : List Seg) (a b' : Int) (j k : Nat),
      (expandAffineRepeatAux b a b' j k).length = k * b.length := by
    intro b a b' j k; induction k generalizing j with
    | zero => simp [expandAffineRepeatAux]
    | succ k ih =>
      unfold expandAffineRepeatAux
      rw [List.length_append, shiftSegs, List.length_map, ih (j + 1)]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  unfold wMidPowPA PAHomeo.pieces wMidPowSegs wMidPowCoreSegs
  simp only [List.length_cons, List.length_append, wMidPrefCore, wMidSuf, hlen_ar, wMidMidBase, List.length_nil]
  omega

/-- Exact `comp` step: `PAHomeo.comp (wMidPowPA n hn) wMid = wMidPowPA (n + 1)` for ALL `n ≥ 2`! -/
theorem theorem_wMidPow_comp_step (n : Nat) (hn : 2 ≤ n) :
    PAHomeo.comp (wMidPowPA n hn) wMid = wMidPowPA (n + 1) (by omega) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have htail_h : segsOptHeight (expandAffineRepeatAux (wMidMidBase (m + 2)) 1 (-2) 0 m ++ wMidSuf (m + 2)) =
                 some (dy5Pow2 (-3)) := segsOptHeight_wMidMidSuf m
  have hsh_mid : ∀ (j k : Nat),
      shiftSegs 0 (-1) (expandAffineRepeatAux (wMidMidBase (m + 2)) 1 (-2) j k) =
      expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) (j + 1) k := by
    intro j k; induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      unfold expandAffineRepeatAux
      rw [shiftSegs_append, ih (j + 1)]
      congr 1
      unfold wMidMidBase shiftSegs
      simp only [List.map_cons, List.map_nil, dyPow2_scale]
      congr 1
      · congr 1
        · congr 1; omega
        · omega
      · congr 1; congr 1
        · congr 1; omega
        · omega
  have hsh_suf : shiftSegs 0 (-1) (wMidSuf (m + 2)) = wMidSuf (m + 3) := by
    unfold wMidSuf shiftSegs
    simp only [List.map_cons, List.map_nil, DyadPos.scale_zero,
               List.cons.injEq, Seg.mk.injEq, and_true, true_and]
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- Compute `compSegsWithList (wMidPowSegs (m + 2)) wMidSegs` step by step!
  let tail := expandAffineRepeatAux (wMidMidBase (m + 2)) 1 (-2) 0 m ++ wMidSuf (m + 2)
  have htail_h' : segsOptHeight tail = some (dy5Pow2 (-3)) := htail_h
  have hL : wMidPowSegs (m + 2) =
      ⟨dyPow2 (-2), 0⟩ :: ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
      ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
      ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail := by
    unfold wMidPowSegs wMidPowCoreSegs wMidPrefCore
    simp only [Nat.add_sub_cancel, List.cons_append, List.nil_append]
    rfl
  have hcomp_eq : compSegsWithList (wMidPowSegs (m + 2)) wMidSegs =
      ⟨dyPow2 (-2), 0⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 2)), ((m + 3 : Nat) : Int)⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 2)), ((m + 3 : Nat) : Int) + 1⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int) + 1⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int)⟩ ::
      (expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) ++ wMidSuf (m + 3)) := by
    rw [hL]
    -- Helper heights for the 6 stages:
    have e_s2 : (-(((m + 2 : Nat) : Int) + 2)) + ((m + 2 : Nat) : Int) = -2 := by omega
    have e_s3 : (-(((m + 2 : Nat) : Int) + 3)) + (((m + 2 : Nat) : Int) + 1) = -2 := by omega
    have e_s4 : (-(((m + 2 : Nat) : Int) + 3)) + ((m + 2 : Nat) : Int) = -3 := by omega
    have hH5 : segsOptHeight (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some (dy5Pow2 (-2)) := by
      simp only [segsOptHeight, dyPow2_scale, htail_h', optAddPos]
      have ea : (-(((m + 2 : Nat) : Int) + 2)) + (((m + 2 : Nat) : Int) + 1) = -1 := by omega
      rw [ea, e_s4]; decide
    have hH4 : segsOptHeight (⟨dy5Pow2 (-(((m + 2 : Nat) : Int) + 4)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some ⟨5, -3⟩ := by
      simp only [segsOptHeight, dy5Pow2_scale, dyPow2_scale, htail_h', optAddPos]
      have ea : (-(((m + 2 : Nat) : Int) + 4)) + (((m + 2 : Nat) : Int) + 1) = -3 := by omega
      rw [ea, e_s4]; decide
    have hH3 : segsOptHeight (⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some ⟨1, -1⟩ := by
      simp only [segsOptHeight, dy3Pow2_scale, dyPow2_scale, htail_h', optAddPos]
      rw [e_s3, e_s4]; decide
    have hH2 : segsOptHeight (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ ::
                              ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some ⟨6, -3⟩ := by
      change optAddPos (some ((dyPow2 (-(((m + 2 : Nat) : Int) + 3))).scale ((m + 2 : Nat) : Int))) (segsOptHeight _) = _
      rw [hH3]; simp only [dyPow2_scale, optAddPos]
      rw [e_s4]; decide
    have hH1 : segsOptHeight (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
                              ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some ⟨3, -2⟩ := by
      change optAddPos (some ((dyPow2 (-(((m + 2 : Nat) : Int) + 2))).scale ((m + 2 : Nat) : Int))) (segsOptHeight _) = _
      rw [hH3]; simp only [dyPow2_scale, optAddPos]
      rw [e_s2]; decide
    have hH0 : segsOptHeight (⟨dyPow2 (-2), 0⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
                              ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
                              ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) = some (dyPow2 1) := by
      change optAddPos (some ((dyPow2 (-2)).scale 0)) (segsOptHeight _) = _
      rw [hH1]; decide
    -- Unfold `wMidSegs` & all 6 stages of `compSegsWithList`:
    unfold wMidSegs wMidCoreSegs1
    -- Stage 1: h1 = (1/4, 0)
    conv => lhs; unfold compSegsWithList
    rw [hH0]; dsimp only
    have hc1 : (dyPow2 (-2)).cmp (dyPow2 1) = .lt := by decide
    rw [hc1]; dsimp only
    have hsp1 : splitSegsByY (⟨dyPow2 (-2), 0⟩ :: ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
        ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) (dyPow2 (-2)) =
        ([⟨dyPow2 (-2), 0⟩],
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
         ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) := by
      unfold splitSegsByY; dsimp only
      have : (dyPow2 (-2)).cmp ((dyPow2 (-2)).scale 0) = .eq := by decide
      rw [this]
    rw [hsp1]; dsimp only
    -- Stage 2: h2 = (1/8, 1)
    conv => lhs; arg 2; unfold compSegsWithList
    rw [hH1]; dsimp only
    have hc2 : (dyPow2 (-3)).cmp ⟨3, -2⟩ = .lt := by decide
    rw [hc2]; dsimp only
    have hsp2 : splitSegsByY (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int)⟩ ::
        ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) (dyPow2 (-3)) =
        ([⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩],
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ ::
         ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) := by
      unfold splitSegsByY; dsimp only [dyPow2_scale]
      rw [e_s2]
      have hcmp : (dyPow2 (-3)).cmp (dyPow2 (-2)) = .lt := by decide
      have hsub : (dyPow2 (-2)).sub (dyPow2 (-3)) = dyPow2 (-3) := by decide
      rw [hcmp, hsub]; dsimp only [dyPow2_scale]
      have ee : (-3 : Int) + -((m + 2 : Nat) : Int) = -(((m + 2 : Nat) : Int) + 3) := by omega
      rw [ee]
    rw [hsp2]; dsimp only
    -- Stage 3: h3 = (1/8, 2)
    conv => lhs; arg 2; arg 2; unfold compSegsWithList
    rw [hH2]; dsimp only
    have hc3 : (dyPow2 (-3)).cmp ⟨6, -3⟩ = .lt := by decide
    rw [hc3]; dsimp only
    have hsp3 : splitSegsByY (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ ::
        ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) (dyPow2 (-3)) =
        ([⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩],
         ⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) := by
      unfold splitSegsByY; dsimp only [dyPow2_scale]
      rw [e_s4]
      have hcmp : (dyPow2 (-3)).cmp (dyPow2 (-3)) = .eq := by decide
      rw [hcmp]
    rw [hsp3]; dsimp only
    -- Stage 4: h4 = (1/8, 1)
    conv => lhs; arg 2; arg 2; arg 2; unfold compSegsWithList
    rw [hH3]; dsimp only
    have hc4 : (dyPow2 (-3)).cmp ⟨1, -1⟩ = .lt := by decide
    rw [hc4]; dsimp only
    have hsp4 : splitSegsByY (⟨dy3Pow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) (dyPow2 (-3)) =
        ([⟨dyPow2 (-(((m + 2 : Nat) : Int) + 4)), ((m + 2 : Nat) : Int) + 1⟩],
         ⟨dy5Pow2 (-(((m + 2 : Nat) : Int) + 4)), ((m + 2 : Nat) : Int) + 1⟩ ::
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) := by
      unfold splitSegsByY; dsimp only [dy3Pow2_scale]
      rw [e_s3]
      have hcmp : (dyPow2 (-3)).cmp (dy3Pow2 (-2)) = .lt := by decide
      have hsub : (dy3Pow2 (-2)).sub (dyPow2 (-3)) = dy5Pow2 (-3) := by decide
      rw [hcmp, hsub]; dsimp only [dyPow2_scale, dy5Pow2_scale]
      have ee : (-3 : Int) + -(((m + 2 : Nat) : Int) + 1) = -(((m + 2 : Nat) : Int) + 4) := by omega
      rw [ee]
    rw [hsp4]; dsimp only
    -- Stage 5: h5 = (1/8, 0)
    conv => lhs; arg 2; arg 2; arg 2; arg 2; unfold compSegsWithList
    rw [hH4]; dsimp only
    have hc5 : (dyPow2 (-3)).cmp ⟨5, -3⟩ = .lt := by decide
    rw [hc5]; dsimp only
    have hsp5 : splitSegsByY (⟨dy5Pow2 (-(((m + 2 : Nat) : Int) + 4)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) (dyPow2 (-3)) =
        ([⟨dyPow2 (-(((m + 2 : Nat) : Int) + 4)), ((m + 2 : Nat) : Int) + 1⟩],
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int) + 1⟩ ::
         ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) := by
      unfold splitSegsByY; dsimp only [dy5Pow2_scale]
      have ea : (-(((m + 2 : Nat) : Int) + 4)) + (((m + 2 : Nat) : Int) + 1) = -3 := by omega
      rw [ea]
      have hcmp : (dyPow2 (-3)).cmp (dy5Pow2 (-3)) = .lt := by decide
      have hsub : (dy5Pow2 (-3)).sub (dyPow2 (-3)) = dyPow2 (-1) := by decide
      rw [hcmp, hsub]; dsimp only [dyPow2_scale]
      have e1 : (-3 : Int) + -(((m + 2 : Nat) : Int) + 1) = -(((m + 2 : Nat) : Int) + 4) := by omega
      have e2 : (-1 : Int) + -(((m + 2 : Nat) : Int) + 1) = -(((m + 2 : Nat) : Int) + 2) := by omega
      rw [e1, e2]
    rw [hsp5]; dsimp only
    -- Stage 6: h6 = (5/4, -1) matches remaining height `5/4`!
    conv => lhs; arg 2; arg 2; arg 2; arg 2; arg 2; unfold compSegsWithList
    rw [hH5]; dsimp only
    have hc6 : (dy5Pow2 (-2)).cmp (dy5Pow2 (-2)) = .eq := by decide
    rw [hc6]; dsimp only
    -- Simplify all 6 emitted `shiftSegs`:
    have hsuf_all : shiftSegs 0 (-1) (⟨dyPow2 (-(((m + 2 : Nat) : Int) + 2)), ((m + 2 : Nat) : Int) + 1⟩ ::
        ⟨dyPow2 (-(((m + 2 : Nat) : Int) + 3)), ((m + 2 : Nat) : Int)⟩ :: tail) =
        expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) ++ wMidSuf (m + 3) := by
      change ⟨(dyPow2 (-(((m + 2 : Nat) : Int) + 2))).scale 0, (((m + 2 : Nat) : Int) + 1) + (-1)⟩ ::
             ⟨(dyPow2 (-(((m + 2 : Nat) : Int) + 3))).scale 0, ((m + 2 : Nat) : Int) + (-1)⟩ ::
             shiftSegs 0 (-1) tail = _
      dsimp only [tail]
      rw [shiftSegs_append, hsh_mid 0 m, hsh_suf]
      have h0 : expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) =
                wMidMidBase (m + 3) ++ expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 1 m := by
        conv => lhs; unfold expandAffineRepeatAux
        simp only [Int.natCast_zero, Int.zero_mul, shiftSegs_zero]
      rw [h0, List.append_assoc]
      unfold wMidMidBase
      simp only [List.cons_append, List.nil_append, DyadPos.scale_zero,
                 List.cons.injEq, Seg.mk.injEq, dyPow2, DyadPos.mk.injEq, and_true, true_and]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    rw [hsuf_all]
    unfold shiftSegs
    simp only [List.map_cons, List.map_nil, List.singleton_append, List.append_nil,
               DyadPos.scale_zero, List.cons.injEq, Seg.mk.injEq, dyPow2, DyadPos.mk.injEq, true_and]
    repeat (first | apply And.intro | rfl | trivial | omega)
  -- Now conclude by `theorem_pa_ext_of_evalPt` + ONE `evalPtAux_same_slope_merge`!
  apply theorem_pa_ext_of_evalPt; intro x
  rw [theorem_comp_evalPt]
  unfold PAHomeo.evalPt wMidPowPA wMid; dsimp only
  rw [← evalPtAux_compSegsWithList, hcomp_eq]
  have hmerge_x : ∀ u acc,
      evalPtAux (⟨dyPow2 (-(((m + 3 : Nat) : Int) + 2)), ((m + 3 : Nat) : Int) + 1⟩ ::
                 ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int) + 1⟩ ::
                 ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int)⟩ ::
                 (expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) ++ wMidSuf (m + 3))) u acc =
      evalPtAux (⟨dy3Pow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int) + 1⟩ ::
                 ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int)⟩ ::
                 (expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) ++ wMidSuf (m + 3))) u acc := by
    intro u acc
    have hdx_add : (dyPow2 (-(((m + 3 : Nat) : Int) + 2))).add (dyPow2 (-(((m + 3 : Nat) : Int) + 3))) =
                   dy3Pow2 (-(((m + 3 : Nat) : Int) + 3)) := by
      have he : -(((m + 3 : Nat) : Int) + 2) = -(((m + 3 : Nat) : Int) + 3) + 1 := by omega
      rw [he]; exact dyPow2_add_half _
    rw [← evalPtAux_same_slope_merge, hdx_add]
  have hR : wMidPowSegs (m + 3) =
      ⟨dyPow2 (-2), 0⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 2)), ((m + 3 : Nat) : Int)⟩ ::
      ⟨dy3Pow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int) + 1⟩ ::
      ⟨dyPow2 (-(((m + 3 : Nat) : Int) + 3)), ((m + 3 : Nat) : Int)⟩ ::
      (expandAffineRepeatAux (wMidMidBase (m + 3)) 1 (-2) 0 (m + 1) ++ wMidSuf (m + 3)) := by
    unfold wMidPowSegs wMidPowCoreSegs wMidPrefCore
    have hsub3 : m + 3 - 2 = m + 1 := by omega
    rw [hsub3]; simp only [List.cons_append, List.nil_append]
  rw [hR]
  unfold evalPtAux
  cases x.cmp (dyPow2 (-2)) with
  | lt | eq => rfl
  | gt =>
    dsimp only; unfold evalPtAux
    cases (x.sub (dyPow2 (-2))).cmp (dyPow2 (-(((m + 3 : Nat) : Int) + 2))) with
    | lt | eq => rfl
    | gt => dsimp only; exact hmerge_x _ _

/-- Exact closed-form equality `paPow wMid n = wMidPowPA n hn` for ALL `n ≥ 2`! -/
theorem theorem_wMidPow_eq_paPow (n : Nat) (hn : 2 ≤ n) :
    paPow wMid n = wMidPowPA n hn := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    apply PAHomeo.ext
    change (paPow wMid 2).segs = wMidPowSegs 2
    decide
  | succ m ih =>
    change PAHomeo.comp (paPow wMid (m + 2)) wMid = wMidPowPA (m + 3) (by omega)
    rw [ih (by omega)]
    exact theorem_wMidPow_comp_step (m + 2) (by omega)

/-- Exact constant-size `BoxedSegSLP` on `[1/4, 2]` for `paPow wMid n` (`n ≥ 1`, `core.size ≤ 18`, `maxReps ≤ n`)! -/
def wMidCoreSegSLP1 : SegSLP where
  rules := [
    .single ⟨dyPow2 (-3), 1⟩, .single ⟨dyPow2 (-3), 2⟩, .single ⟨dyPow2 (-3), 1⟩,
    .single ⟨dyPow2 (-3), 0⟩, .single ⟨dy5Pow2 (-2), -1⟩,
    .cat 0 1, .cat 5 2, .cat 6 3, .cat 7 4
  ]
  wf := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SegRule.wf]
  root := 8
  hroot := by simp

def wMidPowCoreSegSLP (n : Nat) : SegSLP where
  rules := [
    .single ⟨dyPow2 (-(n + 2 : Int)), (n : Int)⟩,         -- 0
    .single ⟨dy3Pow2 (-(n + 3 : Int)), (n : Int) + 1⟩,    -- 1
    .single ⟨dyPow2 (-(n + 3 : Int)), (n : Int)⟩,         -- 2
    .cat 0 1, .cat 3 2,                                    -- 3, 4 = prefCore
    .single ⟨dyPow2 (-(n + 1 : Int)), (n : Int) - 1⟩,     -- 5
    .single ⟨dyPow2 (-(n + 2 : Int)), (n : Int) - 2⟩,     -- 6
    .cat 5 6,                                              -- 7 = midBase
    .affineRepeat 7 1 (-2) (n - 2),                        -- 8 = mid
    .single ⟨dyPow2 (-4), 3 - (n : Int)⟩,                 -- 9
    .single ⟨dyPow2 (-3), 2 - (n : Int)⟩,                 -- 10
    .single ⟨dyPow2 (-3), 1 - (n : Int)⟩,                 -- 11
    .single ⟨dy5Pow2 (-2), -(n : Int)⟩,                   -- 12
    .cat 9 10, .cat 13 11, .cat 14 12,                     -- 13, 14, 15 = suf
    .cat 4 8,                                              -- 16 = prefCore ++ mid
    .cat 16 15                                             -- 17 = core
  ]
  wf := fun i hi => by
    have : i < 18 := by simpa using hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                  i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SegRule.wf]
  root := 17
  hroot := by simp

theorem wMidPowCoreSegSLP_expand (n : Nat) :
    (wMidPowCoreSegSLP n).expand = wMidPowCoreSegs n := by
  unfold SegSLP.expand wMidPowCoreSegSLP expandRule
  simp only [expandRuleFuel, List.getElem?_cons_zero, List.getElem?_cons_succ,
             List.cons_append, List.nil_append]
  unfold wMidPowCoreSegs wMidPrefCore wMidMidBase wMidSuf
  simp only [List.cons_append, List.nil_append]

theorem wMidPowCoreSegSLP_maxReps (n : Nat) : (wMidPowCoreSegSLP n).maxReps ≤ max 1 n := by
  unfold SegSLP.maxReps wMidPowCoreSegSLP
  simp only [List.foldl_cons, List.foldl_nil, SegRule.repsOf]
  omega

def wMidPowBoxed (n : Nat) (_hn : 1 ≤ n) : BoxedSegSLP :=
  if h2 : 2 ≤ n then
    { lo := dyPow2 (-2)
      hi := dyPow2 1
      hlt := by decide
      core := wMidPowCoreSegSLP n
      hw := by
        rw [wMidPowCoreSegSLP_expand, (segsOptWidthHeight_wMidPowCore n h2).1]; rfl
      hh := by
        rw [wMidPowCoreSegSLP_expand, (segsOptWidthHeight_wMidPowCore n h2).2]; rfl }
  else
    { lo := dyPow2 (-2)
      hi := dyPow2 1
      hlt := by decide
      core := wMidCoreSegSLP1
      hw := by decide
      hh := by decide }

theorem wMidPowBoxed_spec (n : Nat) (hn : 1 ≤ n) :
    (wMidPowBoxed n hn).toPA = paPow wMid n ∧
    (wMidPowBoxed n hn).core.size ≤ 18 ∧
    (wMidPowBoxed n hn).core.maxReps ≤ n ∧
    (wMidPowBoxed n hn).toSegSLP.size ≤ 20 ∧
    (wMidPowBoxed n hn).toSegSLP.maxReps ≤ n := by
  unfold wMidPowBoxed
  by_cases h2 : 2 ≤ n
  · rw [dif_pos h2]
    let B : BoxedSegSLP :=
      { lo := dyPow2 (-2), hi := dyPow2 1, hlt := by decide, core := wMidPowCoreSegSLP n,
        hw := by rw [wMidPowCoreSegSLP_expand, (segsOptWidthHeight_wMidPowCore n h2).1]; rfl,
        hh := by rw [wMidPowCoreSegSLP_expand, (segsOptWidthHeight_wMidPowCore n h2).2]; rfl }
    change B.toPA = paPow wMid n ∧ B.core.size ≤ 18 ∧ B.core.maxReps ≤ n ∧ B.toSegSLP.size ≤ 20 ∧ B.toSegSLP.maxReps ≤ n
    have hto : B.toPA = paPow wMid n := by
      rw [theorem_wMidPow_eq_paPow n h2]
      apply PAHomeo.ext
      change simplifySegs B.toSegSLP.expand = wMidPowSegs n
      rw [B.toSegSLP_expand]
      change simplifySegs (⟨dyPow2 (-2), 0⟩ :: (wMidPowCoreSegSLP n).expand) = wMidPowSegs n
      rw [wMidPowCoreSegSLP_expand]
      exact simplifySegs_of_canonical (wMidPowSegs n) (canonical_wMidPowSegs n h2)
    have hsz : B.core.size ≤ 18 := by simp [B, wMidPowCoreSegSLP, SegSLP.size]
    have hmr : B.core.maxReps ≤ n := by change (wMidPowCoreSegSLP n).maxReps ≤ n; have := wMidPowCoreSegSLP_maxReps n; omega
    have htsz : B.toSegSLP.size ≤ 20 := by simp [BoxedSegSLP.toSegSLP, B, wMidPowCoreSegSLP, SegSLP.size]
    have htmr : B.toSegSLP.maxReps ≤ n := by
      unfold BoxedSegSLP.toSegSLP SegSLP.maxReps; dsimp only
      rw [foldl_max_append_one]
      change max B.core.maxReps 1 ≤ n
      omega
    exact ⟨hto, hsz, hmr, htsz, htmr⟩
  · rw [dif_neg h2]
    have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨by apply PAHomeo.ext; decide, by decide, by decide, by decide, by decide⟩

/-- Exact `shiftX` on a `BoxedSegSLP` (scales `[lo, hi]` by `2^d`, adding ONLY `+1` `.shift` rule to `core`!). -/
def BoxedSegSLP.shiftX (d : Int) (B : BoxedSegSLP) : BoxedSegSLP where
  lo := B.lo.scale d
  hi := B.hi.scale d
  hlt := by rw [DyadPos.cmp_scale]; exact B.hlt
  core := {
    rules := B.core.rules ++ [.shift B.core.root d 0]
    wf := fun i hi => by
      by_cases h1 : i < B.core.rules.length
      · rw [List.getElem_append_left h1]; exact B.core.wf i h1
      · have heq : i = B.core.rules.length := by simp at hi; omega
        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
        simp [SegRule.wf]; exact B.core.hroot
    root := B.core.rules.length
    hroot := by simp
  }
  hw := by
    have hwf' : SegRulesWF (B.core.rules ++ [.shift B.core.root d 0]) := fun i hi => by
      by_cases h1 : i < B.core.rules.length
      · rw [List.getElem_append_left h1]; exact B.core.wf i h1
      · have heq : i = B.core.rules.length := by simp at hi; omega
        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
        simp [SegRule.wf]; exact B.core.hroot
    have hg : (B.core.rules ++ [.shift B.core.root d 0])[B.core.rules.length]? = some (.shift B.core.root d 0) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    change segsOptWidth (expandRule (B.core.rules ++ [.shift B.core.root d 0]) B.core.rules.length) = _
    rw [expandRule_eq_of_getElem? hwf' hg]; dsimp only
    rw [expandRule_append_prefix B.core.wf _ B.core.root B.core.hroot]
    change segsOptWidth (shiftSegs d 0 B.core.expand) = _
    rw [segsOptWidth_shiftSegs, B.hw]
    simp only [optScalePos, DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt B.hlt) d]
  hh := by
    have hwf' : SegRulesWF (B.core.rules ++ [.shift B.core.root d 0]) := fun i hi => by
      by_cases h1 : i < B.core.rules.length
      · rw [List.getElem_append_left h1]; exact B.core.wf i h1
      · have heq : i = B.core.rules.length := by simp at hi; omega
        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
        simp [SegRule.wf]; exact B.core.hroot
    have hg : (B.core.rules ++ [.shift B.core.root d 0])[B.core.rules.length]? = some (.shift B.core.root d 0) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    change segsOptHeight (expandRule (B.core.rules ++ [.shift B.core.root d 0]) B.core.rules.length) = _
    rw [expandRule_eq_of_getElem? hwf' hg]; dsimp only
    rw [expandRule_append_prefix B.core.wf _ B.core.root B.core.hroot]
    change segsOptHeight (shiftSegs d 0 B.core.expand) = _
    rw [segsOptHeight_shiftSegs, B.hh]
    simp only [Int.add_zero, optScalePos, DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt B.hlt) d]

theorem BoxedSegSLP.shiftX_spec (d : Int) (B : BoxedSegSLP) :
    (B.shiftX d).toPA = B.toPA.shiftX d ∧
    (B.shiftX d).core.size = B.core.size + 1 ∧
    (B.shiftX d).core.maxReps = B.core.maxReps ∧
    (B.shiftX d).toSegSLP.size = B.core.size + 3 ∧
    (B.shiftX d).toSegSLP.maxReps = B.core.maxReps := by
  have hexp_core : (B.shiftX d).core.expand = shiftSegs d 0 B.core.expand := by
    have hwf' : SegRulesWF (B.core.rules ++ [.shift B.core.root d 0]) := (B.shiftX d).core.wf
    unfold SegSLP.expand BoxedSegSLP.shiftX; dsimp only
    have hg : (B.core.rules ++ [.shift B.core.root d 0])[B.core.rules.length]? = some (.shift B.core.root d 0) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [expandRule_eq_of_getElem? hwf' hg]; dsimp only
    rw [expandRule_append_prefix B.core.wf _ B.core.root B.core.hroot]
  have hto : (B.shiftX d).toPA = B.toPA.shiftX d := by
    apply theorem_pa_ext_of_evalPt; intro x
    rw [theorem_pa_shiftX_evalPt]
    unfold BoxedSegSLP.toPA SegSLP.toPA PAHomeo.evalPt; dsimp only
    rw [theorem_evalPtAux_simplifySegs, theorem_evalPtAux_simplifySegs,
        (B.shiftX d).toSegSLP_expand, B.toSegSLP_expand, hexp_core]
    change evalPtAux (shiftSegs d 0 (⟨B.lo, 0⟩ :: B.core.expand)) x none = _
    exact evalPtAux_shiftSegs_zero_slope d (⟨B.lo, 0⟩ :: B.core.expand) x none
  have hmr : (B.shiftX d).core.maxReps = B.core.maxReps := by
    unfold BoxedSegSLP.shiftX SegSLP.maxReps; dsimp only
    rw [foldl_max_append_one]
    change max B.core.maxReps 1 = B.core.maxReps
    have hge := foldl_max_ge B.core.rules 1; unfold SegSLP.maxReps; omega
  have htmr : (B.shiftX d).toSegSLP.maxReps = B.core.maxReps := by
    unfold BoxedSegSLP.toSegSLP SegSLP.maxReps; dsimp only
    rw [foldl_max_append_one]
    change max (B.shiftX d).core.maxReps 1 = B.core.maxReps
    rw [hmr]; have hge := foldl_max_ge B.core.rules 1; unfold SegSLP.maxReps; omega
  exact ⟨hto, by simp [BoxedSegSLP.shiftX, SegSLP.size], hmr,
         by simp [BoxedSegSLP.toSegSLP, BoxedSegSLP.shiftX, SegSLP.size], htmr⟩

/-- **`[机证]` PILLAR 1C HEADLINE #1 — CONSTANT-SIZE `SegSLP` & `O(k)` `DetPolyRAM` FOR ALL `wMid^n`, `wA^n`, `wMid^{2^k}`, `wA^{2^k}`!**
    Even though `wMid^{2^k}` and `wA^{2^k}` have **exponentially many raw pieces `2 · 2^k + 5`**,
    their hierarchical `SegSLP` size stays **STRICTLY CONSTANT (`≤ 20` / `≤ 21` rules)** for ALL `k : Nat`,
    with verified `DetPolyRAM` point evaluation in `O(k)` steps! -/
theorem theorem_compSegSLP_self_pow_const :
    (∀ n, 1 ≤ n → ∃ G : SegSLP, G.toPA = paPow wMid n ∧ G.size ≤ 20 ∧ G.maxReps ≤ n) ∧
    (∀ n, 1 ≤ n → ∃ G : SegSLP, G.toPA = paPow wA n ∧ G.size ≤ 21 ∧ G.maxReps ≤ n) ∧
    (∀ k : Nat, ∃ G : SegSLP, G.toPA = iterSq wMid k ∧ G.size ≤ 20 ∧ G.maxReps ≤ 2 ^ k ∧
      G.totalEvalSteps ≤ 80 * (k + 3) + 1) ∧
    (∀ k : Nat, ∃ G : SegSLP, G.toPA = iterSq wA k ∧ G.size ≤ 21 ∧ G.maxReps ≤ 2 ^ k ∧
      G.totalEvalSteps ≤ 84 * (k + 3) + 1) := by
  have hlog2 : ∀ k : Nat, log2Nat (2 ^ k + 1) ≤ k + 1 := by
    intro k
    have hlt : 2 ^ k + 1 < 2 ^ (k + 1) + 1 := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
    have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
    have hm := log2Nat_mono hle
    have hpow : ∀ j : Nat, log2Nat (2 ^ j) = j := by
      intro j; induction j with
      | zero => exact log2Nat_one
      | succ j ih =>
        have hge : 2 ≤ 2 ^ (j + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
        rw [log2Nat_step hge, show 2 ^ (j + 1) / 2 = 2 ^ j by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by omega), ih]
        omega
    rw [hpow (k + 1)] at hm; exact hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have h := wMidPowBoxed_spec n hn
    exact ⟨(wMidPowBoxed n hn).toSegSLP, h.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro n hn
    have h := wMidPowBoxed_spec n hn
    have hs := BoxedSegSLP.shiftX_spec (-3) (wMidPowBoxed n hn)
    refine ⟨((wMidPowBoxed n hn).shiftX (-3)).toSegSLP, ?_, by omega, by omega⟩
    change ((wMidPowBoxed n hn).shiftX (-3)).toPA = paPow wA n
    unfold wA; rw [hs.1, h.1, ← theorem_pa_shiftX_pow]
  · intro k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h := wMidPowBoxed_spec (2 ^ k) hpos
    let G := (wMidPowBoxed (2 ^ k) hpos).toSegSLP
    have hGsz : G.size ≤ 20 := h.2.2.2.1
    have hGmr : G.maxReps ≤ 2 ^ k := h.2.2.2.2
    have hcost := theorem_evalSegSLP_polyram_cost G
    have hlm := Nat.le_trans (log2Nat_mono (show G.maxReps + 1 ≤ 2 ^ k + 1 by omega)) (hlog2 k)
    have hmul : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) ≤ 4 * 20 * (k + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hGsz) (by omega)
    refine ⟨G, by rw [iterSq_eq_paPow]; exact h.1, hGsz, hGmr, by omega⟩
  · intro k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h := wMidPowBoxed_spec (2 ^ k) hpos
    have hs := BoxedSegSLP.shiftX_spec (-3) (wMidPowBoxed (2 ^ k) hpos)
    let G := ((wMidPowBoxed (2 ^ k) hpos).shiftX (-3)).toSegSLP
    have hGsz : G.size ≤ 21 := by change ((wMidPowBoxed (2 ^ k) hpos).shiftX (-3)).toSegSLP.size ≤ 21; omega
    have hGmr : G.maxReps ≤ 2 ^ k := by change ((wMidPowBoxed (2 ^ k) hpos).shiftX (-3)).toSegSLP.maxReps ≤ 2 ^ k; omega
    have hcost := theorem_evalSegSLP_polyram_cost G
    have hlm := Nat.le_trans (log2Nat_mono (show G.maxReps + 1 ≤ 2 ^ k + 1 by omega)) (hlog2 k)
    have hmul : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) ≤ 4 * 21 * (k + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hGsz) (by omega)
    refine ⟨G, ?_, hGsz, hGmr, by omega⟩
    change ((wMidPowBoxed (2 ^ k) hpos).shiftX (-3)).toPA = iterSq wA k
    unfold wA; rw [iterSq_eq_paPow, hs.1, h.1, ← theorem_pa_shiftX_pow]

/-- Exact sorted disjoint-support list `[(L^{3(m-1)}(wA))^{e_{m-1}}, ..., (L^{0}(wA))^{e_0}]`
    for ANY list of positive exponents `es`! -/
def utUADisjointChainAux : Nat → (es : List Nat) → (∀ e ∈ es, 1 ≤ e) → List BoxedSegSLP
  | _, [], _ => []
  | j, e :: rest, hpos =>
    let b := (wMidPowBoxed e (hpos e (List.Mem.head _))).shiftX (-3 - 3 * (j : Int))
    utUADisjointChainAux (j + 1) rest (fun x hx => hpos x (List.Mem.tail _ hx)) ++ [b]

def utUADisjointProduct : Nat → List Nat → PAHomeo
  | _, [] => PAHomeo.id
  | j, e :: rest => PAHomeo.comp (utUADisjointProduct (j + 1) rest) (paPow (wA.shiftX (-3 * (j : Int))) e)

theorem foldCompPA_append (a b : List BoxedSegSLP) :
    foldCompPA (a ++ b) = PAHomeo.comp (foldCompPA a) (foldCompPA b) := by
  induction a with
  | nil =>
    change foldCompPA b = PAHomeo.comp PAHomeo.id (foldCompPA b)
    apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl
  | cons x xs ih =>
    change PAHomeo.comp x.toPA (foldCompPA (xs ++ b)) =
           PAHomeo.comp (PAHomeo.comp x.toPA (foldCompPA xs)) (foldCompPA b)
    rw [ih, theorem_pa_comp_assoc]

theorem sumCoreSizes_append (a b : List BoxedSegSLP) :
    sumCoreSizes (a ++ b) = sumCoreSizes a + sumCoreSizes b := by
  induction a with
  | nil => simp [sumCoreSizes]
  | cons x xs ih => simp [sumCoreSizes, ih, Nat.add_assoc]

theorem disjointBoxChain_snoc (xs : List BoxedSegSLP) (B : BoxedSegSLP) :
    DisjointBoxChain xs →
    (∀ last, xs.getLast? = some last → last.hi.cmp B.lo ≠ .gt) →
    DisjointBoxChain (xs ++ [B]) := by
  intro hch; induction hch with
  | nil => intro _; exact .single B
  | single A =>
    intro h
    exact .cons A B [] (h A rfl) (.single B)
  | cons A C rest hdisj htail ih =>
    intro h
    have hlast : (A :: C :: rest).getLast? = (C :: rest).getLast? := by
      simp [List.getLast?_cons_cons]
    exact .cons A C (rest ++ [B]) hdisj (ih (fun last hl => h last (by rw [hlast]; exact hl)))

theorem getLast?_snoc {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa using ih

/-- **`[机证]` PILLAR 1C HEADLINE #2 — `O(m)` EXPONENT-INDEPENDENT `SegSLP` FOR `50D`'s `{L^{3j}(wA)}^{e_j}` COMMUTING FAMILY!**
    For ANY `m` positive exponents `e_0, ..., e_{m-1} ≥ 1` (including exponentially huge `e_j = 2^{k_j}`!),
    the product `∏_{j=0}^{m-1} (L^{3j}(wA))^{e_j}` has a constructive `SegSLP` of size `≤ 22 * m + 2 = O(m)`
    COMPLETELY INDEPENDENT OF THE EXPONENTS `e_j`! -/
theorem theorem_utUA_disjoint_family_segslp (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e) :
    ∃ G : SegSLP,
      G.toPA = utUADisjointProduct 0 es ∧
      G.size ≤ 22 * es.length + 2 := by
  have haux : ∀ (j : Nat) (l : List Nat) (hp : ∀ e ∈ l, 1 ≤ e),
      let bs := utUADisjointChainAux j l hp
      DisjointBoxChain bs ∧
      bs.length = l.length ∧
      sumCoreSizes bs ≤ 19 * l.length ∧
      foldCompPA bs = utUADisjointProduct j l ∧
      (∀ last, bs.getLast? = some last → last.hi = dyPow2 (-2 - 3 * (j : Int))) := by
    intro j l; induction l generalizing j with
    | nil =>
      intro hp; exact ⟨.nil, rfl, by simp [utUADisjointChainAux, sumCoreSizes], rfl, fun _ h => by cases h⟩
    | cons e rest ih =>
      intro hp
      have hrec := ih (j + 1) (fun x hx => hp x (List.Mem.tail _ hx))
      rcases hrec with ⟨hch, hlen, hsum, hpa, hlast⟩
      let b := (wMidPowBoxed e (hp e (List.Mem.head _))).shiftX (-3 - 3 * (j : Int))
      have hb_lo : b.lo = dyPow2 (-5 - 3 * (j : Int)) := by
        unfold b BoxedSegSLP.shiftX wMidPowBoxed
        split <;> (dsimp only [dyPow2_scale]; congr 1; omega)
      have hb_hi : b.hi = dyPow2 (-2 - 3 * (j : Int)) := by
        unfold b BoxedSegSLP.shiftX wMidPowBoxed
        split <;> (dsimp only [dyPow2_scale]; congr 1; omega)
      have hch' : DisjointBoxChain (utUADisjointChainAux (j + 1) rest _ ++ [b]) :=
        disjointBoxChain_snoc _ b hch (fun last hl => by
          rw [hlast last hl, hb_lo]
          have heq : (-2 : Int) - 3 * ((j + 1 : Nat) : Int) = -5 - 3 * (j : Int) := by omega
          rw [heq, DyadPos.cmp_self_eq]; intro c; cases c)
      have hb_sz : b.core.size ≤ 19 := by
        have h1 := (wMidPowBoxed_spec e (hp e (List.Mem.head _))).2.1
        have h2 := (BoxedSegSLP.shiftX_spec (-3 - 3 * (j : Int)) (wMidPowBoxed e (hp e (List.Mem.head _)))).2.1
        change b.core.size = _ at h2; omega
      have hb_pa : b.toPA = paPow (wA.shiftX (-3 * (j : Int))) e := by
        have h1 := (wMidPowBoxed_spec e (hp e (List.Mem.head _))).1
        have h2 := (BoxedSegSLP.shiftX_spec (-3 - 3 * (j : Int)) (wMidPowBoxed e (hp e (List.Mem.head _)))).1
        change b.toPA = _ at h2
        rw [h2, h1, ← theorem_pa_shiftX_pow]
        congr 1; apply theorem_pa_ext_of_evalPt; intro x
        unfold wA
        rw [theorem_pa_shiftX_evalPt, theorem_pa_shiftX_evalPt, theorem_pa_shiftX_evalPt,
            DyadPos.scale_add_exp, DyadPos.scale_add_exp]
        have e1 : -(-3 * (j : Int)) + -(-3 : Int) = -(-3 - 3 * (j : Int)) := by omega
        have e2 : (-3 : Int) + -3 * (j : Int) = -3 - 3 * (j : Int) := by omega
        rw [e1, e2]
      refine ⟨hch', by simp [utUADisjointChainAux, hlen], ?_, ?_, ?_⟩
      · unfold utUADisjointChainAux; rw [sumCoreSizes_append]
        change sumCoreSizes (utUADisjointChainAux (j + 1) rest _) + (b.core.size + 0) ≤ 19 * (rest.length + 1)
        omega
      · unfold utUADisjointChainAux utUADisjointProduct
        rw [foldCompPA_append, hpa]
        change PAHomeo.comp (utUADisjointProduct (j + 1) rest) (PAHomeo.comp b.toPA PAHomeo.id) = _
        rw [theorem_pa_comp_id_right, hb_pa]
      · intro last hl
        unfold utUADisjointChainAux at hl
        rw [getLast?_snoc] at hl
        cases hl; exact hb_hi
  obtain ⟨hch, hlen, hsum, hpa, _⟩ := haux 0 es hpos
  obtain ⟨G, hGpa, hGsz, _⟩ := theorem_compSegSLP_disjoint_chain_linear _ hch
  exact ⟨G, hGpa.trans hpa, by omega⟩

/-- Exact non-`[F,F]` factorization `wMid = xGen · (xGen⁻¹ · wMid)` giving a valid `QuotDeriv` for `wMid`,
    its linear tower `wMidChainDeriv n` (mirroring `direct_utUA^n(KI_3)`!), and iterated-squaring tree `wMidSqDeriv k`! -/
def wMidDeriv : QuotDeriv :=
  .cat (.base PAHomeo.xGen (Or.inl (by decide))) (.base (PAHomeo.comp PAHomeo.xGen.inv wMid) (Or.inl (by decide)))

theorem wMidDeriv_eval : wMidDeriv.eval = wMid := by
  apply PAHomeo.ext; decide

def wMidChainDeriv : Nat → QuotDeriv
  | 0 => .base PAHomeo.id (Or.inr rfl)
  | 1 => wMidDeriv
  | n + 2 => .cat (wMidChainDeriv (n + 1)) wMidDeriv

def wMidSqDeriv : Nat → QuotDeriv
  | 0 => wMidDeriv
  | k + 1 => .cat (wMidSqDeriv k) (wMidSqDeriv k)

theorem wMidChainDeriv_eval (n : Nat) : (wMidChainDeriv n).eval = paPow wMid n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      change wMidDeriv.eval = PAHomeo.comp PAHomeo.id wMid
      rw [wMidDeriv_eval]
      apply PAHomeo.ext; decide
    | succ m =>
      change PAHomeo.comp (wMidChainDeriv (m + 1)).eval wMidDeriv.eval = PAHomeo.comp (paPow wMid (m + 1)) wMid
      rw [ih, wMidDeriv_eval]

theorem wMidSqDeriv_eval (k : Nat) : (wMidSqDeriv k).eval = iterSq wMid k := by
  induction k with
  | zero => exact wMidDeriv_eval
  | succ k ih =>
    change PAHomeo.comp (wMidSqDeriv k).eval (wMidSqDeriv k).eval = PAHomeo.comp (iterSq wMid k) (iterSq wMid k)
    rw [ih]

theorem paPow_wMid_abZero (n : Nat) : (paPow wMid n).ab = abZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (PAHomeo.comp (paPow wMid n) wMid).ab = abZero
    have h1 : HasIntDelta (paPow wMid n) := by
      cases n with
      | zero => exact ⟨0, DyadInt.eqv_refl _⟩
      | succ m =>
        have hbox := (wMidPowBoxed (m + 1) (by omega)).hasIntDelta_and_abZero.1
        rwa [(wMidPowBoxed_spec (m + 1) (by omega)).1] at hbox
    have h2 : HasIntDelta wMid := by
      have hbox := (wMidPowBoxed 1 (by omega)).hasIntDelta_and_abZero.1
      have h1w : paPow wMid 1 = wMid := by apply PAHomeo.ext; decide
      rwa [(wMidPowBoxed_spec 1 (by omega)).1, h1w] at hbox
    have hc := (hasIntDelta_comp h1 h2).2
    rw [hc, ih, show wMid.ab = abZero by decide]; rfl

theorem paPow_wMid_pieces (n : Nat) (hn : 1 ≤ n) : (paPow wMid n).pieces = 2 * n + 5 := by
  by_cases h2 : 2 ≤ n
  · rw [theorem_wMidPow_eq_paPow n h2]; exact wMidPowPA_pieces n h2
  · have hn1 : n = 1 := by omega
    subst hn1; decide

/-- **`[机证]` PILLAR 1C HEADLINE #3 — FORMAL `dd_amp_quot` RAW-VS-`SegSLP` SEPARATION ON `wMid^n` & `wMid^{2^k}`!**
    Mirrors our exact Python audit separation on `direct_utUA^n(KI_3)` (`dd_amp_quot_raw = Ω(n)`) & `C_2^k utUA`:
    1. Under raw `rawPieceMeasure`, `(wMidChainDeriv n).ddAmpM rawPieceMeasure ≥ n - 1` (`Ω(n)` linear blowup!),
       and `(wMidSqDeriv k).ddAmpM rawPieceMeasure ≥ k` with exponential raw pieces `2 · 2^k + 5`;
    2. Under `SegSLP`, EVERY power `wMid^n` (`n ≥ 1`) and `wMid^{2^k}` has CONSTANT grammar size `HasSegSlpBound _ 20`,
       and ANY `CompMeasure` `M` stabilizing after index `N` (`∀ m ≥ N, M.mu (paPow wMid (m + 1)) ≤ M.mu (paPow wMid m)`)
       achieves CONSTANT `(wMidChainDeriv n).ddAmpM M ≤ N + 1` (`O(1)`) for ALL `n`! -/
theorem theorem_linear_dd_raw_vs_const_dd_segslp :
    (∀ n, 1 ≤ n → n - 1 ≤ (wMidChainDeriv n).ddAmpM rawPieceMeasure ∧ (paPow wMid n).pieces = 2 * n + 5) ∧
    (∀ k : Nat, k ≤ (wMidSqDeriv k).ddAmpM rawPieceMeasure ∧ (iterSq wMid k).pieces = 2 * 2 ^ k + 5) ∧
    (∀ n, 1 ≤ n → HasSegSlpBound (paPow wMid n) 20) ∧
    (∀ k : Nat, HasSegSlpBound (iterSq wMid k) 20) ∧
    (∀ (M : CompMeasure) (N : Nat),
      (∀ m, N ≤ m → M.mu (paPow wMid (m + 1)) ≤ M.mu (paPow wMid m)) →
      ∀ n, (wMidChainDeriv n).ddAmpM M ≤ N + wMidDeriv.ddAmpM M) := by
  have hraw_chain : ∀ n, 1 ≤ n → n - 1 ≤ (wMidChainDeriv n).ddAmpM rawPieceMeasure := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero => omega
      | succ m =>
        have hprev := ih (by omega)
        unfold wMidChainDeriv QuotDeriv.ddAmpM
        rw [wMidChainDeriv_eval (m + 1), wMidDeriv_eval]
        have hcomp : PAHomeo.comp (paPow wMid (m + 1)) wMid = paPow wMid (m + 2) := rfl
        rw [hcomp]
        have hab : (paPow wMid (m + 2)).ab = abZero := paPow_wMid_abZero (m + 2)
        have hlt : max (rawPieceMeasure.mu (paPow wMid (m + 1))) (rawPieceMeasure.mu wMid) <
                   rawPieceMeasure.mu (paPow wMid (m + 2)) := by
          change max (paPow wMid (m + 1)).pieces wMid.pieces < (paPow wMid (m + 2)).pieces
          rw [paPow_wMid_pieces (m + 1) (by omega), paPow_wMid_pieces (m + 2) (by omega),
              show wMid.pieces = 7 by decide]
          omega
        rw [if_pos ⟨hab, hlt⟩]; omega
  have hraw_sq : ∀ k : Nat, k ≤ (wMidSqDeriv k).ddAmpM rawPieceMeasure := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      unfold wMidSqDeriv QuotDeriv.ddAmpM
      rw [wMidSqDeriv_eval k]
      have hcomp : PAHomeo.comp (iterSq wMid k) (iterSq wMid k) = iterSq wMid (k + 1) := rfl
      rw [hcomp, iterSq_eq_paPow wMid k, iterSq_eq_paPow wMid (k + 1)]
      have hab : (paPow wMid (2 ^ (k + 1))).ab = abZero := paPow_wMid_abZero _
      have hlt : max (rawPieceMeasure.mu (paPow wMid (2 ^ k))) (rawPieceMeasure.mu (paPow wMid (2 ^ k))) <
                 rawPieceMeasure.mu (paPow wMid (2 ^ (k + 1))) := by
        change max (paPow wMid (2 ^ k)).pieces (paPow wMid (2 ^ k)).pieces < (paPow wMid (2 ^ (k + 1))).pieces
        have hp1 := Nat.one_le_pow k 2 (by omega)
        have hp2 := Nat.one_le_pow (k + 1) 2 (by omega)
        rw [paPow_wMid_pieces (2 ^ k) hp1, paPow_wMid_pieces (2 ^ (k + 1)) hp2, Nat.pow_succ]
        omega
      rw [if_pos ⟨hab, hlt⟩]; omega
  refine ⟨fun n hn => ⟨hraw_chain n hn, paPow_wMid_pieces n hn⟩,
          fun k => ⟨hraw_sq k, by rw [iterSq_eq_paPow]; exact paPow_wMid_pieces (2 ^ k) (Nat.one_le_pow k 2 (by omega))⟩,
          fun n hn => let ⟨G, hpa, hsz, _⟩ := theorem_compSegSLP_self_pow_const.1 n hn; ⟨G, hpa, hsz⟩,
          fun k => let ⟨G, hpa, hsz, _, _⟩ := theorem_compSegSLP_self_pow_const.2.2.1 k; ⟨G, hpa, hsz⟩, ?_⟩
  intro M N hstab n
  have hlin : ∀ t, (wMidChainDeriv (t + 1)).ddAmpM M ≤ t + wMidDeriv.ddAmpM M := by
    intro t; induction t with
    | zero => simp [wMidChainDeriv]
    | succ t iht =>
      change (let out := PAHomeo.comp (wMidChainDeriv (t + 1)).eval wMidDeriv.eval
              let m := max ((wMidChainDeriv (t + 1)).ddAmpM M) (wMidDeriv.ddAmpM M)
              if out.ab = abZero ∧ max (M.mu (wMidChainDeriv (t + 1)).eval) (M.mu wMidDeriv.eval) < M.mu out then m + 1 else m) ≤
             (t + 1) + wMidDeriv.ddAmpM M
      dsimp only; split <;> omega
  induction n with
  | zero => simp [wMidChainDeriv, QuotDeriv.ddAmpM]
  | succ n ih =>
    cases n with
    | zero => simp [wMidChainDeriv]
    | succ m =>
      by_cases hmN : N ≤ m + 1
      · change (let out := PAHomeo.comp (wMidChainDeriv (m + 1)).eval wMidDeriv.eval
                let mm := max ((wMidChainDeriv (m + 1)).ddAmpM M) (wMidDeriv.ddAmpM M)
                if out.ab = abZero ∧ max (M.mu (wMidChainDeriv (m + 1)).eval) (M.mu wMidDeriv.eval) < M.mu out then mm + 1 else mm) ≤
               N + wMidDeriv.ddAmpM M
        dsimp only
        rw [wMidChainDeriv_eval (m + 1), wMidDeriv_eval]
        have hcomp : PAHomeo.comp (paPow wMid (m + 1)) wMid = paPow wMid (m + 2) := rfl
        rw [hcomp]
        have hle : M.mu (paPow wMid (m + 2)) ≤ M.mu (paPow wMid (m + 1)) := hstab (m + 1) hmN
        have hnot : ¬ ((paPow wMid (m + 2)).ab = abZero ∧
                       max (M.mu (paPow wMid (m + 1))) (M.mu wMid) < M.mu (paPow wMid (m + 2))) := by
          intro ⟨_, hlt⟩; omega
        rw [if_neg hnot]; omega
      · have := hlin (m + 1); omega

/-! ## Part 2 (Pillar 2): Exact `LS10FusedNet` (`fast_path=false`) Pure-Kernel Execution &
    `utDirectUA3KI3` `LS10_SqFF ≥ 1` Certification + Highway #2 Survival Capstone (`[机证]`) -/

def xGenSegs : List Seg := PAHomeo.xGen.segs
def xInvSegs : List Seg := PAHomeo.xInv.segs

def segsInv (w : List Seg) : List Seg := simplifySegs (invSegs w)
def segsLift (w : List Seg) : List Seg := simplifySegs (⟨DyadPos.one, 0⟩ :: w)
def segsComp (h g : List Seg) : List Seg := simplifySegs (compAux h g)
def segsEval (w : List Seg) (x : DyadPos) : DyadPos := evalPtAux w x none
def segsAb (w : List Seg) : ABDrift := (headSlope w, (segsDelta w).toFloorInt)

def isFFNonTrivSegs (w : List Seg) : Bool :=
  Nat.ble 3 w.length && (segsAb w == abZero)

def segsShift : Nat → List Seg
  | 0 => []
  | k + 1 => segsComp (segsShift k) xInvSegs

def ls10BetaSegs (w : List Seg) : List Seg :=
  match DyadPos.cmp (segsEval w DyadPos.one) DyadPos.one with
  | .gt => segsComp (segsLift w) xGenSegs
  | _ => segsComp xGenSegs w

/-- Closed UTLC terms (de Bruijn indices) used to witness `LS10_SqFF ≥ 1`! -/
inductive UTTerm where
  | var (i : Nat)
  | lam (body : UTTerm)
  | app (f a : UTTerm)
  deriving DecidableEq

def UTTerm.isClosedAt (depth : Nat) : UTTerm → Bool
  | .var i => Nat.blt i depth
  | .lam b => b.isClosedAt (depth + 1)
  | .app f a => f.isClosedAt depth && a.isClosedAt depth

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utS : UTTerm := .lam (.app (.var 0) (.lam (.var 1)))
def utSwap1 : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utUA : UTTerm := .lam (.app (.app (.app utD utS) (.app utSwap1 (.var 0))) utI)
def utKI3 : UTTerm := .app (.lam (.app (.lam (.app (.lam utI) utI)) utI)) utI
def utDirectUA3KI3 : UTTerm := .app utUA (.app utUA (.app utUA utKI3))

/-- Exact 6-tag `LS10FusedNet` (`fast_path=false`, exact `S8S10` wire semantics) in pure kernel Lean! -/
inductive LS10Tag where
  | L | A | P | N | ep | en
  deriving DecidableEq

inductive LS10PortKind where
  | root
  | nd (i : Nat)
  | sk (i : Nat)
  deriving DecidableEq

abbrev LS10Port := LS10PortKind × Nat
abbrev LS10Arc := LS10Port × LS10Port × List Seg

structure LS10Node where
  id : Nat
  tag : LS10Tag
  wire : List Seg
  deriving DecidableEq

structure LS10Net where
  nid : Nat
  nodes : List LS10Node
  mates : List LS10Arc
  todo : List (Nat × Nat)
  allSqFF : Nat
  evalSqFF : Nat
  sqWires : List (List Seg × List Seg)
  deriving DecidableEq

def isPosTag : LS10Tag → Bool
  | .L | .P | .ep => true
  | _ => false

def auxPols : LS10Tag → List Bool
  | .L => [true, false]
  | .A => [false, true]
  | .P => [false, false]
  | .N => [true, true]
  | .ep | .en => []

def isSkPort (p : LS10Port) : Bool :=
  match p.1 with | .sk _ => true | _ => false

def ls10LookupNode : List LS10Node → Nat → Option LS10Node
  | [], _ => none
  | nd :: rest, i => if nd.id == i then some nd else ls10LookupNode rest i

def ls10LookupMate : List LS10Arc → LS10Port → Option (LS10Port × List Seg)
  | [], _ => none
  | (a, b, w) :: rest, p => if a == p then some (b, w) else ls10LookupMate rest p

def ls10CompileRawGo :
    UTTerm → Nat → Nat → List LS10Node → List LS10Arc →
    LS10Port × List (Nat × LS10Port × Nat) × Nat × Nat × List LS10Node × List LS10Arc
  | .var i, nid, fresh, nodes, arcs =>
    let p : LS10Port := (.sk fresh, 0)
    (p, [(i, p, 0)], nid, fresh + 1, nodes, arcs)
  | .lam b, nid, fresh, nodes, arcs =>
    let (bp, vs, nid1, fresh1, nodes1, arcs1) := ls10CompileRawGo b nid fresh nodes arcs
    let li := nid1
    let nodes2 := ⟨li, .L, []⟩ :: nodes1
    let arcs2 := ((.nd li, 2), bp, []) :: arcs1
    let vs2 := (vs.filter (fun e => e.1 != 0)).map (fun (j, p, h) => (j - 1, p, h + 1))
    match vs.find? (fun e => e.1 == 0) with
    | some (_, vp, k) =>
      let arcs3 := ((.nd li, 1), vp, segsShift k) :: arcs2
      ((.nd li, 0), vs2, nid1 + 1, fresh1, nodes2, arcs3)
    | none =>
      let ei := nid1 + 1
      let nodes3 := ⟨ei, .en, []⟩ :: nodes2
      let arcs3 := ((.nd li, 1), (.nd ei, 0), []) :: arcs2
      ((.nd li, 0), vs2, nid1 + 2, fresh1, nodes3, arcs3)
  | .app f a, nid, fresh, nodes, arcs =>
    let (fp, vf, nid1, fresh1, nodes1, arcs1) := ls10CompileRawGo f nid fresh nodes arcs
    let (ap, va, nid2, fresh2, nodes2, arcs2) := ls10CompileRawGo a nid1 fresh1 nodes1 arcs1
    let ai := nid2
    let nodes3 := ⟨ai, .A, []⟩ :: nodes2
    let arcs3 := ((.nd ai, 0), fp, []) :: ((.nd ai, 1), ap, []) :: arcs2
    let vfOnly := vf.filter (fun e => !(va.any (fun ea => ea.1 == e.1)))
    let (vsFin, nidC, nodesC, arcsC) :=
      va.foldl
        (fun (acc : List (Nat × LS10Port × Nat) × Nat × List LS10Node × List LS10Arc) (e : Nat × LS10Port × Nat) =>
          let (vsAcc, nidCur, nodesCur, arcsCur) := acc
          let (j, p, k) := e
          match vf.find? (fun ef => ef.1 == j) with
          | some (_, q, h) =>
            let di := nidCur
            let nodesCur' := ⟨di, .N, segsShift j⟩ :: nodesCur
            let arcsCur' := ((.nd di, 1), q, segsShift h) :: ((.nd di, 2), p, segsShift k) :: arcsCur
            ((j, (.nd di, 0), 0) :: vsAcc, nidCur + 1, nodesCur', arcsCur')
          | none =>
            ((j, p, k) :: vsAcc, nidCur, nodesCur, arcsCur))
        (vfOnly, nid2 + 1, nodes3, arcs3)
    ((.nd ai, 2), vsFin, nidC, fresh2, nodesC, arcsC)

def ls10CompileRaw (t : UTTerm) : LS10Net × List LS10Arc :=
  let (rp, _, nid, _, nodes, arcs) := ls10CompileRawGo t 0 0 [] []
  let arcs' := ((.root, 0), rp, []) :: arcs
  (⟨nid, nodes, [], [], 0, 0, []⟩, arcs')

def ls10BuildAdj (arcs : List LS10Arc) : List LS10Arc :=
  arcs.foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, segsInv w) :: adj) []

def ls10LinkPorts (net : LS10Net) (a b : LS10Port) (w : List Seg) : LS10Net :=
  if a == b then net
  else
    let mates' := (a, b, w) :: (b, a, segsInv w) :: net.mates
    let todo' :=
      match a, b with
      | (.nd i, 0), (.nd j, 0) =>
        match ls10LookupNode net.nodes i with
        | some ni => net.todo ++ [if isPosTag ni.tag then (i, j) else (j, i)]
        | none => net.todo
      | _, _ => net.todo
    { net with mates := mates', todo := todo' }

def ls10SpliceWalk :
    Nat → List LS10Arc → LS10Port → LS10Port → List Seg → Nat → List (List Seg × List Seg) →
    LS10Port × List Seg × Nat × List (List Seg × List Seg)
  | 0, _, _, cur, w, sqInc, newSq => (cur, w, sqInc, newSq)
  | fuel + 1, adj, prev, cur, w, sqInc, newSq =>
    if !isSkPort cur then (cur, w, sqInc, newSq)
    else
      match adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => (cur, w, sqInc, newSq)
      | some (_, dst, v) =>
        let wOut := segsComp w v
        if w == v && isFFNonTrivSegs w && Nat.blt w.length wOut.length then
          ls10SpliceWalk fuel adj cur dst wOut (sqInc + 1) (newSq ++ [(w, wOut)])
        else
          ls10SpliceWalk fuel adj cur dst wOut sqInc newSq

def ls10SpliceStep (adj : List LS10Arc) (net : LS10Net) (st : LS10Arc) : LS10Net :=
  let (a, cur0, w0) := st
  match ls10LookupMate net.mates a with
  | some _ => net
  | none =>
    let (curF, wF, sqInc, newSq) := ls10SpliceWalk (adj.length + 1) adj a cur0 w0 0 []
    let net2 := { net with allSqFF := net.allSqFF + sqInc, sqWires := newSq ++ net.sqWires }
    ls10LinkPorts net2 a curF wF

def ls10SpliceList (adj : List LS10Arc) (net : LS10Net) (starts : List LS10Arc) : LS10Net :=
  starts.foldl (ls10SpliceStep adj) net

theorem ls10SpliceList_append (adj : List LS10Arc) (net : LS10Net) (xs ys : List LS10Arc) :
    ls10SpliceList adj net (xs ++ ys) = ls10SpliceList adj (ls10SpliceList adj net xs) ys :=
  List.foldl_append

def ls10SpliceArcs (net : LS10Net) (arcs : List LS10Arc) (compileMode : Bool) : LS10Net :=
  let (direct, sockArcs) :=
    if compileMode then ([], arcs)
    else (arcs.filter (fun e => !isSkPort e.1 && !isSkPort e.2.1),
          arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1))
  let cur := direct.foldl (fun n (a, b, w) => ls10LinkPorts n a b w) net
  let adj := ls10BuildAdj sockArcs
  let starts := adj.filter (fun e => !isSkPort e.1)
  ls10SpliceList adj cur starts

def ls10CompileNet (t : UTTerm) : LS10Net :=
  let (net0, arcs0) := ls10CompileRaw t
  ls10SpliceArcs net0 arcs0 true

def isTrackedSq (sqWires : List (List Seg × List Seg)) (w : List Seg) : Bool :=
  let wi := segsInv w
  sqWires.any (fun (_, wo) => wo == w || wo == wi)

def ls10LiftAuxOne (i j x k : Nat) (mates arcs : List LS10Arc) : List LS10Arc × List LS10Arc :=
  let pk : LS10Port := (.nd x, k)
  match ls10LookupMate mates pk with
  | none => (mates, arcs)
  | some (yh, v) =>
    let mates' := mates.filter (fun e => e.1 != pk && e.1 != yh)
    let dst : LS10Port :=
      match yh with
      | (.nd yid, yslot) => if yid == i || yid == j then (.sk yid, yslot) else yh
      | _ => yh
    (mates', ((.sk x, k), dst, v) :: arcs)

def ls10LiftAux (i j x : Nat) (tag : LS10Tag) (mates arcs : List LS10Arc) : List LS10Arc × List LS10Arc :=
  match auxPols tag with
  | [] => (mates, arcs)
  | _ =>
    let (m1, a1) := ls10LiftAuxOne i j x 1 mates arcs
    ls10LiftAuxOne i j x 2 m1 a1

def ls10FirePair (net : LS10Net) (i j : Nat) (todoRest : List (Nat × Nat)) : Option LS10Net :=
  match ls10LookupNode net.nodes i, ls10LookupNode net.nodes j, ls10LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.wire
    let b := nj.tag; let wb := nj.wire
    let nodes0 := net.nodes.filter (fun nd => nd.id != i && nd.id != j)
    let mates0 := net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))
    let (mates1, arcs1) := ls10LiftAux i j i a mates0 []
    let (mates2, arcs) := ls10LiftAux i j j b mates1 arcs1
    let l1 : LS10Port := (.sk i, 1); let l2 : LS10Port := (.sk i, 2)
    let r1 : LS10Port := (.sk j, 1); let r2 : LS10Port := (.sk j, 2)
    let evInc := if a != .ep && b != .en && isTrackedSq net.sqWires w then 1 else 0
    let base : LS10Net :=
      { net with nodes := nodes0, mates := mates2, todo := todoRest, evalSqFF := net.evalSqFF + evInc }
    if a == .ep || b == .en then
      let ends := if a == .ep then [r1, r2] else [l1, l2]
      let pols := if a == .ep then auxPols b else auxPols a
      let (niC, nds, acs) :=
        (List.zip ends pols).foldl
          (fun (acc : Nat × List LS10Node × List LS10Arc) (epPair : LS10Port × Bool) =>
            let (nc, ns, as0) := acc
            let (endP, pol) := epPair
            let tg : LS10Tag := if pol then .ep else .en
            (nc + 1, ⟨nc, tg, []⟩ :: ns, (endP, (.nd nc, 0), []) :: as0))
          (base.nid, base.nodes, arcs)
      some (ls10SpliceArcs { base with nid := niC, nodes := nds } acs false)
    else if a == .L && b == .A then
      let v := ls10BetaSegs w
      some (ls10SpliceArcs base ((l1, r1, v) :: (l2, r2, v) :: arcs) false)
    else if a == .P && b == .N then
      if segsEval w (segsEval wa DyadPos.one) == segsEval wb DyadPos.one then
        some (ls10SpliceArcs base ((l1, r1, w) :: (l2, r2, w) :: arcs) false)
      else
        let u := segsComp wb (segsInv w)
        let v := segsComp wa w
        let c0 := base.nid
        let nds := ⟨c0+3, .P, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .N, u⟩ :: ⟨c0, .N, u⟩ :: base.nodes
        let acs :=
          [(l1, (.nd c0, 0), []), (l2, (.nd (c0+1), 0), []),
           ((.nd (c0+2), 0), r1, []), ((.nd (c0+3), 0), r2, []),
           ((.nd c0, 1), (.nd (c0+2), 1), w), ((.nd c0, 2), (.nd (c0+3), 1), w),
           ((.nd (c0+1), 1), (.nd (c0+2), 2), w), ((.nd (c0+1), 2), (.nd (c0+3), 2), w)] ++ arcs
        some (ls10SpliceArcs { base with nid := c0 + 4, nodes := nds } acs false)
    else if a == .P && b == .A then
      let v := segsComp wa w
      let c0 := base.nid
      let nds := ⟨c0+3, .P, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .A, []⟩ :: ⟨c0, .A, []⟩ :: base.nodes
      let acs :=
        [(l1, (.nd c0, 0), w), (l2, (.nd (c0+1), 0), w),
         ((.nd (c0+2), 0), r1, []), ((.nd (c0+3), 0), r2, []),
         ((.nd c0, 1), (.nd (c0+2), 1), []), ((.nd c0, 2), (.nd (c0+3), 1), []),
         ((.nd (c0+1), 1), (.nd (c0+2), 2), []), ((.nd (c0+1), 2), (.nd (c0+3), 2), [])] ++ arcs
      some (ls10SpliceArcs { base with nid := c0 + 4, nodes := nds } acs false)
    else if a == .L && b == .N then
      let v := segsComp xInvSegs (segsLift (segsComp wb (segsInv w)))
      let c0 := base.nid
      let nds := ⟨c0+3, .N, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .L, []⟩ :: ⟨c0, .L, []⟩ :: base.nodes
      let acs :=
        [((.nd c0, 0), r1, w), ((.nd (c0+1), 0), r2, w),
         (l1, (.nd (c0+2), 0), []), (l2, (.nd (c0+3), 0), []),
         ((.nd (c0+2), 1), (.nd c0, 1), []), ((.nd (c0+2), 2), (.nd (c0+1), 1), []),
         ((.nd (c0+3), 1), (.nd c0, 2), []), ((.nd (c0+3), 2), (.nd (c0+1), 2), [])] ++ arcs
      some (ls10SpliceArcs { base with nid := c0 + 4, nodes := nds } acs false)
    else none
  | _, _, _ => none

def ls10StepExact (net : LS10Net) : Option LS10Net :=
  match net.todo with
  | [] => none
  | (i, j) :: rest => ls10FirePair net i j rest

def ls10RunExact : Nat → LS10Net → Option LS10Net
  | 0, net => some net
  | n + 1, net =>
    match ls10StepExact net with
    | none => none
    | some net' => ls10RunExact n net'

theorem ls10RunExact_add (m n : Nat) (net mid : LS10Net)
    (hm : ls10RunExact m net = some mid) :
    ls10RunExact (m + n) net = ls10RunExact n mid := by
  induction m generalizing net with
  | zero => simp only [Nat.zero_add]; cases hm; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    unfold ls10RunExact at hm
    conv => lhs; unfold ls10RunExact
    cases hs : ls10StepExact net with
    | none => rw [hs] at hm; cases hm
    | some net' => rw [hs] at hm; exact ih net' hm

def ckUA3_net0 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[],[],0,0,[]⟩
def ckUA3_arcs0 : List (LS10Port × LS10Port × List Seg) := [((.root,0),(.nd 66,2),[]),((.nd 66,0),(.nd 16,0),[]),((.nd 66,1),(.nd 65,2),[]),((.nd 65,0),(.nd 33,0),[]),((.nd 65,1),(.nd 64,2),[]),((.nd 64,0),(.nd 50,0),[]),((.nd 64,1),(.nd 63,2),[]),((.nd 63,0),(.nd 60,0),[]),((.nd 63,1),(.nd 62,0),[]),((.nd 62,1),(.sk 27,0),[]),((.nd 62,2),(.sk 27,0),[]),((.nd 60,1),(.nd 61,0),[]),((.nd 60,2),(.nd 59,2),[]),((.nd 59,0),(.nd 56,0),[]),((.nd 59,1),(.nd 58,0),[]),((.nd 58,1),(.sk 26,0),[]),((.nd 58,2),(.sk 26,0),[]),((.nd 56,1),(.nd 57,0),[]),((.nd 56,2),(.nd 55,2),[]),((.nd 55,0),(.nd 52,0),[]),((.nd 55,1),(.nd 54,0),[]),((.nd 54,1),(.sk 25,0),[]),((.nd 54,2),(.sk 25,0),[]),((.nd 52,1),(.nd 53,0),[]),((.nd 52,2),(.nd 51,0),[]),((.nd 51,1),(.sk 24,0),[]),((.nd 51,2),(.sk 24,0),[]),((.nd 50,1),(.sk 22,0),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,1),(.sk 23,0),[]),((.nd 48,2),(.sk 23,0),[]),((.nd 47,0),(.nd 42,2),[]),((.nd 47,1),(.nd 46,2),[]),((.nd 46,0),(.nd 45,0),[]),((.nd 46,1),(.sk 22,0),[]),((.nd 45,1),(.sk 21,0),xInvSegs),((.nd 45,2),(.nd 44,0),[]),((.nd 44,1),(.sk 20,0),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,0),(.sk 20,0),[]),((.nd 43,1),(.sk 21,0),[]),((.nd 42,0),(.nd 36,0),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 40,1),(.sk 18,0),[]),((.nd 40,2),(.sk 19,0),xInvSegs),((.nd 39,0),(.sk 18,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 37,2),(.sk 19,0),[]),((.nd 36,1),(.nd 35,0),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 35,1),(.sk 16,0),[]),((.nd 35,2),(.sk 17,0),[]),((.nd 34,0),(.sk 16,0),[]),((.nd 34,1),(.sk 17,0),[]),((.nd 33,1),(.sk 14,0),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,1),(.sk 15,0),[]),((.nd 31,2),(.sk 15,0),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 29,1),(.sk 14,0),[]),((.nd 28,1),(.sk 13,0),xInvSegs),((.nd 28,2),(.nd 27,0),[]),((.nd 27,1),(.sk 12,0),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,0),(.sk 12,0),[]),((.nd 26,1),(.sk 13,0),[]),((.nd 25,0),(.nd 19,0),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 23,1),(.sk 10,0),[]),((.nd 23,2),(.sk 11,0),xInvSegs),((.nd 22,0),(.sk 10,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 20,2),(.sk 11,0),[]),((.nd 19,1),(.nd 18,0),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 18,1),(.sk 8,0),[]),((.nd 18,2),(.sk 9,0),[]),((.nd 17,0),(.sk 8,0),[]),((.nd 17,1),(.sk 9,0),[]),((.nd 16,1),(.sk 6,0),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,1),(.sk 7,0),[]),((.nd 14,2),(.sk 7,0),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 12,1),(.sk 6,0),[]),((.nd 11,1),(.sk 5,0),xInvSegs),((.nd 11,2),(.nd 10,0),[]),((.nd 10,1),(.sk 4,0),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,0),(.sk 4,0),[]),((.nd 9,1),(.sk 5,0),[]),((.nd 8,0),(.nd 2,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 6,1),(.sk 2,0),[]),((.nd 6,2),(.sk 3,0),xInvSegs),((.nd 5,0),(.sk 2,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 3,2),(.sk 3,0),[]),((.nd 2,1),(.nd 1,0),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 1,1),(.sk 0,0),[]),((.nd 1,2),(.sk 1,0),[]),((.nd 0,0),(.sk 0,0),[]),((.nd 0,1),(.sk 1,0),[])]
def ckUA3_adj : List (LS10Port × LS10Port × List Seg) := [((.nd 0,1),(.sk 1,0),[]),((.sk 1,0),(.nd 0,1),[]),((.nd 0,0),(.sk 0,0),[]),((.sk 0,0),(.nd 0,0),[]),((.nd 1,2),(.sk 1,0),[]),((.sk 1,0),(.nd 1,2),[]),((.nd 1,1),(.sk 0,0),[]),((.sk 0,0),(.nd 1,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 3,2),(.sk 3,0),[]),((.sk 3,0),(.nd 3,2),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 5,0),(.sk 2,0),[]),((.sk 2,0),(.nd 5,0),[]),((.nd 6,2),(.sk 3,0),xInvSegs),((.sk 3,0),(.nd 6,2),xGenSegs),((.nd 6,1),(.sk 2,0),[]),((.sk 2,0),(.nd 6,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 9,1),(.sk 5,0),[]),((.sk 5,0),(.nd 9,1),[]),((.nd 9,0),(.sk 4,0),[]),((.sk 4,0),(.nd 9,0),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 10,1),(.sk 4,0),[]),((.sk 4,0),(.nd 10,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 11,1),(.sk 5,0),xInvSegs),((.sk 5,0),(.nd 11,1),xGenSegs),((.nd 12,1),(.sk 6,0),[]),((.sk 6,0),(.nd 12,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 14,2),(.sk 7,0),[]),((.sk 7,0),(.nd 14,2),[]),((.nd 14,1),(.sk 7,0),[]),((.sk 7,0),(.nd 14,1),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 16,1),(.sk 6,0),[]),((.sk 6,0),(.nd 16,1),[]),((.nd 17,1),(.sk 9,0),[]),((.sk 9,0),(.nd 17,1),[]),((.nd 17,0),(.sk 8,0),[]),((.sk 8,0),(.nd 17,0),[]),((.nd 18,2),(.sk 9,0),[]),((.sk 9,0),(.nd 18,2),[]),((.nd 18,1),(.sk 8,0),[]),((.sk 8,0),(.nd 18,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 20,2),(.sk 11,0),[]),((.sk 11,0),(.nd 20,2),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 22,0),(.sk 10,0),[]),((.sk 10,0),(.nd 22,0),[]),((.nd 23,2),(.sk 11,0),xInvSegs),((.sk 11,0),(.nd 23,2),xGenSegs),((.nd 23,1),(.sk 10,0),[]),((.sk 10,0),(.nd 23,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 26,1),(.sk 13,0),[]),((.sk 13,0),(.nd 26,1),[]),((.nd 26,0),(.sk 12,0),[]),((.sk 12,0),(.nd 26,0),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 27,1),(.sk 12,0),[]),((.sk 12,0),(.nd 27,1),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 28,1),(.sk 13,0),xInvSegs),((.sk 13,0),(.nd 28,1),xGenSegs),((.nd 29,1),(.sk 14,0),[]),((.sk 14,0),(.nd 29,1),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 31,2),(.sk 15,0),[]),((.sk 15,0),(.nd 31,2),[]),((.nd 31,1),(.sk 15,0),[]),((.sk 15,0),(.nd 31,1),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 33,1),(.sk 14,0),[]),((.sk 14,0),(.nd 33,1),[]),((.nd 34,1),(.sk 17,0),[]),((.sk 17,0),(.nd 34,1),[]),((.nd 34,0),(.sk 16,0),[]),((.sk 16,0),(.nd 34,0),[]),((.nd 35,2),(.sk 17,0),[]),((.sk 17,0),(.nd 35,2),[]),((.nd 35,1),(.sk 16,0),[]),((.sk 16,0),(.nd 35,1),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 34,2),(.nd 36,2),[]),((.nd 36,1),(.nd 35,0),[]),((.nd 35,0),(.nd 36,1),[]),((.nd 37,2),(.sk 19,0),[]),((.sk 19,0),(.nd 37,2),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 39,0),(.sk 18,0),[]),((.sk 18,0),(.nd 39,0),[]),((.nd 40,2),(.sk 19,0),xInvSegs),((.sk 19,0),(.nd 40,2),xGenSegs),((.nd 40,1),(.sk 18,0),[]),((.sk 18,0),(.nd 40,1),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,0),(.nd 42,1),[]),((.nd 42,0),(.nd 36,0),[]),((.nd 36,0),(.nd 42,0),[]),((.nd 43,1),(.sk 21,0),[]),((.sk 21,0),(.nd 43,1),[]),((.nd 43,0),(.sk 20,0),[]),((.sk 20,0),(.nd 43,0),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 44,1),(.sk 20,0),[]),((.sk 20,0),(.nd 44,1),[]),((.nd 45,2),(.nd 44,0),[]),((.nd 44,0),(.nd 45,2),[]),((.nd 45,1),(.sk 21,0),xInvSegs),((.sk 21,0),(.nd 45,1),xGenSegs),((.nd 46,1),(.sk 22,0),[]),((.sk 22,0),(.nd 46,1),[]),((.nd 46,0),(.nd 45,0),[]),((.nd 45,0),(.nd 46,0),[]),((.nd 47,1),(.nd 46,2),[]),((.nd 46,2),(.nd 47,1),[]),((.nd 47,0),(.nd 42,2),[]),((.nd 42,2),(.nd 47,0),[]),((.nd 48,2),(.sk 23,0),[]),((.sk 23,0),(.nd 48,2),[]),((.nd 48,1),(.sk 23,0),[]),((.sk 23,0),(.nd 48,1),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,2),(.nd 50,2),[]),((.nd 50,1),(.sk 22,0),[]),((.sk 22,0),(.nd 50,1),[]),((.nd 51,2),(.sk 24,0),[]),((.sk 24,0),(.nd 51,2),[]),((.nd 51,1),(.sk 24,0),[]),((.sk 24,0),(.nd 51,1),[]),((.nd 52,2),(.nd 51,0),[]),((.nd 51,0),(.nd 52,2),[]),((.nd 52,1),(.nd 53,0),[]),((.nd 53,0),(.nd 52,1),[]),((.nd 54,2),(.sk 25,0),[]),((.sk 25,0),(.nd 54,2),[]),((.nd 54,1),(.sk 25,0),[]),((.sk 25,0),(.nd 54,1),[]),((.nd 55,1),(.nd 54,0),[]),((.nd 54,0),(.nd 55,1),[]),((.nd 55,0),(.nd 52,0),[]),((.nd 52,0),(.nd 55,0),[]),((.nd 56,2),(.nd 55,2),[]),((.nd 55,2),(.nd 56,2),[]),((.nd 56,1),(.nd 57,0),[]),((.nd 57,0),(.nd 56,1),[]),((.nd 58,2),(.sk 26,0),[]),((.sk 26,0),(.nd 58,2),[]),((.nd 58,1),(.sk 26,0),[]),((.sk 26,0),(.nd 58,1),[]),((.nd 59,1),(.nd 58,0),[]),((.nd 58,0),(.nd 59,1),[]),((.nd 59,0),(.nd 56,0),[]),((.nd 56,0),(.nd 59,0),[]),((.nd 60,2),(.nd 59,2),[]),((.nd 59,2),(.nd 60,2),[]),((.nd 60,1),(.nd 61,0),[]),((.nd 61,0),(.nd 60,1),[]),((.nd 62,2),(.sk 27,0),[]),((.sk 27,0),(.nd 62,2),[]),((.nd 62,1),(.sk 27,0),[]),((.sk 27,0),(.nd 62,1),[]),((.nd 63,1),(.nd 62,0),[]),((.nd 62,0),(.nd 63,1),[]),((.nd 63,0),(.nd 60,0),[]),((.nd 60,0),(.nd 63,0),[]),((.nd 64,1),(.nd 63,2),[]),((.nd 63,2),(.nd 64,1),[]),((.nd 64,0),(.nd 50,0),[]),((.nd 50,0),(.nd 64,0),[]),((.nd 65,1),(.nd 64,2),[]),((.nd 64,2),(.nd 65,1),[]),((.nd 65,0),(.nd 33,0),[]),((.nd 33,0),(.nd 65,0),[]),((.nd 66,1),(.nd 65,2),[]),((.nd 65,2),(.nd 66,1),[]),((.nd 66,0),(.nd 16,0),[]),((.nd 16,0),(.nd 66,0),[]),((.root,0),(.nd 66,2),[]),((.nd 66,2),(.root,0),[])]
def ckUA3_starts : List (LS10Port × LS10Port × List Seg) := [((.nd 0,1),(.sk 1,0),[]),((.nd 0,0),(.sk 0,0),[]),((.nd 1,2),(.sk 1,0),[]),((.nd 1,1),(.sk 0,0),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 3,2),(.sk 3,0),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 5,0),(.sk 2,0),[]),((.nd 6,2),(.sk 3,0),xInvSegs),((.nd 6,1),(.sk 2,0),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 9,1),(.sk 5,0),[]),((.nd 9,0),(.sk 4,0),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 10,1),(.sk 4,0),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 11,1),(.sk 5,0),xInvSegs),((.nd 12,1),(.sk 6,0),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 14,2),(.sk 7,0),[]),((.nd 14,1),(.sk 7,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 16,1),(.sk 6,0),[]),((.nd 17,1),(.sk 9,0),[]),((.nd 17,0),(.sk 8,0),[]),((.nd 18,2),(.sk 9,0),[]),((.nd 18,1),(.sk 8,0),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 20,2),(.sk 11,0),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 22,0),(.sk 10,0),[]),((.nd 23,2),(.sk 11,0),xInvSegs),((.nd 23,1),(.sk 10,0),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 26,1),(.sk 13,0),[]),((.nd 26,0),(.sk 12,0),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 27,1),(.sk 12,0),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 28,1),(.sk 13,0),xInvSegs),((.nd 29,1),(.sk 14,0),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 31,2),(.sk 15,0),[]),((.nd 31,1),(.sk 15,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 33,1),(.sk 14,0),[]),((.nd 34,1),(.sk 17,0),[]),((.nd 34,0),(.sk 16,0),[]),((.nd 35,2),(.sk 17,0),[]),((.nd 35,1),(.sk 16,0),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 34,2),(.nd 36,2),[]),((.nd 36,1),(.nd 35,0),[]),((.nd 35,0),(.nd 36,1),[]),((.nd 37,2),(.sk 19,0),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 39,0),(.sk 18,0),[]),((.nd 40,2),(.sk 19,0),xInvSegs),((.nd 40,1),(.sk 18,0),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,0),(.nd 42,1),[]),((.nd 42,0),(.nd 36,0),[]),((.nd 36,0),(.nd 42,0),[]),((.nd 43,1),(.sk 21,0),[]),((.nd 43,0),(.sk 20,0),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 44,1),(.sk 20,0),[]),((.nd 45,2),(.nd 44,0),[]),((.nd 44,0),(.nd 45,2),[]),((.nd 45,1),(.sk 21,0),xInvSegs),((.nd 46,1),(.sk 22,0),[]),((.nd 46,0),(.nd 45,0),[]),((.nd 45,0),(.nd 46,0),[]),((.nd 47,1),(.nd 46,2),[]),((.nd 46,2),(.nd 47,1),[]),((.nd 47,0),(.nd 42,2),[]),((.nd 42,2),(.nd 47,0),[]),((.nd 48,2),(.sk 23,0),[]),((.nd 48,1),(.sk 23,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,2),(.nd 50,2),[]),((.nd 50,1),(.sk 22,0),[]),((.nd 51,2),(.sk 24,0),[]),((.nd 51,1),(.sk 24,0),[]),((.nd 52,2),(.nd 51,0),[]),((.nd 51,0),(.nd 52,2),[]),((.nd 52,1),(.nd 53,0),[]),((.nd 53,0),(.nd 52,1),[]),((.nd 54,2),(.sk 25,0),[]),((.nd 54,1),(.sk 25,0),[]),((.nd 55,1),(.nd 54,0),[]),((.nd 54,0),(.nd 55,1),[]),((.nd 55,0),(.nd 52,0),[]),((.nd 52,0),(.nd 55,0),[]),((.nd 56,2),(.nd 55,2),[]),((.nd 55,2),(.nd 56,2),[]),((.nd 56,1),(.nd 57,0),[]),((.nd 57,0),(.nd 56,1),[]),((.nd 58,2),(.sk 26,0),[]),((.nd 58,1),(.sk 26,0),[]),((.nd 59,1),(.nd 58,0),[]),((.nd 58,0),(.nd 59,1),[]),((.nd 59,0),(.nd 56,0),[]),((.nd 56,0),(.nd 59,0),[]),((.nd 60,2),(.nd 59,2),[]),((.nd 59,2),(.nd 60,2),[]),((.nd 60,1),(.nd 61,0),[]),((.nd 61,0),(.nd 60,1),[]),((.nd 62,2),(.sk 27,0),[]),((.nd 62,1),(.sk 27,0),[]),((.nd 63,1),(.nd 62,0),[]),((.nd 62,0),(.nd 63,1),[]),((.nd 63,0),(.nd 60,0),[]),((.nd 60,0),(.nd 63,0),[]),((.nd 64,1),(.nd 63,2),[]),((.nd 63,2),(.nd 64,1),[]),((.nd 64,0),(.nd 50,0),[]),((.nd 50,0),(.nd 64,0),[]),((.nd 65,1),(.nd 64,2),[]),((.nd 64,2),(.nd 65,1),[]),((.nd 65,0),(.nd 33,0),[]),((.nd 33,0),(.nd 65,0),[]),((.nd 66,1),(.nd 65,2),[]),((.nd 65,2),(.nd 66,1),[]),((.nd 66,0),(.nd 16,0),[]),((.nd 16,0),(.nd 66,0),[]),((.root,0),(.nd 66,2),[]),((.nd 66,2),(.root,0),[])]
def ckUA3_spl1 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8)],0,0,[]⟩
def ckUA3_spl2 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 12,1),(.nd 16,1),[]),((.nd 16,1),(.nd 12,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8),(11,12)],0,0,[]⟩
def ckUA3_spl3 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 29,1),(.nd 33,1),[]),((.nd 33,1),(.nd 29,1),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 26,1),(.nd 28,1),xGenSegs),((.nd 28,1),(.nd 26,1),xInvSegs),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 12,1),(.nd 16,1),[]),((.nd 16,1),(.nd 12,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8),(11,12),(19,25),(28,29)],0,0,[]⟩
def ckUA3_spl4 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 45,2),(.nd 44,0),[]),((.nd 44,0),(.nd 45,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 43,1),(.nd 45,1),xGenSegs),((.nd 45,1),(.nd 43,1),xInvSegs),((.nd 42,0),(.nd 36,0),[]),((.nd 36,0),(.nd 42,0),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,0),(.nd 42,1),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 39,0),(.nd 40,1),[]),((.nd 40,1),(.nd 39,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 37,2),(.nd 40,2),xGenSegs),((.nd 40,2),(.nd 37,2),xInvSegs),((.nd 36,1),(.nd 35,0),[]),((.nd 35,0),(.nd 36,1),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 34,2),(.nd 36,2),[]),((.nd 34,0),(.nd 35,1),[]),((.nd 35,1),(.nd 34,0),[]),((.nd 34,1),(.nd 35,2),[]),((.nd 35,2),(.nd 34,1),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 29,1),(.nd 33,1),[]),((.nd 33,1),(.nd 29,1),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 26,1),(.nd 28,1),xGenSegs),((.nd 28,1),(.nd 26,1),xInvSegs),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 12,1),(.nd 16,1),[]),((.nd 16,1),(.nd 12,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8),(11,12),(19,25),(28,29),(36,42)],0,0,[]⟩
def ckUA3_spl5 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 56,1),(.nd 57,0),[]),((.nd 57,0),(.nd 56,1),[]),((.nd 56,2),(.nd 55,2),[]),((.nd 55,2),(.nd 56,2),[]),((.nd 55,0),(.nd 52,0),[]),((.nd 52,0),(.nd 55,0),[]),((.nd 55,1),(.nd 54,0),[]),((.nd 54,0),(.nd 55,1),[]),((.nd 54,2),(.nd 54,1),[]),((.nd 54,1),(.nd 54,2),[]),((.nd 52,1),(.nd 53,0),[]),((.nd 53,0),(.nd 52,1),[]),((.nd 52,2),(.nd 51,0),[]),((.nd 51,0),(.nd 52,2),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,2),(.nd 50,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 47,0),(.nd 42,2),[]),((.nd 42,2),(.nd 47,0),[]),((.nd 47,1),(.nd 46,2),[]),((.nd 46,2),(.nd 47,1),[]),((.nd 46,0),(.nd 45,0),[]),((.nd 45,0),(.nd 46,0),[]),((.nd 46,1),(.nd 50,1),[]),((.nd 50,1),(.nd 46,1),[]),((.nd 45,2),(.nd 44,0),[]),((.nd 44,0),(.nd 45,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 43,1),(.nd 45,1),xGenSegs),((.nd 45,1),(.nd 43,1),xInvSegs),((.nd 42,0),(.nd 36,0),[]),((.nd 36,0),(.nd 42,0),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,0),(.nd 42,1),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 39,0),(.nd 40,1),[]),((.nd 40,1),(.nd 39,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 37,2),(.nd 40,2),xGenSegs),((.nd 40,2),(.nd 37,2),xInvSegs),((.nd 36,1),(.nd 35,0),[]),((.nd 35,0),(.nd 36,1),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 34,2),(.nd 36,2),[]),((.nd 34,0),(.nd 35,1),[]),((.nd 35,1),(.nd 34,0),[]),((.nd 34,1),(.nd 35,2),[]),((.nd 35,2),(.nd 34,1),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 29,1),(.nd 33,1),[]),((.nd 33,1),(.nd 29,1),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 26,1),(.nd 28,1),xGenSegs),((.nd 28,1),(.nd 26,1),xInvSegs),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 12,1),(.nd 16,1),[]),((.nd 16,1),(.nd 12,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8),(11,12),(19,25),(28,29),(36,42),(45,46),(52,55)],0,0,[]⟩
def ckUA3_spl6 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨59,.A,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨56,.L,[]⟩,⟨55,.A,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨52,.L,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨46,.A,[]⟩,⟨45,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨42,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨36,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨29,.A,[]⟩,⟨28,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨25,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨19,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨12,.A,[]⟩,⟨11,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨8,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨2,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.root,0),(.nd 66,2),[]),((.nd 66,2),(.root,0),[]),((.nd 66,0),(.nd 16,0),[]),((.nd 16,0),(.nd 66,0),[]),((.nd 66,1),(.nd 65,2),[]),((.nd 65,2),(.nd 66,1),[]),((.nd 65,0),(.nd 33,0),[]),((.nd 33,0),(.nd 65,0),[]),((.nd 65,1),(.nd 64,2),[]),((.nd 64,2),(.nd 65,1),[]),((.nd 64,0),(.nd 50,0),[]),((.nd 50,0),(.nd 64,0),[]),((.nd 64,1),(.nd 63,2),[]),((.nd 63,2),(.nd 64,1),[]),((.nd 63,0),(.nd 60,0),[]),((.nd 60,0),(.nd 63,0),[]),((.nd 63,1),(.nd 62,0),[]),((.nd 62,0),(.nd 63,1),[]),((.nd 62,2),(.nd 62,1),[]),((.nd 62,1),(.nd 62,2),[]),((.nd 60,1),(.nd 61,0),[]),((.nd 61,0),(.nd 60,1),[]),((.nd 60,2),(.nd 59,2),[]),((.nd 59,2),(.nd 60,2),[]),((.nd 59,0),(.nd 56,0),[]),((.nd 56,0),(.nd 59,0),[]),((.nd 59,1),(.nd 58,0),[]),((.nd 58,0),(.nd 59,1),[]),((.nd 58,2),(.nd 58,1),[]),((.nd 58,1),(.nd 58,2),[]),((.nd 56,1),(.nd 57,0),[]),((.nd 57,0),(.nd 56,1),[]),((.nd 56,2),(.nd 55,2),[]),((.nd 55,2),(.nd 56,2),[]),((.nd 55,0),(.nd 52,0),[]),((.nd 52,0),(.nd 55,0),[]),((.nd 55,1),(.nd 54,0),[]),((.nd 54,0),(.nd 55,1),[]),((.nd 54,2),(.nd 54,1),[]),((.nd 54,1),(.nd 54,2),[]),((.nd 52,1),(.nd 53,0),[]),((.nd 53,0),(.nd 52,1),[]),((.nd 52,2),(.nd 51,0),[]),((.nd 51,0),(.nd 52,2),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,2),(.nd 50,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 47,0),(.nd 42,2),[]),((.nd 42,2),(.nd 47,0),[]),((.nd 47,1),(.nd 46,2),[]),((.nd 46,2),(.nd 47,1),[]),((.nd 46,0),(.nd 45,0),[]),((.nd 45,0),(.nd 46,0),[]),((.nd 46,1),(.nd 50,1),[]),((.nd 50,1),(.nd 46,1),[]),((.nd 45,2),(.nd 44,0),[]),((.nd 44,0),(.nd 45,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 43,1),(.nd 45,1),xGenSegs),((.nd 45,1),(.nd 43,1),xInvSegs),((.nd 42,0),(.nd 36,0),[]),((.nd 36,0),(.nd 42,0),[]),((.nd 42,1),(.nd 41,0),[]),((.nd 41,0),(.nd 42,1),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 39,0),(.nd 40,1),[]),((.nd 40,1),(.nd 39,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 37,2),(.nd 40,2),xGenSegs),((.nd 40,2),(.nd 37,2),xInvSegs),((.nd 36,1),(.nd 35,0),[]),((.nd 35,0),(.nd 36,1),[]),((.nd 36,2),(.nd 34,2),[]),((.nd 34,2),(.nd 36,2),[]),((.nd 34,0),(.nd 35,1),[]),((.nd 35,1),(.nd 34,0),[]),((.nd 34,1),(.nd 35,2),[]),((.nd 35,2),(.nd 34,1),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 30,0),(.nd 25,2),[]),((.nd 25,2),(.nd 30,0),[]),((.nd 30,1),(.nd 29,2),[]),((.nd 29,2),(.nd 30,1),[]),((.nd 29,0),(.nd 28,0),[]),((.nd 28,0),(.nd 29,0),[]),((.nd 29,1),(.nd 33,1),[]),((.nd 33,1),(.nd 29,1),[]),((.nd 28,2),(.nd 27,0),[]),((.nd 27,0),(.nd 28,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 26,1),(.nd 28,1),xGenSegs),((.nd 28,1),(.nd 26,1),xInvSegs),((.nd 25,0),(.nd 19,0),[]),((.nd 19,0),(.nd 25,0),[]),((.nd 25,1),(.nd 24,0),[]),((.nd 24,0),(.nd 25,1),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 19,1),(.nd 18,0),[]),((.nd 18,0),(.nd 19,1),[]),((.nd 19,2),(.nd 17,2),[]),((.nd 17,2),(.nd 19,2),[]),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 13,0),(.nd 8,2),[]),((.nd 8,2),(.nd 13,0),[]),((.nd 13,1),(.nd 12,2),[]),((.nd 12,2),(.nd 13,1),[]),((.nd 12,0),(.nd 11,0),[]),((.nd 11,0),(.nd 12,0),[]),((.nd 12,1),(.nd 16,1),[]),((.nd 16,1),(.nd 12,1),[]),((.nd 11,2),(.nd 10,0),[]),((.nd 10,0),(.nd 11,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 9,1),(.nd 11,1),xGenSegs),((.nd 11,1),(.nd 9,1),xInvSegs),((.nd 8,0),(.nd 2,0),[]),((.nd 2,0),(.nd 8,0),[]),((.nd 8,1),(.nd 7,0),[]),((.nd 7,0),(.nd 8,1),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 2,1),(.nd 1,0),[]),((.nd 1,0),(.nd 2,1),[]),((.nd 2,2),(.nd 0,2),[]),((.nd 0,2),(.nd 2,2),[]),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(2,8),(11,12),(19,25),(28,29),(36,42),(45,46),(52,55),(56,59),(60,63),(50,64),(33,65),(16,66)],0,0,[]⟩
def ckUA3_r1 : LS10Net := ⟨67,[⟨66,.A,[]⟩,⟨65,.A,[]⟩,⟨64,.A,[]⟩,⟨63,.A,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨60,.L,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨54,.L,[]⟩,⟨53,.en,[]⟩,⟨51,.L,[]⟩,⟨50,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨41,.L,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨35,.N,[]⟩,⟨34,.A,[]⟩,⟨33,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨24,.L,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨18,.N,[]⟩,⟨17,.A,[]⟩,⟨16,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨7,.L,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨1,.N,[]⟩,⟨0,.A,[]⟩],[((.nd 51,0),(.nd 60,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 60,2),(.nd 51,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 57,0),(.nd 58,0),xGenSegs),((.nd 58,0),(.nd 57,0),xInvSegs),((.nd 53,0),(.nd 54,0),xGenSegs),((.nd 54,0),(.nd 53,0),xInvSegs),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 43,1),(.nd 50,1),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 50,1),(.nd 43,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 34,2),(.nd 47,0),xGenSegs),((.nd 47,0),(.nd 34,2),xInvSegs),((.nd 35,0),(.nd 41,0),xGenSegs),((.nd 41,0),(.nd 35,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 26,1),(.nd 33,1),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 33,1),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 17,2),(.nd 30,0),xGenSegs),((.nd 30,0),(.nd 17,2),xInvSegs),((.nd 18,0),(.nd 24,0),xGenSegs),((.nd 24,0),(.nd 18,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 9,1),(.nd 16,1),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 16,1),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 0,2),(.nd 13,0),xGenSegs),((.nd 13,0),(.nd 0,2),xInvSegs),((.nd 1,0),(.nd 7,0),xGenSegs),((.nd 7,0),(.nd 1,0),xInvSegs),((.root,0),(.nd 66,2),[]),((.nd 66,2),(.root,0),[]),((.nd 66,0),(.nd 16,0),[]),((.nd 16,0),(.nd 66,0),[]),((.nd 66,1),(.nd 65,2),[]),((.nd 65,2),(.nd 66,1),[]),((.nd 65,0),(.nd 33,0),[]),((.nd 33,0),(.nd 65,0),[]),((.nd 65,1),(.nd 64,2),[]),((.nd 64,2),(.nd 65,1),[]),((.nd 64,0),(.nd 50,0),[]),((.nd 50,0),(.nd 64,0),[]),((.nd 64,1),(.nd 63,2),[]),((.nd 63,2),(.nd 64,1),[]),((.nd 63,0),(.nd 60,0),[]),((.nd 60,0),(.nd 63,0),[]),((.nd 63,1),(.nd 62,0),[]),((.nd 62,0),(.nd 63,1),[]),((.nd 62,2),(.nd 62,1),[]),((.nd 62,1),(.nd 62,2),[]),((.nd 60,1),(.nd 61,0),[]),((.nd 61,0),(.nd 60,1),[]),((.nd 58,2),(.nd 58,1),[]),((.nd 58,1),(.nd 58,2),[]),((.nd 54,2),(.nd 54,1),[]),((.nd 54,1),(.nd 54,2),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 50,2),(.nd 49,2),[]),((.nd 49,2),(.nd 50,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 41,1),(.nd 40,0),[]),((.nd 40,0),(.nd 41,1),[]),((.nd 41,2),(.nd 39,2),[]),((.nd 39,2),(.nd 41,2),[]),((.nd 39,0),(.nd 40,1),[]),((.nd 40,1),(.nd 39,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 37,2),(.nd 40,2),xGenSegs),((.nd 40,2),(.nd 37,2),xInvSegs),((.nd 34,0),(.nd 35,1),[]),((.nd 35,1),(.nd 34,0),[]),((.nd 34,1),(.nd 35,2),[]),((.nd 35,2),(.nd 34,1),[]),((.nd 33,2),(.nd 32,2),[]),((.nd 32,2),(.nd 33,2),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 24,1),(.nd 23,0),[]),((.nd 23,0),(.nd 24,1),[]),((.nd 24,2),(.nd 22,2),[]),((.nd 22,2),(.nd 24,2),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 17,0),(.nd 18,1),[]),((.nd 18,1),(.nd 17,0),[]),((.nd 17,1),(.nd 18,2),[]),((.nd 18,2),(.nd 17,1),[]),((.nd 16,2),(.nd 15,2),[]),((.nd 15,2),(.nd 16,2),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 7,1),(.nd 6,0),[]),((.nd 6,0),(.nd 7,1),[]),((.nd 7,2),(.nd 5,2),[]),((.nd 5,2),(.nd 7,2),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs),((.nd 0,0),(.nd 1,1),[]),((.nd 1,1),(.nd 0,0),[]),((.nd 0,1),(.nd 1,2),[]),((.nd 1,2),(.nd 0,1),[])],[(60,63),(50,64),(33,65),(16,66),(7,1),(24,18),(41,35),(54,53),(58,57)],0,0,[]⟩
def ckUA3_r2 : LS10Net := ⟨81,[⟨80,.en,[]⟩,⟨79,.ep,[]⟩,⟨78,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨77,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨76,.L,[]⟩,⟨75,.L,[]⟩,⟨74,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨73,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨72,.L,[]⟩,⟨71,.L,[]⟩,⟨70,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨69,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨68,.L,[]⟩,⟨67,.L,[]⟩,⟨62,.L,[]⟩,⟨61,.en,[]⟩,⟨58,.L,[]⟩,⟨57,.en,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨40,.N,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨34,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨23,.N,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨17,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨6,.N,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩,⟨0,.A,[]⟩],[((.nd 79,0),(.nd 80,0),[]),((.nd 80,0),(.nd 79,0),[]),((.nd 34,1),(.nd 76,0),xGenSegs),((.nd 76,0),(.nd 34,1),xInvSegs),((.nd 34,0),(.nd 75,0),xGenSegs),((.nd 75,0),(.nd 34,0),xInvSegs),((.nd 39,2),(.nd 78,0),[]),((.nd 78,0),(.nd 39,2),[]),((.nd 40,0),(.nd 77,0),[]),((.nd 77,0),(.nd 40,0),[]),((.nd 78,2),(.nd 76,2),[]),((.nd 76,2),(.nd 78,2),[]),((.nd 78,1),(.nd 75,2),[]),((.nd 75,2),(.nd 78,1),[]),((.nd 77,2),(.nd 76,1),[]),((.nd 76,1),(.nd 77,2),[]),((.nd 77,1),(.nd 75,1),[]),((.nd 75,1),(.nd 77,1),[]),((.nd 17,1),(.nd 72,0),xGenSegs),((.nd 72,0),(.nd 17,1),xInvSegs),((.nd 17,0),(.nd 71,0),xGenSegs),((.nd 71,0),(.nd 17,0),xInvSegs),((.nd 22,2),(.nd 74,0),[]),((.nd 74,0),(.nd 22,2),[]),((.nd 23,0),(.nd 73,0),[]),((.nd 73,0),(.nd 23,0),[]),((.nd 74,2),(.nd 72,2),[]),((.nd 72,2),(.nd 74,2),[]),((.nd 74,1),(.nd 71,2),[]),((.nd 71,2),(.nd 74,1),[]),((.nd 73,2),(.nd 72,1),[]),((.nd 72,1),(.nd 73,2),[]),((.nd 73,1),(.nd 71,1),[]),((.nd 71,1),(.nd 73,1),[]),((.nd 0,1),(.nd 68,0),xGenSegs),((.nd 68,0),(.nd 0,1),xInvSegs),((.nd 0,0),(.nd 67,0),xGenSegs),((.nd 67,0),(.nd 0,0),xInvSegs),((.nd 5,2),(.nd 70,0),[]),((.nd 70,0),(.nd 5,2),[]),((.nd 6,0),(.nd 69,0),[]),((.nd 69,0),(.nd 6,0),[]),((.nd 70,2),(.nd 68,2),[]),((.nd 68,2),(.nd 70,2),[]),((.nd 70,1),(.nd 67,2),[]),((.nd 67,2),(.nd 70,1),[]),((.nd 69,2),(.nd 68,1),[]),((.nd 68,1),(.nd 69,2),[]),((.nd 69,1),(.nd 67,1),[]),((.nd 67,1),(.nd 69,1),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 61,0),(.nd 62,0),xGenSegs),((.nd 62,0),(.nd 61,0),xInvSegs),((.nd 57,0),(.nd 58,0),xGenSegs),((.nd 58,0),(.nd 57,0),xInvSegs),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 34,2),(.nd 47,0),xGenSegs),((.nd 47,0),(.nd 34,2),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 17,2),(.nd 30,0),xGenSegs),((.nd 30,0),(.nd 17,2),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 0,2),(.nd 13,0),xGenSegs),((.nd 13,0),(.nd 0,2),xInvSegs),((.nd 62,2),(.nd 62,1),[]),((.nd 62,1),(.nd 62,2),[]),((.nd 58,2),(.nd 58,1),[]),((.nd 58,1),(.nd 58,2),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 39,0),(.nd 40,1),[]),((.nd 40,1),(.nd 39,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 37,2),(.nd 40,2),xGenSegs),((.nd 40,2),(.nd 37,2),xInvSegs),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 22,0),(.nd 23,1),[]),((.nd 23,1),(.nd 22,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 20,2),(.nd 23,2),xGenSegs),((.nd 23,2),(.nd 20,2),xInvSegs),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 5,0),(.nd 6,1),[]),((.nd 6,1),(.nd 5,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[]),((.nd 3,2),(.nd 6,2),xGenSegs),((.nd 6,2),(.nd 3,2),xInvSegs)],[(58,57),(62,61),(69,6),(67,0),(73,23),(71,17),(77,40),(75,34),(79,80)],0,0,[]⟩
def ckUA3_r3 : LS10Net := ⟨97,[⟨96,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨95,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨94,.N,[]⟩,⟨93,.N,[]⟩,⟨92,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨91,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨90,.N,[]⟩,⟨89,.N,[]⟩,⟨88,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨87,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨86,.N,[]⟩,⟨85,.N,[]⟩,⟨84,.en,[]⟩,⟨83,.ep,[]⟩,⟨82,.en,[]⟩,⟨81,.ep,[]⟩,⟨80,.en,[]⟩,⟨79,.ep,[]⟩,⟨78,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨76,.L,[]⟩,⟨74,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨72,.L,[]⟩,⟨70,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨68,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨39,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨22,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨5,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩],[((.nd 78,1),(.nd 47,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 47,0),(.nd 78,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 93,0),(.nd 76,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 76,0),(.nd 93,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 37,2),(.nd 96,0),xGenSegs),((.nd 96,0),(.nd 37,2),xInvSegs),((.nd 39,0),(.nd 95,0),[]),((.nd 95,0),(.nd 39,0),[]),((.nd 76,1),(.nd 94,0),[]),((.nd 94,0),(.nd 76,1),[]),((.nd 94,2),(.nd 96,2),[]),((.nd 96,2),(.nd 94,2),[]),((.nd 94,1),(.nd 95,2),[]),((.nd 95,2),(.nd 94,1),[]),((.nd 93,2),(.nd 96,1),[]),((.nd 96,1),(.nd 93,2),[]),((.nd 93,1),(.nd 95,1),[]),((.nd 95,1),(.nd 93,1),[]),((.nd 74,1),(.nd 30,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 30,0),(.nd 74,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 89,0),(.nd 72,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 72,0),(.nd 89,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 20,2),(.nd 92,0),xGenSegs),((.nd 92,0),(.nd 20,2),xInvSegs),((.nd 22,0),(.nd 91,0),[]),((.nd 91,0),(.nd 22,0),[]),((.nd 72,1),(.nd 90,0),[]),((.nd 90,0),(.nd 72,1),[]),((.nd 90,2),(.nd 92,2),[]),((.nd 92,2),(.nd 90,2),[]),((.nd 90,1),(.nd 91,2),[]),((.nd 91,2),(.nd 90,1),[]),((.nd 89,2),(.nd 92,1),[]),((.nd 92,1),(.nd 89,2),[]),((.nd 89,1),(.nd 91,1),[]),((.nd 91,1),(.nd 89,1),[]),((.nd 70,1),(.nd 13,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 13,0),(.nd 70,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 85,0),(.nd 68,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 68,0),(.nd 85,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 3,2),(.nd 88,0),xGenSegs),((.nd 88,0),(.nd 3,2),xInvSegs),((.nd 5,0),(.nd 87,0),[]),((.nd 87,0),(.nd 5,0),[]),((.nd 68,1),(.nd 86,0),[]),((.nd 86,0),(.nd 68,1),[]),((.nd 86,2),(.nd 88,2),[]),((.nd 88,2),(.nd 86,2),[]),((.nd 86,1),(.nd 87,2),[]),((.nd 87,2),(.nd 86,1),[]),((.nd 85,2),(.nd 88,1),[]),((.nd 88,1),(.nd 85,2),[]),((.nd 85,1),(.nd 87,1),[]),((.nd 87,1),(.nd 85,1),[]),((.nd 83,0),(.nd 84,0),[]),((.nd 84,0),(.nd 83,0),[]),((.nd 81,0),(.nd 82,0),[]),((.nd 82,0),(.nd 81,0),[]),((.nd 79,0),(.nd 80,0),[]),((.nd 80,0),(.nd 79,0),[]),((.nd 39,2),(.nd 78,0),[]),((.nd 78,0),(.nd 39,2),[]),((.nd 78,2),(.nd 76,2),[]),((.nd 76,2),(.nd 78,2),[]),((.nd 22,2),(.nd 74,0),[]),((.nd 74,0),(.nd 22,2),[]),((.nd 74,2),(.nd 72,2),[]),((.nd 72,2),(.nd 74,2),[]),((.nd 5,2),(.nd 70,0),[]),((.nd 70,0),(.nd 5,2),[]),((.nd 70,2),(.nd 68,2),[]),((.nd 68,2),(.nd 70,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 39,1),(.nd 37,0),[]),((.nd 37,0),(.nd 39,1),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 22,1),(.nd 20,0),[]),((.nd 20,0),(.nd 22,1),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 5,1),(.nd 3,0),[]),((.nd 3,0),(.nd 5,1),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[])],[(79,80),(81,82),(83,84),(87,5),(68,85),(91,22),(72,89),(95,39),(76,93)],0,0,[]⟩
def ckUA3_r4 : LS10Net := ⟨117,[⟨116,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨115,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨114,.A,[]⟩,⟨113,.A,[]⟩,⟨112,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨111,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨110,.L,[]⟩,⟨109,.L,[]⟩,⟨108,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨107,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨106,.A,[]⟩,⟨105,.A,[]⟩,⟨104,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨103,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨102,.L,[]⟩,⟨101,.L,[]⟩,⟨100,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨99,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨98,.A,[]⟩,⟨97,.A,[]⟩,⟨96,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨94,.N,[]⟩,⟨93,.N,[]⟩,⟨92,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨90,.N,[]⟩,⟨88,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨86,.N,[]⟩,⟨78,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨76,.L,[]⟩,⟨74,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨70,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨21,.en,[]⟩,⟨20,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨4,.en,[]⟩,⟨3,.L,[]⟩],[((.nd 78,0),(.nd 116,0),[]),((.nd 116,0),(.nd 78,0),[]),((.nd 37,0),(.nd 115,0),[]),((.nd 115,0),(.nd 37,0),[]),((.nd 94,1),(.nd 114,0),[]),((.nd 114,0),(.nd 94,1),[]),((.nd 93,1),(.nd 113,0),[]),((.nd 113,0),(.nd 93,1),[]),((.nd 114,2),(.nd 116,2),[]),((.nd 116,2),(.nd 114,2),[]),((.nd 114,1),(.nd 115,2),[]),((.nd 115,2),(.nd 114,1),[]),((.nd 113,2),(.nd 116,1),[]),((.nd 116,1),(.nd 113,2),[]),((.nd 113,1),(.nd 115,1),[]),((.nd 115,1),(.nd 113,1),[]),((.nd 92,1),(.nd 110,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 110,0),(.nd 92,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 105,0),(.nd 109,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 109,0),(.nd 105,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 74,2),(.nd 112,0),[]),((.nd 112,0),(.nd 74,2),[]),((.nd 90,0),(.nd 111,0),[]),((.nd 111,0),(.nd 90,0),[]),((.nd 112,2),(.nd 110,2),[]),((.nd 110,2),(.nd 112,2),[]),((.nd 112,1),(.nd 109,2),[]),((.nd 109,2),(.nd 112,1),[]),((.nd 111,2),(.nd 110,1),[]),((.nd 110,1),(.nd 111,2),[]),((.nd 111,1),(.nd 109,1),[]),((.nd 109,1),(.nd 111,1),[]),((.nd 74,0),(.nd 108,0),[]),((.nd 108,0),(.nd 74,0),[]),((.nd 20,0),(.nd 107,0),[]),((.nd 107,0),(.nd 20,0),[]),((.nd 90,1),(.nd 106,0),[]),((.nd 106,0),(.nd 90,1),[]),((.nd 106,2),(.nd 108,2),[]),((.nd 108,2),(.nd 106,2),[]),((.nd 106,1),(.nd 107,2),[]),((.nd 107,2),(.nd 106,1),[]),((.nd 105,2),(.nd 108,1),[]),((.nd 108,1),(.nd 105,2),[]),((.nd 105,1),(.nd 107,1),[]),((.nd 107,1),(.nd 105,1),[]),((.nd 88,1),(.nd 102,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 102,0),(.nd 88,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 97,0),(.nd 101,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 101,0),(.nd 97,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 70,2),(.nd 104,0),[]),((.nd 104,0),(.nd 70,2),[]),((.nd 86,0),(.nd 103,0),[]),((.nd 103,0),(.nd 86,0),[]),((.nd 104,2),(.nd 102,2),[]),((.nd 102,2),(.nd 104,2),[]),((.nd 104,1),(.nd 101,2),[]),((.nd 101,2),(.nd 104,1),[]),((.nd 103,2),(.nd 102,1),[]),((.nd 102,1),(.nd 103,2),[]),((.nd 103,1),(.nd 101,1),[]),((.nd 101,1),(.nd 103,1),[]),((.nd 70,0),(.nd 100,0),[]),((.nd 100,0),(.nd 70,0),[]),((.nd 3,0),(.nd 99,0),[]),((.nd 99,0),(.nd 3,0),[]),((.nd 86,1),(.nd 98,0),[]),((.nd 98,0),(.nd 86,1),[]),((.nd 98,2),(.nd 100,2),[]),((.nd 100,2),(.nd 98,2),[]),((.nd 98,1),(.nd 99,2),[]),((.nd 99,2),(.nd 98,1),[]),((.nd 97,2),(.nd 100,1),[]),((.nd 100,1),(.nd 97,2),[]),((.nd 97,1),(.nd 99,1),[]),((.nd 99,1),(.nd 97,1),[]),((.nd 78,1),(.nd 47,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 47,0),(.nd 78,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 93,0),(.nd 76,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 76,0),(.nd 93,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 37,2),(.nd 96,0),xGenSegs),((.nd 96,0),(.nd 37,2),xInvSegs),((.nd 76,1),(.nd 94,0),[]),((.nd 94,0),(.nd 76,1),[]),((.nd 94,2),(.nd 96,2),[]),((.nd 96,2),(.nd 94,2),[]),((.nd 93,2),(.nd 96,1),[]),((.nd 96,1),(.nd 93,2),[]),((.nd 74,1),(.nd 30,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 30,0),(.nd 74,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 20,2),(.nd 92,0),xGenSegs),((.nd 92,0),(.nd 20,2),xInvSegs),((.nd 90,2),(.nd 92,2),[]),((.nd 92,2),(.nd 90,2),[]),((.nd 70,1),(.nd 13,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 13,0),(.nd 70,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 3,2),(.nd 88,0),xGenSegs),((.nd 88,0),(.nd 3,2),xInvSegs),((.nd 86,2),(.nd 88,2),[]),((.nd 88,2),(.nd 86,2),[]),((.nd 78,2),(.nd 76,2),[]),((.nd 76,2),(.nd 78,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 20,1),(.nd 21,0),[]),((.nd 21,0),(.nd 20,1),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[]),((.nd 3,1),(.nd 4,0),[]),((.nd 4,0),(.nd 3,1),[])],[(76,93),(3,99),(100,70),(103,86),(101,97),(20,107),(108,74),(111,90),(109,105),(37,115),(116,78)],0,0,[]⟩
def ckUA3_r5 : LS10Net := ⟨137,[⟨136,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨135,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨134,.N,[]⟩,⟨133,.N,[]⟩,⟨132,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨131,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨130,.L,[]⟩,⟨129,.L,[]⟩,⟨128,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨127,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨126,.N,[]⟩,⟨125,.N,[]⟩,⟨124,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨123,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨122,.L,[]⟩,⟨121,.L,[]⟩,⟨120,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨119,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨118,.L,[]⟩,⟨117,.L,[]⟩,⟨116,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨115,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨114,.A,[]⟩,⟨113,.A,[]⟩,⟨112,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨110,.L,[]⟩,⟨109,.L,[]⟩,⟨106,.A,[]⟩,⟨105,.A,[]⟩,⟨104,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨102,.L,[]⟩,⟨98,.A,[]⟩,⟨96,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨94,.N,[]⟩,⟨92,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨88,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨78,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨38,.en,[]⟩,⟨37,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨21,.en,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩,⟨4,.en,[]⟩],[((.nd 92,2),(.nd 136,0),[]),((.nd 136,0),(.nd 92,2),[]),((.nd 106,0),(.nd 135,0),[]),((.nd 135,0),(.nd 106,0),[]),((.nd 110,1),(.nd 134,0),[]),((.nd 134,0),(.nd 110,1),[]),((.nd 109,1),(.nd 133,0),[]),((.nd 133,0),(.nd 109,1),[]),((.nd 134,2),(.nd 136,2),[]),((.nd 136,2),(.nd 134,2),[]),((.nd 134,1),(.nd 135,2),[]),((.nd 135,2),(.nd 134,1),[]),((.nd 133,2),(.nd 136,1),[]),((.nd 136,1),(.nd 133,2),[]),((.nd 133,1),(.nd 135,1),[]),((.nd 135,1),(.nd 133,1),[]),((.nd 106,2),(.nd 112,0),[]),((.nd 112,0),(.nd 106,2),[]),((.nd 105,2),(.nd 30,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 30,0),(.nd 105,2),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 106,1),(.nd 130,0),[]),((.nd 130,0),(.nd 106,1),[]),((.nd 105,1),(.nd 129,0),[]),((.nd 129,0),(.nd 105,1),[]),((.nd 92,0),(.nd 132,0),xInvSegs),((.nd 132,0),(.nd 92,0),xGenSegs),((.nd 21,0),(.nd 131,0),[]),((.nd 131,0),(.nd 21,0),[]),((.nd 132,2),(.nd 130,2),[]),((.nd 130,2),(.nd 132,2),[]),((.nd 132,1),(.nd 129,2),[]),((.nd 129,2),(.nd 132,1),[]),((.nd 131,2),(.nd 130,1),[]),((.nd 130,1),(.nd 131,2),[]),((.nd 131,1),(.nd 129,1),[]),((.nd 129,1),(.nd 131,1),[]),((.nd 104,1),(.nd 13,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 13,0),(.nd 104,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 125,0),(.nd 121,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 121,0),(.nd 125,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 88,2),(.nd 128,0),[]),((.nd 128,0),(.nd 88,2),[]),((.nd 98,0),(.nd 127,0),[]),((.nd 127,0),(.nd 98,0),[]),((.nd 102,1),(.nd 126,0),[]),((.nd 126,0),(.nd 102,1),[]),((.nd 126,2),(.nd 128,2),[]),((.nd 128,2),(.nd 126,2),[]),((.nd 126,1),(.nd 127,2),[]),((.nd 127,2),(.nd 126,1),[]),((.nd 125,2),(.nd 128,1),[]),((.nd 128,1),(.nd 125,2),[]),((.nd 125,1),(.nd 127,1),[]),((.nd 127,1),(.nd 125,1),[]),((.nd 98,2),(.nd 104,0),[]),((.nd 104,0),(.nd 98,2),[]),((.nd 98,1),(.nd 122,0),[]),((.nd 122,0),(.nd 98,1),[]),((.nd 88,0),(.nd 124,0),xInvSegs),((.nd 124,0),(.nd 88,0),xGenSegs),((.nd 4,0),(.nd 123,0),[]),((.nd 123,0),(.nd 4,0),[]),((.nd 124,2),(.nd 122,2),[]),((.nd 122,2),(.nd 124,2),[]),((.nd 124,1),(.nd 121,2),[]),((.nd 121,2),(.nd 124,1),[]),((.nd 123,2),(.nd 122,1),[]),((.nd 122,1),(.nd 123,2),[]),((.nd 123,1),(.nd 121,1),[]),((.nd 121,1),(.nd 123,1),[]),((.nd 96,1),(.nd 118,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 118,0),(.nd 96,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 113,0),(.nd 117,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 117,0),(.nd 113,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 78,2),(.nd 120,0),[]),((.nd 120,0),(.nd 78,2),[]),((.nd 94,0),(.nd 119,0),[]),((.nd 119,0),(.nd 94,0),[]),((.nd 120,2),(.nd 118,2),[]),((.nd 118,2),(.nd 120,2),[]),((.nd 120,1),(.nd 117,2),[]),((.nd 117,2),(.nd 120,1),[]),((.nd 119,2),(.nd 118,1),[]),((.nd 118,1),(.nd 119,2),[]),((.nd 119,1),(.nd 117,1),[]),((.nd 117,1),(.nd 119,1),[]),((.nd 78,0),(.nd 116,0),[]),((.nd 116,0),(.nd 78,0),[]),((.nd 37,0),(.nd 115,0),[]),((.nd 115,0),(.nd 37,0),[]),((.nd 94,1),(.nd 114,0),[]),((.nd 114,0),(.nd 94,1),[]),((.nd 114,2),(.nd 116,2),[]),((.nd 116,2),(.nd 114,2),[]),((.nd 114,1),(.nd 115,2),[]),((.nd 115,2),(.nd 114,1),[]),((.nd 113,2),(.nd 116,1),[]),((.nd 116,1),(.nd 113,2),[]),((.nd 113,1),(.nd 115,1),[]),((.nd 115,1),(.nd 113,1),[]),((.nd 92,1),(.nd 110,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 110,0),(.nd 92,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 105,0),(.nd 109,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 109,0),(.nd 105,0),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 112,2),(.nd 110,2),[]),((.nd 110,2),(.nd 112,2),[]),((.nd 112,1),(.nd 109,2),[]),((.nd 109,2),(.nd 112,1),[]),((.nd 88,1),(.nd 102,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 102,0),(.nd 88,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 104,2),(.nd 102,2),[]),((.nd 102,2),(.nd 104,2),[]),((.nd 78,1),(.nd 47,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 47,0),(.nd 78,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 37,2),(.nd 96,0),xGenSegs),((.nd 96,0),(.nd 37,2),xInvSegs),((.nd 94,2),(.nd 96,2),[]),((.nd 96,2),(.nd 94,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 37,1),(.nd 38,0),[]),((.nd 38,0),(.nd 37,1),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(109,105),(37,115),(116,78),(119,94),(117,113),(123,4),(88,124),(127,98),(121,125),(131,21),(92,132),(135,106)],0,0,[]⟩
def ckUA3_r6 : LS10Net := ⟨151,[⟨150,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨149,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨148,.A,[]⟩,⟨147,.A,[]⟩,⟨146,.en,[]⟩,⟨145,.en,[]⟩,⟨144,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨143,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨142,.N,[]⟩,⟨141,.N,[]⟩,⟨140,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨139,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨138,.L,[]⟩,⟨137,.L,[]⟩,⟨136,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨135,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨134,.N,[]⟩,⟨133,.N,[]⟩,⟨132,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨131,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨130,.L,[]⟩,⟨129,.L,[]⟩,⟨128,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨126,.N,[]⟩,⟨125,.N,[]⟩,⟨122,.L,[]⟩,⟨121,.L,[]⟩,⟨120,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨118,.L,[]⟩,⟨114,.A,[]⟩,⟨112,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨110,.L,[]⟩,⟨106,.A,[]⟩,⟨104,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨102,.L,[]⟩,⟨96,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨92,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨38,.en,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨21,.en,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 104,0),(.nd 150,0),[]),((.nd 150,0),(.nd 104,0),[]),((.nd 122,0),(.nd 149,0),[]),((.nd 149,0),(.nd 122,0),[]),((.nd 126,1),(.nd 148,0),[]),((.nd 148,0),(.nd 126,1),[]),((.nd 125,1),(.nd 147,0),[]),((.nd 147,0),(.nd 125,1),[]),((.nd 148,2),(.nd 150,2),[]),((.nd 150,2),(.nd 148,2),[]),((.nd 148,1),(.nd 149,2),[]),((.nd 149,2),(.nd 148,1),[]),((.nd 147,2),(.nd 150,1),[]),((.nd 150,1),(.nd 147,2),[]),((.nd 147,1),(.nd 149,1),[]),((.nd 149,1),(.nd 147,1),[]),((.nd 128,0),(.nd 122,2),xInvSegs),((.nd 122,2),(.nd 128,0),xGenSegs),((.nd 102,0),(.nd 121,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 121,2),(.nd 102,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 122,1),(.nd 146,0),[]),((.nd 146,0),(.nd 122,1),[]),((.nd 121,1),(.nd 145,0),[]),((.nd 145,0),(.nd 121,1),[]),((.nd 120,1),(.nd 47,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 47,0),(.nd 120,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 141,0),(.nd 137,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 137,0),(.nd 141,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 96,2),(.nd 144,0),[]),((.nd 144,0),(.nd 96,2),[]),((.nd 114,0),(.nd 143,0),[]),((.nd 143,0),(.nd 114,0),[]),((.nd 118,1),(.nd 142,0),[]),((.nd 142,0),(.nd 118,1),[]),((.nd 142,2),(.nd 144,2),[]),((.nd 144,2),(.nd 142,2),[]),((.nd 142,1),(.nd 143,2),[]),((.nd 143,2),(.nd 142,1),[]),((.nd 141,2),(.nd 144,1),[]),((.nd 144,1),(.nd 141,2),[]),((.nd 141,1),(.nd 143,1),[]),((.nd 143,1),(.nd 141,1),[]),((.nd 114,2),(.nd 120,0),[]),((.nd 120,0),(.nd 114,2),[]),((.nd 114,1),(.nd 138,0),[]),((.nd 138,0),(.nd 114,1),[]),((.nd 96,0),(.nd 140,0),xInvSegs),((.nd 140,0),(.nd 96,0),xGenSegs),((.nd 38,0),(.nd 139,0),[]),((.nd 139,0),(.nd 38,0),[]),((.nd 140,2),(.nd 138,2),[]),((.nd 138,2),(.nd 140,2),[]),((.nd 140,1),(.nd 137,2),[]),((.nd 137,2),(.nd 140,1),[]),((.nd 139,2),(.nd 138,1),[]),((.nd 138,1),(.nd 139,2),[]),((.nd 139,1),(.nd 137,1),[]),((.nd 137,1),(.nd 139,1),[]),((.nd 112,1),(.nd 30,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 30,0),(.nd 112,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 133,0),(.nd 129,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 129,0),(.nd 133,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 92,2),(.nd 136,0),[]),((.nd 136,0),(.nd 92,2),[]),((.nd 106,0),(.nd 135,0),[]),((.nd 135,0),(.nd 106,0),[]),((.nd 110,1),(.nd 134,0),[]),((.nd 134,0),(.nd 110,1),[]),((.nd 134,2),(.nd 136,2),[]),((.nd 136,2),(.nd 134,2),[]),((.nd 134,1),(.nd 135,2),[]),((.nd 135,2),(.nd 134,1),[]),((.nd 133,2),(.nd 136,1),[]),((.nd 136,1),(.nd 133,2),[]),((.nd 133,1),(.nd 135,1),[]),((.nd 135,1),(.nd 133,1),[]),((.nd 106,2),(.nd 112,0),[]),((.nd 112,0),(.nd 106,2),[]),((.nd 106,1),(.nd 130,0),[]),((.nd 130,0),(.nd 106,1),[]),((.nd 92,0),(.nd 132,0),xInvSegs),((.nd 132,0),(.nd 92,0),xGenSegs),((.nd 21,0),(.nd 131,0),[]),((.nd 131,0),(.nd 21,0),[]),((.nd 132,2),(.nd 130,2),[]),((.nd 130,2),(.nd 132,2),[]),((.nd 132,1),(.nd 129,2),[]),((.nd 129,2),(.nd 132,1),[]),((.nd 131,2),(.nd 130,1),[]),((.nd 130,1),(.nd 131,2),[]),((.nd 131,1),(.nd 129,1),[]),((.nd 129,1),(.nd 131,1),[]),((.nd 104,1),(.nd 13,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 13,0),(.nd 104,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 125,0),(.nd 121,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 121,0),(.nd 125,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 102,1),(.nd 126,0),[]),((.nd 126,0),(.nd 102,1),[]),((.nd 126,2),(.nd 128,2),[]),((.nd 128,2),(.nd 126,2),[]),((.nd 125,2),(.nd 128,1),[]),((.nd 128,1),(.nd 125,2),[]),((.nd 96,1),(.nd 118,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 118,0),(.nd 96,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 120,2),(.nd 118,2),[]),((.nd 118,2),(.nd 120,2),[]),((.nd 92,1),(.nd 110,0),[⟨DyadPos.one,(-2)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 110,0),(.nd 92,1),[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 112,2),(.nd 110,2),[]),((.nd 110,2),(.nd 112,2),[]),((.nd 104,2),(.nd 102,2),[]),((.nd 102,2),(.nd 104,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(121,125),(131,21),(92,132),(135,106),(129,133),(139,38),(96,140),(143,114),(137,141),(122,149),(150,104)],0,0,[]⟩
def ckUA3_r7 : LS10Net := ⟨171,[⟨170,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨169,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨168,.A,[]⟩,⟨167,.A,[]⟩,⟨166,.en,[]⟩,⟨165,.en,[]⟩,⟨164,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨163,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨162,.L,[]⟩,⟨161,.L,[]⟩,⟨160,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨159,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨158,.A,[]⟩,⟨157,.A,[]⟩,⟨156,.en,[]⟩,⟨155,.en,[]⟩,⟨154,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨153,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨152,.L,[]⟩,⟨151,.L,[]⟩,⟨150,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨149,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨148,.A,[]⟩,⟨147,.A,[]⟩,⟨146,.en,[]⟩,⟨145,.en,[]⟩,⟨144,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨142,.N,[]⟩,⟨141,.N,[]⟩,⟨138,.L,[]⟩,⟨137,.L,[]⟩,⟨136,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨134,.N,[]⟩,⟨130,.L,[]⟩,⟨128,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨126,.N,[]⟩,⟨122,.L,[]⟩,⟨120,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨118,.L,[]⟩,⟨112,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨110,.L,[]⟩,⟨104,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨102,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 120,0),(.nd 170,0),[]),((.nd 170,0),(.nd 120,0),[]),((.nd 138,0),(.nd 169,0),[]),((.nd 169,0),(.nd 138,0),[]),((.nd 142,1),(.nd 168,0),[]),((.nd 168,0),(.nd 142,1),[]),((.nd 141,1),(.nd 167,0),[]),((.nd 167,0),(.nd 141,1),[]),((.nd 168,2),(.nd 170,2),[]),((.nd 170,2),(.nd 168,2),[]),((.nd 168,1),(.nd 169,2),[]),((.nd 169,2),(.nd 168,1),[]),((.nd 167,2),(.nd 170,1),[]),((.nd 170,1),(.nd 167,2),[]),((.nd 167,1),(.nd 169,1),[]),((.nd 169,1),(.nd 167,1),[]),((.nd 144,0),(.nd 138,2),xInvSegs),((.nd 138,2),(.nd 144,0),xGenSegs),((.nd 118,0),(.nd 137,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 137,2),(.nd 118,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 138,1),(.nd 166,0),[]),((.nd 166,0),(.nd 138,1),[]),((.nd 137,1),(.nd 165,0),[]),((.nd 165,0),(.nd 137,1),[]),((.nd 136,1),(.nd 162,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 162,0),(.nd 136,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 157,0),(.nd 161,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 161,0),(.nd 157,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 110,0),(.nd 164,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 164,0),(.nd 110,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 155,0),(.nd 163,0),[]),((.nd 163,0),(.nd 155,0),[]),((.nd 164,2),(.nd 162,2),[]),((.nd 162,2),(.nd 164,2),[]),((.nd 164,1),(.nd 161,2),[]),((.nd 161,2),(.nd 164,1),[]),((.nd 163,2),(.nd 162,1),[]),((.nd 162,1),(.nd 163,2),[]),((.nd 163,1),(.nd 161,1),[]),((.nd 161,1),(.nd 163,1),[]),((.nd 112,0),(.nd 160,0),[]),((.nd 160,0),(.nd 112,0),[]),((.nd 130,0),(.nd 159,0),[]),((.nd 159,0),(.nd 130,0),[]),((.nd 134,1),(.nd 158,0),[]),((.nd 158,0),(.nd 134,1),[]),((.nd 158,2),(.nd 160,2),[]),((.nd 160,2),(.nd 158,2),[]),((.nd 158,1),(.nd 159,2),[]),((.nd 159,2),(.nd 158,1),[]),((.nd 157,2),(.nd 160,1),[]),((.nd 160,1),(.nd 157,2),[]),((.nd 157,1),(.nd 159,1),[]),((.nd 159,1),(.nd 157,1),[]),((.nd 136,0),(.nd 130,2),xInvSegs),((.nd 130,2),(.nd 136,0),xGenSegs),((.nd 130,1),(.nd 156,0),[]),((.nd 156,0),(.nd 130,1),[]),((.nd 128,1),(.nd 152,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 152,0),(.nd 128,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 147,0),(.nd 151,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 151,0),(.nd 147,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 102,0),(.nd 154,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 154,0),(.nd 102,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 145,0),(.nd 153,0),[]),((.nd 153,0),(.nd 145,0),[]),((.nd 154,2),(.nd 152,2),[]),((.nd 152,2),(.nd 154,2),[]),((.nd 154,1),(.nd 151,2),[]),((.nd 151,2),(.nd 154,1),[]),((.nd 153,2),(.nd 152,1),[]),((.nd 152,1),(.nd 153,2),[]),((.nd 153,1),(.nd 151,1),[]),((.nd 151,1),(.nd 153,1),[]),((.nd 104,0),(.nd 150,0),[]),((.nd 150,0),(.nd 104,0),[]),((.nd 122,0),(.nd 149,0),[]),((.nd 149,0),(.nd 122,0),[]),((.nd 126,1),(.nd 148,0),[]),((.nd 148,0),(.nd 126,1),[]),((.nd 148,2),(.nd 150,2),[]),((.nd 150,2),(.nd 148,2),[]),((.nd 148,1),(.nd 149,2),[]),((.nd 149,2),(.nd 148,1),[]),((.nd 147,2),(.nd 150,1),[]),((.nd 150,1),(.nd 147,2),[]),((.nd 147,1),(.nd 149,1),[]),((.nd 149,1),(.nd 147,1),[]),((.nd 128,0),(.nd 122,2),xInvSegs),((.nd 122,2),(.nd 128,0),xGenSegs),((.nd 122,1),(.nd 146,0),[]),((.nd 146,0),(.nd 122,1),[]),((.nd 120,1),(.nd 47,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 47,0),(.nd 120,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 141,0),(.nd 137,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 137,0),(.nd 141,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 118,1),(.nd 142,0),[]),((.nd 142,0),(.nd 118,1),[]),((.nd 142,2),(.nd 144,2),[]),((.nd 144,2),(.nd 142,2),[]),((.nd 141,2),(.nd 144,1),[]),((.nd 144,1),(.nd 141,2),[]),((.nd 112,1),(.nd 30,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 30,0),(.nd 112,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 110,1),(.nd 134,0),[]),((.nd 134,0),(.nd 110,1),[]),((.nd 134,2),(.nd 136,2),[]),((.nd 136,2),(.nd 134,2),[]),((.nd 104,1),(.nd 13,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 13,0),(.nd 104,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 102,1),(.nd 126,0),[]),((.nd 126,0),(.nd 102,1),[]),((.nd 126,2),(.nd 128,2),[]),((.nd 128,2),(.nd 126,2),[]),((.nd 120,2),(.nd 118,2),[]),((.nd 118,2),(.nd 120,2),[]),((.nd 112,2),(.nd 110,2),[]),((.nd 110,2),(.nd 112,2),[]),((.nd 104,2),(.nd 102,2),[]),((.nd 102,2),(.nd 104,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(137,141),(122,149),(150,104),(153,145),(102,154),(151,147),(130,159),(160,112),(163,155),(110,164),(161,157),(138,169),(170,120)],0,0,[]⟩
def ckUA3_r8 : LS10Net := ⟨189,[⟨188,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨187,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨186,.L,[]⟩,⟨185,.L,[]⟩,⟨184,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨183,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨182,.L,[]⟩,⟨181,.L,[]⟩,⟨180,.en,[]⟩,⟨179,.en,[]⟩,⟨178,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨177,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨176,.L,[]⟩,⟨175,.L,[]⟩,⟨174,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨173,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨172,.L,[]⟩,⟨171,.L,[]⟩,⟨170,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨169,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨168,.A,[]⟩,⟨167,.A,[]⟩,⟨166,.en,[]⟩,⟨165,.en,[]⟩,⟨164,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨163,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]⟩,⟨162,.L,[]⟩,⟨161,.L,[]⟩,⟨158,.A,[]⟩,⟨157,.A,[]⟩,⟨156,.en,[]⟩,⟨155,.en,[]⟩,⟨152,.L,[]⟩,⟨148,.A,[]⟩,⟨146,.en,[]⟩,⟨144,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨142,.N,[]⟩,⟨138,.L,[]⟩,⟨136,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨134,.N,[]⟩,⟨128,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨126,.N,[]⟩,⟨120,.N,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨118,.L,[]⟩,⟨110,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 158,2),(.nd 110,2),[]),((.nd 110,2),(.nd 158,2),[]),((.nd 157,2),(.nd 30,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 30,0),(.nd 157,2),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 158,1),(.nd 186,0),[]),((.nd 186,0),(.nd 158,1),[]),((.nd 157,1),(.nd 185,0),[]),((.nd 185,0),(.nd 157,1),[]),((.nd 136,0),(.nd 188,0),xInvSegs),((.nd 188,0),(.nd 136,0),xGenSegs),((.nd 156,0),(.nd 187,0),[]),((.nd 187,0),(.nd 156,0),[]),((.nd 188,2),(.nd 186,2),[]),((.nd 186,2),(.nd 188,2),[]),((.nd 188,1),(.nd 185,2),[]),((.nd 185,2),(.nd 188,1),[]),((.nd 187,2),(.nd 186,1),[]),((.nd 186,1),(.nd 187,2),[]),((.nd 187,1),(.nd 185,1),[]),((.nd 185,1),(.nd 187,1),[]),((.nd 181,0),(.nd 13,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 13,0),(.nd 181,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 179,0),(.nd 175,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 175,0),(.nd 179,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 152,2),(.nd 182,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 182,0),(.nd 152,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 148,2),(.nd 184,0),[]),((.nd 184,0),(.nd 148,2),[]),((.nd 126,0),(.nd 183,0),[]),((.nd 183,0),(.nd 126,0),[]),((.nd 184,2),(.nd 182,2),[]),((.nd 182,2),(.nd 184,2),[]),((.nd 184,1),(.nd 181,2),[]),((.nd 181,2),(.nd 184,1),[]),((.nd 183,2),(.nd 182,1),[]),((.nd 182,1),(.nd 183,2),[]),((.nd 183,1),(.nd 181,1),[]),((.nd 181,1),(.nd 183,1),[]),((.nd 152,1),(.nd 180,0),[]),((.nd 180,0),(.nd 152,1),[]),((.nd 148,1),(.nd 176,0),[]),((.nd 176,0),(.nd 148,1),[]),((.nd 128,0),(.nd 178,0),xInvSegs),((.nd 178,0),(.nd 128,0),xGenSegs),((.nd 146,0),(.nd 177,0),[]),((.nd 177,0),(.nd 146,0),[]),((.nd 178,2),(.nd 176,2),[]),((.nd 176,2),(.nd 178,2),[]),((.nd 178,1),(.nd 175,2),[]),((.nd 175,2),(.nd 178,1),[]),((.nd 177,2),(.nd 176,1),[]),((.nd 176,1),(.nd 177,2),[]),((.nd 177,1),(.nd 175,1),[]),((.nd 175,1),(.nd 177,1),[]),((.nd 144,1),(.nd 172,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 172,0),(.nd 144,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 167,0),(.nd 171,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 171,0),(.nd 167,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 118,0),(.nd 174,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 174,0),(.nd 118,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 165,0),(.nd 173,0),[]),((.nd 173,0),(.nd 165,0),[]),((.nd 174,2),(.nd 172,2),[]),((.nd 172,2),(.nd 174,2),[]),((.nd 174,1),(.nd 171,2),[]),((.nd 171,2),(.nd 174,1),[]),((.nd 173,2),(.nd 172,1),[]),((.nd 172,1),(.nd 173,2),[]),((.nd 173,1),(.nd 171,1),[]),((.nd 171,1),(.nd 173,1),[]),((.nd 120,0),(.nd 170,0),[]),((.nd 170,0),(.nd 120,0),[]),((.nd 138,0),(.nd 169,0),[]),((.nd 169,0),(.nd 138,0),[]),((.nd 142,1),(.nd 168,0),[]),((.nd 168,0),(.nd 142,1),[]),((.nd 168,2),(.nd 170,2),[]),((.nd 170,2),(.nd 168,2),[]),((.nd 168,1),(.nd 169,2),[]),((.nd 169,2),(.nd 168,1),[]),((.nd 167,2),(.nd 170,1),[]),((.nd 170,1),(.nd 167,2),[]),((.nd 167,1),(.nd 169,1),[]),((.nd 169,1),(.nd 167,1),[]),((.nd 144,0),(.nd 138,2),xInvSegs),((.nd 138,2),(.nd 144,0),xGenSegs),((.nd 138,1),(.nd 166,0),[]),((.nd 166,0),(.nd 138,1),[]),((.nd 136,1),(.nd 162,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 162,0),(.nd 136,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 157,0),(.nd 161,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 161,0),(.nd 157,0),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 110,0),(.nd 164,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 164,0),(.nd 110,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 155,0),(.nd 163,0),[]),((.nd 163,0),(.nd 155,0),[]),((.nd 164,2),(.nd 162,2),[]),((.nd 162,2),(.nd 164,2),[]),((.nd 164,1),(.nd 161,2),[]),((.nd 161,2),(.nd 164,1),[]),((.nd 163,2),(.nd 162,1),[]),((.nd 162,1),(.nd 163,2),[]),((.nd 163,1),(.nd 161,1),[]),((.nd 161,1),(.nd 163,1),[]),((.nd 134,1),(.nd 158,0),[]),((.nd 158,0),(.nd 134,1),[]),((.nd 128,1),(.nd 152,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 152,0),(.nd 128,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 126,1),(.nd 148,0),[]),((.nd 148,0),(.nd 126,1),[]),((.nd 120,1),(.nd 47,0),[⟨DyadPos.one,(-3)⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 47,0),(.nd 120,1),[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 118,1),(.nd 142,0),[]),((.nd 142,0),(.nd 118,1),[]),((.nd 142,2),(.nd 144,2),[]),((.nd 144,2),(.nd 142,2),[]),((.nd 110,1),(.nd 134,0),[]),((.nd 134,0),(.nd 110,1),[]),((.nd 134,2),(.nd 136,2),[]),((.nd 136,2),(.nd 134,2),[]),((.nd 126,2),(.nd 128,2),[]),((.nd 128,2),(.nd 126,2),[]),((.nd 120,2),(.nd 118,2),[]),((.nd 118,2),(.nd 120,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(163,155),(110,164),(161,157),(138,169),(170,120),(173,165),(118,174),(171,167),(177,146),(128,178),(183,126),(175,179),(181,13),(187,156),(136,188)],0,0,[]⟩
def ckUA3_r9 : LS10Net := ⟨205,[⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨203,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨201,.L,[]⟩,⟨200,.en,[]⟩,⟨199,.en,[]⟩,⟨198,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨197,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨196,.L,[]⟩,⟨195,.L,[]⟩,⟨194,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨193,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨192,.L,[]⟩,⟨191,.L,[]⟩,⟨190,.en,[]⟩,⟨189,.en,[]⟩,⟨188,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨187,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨186,.L,[]⟩,⟨185,.L,[]⟩,⟨184,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨183,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨182,.L,[]⟩,⟨181,.L,[]⟩,⟨180,.en,[]⟩,⟨179,.en,[]⟩,⟨178,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨177,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨176,.L,[]⟩,⟨175,.L,[]⟩,⟨172,.L,[]⟩,⟨168,.A,[]⟩,⟨166,.en,[]⟩,⟨162,.L,[]⟩,⟨158,.A,[]⟩,⟨156,.en,[]⟩,⟨152,.L,[]⟩,⟨148,.A,[]⟩,⟨146,.en,[]⟩,⟨144,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨142,.N,[]⟩,⟨136,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨134,.N,[]⟩,⟨128,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨126,.N,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨13,.A,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 201,0),(.nd 47,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 47,0),(.nd 201,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 199,0),(.nd 195,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 195,0),(.nd 199,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 172,2),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 202,0),(.nd 172,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 168,2),(.nd 204,0),[]),((.nd 204,0),(.nd 168,2),[]),((.nd 142,0),(.nd 203,0),[]),((.nd 203,0),(.nd 142,0),[]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 204,1),(.nd 201,2),[]),((.nd 201,2),(.nd 204,1),[]),((.nd 203,2),(.nd 202,1),[]),((.nd 202,1),(.nd 203,2),[]),((.nd 203,1),(.nd 201,1),[]),((.nd 201,1),(.nd 203,1),[]),((.nd 172,1),(.nd 200,0),[]),((.nd 200,0),(.nd 172,1),[]),((.nd 168,1),(.nd 196,0),[]),((.nd 196,0),(.nd 168,1),[]),((.nd 144,0),(.nd 198,0),xInvSegs),((.nd 198,0),(.nd 144,0),xGenSegs),((.nd 166,0),(.nd 197,0),[]),((.nd 197,0),(.nd 166,0),[]),((.nd 198,2),(.nd 196,2),[]),((.nd 196,2),(.nd 198,2),[]),((.nd 198,1),(.nd 195,2),[]),((.nd 195,2),(.nd 198,1),[]),((.nd 197,2),(.nd 196,1),[]),((.nd 196,1),(.nd 197,2),[]),((.nd 197,1),(.nd 195,1),[]),((.nd 195,1),(.nd 197,1),[]),((.nd 191,0),(.nd 30,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 30,0),(.nd 191,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 189,0),(.nd 185,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 185,0),(.nd 189,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 162,2),(.nd 192,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 192,0),(.nd 162,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 158,2),(.nd 194,0),[]),((.nd 194,0),(.nd 158,2),[]),((.nd 134,0),(.nd 193,0),[]),((.nd 193,0),(.nd 134,0),[]),((.nd 194,2),(.nd 192,2),[]),((.nd 192,2),(.nd 194,2),[]),((.nd 194,1),(.nd 191,2),[]),((.nd 191,2),(.nd 194,1),[]),((.nd 193,2),(.nd 192,1),[]),((.nd 192,1),(.nd 193,2),[]),((.nd 193,1),(.nd 191,1),[]),((.nd 191,1),(.nd 193,1),[]),((.nd 162,1),(.nd 190,0),[]),((.nd 190,0),(.nd 162,1),[]),((.nd 158,1),(.nd 186,0),[]),((.nd 186,0),(.nd 158,1),[]),((.nd 136,0),(.nd 188,0),xInvSegs),((.nd 188,0),(.nd 136,0),xGenSegs),((.nd 156,0),(.nd 187,0),[]),((.nd 187,0),(.nd 156,0),[]),((.nd 188,2),(.nd 186,2),[]),((.nd 186,2),(.nd 188,2),[]),((.nd 188,1),(.nd 185,2),[]),((.nd 185,2),(.nd 188,1),[]),((.nd 187,2),(.nd 186,1),[]),((.nd 186,1),(.nd 187,2),[]),((.nd 187,1),(.nd 185,1),[]),((.nd 185,1),(.nd 187,1),[]),((.nd 181,0),(.nd 13,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 13,0),(.nd 181,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 179,0),(.nd 175,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 175,0),(.nd 179,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 152,2),(.nd 182,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 182,0),(.nd 152,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 148,2),(.nd 184,0),[]),((.nd 184,0),(.nd 148,2),[]),((.nd 126,0),(.nd 183,0),[]),((.nd 183,0),(.nd 126,0),[]),((.nd 184,2),(.nd 182,2),[]),((.nd 182,2),(.nd 184,2),[]),((.nd 184,1),(.nd 181,2),[]),((.nd 181,2),(.nd 184,1),[]),((.nd 183,2),(.nd 182,1),[]),((.nd 182,1),(.nd 183,2),[]),((.nd 183,1),(.nd 181,1),[]),((.nd 181,1),(.nd 183,1),[]),((.nd 152,1),(.nd 180,0),[]),((.nd 180,0),(.nd 152,1),[]),((.nd 148,1),(.nd 176,0),[]),((.nd 176,0),(.nd 148,1),[]),((.nd 128,0),(.nd 178,0),xInvSegs),((.nd 178,0),(.nd 128,0),xGenSegs),((.nd 146,0),(.nd 177,0),[]),((.nd 177,0),(.nd 146,0),[]),((.nd 178,2),(.nd 176,2),[]),((.nd 176,2),(.nd 178,2),[]),((.nd 178,1),(.nd 175,2),[]),((.nd 175,2),(.nd 178,1),[]),((.nd 177,2),(.nd 176,1),[]),((.nd 176,1),(.nd 177,2),[]),((.nd 177,1),(.nd 175,1),[]),((.nd 175,1),(.nd 177,1),[]),((.nd 144,1),(.nd 172,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 172,0),(.nd 144,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 142,1),(.nd 168,0),[]),((.nd 168,0),(.nd 142,1),[]),((.nd 136,1),(.nd 162,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 162,0),(.nd 136,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 134,1),(.nd 158,0),[]),((.nd 158,0),(.nd 134,1),[]),((.nd 128,1),(.nd 152,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 152,0),(.nd 128,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 126,1),(.nd 148,0),[]),((.nd 148,0),(.nd 126,1),[]),((.nd 142,2),(.nd 144,2),[]),((.nd 144,2),(.nd 142,2),[]),((.nd 134,2),(.nd 136,2),[]),((.nd 136,2),(.nd 134,2),[]),((.nd 126,2),(.nd 128,2),[]),((.nd 128,2),(.nd 126,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 10,0),(.nd 13,1),xGenSegs),((.nd 13,1),(.nd 10,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,0),(.nd 13,2),[]),((.nd 13,2),(.nd 15,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(177,146),(128,178),(183,126),(175,179),(181,13),(187,156),(136,188),(193,134),(185,189),(191,30),(197,166),(144,198),(203,142),(195,199),(201,47)],0,0,[]⟩
def ckUA3_r10 : LS10Net := ⟨219,[⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨217,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨215,.N,[]⟩,⟨214,.en,[]⟩,⟨213,.en,[]⟩,⟨212,.en,[]⟩,⟨211,.ep,[]⟩,⟨210,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨209,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨208,.N,[]⟩,⟨207,.N,[]⟩,⟨206,.en,[]⟩,⟨205,.en,[]⟩,⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨203,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨201,.L,[]⟩,⟨200,.en,[]⟩,⟨199,.en,[]⟩,⟨198,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨197,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]⟩,⟨196,.L,[]⟩,⟨195,.L,[]⟩,⟨194,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨192,.L,[]⟩,⟨191,.L,[]⟩,⟨190,.en,[]⟩,⟨189,.en,[]⟩,⟨186,.L,[]⟩,⟨185,.L,[]⟩,⟨184,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨182,.L,[]⟩,⟨180,.en,[]⟩,⟨176,.L,[]⟩,⟨172,.L,[]⟩,⟨168,.A,[]⟩,⟨166,.en,[]⟩,⟨162,.L,[]⟩,⟨158,.A,[]⟩,⟨152,.L,[]⟩,⟨148,.A,[]⟩,⟨144,.P,[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]⟩,⟨142,.N,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨47,.A,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨30,.A,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 186,2),(.nd 218,0),xGenSegs),((.nd 218,0),(.nd 186,2),xInvSegs),((.nd 158,0),(.nd 217,0),[]),((.nd 217,0),(.nd 158,0),[]),((.nd 192,1),(.nd 216,0),[]),((.nd 216,0),(.nd 192,1),[]),((.nd 191,1),(.nd 215,0),[]),((.nd 215,0),(.nd 191,1),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 216,1),(.nd 217,2),[]),((.nd 217,2),(.nd 216,1),[]),((.nd 215,2),(.nd 218,1),[]),((.nd 218,1),(.nd 215,2),[]),((.nd 215,1),(.nd 217,1),[]),((.nd 217,1),(.nd 215,1),[]),((.nd 162,0),(.nd 185,2),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 185,2),(.nd 162,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 186,1),(.nd 214,0),[]),((.nd 214,0),(.nd 186,1),[]),((.nd 185,1),(.nd 213,0),[]),((.nd 213,0),(.nd 185,1),[]),((.nd 184,1),(.nd 15,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 15,0),(.nd 184,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 207,0),(.nd 10,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 10,0),(.nd 207,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 152,0),(.nd 212,0),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 212,0),(.nd 152,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 205,0),(.nd 211,0),[]),((.nd 211,0),(.nd 205,0),[]),((.nd 176,2),(.nd 210,0),xGenSegs),((.nd 210,0),(.nd 176,2),xInvSegs),((.nd 148,0),(.nd 209,0),[]),((.nd 209,0),(.nd 148,0),[]),((.nd 182,1),(.nd 208,0),[]),((.nd 208,0),(.nd 182,1),[]),((.nd 208,2),(.nd 210,2),[]),((.nd 210,2),(.nd 208,2),[]),((.nd 208,1),(.nd 209,2),[]),((.nd 209,2),(.nd 208,1),[]),((.nd 207,2),(.nd 210,1),[]),((.nd 210,1),(.nd 207,2),[]),((.nd 207,1),(.nd 209,1),[]),((.nd 209,1),(.nd 207,1),[]),((.nd 176,1),(.nd 206,0),[]),((.nd 206,0),(.nd 176,1),[]),((.nd 201,0),(.nd 47,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 47,0),(.nd 201,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 199,0),(.nd 195,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 195,0),(.nd 199,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 172,2),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 202,0),(.nd 172,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 168,2),(.nd 204,0),[]),((.nd 204,0),(.nd 168,2),[]),((.nd 142,0),(.nd 203,0),[]),((.nd 203,0),(.nd 142,0),[]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 204,1),(.nd 201,2),[]),((.nd 201,2),(.nd 204,1),[]),((.nd 203,2),(.nd 202,1),[]),((.nd 202,1),(.nd 203,2),[]),((.nd 203,1),(.nd 201,1),[]),((.nd 201,1),(.nd 203,1),[]),((.nd 172,1),(.nd 200,0),[]),((.nd 200,0),(.nd 172,1),[]),((.nd 168,1),(.nd 196,0),[]),((.nd 196,0),(.nd 168,1),[]),((.nd 144,0),(.nd 198,0),xInvSegs),((.nd 198,0),(.nd 144,0),xGenSegs),((.nd 166,0),(.nd 197,0),[]),((.nd 197,0),(.nd 166,0),[]),((.nd 198,2),(.nd 196,2),[]),((.nd 196,2),(.nd 198,2),[]),((.nd 198,1),(.nd 195,2),[]),((.nd 195,2),(.nd 198,1),[]),((.nd 197,2),(.nd 196,1),[]),((.nd 196,1),(.nd 197,2),[]),((.nd 197,1),(.nd 195,1),[]),((.nd 195,1),(.nd 197,1),[]),((.nd 191,0),(.nd 30,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]),((.nd 30,0),(.nd 191,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]),((.nd 189,0),(.nd 185,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 185,0),(.nd 189,0),[⟨DyadPos.half,1⟩,⟨DyadPos.half,0⟩,⟨DyadPos.half,1⟩]),((.nd 162,2),(.nd 192,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 192,0),(.nd 162,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 158,2),(.nd 194,0),[]),((.nd 194,0),(.nd 158,2),[]),((.nd 194,2),(.nd 192,2),[]),((.nd 192,2),(.nd 194,2),[]),((.nd 194,1),(.nd 191,2),[]),((.nd 191,2),(.nd 194,1),[]),((.nd 162,1),(.nd 190,0),[]),((.nd 190,0),(.nd 162,1),[]),((.nd 158,1),(.nd 186,0),[]),((.nd 186,0),(.nd 158,1),[]),((.nd 152,2),(.nd 182,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 182,0),(.nd 152,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 148,2),(.nd 184,0),[]),((.nd 184,0),(.nd 148,2),[]),((.nd 184,2),(.nd 182,2),[]),((.nd 182,2),(.nd 184,2),[]),((.nd 152,1),(.nd 180,0),[]),((.nd 180,0),(.nd 152,1),[]),((.nd 148,1),(.nd 176,0),[]),((.nd 176,0),(.nd 148,1),[]),((.nd 144,1),(.nd 172,0),[⟨DyadPos.one,(-1)⟩,⟨DyadPos.half,1⟩]),((.nd 172,0),(.nd 144,1),[⟨DyadPos.half,1⟩,⟨DyadPos.one,(-1)⟩]),((.nd 142,1),(.nd 168,0),[]),((.nd 168,0),(.nd 142,1),[]),((.nd 142,2),(.nd 144,2),[]),((.nd 144,2),(.nd 142,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 44,0),(.nd 47,1),xGenSegs),((.nd 47,1),(.nd 44,0),xInvSegs),((.nd 27,0),(.nd 30,1),xGenSegs),((.nd 30,1),(.nd 27,0),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,0),(.nd 47,2),[]),((.nd 47,2),(.nd 49,0),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,0),(.nd 30,2),[]),((.nd 30,2),(.nd 32,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(185,189),(191,30),(197,166),(144,198),(203,142),(195,199),(201,47),(209,148),(211,205),(152,212),(10,207),(217,158)],0,0,[]⟩
def ckUA3_r11 : LS10Net := ⟨233,[⟨232,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨231,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨230,.A,[]⟩,⟨229,.A,[]⟩,⟨228,.en,[]⟩,⟨227,.ep,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨225,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨223,.N,[]⟩,⟨222,.en,[]⟩,⟨221,.en,[]⟩,⟨220,.en,[]⟩,⟨219,.ep,[]⟩,⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨217,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨215,.N,[]⟩,⟨214,.en,[]⟩,⟨213,.en,[]⟩,⟨212,.en,[]⟩,⟨211,.ep,[]⟩,⟨210,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨208,.N,[]⟩,⟨207,.N,[]⟩,⟨206,.en,[]⟩,⟨205,.en,[]⟩,⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨200,.en,[]⟩,⟨196,.L,[]⟩,⟨194,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨192,.L,[]⟩,⟨190,.en,[]⟩,⟨186,.L,[]⟩,⟨184,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨182,.L,[]⟩,⟨180,.en,[]⟩,⟨176,.L,[]⟩,⟨172,.L,[]⟩,⟨168,.A,[]⟩,⟨162,.L,[]⟩,⟨158,.A,[]⟩,⟨152,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨27,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨10,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 184,0),(.nd 232,0),[]),((.nd 232,0),(.nd 184,0),[]),((.nd 176,0),(.nd 231,0),[]),((.nd 231,0),(.nd 176,0),[]),((.nd 208,1),(.nd 230,0),[]),((.nd 230,0),(.nd 208,1),[]),((.nd 207,1),(.nd 229,0),[]),((.nd 229,0),(.nd 207,1),[]),((.nd 230,2),(.nd 232,2),[]),((.nd 232,2),(.nd 230,2),[]),((.nd 230,1),(.nd 231,2),[]),((.nd 231,2),(.nd 230,1),[]),((.nd 229,2),(.nd 232,1),[]),((.nd 232,1),(.nd 229,2),[]),((.nd 229,1),(.nd 231,1),[]),((.nd 231,1),(.nd 229,1),[]),((.nd 204,1),(.nd 49,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 49,0),(.nd 204,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 223,0),(.nd 44,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 44,0),(.nd 223,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 172,0),(.nd 228,0),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 228,0),(.nd 172,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 221,0),(.nd 227,0),[]),((.nd 227,0),(.nd 221,0),[]),((.nd 196,2),(.nd 226,0),xGenSegs),((.nd 226,0),(.nd 196,2),xInvSegs),((.nd 168,0),(.nd 225,0),[]),((.nd 225,0),(.nd 168,0),[]),((.nd 202,1),(.nd 224,0),[]),((.nd 224,0),(.nd 202,1),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 224,1),(.nd 225,2),[]),((.nd 225,2),(.nd 224,1),[]),((.nd 223,2),(.nd 226,1),[]),((.nd 226,1),(.nd 223,2),[]),((.nd 223,1),(.nd 225,1),[]),((.nd 225,1),(.nd 223,1),[]),((.nd 196,1),(.nd 222,0),[]),((.nd 222,0),(.nd 196,1),[]),((.nd 194,1),(.nd 32,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 32,0),(.nd 194,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 215,0),(.nd 27,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 27,0),(.nd 215,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 162,0),(.nd 220,0),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 220,0),(.nd 162,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 213,0),(.nd 219,0),[]),((.nd 219,0),(.nd 213,0),[]),((.nd 186,2),(.nd 218,0),xGenSegs),((.nd 218,0),(.nd 186,2),xInvSegs),((.nd 158,0),(.nd 217,0),[]),((.nd 217,0),(.nd 158,0),[]),((.nd 192,1),(.nd 216,0),[]),((.nd 216,0),(.nd 192,1),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 216,1),(.nd 217,2),[]),((.nd 217,2),(.nd 216,1),[]),((.nd 215,2),(.nd 218,1),[]),((.nd 218,1),(.nd 215,2),[]),((.nd 215,1),(.nd 217,1),[]),((.nd 217,1),(.nd 215,1),[]),((.nd 186,1),(.nd 214,0),[]),((.nd 214,0),(.nd 186,1),[]),((.nd 184,1),(.nd 15,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 15,0),(.nd 184,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 207,0),(.nd 10,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 10,0),(.nd 207,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 152,0),(.nd 212,0),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 212,0),(.nd 152,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 205,0),(.nd 211,0),[]),((.nd 211,0),(.nd 205,0),[]),((.nd 176,2),(.nd 210,0),xGenSegs),((.nd 210,0),(.nd 176,2),xInvSegs),((.nd 182,1),(.nd 208,0),[]),((.nd 208,0),(.nd 182,1),[]),((.nd 208,2),(.nd 210,2),[]),((.nd 210,2),(.nd 208,2),[]),((.nd 207,2),(.nd 210,1),[]),((.nd 210,1),(.nd 207,2),[]),((.nd 176,1),(.nd 206,0),[]),((.nd 206,0),(.nd 176,1),[]),((.nd 172,2),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 202,0),(.nd 172,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 168,2),(.nd 204,0),[]),((.nd 204,0),(.nd 168,2),[]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 172,1),(.nd 200,0),[]),((.nd 200,0),(.nd 172,1),[]),((.nd 168,1),(.nd 196,0),[]),((.nd 196,0),(.nd 168,1),[]),((.nd 162,2),(.nd 192,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 192,0),(.nd 162,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 158,2),(.nd 194,0),[]),((.nd 194,0),(.nd 158,2),[]),((.nd 194,2),(.nd 192,2),[]),((.nd 192,2),(.nd 194,2),[]),((.nd 162,1),(.nd 190,0),[]),((.nd 190,0),(.nd 162,1),[]),((.nd 158,1),(.nd 186,0),[]),((.nd 186,0),(.nd 158,1),[]),((.nd 152,2),(.nd 182,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 182,0),(.nd 152,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 184,2),(.nd 182,2),[]),((.nd 182,2),(.nd 184,2),[]),((.nd 152,1),(.nd 180,0),[]),((.nd 180,0),(.nd 152,1),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 27,2),(.nd 26,2),[]),((.nd 26,2),(.nd 27,2),[]),((.nd 26,0),(.nd 27,1),[]),((.nd 27,1),(.nd 26,0),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[]),((.nd 10,2),(.nd 9,2),[]),((.nd 9,2),(.nd 10,2),[]),((.nd 9,0),(.nd 10,1),[]),((.nd 10,1),(.nd 9,0),[])],[(211,205),(152,212),(10,207),(217,158),(219,213),(162,220),(27,215),(225,168),(227,221),(172,228),(44,223),(176,231),(232,184)],0,0,[]⟩
def ckUA3_r12 : LS10Net := ⟨253,[⟨252,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨251,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨250,.A,[]⟩,⟨249,.A,[]⟩,⟨248,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨247,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨246,.L,[]⟩,⟨245,.L,[]⟩,⟨244,.en,[]⟩,⟨243,.ep,[]⟩,⟨242,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨241,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨240,.A,[]⟩,⟨239,.A,[]⟩,⟨238,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨237,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨236,.L,[]⟩,⟨235,.L,[]⟩,⟨234,.en,[]⟩,⟨233,.ep,[]⟩,⟨232,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨231,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨230,.A,[]⟩,⟨229,.A,[]⟩,⟨228,.en,[]⟩,⟨227,.ep,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨223,.N,[]⟩,⟨222,.en,[]⟩,⟨221,.en,[]⟩,⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨214,.en,[]⟩,⟨210,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨208,.N,[]⟩,⟨206,.en,[]⟩,⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨200,.en,[]⟩,⟨196,.L,[]⟩,⟨194,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨192,.L,[]⟩,⟨190,.en,[]⟩,⟨186,.L,[]⟩,⟨184,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨182,.L,[]⟩,⟨180,.en,[]⟩,⟨176,.L,[]⟩,⟨172,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨44,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩,⟨9,.A,[]⟩],[((.nd 204,0),(.nd 252,0),[]),((.nd 252,0),(.nd 204,0),[]),((.nd 196,0),(.nd 251,0),[]),((.nd 251,0),(.nd 196,0),[]),((.nd 224,1),(.nd 250,0),[]),((.nd 250,0),(.nd 224,1),[]),((.nd 223,1),(.nd 249,0),[]),((.nd 249,0),(.nd 223,1),[]),((.nd 250,2),(.nd 252,2),[]),((.nd 252,2),(.nd 250,2),[]),((.nd 250,1),(.nd 251,2),[]),((.nd 251,2),(.nd 250,1),[]),((.nd 249,2),(.nd 252,1),[]),((.nd 252,1),(.nd 249,2),[]),((.nd 249,1),(.nd 251,1),[]),((.nd 251,1),(.nd 249,1),[]),((.nd 218,1),(.nd 246,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 246,0),(.nd 218,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 239,0),(.nd 245,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 245,0),(.nd 239,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 26,2),(.nd 248,0),[]),((.nd 248,0),(.nd 26,2),[]),((.nd 26,0),(.nd 247,0),[]),((.nd 247,0),(.nd 26,0),[]),((.nd 248,2),(.nd 246,2),[]),((.nd 246,2),(.nd 248,2),[]),((.nd 248,1),(.nd 245,2),[]),((.nd 245,2),(.nd 248,1),[]),((.nd 247,2),(.nd 246,1),[]),((.nd 246,1),(.nd 247,2),[]),((.nd 247,1),(.nd 245,1),[]),((.nd 245,1),(.nd 247,1),[]),((.nd 192,0),(.nd 244,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 244,0),(.nd 192,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 190,0),(.nd 243,0),[]),((.nd 243,0),(.nd 190,0),[]),((.nd 194,0),(.nd 242,0),[]),((.nd 242,0),(.nd 194,0),[]),((.nd 186,0),(.nd 241,0),[]),((.nd 241,0),(.nd 186,0),[]),((.nd 216,1),(.nd 240,0),[]),((.nd 240,0),(.nd 216,1),[]),((.nd 240,2),(.nd 242,2),[]),((.nd 242,2),(.nd 240,2),[]),((.nd 240,1),(.nd 241,2),[]),((.nd 241,2),(.nd 240,1),[]),((.nd 239,2),(.nd 242,1),[]),((.nd 242,1),(.nd 239,2),[]),((.nd 239,1),(.nd 241,1),[]),((.nd 241,1),(.nd 239,1),[]),((.nd 210,1),(.nd 236,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 236,0),(.nd 210,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 229,0),(.nd 235,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 235,0),(.nd 229,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 9,2),(.nd 238,0),[]),((.nd 238,0),(.nd 9,2),[]),((.nd 9,0),(.nd 237,0),[]),((.nd 237,0),(.nd 9,0),[]),((.nd 238,2),(.nd 236,2),[]),((.nd 236,2),(.nd 238,2),[]),((.nd 238,1),(.nd 235,2),[]),((.nd 235,2),(.nd 238,1),[]),((.nd 237,2),(.nd 236,1),[]),((.nd 236,1),(.nd 237,2),[]),((.nd 237,1),(.nd 235,1),[]),((.nd 235,1),(.nd 237,1),[]),((.nd 182,0),(.nd 234,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 234,0),(.nd 182,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 180,0),(.nd 233,0),[]),((.nd 233,0),(.nd 180,0),[]),((.nd 184,0),(.nd 232,0),[]),((.nd 232,0),(.nd 184,0),[]),((.nd 176,0),(.nd 231,0),[]),((.nd 231,0),(.nd 176,0),[]),((.nd 208,1),(.nd 230,0),[]),((.nd 230,0),(.nd 208,1),[]),((.nd 230,2),(.nd 232,2),[]),((.nd 232,2),(.nd 230,2),[]),((.nd 230,1),(.nd 231,2),[]),((.nd 231,2),(.nd 230,1),[]),((.nd 229,2),(.nd 232,1),[]),((.nd 232,1),(.nd 229,2),[]),((.nd 229,1),(.nd 231,1),[]),((.nd 231,1),(.nd 229,1),[]),((.nd 204,1),(.nd 49,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 49,0),(.nd 204,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 223,0),(.nd 44,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 44,0),(.nd 223,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 172,0),(.nd 228,0),[⟨DyadPos.half,2⟩,⟨DyadPos.one,(-1)⟩]),((.nd 228,0),(.nd 172,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.half,1⟩]),((.nd 221,0),(.nd 227,0),[]),((.nd 227,0),(.nd 221,0),[]),((.nd 196,2),(.nd 226,0),xGenSegs),((.nd 226,0),(.nd 196,2),xInvSegs),((.nd 202,1),(.nd 224,0),[]),((.nd 224,0),(.nd 202,1),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 223,2),(.nd 226,1),[]),((.nd 226,1),(.nd 223,2),[]),((.nd 196,1),(.nd 222,0),[]),((.nd 222,0),(.nd 196,1),[]),((.nd 194,1),(.nd 32,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 32,0),(.nd 194,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 186,2),(.nd 218,0),xGenSegs),((.nd 218,0),(.nd 186,2),xInvSegs),((.nd 192,1),(.nd 216,0),[]),((.nd 216,0),(.nd 192,1),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 186,1),(.nd 214,0),[]),((.nd 214,0),(.nd 186,1),[]),((.nd 184,1),(.nd 15,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 15,0),(.nd 184,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 176,2),(.nd 210,0),xGenSegs),((.nd 210,0),(.nd 176,2),xInvSegs),((.nd 182,1),(.nd 208,0),[]),((.nd 208,0),(.nd 182,1),[]),((.nd 208,2),(.nd 210,2),[]),((.nd 210,2),(.nd 208,2),[]),((.nd 176,1),(.nd 206,0),[]),((.nd 206,0),(.nd 176,1),[]),((.nd 172,2),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 202,0),(.nd 172,2),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 172,1),(.nd 200,0),[]),((.nd 200,0),(.nd 172,1),[]),((.nd 194,2),(.nd 192,2),[]),((.nd 192,2),(.nd 194,2),[]),((.nd 184,2),(.nd 182,2),[]),((.nd 182,2),(.nd 184,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 9,1),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,2),(.nd 9,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 44,2),(.nd 43,2),[]),((.nd 43,2),(.nd 44,2),[]),((.nd 43,0),(.nd 44,1),[]),((.nd 44,1),(.nd 43,0),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(227,221),(172,228),(44,223),(176,231),(232,184),(233,180),(182,234),(237,9),(235,229),(186,241),(242,194),(243,190),(192,244),(247,26),(245,239),(196,251),(252,204)],0,0,[]⟩
def ckUA3_r13 : LS10Net := ⟨269,[⟨268,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨266,.A,[]⟩,⟨265,.A,[]⟩,⟨264,.en,[]⟩,⟨263,.ep,[]⟩,⟨262,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨261,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨260,.L,[]⟩,⟨259,.L,[]⟩,⟨258,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨257,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨256,.L,[]⟩,⟨255,.L,[]⟩,⟨254,.en,[]⟩,⟨253,.ep,[]⟩,⟨252,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨251,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨250,.A,[]⟩,⟨249,.A,[]⟩,⟨248,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨247,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨246,.L,[]⟩,⟨245,.L,[]⟩,⟨244,.en,[]⟩,⟨243,.ep,[]⟩,⟨242,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨241,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨240,.A,[]⟩,⟨239,.A,[]⟩,⟨238,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨236,.L,[]⟩,⟨235,.L,[]⟩,⟨230,.A,[]⟩,⟨229,.A,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨222,.en,[]⟩,⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨214,.en,[]⟩,⟨210,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨208,.N,[]⟩,⟨206,.en,[]⟩,⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨200,.en,[]⟩,⟨196,.L,[]⟩,⟨194,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨192,.L,[]⟩,⟨190,.en,[]⟩,⟨186,.L,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨26,.A,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩],[((.nd 238,0),(.nd 268,0),[]),((.nd 268,0),(.nd 238,0),[]),((.nd 32,2),(.nd 267,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 267,0),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 236,1),(.nd 266,0),[]),((.nd 266,0),(.nd 236,1),[]),((.nd 235,1),(.nd 265,0),[]),((.nd 265,0),(.nd 235,1),[]),((.nd 266,2),(.nd 268,2),[]),((.nd 268,2),(.nd 266,2),[]),((.nd 266,1),(.nd 267,2),[]),((.nd 267,2),(.nd 266,1),[]),((.nd 265,2),(.nd 268,1),[]),((.nd 268,1),(.nd 265,2),[]),((.nd 265,1),(.nd 267,1),[]),((.nd 267,1),(.nd 265,1),[]),((.nd 230,2),(.nd 264,0),[]),((.nd 264,0),(.nd 230,2),[]),((.nd 208,0),(.nd 263,0),[]),((.nd 263,0),(.nd 208,0),[]),((.nd 229,2),(.nd 15,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 15,0),(.nd 229,2),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 230,1),(.nd 260,0),[]),((.nd 260,0),(.nd 230,1),[]),((.nd 229,1),(.nd 259,0),[]),((.nd 259,0),(.nd 229,1),[]),((.nd 210,0),(.nd 262,0),xInvSegs),((.nd 262,0),(.nd 210,0),xGenSegs),((.nd 206,0),(.nd 261,0),[]),((.nd 261,0),(.nd 206,0),[]),((.nd 262,2),(.nd 260,2),[]),((.nd 260,2),(.nd 262,2),[]),((.nd 262,1),(.nd 259,2),[]),((.nd 259,2),(.nd 262,1),[]),((.nd 261,2),(.nd 260,1),[]),((.nd 260,1),(.nd 261,2),[]),((.nd 261,1),(.nd 259,1),[]),((.nd 259,1),(.nd 261,1),[]),((.nd 226,1),(.nd 256,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 256,0),(.nd 226,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 249,0),(.nd 255,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 255,0),(.nd 249,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 43,2),(.nd 258,0),[]),((.nd 258,0),(.nd 43,2),[]),((.nd 43,0),(.nd 257,0),[]),((.nd 257,0),(.nd 43,0),[]),((.nd 258,2),(.nd 256,2),[]),((.nd 256,2),(.nd 258,2),[]),((.nd 258,1),(.nd 255,2),[]),((.nd 255,2),(.nd 258,1),[]),((.nd 257,2),(.nd 256,1),[]),((.nd 256,1),(.nd 257,2),[]),((.nd 257,1),(.nd 255,1),[]),((.nd 255,1),(.nd 257,1),[]),((.nd 202,0),(.nd 254,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 254,0),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 200,0),(.nd 253,0),[]),((.nd 253,0),(.nd 200,0),[]),((.nd 204,0),(.nd 252,0),[]),((.nd 252,0),(.nd 204,0),[]),((.nd 196,0),(.nd 251,0),[]),((.nd 251,0),(.nd 196,0),[]),((.nd 224,1),(.nd 250,0),[]),((.nd 250,0),(.nd 224,1),[]),((.nd 250,2),(.nd 252,2),[]),((.nd 252,2),(.nd 250,2),[]),((.nd 250,1),(.nd 251,2),[]),((.nd 251,2),(.nd 250,1),[]),((.nd 249,2),(.nd 252,1),[]),((.nd 252,1),(.nd 249,2),[]),((.nd 249,1),(.nd 251,1),[]),((.nd 251,1),(.nd 249,1),[]),((.nd 218,1),(.nd 246,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 246,0),(.nd 218,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 239,0),(.nd 245,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 245,0),(.nd 239,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 26,2),(.nd 248,0),[]),((.nd 248,0),(.nd 26,2),[]),((.nd 26,0),(.nd 247,0),[]),((.nd 247,0),(.nd 26,0),[]),((.nd 248,2),(.nd 246,2),[]),((.nd 246,2),(.nd 248,2),[]),((.nd 248,1),(.nd 245,2),[]),((.nd 245,2),(.nd 248,1),[]),((.nd 247,2),(.nd 246,1),[]),((.nd 246,1),(.nd 247,2),[]),((.nd 247,1),(.nd 245,1),[]),((.nd 245,1),(.nd 247,1),[]),((.nd 192,0),(.nd 244,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 244,0),(.nd 192,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 190,0),(.nd 243,0),[]),((.nd 243,0),(.nd 190,0),[]),((.nd 194,0),(.nd 242,0),[]),((.nd 242,0),(.nd 194,0),[]),((.nd 186,0),(.nd 241,0),[]),((.nd 241,0),(.nd 186,0),[]),((.nd 216,1),(.nd 240,0),[]),((.nd 240,0),(.nd 216,1),[]),((.nd 240,2),(.nd 242,2),[]),((.nd 242,2),(.nd 240,2),[]),((.nd 240,1),(.nd 241,2),[]),((.nd 241,2),(.nd 240,1),[]),((.nd 239,2),(.nd 242,1),[]),((.nd 242,1),(.nd 239,2),[]),((.nd 239,1),(.nd 241,1),[]),((.nd 241,1),(.nd 239,1),[]),((.nd 210,1),(.nd 236,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 236,0),(.nd 210,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 229,0),(.nd 235,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 235,0),(.nd 229,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 238,2),(.nd 236,2),[]),((.nd 236,2),(.nd 238,2),[]),((.nd 238,1),(.nd 235,2),[]),((.nd 235,2),(.nd 238,1),[]),((.nd 208,1),(.nd 230,0),[]),((.nd 230,0),(.nd 208,1),[]),((.nd 204,1),(.nd 49,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 49,0),(.nd 204,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 196,2),(.nd 226,0),xGenSegs),((.nd 226,0),(.nd 196,2),xInvSegs),((.nd 202,1),(.nd 224,0),[]),((.nd 224,0),(.nd 202,1),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 196,1),(.nd 222,0),[]),((.nd 222,0),(.nd 196,1),[]),((.nd 194,1),(.nd 32,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 32,0),(.nd 194,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 186,2),(.nd 218,0),xGenSegs),((.nd 218,0),(.nd 186,2),xInvSegs),((.nd 192,1),(.nd 216,0),[]),((.nd 216,0),(.nd 192,1),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 186,1),(.nd 214,0),[]),((.nd 214,0),(.nd 186,1),[]),((.nd 208,2),(.nd 210,2),[]),((.nd 210,2),(.nd 208,2),[]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 194,2),(.nd 192,2),[]),((.nd 192,2),(.nd 194,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 26,1),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,2),(.nd 26,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(235,229),(186,241),(242,194),(243,190),(192,244),(247,26),(245,239),(196,251),(252,204),(253,200),(202,254),(257,43),(255,249),(261,206),(210,262),(263,208),(268,238)],0,0,[]⟩
def ckUA3_r14 : LS10Net := ⟨283,[⟨282,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨281,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨280,.L,[]⟩,⟨279,.L,[]⟩,⟨278,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨276,.A,[]⟩,⟨275,.A,[]⟩,⟨274,.en,[]⟩,⟨273,.ep,[]⟩,⟨272,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨271,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨270,.L,[]⟩,⟨269,.L,[]⟩,⟨268,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨266,.A,[]⟩,⟨265,.A,[]⟩,⟨264,.en,[]⟩,⟨263,.ep,[]⟩,⟨262,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨261,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨260,.L,[]⟩,⟨259,.L,[]⟩,⟨258,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨257,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨256,.L,[]⟩,⟨255,.L,[]⟩,⟨254,.en,[]⟩,⟨253,.ep,[]⟩,⟨252,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨250,.A,[]⟩,⟨249,.A,[]⟩,⟨248,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨246,.L,[]⟩,⟨240,.A,[]⟩,⟨238,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨236,.L,[]⟩,⟨230,.A,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨222,.en,[]⟩,⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨214,.en,[]⟩,⟨210,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨208,.N,[]⟩,⟨206,.en,[]⟩,⟨204,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨202,.L,[]⟩,⟨200,.en,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨43,.A,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩],[((.nd 250,1),(.nd 280,0),[]),((.nd 280,0),(.nd 250,1),[]),((.nd 249,1),(.nd 279,0),[]),((.nd 279,0),(.nd 249,1),[]),((.nd 226,0),(.nd 282,0),xInvSegs),((.nd 282,0),(.nd 226,0),xGenSegs),((.nd 222,0),(.nd 281,0),[]),((.nd 281,0),(.nd 222,0),[]),((.nd 282,2),(.nd 280,2),[]),((.nd 280,2),(.nd 282,2),[]),((.nd 282,1),(.nd 279,2),[]),((.nd 279,2),(.nd 282,1),[]),((.nd 281,2),(.nd 280,1),[]),((.nd 280,1),(.nd 281,2),[]),((.nd 281,1),(.nd 279,1),[]),((.nd 279,1),(.nd 281,1),[]),((.nd 248,1),(.nd 32,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,0),(.nd 248,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 275,0),(.nd 269,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 269,0),(.nd 275,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 248,0),(.nd 278,0),[]),((.nd 278,0),(.nd 248,0),[]),((.nd 49,2),(.nd 277,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 277,0),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 246,1),(.nd 276,0),[]),((.nd 276,0),(.nd 246,1),[]),((.nd 276,2),(.nd 278,2),[]),((.nd 278,2),(.nd 276,2),[]),((.nd 276,1),(.nd 277,2),[]),((.nd 277,2),(.nd 276,1),[]),((.nd 275,2),(.nd 278,1),[]),((.nd 278,1),(.nd 275,2),[]),((.nd 275,1),(.nd 277,1),[]),((.nd 277,1),(.nd 275,1),[]),((.nd 240,2),(.nd 274,0),[]),((.nd 274,0),(.nd 240,2),[]),((.nd 216,0),(.nd 273,0),[]),((.nd 273,0),(.nd 216,0),[]),((.nd 240,1),(.nd 270,0),[]),((.nd 270,0),(.nd 240,1),[]),((.nd 218,0),(.nd 272,0),xInvSegs),((.nd 272,0),(.nd 218,0),xGenSegs),((.nd 214,0),(.nd 271,0),[]),((.nd 271,0),(.nd 214,0),[]),((.nd 272,2),(.nd 270,2),[]),((.nd 270,2),(.nd 272,2),[]),((.nd 272,1),(.nd 269,2),[]),((.nd 269,2),(.nd 272,1),[]),((.nd 271,2),(.nd 270,1),[]),((.nd 270,1),(.nd 271,2),[]),((.nd 271,1),(.nd 269,1),[]),((.nd 269,1),(.nd 271,1),[]),((.nd 238,1),(.nd 15,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 15,0),(.nd 238,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 265,0),(.nd 259,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 259,0),(.nd 265,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 238,0),(.nd 268,0),[]),((.nd 268,0),(.nd 238,0),[]),((.nd 32,2),(.nd 267,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 267,0),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 236,1),(.nd 266,0),[]),((.nd 266,0),(.nd 236,1),[]),((.nd 266,2),(.nd 268,2),[]),((.nd 268,2),(.nd 266,2),[]),((.nd 266,1),(.nd 267,2),[]),((.nd 267,2),(.nd 266,1),[]),((.nd 265,2),(.nd 268,1),[]),((.nd 268,1),(.nd 265,2),[]),((.nd 265,1),(.nd 267,1),[]),((.nd 267,1),(.nd 265,1),[]),((.nd 230,2),(.nd 264,0),[]),((.nd 264,0),(.nd 230,2),[]),((.nd 208,0),(.nd 263,0),[]),((.nd 263,0),(.nd 208,0),[]),((.nd 230,1),(.nd 260,0),[]),((.nd 260,0),(.nd 230,1),[]),((.nd 210,0),(.nd 262,0),xInvSegs),((.nd 262,0),(.nd 210,0),xGenSegs),((.nd 206,0),(.nd 261,0),[]),((.nd 261,0),(.nd 206,0),[]),((.nd 262,2),(.nd 260,2),[]),((.nd 260,2),(.nd 262,2),[]),((.nd 262,1),(.nd 259,2),[]),((.nd 259,2),(.nd 262,1),[]),((.nd 261,2),(.nd 260,1),[]),((.nd 260,1),(.nd 261,2),[]),((.nd 261,1),(.nd 259,1),[]),((.nd 259,1),(.nd 261,1),[]),((.nd 226,1),(.nd 256,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 256,0),(.nd 226,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 249,0),(.nd 255,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 255,0),(.nd 249,0),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 43,2),(.nd 258,0),[]),((.nd 258,0),(.nd 43,2),[]),((.nd 43,0),(.nd 257,0),[]),((.nd 257,0),(.nd 43,0),[]),((.nd 258,2),(.nd 256,2),[]),((.nd 256,2),(.nd 258,2),[]),((.nd 258,1),(.nd 255,2),[]),((.nd 255,2),(.nd 258,1),[]),((.nd 257,2),(.nd 256,1),[]),((.nd 256,1),(.nd 257,2),[]),((.nd 257,1),(.nd 255,1),[]),((.nd 255,1),(.nd 257,1),[]),((.nd 202,0),(.nd 254,0),[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 254,0),(.nd 202,0),[⟨DyadPos.two,(-3)⟩,⟨DyadPos.half,(-1)⟩]),((.nd 200,0),(.nd 253,0),[]),((.nd 253,0),(.nd 200,0),[]),((.nd 204,0),(.nd 252,0),[]),((.nd 252,0),(.nd 204,0),[]),((.nd 224,1),(.nd 250,0),[]),((.nd 250,0),(.nd 224,1),[]),((.nd 250,2),(.nd 252,2),[]),((.nd 252,2),(.nd 250,2),[]),((.nd 249,2),(.nd 252,1),[]),((.nd 252,1),(.nd 249,2),[]),((.nd 218,1),(.nd 246,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 246,0),(.nd 218,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 248,2),(.nd 246,2),[]),((.nd 246,2),(.nd 248,2),[]),((.nd 216,1),(.nd 240,0),[]),((.nd 240,0),(.nd 216,1),[]),((.nd 210,1),(.nd 236,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 236,0),(.nd 210,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 238,2),(.nd 236,2),[]),((.nd 236,2),(.nd 238,2),[]),((.nd 208,1),(.nd 230,0),[]),((.nd 230,0),(.nd 208,1),[]),((.nd 204,1),(.nd 49,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-1)⟩,(-1)⟩]),((.nd 49,0),(.nd 204,1),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨1,(-2)⟩,1⟩]),((.nd 202,1),(.nd 224,0),[]),((.nd 224,0),(.nd 202,1),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 208,2),(.nd 210,2),[]),((.nd 210,2),(.nd 208,2),[]),((.nd 204,2),(.nd 202,2),[]),((.nd 202,2),(.nd 204,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 43,1),(.nd 51,0),[]),((.nd 51,0),(.nd 43,1),[]),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(252,204),(253,200),(202,254),(257,43),(255,249),(261,206),(210,262),(263,208),(268,238),(259,265),(271,214),(218,272),(273,216),(278,248),(269,275),(281,222),(226,282)],0,0,[]⟩
def ckUA3_r15 : LS10Net := ⟨293,[⟨292,.ep,[]⟩,⟨291,.ep,[]⟩,⟨290,.en,[]⟩,⟨289,.en,[]⟩,⟨288,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨287,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨286,.A,[]⟩,⟨285,.A,[]⟩,⟨284,.en,[]⟩,⟨283,.ep,[]⟩,⟨282,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨281,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨280,.L,[]⟩,⟨279,.L,[]⟩,⟨278,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨276,.A,[]⟩,⟨275,.A,[]⟩,⟨274,.en,[]⟩,⟨273,.ep,[]⟩,⟨272,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨271,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨270,.L,[]⟩,⟨269,.L,[]⟩,⟨268,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨266,.A,[]⟩,⟨265,.A,[]⟩,⟨264,.en,[]⟩,⟨260,.L,[]⟩,⟨259,.L,[]⟩,⟨258,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨256,.L,[]⟩,⟨250,.A,[]⟩,⟨248,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨246,.L,[]⟩,⟨240,.A,[]⟩,⟨238,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨236,.L,[]⟩,⟨230,.A,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨222,.en,[]⟩,⟨218,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨216,.N,[]⟩,⟨214,.en,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩],[((.nd 260,2),(.nd 292,0),xGenSegs),((.nd 292,0),(.nd 260,2),xInvSegs),((.nd 230,0),(.nd 291,0),[]),((.nd 291,0),(.nd 230,0),[]),((.nd 236,0),(.nd 259,2),[⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 259,2),(.nd 236,0),[⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 260,1),(.nd 290,0),[]),((.nd 290,0),(.nd 260,1),[]),((.nd 259,1),(.nd 289,0),[]),((.nd 289,0),(.nd 259,1),[]),((.nd 258,1),(.nd 49,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,0),(.nd 258,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 285,0),(.nd 279,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 279,0),(.nd 285,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 258,0),(.nd 288,0),[]),((.nd 288,0),(.nd 258,0),[]),((.nd 51,0),(.nd 287,0),[]),((.nd 287,0),(.nd 51,0),[]),((.nd 256,1),(.nd 286,0),[]),((.nd 286,0),(.nd 256,1),[]),((.nd 286,2),(.nd 288,2),[]),((.nd 288,2),(.nd 286,2),[]),((.nd 286,1),(.nd 287,2),[]),((.nd 287,2),(.nd 286,1),[]),((.nd 285,2),(.nd 288,1),[]),((.nd 288,1),(.nd 285,2),[]),((.nd 285,1),(.nd 287,1),[]),((.nd 287,1),(.nd 285,1),[]),((.nd 250,2),(.nd 284,0),[]),((.nd 284,0),(.nd 250,2),[]),((.nd 224,0),(.nd 283,0),[]),((.nd 283,0),(.nd 224,0),[]),((.nd 250,1),(.nd 280,0),[]),((.nd 280,0),(.nd 250,1),[]),((.nd 226,0),(.nd 282,0),xInvSegs),((.nd 282,0),(.nd 226,0),xGenSegs),((.nd 222,0),(.nd 281,0),[]),((.nd 281,0),(.nd 222,0),[]),((.nd 282,2),(.nd 280,2),[]),((.nd 280,2),(.nd 282,2),[]),((.nd 282,1),(.nd 279,2),[]),((.nd 279,2),(.nd 282,1),[]),((.nd 281,2),(.nd 280,1),[]),((.nd 280,1),(.nd 281,2),[]),((.nd 281,1),(.nd 279,1),[]),((.nd 279,1),(.nd 281,1),[]),((.nd 248,1),(.nd 32,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,0),(.nd 248,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 275,0),(.nd 269,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 269,0),(.nd 275,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 248,0),(.nd 278,0),[]),((.nd 278,0),(.nd 248,0),[]),((.nd 49,2),(.nd 277,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 277,0),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 246,1),(.nd 276,0),[]),((.nd 276,0),(.nd 246,1),[]),((.nd 276,2),(.nd 278,2),[]),((.nd 278,2),(.nd 276,2),[]),((.nd 276,1),(.nd 277,2),[]),((.nd 277,2),(.nd 276,1),[]),((.nd 275,2),(.nd 278,1),[]),((.nd 278,1),(.nd 275,2),[]),((.nd 275,1),(.nd 277,1),[]),((.nd 277,1),(.nd 275,1),[]),((.nd 240,2),(.nd 274,0),[]),((.nd 274,0),(.nd 240,2),[]),((.nd 216,0),(.nd 273,0),[]),((.nd 273,0),(.nd 216,0),[]),((.nd 240,1),(.nd 270,0),[]),((.nd 270,0),(.nd 240,1),[]),((.nd 218,0),(.nd 272,0),xInvSegs),((.nd 272,0),(.nd 218,0),xGenSegs),((.nd 214,0),(.nd 271,0),[]),((.nd 271,0),(.nd 214,0),[]),((.nd 272,2),(.nd 270,2),[]),((.nd 270,2),(.nd 272,2),[]),((.nd 272,1),(.nd 269,2),[]),((.nd 269,2),(.nd 272,1),[]),((.nd 271,2),(.nd 270,1),[]),((.nd 270,1),(.nd 271,2),[]),((.nd 271,1),(.nd 269,1),[]),((.nd 269,1),(.nd 271,1),[]),((.nd 238,1),(.nd 15,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 15,0),(.nd 238,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 265,0),(.nd 259,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 259,0),(.nd 265,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 238,0),(.nd 268,0),[]),((.nd 268,0),(.nd 238,0),[]),((.nd 32,2),(.nd 267,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 267,0),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 236,1),(.nd 266,0),[]),((.nd 266,0),(.nd 236,1),[]),((.nd 266,2),(.nd 268,2),[]),((.nd 268,2),(.nd 266,2),[]),((.nd 266,1),(.nd 267,2),[]),((.nd 267,2),(.nd 266,1),[]),((.nd 265,2),(.nd 268,1),[]),((.nd 268,1),(.nd 265,2),[]),((.nd 265,1),(.nd 267,1),[]),((.nd 267,1),(.nd 265,1),[]),((.nd 230,2),(.nd 264,0),[]),((.nd 264,0),(.nd 230,2),[]),((.nd 230,1),(.nd 260,0),[]),((.nd 260,0),(.nd 230,1),[]),((.nd 226,1),(.nd 256,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 256,0),(.nd 226,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 258,2),(.nd 256,2),[]),((.nd 256,2),(.nd 258,2),[]),((.nd 224,1),(.nd 250,0),[]),((.nd 250,0),(.nd 224,1),[]),((.nd 218,1),(.nd 246,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 246,0),(.nd 218,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 248,2),(.nd 246,2),[]),((.nd 246,2),(.nd 248,2),[]),((.nd 216,1),(.nd 240,0),[]),((.nd 240,0),(.nd 216,1),[]),((.nd 238,2),(.nd 236,2),[]),((.nd 236,2),(.nd 238,2),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 216,2),(.nd 218,2),[]),((.nd 218,2),(.nd 216,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(268,238),(259,265),(271,214),(218,272),(273,216),(278,248),(269,275),(281,222),(226,282),(283,224),(51,287),(288,258),(279,285),(291,230)],0,0,[]⟩
def ckUA3_r16 : LS10Net := ⟨299,[⟨298,.en,[]⟩,⟨297,.en,[]⟩,⟨296,.ep,[]⟩,⟨295,.ep,[]⟩,⟨294,.en,[]⟩,⟨293,.en,[]⟩,⟨292,.ep,[]⟩,⟨291,.ep,[]⟩,⟨290,.en,[]⟩,⟨289,.en,[]⟩,⟨288,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨287,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨286,.A,[]⟩,⟨285,.A,[]⟩,⟨284,.en,[]⟩,⟨283,.ep,[]⟩,⟨282,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-2)⟩,(-2)⟩]⟩,⟨280,.L,[]⟩,⟨279,.L,[]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨276,.A,[]⟩,⟨274,.en,[]⟩,⟨270,.L,[]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨266,.A,[]⟩,⟨264,.en,[]⟩,⟨260,.L,[]⟩,⟨258,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨256,.L,[]⟩,⟨250,.A,[]⟩,⟨246,.L,[]⟩,⟨240,.A,[]⟩,⟨236,.L,[]⟩,⟨230,.A,[]⟩,⟨226,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩]⟩,⟨224,.N,[]⟩,⟨51,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨15,.A,[]⟩,⟨14,.L,[]⟩],[((.nd 280,1),(.nd 298,0),[]),((.nd 298,0),(.nd 280,1),[]),((.nd 279,1),(.nd 297,0),[]),((.nd 297,0),(.nd 279,1),[]),((.nd 246,0),(.nd 32,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,0),(.nd 246,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 293,0),(.nd 277,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,1),(.nd 293,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 276,2),(.nd 246,2),[]),((.nd 246,2),(.nd 276,2),[]),((.nd 270,2),(.nd 296,0),xGenSegs),((.nd 296,0),(.nd 270,2),xInvSegs),((.nd 240,0),(.nd 295,0),[]),((.nd 295,0),(.nd 240,0),[]),((.nd 270,1),(.nd 294,0),[]),((.nd 294,0),(.nd 270,1),[]),((.nd 236,0),(.nd 15,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 15,0),(.nd 236,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 266,2),(.nd 236,2),[]),((.nd 236,2),(.nd 266,2),[]),((.nd 260,2),(.nd 292,0),xGenSegs),((.nd 292,0),(.nd 260,2),xInvSegs),((.nd 230,0),(.nd 291,0),[]),((.nd 291,0),(.nd 230,0),[]),((.nd 260,1),(.nd 290,0),[]),((.nd 290,0),(.nd 260,1),[]),((.nd 258,1),(.nd 49,0),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,0),(.nd 258,1),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 285,0),(.nd 279,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 279,0),(.nd 285,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 258,0),(.nd 288,0),[]),((.nd 288,0),(.nd 258,0),[]),((.nd 51,0),(.nd 287,0),[]),((.nd 287,0),(.nd 51,0),[]),((.nd 256,1),(.nd 286,0),[]),((.nd 286,0),(.nd 256,1),[]),((.nd 286,2),(.nd 288,2),[]),((.nd 288,2),(.nd 286,2),[]),((.nd 286,1),(.nd 287,2),[]),((.nd 287,2),(.nd 286,1),[]),((.nd 285,2),(.nd 288,1),[]),((.nd 288,1),(.nd 285,2),[]),((.nd 285,1),(.nd 287,1),[]),((.nd 287,1),(.nd 285,1),[]),((.nd 250,2),(.nd 284,0),[]),((.nd 284,0),(.nd 250,2),[]),((.nd 224,0),(.nd 283,0),[]),((.nd 283,0),(.nd 224,0),[]),((.nd 250,1),(.nd 280,0),[]),((.nd 280,0),(.nd 250,1),[]),((.nd 226,0),(.nd 282,0),xInvSegs),((.nd 282,0),(.nd 226,0),xGenSegs),((.nd 282,2),(.nd 280,2),[]),((.nd 280,2),(.nd 282,2),[]),((.nd 282,1),(.nd 279,2),[]),((.nd 279,2),(.nd 282,1),[]),((.nd 49,2),(.nd 277,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 277,0),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 246,1),(.nd 276,0),[]),((.nd 276,0),(.nd 246,1),[]),((.nd 276,1),(.nd 277,2),[]),((.nd 277,2),(.nd 276,1),[]),((.nd 240,2),(.nd 274,0),[]),((.nd 274,0),(.nd 240,2),[]),((.nd 240,1),(.nd 270,0),[]),((.nd 270,0),(.nd 240,1),[]),((.nd 32,2),(.nd 267,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 267,0),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 236,1),(.nd 266,0),[]),((.nd 266,0),(.nd 236,1),[]),((.nd 266,1),(.nd 267,2),[]),((.nd 267,2),(.nd 266,1),[]),((.nd 230,2),(.nd 264,0),[]),((.nd 264,0),(.nd 230,2),[]),((.nd 230,1),(.nd 260,0),[]),((.nd 260,0),(.nd 230,1),[]),((.nd 226,1),(.nd 256,0),[⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩]),((.nd 256,0),(.nd 226,1),[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩]),((.nd 258,2),(.nd 256,2),[]),((.nd 256,2),(.nd 258,2),[]),((.nd 224,1),(.nd 250,0),[]),((.nd 250,0),(.nd 224,1),[]),((.nd 224,2),(.nd 226,2),[]),((.nd 226,2),(.nd 224,2),[]),((.nd 15,2),(.root,0),xGenSegs),((.root,0),(.nd 15,2),xInvSegs),((.nd 51,2),(.nd 51,1),[]),((.nd 51,1),(.nd 51,2),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 15,1),(.nd 14,0),[]),((.nd 14,0),(.nd 15,1),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(226,282),(283,224),(51,287),(288,258),(279,285),(291,230),(236,15),(295,240),(246,32)],0,0,[]⟩
def ckUA3_r17 : LS10Net := ⟨309,[⟨308,.ep,[]⟩,⟨307,.en,[]⟩,⟨306,.ep,[]⟩,⟨305,.en,[]⟩,⟨304,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩]⟩,⟨303,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩]⟩,⟨302,.L,[]⟩,⟨301,.L,[]⟩,⟨300,.ep,[]⟩,⟨299,.ep,[]⟩,⟨298,.en,[]⟩,⟨297,.en,[]⟩,⟨296,.ep,[]⟩,⟨294,.en,[]⟩,⟨293,.en,[]⟩,⟨292,.ep,[]⟩,⟨290,.en,[]⟩,⟨289,.en,[]⟩,⟨286,.A,[]⟩,⟨284,.en,[]⟩,⟨280,.L,[]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨276,.A,[]⟩,⟨274,.en,[]⟩,⟨270,.L,[]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨266,.A,[]⟩,⟨264,.en,[]⟩,⟨260,.L,[]⟩,⟨256,.L,[]⟩,⟨250,.A,[]⟩,⟨246,.L,[]⟩,⟨49,.A,[]⟩,⟨48,.L,[]⟩,⟨32,.A,[]⟩,⟨31,.L,[]⟩,⟨14,.L,[]⟩],[((.nd 274,0),(.nd 308,0),[]),((.nd 308,0),(.nd 274,0),[]),((.nd 270,0),(.nd 307,0),[]),((.nd 307,0),(.nd 270,0),[]),((.nd 266,2),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨DyadPos.half,(-5)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨6,(-3)⟩,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.root,0),(.nd 266,2),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,5⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨6,(-5)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 266,0),(.nd 14,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨DyadPos.half,(-4)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨6,(-3)⟩,(-1)⟩]),((.nd 14,0),(.nd 266,0),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨6,(-4)⟩,1⟩]),((.nd 264,0),(.nd 306,0),[]),((.nd 306,0),(.nd 264,0),[]),((.nd 260,0),(.nd 305,0),[]),((.nd 305,0),(.nd 260,0),[]),((.nd 256,0),(.nd 49,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 49,0),(.nd 256,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 297,0),(.nd 301,0),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 301,0),(.nd 297,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 286,2),(.nd 256,2),[]),((.nd 256,2),(.nd 286,2),[]),((.nd 304,0),(.nd 303,0),[]),((.nd 303,0),(.nd 304,0),[]),((.nd 286,1),(.nd 302,0),[]),((.nd 302,0),(.nd 286,1),[]),((.nd 304,2),(.nd 302,2),[]),((.nd 302,2),(.nd 304,2),[]),((.nd 304,1),(.nd 301,2),[]),((.nd 301,2),(.nd 304,1),[]),((.nd 303,2),(.nd 302,1),[]),((.nd 302,1),(.nd 303,2),[]),((.nd 303,1),(.nd 301,1),[]),((.nd 301,1),(.nd 303,1),[]),((.nd 280,2),(.nd 300,0),xGenSegs),((.nd 300,0),(.nd 280,2),xInvSegs),((.nd 250,0),(.nd 299,0),[]),((.nd 299,0),(.nd 250,0),[]),((.nd 280,1),(.nd 298,0),[]),((.nd 298,0),(.nd 280,1),[]),((.nd 246,0),(.nd 32,0),[⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 32,0),(.nd 246,0),[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨2,(-4)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 293,0),(.nd 277,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,1),(.nd 293,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 276,2),(.nd 246,2),[]),((.nd 246,2),(.nd 276,2),[]),((.nd 270,2),(.nd 296,0),xGenSegs),((.nd 296,0),(.nd 270,2),xInvSegs),((.nd 270,1),(.nd 294,0),[]),((.nd 294,0),(.nd 270,1),[]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 260,2),(.nd 292,0),xGenSegs),((.nd 292,0),(.nd 260,2),xInvSegs),((.nd 260,1),(.nd 290,0),[]),((.nd 290,0),(.nd 260,1),[]),((.nd 256,1),(.nd 286,0),[]),((.nd 286,0),(.nd 256,1),[]),((.nd 250,2),(.nd 284,0),[]),((.nd 284,0),(.nd 250,2),[]),((.nd 250,1),(.nd 280,0),[]),((.nd 280,0),(.nd 250,1),[]),((.nd 49,2),(.nd 277,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 277,0),(.nd 49,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 246,1),(.nd 276,0),[]),((.nd 276,0),(.nd 246,1),[]),((.nd 276,1),(.nd 277,2),[]),((.nd 277,2),(.nd 276,1),[]),((.nd 32,2),(.nd 267,0),[⟨DyadPos.half,2⟩,⟨DyadPos.half,1⟩]),((.nd 267,0),(.nd 32,2),[⟨DyadPos.two,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 266,1),(.nd 267,2),[]),((.nd 267,2),(.nd 266,1),[]),((.nd 49,1),(.nd 48,0),[]),((.nd 48,0),(.nd 49,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 32,1),(.nd 31,0),[]),((.nd 31,0),(.nd 32,1),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[]),((.nd 14,2),(.nd 14,1),[]),((.nd 14,1),(.nd 14,2),[])],[(246,32),(299,250),(303,304),(301,297),(256,49),(260,305),(306,264),(14,266),(270,307),(308,274)],0,0,[]⟩
def ckUA3_r18 : LS10Net := ⟨315,[⟨314,.en,[]⟩,⟨313,.ep,[]⟩,⟨312,.en,[]⟩,⟨311,.ep,[]⟩,⟨310,.ep,[]⟩,⟨309,.en,[]⟩,⟨308,.ep,[]⟩,⟨307,.en,[]⟩,⟨302,.L,[]⟩,⟨300,.ep,[]⟩,⟨298,.en,[]⟩,⟨296,.ep,[]⟩,⟨294,.en,[]⟩,⟨293,.en,[]⟩,⟨292,.ep,[]⟩,⟨290,.en,[]⟩,⟨289,.en,[]⟩,⟨286,.A,[]⟩,⟨284,.en,[]⟩,⟨280,.L,[]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨276,.A,[]⟩,⟨274,.en,[]⟩,⟨270,.L,[]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨48,.L,[]⟩,⟨31,.L,[]⟩],[((.nd 267,2),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨DyadPos.half,(-5)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨6,(-3)⟩,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.root,0),(.nd 267,2),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,5⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨6,(-5)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 292,0),(.nd 314,0),xInvSegs),((.nd 314,0),(.nd 292,0),xGenSegs),((.nd 290,0),(.nd 313,0),[]),((.nd 313,0),(.nd 290,0),[]),((.nd 286,2),(.nd 277,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,0),(.nd 286,2),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 286,0),(.nd 48,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨DyadPos.half,(-4)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨6,(-3)⟩,(-1)⟩]),((.nd 48,0),(.nd 286,0),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨6,(-4)⟩,1⟩]),((.nd 311,0),(.nd 312,0),[]),((.nd 312,0),(.nd 311,0),[]),((.nd 302,1),(.nd 302,2),[]),((.nd 302,2),(.nd 302,1),[]),((.nd 284,0),(.nd 310,0),[]),((.nd 310,0),(.nd 284,0),[]),((.nd 280,0),(.nd 309,0),[]),((.nd 309,0),(.nd 280,0),[]),((.nd 276,2),(.nd 267,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,0),(.nd 276,2),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 276,0),(.nd 31,0),[⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨DyadPos.half,(-4)⟩,⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨6,(-3)⟩,(-1)⟩]),((.nd 31,0),(.nd 276,0),[⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨6,(-4)⟩,1⟩]),((.nd 274,0),(.nd 308,0),[]),((.nd 308,0),(.nd 274,0),[]),((.nd 270,0),(.nd 307,0),[]),((.nd 307,0),(.nd 270,0),[]),((.nd 286,1),(.nd 302,0),[]),((.nd 302,0),(.nd 286,1),[]),((.nd 280,2),(.nd 300,0),xGenSegs),((.nd 300,0),(.nd 280,2),xInvSegs),((.nd 280,1),(.nd 298,0),[]),((.nd 298,0),(.nd 280,1),[]),((.nd 293,0),(.nd 277,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,1),(.nd 293,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 270,2),(.nd 296,0),xGenSegs),((.nd 296,0),(.nd 270,2),xInvSegs),((.nd 270,1),(.nd 294,0),[]),((.nd 294,0),(.nd 270,1),[]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 276,1),(.nd 277,2),[]),((.nd 277,2),(.nd 276,1),[]),((.nd 48,2),(.nd 48,1),[]),((.nd 48,1),(.nd 48,2),[]),((.nd 31,2),(.nd 31,1),[]),((.nd 31,1),(.nd 31,2),[])],[(270,307),(308,274),(31,276),(280,309),(310,284),(311,312),(48,286),(313,290),(292,314)],0,0,[]⟩
def ckUA3_r19 : LS10Net := ⟨319,[⟨318,.en,[]⟩,⟨317,.ep,[]⟩,⟨316,.en,[]⟩,⟨315,.ep,[]⟩,⟨314,.en,[]⟩,⟨302,.L,[]⟩,⟨300,.ep,[]⟩,⟨298,.en,[]⟩,⟨296,.ep,[]⟩,⟨294,.en,[]⟩,⟨293,.en,[]⟩,⟨292,.ep,[]⟩,⟨289,.en,[]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩],[((.nd 302,0),(.nd 277,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,0),(.nd 302,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 300,0),(.nd 318,0),xInvSegs),((.nd 318,0),(.nd 300,0),xGenSegs),((.nd 298,0),(.nd 317,0),[]),((.nd 317,0),(.nd 298,0),[]),((.nd 277,2),(.nd 267,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,0),(.nd 277,2),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 296,0),(.nd 316,0),xInvSegs),((.nd 316,0),(.nd 296,0),xGenSegs),((.nd 294,0),(.nd 315,0),[]),((.nd 315,0),(.nd 294,0),[]),((.nd 267,2),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨DyadPos.half,(-5)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨6,(-3)⟩,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.root,0),(.nd 267,2),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,5⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨6,(-5)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 292,0),(.nd 314,0),xInvSegs),((.nd 314,0),(.nd 292,0),xGenSegs),((.nd 302,1),(.nd 302,2),[]),((.nd 302,2),(.nd 302,1),[]),((.nd 293,0),(.nd 277,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,1),(.nd 293,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩])],[(292,314),(315,294),(296,316),(317,298),(300,318),(302,277)],0,0,[]⟩
def ckUA3_r20 : LS10Net := ⟨319,[⟨302,.L,[]⟩,⟨293,.en,[]⟩,⟨289,.en,[]⟩,⟨277,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩],[((.nd 302,0),(.nd 277,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,0),(.nd 302,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 277,2),(.nd 267,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨DyadPos.half,(-2)⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,0),(.nd 277,2),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 267,2),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨DyadPos.half,(-5)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨6,(-3)⟩,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.root,0),(.nd 267,2),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,5⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨6,(-5)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 302,1),(.nd 302,2),[]),((.nd 302,2),(.nd 302,1),[]),((.nd 293,0),(.nd 277,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 277,1),(.nd 293,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩])],[(302,277)],0,0,[]⟩
def ckUA3_r21 : LS10Net := ⟨323,[⟨322,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩]⟩,⟨321,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩]⟩,⟨320,.L,[]⟩,⟨319,.L,[]⟩,⟨293,.en,[]⟩,⟨289,.en,[]⟩,⟨267,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩],[((.nd 322,0),(.nd 321,0),[]),((.nd 321,0),(.nd 322,0),[]),((.nd 267,0),(.nd 320,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨2,(-2)⟩,(-2)⟩]),((.nd 320,0),(.nd 267,0),[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨1,(-2)⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨2,(-4)⟩,2⟩]),((.nd 293,0),(.nd 319,0),[⟨DyadPos.half,(-1)⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,1⟩]),((.nd 319,0),(.nd 293,0),[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨DyadPos.half,(-1)⟩]),((.nd 322,2),(.nd 320,2),[]),((.nd 320,2),(.nd 322,2),[]),((.nd 322,1),(.nd 319,2),[]),((.nd 319,2),(.nd 322,1),[]),((.nd 321,2),(.nd 320,1),[]),((.nd 320,1),(.nd 321,2),[]),((.nd 321,1),(.nd 319,1),[]),((.nd 319,1),(.nd 321,1),[]),((.nd 267,2),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨DyadPos.half,(-5)⟩,⟨⟨0,(-2)⟩,(-4)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨6,(-3)⟩,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.root,0),(.nd 267,2),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,5⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨6,(-5)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 289,0),(.nd 267,1),[⟨⟨2,(-2)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-3)⟩,1⟩]),((.nd 267,1),(.nd 289,0),[⟨⟨2,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩])],[(319,293),(320,267),(321,322)],1,0,[([⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩],[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨2,(-2)⟩,(-2)⟩])]⟩
def ckUA3_r22 : LS10Net := ⟨329,[⟨328,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨1,(-7)⟩,5⟩,⟨⟨0,(-7)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨0,(-5)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩]⟩,⟨327,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨1,(-7)⟩,5⟩,⟨⟨0,(-7)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨0,(-5)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩]⟩,⟨326,.L,[]⟩,⟨325,.L,[]⟩,⟨324,.en,[]⟩,⟨323,.ep,[]⟩,⟨322,.N,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩]⟩,⟨321,.P,[⟨DyadPos.half,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,4⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩]⟩,⟨289,.en,[]⟩],[((.root,0),(.nd 326,0),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-8)⟩,6⟩,⟨⟨1,(-9)⟩,7⟩,⟨⟨0,(-9)⟩,6⟩,⟨⟨0,(-7)⟩,5⟩,⟨⟨0,(-8)⟩,4⟩,⟨⟨0,(-7)⟩,3⟩,⟨⟨0,(-6)⟩,2⟩,⟨⟨0,(-6)⟩,1⟩,⟨⟨2,(-5)⟩,0⟩,⟨⟨0,(-2)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 326,0),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-6)⟩,⟨⟨1,(-2)⟩,(-7)⟩,⟨⟨0,(-3)⟩,(-6)⟩,⟨⟨0,(-2)⟩,(-5)⟩,⟨⟨0,(-4)⟩,(-4)⟩,⟨⟨0,(-4)⟩,(-3)⟩,⟨⟨0,(-4)⟩,(-2)⟩,⟨⟨0,(-5)⟩,(-1)⟩,⟨⟨2,(-5)⟩,0⟩,⟨DyadPos.one,(-2)⟩,⟨DyadPos.one,(-1)⟩]),((.nd 289,0),(.nd 325,0),[⟨DyadPos.half,(-1)⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨1,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨DyadPos.one,(-1)⟩]),((.nd 325,0),(.nd 289,0),[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨1,(-2)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨DyadPos.half,1⟩]),((.nd 322,2),(.nd 328,0),[]),((.nd 328,0),(.nd 322,2),[]),((.nd 321,2),(.nd 327,0),[]),((.nd 327,0),(.nd 321,2),[]),((.nd 328,2),(.nd 326,2),[]),((.nd 326,2),(.nd 328,2),[]),((.nd 328,1),(.nd 325,2),[]),((.nd 325,2),(.nd 328,1),[]),((.nd 327,2),(.nd 326,1),[]),((.nd 326,1),(.nd 327,2),[]),((.nd 327,1),(.nd 325,1),[]),((.nd 325,1),(.nd 327,1),[]),((.nd 322,1),(.nd 324,0),[]),((.nd 324,0),(.nd 322,1),[]),((.nd 321,1),(.nd 323,0),[]),((.nd 323,0),(.nd 321,1),[]),((.nd 322,0),(.nd 321,0),[]),((.nd 321,0),(.nd 322,0),[])],[(321,322),(325,289)],1,1,[([⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩],[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨2,(-2)⟩,(-2)⟩])]⟩
def ckUA3_r23 : LS10Net := ⟨331,[⟨326,.L,[]⟩],[((.nd 326,1),(.nd 326,2),[]),((.nd 326,2),(.nd 326,1),[]),((.root,0),(.nd 326,0),[⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-8)⟩,6⟩,⟨⟨1,(-9)⟩,7⟩,⟨⟨0,(-9)⟩,6⟩,⟨⟨0,(-7)⟩,5⟩,⟨⟨0,(-8)⟩,4⟩,⟨⟨0,(-7)⟩,3⟩,⟨⟨0,(-6)⟩,2⟩,⟨⟨0,(-6)⟩,1⟩,⟨⟨2,(-5)⟩,0⟩,⟨⟨0,(-2)⟩,2⟩,⟨DyadPos.half,1⟩]),((.nd 326,0),(.root,0),[⟨⟨0,(-2)⟩,(-3)⟩,⟨⟨0,(-2)⟩,(-6)⟩,⟨⟨1,(-2)⟩,(-7)⟩,⟨⟨0,(-3)⟩,(-6)⟩,⟨⟨0,(-2)⟩,(-5)⟩,⟨⟨0,(-4)⟩,(-4)⟩,⟨⟨0,(-4)⟩,(-3)⟩,⟨⟨0,(-4)⟩,(-2)⟩,⟨⟨0,(-5)⟩,(-1)⟩,⟨⟨2,(-5)⟩,0⟩,⟨DyadPos.one,(-2)⟩,⟨DyadPos.one,(-1)⟩])],[],1,1,[([⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨2,(-2)⟩,(-1)⟩],[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨2,(-2)⟩,(-2)⟩])]⟩

section
set_option maxRecDepth 8192

theorem ckUA3_raw_eq : ls10CompileRaw utDirectUA3KI3 = (ckUA3_net0, ckUA3_arcs0) := rfl
theorem ckUA3_adj_eq : ls10BuildAdj ckUA3_arcs0 = ckUA3_adj := rfl
theorem ckUA3_starts_eq : ckUA3_adj.filter (fun e => !isSkPort e.1) = ckUA3_starts := rfl

theorem ckUA3_spl1_eq : ls10SpliceList ckUA3_adj ckUA3_net0 (ckUA3_starts.take 32) = ckUA3_spl1 := rfl
theorem ckUA3_spl2_eq : ls10SpliceList ckUA3_adj ckUA3_spl1 ((ckUA3_starts.drop 32).take 32) = ckUA3_spl2 := rfl
theorem ckUA3_spl3_eq : ls10SpliceList ckUA3_adj ckUA3_spl2 ((ckUA3_starts.drop 64).take 32) = ckUA3_spl3 := rfl
theorem ckUA3_spl4_eq : ls10SpliceList ckUA3_adj ckUA3_spl3 ((ckUA3_starts.drop 96).take 32) = ckUA3_spl4 := rfl
theorem ckUA3_spl5_eq : ls10SpliceList ckUA3_adj ckUA3_spl4 ((ckUA3_starts.drop 128).take 32) = ckUA3_spl5 := rfl
theorem ckUA3_spl6_eq : ls10SpliceList ckUA3_adj ckUA3_spl5 (ckUA3_starts.drop 160) = ckUA3_spl6 := rfl

theorem ckUA3_compile_eq : ls10CompileNet utDirectUA3KI3 = ckUA3_spl6 := by
  unfold ls10CompileNet ls10SpliceArcs
  rw [ckUA3_raw_eq]
  simp only [↓reduceIte, List.foldl_nil]
  rw [ckUA3_adj_eq, ckUA3_starts_eq]
  have hpart :
      ckUA3_starts =
      (ckUA3_starts.take 32) ++
      ((ckUA3_starts.drop 32).take 32) ++
      ((ckUA3_starts.drop 64).take 32) ++
      ((ckUA3_starts.drop 96).take 32) ++
      ((ckUA3_starts.drop 128).take 32) ++
      (ckUA3_starts.drop 160) := rfl
  rw [hpart, ls10SpliceList_append, ls10SpliceList_append, ls10SpliceList_append,
      ls10SpliceList_append, ls10SpliceList_append,
      ckUA3_spl1_eq, ckUA3_spl2_eq, ckUA3_spl3_eq, ckUA3_spl4_eq, ckUA3_spl5_eq, ckUA3_spl6_eq]

theorem ckUA3_r1_eq  : ls10RunExact 8 ckUA3_spl6 = some ckUA3_r1  := rfl
theorem ckUA3_r2_eq  : ls10RunExact 8 ckUA3_r1   = some ckUA3_r2  := rfl
theorem ckUA3_r3_eq  : ls10RunExact 8 ckUA3_r2   = some ckUA3_r3  := rfl
theorem ckUA3_r4_eq  : ls10RunExact 8 ckUA3_r3   = some ckUA3_r4  := rfl
theorem ckUA3_r5_eq  : ls10RunExact 8 ckUA3_r4   = some ckUA3_r5  := rfl
theorem ckUA3_r6_eq  : ls10RunExact 8 ckUA3_r5   = some ckUA3_r6  := rfl
theorem ckUA3_r7_eq  : ls10RunExact 8 ckUA3_r6   = some ckUA3_r7  := rfl
theorem ckUA3_r8_eq  : ls10RunExact 8 ckUA3_r7   = some ckUA3_r8  := rfl
theorem ckUA3_r9_eq  : ls10RunExact 8 ckUA3_r8   = some ckUA3_r9  := rfl
theorem ckUA3_r10_eq : ls10RunExact 8 ckUA3_r9   = some ckUA3_r10 := rfl
theorem ckUA3_r11_eq : ls10RunExact 8 ckUA3_r10  = some ckUA3_r11 := rfl
theorem ckUA3_r12_eq : ls10RunExact 8 ckUA3_r11  = some ckUA3_r12 := rfl
theorem ckUA3_r13_eq : ls10RunExact 8 ckUA3_r12  = some ckUA3_r13 := rfl
theorem ckUA3_r14_eq : ls10RunExact 8 ckUA3_r13  = some ckUA3_r14 := rfl
theorem ckUA3_r15_eq : ls10RunExact 8 ckUA3_r14  = some ckUA3_r15 := rfl
theorem ckUA3_r16_eq : ls10RunExact 8 ckUA3_r15  = some ckUA3_r16 := rfl
theorem ckUA3_r17_eq : ls10RunExact 8 ckUA3_r16  = some ckUA3_r17 := rfl
theorem ckUA3_r18_eq : ls10RunExact 8 ckUA3_r17  = some ckUA3_r18 := rfl
theorem ckUA3_r19_eq : ls10RunExact 8 ckUA3_r18  = some ckUA3_r19 := rfl
theorem ckUA3_r20_eq : ls10RunExact 5 ckUA3_r19  = some ckUA3_r20 := rfl
theorem ckUA3_r21_eq : ls10RunExact 1 ckUA3_r20  = some ckUA3_r21 := rfl
theorem ckUA3_r22_eq : ls10RunExact 2 ckUA3_r21  = some ckUA3_r22 := rfl
theorem ckUA3_r23_eq : ls10RunExact 5 ckUA3_r22  = some ckUA3_r23 := rfl

end

theorem ckUA3_run_157 : ls10RunExact 157 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r20 := by
  rw [ckUA3_compile_eq]
  have h16  : ls10RunExact 16  ckUA3_spl6 = some ckUA3_r2  := (ls10RunExact_add 8   8 ckUA3_spl6 ckUA3_r1  ckUA3_r1_eq).trans  ckUA3_r2_eq
  have h24  : ls10RunExact 24  ckUA3_spl6 = some ckUA3_r3  := (ls10RunExact_add 16  8 ckUA3_spl6 ckUA3_r2  h16).trans          ckUA3_r3_eq
  have h32  : ls10RunExact 32  ckUA3_spl6 = some ckUA3_r4  := (ls10RunExact_add 24  8 ckUA3_spl6 ckUA3_r3  h24).trans          ckUA3_r4_eq
  have h40  : ls10RunExact 40  ckUA3_spl6 = some ckUA3_r5  := (ls10RunExact_add 32  8 ckUA3_spl6 ckUA3_r4  h32).trans          ckUA3_r5_eq
  have h48  : ls10RunExact 48  ckUA3_spl6 = some ckUA3_r6  := (ls10RunExact_add 40  8 ckUA3_spl6 ckUA3_r5  h40).trans          ckUA3_r6_eq
  have h56  : ls10RunExact 56  ckUA3_spl6 = some ckUA3_r7  := (ls10RunExact_add 48  8 ckUA3_spl6 ckUA3_r6  h48).trans          ckUA3_r7_eq
  have h64  : ls10RunExact 64  ckUA3_spl6 = some ckUA3_r8  := (ls10RunExact_add 56  8 ckUA3_spl6 ckUA3_r7  h56).trans          ckUA3_r8_eq
  have h72  : ls10RunExact 72  ckUA3_spl6 = some ckUA3_r9  := (ls10RunExact_add 64  8 ckUA3_spl6 ckUA3_r8  h64).trans          ckUA3_r9_eq
  have h80  : ls10RunExact 80  ckUA3_spl6 = some ckUA3_r10 := (ls10RunExact_add 72  8 ckUA3_spl6 ckUA3_r9  h72).trans          ckUA3_r10_eq
  have h88  : ls10RunExact 88  ckUA3_spl6 = some ckUA3_r11 := (ls10RunExact_add 80  8 ckUA3_spl6 ckUA3_r10 h80).trans          ckUA3_r11_eq
  have h96  : ls10RunExact 96  ckUA3_spl6 = some ckUA3_r12 := (ls10RunExact_add 88  8 ckUA3_spl6 ckUA3_r11 h88).trans          ckUA3_r12_eq
  have h104 : ls10RunExact 104 ckUA3_spl6 = some ckUA3_r13 := (ls10RunExact_add 96  8 ckUA3_spl6 ckUA3_r12 h96).trans          ckUA3_r13_eq
  have h112 : ls10RunExact 112 ckUA3_spl6 = some ckUA3_r14 := (ls10RunExact_add 104 8 ckUA3_spl6 ckUA3_r13 h104).trans         ckUA3_r14_eq
  have h120 : ls10RunExact 120 ckUA3_spl6 = some ckUA3_r15 := (ls10RunExact_add 112 8 ckUA3_spl6 ckUA3_r14 h112).trans         ckUA3_r15_eq
  have h128 : ls10RunExact 128 ckUA3_spl6 = some ckUA3_r16 := (ls10RunExact_add 120 8 ckUA3_spl6 ckUA3_r15 h120).trans         ckUA3_r16_eq
  have h136 : ls10RunExact 136 ckUA3_spl6 = some ckUA3_r17 := (ls10RunExact_add 128 8 ckUA3_spl6 ckUA3_r16 h128).trans         ckUA3_r17_eq
  have h144 : ls10RunExact 144 ckUA3_spl6 = some ckUA3_r18 := (ls10RunExact_add 136 8 ckUA3_spl6 ckUA3_r17 h136).trans         ckUA3_r18_eq
  have h152 : ls10RunExact 152 ckUA3_spl6 = some ckUA3_r19 := (ls10RunExact_add 144 8 ckUA3_spl6 ckUA3_r18 h144).trans         ckUA3_r19_eq
  exact (ls10RunExact_add 152 5 ckUA3_spl6 ckUA3_r19 h152).trans ckUA3_r20_eq

theorem ckUA3_run_158 : ls10RunExact 158 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r21 :=
  (ls10RunExact_add 157 1 _ ckUA3_r20 ckUA3_run_157).trans ckUA3_r21_eq

theorem ckUA3_run_160 : ls10RunExact 160 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r22 :=
  (ls10RunExact_add 158 2 _ ckUA3_r21 ckUA3_run_158).trans ckUA3_r22_eq

theorem ckUA3_run_165 : ls10RunExact 165 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r23 :=
  (ls10RunExact_add 160 5 _ ckUA3_r22 ckUA3_run_160).trans ckUA3_r23_eq

/-- **`[机证]` PILLAR 2 HEADLINE #1 — EXACT PURE-KERNEL `LS10FusedNet` (`fast_path=false`) `SqFF ≥ 1` & HALTING CERTIFICATE ON `utDirectUA3KI3`!**
    Closes Sprint 50B's `[开放]` question permanently: the closed UTLC term `utDirectUA3KI3 = utUA (utUA (utUA KI_3))`
    (`astSize = 83`) compiles to a 67-node `LS10` net, fires `wMid · wMid = wMid^2` (`ab = (0,0)`, `P: 7 → 9`) at step `158`
    (`allSqFF: 0 → 1`), fires principal wire `wMid^2` at step `160` (`evalSqFF: 0 → 1`), and halts cleanly at step `165`
    in a single-node `I` normal form! -/
theorem theorem_ls10_utDirectUA3KI3_halting_and_sqff :
    utDirectUA3KI3.isClosed = true ∧
    utDirectUA3KI3.astSize = 83 ∧
    ls10RunExact 157 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r20 ∧
    ckUA3_r20.allSqFF = 0 ∧ ckUA3_r20.evalSqFF = 0 ∧
    ls10RunExact 158 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r21 ∧
    ckUA3_r21.allSqFF = 1 ∧ ckUA3_r21.evalSqFF = 0 ∧
    ls10RunExact 160 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r22 ∧
    ckUA3_r22.allSqFF = 1 ∧ ckUA3_r22.evalSqFF = 1 ∧
    ls10RunExact 165 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r23 ∧
    ckUA3_r23.todo = [] ∧
    ckUA3_r23.nodes = [⟨326, .L, []⟩] ∧
    ckUA3_r23.allSqFF = 1 ∧
    ckUA3_r23.evalSqFF = 1 ∧
    ckUA3_r23.sqWires = [(wMid.segs, (PAHomeo.comp wMid wMid).segs)] ∧
    wMid.ab = abZero ∧
    wMid.pieces = 7 ∧
    (PAHomeo.comp wMid wMid).ab = abZero ∧
    (PAHomeo.comp wMid wMid).pieces = 9 := by
  refine ⟨by decide, by decide, ckUA3_run_157, rfl, rfl,
          ckUA3_run_158, rfl, rfl,
          ckUA3_run_160, rfl, rfl,
          ckUA3_run_165, rfl, rfl, rfl, rfl,
          by decide, by decide, by decide, by decide, by decide⟩

/-- **`[机证]` PILLAR 2 HEADLINE #2 — REFUTATION OF UNIVERSAL `LS10_SqFF = 0`!**
    Permanently closes Sprint 50B's `[开放]` conjecture: closed UTLC terms under exact `LS10FusedNet`
    (`fast_path=false`) DO trigger genuine `[F,F]` self-squaring (`allSqFF ≥ 1` AND `evalSqFF ≥ 1`)! -/
theorem theorem_ls10_sqff_zero_refuted :
    ¬ (∀ t : UTTerm, t.isClosed = true →
        ∀ n net', ls10RunExact n (ls10CompileNet t) = some net' →
          net'.allSqFF = 0 ∧ net'.evalSqFF = 0) := by
  intro hall
  have h := hall utDirectUA3KI3 (by decide) 165 ckUA3_r23 ckUA3_run_165
  have h1 : ckUA3_r23.allSqFF = 1 := rfl
  omega

/-- **`[机证]` PILLAR 2 HEADLINE #3 — HIGHWAY #2 (`SegSLP` + `DetPolyRAM`) SURVIVES `LS10_SqFF ≥ 1` UNSCATHED!**
    Unifies:
    1. `LS10_SqFF ≥ 1` IS real (`utDirectUA3KI3` fires `wMid · wMid = wMid^2` at step 158 and evaluates it at step 160);
    2. EVERY iterated power `wMid^n`, `wA^n`, `wMid^{2^k}`, `wA^{2^k}` stays strictly CONSTANT `SegSLP` size (`≤ 20` / `≤ 21`) with `O(k)` `DetPolyRAM` evaluation;
    3. ANY disjoint-support `{L^{3j}(wA)}^{e_j}` product stays `O(m)` (`≤ 22m + 2`) independent of exponents;
    4. General online `compSegSLP` achieves exact soundness and `O(|G| + K·d + |H|)` size under `K` breakpoint overlaps;
    5. Under `NonFFCompBound` + `SubaddAtAmp` + `ddAmpM ≤ O(log u)`, Highway #2 yields constructive `DetPolyRAM`! -/
theorem theorem_highway2_survives_ls10_sqff :
    (∃ t : UTTerm, t.isClosed = true ∧
      ∃ n net', ls10RunExact n (ls10CompileNet t) = some net' ∧
        net'.todo = [] ∧ 1 ≤ net'.allSqFF ∧ 1 ≤ net'.evalSqFF ∧
        net'.sqWires = [(wMid.segs, (PAHomeo.comp wMid wMid).segs)]) ∧
    (∀ k : Nat, ∃ G : SegSLP, G.toPA = iterSq wMid k ∧ G.size ≤ 20 ∧
      G.totalEvalSteps ≤ 80 * (k + 3) + 1) ∧
    (∀ k : Nat, ∃ G : SegSLP, G.toPA = iterSq wA k ∧ G.size ≤ 21 ∧
      G.totalEvalSteps ≤ 84 * (k + 3) + 1) ∧
    (∀ (es : List Nat), (∀ e ∈ es, 1 ≤ e) →
      ∃ G : SegSLP, G.toPA = utUADisjointProduct 0 es ∧ G.size ≤ 22 * es.length + 2) ∧
    (∀ (M : CompMeasure) (B_nonFF C_B d a c K C_R r u c_comp : Nat),
      1 ≤ c_comp → c_comp ≤ 2 ^ a →
      ∀ (t : QuotDeriv) (G : SegSLP),
        G.toPA = t.eval →
        G.size ≤ M.mu t.eval →
        log2Nat (G.maxReps + 1) ≤ C_R * (u + 1) ^ r →
        B_nonFF ≤ C_B * (u + 1) ^ d →
        t.NonFFCompBound M B_nonFF →
        t.SubaddAtAmp M c_comp →
        t.ddAmpM M ≤ c * log2Nat (u + 1) + K →
        (∀ x : DyadPos, evalSegSLP G x = t.eval.evalPt x) ∧
        G.totalEvalSteps ≤ 4 * (C_B + 2) * (2 ^ (a + 1)) ^ K * (C_R + 2) * (u + 1) ^ ((a + 1) * c + d + r) + 1) := by
  refine ⟨⟨utDirectUA3KI3, by decide, 165, ckUA3_r23, ckUA3_run_165, rfl, by decide, by decide, by decide⟩,
          fun k => let ⟨G, hpa, hsz, _, hst⟩ := theorem_compSegSLP_self_pow_const.2.2.1 k; ⟨G, hpa, hsz, hst⟩,
          fun k => let ⟨G, hpa, hsz, _, hst⟩ := theorem_compSegSLP_self_pow_const.2.2.2 k; ⟨G, hpa, hsz, hst⟩,
          theorem_utUA_disjoint_family_segslp,
          fun M B_nonFF C_B d a c K C_R r u c_comp hc1 hca t G hrep hsz hlog hB hnonFF hsub hdd =>
            let hdet := theorem_hierarchical_segSlp_log_dd_amp_detPolyRAM
              M B_nonFF C_B d a c K C_R r u c_comp hc1 hca t G hrep hsz hlog hB hnonFF hsub hdd
            ⟨hdet.2.1, hdet.2.2⟩⟩

/-- **`[机证]` TRACK 51B GRAND MASTER CAPSTONE (`track51b_segslp_composition_and_ls10_utua_crucible_master`)!**
    Combines ALL FOUR PILLARS (1A Disjoint `compSegSLP`, 1B General Overlap-Tracked `compSegSLP`,
    1C Closed-Form `wMid^n`/`wA^{2^k}`/`{L^{3j}(wA)}^{e_j}` + Raw-vs-`SegSLP` `dd_amp_quot` Separation,
    and Pillar 2 Pure-Kernel `LS10_SqFF ≥ 1` Certification + Highway #2 Survival) with ZERO `Classical.choice`! -/
theorem track51b_segslp_composition_and_ls10_utua_crucible_master :
    -- (1) Pillar 1A: Disjoint-support `compSegSLPDisjoint` soundness, commutativity, & additive size
    (∀ (A B : BoxedSegSLP) (hdisj : A.hi.cmp B.lo ≠ .gt),
      (compSegSLPDisjoint A B hdisj).toPA = PAHomeo.comp A.toPA B.toPA ∧
      (compSegSLPDisjoint A B hdisj).toPA = PAHomeo.comp B.toPA A.toPA ∧
      (compSegSLPDisjoint A B hdisj).size ≤ A.core.size + B.core.size + 5) ∧
    -- (2) Pillar 1A: Disjoint-support chain linear `SegSLP` bound
    (∀ bs : List BoxedSegSLP, DisjointBoxChain bs →
      ∃ G : SegSLP, G.toPA = foldCompPA bs ∧ G.size ≤ sumCoreSizes bs + 3 * bs.length + 2) ∧
    -- (3) Pillar 1B: General online `compSegSLP` exact soundness & overlap-tracked size bound
    (∀ (G : SegSLP) (H : PAHomeo),
      let GH := compSegSLP G H
      let K := overlapBreaks G H
      GH.toPA = PAHomeo.comp G.toPA H ∧
      GH.size ≤ G.size + 21 * K * (G.dagDepth + 2) + 2 * H.pieces + 1) ∧
    -- (4) Pillar 1C: Constant-size `SegSLP` (`≤ 20`/`≤ 21`) & `O(k)` `DetPolyRAM` for `wMid^{2^k}` & `wA^{2^k}`
    (∀ k : Nat,
      (∃ G : SegSLP, G.toPA = iterSq wMid k ∧ G.size ≤ 20 ∧ G.totalEvalSteps ≤ 80 * (k + 3) + 1) ∧
      (∃ G : SegSLP, G.toPA = iterSq wA k ∧ G.size ≤ 21 ∧ G.totalEvalSteps ≤ 84 * (k + 3) + 1)) ∧
    -- (5) Pillar 1C: Raw `dd_amp_quot = Ω(n)` vs constant `SegSLP` & stabilizing-measure `dd_amp_quot = O(1)`
    ((∀ n, 1 ≤ n → n - 1 ≤ (wMidChainDeriv n).ddAmpM rawPieceMeasure ∧ HasSegSlpBound (paPow wMid n) 20) ∧
     (∀ (M : CompMeasure) (N : Nat),
       (∀ m, N ≤ m → M.mu (paPow wMid (m + 1)) ≤ M.mu (paPow wMid m)) →
       ∀ n, (wMidChainDeriv n).ddAmpM M ≤ N + wMidDeriv.ddAmpM M)) ∧
    -- (6) Pillar 2: Pure-kernel `LS10FusedNet` (`fast_path=false`) `SqFF ≥ 1` witness & universal `SqFF = 0` refutation
    (utDirectUA3KI3.isClosed = true ∧ utDirectUA3KI3.astSize = 83 ∧
     ls10RunExact 165 (ls10CompileNet utDirectUA3KI3) = some ckUA3_r23 ∧
     ckUA3_r23.todo = [] ∧ ckUA3_r23.allSqFF = 1 ∧ ckUA3_r23.evalSqFF = 1 ∧
     ¬ (∀ t : UTTerm, t.isClosed = true →
         ∀ n net', ls10RunExact n (ls10CompileNet t) = some net' →
           net'.allSqFF = 0 ∧ net'.evalSqFF = 0)) := by
  refine ⟨fun A B h => let r := theorem_compSegSLP_disjoint_sound_and_size A B h; ⟨r.1, r.2.1, r.2.2.2.1⟩,
          fun bs h => let ⟨G, h1, h2, _⟩ := theorem_compSegSLP_disjoint_chain_linear bs h; ⟨G, h1, h2⟩,
          fun G H => let r := theorem_compSegSLP_overlap_size_bound G H; ⟨r.1, r.2.2.1⟩,
          fun k => ⟨theorem_highway2_survives_ls10_sqff.2.1 k, theorem_highway2_survives_ls10_sqff.2.2.1 k⟩,
          ⟨fun n hn => ⟨(theorem_linear_dd_raw_vs_const_dd_segslp.1 n hn).1,
                        theorem_linear_dd_raw_vs_const_dd_segslp.2.2.1 n hn⟩,
           theorem_linear_dd_raw_vs_const_dd_segslp.2.2.2.2⟩,
          ⟨by decide, by decide, ckUA3_run_165, rfl, rfl, rfl, theorem_ls10_sqff_zero_refuted⟩⟩

end S8S10.SegSLPCompositionAndLS10UtUACrucible
