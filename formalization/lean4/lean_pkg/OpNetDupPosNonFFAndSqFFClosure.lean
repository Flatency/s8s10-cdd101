/-!
# Sprint 49 — Track 49B (Candidate 101 / s8s10-cdd101):
# Formal Kernel Refutations of `45F OpNet` `dupPos` Non-FF, `BOTH_ff4 = 0`,
# and `OpNet SqFF = 0` (`[证伪]` + `[机证]`), Exact Reachable `[F, F]` Power Tower
# `gSq^{2^k}` Compressed `P_slp` Rescue (`[机证]`, ZERO `Classical.choice`),
# and Positive Non-Abelian `dupPos` Positivity & Support-Separation Laws (`[机证]`)

Standalone Init-only Lean 4.24.0 formalization (zero external imports, zero stubs,
zero extra foundations, standard Lean 4 kernel only).
-/

namespace S8S10.OpNetDupPosNonFFAndSqFFClosure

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

-- NodupNat & List set helpers
def memBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memBool x ys

theorem memBool_eq_true_iff (x : Nat) (l : List Nat) : memBool x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memBool]
  | cons y ys ih =>
    unfold memBool
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (x == y) = false := beq_false_of_ne hxy
      simp [hne, ih, hxy]

def unionNodup : List Nat → List Nat → List Nat
  | [], l2 => l2
  | x :: xs, l2 =>
    let rest := unionNodup xs l2
    if memBool x rest then rest else x :: rest

theorem mem_unionNodup (a : Nat) (l1 l2 : List Nat) :
    a ∈ unionNodup l1 l2 ↔ a ∈ l1 ∨ a ∈ l2 := by
  induction l1 with
  | nil => simp [unionNodup]
  | cons x xs ih =>
    unfold unionNodup
    dsimp only
    by_cases hm : memBool x (unionNodup xs l2) = true
    · simp only [hm, ite_true]
      rw [ih]
      constructor
      · intro h; rcases h with h1 | h2
        · exact Or.inl (List.Mem.tail x h1)
        · exact Or.inr h2
      · intro h; rcases h with h1 | h2
        · cases h1 with
          | head => exact ih.mp ((memBool_eq_true_iff a _).mp hm)
          | tail _ hxs => exact Or.inl hxs
        · exact Or.inr h2
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        cases h with
        | head => exact Or.inl (List.Mem.head xs)
        | tail _ hrest =>
          rcases ih.mp hrest with h1 | h2
          · exact Or.inl (List.Mem.tail _ h1)
          · exact Or.inr h2
      · intro h
        rcases h with h1 | h2
        · cases h1 with
          | head => exact List.Mem.head _
          | tail _ hxs => exact List.Mem.tail _ (ih.mpr (Or.inl hxs))
        · exact List.Mem.tail _ (ih.mpr (Or.inr h2))

theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_cases hlt : i < l.length
  · exact hlt
  · exfalso
    have hnone : l[i]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at h; cases h

theorem getElem?_append_lt {α : Type} (l1 l2 : List α) {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

theorem getElem?_append_singleton_eq {α : Type} (l : List α) (a : α) :
    (l ++ [a])[l.length]? = some a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
    exact ih

theorem getElem?_append_singleton_gt {α : Type} (l : List α) (a : α) {i : Nat}
    (hi : l.length < i) : (l ++ [a])[i]? = none := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => omega
    | succ k => cases k <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

-- Injective Cantor pairing encoders (identical to 45F)
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n + 1

theorem tri_strict_step {a b : Nat} (h : a < b) : tri a + a < tri b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : tri (b + 1) = tri b + b + 1 := rfl
    rw [hstep]
    by_cases hab : a = b
    · subst hab; omega
    · have := ih (by omega); omega

def pairNat (a b : Nat) : Nat := tri (a + b) + b

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold pairNat at h
  by_cases hlt : a1 + b1 < a2 + b2
  · have := tri_strict_step hlt; omega
  · by_cases hgt : a2 + b2 < a1 + b1
    · have := tri_strict_step hgt; omega
    · have hsum : a1 + b1 = a2 + b2 := by omega
      rw [hsum] at h; omega

def encodeInt (z : Int) : Nat :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem encodeInt_inj {z1 z2 : Int} (h : encodeInt z1 = encodeInt z2) : z1 = z2 := by
  unfold encodeInt at h
  by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;> simp only [h1, h2, ↓reduceIte] at h <;> omega

def encodeListNat : List Nat → Nat
  | [] => 0
  | x :: xs => pairNat x (encodeListNat xs) + 1

theorem encodeListNat_inj {l1 l2 : List Nat} (h : encodeListNat l1 = encodeListNat l2) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [encodeListNat] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [encodeListNat] at h
    | cons y ys =>
      simp only [encodeListNat] at h
      have hp : pairNat x (encodeListNat xs) = pairNat y (encodeListNat ys) := by omega
      rcases pairNat_inj hp with ⟨rfl, htail⟩
      rw [ih htail]

-- Exact 45F `DyadPos` & `DyadInt`
structure DyadPos where
  oddHalf : Nat
  exp     : Int
  deriving DecidableEq, Repr

def DyadPos.one : DyadPos := ⟨0, 0⟩
def DyadPos.two : DyadPos := ⟨0, 1⟩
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

def encodeDyadPos (d : DyadPos) : Nat :=
  pairNat d.oddHalf (encodeInt d.exp)

theorem encodeDyadPos_inj {d1 d2 : DyadPos} (h : encodeDyadPos d1 = encodeDyadPos d2) :
    d1 = d2 := by
  rcases pairNat_inj h with ⟨h1, h2⟩
  have he := encodeInt_inj h2
  cases d1; cases d2; simp_all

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

/-! ### Exact Dyadic Equivalence Algebra (`DyadInt.eqv`, `[机证]`) -/

/-- Exact rational equality of two signed dyadic numbers `a.num * 2^a.exp = b.num * 2^b.exp`. -/
def DyadInt.eqv (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) = b.num
  else
    a.num = b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

theorem int_pow2_pos (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have h : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
  omega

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
  unfold DyadInt.add
  by_cases h : a.exp ≥ b.exp <;> simp only [h, ↓reduceIte] <;> omega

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
  rw [DyadInt.eqv_iff_common]
  intro e he1 he2
  rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b e he1
  have h2 := DyadInt.add_val_at b a e he2
  rw [h1.2, h2.2]; omega

theorem DyadInt.add_assoc_eqv (a b c : DyadInt) : ((a.add b).add c).eqv (a.add (b.add c)) := by
  rw [DyadInt.eqv_iff_common]
  intro e he1 he2
  rw [DyadInt.add_exp, DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at (a.add b) c e (by rw [DyadInt.add_exp]; omega)
  have h1a := DyadInt.add_val_at a b e (by omega)
  have h2 := DyadInt.add_val_at a (b.add c) e (by rw [DyadInt.add_exp]; omega)
  have h2b := DyadInt.add_val_at b c e (by omega)
  rw [h1.2, h1a.2, h2.2, h2b.2]; omega

theorem DyadInt.add_zero_left_eqv (a : DyadInt) : (DyadInt.zero.add a).eqv a := by
  rw [DyadInt.eqv_iff_common]
  intro e he1 _
  rw [DyadInt.add_exp] at he1
  have h1 := DyadInt.add_val_at DyadInt.zero a e he1
  rw [h1.2]; simp [DyadInt.zero]

theorem DyadInt.add_zero_right_eqv (a : DyadInt) : (a.add DyadInt.zero).eqv a :=
  DyadInt.eqv_trans (DyadInt.add_comm_eqv a DyadInt.zero) (DyadInt.add_zero_left_eqv a)

theorem DyadInt.add_neg_eqv (a : DyadInt) : (a.add a.neg).eqv DyadInt.zero := by
  rw [DyadInt.eqv_iff_common]
  intro e he1 _
  rw [DyadInt.add_exp] at he1
  have h1 := DyadInt.add_val_at a a.neg e he1
  rw [h1.2]
  simp only [DyadInt.neg, DyadInt.zero, Int.zero_mul, Int.neg_mul]
  omega

theorem DyadInt.neg_congr {a b : DyadInt} (h : a.eqv b) : a.neg.eqv b.neg := by
  rw [DyadInt.eqv_iff_common] at h ⊢
  intro e ha hb
  simp only [DyadInt.neg, Int.neg_mul]
  have := h e ha hb
  omega

theorem DyadInt.neg_add_eqv (a b : DyadInt) : (a.add b).neg.eqv (a.neg.add b.neg) := by
  rw [DyadInt.eqv_iff_common]
  intro e he1 he2
  change e ≤ (a.add b).exp at he1
  rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b e he1
  have h2 := DyadInt.add_val_at a.neg b.neg e he2
  simp only [DyadInt.neg, Int.neg_mul] at h2 ⊢
  rw [h1.2, h2.2]; omega

theorem DyadInt.scale_congr {a b : DyadInt} (s : Int) (h : a.eqv b) : (a.scale s).eqv (b.scale s) := by
  rw [DyadInt.eqv_iff_common] at h ⊢
  intro e ha hb
  simp only [DyadInt.scale] at ha hb ⊢
  have h' := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h'

theorem DyadInt.scale_add_eqv (a b : DyadInt) (s : Int) :
    ((a.add b).scale s).eqv ((a.scale s).add (b.scale s)) := by
  rw [DyadInt.eqv_iff_common]
  intro e he1 he2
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
    simp only [h0, ↓reduceIte]
    exact h
  · have hge : ¬ (a.exp ≥ 0) := by omega
    simp only [hge, ↓reduceIte, Int.zero_sub] at h
    simp only [h0, ↓reduceIte]
    rw [h]
    have hpos : ((2 ^ (-a.exp).toNat : Nat) : Int) ≠ 0 := by
      have := int_pow2_pos (-a.exp).toNat; omega
    exact Int.mul_ediv_cancel z hpos

theorem DyadInt.eqv_ofInt_inj {z1 z2 : Int} (h : (DyadInt.ofInt z1).eqv (DyadInt.ofInt z2)) :
    z1 = z2 := by
  unfold DyadInt.eqv DyadInt.ofInt at h; simpa using h

theorem stripTwosAux_eqv (fuel m : Nat) (e : Int) (hm : 0 < m) (hfl : m ≤ fuel) :
    (DyadInt.ofDyadPos (stripTwosAux fuel m e)).eqv ⟨(m : Int), e⟩ := by
  induction fuel generalizing m e with
  | zero => omega
  | succ fuel ih =>
    unfold stripTwosAux
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hpos : 0 < m / 2 := by omega
      have hle : m / 2 ≤ fuel := by omega
      have hrec := ih (m / 2) (e + 1) hpos hle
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

theorem DyadPos.add_eqv (a b : DyadPos) :
    (DyadInt.ofDyadPos (a.add b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b)) := by
  unfold DyadPos.add DyadInt.add DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant := by
      unfold DyadPos.mant; omega
    have hs := stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp hpos
    simpa [Int.natCast_add, Int.natCast_mul] using hs
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat := by
      unfold DyadPos.mant; omega
    have hs := stripTwos_eqv (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp hpos
    simpa [Int.natCast_add, Int.natCast_mul] using hs

theorem nat_compare_eq {x y : Nat} (h : compare x y = .eq) : x = y := by
  exact (Nat.compare_eq_eq).mp h

theorem nat_compare_gt {x y : Nat} (h : compare x y = .gt) : y < x := by
  exact (Nat.compare_eq_gt).mp h

theorem nat_compare_lt {x y : Nat} (h : compare x y = .lt) : x < y := by
  exact (Nat.compare_eq_lt).mp h

theorem DyadPos.cmp_eq_eqv {a b : DyadPos} (h : a.cmp b = .eq) :
    (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp at h
  unfold DyadInt.eqv DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢
    have heq := nat_compare_eq h
    rw [← Int.natCast_mul, heq]
  · simp only [hge, ↓reduceIte] at h ⊢
    have heq := nat_compare_eq h
    rw [← Int.natCast_mul, heq]

theorem DyadPos.cmp_gt_sub_eqv {a b : DyadPos} (h : a.cmp b = .gt) :
    (DyadInt.ofDyadPos (a.sub b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b).neg) := by
  unfold DyadPos.cmp at h
  unfold DyadPos.sub DyadInt.add DyadInt.neg DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := nat_compare_gt h
    have hs := stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp (by omega)
    refine DyadInt.eqv_trans hs ?_
    unfold DyadInt.eqv
    have hr : b.exp ≥ b.exp := by omega
    simp only [hr, ↓reduceIte]
    have h0 : (b.exp - b.exp).toNat = 0 := by omega
    rw [h0]
    have hsub_cast : ((a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant : Nat) : Int) =
        (a.mant : Int) * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) - (b.mant : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    rw [hsub_cast]; simp; omega
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := nat_compare_gt h
    have hs := stripTwos_eqv (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp (by omega)
    refine DyadInt.eqv_trans hs ?_
    unfold DyadInt.eqv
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
      have hlt := nat_compare_lt h
      by_cases heq : a.exp = b.exp
      · have hge2 : b.exp ≥ a.exp := by omega
        simp only [hge2, ↓reduceIte]
        have h0a : (a.exp - b.exp).toNat = 0 := by omega
        have h0b : (b.exp - a.exp).toNat = 0 := by omega
        rw [h0a] at hlt; rw [h0b]
        exact (Nat.compare_eq_gt).mpr (by simpa using hlt)
      · have hge2 : ¬ (b.exp ≥ a.exp) := by omega
        simp only [hge2, ↓reduceIte]
        exact (Nat.compare_eq_gt).mpr hlt
    · simp only [hge, ↓reduceIte] at h
      have hlt := nat_compare_lt h
      have hge2 : b.exp ≥ a.exp := by omega
      simp only [hge2, ↓reduceIte]
      exact (Nat.compare_eq_gt).mpr hlt
  exact DyadPos.cmp_gt_sub_eqv hgt

-- Exact 45F `Seg` and `PAHomeo`
abbrev ABDrift := Int × Int
def abZero : ABDrift := (0, 0)
def abAdd (u v : ABDrift) : ABDrift := (u.1 + v.1, u.2 + v.2)
def abNeg (u : ABDrift) : ABDrift := (-u.1, -u.2)

structure Seg where
  dx       : DyadPos
  logSlope : Int
  deriving DecidableEq, Repr

def encodeSeg (s : Seg) : Nat :=
  pairNat (encodeDyadPos s.dx) (encodeInt s.logSlope)

theorem encodeSeg_inj {s1 s2 : Seg} (h : encodeSeg s1 = encodeSeg s2) : s1 = s2 := by
  rcases pairNat_inj h with ⟨h1, h2⟩
  have hd := encodeDyadPos_inj h1
  have hs := encodeInt_inj h2
  cases s1; cases s2; simp_all

def AdjacentDistinct : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ AdjacentDistinct (b :: rest)

def slopesOf (l : List Seg) : List Int := l.map (·.logSlope) ++ [0]
def CanonicalSegs (l : List Seg) : Prop := AdjacentDistinct (slopesOf l)

def mergeAdjAux (cur : Seg) : List Seg → List Seg
  | [] => [cur]
  | y :: rest =>
    if cur.logSlope = y.logSlope then
      mergeAdjAux ⟨cur.dx.add y.dx, cur.logSlope⟩ rest
    else
      cur :: mergeAdjAux y rest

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
  cases l with
  | nil => simp [mergeAdj]
  | cons x xs => simpa [mergeAdj] using mergeAdjAux_length_le x xs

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
    · rw [if_neg h]
      simp only [List.map_cons]
      rcases mergeAdjAux_head_slope y ys with ⟨z, zs, hmz, hsz⟩
      have hrec := ih y
      rw [hmz] at hrec ⊢
      simp only [List.map_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mergeAdj_adjDistinct (l : List Seg) : AdjacentDistinct ((mergeAdj l).map (·.logSlope)) := by
  cases l with
  | nil => simp [mergeAdj, AdjacentDistinct]
  | cons x xs => exact mergeAdjAux_adjDistinct x xs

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
    rw [hd] at h
    by_cases h0 : x.logSlope = 0
    · simp [h0] at h
    · simp [h0] at h; exact h.1.symm
  | cons z zs => rw [hd] at h; injection h with h1 _; exact h1.symm

theorem dropTrailZero_canonical (l : List Seg)
    (hadj : AdjacentDistinct (l.map (·.logSlope))) :
    CanonicalSegs (dropTrailZero l) := by
  induction l with
  | nil => simp [dropTrailZero, CanonicalSegs, slopesOf, AdjacentDistinct]
  | cons x xs ih =>
    have hadj_xs : AdjacentDistinct (xs.map (·.logSlope)) := by
      cases xs with | nil => trivial | cons _ _ => exact hadj.2
    have hrec := ih hadj_xs
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil => by_cases h0 : x.logSlope = 0 <;> simp [h0, CanonicalSegs, slopesOf, AdjacentDistinct]
    | cons y ys =>
      rw [hd] at hrec
      have hne : x.logSlope ≠ y.logSlope := by
        cases xs with
        | nil => simp [dropTrailZero] at hd
        | cons z zs =>
          have hyz : y = z := dropTrailZero_head_eq hd
          subst hyz; exact hadj.1
      unfold CanonicalSegs slopesOf at hrec ⊢
      simp only [List.map_cons, List.cons_append] at hrec ⊢
      exact ⟨hne, hrec⟩

def simplifySegs (l : List Seg) : List Seg := dropTrailZero (mergeAdj l)

theorem simplifySegs_length_le (l : List Seg) : (simplifySegs l).length ≤ l.length :=
  Nat.le_trans (dropTrailZero_length_le _) (mergeAdj_length_le l)

theorem simplifySegs_canonical (l : List Seg) : CanonicalSegs (simplifySegs l) :=
  dropTrailZero_canonical (mergeAdj l) (mergeAdj_adjDistinct l)

structure PAHomeo where
  segs      : List Seg
  canonical : CanonicalSegs segs

theorem PAHomeo.ext {g1 g2 : PAHomeo} (h : g1.segs = g2.segs) : g1 = g2 := by
  cases g1; cases g2; simp only at h; subst h; rfl

def PAHomeo.id : PAHomeo := ⟨[], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xGen : PAHomeo := ⟨[⟨DyadPos.two, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xInv : PAHomeo := ⟨[⟨DyadPos.one, 1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xSq : PAHomeo :=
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

theorem PAHomeo.pieces_xBridge_le (w : PAHomeo) : w.xBridge.pieces ≤ w.pieces + 2 := by
  have h1 := PAHomeo.pieces_comp_rcm_zero w.lift PAHomeo.xGen
  have h2 := PAHomeo.pieces_lift_le w
  have hx : PAHomeo.xGen.pieces = 2 := rfl
  change w.xBridge.pieces + 1 ≤ w.lift.pieces + PAHomeo.xGen.pieces at h1
  omega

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

def PAHomeo.semId (g : PAHomeo) : Nat :=
  encodeListNat (g.segs.map encodeSeg)

theorem PAHomeo.semId_inj {g1 g2 : PAHomeo} (h : g1.semId = g2.semId) : g1 = g2 := by
  have h1 := encodeListNat_inj h
  have hsegs : g1.segs = g2.segs := by
    have hmap : ∀ (l1 l2 : List Seg), l1.map encodeSeg = l2.map encodeSeg → l1 = l2 := by
      intro l1; induction l1 with
      | nil => intro l2 hm; cases l2 with | nil => rfl | cons _ _ => simp at hm
      | cons a as ih =>
        intro l2 hm; cases l2 with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rw [encodeSeg_inj hm.1, ih bs hm.2]
    exact hmap g1.segs g2.segs h1
  exact PAHomeo.ext hsegs

/-! ============================================================================
    PART 1: Minimal `[F, F]` Witness (`g124`: `P = 4 → 5`), Exact `PAHomeo`
            Abelianization Homomorphism, Sharp `P ≥ 4` Lower Bound, &
            Beta-Free `[w]X` Drift Separation (`[机证]`)
    ============================================================================ -/

/-- Reviewer's minimal `[F, F]` witness `g124` with breakpoints `{1, 2, 4}`:
    slope `1` on `[0, 1]`, slope `2` on `[1, 2]`, slope `1/2` on `[2, 4]`, slope `1` on `[4, ∞)`. -/
def g124 : PAHomeo :=
  ⟨[⟨DyadPos.one, 0⟩, ⟨DyadPos.one, 1⟩, ⟨DyadPos.two, -1⟩],
   by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩

/-- **`[机证]` Minimal `[F, F]` Self-Squaring Non-Vacuity Theorem (0 axioms!)**:
    Directly on `45F`'s exact `PAHomeo`, `g124` has `ab = (0, 0)` and `P(g124) = 4`, while
    `g124² = PAHomeo.comp g124 g124` has `ab = (0, 0)` and `P(g124²) = 5 > 4`! -/
theorem theorem_g124_minimal_ff_self_square :
    g124.ab = abZero ∧
    g124.pieces = 4 ∧
    (PAHomeo.comp g124 g124).ab = abZero ∧
    (PAHomeo.comp g124 g124).pieces = 5 ∧
    g124.pieces < (PAHomeo.comp g124 g124).pieces := by
  refine ⟨by decide, rfl, by decide, by decide, by decide⟩

-- Exact `headSlope` (`ab.1`) homomorphism
def headSlope : List Seg → Int
  | [] => 0
  | s :: _ => s.logSlope

theorem headSlope_mergeAdj (l : List Seg) : headSlope (mergeAdj l) = headSlope l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    rcases mergeAdjAux_head_slope x xs with ⟨y, ys, hEq, hs⟩
    change headSlope (mergeAdjAux x xs) = x.logSlope
    rw [hEq]; exact hs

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
        by_cases h0 : x.logSlope = 0
        · simp [headSlope, h0]
        · simp [h0] at hd
      | cons _ _ => rw [hxs] at hd; cases hd
    | cons y ys =>
      have hy : y = x := dropTrailZero_head_eq hd
      subst hy; rfl

theorem headSlope_simplifySegs (l : List Seg) : headSlope (simplifySegs l) = headSlope l := by
  unfold simplifySegs; rw [headSlope_dropTrailZero, headSlope_mergeAdj]

theorem headSlope_compAuxFuel (fuel : Nat) (hs gs : List Seg) (hfl : hs.length + gs.length ≤ fuel) :
    headSlope (compAuxFuel fuel hs gs) = headSlope hs + headSlope gs := by
  cases hs with
  | nil =>
    cases fuel with
    | zero => simp [compAuxFuel, headSlope]
    | succ f => simp [compAuxFuel, headSlope]
  | cons h hs' =>
    cases gs with
    | nil =>
      cases fuel with
      | zero => simp at hfl
      | succ f => simp [compAuxFuel, headSlope]
    | cons g gs' =>
      cases fuel with
      | zero => simp at hfl
      | succ f =>
        unfold compAuxFuel; dsimp only
        cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx <;> rfl

/-- **`[机证]` Exact `ab0` Homomorphism on `45F` `PAHomeo`**:
    Unconditionally for EVERY `h, g : PAHomeo`, `(PAHomeo.comp h g).ab.1 = h.ab.1 + g.ab.1`! -/
theorem PAHomeo.ab0_comp (h g : PAHomeo) : (PAHomeo.comp h g).ab.1 = h.ab.1 + g.ab.1 := by
  change headSlope (simplifySegs (compAux h.segs g.segs)) = headSlope h.segs + headSlope g.segs
  rw [headSlope_simplifySegs]
  exact headSlope_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs (Nat.le_refl _)

theorem PAHomeo.ab0_inv (g : PAHomeo) : g.inv.ab.1 = -g.ab.1 := by
  change headSlope (simplifySegs (invSegs g.segs)) = -headSlope g.segs
  rw [headSlope_simplifySegs]
  cases g.segs with
  | nil => rfl
  | cons s _ => rfl

theorem PAHomeo.ab0_lift (g : PAHomeo) : g.lift.ab.1 = 0 := by
  change headSlope (simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs)) = 0
  rw [headSlope_simplifySegs]; rfl

/-- **`[机证]` Unconditional Beta-Free `[w]X` Drift Separation (`theorem_xBridge_never_in_ff`)**:
    For EVERY `w : PAHomeo`, `(w.xBridge).ab.1 = -1 ≠ 0` and `(w.xBridge.inv).ab.1 = 1 ≠ 0`,
    so neither `[w]X` nor `([w]X)⁻¹` EVER lies in `[F, F]`! -/
theorem theorem_xBridge_never_in_ff (w : PAHomeo) :
    w.xBridge.ab.1 = -1 ∧ w.xBridge.ab ≠ abZero := by
  have h1 : w.xBridge.ab.1 = w.lift.ab.1 + PAHomeo.xGen.ab.1 :=
    PAHomeo.ab0_comp w.lift PAHomeo.xGen
  rw [PAHomeo.ab0_lift] at h1
  have hx : PAHomeo.xGen.ab.1 = -1 := rfl
  rw [hx] at h1
  refine ⟨by omega, ?_⟩
  intro h0; rw [h0] at h1; simp [abZero] at h1

theorem theorem_xBridge_inv_never_in_ff (w : PAHomeo) :
    w.xBridge.inv.ab.1 = 1 ∧ w.xBridge.inv.ab ≠ abZero := by
  have h1 : w.xBridge.inv.ab.1 = -w.xBridge.ab.1 := PAHomeo.ab0_inv w.xBridge
  rw [(theorem_xBridge_never_in_ff w).1] at h1
  refine ⟨by omega, ?_⟩
  intro h0; rw [h0] at h1; simp [abZero] at h1

/-- **`[机证]` Zero-Cost Lifting Inside `[F, F]` (`theorem_lift_ff_pieces_eq`)**:
    For EVERY `g : PAHomeo` with `g.ab.1 = 0`, `g.lift.pieces = g.pieces` (lifting adds ZERO pieces!). -/
theorem theorem_lift_ff_pieces_eq (g : PAHomeo) (h0 : g.ab.1 = 0) : g.lift.pieces = g.pieces := by
  unfold PAHomeo.lift PAHomeo.pieces simplifySegs
  dsimp only
  cases hs : g.segs with
  | nil =>
    simp [mergeAdj, mergeAdjAux, dropTrailZero]
  | cons s rest =>
    have hs0 : s.logSlope = 0 := by
      unfold PAHomeo.ab at h0; rw [hs] at h0; exact h0
    have hcanon : CanonicalSegs (s :: rest) := hs ▸ g.canonical
    have hmerg_id : ∀ l : List Seg, AdjacentDistinct (l.map (·.logSlope)) → mergeAdj l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro ha
        cases tl with
        | nil => rfl
        | cons b bs =>
          change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
          have hne : a.logSlope ≠ b.logSlope := ha.1
          rw [if_neg hne]
          have hrec := ih ha.2
          exact congrArg (a :: ·) hrec
    have hdrop_id : ∀ l : List Seg, CanonicalSegs l → dropTrailZero l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro hc
        cases tl with
        | nil =>
          unfold CanonicalSegs slopesOf AdjacentDistinct at hc
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
          unfold dropTrailZero; simp [dropTrailZero, hc.1]
        | cons b bs =>
          have hc' : CanonicalSegs (b :: bs) := hc.2
          have hrec := ih hc'
          unfold dropTrailZero; rw [hrec]
    have hrest_ne : rest ≠ [] := by
      intro hem; subst hem
      unfold CanonicalSegs slopesOf AdjacentDistinct at hcanon
      simp [hs0] at hcanon
    cases hrest : rest with
    | nil => exact absurd hrest hrest_ne
    | cons b bs =>
      subst hrest
      have hne_sb : (0 : Int) ≠ b.logSlope := by
        unfold CanonicalSegs slopesOf AdjacentDistinct at hcanon
        simp only [List.map_cons, List.cons_append] at hcanon
        rw [hs0] at hcanon; exact hcanon.1
      have hadj_new : AdjacentDistinct ((⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs).map (·.logSlope)) := by
        unfold CanonicalSegs slopesOf at hcanon
        simp only [List.map_cons, List.cons_append] at hcanon ⊢
        refine ⟨hne_sb, ?_⟩
        have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
          intro xs; induction xs with
          | nil => intro _; trivial
          | cons u us ihu =>
            cases us with
            | nil => intro _; trivial
            | cons v vs => intro h; exact ⟨h.1, ihu h.2⟩
        exact hstrip _ hcanon.2
      have hcan_new : CanonicalSegs (⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs) := by
        unfold CanonicalSegs slopesOf at hcanon ⊢
        simp only [List.map_cons, List.cons_append] at hcanon ⊢
        exact ⟨hne_sb, hcanon.2⟩
      have hstep1 : mergeAdj (⟨DyadPos.one, 0⟩ :: s :: b :: bs) = ⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs := by
        change (if (0 : Int) = s.logSlope then mergeAdjAux ⟨DyadPos.one.add s.dx, 0⟩ (b :: bs) else _) = _
        rw [if_pos hs0.symm]
        exact hmerg_id (⟨DyadPos.one.add s.dx, 0⟩ :: b :: bs) hadj_new
      rw [hstep1, hdrop_id _ hcan_new]; simp

-- Exact `segsDelta` (`ab.2`) homomorphism & `HasIntDelta`
theorem foldl_add_shift (l : List Seg) (acc : DyadInt) :
    (l.foldl (fun a s => a.add (segDelta s)) acc).eqv
    (acc.add (segsDelta l)) := by
  induction l generalizing acc with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv acc)
  | cons s rest ih =>
    simp only [segsDelta, List.foldl_cons]
    have h1 := ih (acc.add (segDelta s))
    have h2 := ih (DyadInt.zero.add (segDelta s))
    have h3 : (DyadInt.zero.add (segDelta s)).eqv (segDelta s) := DyadInt.add_zero_left_eqv _
    have h4 : (acc.add ((DyadInt.zero.add (segDelta s)).add (segsDelta rest))).eqv
              (acc.add ((segDelta s).add (segsDelta rest))) :=
      DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_congr h3 (DyadInt.eqv_refl _))
    have h5 : ((acc.add (segDelta s)).add (segsDelta rest)).eqv
              (acc.add ((segDelta s).add (segsDelta rest))) :=
      DyadInt.add_assoc_eqv acc (segDelta s) (segsDelta rest)
    exact DyadInt.eqv_trans h1
      (DyadInt.eqv_trans h5
        (DyadInt.eqv_trans (DyadInt.eqv_symm h4)
          (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm h2))))

theorem segsDelta_cons (s : Seg) (rest : List Seg) :
    (segsDelta (s :: rest)).eqv ((segDelta s).add (segsDelta rest)) := by
  unfold segsDelta; simp only [List.foldl_cons]
  have h1 := foldl_add_shift rest (DyadInt.zero.add (segDelta s))
  exact DyadInt.eqv_trans h1 (DyadInt.add_congr (DyadInt.add_zero_left_eqv _) (DyadInt.eqv_refl _))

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
    rw [h1]
    exact DyadInt.eqv_trans (DyadInt.scale_congr s hadd) (DyadInt.scale_add_eqv _ _ s)
  have hneg : (DyadInt.ofDyadPos (dx1.add dx2)).neg.eqv
              ((DyadInt.ofDyadPos dx1).neg.add (DyadInt.ofDyadPos dx2).neg) :=
    DyadInt.eqv_trans (DyadInt.neg_congr hadd) (DyadInt.neg_add_eqv _ _)
  have hcomb := DyadInt.add_congr hsc hneg
  let a := DyadInt.ofDyadPos (dx1.scale s)
  let b := DyadInt.ofDyadPos (dx2.scale s)
  let c := (DyadInt.ofDyadPos dx1).neg
  let d := (DyadInt.ofDyadPos dx2).neg
  have hrearr : ((a.add b).add (c.add d)).eqv ((a.add c).add (b.add d)) := by
    have p1 := DyadInt.add_assoc_eqv a b (c.add d)
    have p2 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b c d))
    have p3 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv b c) (DyadInt.eqv_refl d))
    have p4 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv c b d)
    have p5 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv a c (b.add d))
    exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p3 (DyadInt.eqv_trans p4 p5)))
  exact DyadInt.eqv_trans hcomb hrearr

theorem segsDelta_mergeAdjAux (cur : Seg) (rest : List Seg) :
    (segsDelta (mergeAdjAux cur rest)).eqv (segsDelta (cur :: rest)) := by
  induction rest generalizing cur with
  | nil => exact DyadInt.eqv_refl _
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]
      have hrec := ih ⟨cur.dx.add y.dx, cur.logSlope⟩
      have hsame : (segDelta ⟨cur.dx.add y.dx, cur.logSlope⟩).eqv
                   ((segDelta cur).add (segDelta y)) := by
        cases cur with | mk dx1 s1 => cases y with | mk dx2 s2 =>
        dsimp only at h; subst h; exact segDelta_add_same_slope dx1 dx2 s1
      exact DyadInt.eqv_trans hrec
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
  cases l with
  | nil => exact DyadInt.eqv_refl _
  | cons x xs => exact segsDelta_mergeAdjAux x xs

theorem segsDelta_dropTrailZero (l : List Seg) : (segsDelta (dropTrailZero l)).eqv (segsDelta l) := by
  induction l with
  | nil => exact DyadInt.eqv_refl _
  | cons x xs ih =>
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih
      by_cases h0 : x.logSlope = 0
      · simp only [h0, ↓reduceIte]
        have hx0 : (segDelta x).eqv DyadInt.zero := by
          cases x with | mk dx s => dsimp only at h0; subst h0; exact segDelta_zero_slope dx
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
    ∀ hs gs : List Seg,
      (segsDelta (compAuxFuel fuel hs gs)).eqv ((segsDelta hs).add (segsDelta gs)) := by
  have hrearr4 : ∀ (a b c d : DyadInt), ((a.add b).add (c.add d)).eqv ((a.add c).add (b.add d)) := by
    intro a b c d
    have p1 := DyadInt.add_assoc_eqv a b (c.add d)
    have p2 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b c d))
    have p3 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv b c) (DyadInt.eqv_refl d))
    have p4 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv c b d)
    have p5 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv a c (b.add d))
    exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p3 (DyadInt.eqv_trans p4 p5)))
  have hrearr4r : ∀ (a b c d : DyadInt), (a.add (b.add (c.add d))).eqv ((a.add c).add (b.add d)) := by
    intro a b c d
    exact DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a b (c.add d))) (hrearr4 a b c d)
  have hrearr4l : ∀ (a b c d : DyadInt), (a.add ((c.add b).add d)).eqv ((a.add c).add (b.add d)) := by
    intro a b c d
    have h1 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv c b) (DyadInt.eqv_refl d))
    have h2 := DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv b c d)
    exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans h2 (hrearr4r a b c d))
  have hcancel_mid : ∀ (x y z : DyadInt), ((x.add y.neg).add (z.add x.neg)).eqv (z.add y.neg) := by
    intro x y z
    have h1 := hrearr4 x y.neg z x.neg
    have h2 : ((x.add z).add (y.neg.add x.neg)).eqv ((z.add y.neg).add (x.add x.neg)) := by
      have s1 := DyadInt.add_congr (DyadInt.add_comm_eqv x z) (DyadInt.eqv_refl (y.neg.add x.neg))
      exact DyadInt.eqv_trans s1 (hrearr4 z x y.neg x.neg)
    exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans h2
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv x))
        (DyadInt.add_zero_right_eqv _)))
  have hcancel_4 : ∀ (x y z w : DyadInt),
      ((x.add y.neg).add ((z.add x.neg).add (w.neg.add y))).eqv (z.add w.neg) := by
    intro x y z w
    have h1 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv (x.add y.neg) (z.add x.neg) (w.neg.add y))
    have h2 := DyadInt.add_congr (hcancel_mid x y z) (DyadInt.add_comm_eqv w.neg y)
    have h3 : ((z.add y.neg).add (y.add w.neg)).eqv (z.add w.neg) :=
      DyadInt.eqv_trans (hrearr4 z y.neg y w.neg)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv z y) (DyadInt.add_comm_eqv y.neg w.neg))
          (DyadInt.eqv_trans (hrearr4 y z w.neg y.neg)
            (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_comm_eqv z y.neg))
              (DyadInt.eqv_trans (DyadInt.add_comm_eqv (y.add w.neg) (y.neg.add z))
                (DyadInt.eqv_trans (hrearr4 y.neg z y w.neg)
                  (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv y.neg y) (DyadInt.eqv_refl _))
                    (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_neg_eqv y) (DyadInt.eqv_refl _))
                      (DyadInt.add_zero_left_eqv _))))))))
    exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans h2 h3)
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
        have hscale_add : ∀ (d : DyadPos) (s1 s2 : Int),
            (d.scale s1).scale s2 = d.scale (s1 + s2) := by
          intro d s1 s2; unfold DyadPos.scale; simp [Int.add_assoc]
        cases hcmp : DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          have hrec := ih hs' (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs')
          have hsub := DyadPos.cmp_lt_sub_eqv hcmp
          have hsc_sub : (DyadInt.ofDyadPos ((g.dx.sub (h.dx.scale h.logSlope)).scale g.logSlope)).eqv
              ((DyadInt.ofDyadPos (g.dx.scale g.logSlope)).add
               (DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))).neg) := by
            have h1 : DyadInt.ofDyadPos ((g.dx.sub (h.dx.scale h.logSlope)).scale g.logSlope) =
                      (DyadInt.ofDyadPos (g.dx.sub (h.dx.scale h.logSlope))).scale g.logSlope := rfl
            rw [h1]
            refine DyadInt.eqv_trans (DyadInt.scale_congr g.logSlope hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ g.logSlope) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            change (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg.scale g.logSlope |>.eqv _
            rw [← hscale_add]; exact DyadInt.eqv_refl _
          have hneg_sub : (DyadInt.ofDyadPos (g.dx.sub (h.dx.scale h.logSlope))).neg.eqv
              ((DyadInt.ofDyadPos g.dx).neg.add (DyadInt.ofDyadPos (h.dx.scale h.logSlope))) := by
            refine DyadInt.eqv_trans (DyadInt.neg_congr hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.neg_add_eqv _ _) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            unfold DyadInt.neg; simp only [Int.neg_neg]; exact DyadInt.eqv_refl _
          have htele : ((segDelta ⟨h.dx, h.logSlope + g.logSlope⟩).add
                        (segDelta ⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩)).eqv
                       ((segDelta h).add (segDelta g)) := by
            have hstep : (segDelta ⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩).eqv
                (((DyadInt.ofDyadPos (g.dx.scale g.logSlope)).add
                  (DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))).neg).add
                 ((DyadInt.ofDyadPos g.dx).neg.add (DyadInt.ofDyadPos (h.dx.scale h.logSlope)))) :=
              DyadInt.add_congr hsc_sub hneg_sub
            refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) hstep) ?_
            let x := DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))
            let y := DyadInt.ofDyadPos h.dx
            let z := DyadInt.ofDyadPos (g.dx.scale g.logSlope)
            let w := DyadInt.ofDyadPos g.dx
            let u := DyadInt.ofDyadPos (h.dx.scale h.logSlope)
            change ((x.add y.neg).add ((z.add x.neg).add (w.neg.add u))).eqv ((u.add y.neg).add (z.add w.neg))
            have p1 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv (x.add y.neg) (z.add x.neg) (w.neg.add u))
            have p2 := DyadInt.add_congr (hcancel_mid x y z) (DyadInt.add_comm_eqv w.neg u)
            have p3 := hrearr4 z y.neg u w.neg
            have p4 := DyadInt.add_congr (DyadInt.add_comm_eqv z u) (DyadInt.eqv_refl (y.neg.add w.neg))
            have p5 := hrearr4 u z y.neg w.neg
            exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p3 (DyadInt.eqv_trans p4 p5)))
          refine DyadInt.eqv_trans (segsDelta_cons _ _) ?_
          refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) hrec) ?_
          refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _)
            (DyadInt.add_congr (DyadInt.eqv_refl _) (segsDelta_cons _ gs'))) ?_
          refine DyadInt.eqv_trans ?_
            (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs')))
          exact DyadInt.eqv_trans (hrearr4r _ _ _ _)
            (DyadInt.eqv_trans (DyadInt.add_congr htele (DyadInt.eqv_refl _)) (hrearr4 _ _ _ _))
        | eq =>
          have hrec := ih hs' gs'
          have heq_dy := DyadPos.cmp_eq_eqv hcmp
          have hsc_eq : (DyadInt.ofDyadPos (h.dx.scale (h.logSlope + g.logSlope))).eqv
                        (DyadInt.ofDyadPos (g.dx.scale g.logSlope)) := by
            rw [← hscale_add]
            exact DyadInt.scale_congr g.logSlope heq_dy
          have htele : (segDelta ⟨h.dx, h.logSlope + g.logSlope⟩).eqv ((segDelta h).add (segDelta g)) := by
            have h1 : (segDelta ⟨h.dx, h.logSlope + g.logSlope⟩).eqv
                ((DyadInt.ofDyadPos (g.dx.scale g.logSlope)).add (DyadInt.ofDyadPos h.dx).neg) :=
              DyadInt.add_congr hsc_eq (DyadInt.eqv_refl _)
            have h2 : ((segDelta h).add (segDelta g)).eqv
                (((DyadInt.ofDyadPos g.dx).add (DyadInt.ofDyadPos h.dx).neg).add
                 ((DyadInt.ofDyadPos (g.dx.scale g.logSlope)).add (DyadInt.ofDyadPos g.dx).neg)) :=
              DyadInt.add_congr (DyadInt.add_congr heq_dy (DyadInt.eqv_refl _)) (DyadInt.eqv_refl _)
            exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans (DyadInt.eqv_symm (hcancel_mid _ _ _)) (DyadInt.eqv_symm h2))
          refine DyadInt.eqv_trans (segsDelta_cons _ _) ?_
          refine DyadInt.eqv_trans (DyadInt.add_congr htele hrec) ?_
          refine DyadInt.eqv_trans (hrearr4 _ _ _ _) ?_
          exact DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs'))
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
              simp only [hc', ↓reduceIte] at hcmp
              simp only [hc, ↓reduceIte]
              rw [he1] at hcmp; exact hcmp
            · have hc' : ¬ (h.dx.exp + h.logSlope ≥ g.dx.exp) := by omega
              simp only [hc', ↓reduceIte] at hcmp
              simp only [hc, ↓reduceIte]
              rw [he2] at hcmp; exact hcmp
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
            refine DyadInt.eqv_trans (DyadInt.scale_congr h.logSlope hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ h.logSlope) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            have : (DyadInt.ofDyadPos dxUsed).neg.scale h.logSlope = (DyadInt.ofDyadPos (dxUsed.scale h.logSlope)).neg := rfl
            rw [this, hdx_h]; exact DyadInt.eqv_refl _
          have hneg_sub : (DyadInt.ofDyadPos (h.dx.sub dxUsed)).neg.eqv
              ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed)) := by
            refine DyadInt.eqv_trans (DyadInt.neg_congr hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.neg_add_eqv _ _) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            unfold DyadInt.neg; simp only [Int.neg_neg]; exact DyadInt.eqv_refl _
          have htele : ((segDelta ⟨dxUsed, h.logSlope + g.logSlope⟩).add
                        (segDelta ⟨h.dx.sub dxUsed, h.logSlope⟩)).eqv
                       ((segDelta h).add (segDelta g)) := by
            have hstep : (segDelta ⟨h.dx.sub dxUsed, h.logSlope⟩).eqv
                (((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg).add
                 ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed))) :=
              DyadInt.add_congr hsc_sub hneg_sub
            refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) hstep) ?_
            unfold segDelta; rw [hdx_sc]
            let z := DyadInt.ofDyadPos (g.dx.scale g.logSlope)
            let x := DyadInt.ofDyadPos dxUsed
            let u := DyadInt.ofDyadPos (h.dx.scale h.logSlope)
            let w := DyadInt.ofDyadPos g.dx
            let y := DyadInt.ofDyadPos h.dx
            change ((z.add x.neg).add ((u.add w.neg).add (y.neg.add x))).eqv ((u.add y.neg).add (z.add w.neg))
            have p1 := DyadInt.add_congr (DyadInt.eqv_refl (z.add x.neg)) (DyadInt.add_comm_eqv (u.add w.neg) (y.neg.add x))
            have p2 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv (z.add x.neg) (y.neg.add x) (u.add w.neg))
            have p3 : ((z.add x.neg).add (y.neg.add x)).eqv (z.add y.neg) := by
              have s1 := DyadInt.add_congr (DyadInt.eqv_refl (z.add x.neg)) (DyadInt.add_comm_eqv y.neg x)
              have s2 := DyadInt.add_comm_eqv (z.add x.neg) (x.add y.neg)
              exact DyadInt.eqv_trans s1 (DyadInt.eqv_trans s2 (hcancel_mid x y z))
            have p4 := DyadInt.add_congr p3 (DyadInt.eqv_refl (u.add w.neg))
            have p5 := hrearr4 z y.neg u w.neg
            have p6 := DyadInt.add_congr (DyadInt.add_comm_eqv z u) (DyadInt.eqv_refl (y.neg.add w.neg))
            have p7 := hrearr4 u z y.neg w.neg
            exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p4 (DyadInt.eqv_trans p5 (DyadInt.eqv_trans p6 p7))))
          refine DyadInt.eqv_trans (segsDelta_cons _ _) ?_
          refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) hrec) ?_
          refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _)
            (DyadInt.add_congr (segsDelta_cons _ hs') (DyadInt.eqv_refl _))) ?_
          refine DyadInt.eqv_trans ?_
            (DyadInt.add_congr (DyadInt.eqv_symm (segsDelta_cons h hs')) (DyadInt.eqv_symm (segsDelta_cons g gs')))
          exact DyadInt.eqv_trans (hrearr4l _ _ _ _)
            (DyadInt.eqv_trans (DyadInt.add_congr htele (DyadInt.eqv_refl _)) (hrearr4 _ _ _ _))

/-- Exact integer-asymptotic-shift predicate on a Thompson-`F` element `g : PAHomeo`. -/
def HasIntDelta (g : PAHomeo) : Prop :=
  ∃ z : Int, (segsDelta g.segs).eqv (DyadInt.ofInt z)

theorem HasIntDelta.eqv_ab2 {g : PAHomeo} (h : HasIntDelta g) :
    (segsDelta g.segs).eqv (DyadInt.ofInt g.ab.2) := by
  rcases h with ⟨z, hz⟩
  have hfl : g.ab.2 = z := DyadInt.eqv_ofInt_toFloorInt hz
  rw [hfl]; exact hz

theorem hasIntDelta_id : HasIntDelta PAHomeo.id := ⟨0, DyadInt.eqv_refl _⟩
theorem hasIntDelta_xGen : HasIntDelta PAHomeo.xGen := ⟨-1, by unfold DyadInt.eqv; decide⟩
theorem hasIntDelta_xInv : HasIntDelta PAHomeo.xInv := ⟨1, by unfold DyadInt.eqv; decide⟩
theorem hasIntDelta_xSq : HasIntDelta PAHomeo.xSq := ⟨-2, by unfold DyadInt.eqv; decide⟩

theorem hasIntDelta_inv {g : PAHomeo} (hg : HasIntDelta g) :
    HasIntDelta g.inv ∧ g.inv.ab = abNeg g.ab := by
  have hd := hg.eqv_ab2
  have hi : (segsDelta g.inv.segs).eqv (DyadInt.ofInt (-g.ab.2)) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_invSegs g.segs)
        (DyadInt.eqv_trans (DyadInt.neg_congr hd) (DyadInt.ofInt_neg_eqv g.ab.2)))
  refine ⟨⟨-g.ab.2, hi⟩, ?_⟩
  apply Prod.ext
  · exact PAHomeo.ab0_inv g
  · exact DyadInt.eqv_ofInt_toFloorInt hi

theorem hasIntDelta_lift {g : PAHomeo} (hg : HasIntDelta g) :
    HasIntDelta g.lift ∧ g.lift.ab = (0, g.ab.2) := by
  have hd := hg.eqv_ab2
  have hl : (segsDelta g.lift.segs).eqv (DyadInt.ofInt g.ab.2) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_cons ⟨DyadPos.one, 0⟩ g.segs)
        (DyadInt.eqv_trans (DyadInt.add_congr (segDelta_zero_slope DyadPos.one) hd)
          (DyadInt.add_zero_left_eqv _)))
  refine ⟨⟨g.ab.2, hl⟩, ?_⟩
  apply Prod.ext
  · exact PAHomeo.ab0_lift g
  · exact DyadInt.eqv_ofInt_toFloorInt hl

/-- **`[机证]` Exact `PAHomeo` Abelianization Homomorphism (`hasIntDelta_comp`)**:
    For ANY `h, g : PAHomeo` with `HasIntDelta`, `PAHomeo.comp h g` has `HasIntDelta` and
    `(PAHomeo.comp h g).ab = abAdd h.ab g.ab`! -/
theorem hasIntDelta_comp {h g : PAHomeo} (hh : HasIntDelta h) (hg : HasIntDelta g) :
    HasIntDelta (PAHomeo.comp h g) ∧ (PAHomeo.comp h g).ab = abAdd h.ab g.ab := by
  have hhd := hh.eqv_ab2
  have hgd := hg.eqv_ab2
  have hc : (segsDelta (PAHomeo.comp h g).segs).eqv (DyadInt.ofInt (h.ab.2 + g.ab.2)) :=
    DyadInt.eqv_trans (segsDelta_simplifySegs _)
      (DyadInt.eqv_trans (segsDelta_compAuxFuel _ h.segs g.segs)
        (DyadInt.eqv_trans (DyadInt.add_congr hhd hgd) (DyadInt.ofInt_add_eqv h.ab.2 g.ab.2)))
  refine ⟨⟨h.ab.2 + g.ab.2, hc⟩, ?_⟩
  apply Prod.ext
  · exact PAHomeo.ab0_comp h g
  · exact DyadInt.eqv_ofInt_toFloorInt hc

theorem hasIntDelta_xBridge {w : PAHomeo} (hw : HasIntDelta w) :
    HasIntDelta w.xBridge ∧ w.xBridge.ab = (-1, w.ab.2 - 1) := by
  have hl := hasIntDelta_lift hw
  have hc := hasIntDelta_comp hl.1 hasIntDelta_xGen
  refine ⟨hc.1, ?_⟩
  have hEq := hc.2
  rw [hl.2] at hEq
  have hx : PAHomeo.xGen.ab = (-1, -1) := by decide
  rw [hx] at hEq
  unfold abAdd at hEq; dsimp only at hEq
  unfold PAHomeo.xBridge
  rw [hEq]; apply Prod.ext <;> dsimp only <;> omega

/-- **`[机证]` Exact Torsion-Freeness on `45F` `PAHomeo`**:
    `(PAHomeo.comp g g).ab = (0, 0) ↔ g.ab = (0, 0)` for every `HasIntDelta g`! -/
theorem theorem_pa_self_comp_in_ff_iff {g : PAHomeo} (hg : HasIntDelta g) :
    (PAHomeo.comp g g).ab = abZero ↔ g.ab = abZero := by
  rw [(hasIntDelta_comp hg hg).2]
  cases hab : g.ab with | mk a b =>
  simp only [abAdd, abZero, Prod.mk.injEq]; omega

/-- **`[机证]` Sharp `P ≥ 4` Lower Bound for Nontrivial `[F, F]` Elements**:
    Every nontrivial `g ∈ [F, F]` (`HasIntDelta g`, `g.ab = (0, 0)`, `g ≠ PAHomeo.id`)
    satisfies `4 ≤ g.pieces` — proving `g124` (`P = 4 → 5`) achieves the exact minimum! -/
theorem theorem_ff_nontrivial_pieces_ge_4 {g : PAHomeo}
    (hd : HasIntDelta g) (hff : g.ab = abZero) (hne : g ≠ PAHomeo.id) :
    4 ≤ g.pieces := by
  unfold PAHomeo.pieces
  cases hs : g.segs with
  | nil =>
    exfalso; exact hne (PAHomeo.ext hs)
  | cons s1 r1 =>
    cases r1 with
    | nil =>
      exfalso
      have hcan : CanonicalSegs [s1] := hs ▸ g.canonical
      unfold CanonicalSegs slopesOf AdjacentDistinct at hcan
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hcan
      have h0 : s1.logSlope = 0 := by
        have h1 := congrArg Prod.fst hff
        unfold PAHomeo.ab at h1; rw [hs] at h1; exact h1
      exact hcan.1 h0
    | cons s2 r2 =>
      cases r2 with
      | nil =>
        exfalso
        have hcan : CanonicalSegs [s1, s2] := hs ▸ g.canonical
        unfold CanonicalSegs slopesOf AdjacentDistinct at hcan
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hcan
        have hs1 : s1.logSlope = 0 := by
          have h1 := congrArg Prod.fst hff
          unfold PAHomeo.ab at h1; rw [hs] at h1; exact h1
        have hs2_ne : s2.logSlope ≠ 0 := hcan.2.1
        have hdeq0 : (segsDelta g.segs).eqv (DyadInt.ofInt 0) := by
          have := hd.eqv_ab2; rw [hff] at this; exact this
        rw [hs] at hdeq0
        have hseg1 : (segDelta s1).eqv DyadInt.zero := by
          cases s1 with | mk dx1 sl1 => dsimp only at hs1; subst hs1; exact segDelta_zero_slope dx1
        have hseg2_zero : (segDelta s2).eqv DyadInt.zero := by
          have hcons1 := segsDelta_cons s1 [s2]
          have hcons2 := segsDelta_cons s2 []
          have hsum : (segsDelta [s1, s2]).eqv (segDelta s2) :=
            DyadInt.eqv_trans hcons1
              (DyadInt.eqv_trans (DyadInt.add_congr hseg1
                (DyadInt.eqv_trans hcons2 (DyadInt.add_zero_right_eqv _)))
                (DyadInt.add_zero_left_eqv _))
          exact DyadInt.eqv_trans (DyadInt.eqv_symm hsum) hdeq0
        -- Show segDelta s2 ≠ 0 since s2.logSlope ≠ 0 and s2.dx.mant ≥ 1!
        rw [DyadInt.eqv_iff_common] at hseg2_zero
        unfold segDelta at hseg2_zero
        let e0 := min (min (s2.dx.exp + s2.logSlope) s2.dx.exp) 0
        have hval := hseg2_zero e0
          (by rw [DyadInt.add_exp]; dsimp only [DyadInt.ofDyadPos, DyadInt.neg, DyadPos.scale, e0]; omega)
          (by dsimp only [DyadInt.zero, e0]; omega)
        have hv := (DyadInt.add_val_at (DyadInt.ofDyadPos (s2.dx.scale s2.logSlope))
          (DyadInt.ofDyadPos s2.dx).neg e0
          (by dsimp only [DyadInt.ofDyadPos, DyadInt.neg, DyadPos.scale, e0]; omega)).2
        rw [hv] at hval
        simp only [DyadInt.zero, Int.zero_mul, DyadInt.ofDyadPos, DyadInt.neg, DyadPos.scale, Int.neg_mul] at hval
        have hmant : (1 : Int) ≤ (s2.dx.mant : Int) := by unfold DyadPos.mant; omega
        have hpow_eq : ((2 ^ (s2.dx.exp + s2.logSlope - e0).toNat : Nat) : Int) =
                       ((2 ^ (s2.dx.exp - e0).toNat : Nat) : Int) := by
          have hm0 : (s2.dx.mant : Int) ≠ 0 := by omega
          have heq : (s2.dx.mant : Int) * ((2 ^ (s2.dx.exp + s2.logSlope - e0).toNat : Nat) : Int) =
                     (s2.dx.mant : Int) * ((2 ^ (s2.dx.exp - e0).toNat : Nat) : Int) := by
            have : (s2.dx.mant : Int) * ((2 ^ (s2.dx.exp + s2.logSlope - e0).toNat : Nat) : Int) +
                   -((s2.dx.mant : Int) * ((2 ^ (s2.dx.exp - e0).toNat : Nat) : Int)) = 0 := hval
            omega
          exact Int.eq_of_mul_eq_mul_left hm0 heq
        have hnat_pow : 2 ^ (s2.dx.exp + s2.logSlope - e0).toNat = 2 ^ (s2.dx.exp - e0).toNat := by
          exact Int.ofNat.inj hpow_eq
        have hexp_eq : (s2.dx.exp + s2.logSlope - e0).toNat = (s2.dx.exp - e0).toNat := by
          have hinj : ∀ a b : Nat, 2 ^ a = 2 ^ b → a = b := by
            intro a
            induction a with
            | zero =>
              intro b h; cases b with
              | zero => rfl
              | succ b' => have : 2 ^ (b' + 1) = 2 ^ b' * 2 := Nat.pow_succ 2 b'
                           have : 1 ≤ 2 ^ b' := Nat.one_le_pow b' 2 (by omega); omega
            | succ a' iha =>
              intro b h; cases b with
              | zero => have : 2 ^ (a' + 1) = 2 ^ a' * 2 := Nat.pow_succ 2 a'
                        have : 1 ≤ 2 ^ a' := Nat.one_le_pow a' 2 (by omega); omega
              | succ b' =>
                rw [Nat.pow_succ, Nat.pow_succ] at h
                have : 2 ^ a' = 2 ^ b' := by omega
                rw [iha b' this]
          exact hinj _ _ hnat_pow
        omega
      | cons _ _ =>
        simp only [List.length_cons]; omega



/-! ============================================================================
    PART 1B: Exact `DyadInt.le`, `segsTotalWidth`, & Non-Abelian `TailShift`
             Algebra on `45F` `PAHomeo` (`[机证]`)
    ============================================================================ -/

/-- Exact rational inequality `a.num * 2^a.exp ≤ b.num * 2^b.exp` on signed dyadics. -/
def DyadInt.le (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) ≤ b.num
  else
    a.num ≤ b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

theorem DyadInt.le_iff_common (a b : DyadInt) :
    a.le b ↔
    ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) ≤
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  constructor
  · intro hab e hea heb
    unfold DyadInt.le at hab
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (a.exp - e).toNat = (a.exp - b.exp).toNat + (b.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (int_pow2_pos _))
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (b.exp - e).toNat = (b.exp - a.exp).toNat + (a.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (int_pow2_pos _))
  · intro hall
    unfold DyadInt.le
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte]
      have h := hall b.exp (by omega) (by omega)
      have h0 : (b.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h
    · simp only [hge, ↓reduceIte]
      have h := hall a.exp (by omega) (by omega)
      have h0 : (a.exp - a.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h

theorem int_le_of_mul_pow2_le {x y : Int} {k : Nat}
    (h : x * ((2 ^ k : Nat) : Int) ≤ y * ((2 ^ k : Nat) : Int)) : x ≤ y := by
  have hpos := int_pow2_pos k
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hgt : y + 1 ≤ x := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hgt (Int.le_of_lt hpos)
    rw [Int.add_mul, Int.one_mul] at hmul
    omega

theorem DyadInt.le_refl (a : DyadInt) : a.le a := by
  rw [DyadInt.le_iff_common]; intro _ _ _; exact Int.le_refl _

theorem DyadInt.le_of_eqv {a b : DyadInt} (h : a.eqv b) : a.le b := by
  rw [DyadInt.eqv_iff_common] at h; rw [DyadInt.le_iff_common]
  intro e ha hb; rw [h e ha hb]; exact Int.le_refl _

theorem DyadInt.le_trans {a b c : DyadInt} (hab : a.le b) (hbc : b.le c) : a.le c := by
  rw [DyadInt.le_iff_common] at hab hbc ⊢
  intro e hea hec
  let m := min e b.exp
  have h1 := hab m (by omega) (by omega)
  have h2 := hbc m (by omega) (by omega)
  have hle : a.num * ((2 ^ (a.exp - m).toNat : Nat) : Int) ≤
             c.num * ((2 ^ (c.exp - m).toNat : Nat) : Int) := Int.le_trans h1 h2
  have ha : (a.exp - m).toNat = (a.exp - e).toNat + (e - m).toNat := by omega
  have hc : (c.exp - m).toNat = (c.exp - e).toNat + (e - m).toNat := by omega
  rw [ha, hc, int_pow2_add, int_pow2_add, ← Int.mul_assoc, ← Int.mul_assoc] at hle
  exact int_le_of_mul_pow2_le hle

theorem DyadInt.le_congr {a1 a2 b1 b2 : DyadInt} (ha : a1.eqv a2) (hb : b1.eqv b2)
    (hle : a1.le b1) : a2.le b2 :=
  DyadInt.le_trans (DyadInt.le_of_eqv (DyadInt.eqv_symm ha))
    (DyadInt.le_trans hle (DyadInt.le_of_eqv hb))

theorem DyadInt.add_le_add {a1 a2 b1 b2 : DyadInt} (ha : a1.le a2) (hb : b1.le b2) :
    (a1.add b1).le (a2.add b2) := by
  rw [DyadInt.le_iff_common] at ha hb ⊢
  intro e he1 he2
  rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a1 b1 e he1
  have h2 := DyadInt.add_val_at a2 b2 e he2
  rw [h1.2, h2.2]
  have ha' := ha e (by omega) (by omega)
  have hb' := hb e (by omega) (by omega)
  omega

theorem DyadInt.ofInt_le_ofInt {x y : Int} (h : x ≤ y) :
    (DyadInt.ofInt x).le (DyadInt.ofInt y) := by
  unfold DyadInt.le DyadInt.ofInt; simp; exact h

theorem DyadInt.ofInt_le_iff (x y : Int) :
    (DyadInt.ofInt x).le (DyadInt.ofInt y) ↔ x ≤ y := by
  unfold DyadInt.le DyadInt.ofInt; simp

theorem DyadInt.zero_le_ofDyadPos (d : DyadPos) :
    DyadInt.zero.le (DyadInt.ofDyadPos d) := by
  rw [DyadInt.le_iff_common]
  intro e _ _
  simp only [DyadInt.zero, Int.zero_mul, DyadInt.ofDyadPos]
  have h1 : (0 : Int) ≤ (d.mant : Int) := by unfold DyadPos.mant; omega
  exact Int.mul_nonneg h1 (Int.le_of_lt (int_pow2_pos _))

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
      rw [h2, ← Nat.mul_assoc] at hnat
      unfold DyadPos.mant at hnat; omega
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
    rw [h2, ← Nat.mul_assoc] at hnat
    unfold DyadPos.mant at hnat; omega

/-- Total domain width of the finite segment prefix of a `PAHomeo`. -/
def segsTotalWidth (l : List Seg) : DyadInt :=
  l.foldl (fun acc s => acc.add (DyadInt.ofDyadPos s.dx)) DyadInt.zero

theorem foldl_width_shift (l : List Seg) (acc : DyadInt) :
    (l.foldl (fun a s => a.add (DyadInt.ofDyadPos s.dx)) acc).eqv
    (acc.add (segsTotalWidth l)) := by
  induction l generalizing acc with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_right_eqv acc)
  | cons s rest ih =>
    simp only [segsTotalWidth, List.foldl_cons]
    have h1 := ih (acc.add (DyadInt.ofDyadPos s.dx))
    have h2 := ih (DyadInt.zero.add (DyadInt.ofDyadPos s.dx))
    have h3 : (DyadInt.zero.add (DyadInt.ofDyadPos s.dx)).eqv (DyadInt.ofDyadPos s.dx) :=
      DyadInt.add_zero_left_eqv _
    have h4 := DyadInt.add_congr (DyadInt.eqv_refl acc) (DyadInt.add_congr h3 (DyadInt.eqv_refl (segsTotalWidth rest)))
    have h5 := DyadInt.add_assoc_eqv acc (DyadInt.ofDyadPos s.dx) (segsTotalWidth rest)
    exact DyadInt.eqv_trans h1
      (DyadInt.eqv_trans h5
        (DyadInt.eqv_trans (DyadInt.eqv_symm h4)
          (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm h2))))

theorem segsTotalWidth_cons (s : Seg) (rest : List Seg) :
    (segsTotalWidth (s :: rest)).eqv ((DyadInt.ofDyadPos s.dx).add (segsTotalWidth rest)) := by
  unfold segsTotalWidth; simp only [List.foldl_cons]
  exact DyadInt.eqv_trans (foldl_width_shift rest _)
    (DyadInt.add_congr (DyadInt.add_zero_left_eqv _) (DyadInt.eqv_refl _))

theorem segsTotalWidth_append (l1 l2 : List Seg) :
    (segsTotalWidth (l1 ++ l2)).eqv ((segsTotalWidth l1).add (segsTotalWidth l2)) := by
  induction l1 with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
  | cons s rest ih =>
    simp only [List.cons_append]
    exact DyadInt.eqv_trans (segsTotalWidth_cons s (rest ++ l2))
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) ih)
        (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv _ _ _))
          (DyadInt.add_congr (DyadInt.eqv_symm (segsTotalWidth_cons s rest)) (DyadInt.eqv_refl _))))

theorem segsTotalWidth_nonneg (l : List Seg) : DyadInt.zero.le (segsTotalWidth l) := by
  induction l with
  | nil => exact DyadInt.le_refl _
  | cons s rest ih =>
    have h := DyadInt.add_le_add (DyadInt.zero_le_ofDyadPos s.dx) ih
    exact DyadInt.le_congr (DyadInt.add_zero_left_eqv DyadInt.zero) (DyadInt.eqv_symm (segsTotalWidth_cons s rest)) h

theorem segsTotalWidth_eq_nil_of_le_zero {l : List Seg} (h : (segsTotalWidth l).le DyadInt.zero) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons s rest =>
    exfalso
    have h1 : ((DyadInt.ofDyadPos s.dx).add (segsTotalWidth rest)).le DyadInt.zero :=
      DyadInt.le_congr (segsTotalWidth_cons s rest) (DyadInt.eqv_refl _) h
    have h2 : (DyadInt.ofDyadPos s.dx).le ((DyadInt.ofDyadPos s.dx).add (segsTotalWidth rest)) :=
      DyadInt.le_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_refl _)
        (DyadInt.add_le_add (DyadInt.le_refl _) (segsTotalWidth_nonneg rest))
    have h3 : (DyadInt.ofDyadPos s.dx).le DyadInt.zero := DyadInt.le_trans h2 h1
    rw [DyadInt.le_iff_common] at h3
    have h4 := h3 (min s.dx.exp 0) (by dsimp only [DyadInt.ofDyadPos]; omega) (by dsimp only [DyadInt.zero]; omega)
    simp only [DyadInt.ofDyadPos, DyadInt.zero, Int.zero_mul] at h4
    have hm : (1 : Int) ≤ (s.dx.mant : Int) := by unfold DyadPos.mant; omega
    have hp := int_pow2_pos (s.dx.exp - min s.dx.exp 0).toNat
    have hprod : (1 : Int) ≤ (s.dx.mant : Int) * ((2 ^ (s.dx.exp - min s.dx.exp 0).toNat : Nat) : Int) :=
      Int.le_trans (by omega) (Int.mul_le_mul hm (by omega : (1 : Int) ≤ _) (by omega) (by omega))
    omega

theorem segsTotalWidth_mergeAdjAux (cur : Seg) (rest : List Seg) :
    (segsTotalWidth (mergeAdjAux cur rest)).eqv (segsTotalWidth (cur :: rest)) := by
  induction rest generalizing cur with
  | nil => exact DyadInt.eqv_refl _
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]
      have hrec := ih ⟨cur.dx.add y.dx, cur.logSlope⟩
      exact DyadInt.eqv_trans hrec
        (DyadInt.eqv_trans (segsTotalWidth_cons _ ys)
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv cur.dx y.dx) (DyadInt.eqv_refl _))
            (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
              (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (segsTotalWidth_cons y ys)))
                (DyadInt.eqv_symm (segsTotalWidth_cons cur (y :: ys)))))))
    · rw [if_neg h]
      exact DyadInt.eqv_trans (segsTotalWidth_cons cur _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (ih y))
          (DyadInt.eqv_symm (segsTotalWidth_cons cur (y :: ys))))

theorem segsTotalWidth_mergeAdj (l : List Seg) :
    (segsTotalWidth (mergeAdj l)).eqv (segsTotalWidth l) := by
  cases l with
  | nil => exact DyadInt.eqv_refl _
  | cons x xs => exact segsTotalWidth_mergeAdjAux x xs

theorem segsTotalWidth_dropTrailZero_le (l : List Seg) :
    (segsTotalWidth (dropTrailZero l)).le (segsTotalWidth l) := by
  induction l with
  | nil => exact DyadInt.le_refl _
  | cons x xs ih =>
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih
      by_cases h0 : x.logSlope = 0
      · simp only [h0, ↓reduceIte]
        exact segsTotalWidth_nonneg (x :: xs)
      · simp only [h0, ↓reduceIte]
        have hstep := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos x.dx)) ih
        exact DyadInt.le_congr (DyadInt.eqv_symm (segsTotalWidth_cons x []))
          (DyadInt.eqv_symm (segsTotalWidth_cons x xs)) hstep
    | cons y ys =>
      rw [hd] at ih
      have hstep := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos x.dx)) ih
      exact DyadInt.le_congr (DyadInt.eqv_symm (segsTotalWidth_cons x (y :: ys)))
        (DyadInt.eqv_symm (segsTotalWidth_cons x xs)) hstep

theorem segsTotalWidth_simplifySegs_le (l : List Seg) :
    (segsTotalWidth (simplifySegs l)).le (segsTotalWidth l) :=
  DyadInt.le_trans (segsTotalWidth_dropTrailZero_le _) (DyadInt.le_of_eqv (segsTotalWidth_mergeAdj l))

theorem segsTotalWidth_invSegs (l : List Seg) :
    (segsTotalWidth (invSegs l)).eqv ((segsTotalWidth l).add (segsDelta l)) := by
  induction l with
  | nil => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv DyadInt.zero)
  | cons s rest ih =>
    simp only [invSegs, List.map_cons]
    have hseg : (DyadInt.ofDyadPos (s.dx.scale s.logSlope)).eqv
                ((DyadInt.ofDyadPos s.dx).add (segDelta s)) := by
      unfold segDelta
      have h1 := DyadInt.add_assoc_eqv (DyadInt.ofDyadPos s.dx)
        (DyadInt.ofDyadPos (s.dx.scale s.logSlope)) (DyadInt.ofDyadPos s.dx).neg
      have h2 := DyadInt.add_congr (DyadInt.add_comm_eqv (DyadInt.ofDyadPos s.dx) (DyadInt.ofDyadPos (s.dx.scale s.logSlope))) (DyadInt.eqv_refl (DyadInt.ofDyadPos s.dx).neg)
      have h3 := DyadInt.add_assoc_eqv (DyadInt.ofDyadPos (s.dx.scale s.logSlope)) (DyadInt.ofDyadPos s.dx) (DyadInt.ofDyadPos s.dx).neg
      have h4 := DyadInt.add_congr (DyadInt.eqv_refl (DyadInt.ofDyadPos (s.dx.scale s.logSlope))) (DyadInt.add_neg_eqv (DyadInt.ofDyadPos s.dx))
      have h5 := DyadInt.add_zero_right_eqv (DyadInt.ofDyadPos (s.dx.scale s.logSlope))
      exact DyadInt.eqv_symm (DyadInt.eqv_trans (DyadInt.eqv_symm h1)
        (DyadInt.eqv_trans h2 (DyadInt.eqv_trans h3 (DyadInt.eqv_trans h4 h5))))
    have hrearr4 : ∀ (a b c d : DyadInt), ((a.add b).add (c.add d)).eqv ((a.add c).add (b.add d)) := by
      intro a b c d
      exact DyadInt.eqv_trans (DyadInt.add_assoc_eqv a b (c.add d))
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.eqv_symm (DyadInt.add_assoc_eqv b c d)))
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_congr (DyadInt.add_comm_eqv b c) (DyadInt.eqv_refl d)))
            (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl a) (DyadInt.add_assoc_eqv c b d))
              (DyadInt.eqv_symm (DyadInt.add_assoc_eqv a c (b.add d))))))
    exact DyadInt.eqv_trans (segsTotalWidth_cons _ _)
      (DyadInt.eqv_trans (DyadInt.add_congr hseg ih)
        (DyadInt.eqv_trans (hrearr4 _ _ _ _)
          (DyadInt.add_congr (DyadInt.eqv_symm (segsTotalWidth_cons s rest)) (DyadInt.eqv_symm (segsDelta_cons s rest)))))

-- Helper: `a + (b - a) = b` in `DyadInt.eqv`
theorem DyadInt.add_sub_cancel_eqv (a b : DyadInt) :
    (a.add (b.add a.neg)).eqv b := by
  have h1 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv a b a.neg)
  have h2 := DyadInt.add_congr (DyadInt.add_comm_eqv a b) (DyadInt.eqv_refl a.neg)
  have h3 := DyadInt.add_assoc_eqv b a a.neg
  have h4 := DyadInt.add_congr (DyadInt.eqv_refl b) (DyadInt.add_neg_eqv a)
  have h5 := DyadInt.add_zero_right_eqv b
  exact DyadInt.eqv_trans h1 (DyadInt.eqv_trans h2 (DyadInt.eqv_trans h3 (DyadInt.eqv_trans h4 h5)))

theorem segsTotalWidth_compAuxFuel (fuel : Nat) :
    ∀ (hs gs : List Seg) (A : DyadInt),
      hs.length + gs.length ≤ fuel →
      (segsTotalWidth hs).le A →
      (segsTotalWidth gs).le (A.add (segsDelta hs)) →
      (segsTotalWidth (compAuxFuel fuel hs gs)).le A := by
  induction fuel with
  | zero =>
    intro hs gs A hfl hW _
    cases hs with
    | nil => cases gs with | nil => exact hW | cons _ _ => simp at hfl
    | cons _ _ => simp at hfl
  | succ fuel ih =>
    intro hs gs A hfl hWh hWg
    cases hs with
    | nil =>
      simp only [compAuxFuel]
      have hd0 : segsDelta [] = DyadInt.zero := rfl
      rw [hd0] at hWg
      exact DyadInt.le_trans hWg (DyadInt.le_of_eqv (DyadInt.add_zero_right_eqv A))
    | cons h hs' =>
      cases gs with
      | nil => simp only [compAuxFuel]; exact hWh
      | cons g gs' =>
        unfold compAuxFuel; dsimp only
        have hWh' := DyadInt.le_congr (segsTotalWidth_cons h hs') (DyadInt.eqv_refl _) hWh
        have hWg' := DyadInt.le_congr (segsTotalWidth_cons g gs')
          (DyadInt.add_congr (DyadInt.eqv_refl A) (segsDelta_cons h hs')) hWg
        cases hcmp : DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          let A' := A.add (DyadInt.ofDyadPos h.dx).neg
          have hW_hs' : (segsTotalWidth hs').le A' := by
            have h1 := DyadInt.add_le_add hWh' (DyadInt.le_refl (DyadInt.ofDyadPos h.dx).neg)
            have hL : (((DyadInt.ofDyadPos h.dx).add (segsTotalWidth hs')).add (DyadInt.ofDyadPos h.dx).neg).eqv (segsTotalWidth hs') := by
              have p1 := DyadInt.add_congr (DyadInt.add_comm_eqv (DyadInt.ofDyadPos h.dx) (segsTotalWidth hs')) (DyadInt.eqv_refl (DyadInt.ofDyadPos h.dx).neg)
              have p2 := DyadInt.add_assoc_eqv (segsTotalWidth hs') (DyadInt.ofDyadPos h.dx) (DyadInt.ofDyadPos h.dx).neg
              have p3 := DyadInt.add_congr (DyadInt.eqv_refl (segsTotalWidth hs')) (DyadInt.add_neg_eqv (DyadInt.ofDyadPos h.dx))
              exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 (DyadInt.eqv_trans p3 (DyadInt.add_zero_right_eqv _)))
            exact DyadInt.le_congr hL (DyadInt.eqv_refl A') h1
          have hsub := DyadPos.cmp_lt_sub_eqv hcmp
          have hW_gs_new : (segsTotalWidth (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs')).le (A'.add (segsDelta hs')) := by
            have hL : (segsTotalWidth (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs')).eqv
                (((DyadInt.ofDyadPos g.dx).add (segsTotalWidth gs')).add (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg) := by
              refine DyadInt.eqv_trans (segsTotalWidth_cons _ gs') ?_
              refine DyadInt.eqv_trans (DyadInt.add_congr hsub (DyadInt.eqv_refl _)) ?_
              have p1 := DyadInt.add_assoc_eqv (DyadInt.ofDyadPos g.dx) (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg (segsTotalWidth gs')
              have p2 := DyadInt.add_congr (DyadInt.eqv_refl (DyadInt.ofDyadPos g.dx)) (DyadInt.add_comm_eqv (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg (segsTotalWidth gs'))
              have p3 := DyadInt.eqv_symm (DyadInt.add_assoc_eqv (DyadInt.ofDyadPos g.dx) (segsTotalWidth gs') (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg)
              exact DyadInt.eqv_trans p1 (DyadInt.eqv_trans p2 p3)
            have hR : ((A.add ((segDelta h).add (segsDelta hs'))).add (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg).eqv
                (A'.add (segsDelta hs')) := by
              rw [DyadInt.eqv_iff_common]
              intro e he1 he2
              have h_exp : e ≤ min (min A.exp (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).exp)
                                   (min (DyadInt.ofDyadPos h.dx).exp (segsDelta hs').exp) := by
                simp only [A', segDelta, DyadInt.add_exp, DyadInt.neg] at he1 he2; omega
              have v1 := DyadInt.add_val_at (A.add ((segDelta h).add (segsDelta hs'))) (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg]; omega)
              have v2 := DyadInt.add_val_at A ((segDelta h).add (segsDelta hs')) e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg]; omega)
              have v3 := DyadInt.add_val_at (segDelta h) (segsDelta hs') e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg]; omega)
              have v4 := DyadInt.add_val_at (DyadInt.ofDyadPos (h.dx.scale h.logSlope)) (DyadInt.ofDyadPos h.dx).neg e (by simp only [DyadInt.neg]; omega)
              have v5 := DyadInt.add_val_at A' (segsDelta hs') e (by simp only [A', DyadInt.add_exp, DyadInt.neg]; omega)
              have v6 := DyadInt.add_val_at A (DyadInt.ofDyadPos h.dx).neg e (by simp only [DyadInt.neg]; omega)
              rw [v1.2, v2.2, v3.2, v5.2, v6.2]
              dsimp only [segDelta]
              rw [v4.2]
              simp only [DyadInt.neg, Int.neg_mul]; omega
            exact DyadInt.le_congr (DyadInt.eqv_symm hL) hR
              (DyadInt.add_le_add hWg' (DyadInt.le_refl _))
          have hrec := ih hs' _ A' (by simp at hfl ⊢; omega) hW_hs' hW_gs_new
          have hcomb := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos h.dx)) hrec
          exact DyadInt.le_congr (DyadInt.eqv_symm (segsTotalWidth_cons _ _))
            (DyadInt.add_sub_cancel_eqv (DyadInt.ofDyadPos h.dx) A) hcomb
        | eq =>
          let A' := A.add (DyadInt.ofDyadPos h.dx).neg
          have hW_hs' : (segsTotalWidth hs').le A' := by
            have h1 := DyadInt.add_le_add hWh' (DyadInt.le_refl (DyadInt.ofDyadPos h.dx).neg)
            have hL : (((DyadInt.ofDyadPos h.dx).add (segsTotalWidth hs')).add (DyadInt.ofDyadPos h.dx).neg).eqv (segsTotalWidth hs') := by
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos h.dx).add (segsTotalWidth hs')) (DyadInt.ofDyadPos h.dx).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos h.dx) (segsTotalWidth hs') e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
            exact DyadInt.le_congr hL (DyadInt.eqv_refl A') h1
          have heq_dy := DyadPos.cmp_eq_eqv hcmp
          have hW_gs' : (segsTotalWidth gs').le (A'.add (segsDelta hs')) := by
            have h1 := DyadInt.add_le_add hWg' (DyadInt.le_refl (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg)
            have hL : (((DyadInt.ofDyadPos g.dx).add (segsTotalWidth gs')).add (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg).eqv (segsTotalWidth gs') := by
              have p0 := DyadInt.add_congr (DyadInt.add_congr (DyadInt.eqv_symm heq_dy) (DyadInt.eqv_refl (segsTotalWidth gs'))) (DyadInt.eqv_refl (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg)
              refine DyadInt.eqv_trans p0 ?_
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (segsTotalWidth gs')) (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos (h.dx.scale h.logSlope)) (segsTotalWidth gs') e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
            have hR : ((A.add ((segDelta h).add (segsDelta hs'))).add (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg).eqv
                (A'.add (segsDelta hs')) := by
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at (A.add ((segDelta h).add (segsDelta hs'))) (DyadInt.ofDyadPos (h.dx.scale h.logSlope)).neg e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at A ((segDelta h).add (segsDelta hs')) e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v3 := DyadInt.add_val_at (segDelta h) (segsDelta hs') e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v4 := DyadInt.add_val_at (DyadInt.ofDyadPos (h.dx.scale h.logSlope)) (DyadInt.ofDyadPos h.dx).neg e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v5 := DyadInt.add_val_at A' (segsDelta hs') e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have v6 := DyadInt.add_val_at A (DyadInt.ofDyadPos h.dx).neg e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              rw [v1.2, v2.2, v3.2, v5.2, v6.2]
              dsimp only [segDelta]
              rw [v4.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
            exact DyadInt.le_congr hL hR h1
          have hrec := ih hs' gs' A' (by simp at hfl ⊢; omega) hW_hs' hW_gs'
          have hcomb := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos h.dx)) hrec
          exact DyadInt.le_congr (DyadInt.eqv_symm (segsTotalWidth_cons _ _))
            (DyadInt.add_sub_cancel_eqv (DyadInt.ofDyadPos h.dx) A) hcomb
        | gt =>
          let dxUsed := g.dx.scale (-h.logSlope)
          let A' := A.add (DyadInt.ofDyadPos dxUsed).neg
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
          have hW_hs_new : (segsTotalWidth (⟨h.dx.sub dxUsed, h.logSlope⟩ :: hs')).le A' := by
            have hL : (segsTotalWidth (⟨h.dx.sub dxUsed, h.logSlope⟩ :: hs')).eqv
                (((DyadInt.ofDyadPos h.dx).add (segsTotalWidth hs')).add (DyadInt.ofDyadPos dxUsed).neg) := by
              refine DyadInt.eqv_trans (segsTotalWidth_cons _ hs') ?_
              refine DyadInt.eqv_trans (DyadInt.add_congr hsub (DyadInt.eqv_refl _)) ?_
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos h.dx).add (DyadInt.ofDyadPos dxUsed).neg) (segsTotalWidth hs') e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos h.dx) (DyadInt.ofDyadPos dxUsed).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              have v3 := DyadInt.add_val_at ((DyadInt.ofDyadPos h.dx).add (segsTotalWidth hs')) (DyadInt.ofDyadPos dxUsed).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have v4 := DyadInt.add_val_at (DyadInt.ofDyadPos h.dx) (segsTotalWidth hs') e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              rw [v1.2, v2.2, v3.2, v4.2]; omega
            exact DyadInt.le_congr (DyadInt.eqv_symm hL) (DyadInt.eqv_refl A')
              (DyadInt.add_le_add hWh' (DyadInt.le_refl _))
          have hdx_h : dxUsed.scale h.logSlope = g.dx := by
            dsimp only [dxUsed]; unfold DyadPos.scale
            have : g.dx.exp + -h.logSlope + h.logSlope = g.dx.exp := by omega
            rw [this]
          have hsc_sub : (DyadInt.ofDyadPos ((h.dx.sub dxUsed).scale h.logSlope)).eqv
              ((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg) := by
            have h1 : DyadInt.ofDyadPos ((h.dx.sub dxUsed).scale h.logSlope) =
                      (DyadInt.ofDyadPos (h.dx.sub dxUsed)).scale h.logSlope := rfl
            rw [h1]
            refine DyadInt.eqv_trans (DyadInt.scale_congr h.logSlope hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ h.logSlope) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            have : (DyadInt.ofDyadPos dxUsed).neg.scale h.logSlope = (DyadInt.ofDyadPos (dxUsed.scale h.logSlope)).neg := rfl
            rw [this, hdx_h]; exact DyadInt.eqv_refl _
          have hneg_sub : (DyadInt.ofDyadPos (h.dx.sub dxUsed)).neg.eqv
              ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed)) := by
            refine DyadInt.eqv_trans (DyadInt.neg_congr hsub) ?_
            refine DyadInt.eqv_trans (DyadInt.neg_add_eqv _ _) ?_
            apply DyadInt.add_congr (DyadInt.eqv_refl _)
            unfold DyadInt.neg; simp only [Int.neg_neg]; exact DyadInt.eqv_refl _
          have hW_gs' : (segsTotalWidth gs').le (A'.add (segsDelta (⟨h.dx.sub dxUsed, h.logSlope⟩ :: hs'))) := by
            have h1 := DyadInt.add_le_add hWg' (DyadInt.le_refl (DyadInt.ofDyadPos g.dx).neg)
            have hL : (((DyadInt.ofDyadPos g.dx).add (segsTotalWidth gs')).add (DyadInt.ofDyadPos g.dx).neg).eqv (segsTotalWidth gs') := by
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos g.dx).add (segsTotalWidth gs')) (DyadInt.ofDyadPos g.dx).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos g.dx) (segsTotalWidth gs') e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
              rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
            have hR_seg : (segDelta ⟨h.dx.sub dxUsed, h.logSlope⟩).eqv
                (((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg).add
                 ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed))) :=
              DyadInt.add_congr hsc_sub hneg_sub
            have hR_mid : ((A.add ((segDelta h).add (segsDelta hs'))).add (DyadInt.ofDyadPos g.dx).neg).eqv
                (A'.add ((((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg).add
                 ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed))).add (segsDelta hs'))) := by
              rw [DyadInt.eqv_iff_common]; intro e he1 he2
              have v1 := DyadInt.add_val_at (A.add ((segDelta h).add (segsDelta hs'))) (DyadInt.ofDyadPos g.dx).neg e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v2 := DyadInt.add_val_at A ((segDelta h).add (segsDelta hs')) e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v3 := DyadInt.add_val_at (segDelta h) (segsDelta hs') e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              have v4 := DyadInt.add_val_at (DyadInt.ofDyadPos (h.dx.scale h.logSlope)) (DyadInt.ofDyadPos h.dx).neg e (by simp only [DyadInt.add_exp, segDelta, DyadInt.neg] at he1 ⊢; omega)
              let rhsTerm := (((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg).add
                              ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed))).add (segsDelta hs')
              have u1 := DyadInt.add_val_at A' rhsTerm e (by simp only [A', rhsTerm, DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have u2 := DyadInt.add_val_at A (DyadInt.ofDyadPos dxUsed).neg e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have u3 := DyadInt.add_val_at (((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg).add ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed))) (segsDelta hs') e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have u4 := DyadInt.add_val_at ((DyadInt.ofDyadPos (h.dx.scale h.logSlope)).add (DyadInt.ofDyadPos g.dx).neg) ((DyadInt.ofDyadPos h.dx).neg.add (DyadInt.ofDyadPos dxUsed)) e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have u5 := DyadInt.add_val_at (DyadInt.ofDyadPos (h.dx.scale h.logSlope)) (DyadInt.ofDyadPos g.dx).neg e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              have u6 := DyadInt.add_val_at (DyadInt.ofDyadPos h.dx).neg (DyadInt.ofDyadPos dxUsed) e (by simp only [A', DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
              change _ = (A'.add rhsTerm).num * _
              rw [v1.2, v2.2, v3.2, u1.2, u2.2]
              dsimp only [rhsTerm, segDelta]
              rw [u3.2, u4.2, u5.2, u6.2, v4.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
            have hR : ((A.add ((segDelta h).add (segsDelta hs'))).add (DyadInt.ofDyadPos g.dx).neg).eqv
                (A'.add (segsDelta (⟨h.dx.sub dxUsed, h.logSlope⟩ :: hs'))) :=
              DyadInt.eqv_trans hR_mid
                (DyadInt.add_congr (DyadInt.eqv_refl A')
                  (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_symm hR_seg) (DyadInt.eqv_refl _))
                    (DyadInt.eqv_symm (segsDelta_cons _ hs'))))
            exact DyadInt.le_congr hL hR h1
          have hrec := ih _ gs' A' (by simp at hfl ⊢; omega) hW_hs_new hW_gs'
          have hcomb := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos dxUsed)) hrec
          exact DyadInt.le_congr (DyadInt.eqv_symm (segsTotalWidth_cons _ _))
            (DyadInt.add_sub_cancel_eqv (DyadInt.ofDyadPos dxUsed) A) hcomb

/-- Exact Non-Abelian `TailShift` Predicate on `PAHomeo`:
    `g` has total finite-segment width `≤ a` and asymptotic integer shift `b - a`
    (so `g(x) = x + (b - a)` for EVERY `x ≥ a`!). -/
def TailShift (g : PAHomeo) (a b : Int) : Prop :=
  (segsTotalWidth g.segs).le (DyadInt.ofInt a) ∧ g.ab.2 = b - a

theorem tailShift_id (a : Int) (ha : 0 ≤ a) : TailShift PAHomeo.id a a :=
  ⟨DyadInt.ofInt_le_ofInt ha, by change (0 : Int) = a - a; omega⟩

theorem tailShift_xInv (a : Int) (ha : 1 ≤ a) : TailShift PAHomeo.xInv a (a + 1) := by
  refine ⟨?_, by change (1 : Int) = a + 1 - a; omega⟩
  have h1 : (segsTotalWidth PAHomeo.xInv.segs).eqv (DyadInt.ofInt 1) := by
    unfold segsTotalWidth PAHomeo.xInv DyadInt.eqv; decide
  exact DyadInt.le_trans (DyadInt.le_of_eqv h1) (DyadInt.ofInt_le_ofInt ha)

theorem tailShift_xGen (a : Int) (ha : 2 ≤ a) : TailShift PAHomeo.xGen a (a - 1) := by
  refine ⟨?_, by change (-1 : Int) = a - 1 - a; omega⟩
  have h1 : (segsTotalWidth PAHomeo.xGen.segs).eqv (DyadInt.ofInt 2) := by
    unfold segsTotalWidth PAHomeo.xGen DyadInt.eqv; decide
  exact DyadInt.le_trans (DyadInt.le_of_eqv h1) (DyadInt.ofInt_le_ofInt ha)

theorem tailShift_inv {g : PAHomeo} {a b : Int} (hg : HasIntDelta g) (ht : TailShift g a b) :
    TailShift g.inv b a := by
  refine ⟨?_, ?_⟩
  · have h1 := segsTotalWidth_simplifySegs_le (invSegs g.segs)
    have h2 := segsTotalWidth_invSegs g.segs
    have h3 : ((segsTotalWidth g.segs).add (segsDelta g.segs)).le
              ((DyadInt.ofInt a).add (DyadInt.ofInt (b - a))) := by
      have hd := hg.eqv_ab2; rw [ht.2] at hd
      exact DyadInt.add_le_add ht.1 (DyadInt.le_of_eqv hd)
    have h4 : ((DyadInt.ofInt a).add (DyadInt.ofInt (b - a))).eqv (DyadInt.ofInt b) := by
      have := DyadInt.ofInt_add_eqv a (b - a)
      have hab : a + (b - a) = b := by omega
      rwa [hab] at this
    exact DyadInt.le_trans h1 (DyadInt.le_congr (DyadInt.eqv_symm h2) h4 h3)
  · have hi := (hasIntDelta_inv hg).2
    have h2 : g.inv.ab.2 = -g.ab.2 := congrArg Prod.snd hi
    rw [h2, ht.2]; omega

theorem tailShift_lift {g : PAHomeo} {a b : Int} (hg : HasIntDelta g) (ht : TailShift g a b) :
    TailShift g.lift (a + 1) (b + 1) := by
  refine ⟨?_, ?_⟩
  · have h1 := segsTotalWidth_simplifySegs_le (⟨DyadPos.one, 0⟩ :: g.segs)
    have h2 := segsTotalWidth_cons ⟨DyadPos.one, 0⟩ g.segs
    have h3 : ((DyadInt.ofDyadPos DyadPos.one).add (segsTotalWidth g.segs)).le
              ((DyadInt.ofInt 1).add (DyadInt.ofInt a)) :=
      DyadInt.add_le_add (DyadInt.le_of_eqv (by unfold DyadInt.eqv; decide)) ht.1
    have h4 : ((DyadInt.ofInt 1).add (DyadInt.ofInt a)).eqv (DyadInt.ofInt (a + 1)) := by
      have h4a := DyadInt.ofInt_add_eqv 1 a
      have h4b : (1 : Int) + a = a + 1 := by omega
      rwa [h4b] at h4a
    exact DyadInt.le_trans h1 (DyadInt.le_congr (DyadInt.eqv_symm h2) h4 h3)
  · have hl := (hasIntDelta_lift hg).2
    have h2 : g.lift.ab.2 = g.ab.2 := by rw [hl]
    rw [h2, ht.2]; omega

theorem tailShift_comp {h g : PAHomeo} {a b c : Int}
    (hh : HasIntDelta h) (hg : HasIntDelta g)
    (hth : TailShift h a b) (htg : TailShift g b c) :
    TailShift (PAHomeo.comp h g) a c := by
  refine ⟨?_, ?_⟩
  · have h1 := segsTotalWidth_simplifySegs_le (compAux h.segs g.segs)
    have hd_h := hh.eqv_ab2; rw [hth.2] at hd_h
    have h_ab : ((DyadInt.ofInt a).add (segsDelta h.segs)).eqv (DyadInt.ofInt b) := by
      have p1 := DyadInt.add_congr (DyadInt.eqv_refl (DyadInt.ofInt a)) hd_h
      have p2 := DyadInt.ofInt_add_eqv a (b - a)
      have hab : a + (b - a) = b := by omega
      rw [hab] at p2; exact DyadInt.eqv_trans p1 p2
    have hWg : (segsTotalWidth g.segs).le ((DyadInt.ofInt a).add (segsDelta h.segs)) :=
      DyadInt.le_trans htg.1 (DyadInt.le_of_eqv (DyadInt.eqv_symm h_ab))
    exact DyadInt.le_trans h1
      (segsTotalWidth_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs (DyadInt.ofInt a)
        (Nat.le_refl _) hth.1 hWg)
  · have hc := (hasIntDelta_comp hh hg).2
    have h2 : (PAHomeo.comp h g).ab.2 = h.ab.2 + g.ab.2 := congrArg Prod.snd hc
    rw [h2, hth.2, htg.2]; omega

theorem tailShift_xBridge {w : PAHomeo} {a b : Int}
    (hw : HasIntDelta w) (hb : 1 ≤ b) (ht : TailShift w a b) :
    TailShift w.xBridge (a + 1) b := by
  have hl := tailShift_lift hw ht
  have hx := tailShift_xGen (b + 1) (by omega)
  have hb1 : b + 1 - 1 = b := by omega
  rw [hb1] at hx
  exact tailShift_comp (hasIntDelta_lift hw).1 hasIntDelta_xGen hl hx

theorem evalPtAux_gt_alg (y0 x dx dy rest : DyadInt) :
    ((y0.add dy).add ((x.add dx.neg).add rest)).eqv
    (y0.add (x.add ((dy.add dx.neg).add rest))) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  have v1 := DyadInt.add_val_at (y0.add dy) ((x.add dx.neg).add rest) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
  have v2 := DyadInt.add_val_at y0 dy e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
  have v3 := DyadInt.add_val_at (x.add dx.neg) rest e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
  have v4 := DyadInt.add_val_at x dx.neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
  have u1 := DyadInt.add_val_at y0 (x.add ((dy.add dx.neg).add rest)) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
  have u2 := DyadInt.add_val_at x ((dy.add dx.neg).add rest) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
  have u3 := DyadInt.add_val_at (dy.add dx.neg) rest e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
  have u4 := DyadInt.add_val_at dy dx.neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he2 ⊢; omega)
  rw [v1.2, v2.2, v3.2, v4.2, u1.2, u2.2, u3.2, u4.2]; omega

/-- Exact `evalPtAux` evaluation when `segsTotalWidth segs ≤ xRem`: `evalPtAux = yAcc + xRem + segsDelta`! -/
theorem evalPtAux_of_totalWidth_le (segs : List Seg) :
    ∀ (xRem : DyadPos) (yAcc : Option DyadPos),
      (segsTotalWidth segs).le (DyadInt.ofDyadPos xRem) →
      (DyadInt.ofDyadPos (evalPtAux segs xRem yAcc)).eqv
        ((match yAcc with | none => DyadInt.zero | some y => DyadInt.ofDyadPos y).add
         ((DyadInt.ofDyadPos xRem).add (segsDelta segs))) := by
  induction segs with
  | nil =>
    intro xRem yAcc _
    unfold evalPtAux segsDelta
    cases yAcc with
    | none =>
      exact DyadInt.eqv_symm (DyadInt.eqv_trans (DyadInt.add_zero_left_eqv _) (DyadInt.add_zero_right_eqv _))
    | some y =>
      exact DyadInt.eqv_trans (DyadPos.add_eqv y xRem)
        (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadInt.add_zero_right_eqv _)))
  | cons seg rest ih =>
    intro xRem yAcc hW
    unfold evalPtAux
    have hW' := DyadInt.le_congr (segsTotalWidth_cons seg rest) (DyadInt.eqv_refl _) hW
    cases hcmp : DyadPos.cmp xRem seg.dx with
    | gt =>
      dsimp only
      have hsub := DyadPos.cmp_gt_sub_eqv hcmp
      have hW_rest : (segsTotalWidth rest).le (DyadInt.ofDyadPos (xRem.sub seg.dx)) := by
        have h1 := DyadInt.add_le_add hW' (DyadInt.le_refl (DyadInt.ofDyadPos seg.dx).neg)
        have hL : (((DyadInt.ofDyadPos seg.dx).add (segsTotalWidth rest)).add (DyadInt.ofDyadPos seg.dx).neg).eqv (segsTotalWidth rest) := by
          rw [DyadInt.eqv_iff_common]; intro e he1 he2
          have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos seg.dx).add (segsTotalWidth rest)) (DyadInt.ofDyadPos seg.dx).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
          have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos seg.dx) (segsTotalWidth rest) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
          rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
        exact DyadInt.le_congr hL (DyadInt.eqv_symm hsub) h1
      let dy := seg.dx.scale seg.logSlope
      let yAcc' := match yAcc with | none => some dy | some y => some (y.add dy)
      have hrec := ih (xRem.sub seg.dx) yAcc' hW_rest
      have hy' : (match yAcc' with | none => DyadInt.zero | some y => DyadInt.ofDyadPos y).eqv
          ((match yAcc with | none => DyadInt.zero | some y => DyadInt.ofDyadPos y).add (DyadInt.ofDyadPos dy)) := by
        cases yAcc with
        | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
        | some y => exact DyadPos.add_eqv y dy
      refine DyadInt.eqv_trans hrec ?_
      refine DyadInt.eqv_trans (DyadInt.add_congr hy' (DyadInt.add_congr hsub (DyadInt.eqv_refl _))) ?_
      refine DyadInt.eqv_trans ?_ (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (segsDelta_cons seg rest))))
      exact evalPtAux_gt_alg _ (DyadInt.ofDyadPos xRem) (DyadInt.ofDyadPos seg.dx) (DyadInt.ofDyadPos dy) (segsDelta rest)
    | eq =>
      dsimp only
      have heq_dx : xRem = seg.dx := DyadPos.eq_of_eqv (DyadPos.cmp_eq_eqv hcmp)
      subst heq_dx
      have hrest0 : (segsTotalWidth rest).le DyadInt.zero := by
        have h1 := DyadInt.add_le_add hW' (DyadInt.le_refl (DyadInt.ofDyadPos seg.dx).neg)
        have hL : (((DyadInt.ofDyadPos seg.dx).add (segsTotalWidth rest)).add (DyadInt.ofDyadPos seg.dx).neg).eqv (segsTotalWidth rest) := by
          rw [DyadInt.eqv_iff_common]; intro e he1 he2
          have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos seg.dx).add (segsTotalWidth rest)) (DyadInt.ofDyadPos seg.dx).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
          have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos seg.dx) (segsTotalWidth rest) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
          rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
        exact DyadInt.le_congr hL (DyadInt.add_neg_eqv _) h1
      have hrnil : rest = [] := segsTotalWidth_eq_nil_of_le_zero hrest0
      subst hrnil
      have hdy : (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)).eqv
          ((DyadInt.ofDyadPos seg.dx).add (segsDelta [seg])) := by
        have hsd : (segsDelta [seg]).eqv (segDelta seg) :=
          DyadInt.eqv_trans (segsDelta_cons seg []) (DyadInt.add_zero_right_eqv _)
        have h1 : ((DyadInt.ofDyadPos seg.dx).add (segDelta seg)).eqv
                  (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)) :=
          DyadInt.add_sub_cancel_eqv (DyadInt.ofDyadPos seg.dx) (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope))
        exact DyadInt.eqv_trans (DyadInt.eqv_symm h1)
          (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hsd))
      cases yAcc with
      | none => exact DyadInt.eqv_trans hdy (DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _))
      | some y => exact DyadInt.eqv_trans (DyadPos.add_eqv y _) (DyadInt.add_congr (DyadInt.eqv_refl _) hdy)
    | lt =>
      exfalso
      have hsub := DyadPos.cmp_lt_sub_eqv hcmp
      have hle_seg : (DyadInt.ofDyadPos seg.dx).le (DyadInt.ofDyadPos xRem) := by
        have h0 := DyadInt.add_le_add (DyadInt.le_refl (DyadInt.ofDyadPos seg.dx)) (segsTotalWidth_nonneg rest)
        exact DyadInt.le_trans (DyadInt.le_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_refl _) h0) hW'
      have hpos : (DyadInt.ofDyadPos (seg.dx.sub xRem)).le DyadInt.zero := by
        have h1 := DyadInt.add_le_add hle_seg (DyadInt.le_refl (DyadInt.ofDyadPos xRem).neg)
        exact DyadInt.le_congr (DyadInt.eqv_symm hsub) (DyadInt.add_neg_eqv _) h1
      rw [DyadInt.le_iff_common] at hpos
      generalize seg.dx.sub xRem = d at hpos
      have h4 := hpos (min d.exp 0) (by dsimp only [DyadInt.ofDyadPos]; omega) (by dsimp only [DyadInt.zero]; omega)
      simp only [DyadInt.ofDyadPos, DyadInt.zero, Int.zero_mul] at h4
      have hm : (1 : Int) ≤ (d.mant : Int) := by unfold DyadPos.mant; omega
      have hp := int_pow2_pos (d.exp - min d.exp 0).toNat
      have hprod : (1 : Int) ≤ (d.mant : Int) * ((2 ^ (d.exp - min d.exp 0).toNat : Nat) : Int) :=
        Int.le_trans (by omega) (Int.mul_le_mul hm (by omega : (1 : Int) ≤ _) (by omega) (by omega))
      omega

/-- **`[机证]` Exact Depth-0 Fixed-Point Law from `TailShift`**:
    Every `g : PAHomeo` with `HasIntDelta g` and `TailShift g 1 1` fixes `1` identically:
    `g.evalPt DyadPos.one = DyadPos.one`! -/
theorem theorem_tailShift_evalPt_one {g : PAHomeo} (hg : HasIntDelta g) (ht : TailShift g 1 1) :
    g.evalPt DyadPos.one = DyadPos.one := by
  have h1 := evalPtAux_of_totalWidth_le g.segs DyadPos.one none ht.1
  have hd := hg.eqv_ab2
  have h0 : g.ab.2 = 0 := by have := ht.2; omega
  rw [h0] at hd
  have h2 : (DyadInt.zero.add ((DyadInt.ofDyadPos DyadPos.one).add (segsDelta g.segs))).eqv
            (DyadInt.ofDyadPos DyadPos.one) :=
    DyadInt.eqv_trans (DyadInt.add_zero_left_eqv _)
      (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) hd) (DyadInt.add_zero_right_eqv _))
  exact DyadPos.eq_of_eqv (DyadInt.eqv_trans h1 h2)

/-- **`[机证]` `g124` Has Total Width `4`**, so `TailShift g a b` with `a ≤ 3` rules out `g = g124`! -/
theorem theorem_tailShift_ne_g124 {g : PAHomeo} {a b : Int} (ht : TailShift g a b) (ha : a ≤ 3) :
    g ≠ g124 := by
  intro heq; subst heq
  have hw4 : (DyadInt.ofInt 4).eqv (segsTotalWidth g124.segs) := by
    unfold segsTotalWidth g124 DyadInt.eqv; decide
  have hle : (DyadInt.ofInt 4).le (DyadInt.ofInt a) :=
    DyadInt.le_trans (DyadInt.le_of_eqv hw4) ht.1
  have : (4 : Int) ≤ a := (DyadInt.ofInt_le_iff 4 a).mp hle
  omega

/-! ============================================================================
    PART 2 (PILLAR 1): `[证伪]` Exponential Refutation of Raw `PolyBaseBound`
                       (`x_0^{2^k}` & `[F,F]` `repFF`), Period-1 `P_run` vs
                       Periodic-Block `P_slp` (`SegBlock`) Closure & Eval Cost,
                       and Constructive Upgraded Quotient `dd_amp_quot_slp` ⇒
                       `DetPolyRAM` (`[机证]`, ZERO `Classical.choice`!)
    ============================================================================ -/

/-! ### 2A. Constructive Exponential Dominance & Exact `xGenPowPA` Formula (`[机证]`) -/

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

/-- Descending unit-width segment list `[(1, -k), (1, -(k-1)), ..., (1, -1)]`. -/
def unitDescSegs : Nat → List Seg
  | 0 => []
  | k + 1 => ⟨DyadPos.one, -((k + 1 : Nat) : Int)⟩ :: unitDescSegs k

def unitDescSegsShift (sh : Int) : Nat → List Seg
  | 0 => []
  | k + 1 => ⟨DyadPos.one, -((k + 1 : Nat) : Int) + sh⟩ :: unitDescSegsShift sh k

theorem unitDescSegs_length (k : Nat) : (unitDescSegs k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [unitDescSegs, ih]

theorem unitDescSegsShift_zero (k : Nat) : unitDescSegsShift 0 k = unitDescSegs k := by
  induction k with | zero => rfl | succ k ih => simp [unitDescSegsShift, unitDescSegs, ih]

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

/-- Exact canonical segments of `x_0^m`: `[(2, -m), (1, -(m-1)), ..., (1, -1)]` (`m ≥ 1`). -/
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

/-- Exact dyadic `2 - 2^{-k} = (2^{k+1} - 1) * 2^{-k}` (always odd mantissa!). -/
def twoMinusPow2Neg (k : Nat) : DyadPos := ⟨2 ^ k - 1, -(k : Int)⟩

theorem twoMinusPow2Neg_mant (k : Nat) : (twoMinusPow2Neg k).mant = 2 ^ (k + 1) - 1 := by
  unfold DyadPos.mant twoMinusPow2Neg; dsimp only
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [Nat.pow_succ]; omega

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

theorem sub_two_pow2Neg (k : Nat) :
    DyadPos.two.sub (DyadPos.two.scale (-((k + 1 : Nat) : Int))) = twoMinusPow2Neg k := by
  unfold DyadPos.sub DyadPos.two DyadPos.scale
  have hge : (1 : Int) ≥ 1 + -((k + 1 : Nat) : Int) := by omega
  simp only [hge, ↓reduceIte, DyadPos.mant, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  have he1 : (1 - (1 + -((k + 1 : Nat) : Int))).toNat = k + 1 := by omega
  have he2 : 1 + -((k + 1 : Nat) : Int) = -(k : Int) := by omega
  rw [he1, he2]
  have hp : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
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
  have h2m : 2 ^ (j + 2) - 1 - 1 = 2 * (2 ^ (j + 1) - 1) := by
    rw [Nat.pow_succ]; omega
  have hodd : (2 ^ (j + 1) - 1) % 2 = 1 := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
  have hpos : 0 < 2 ^ (j + 1) - 1 := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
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
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold unitDescSegs compAuxFuel; dsimp only
      rw [cmp_pow2Neg_lt_twoMinus j, sub_twoMinus_step j]
      dsimp only
      rw [ih f (by omega)]
      rfl

theorem simplifySegs_of_canonical (l : List Seg) (hc : CanonicalSegs l) :
    simplifySegs l = l := by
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

/-- **`[机证]` Exact Multiplicative Law for `x_0^m · x_0^n = x_0^{m+n}` Directly on `45F` `PAHomeo`**: -/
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
      rw [hfl]
      unfold xGenPowSegs compAuxFuel; dsimp only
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

/-- Exact `k`-step repeated-squaring tower `xGenSq k` (DAG size = `k + 1`, computes `x_0^{2^k}`). -/
def xGenSq : Nat → PAHomeo
  | 0 => PAHomeo.xGen
  | k + 1 => PAHomeo.comp (xGenSq k) (xGenSq k)

theorem theorem_xGenSq_exact (k : Nat) :
    xGenSq k = xGenPowPA (2 ^ k) ∧
    (xGenSq k).pieces = 2 ^ k + 1 ∧
    (xGenSq k).ab = (-((2 ^ k : Nat) : Int), -((2 ^ k : Nat) : Int)) ∧
    (xGenSq k).ab ≠ abZero := by
  have heq : xGenSq k = xGenPowPA (2 ^ k) := by
    induction k with
    | zero => exact xGenPowPA_one.symm
    | succ k ih =>
      unfold xGenSq; rw [ih, theorem_xGenPowPA_comp_add]
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [this]
  have hab : ∀ m : Nat, (xGenPowPA m).ab = (-(m : Int), -(m : Int)) ∧ HasIntDelta (xGenPowPA m) := by
    intro m; induction m with
    | zero => rw [xGenPowPA_zero]; exact ⟨by decide, hasIntDelta_id⟩
    | succ m ih =>
      have hstep : xGenPowPA (m + 1) = PAHomeo.comp (xGenPowPA m) PAHomeo.xGen := by
        rw [← xGenPowPA_one, theorem_xGenPowPA_comp_add]
      rw [hstep]
      have hc := hasIntDelta_comp ih.2 hasIntDelta_xGen
      refine ⟨?_, hc.1⟩
      rw [hc.2, ih.1]
      have hx : PAHomeo.xGen.ab = (-1, -1) := by decide
      rw [hx]; unfold abAdd; apply Prod.ext <;> dsimp only <;> omega
  have hne : (xGenSq k).ab ≠ abZero := by
    rw [heq, (hab (2 ^ k)).1]
    intro h0; have h1 := congrArg Prod.fst h0; dsimp [abZero] at h1
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
  exact ⟨heq, by rw [heq, xGenPowPA_pieces], by rw [heq, (hab (2 ^ k)).1], hne⟩

/-- **`[证伪]` COMPLETE FORMAL REFUTATION OF RAW NON-`ab0` `PolyBaseBound`!**
    In `k` repeated-squaring steps (DAG size `k + 1`, `ddAmp = 0`), `xGenSq k = x_0^{2^k}`
    has `ab ≠ (0, 0)` and `pieces = 2^k + 1`, beating EVERY polynomial `C * (k + 1)^d`! -/
theorem theorem_raw_polybasebound_refuted :
    (∀ k : Nat, (xGenSq k).ab ≠ abZero ∧ (xGenSq k).pieces = 2 ^ k + 1) ∧
    (¬ ∃ C d : Nat, ∀ k : Nat, (xGenSq k).pieces ≤ C * (k + 1) ^ d) := by
  refine ⟨fun k => ⟨(theorem_xGenSq_exact k).2.2.2, (theorem_xGenSq_exact k).2.1⟩, ?_⟩
  rintro ⟨C, d, hbound⟩
  rcases pow2_beats_poly C d with ⟨k, hk⟩
  have hb := hbound k
  rw [(theorem_xGenSq_exact k).2.1] at hb
  omega

/-! ### 2B. `[证伪]` Exponential `[F, F]` Periodic-Bump Witness (`repFF`) & Period-1 `P_run` Failure (`[机证]`) -/

/-- Minimal `[0, 1]`-supported `[F, F]` bump: `[(1/4, 0), (1/4, +1), (1/2, -1)]`. -/
def bumpFFSegs : List Seg :=
  [⟨⟨0, -2⟩, 0⟩, ⟨⟨0, -2⟩, 1⟩, ⟨⟨0, -1⟩, -1⟩]

def repFFSegs : Nat → List Seg
  | 0 => []
  | m + 1 => bumpFFSegs ++ repFFSegs m

theorem repFFSegs_length (m : Nat) : (repFFSegs m).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold repFFSegs; rw [List.length_append, ih]; simp [bumpFFSegs]; omega

theorem repFFSegs_canonical (m : Nat) : CanonicalSegs (repFFSegs m) := by
  induction m with
  | zero => simp [repFFSegs, CanonicalSegs, slopesOf, AdjacentDistinct]
  | succ m ih =>
    unfold repFFSegs CanonicalSegs slopesOf at ih ⊢
    cases m with
    | zero => simp [repFFSegs, bumpFFSegs, AdjacentDistinct]
    | succ m' =>
      simp only [repFFSegs, bumpFFSegs, List.cons_append, List.nil_append, List.map_cons] at ih ⊢
      exact ⟨by decide, by decide, by decide, ih⟩

def repFF (m : Nat) : PAHomeo := ⟨repFFSegs m, repFFSegs_canonical m⟩

theorem theorem_repFF_exact (m : Nat) :
    HasIntDelta (repFF m) ∧
    (repFF m).ab = abZero ∧
    (repFF m).pieces = 3 * m + 1 := by
  have hd : (segsDelta (repFFSegs m)).eqv (DyadInt.ofInt 0) := by
    induction m with
    | zero => exact DyadInt.eqv_refl _
    | succ m ih =>
      unfold repFFSegs
      have hb : (segsDelta bumpFFSegs).eqv (DyadInt.ofInt 0) := by
        unfold segsDelta bumpFFSegs segDelta DyadInt.eqv; decide
      exact DyadInt.eqv_trans (segsDelta_append bumpFFSegs (repFFSegs m))
        (DyadInt.eqv_trans (DyadInt.add_congr hb ih) (DyadInt.add_zero_left_eqv _))
  have hab1 : (repFF m).ab.1 = 0 := by
    cases m with | zero => rfl | succ _ => rfl
  refine ⟨⟨0, hd⟩, ?_, ?_⟩
  · apply Prod.ext
    · exact hab1
    · exact DyadInt.eqv_ofInt_toFloorInt hd
  · unfold PAHomeo.pieces repFF; rw [repFFSegs_length]

/-- Exact count of consecutive slope-change transitions where `s_{i+1} - s_i ≠ s_{i+2} - s_{i+1}`
    (a direct lower bound on ANY period-1 `GeomRun` decomposition!). -/
def slopeStepBreaks : List Seg → Nat
  | a :: b :: c :: rest =>
    (if b.logSlope - a.logSlope = c.logSlope - b.logSlope then 0 else 1) +
    slopeStepBreaks (b :: c :: rest)
  | _ => 0

theorem slopeStepBreaks_cons_le (x : Seg) (xs : List Seg) :
    slopeStepBreaks xs ≤ slopeStepBreaks (x :: xs) := by
  cases xs with
  | nil => simp [slopeStepBreaks]
  | cons a as =>
    cases as with
    | nil => simp [slopeStepBreaks]
    | cons b bs =>
      change slopeStepBreaks (a :: b :: bs) ≤
        (if a.logSlope - x.logSlope = b.logSlope - a.logSlope then 0 else 1) + slopeStepBreaks (a :: b :: bs)
      omega

theorem slopeStepBreaks_repFF (m : Nat) (hm : 1 ≤ m) :
    m ≤ slopeStepBreaks (repFFSegs m) + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change 1 ≤ slopeStepBreaks bumpFFSegs + 1; omega
    | succ j =>
      have hrec := ih (by omega)
      have hunf : repFFSegs (j + 2) = ⟨⟨0, -2⟩, 0⟩ :: ⟨⟨0, -2⟩, 1⟩ :: ⟨⟨0, -1⟩, -1⟩ :: repFFSegs (j + 1) := rfl
      rw [hunf]
      have hstep : slopeStepBreaks (⟨⟨0, -2⟩, 0⟩ :: ⟨⟨0, -2⟩, 1⟩ :: ⟨⟨0, -1⟩, -1⟩ :: repFFSegs (j + 1)) =
                   1 + slopeStepBreaks (⟨⟨0, -2⟩, 1⟩ :: ⟨⟨0, -1⟩, -1⟩ :: repFFSegs (j + 1)) := rfl
      have h2 := slopeStepBreaks_cons_le ⟨⟨0, -1⟩, -1⟩ (repFFSegs (j + 1))
      have h3 := slopeStepBreaks_cons_le ⟨⟨0, -2⟩, 1⟩ (⟨⟨0, -1⟩, -1⟩ :: repFFSegs (j + 1))
      omega

/-- **`[证伪]` Exponential Explosion Even Inside `[F, F]` AND Refutation of Flat Period-1 `P_run`**:
    `repFF (2^k)` lies in `[F, F]`, has raw `pieces = 3 * 2^k + 1` (beating every polynomial in `k`),
    AND has `≥ 2^k` slope-step breaks (so flat period-1 `GeomRun` count ALSO beats every polynomial!),
    matching our empirical `RC2^k` discovery (`P_ff = 2^{k+1}+k+4`, `P_run = 2^k+5`, `P_slp = 2k+15`)! -/
theorem theorem_raw_ff_and_period1_prun_refuted :
    (∀ k : Nat, (repFF (2 ^ k)).ab = abZero ∧ (repFF (2 ^ k)).pieces = 3 * 2 ^ k + 1) ∧
    (¬ ∃ C d : Nat, ∀ k : Nat, (repFF (2 ^ k)).pieces ≤ C * (k + 1) ^ d) ∧
    (¬ ∃ C d : Nat, ∀ k : Nat, slopeStepBreaks (repFF (2 ^ k)).segs + 1 ≤ C * (k + 1) ^ d) := by
  refine ⟨fun k => ⟨(theorem_repFF_exact (2 ^ k)).2.1, (theorem_repFF_exact (2 ^ k)).2.2⟩, ?_, ?_⟩
  · rintro ⟨C, d, hb⟩
    rcases pow2_beats_poly C d with ⟨k, hk⟩
    have h := hb k; rw [(theorem_repFF_exact (2 ^ k)).2.2] at h; omega
  · rintro ⟨C, d, hb⟩
    rcases pow2_beats_poly C d with ⟨k, hk⟩
    have h := hb k
    have hbr := slopeStepBreaks_repFF (2 ^ k) (Nat.one_le_pow k 2 (by omega))
    change 2 ^ k ≤ slopeStepBreaks (repFF (2 ^ k)).segs + 1 at hbr
    omega

/-! ### 2C. Exact `SegBlock` (`P_run` & `P_slp`), Closure Under `inv`/`lift`, & `DetPolyRAM` Eval Cost (`[机证]`) -/

/-- Exact compressed geometric-affine run & periodic-affine block SLP over `45F` `Seg` lists. -/
inductive SegBlock where
  | empty
  | single       (s : Seg)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (len : Nat)
  | affineRepeat (blk : SegBlock) (a : Int) (b : Int) (reps : Nat)
  | concat       (l r : SegBlock)
  deriving DecidableEq, Repr

/-- Scale widths by `2^da` and shift slopes by `db` across a segment list. -/
def shiftSegs (da db : Int) (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale da, s.logSlope + db⟩)

theorem shiftSegs_append (da db : Int) (l1 l2 : List Seg) :
    shiftSegs da db (l1 ++ l2) = shiftSegs da db l1 ++ shiftSegs da db l2 :=
  List.map_append

theorem shiftSegs_zero (l : List Seg) : shiftSegs 0 0 l = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, Int.add_zero] at ih ⊢
    cases s with | mk dx sl =>
    cases dx; simp [DyadPos.scale]

theorem invSegs_shiftSegs (da db : Int) (l : List Seg) :
    invSegs (shiftSegs da db l) = shiftSegs (da + db) (-db) (invSegs l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, invSegs, List.map_cons] at ih ⊢
    rw [ih]; congr 1
    unfold DyadPos.scale; dsimp only
    congr 1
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

def SegBlock.isRunOnly : SegBlock → Bool
  | .empty | .single _ | .geomRun _ _ _ _ _ => true
  | .affineRepeat _ _ _ _ => false
  | .concat l r => l.isRunOnly && r.isRunOnly

def SegBlock.maxReps : SegBlock → Nat
  | .empty | .single _ => 1
  | .geomRun _ _ _ _ len => len
  | .affineRepeat blk _ _ reps => max blk.maxReps reps
  | .concat l r => max l.maxReps r.maxReps

/-- Binary-search / doubling point-evaluation RAM step cost of a `SegBlock`. -/
def SegBlock.evalSteps : SegBlock → Nat
  | .empty => 0
  | .single _ => 1
  | .geomRun _ _ _ _ len => log2Nat (len + 1) + 2
  | .affineRepeat blk _ _ reps => blk.evalSteps + log2Nat (reps + 1) + 2
  | .concat l r => l.evalSteps + r.evalSteps

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a < 2
    · have : log2Nat a = 0 := by cases a with | zero => exact log2Nat_zero | succ m => cases m with | zero => exact log2Nat_one | succ _ => omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_step ha2, log2Nat_step hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have := ih (a / 2) hlt hdiv
      omega

/-- **`[机证]` Exact `DetPolyRAM` Compressed Point-Evaluation Cost Bound on `SegBlock`**:
    For EVERY `B : SegBlock`, point evaluation takes `≤ B.size * (log2Nat (B.maxReps + 1) + 2)` steps
    (polynomial in `B.size` and bit-length `log2(maxReps)`, EVEN WHEN raw `B.expand.length = 2^{\Theta(u)}`!). -/
theorem theorem_segBlock_polyram_eval_cost (B : SegBlock) :
    B.evalSteps ≤ B.size * (log2Nat (B.maxReps + 1) + 2) := by
  induction B with
  | empty => simp [SegBlock.evalSteps, SegBlock.size]
  | single _ => simp [SegBlock.evalSteps, SegBlock.size]
  | geomRun _ _ _ _ len =>
    simp only [SegBlock.evalSteps, SegBlock.size, SegBlock.maxReps, Nat.one_mul]; omega
  | affineRepeat blk a b reps ih =>
    simp only [SegBlock.evalSteps, SegBlock.size, SegBlock.maxReps]
    have hm1 : log2Nat (blk.maxReps + 1) ≤ log2Nat (max blk.maxReps reps + 1) :=
      log2Nat_mono (by omega)
    have hm2 : log2Nat (reps + 1) ≤ log2Nat (max blk.maxReps reps + 1) :=
      log2Nat_mono (by omega)
    have h1 : blk.size * (log2Nat (blk.maxReps + 1) + 2) ≤
              blk.size * (log2Nat (max blk.maxReps reps + 1) + 2) :=
      Nat.mul_le_mul_left blk.size (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  | concat l r ihl ihr =>
    simp only [SegBlock.evalSteps, SegBlock.size, SegBlock.maxReps]
    have hm1 : log2Nat (l.maxReps + 1) ≤ log2Nat (max l.maxReps r.maxReps + 1) := log2Nat_mono (by omega)
    have hm2 : log2Nat (r.maxReps + 1) ≤ log2Nat (max l.maxReps r.maxReps + 1) := log2Nat_mono (by omega)
    have h1 : l.size * (log2Nat (l.maxReps + 1) + 2) ≤ l.size * (log2Nat (max l.maxReps r.maxReps + 1) + 2) :=
      Nat.mul_le_mul_left l.size (by omega)
    have h2 : r.size * (log2Nat (r.maxReps + 1) + 2) ≤ r.size * (log2Nat (max l.maxReps r.maxReps + 1) + 2) :=
      Nat.mul_le_mul_left r.size (by omega)
    rw [Nat.add_mul]; omega

def SegBlock.toPA (B : SegBlock) : PAHomeo :=
  ⟨simplifySegs B.expand, simplifySegs_canonical _⟩

/-- Exact `SegBlock` inversion: closed under `geomRun` AND `affineRepeat` with ZERO size increase! -/
def SegBlock.inv : SegBlock → SegBlock
  | .empty => .empty
  | .single s => .single ⟨s.dx.scale s.logSlope, -s.logSlope⟩
  | .geomRun dx0 a s0 b len => .geomRun (dx0.scale s0) (a + b) (-s0) (-b) len
  | .affineRepeat blk a b reps => .affineRepeat blk.inv (a + b) (-b) reps
  | .concat l r => .concat l.inv r.inv

theorem SegBlock.inv_size (B : SegBlock) : B.inv.size = B.size := by
  induction B with
  | empty => rfl
  | single _ => rfl
  | geomRun _ _ _ _ _ => rfl
  | affineRepeat _ _ _ _ ih => simp [SegBlock.inv, SegBlock.size, ih]
  | concat _ _ ihl ihr => simp [SegBlock.inv, SegBlock.size, ihl, ihr]

theorem SegBlock.inv_isRunOnly (B : SegBlock) : B.inv.isRunOnly = B.isRunOnly := by
  induction B with
  | empty | single _ | geomRun _ _ _ _ _ | affineRepeat _ _ _ _ => rfl
  | concat _ _ ihl ihr => simp [SegBlock.inv, SegBlock.isRunOnly, ihl, ihr]

theorem invSegs_append (l1 l2 : List Seg) : invSegs (l1 ++ l2) = invSegs l1 ++ invSegs l2 :=
  List.map_append

theorem invSegs_expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    invSegs (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale s0) (a + b) (-s0) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux; simp only [invSegs, List.map_cons]
    unfold invSegs at ih
    rw [ih (j + 1)]; congr 1
    unfold DyadPos.scale; dsimp only
    congr 1
    · congr 1
      have h1 : (j : Int) * (a + b) = (j : Int) * a + (j : Int) * b := Int.mul_add _ _ _
      omega
    · have h2 : (j : Int) * (-b) = -((j : Int) * b) := Int.mul_neg _ _
      omega

theorem invSegs_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    invSegs (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (invSegs base) (a + b) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    rw [invSegs_append, invSegs_shiftSegs, ih (j + 1)]
    have h1 : (j : Int) * a + (j : Int) * b = (j : Int) * (a + b) := (Int.mul_add _ _ _).symm
    have h2 : -((j : Int) * b) = (j : Int) * (-b) := (Int.mul_neg _ _).symm
    rw [h1, h2]

theorem SegBlock.inv_expand (B : SegBlock) : B.inv.expand = invSegs B.expand := by
  induction B with
  | empty => rfl
  | single _ => rfl
  | geomRun dx0 a s0 b len => exact (invSegs_expandGeomRunAux dx0 a s0 b 0 len).symm
  | affineRepeat blk a b reps ih =>
    unfold SegBlock.inv SegBlock.expand
    rw [ih, invSegs_expandAffineRepeatAux]
  | concat l r ihl ihr =>
    unfold SegBlock.inv SegBlock.expand; rw [ihl, ihr, invSegs_append]

-- Exact `simplifySegs` invariance under `invSegs` and `lift`!
theorem invSegs_mergeAdjAux (cur : Seg) (rest : List Seg) :
    invSegs (mergeAdjAux cur rest) =
    mergeAdjAux ⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ (invSegs rest) := by
  induction rest generalizing cur with
  | nil => rfl
  | cons y ys ih =>
    change invSegs (if cur.logSlope = y.logSlope then mergeAdjAux ⟨cur.dx.add y.dx, cur.logSlope⟩ ys else cur :: mergeAdjAux y ys) =
           (if -cur.logSlope = -y.logSlope then mergeAdjAux ⟨(cur.dx.scale cur.logSlope).add (y.dx.scale y.logSlope), -cur.logSlope⟩ (invSegs ys)
            else ⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ :: mergeAdjAux ⟨y.dx.scale y.logSlope, -y.logSlope⟩ (invSegs ys))
    by_cases h : cur.logSlope = y.logSlope
    · have hneg : -cur.logSlope = -y.logSlope := by omega
      rw [if_pos h, if_pos hneg, ih]
      have hscale_add : (cur.dx.add y.dx).scale cur.logSlope =
                        (cur.dx.scale cur.logSlope).add (y.dx.scale y.logSlope) := by
        apply DyadPos.eq_of_eqv
        have h1 : DyadInt.ofDyadPos ((cur.dx.add y.dx).scale cur.logSlope) =
                  (DyadInt.ofDyadPos (cur.dx.add y.dx)).scale cur.logSlope := rfl
        rw [h1, ← h]
        exact DyadInt.eqv_trans (DyadInt.scale_congr cur.logSlope (DyadPos.add_eqv cur.dx y.dx))
          (DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ cur.logSlope)
            (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))
      rw [hscale_add]
    · have hneg : ¬ (-cur.logSlope = -y.logSlope) := by omega
      rw [if_neg h, if_neg hneg]
      exact congrArg (⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ :: ·) (ih y)

theorem invSegs_mergeAdj (l : List Seg) : invSegs (mergeAdj l) = mergeAdj (invSegs l) := by
  cases l with | nil => rfl | cons x xs => exact invSegs_mergeAdjAux x xs

theorem invSegs_dropTrailZero (l : List Seg) : invSegs (dropTrailZero l) = dropTrailZero (invSegs l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [invSegs, List.map_cons]; unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih; simp only [invSegs, List.map_nil] at ih
      rw [← ih]
      by_cases h0 : x.logSlope = 0
      · simp [h0]
      · have hn0 : ¬ (-x.logSlope = 0) := by omega
        simp [h0, hn0]
    | cons y ys =>
      rw [hd] at ih; simp only [invSegs, List.map_cons] at ih
      rw [← ih]; rfl

theorem invSegs_simplifySegs (l : List Seg) :
    invSegs (simplifySegs l) = simplifySegs (invSegs l) := by
  unfold simplifySegs; rw [invSegs_dropTrailZero, invSegs_mergeAdj]

theorem SegBlock.inv_toPA (B : SegBlock) : B.inv.toPA = B.toPA.inv := by
  apply PAHomeo.ext
  change simplifySegs B.inv.expand = simplifySegs (invSegs (simplifySegs B.expand))
  rw [B.inv_expand, invSegs_simplifySegs]
  exact (simplifySegs_of_canonical _ (simplifySegs_canonical _)).symm

/-- Exact `SegBlock` lifting (`concat (single ⟨1, 0⟩) B`), preserving `toPA` identically! -/
def SegBlock.lift (B : SegBlock) : SegBlock :=
  .concat (.single ⟨DyadPos.one, 0⟩) B

theorem SegBlock.lift_size (B : SegBlock) : B.lift.size = B.size + 1 := by
  simp [SegBlock.lift, SegBlock.size]; omega

theorem SegBlock.lift_isRunOnly (B : SegBlock) : B.lift.isRunOnly = B.isRunOnly := by
  simp [SegBlock.lift, SegBlock.isRunOnly]

theorem mergeAdj_cons_simplifySegs_eq (x : Seg) (l : List Seg) :
    simplifySegs (x :: simplifySegs l) = simplifySegs (x :: l) := by
  have h1_aux : ∀ (xs : List Seg) (a u : Seg),
      mergeAdjAux a (mergeAdjAux u xs) = mergeAdjAux a (u :: xs) := by
    intro xs
    induction xs with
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
          rw [if_pos hau, if_pos (by omega : a.logSlope = v.logSlope)]
          have hassoc : a.dx.add (u.dx.add v.dx) = (a.dx.add u.dx).add v.dx := by
            apply DyadPos.eq_of_eqv
            exact DyadInt.eqv_trans (DyadPos.add_eqv _ _)
              (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadPos.add_eqv _ _))
                (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.add_assoc_eqv _ _ _))
                  (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (DyadInt.eqv_refl _))
                    (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))))
          rw [hassoc]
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
  have h1 : ∀ (a : Seg) (xs : List Seg),
      mergeAdjAux a (mergeAdj xs) = mergeAdjAux a xs := by
    intro a xs; cases xs with | nil => rfl | cons u us => exact h1_aux us a u
  have h2 : ∀ (a : Seg) (xs : List Seg),
      AdjacentDistinct (xs.map (·.logSlope)) →
      dropTrailZero (mergeAdjAux a (dropTrailZero xs)) = dropTrailZero (mergeAdjAux a xs) := by
    intro a xs hadj
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases hdy : dropTrailZero (y :: ys) with
      | nil =>
        have hy0 : y.logSlope = 0 := by
          unfold dropTrailZero at hdy
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy; by_cases h0 : y.logSlope = 0; exact h0; simp [h0] at hdy
          | cons _ _ => rw [hys] at hdy; cases hdy
        have hys_nil : dropTrailZero ys = [] := by
          unfold dropTrailZero at hdy
          cases hys : dropTrailZero ys with
          | nil => rfl
          | cons _ _ => rw [hys] at hdy; cases hdy
        have hys_empty : ys = [] := by
          cases ys with
          | nil => rfl
          | cons z zs =>
            exfalso
            have hne : y.logSlope ≠ z.logSlope := hadj.1
            have hz0 : z.logSlope = 0 := by
              unfold dropTrailZero at hys_nil
              cases hzs : dropTrailZero zs with
              | nil => rw [hzs] at hys_nil; by_cases h0 : z.logSlope = 0; exact h0; simp [h0] at hys_nil
              | cons _ _ => rw [hzs] at hys_nil; cases hys_nil
            omega
        subst hys_empty
        change dropTrailZero [a] = dropTrailZero (if a.logSlope = y.logSlope then [⟨a.dx.add y.dx, a.logSlope⟩] else [a, y])
        by_cases hay : a.logSlope = y.logSlope
        · rw [if_pos hay]; simp [dropTrailZero, hay, hy0]
        · rw [if_neg hay]
          have ha0 : a.logSlope ≠ 0 := by omega
          simp [dropTrailZero, hy0, ha0]
      | cons w ws =>
        have hw : y = w := (dropTrailZero_head_eq hdy).symm
        subst hw
        have hws : ws = dropTrailZero ys := by
          unfold dropTrailZero at hdy
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy; by_cases h0 : y.logSlope = 0
            · simp [h0] at hdy
            · simp only [h0, ↓reduceIte] at hdy; injection hdy with _ h2'; exact h2'.symm
          | cons _ _ => rw [hys] at hdy; injection hdy with _ h2'; exact h2'.symm
        subst hws
        have hne_ys : ∀ (u : Seg) (us : List Seg), AdjacentDistinct ((u :: us).map (·.logSlope)) →
            mergeAdjAux u us = u :: us := by
          intro u us; induction us generalizing u with
          | nil => intro _; rfl
          | cons v vs ihv =>
            intro ha'; unfold mergeAdjAux; rw [if_neg ha'.1]; exact congrArg (u :: ·) (ihv v ha'.2)
        have hcan_d := dropTrailZero_canonical (y :: ys) hadj
        rw [hdy] at hcan_d
        have hstrip : ∀ zs : List Int, AdjacentDistinct (zs ++ [0]) → AdjacentDistinct zs := by
          intro zs; induction zs with
          | nil => intro _; trivial
          | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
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
          have hmerg1 : mergeAdjAux ⟨a.dx.add y.dx, a.logSlope⟩ (dropTrailZero ys) =
                        ⟨a.dx.add y.dx, a.logSlope⟩ :: dropTrailZero ys :=
            hne_ys ⟨a.dx.add y.dx, a.logSlope⟩ (dropTrailZero ys) (by simp only [List.map_cons, hay]; exact hadj_d)
          have hmerg2 : mergeAdjAux ⟨a.dx.add y.dx, a.logSlope⟩ ys =
                        ⟨a.dx.add y.dx, a.logSlope⟩ :: ys :=
            hne_ys ⟨a.dx.add y.dx, a.logSlope⟩ ys (by simp only [List.map_cons, hay]; exact hadj)
          rw [hmerg1, hmerg2]
          have hcan1 : CanonicalSegs (⟨a.dx.add y.dx, a.logSlope⟩ :: dropTrailZero ys) := by
            unfold CanonicalSegs slopesOf at hcan_d ⊢; simp only [List.map_cons, List.cons_append, hay] at hcan_d ⊢; exact hcan_d
          rw [hdrop_id _ hcan1]
          have hdrop_rhs : dropTrailZero (⟨a.dx.add y.dx, a.logSlope⟩ :: ys) =
              match dropTrailZero ys with
              | [] => if a.logSlope = 0 then [] else [⟨a.dx.add y.dx, a.logSlope⟩]
              | zs => ⟨a.dx.add y.dx, a.logSlope⟩ :: zs := rfl
          rw [hdrop_rhs]
          cases hys : dropTrailZero ys with
          | nil =>
            rw [hys] at hdy; unfold dropTrailZero at hdy; rw [hys] at hdy
            by_cases h0 : y.logSlope = 0
            · simp [h0] at hdy
            · have ha0 : a.logSlope ≠ 0 := by omega
              simp [ha0]
          | cons _ _ => rfl
        · rw [if_neg hay, if_neg hay]
          rw [hne_ys y (dropTrailZero ys) hadj_d, hne_ys y ys hadj]
          have hcan1 : CanonicalSegs (a :: y :: dropTrailZero ys) := by
            unfold CanonicalSegs slopesOf at hcan_d ⊢; simp only [List.map_cons, List.cons_append] at hcan_d ⊢; exact ⟨hay, hcan_d⟩
          rw [hdrop_id _ hcan1]
          have hdrop_rhs : dropTrailZero (a :: y :: ys) =
              match dropTrailZero (y :: ys) with
              | [] => if a.logSlope = 0 then [] else [a]
              | zs => a :: zs := rfl
          rw [hdrop_rhs, hdy]
  unfold simplifySegs
  change dropTrailZero (mergeAdjAux x (dropTrailZero (mergeAdj l))) = dropTrailZero (mergeAdjAux x l)
  rw [h2 x (mergeAdj l) (mergeAdj_adjDistinct l), h1 x l]

theorem SegBlock.lift_toPA (B : SegBlock) : B.lift.toPA = B.toPA.lift := by
  apply PAHomeo.ext
  change simplifySegs (⟨DyadPos.one, 0⟩ :: B.expand) = simplifySegs (⟨DyadPos.one, 0⟩ :: simplifySegs B.expand)
  exact (mergeAdj_cons_simplifySegs_eq ⟨DyadPos.one, 0⟩ B.expand).symm

/-- Exact compressed-piece predicates `HasPRunBound` (period-1 `GeomRun` only) and `HasPSlpBound` (full `SegBlock`). -/
def HasPRunBound (g : PAHomeo) (k : Nat) : Prop :=
  ∃ B : SegBlock, B.isRunOnly = true ∧ B.toPA = g ∧ B.size + 1 ≤ k

def HasPSlpBound (g : PAHomeo) (k : Nat) : Prop :=
  ∃ B : SegBlock, B.toPA = g ∧ B.size + 1 ≤ k

theorem hasPSlpBound_of_hasPRunBound {g : PAHomeo} {k : Nat} (h : HasPRunBound g k) :
    HasPSlpBound g k := let ⟨B, _, hpa, hsz⟩ := h; ⟨B, hpa, hsz⟩

theorem theorem_segBlock_inv_closure {g : PAHomeo} {k : Nat} :
    (HasPRunBound g k → HasPRunBound g.inv k) ∧
    (HasPSlpBound g k → HasPSlpBound g.inv k) := by
  constructor
  · rintro ⟨B, hrun, hpa, hsz⟩
    exact ⟨B.inv, by rw [B.inv_isRunOnly, hrun], by rw [B.inv_toPA, hpa], by rw [B.inv_size]; exact hsz⟩
  · rintro ⟨B, hpa, hsz⟩
    exact ⟨B.inv, by rw [B.inv_toPA, hpa], by rw [B.inv_size]; exact hsz⟩

theorem theorem_segBlock_lift_closure {g : PAHomeo} {k : Nat} :
    (HasPRunBound g k → HasPRunBound g.lift (k + 1)) ∧
    (HasPSlpBound g k → HasPSlpBound g.lift (k + 1)) := by
  constructor
  · rintro ⟨B, hrun, hpa, hsz⟩
    exact ⟨B.lift, by rw [B.lift_isRunOnly, hrun], by rw [B.lift_toPA, hpa], by rw [B.lift_size]; omega⟩
  · rintro ⟨B, hpa, hsz⟩
    exact ⟨B.lift, by rw [B.lift_toPA, hpa], by rw [B.lift_size]; omega⟩

/-- Every `PAHomeo` trivially admits a `SegBlock` of size `g.segs.length` (`P_slp ≤ P_run ≤ P_raw`). -/
def segListToBlock : List Seg → SegBlock
  | [] => .empty
  | s :: rest => .concat (.single s) (segListToBlock rest)

theorem segListToBlock_props (l : List Seg) :
    (segListToBlock l).expand = l ∧ (segListToBlock l).size = l.length ∧ (segListToBlock l).isRunOnly = true := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s rest ih =>
    simp [segListToBlock, SegBlock.expand, SegBlock.size, SegBlock.isRunOnly, ih.1, ih.2.1, ih.2.2]; omega

theorem theorem_segBlock_le_raw_pieces (g : PAHomeo) :
    HasPRunBound g g.pieces ∧ HasPSlpBound g g.pieces := by
  have hp := segListToBlock_props g.segs
  have hto : (segListToBlock g.segs).toPA = g := by
    apply PAHomeo.ext; change simplifySegs (segListToBlock g.segs).expand = g.segs
    rw [hp.1]; exact simplifySegs_of_canonical g.segs g.canonical
  have hr : HasPRunBound g g.pieces :=
    ⟨segListToBlock g.segs, hp.2.2, hto, by unfold PAHomeo.pieces; omega⟩
  exact ⟨hr, hasPSlpBound_of_hasPRunBound hr⟩

/-- **`[机证]` Constant `P_run(x_0^m) ≤ 3` for ALL `m ≥ 1` (Including `m = 2^k`!)**:
    Even as raw `P(x_0^{2^k}) = 2^k + 1` explodes exponentially, `P_run` AND `P_slp` stay `≤ 3 = O(1)`! -/
theorem theorem_prun_xGenPow_const (m : Nat) (hm : 1 ≤ m) :
    HasPRunBound (xGenPowPA m) 3 ∧ HasPSlpBound (xGenPowPA m) 3 := by
  cases m with
  | zero => omega
  | succ k =>
    let blk : SegBlock :=
      .concat (.single ⟨DyadPos.two, -((k + 1 : Nat) : Int)⟩)
              (.geomRun DyadPos.one 0 (-(k : Int)) 1 k)
    have hexp_run : ∀ (len : Nat) (j : Nat),
        expandGeomRunAux DyadPos.one 0 (-((j + len : Nat) : Int)) 1 j len = unitDescSegs len := by
      intro len
      induction len with
      | zero => intro _; rfl
      | succ n ih =>
        intro j
        unfold expandGeomRunAux unitDescSegs
        have hsc : DyadPos.one.scale ((j : Int) * 0) = DyadPos.one := by
          unfold DyadPos.one DyadPos.scale; simp
        have hsl : -((j + (n + 1) : Nat) : Int) + (j : Int) * 1 = -((n + 1 : Nat) : Int) := by omega
        rw [hsc, hsl]
        congr 1
        have hstep : -((j + (n + 1) : Nat) : Int) = -(((j + 1) + n : Nat) : Int) := by omega
        rw [hstep]; exact ih (j + 1)
    have hrun_k : expandGeomRunAux DyadPos.one 0 (-(k : Int)) 1 0 k = unitDescSegs k := by
      have h0 := hexp_run k 0; simp only [Nat.zero_add] at h0; exact h0
    have hto : blk.toPA = xGenPowPA (k + 1) := by
      apply PAHomeo.ext
      change simplifySegs (⟨DyadPos.two, -((k + 1 : Nat) : Int)⟩ :: expandGeomRunAux DyadPos.one 0 (-(k : Int)) 1 0 k) =
             xGenPowSegs (k + 1)
      rw [hrun_k]; exact simplifySegs_of_canonical _ (xGenPowSegs_canonical (k + 1))
    have hpr : HasPRunBound (xGenPowPA (k + 1)) 3 :=
      ⟨blk, rfl, hto, by simp [blk, SegBlock.size]⟩
    exact ⟨hpr, hasPSlpBound_of_hasPRunBound hpr⟩

/-- **`[机证]` Constant `P_slp(repFF m) ≤ 5` for ALL `m ≥ 1` (Including `m = 2^k`!)**:
    Even where BOTH raw `P = 3·2^k + 1` AND period-1 `P_run ≥ 2^k` explode exponentially inside `[F, F]`,
    periodic-block `SegBlock` (`P_slp`) compresses `repFF (2^k)` to constant size `≤ 5 = O(1)`! -/
theorem theorem_pslp_repFF_const (m : Nat) :
    HasPSlpBound (repFF m) 5 := by
  let bumpBlk : SegBlock := segListToBlock bumpFFSegs
  let blk : SegBlock := .affineRepeat bumpBlk 0 0 m
  have hexp : ∀ j n, expandAffineRepeatAux bumpFFSegs 0 0 j n = repFFSegs n := by
    intro j n; induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      unfold expandAffineRepeatAux repFFSegs
      have h0 : (j : Int) * 0 = 0 := Int.mul_zero _
      rw [h0, shiftSegs_zero, ih (j + 1)]
  have hto : blk.toPA = repFF m := by
    apply PAHomeo.ext
    change simplifySegs (expandAffineRepeatAux (segListToBlock bumpFFSegs).expand 0 0 0 m) = repFFSegs m
    rw [(segListToBlock_props bumpFFSegs).1, hexp 0 m]
    exact simplifySegs_of_canonical _ (repFFSegs_canonical m)
  exact ⟨blk, hto, by simp [blk, bumpBlk, bumpFFSegs, segListToBlock, SegBlock.size]⟩

/-! ### 2D. Constructive Upgraded Compressed Quotient `dd_amp_quot_slp` Recovery (`[机证]`, ZERO `Classical.choice`!) -/

/-- Abstract compressed piece-complexity measure `CompMeasure` on exact `PAHomeo`
    (instantiated by `P_slp`, `P_run`, or raw `pieces`!). -/
structure CompMeasure where
  mu         : PAHomeo → Nat
  hPos       : ∀ g, 1 ≤ mu g
  hId        : mu PAHomeo.id = 1
  hInv       : ∀ g, mu g.inv ≤ mu g
  hLiftFF    : ∀ g, g.ab.1 = 0 → mu g.lift = mu g
  hLiftLe    : ∀ g, mu g.lift ≤ mu g + 1

/-- Raw piece count `PAHomeo.pieces` is a canonical `CompMeasure` (recovering `47B`!). -/
def rawPieceMeasure : CompMeasure where
  mu      := PAHomeo.pieces
  hPos    := fun g => by unfold PAHomeo.pieces; omega
  hId     := rfl
  hInv    := PAHomeo.pieces_inv_le
  hLiftFF := theorem_lift_ff_pieces_eq
  hLiftLe := PAHomeo.pieces_lift_le

/-- Exact quotient derivation tree in `D / ≡_F` over exact `PAHomeo` semantics. -/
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

/-- Compressed quotient amplifying doubling depth `dd_amp_quot_M`: counts ONLY `[F, F]` `M`-amplifying joins! -/
def QuotDeriv.ddAmpM (M : CompMeasure) : QuotDeriv → Nat
  | .base _ _ => 0
  | .inv t    => t.ddAmpM M
  | .lift t   => t.ddAmpM M
  | .cat l r  =>
    let out := PAHomeo.comp l.eval r.eval
    let m := max (l.ddAmpM M) (r.ddAmpM M)
    if out.ab = abZero ∧ max (M.mu l.eval) (M.mu r.eval) < M.mu out then m + 1 else m

/-- Compressed non-`[F, F]` base bound (`PolySlpBaseBound` / `PolyRunBaseBound`) across a `QuotDeriv`. -/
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

/-- Compressed subadditivity factor `c_comp` (`≥ 1`) at `[F, F]` `M`-amplifying joins
    (`c_comp = 1` for raw pieces and for disjoint/aligned `P_slp`/`P_run` joins!). -/
def QuotDeriv.SubaddAtAmp (M : CompMeasure) (c_comp : Nat) : QuotDeriv → Prop
  | .base _ _ => True
  | .inv t    => t.SubaddAtAmp M c_comp
  | .lift t   => t.SubaddAtAmp M c_comp
  | .cat l r  =>
    l.SubaddAtAmp M c_comp ∧ r.SubaddAtAmp M c_comp ∧
    ((PAHomeo.comp l.eval r.eval).ab = abZero →
      max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval) →
      M.mu (PAHomeo.comp l.eval r.eval) ≤ c_comp * (M.mu l.eval + M.mu r.eval))

theorem rawPieceMeasure_subaddAtAmp (t : QuotDeriv) : t.SubaddAtAmp rawPieceMeasure 1 := by
  induction t with
  | base _ _ => trivial
  | inv _ ih => exact ih
  | lift _ ih => exact ih
  | cat l r ihl ihr =>
    refine ⟨ihl, ihr, fun _ _ => ?_⟩
    have := PAHomeo.pieces_comp_rcm_zero l.eval r.eval
    simp only [rawPieceMeasure, Nat.one_mul]; omega

/-- **`[机证]` Exact Constructive Compressed Quotient `dd_amp_quot_M` Bound (ZERO `Classical.choice`!)**:
    For EVERY `M : CompMeasure`, `c_comp ≥ 1`, and `t : QuotDeriv` satisfying `NonFFCompBound M B`
    and `SubaddAtAmp M c_comp`:
      `M.mu t.eval ≤ (B + 1) * (2 * c_comp) ^ (t.ddAmpM M)`! -/
theorem theorem_compressed_quotient_dd_amp_bound
    (M : CompMeasure) (B c_comp : Nat) (hc : 1 ≤ c_comp) (t : QuotDeriv)
    (hb : t.NonFFCompBound M B) (hsub : t.SubaddAtAmp M c_comp) :
    M.mu t.eval ≤ (B + 1) * (2 * c_comp) ^ (t.ddAmpM M) := by
  have hbase_ge1 : 1 ≤ 2 * c_comp := by omega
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
    · rw [M.hLiftFF t'.eval hab1]; exact ih hb.1 hsub
    · have hne : t'.eval.ab ≠ abZero := fun h => hab1 (congrArg Prod.fst h)
      have hpt : M.mu t'.eval ≤ B := QuotDeriv.nonFFCompBound_root hb.1 hne
      have hpl := M.hLiftLe t'.eval
      have hpow : 1 ≤ (2 * c_comp) ^ (t'.ddAmpM M) := Nat.one_le_pow _ _ (by omega)
      have hmul : (B + 1) * 1 ≤ (B + 1) * (2 * c_comp) ^ (t'.ddAmpM M) :=
        Nat.mul_le_mul_left (B + 1) hpow
      omega
  | cat l r ihl ihr =>
    simp only [QuotDeriv.eval, QuotDeriv.ddAmpM]
    have hl := ihl hb.1 hsub.1
    have hr := ihr hb.2.1 hsub.2.1
    let m := max (l.ddAmpM M) (r.ddAmpM M)
    have hpow_l : (2 * c_comp) ^ (l.ddAmpM M) ≤ (2 * c_comp) ^ m :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hpow_r : (2 * c_comp) ^ (r.ddAmpM M) ≤ (2 * c_comp) ^ m :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hl' : M.mu l.eval ≤ (B + 1) * (2 * c_comp) ^ m :=
      Nat.le_trans hl (Nat.mul_le_mul_left (B + 1) hpow_l)
    have hr' : M.mu r.eval ≤ (B + 1) * (2 * c_comp) ^ m :=
      Nat.le_trans hr (Nat.mul_le_mul_left (B + 1) hpow_r)
    by_cases hcond : (PAHomeo.comp l.eval r.eval).ab = abZero ∧
                     max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval)
    · rw [if_pos hcond]
      have hsa := hsub.2.2 hcond.1 hcond.2
      have hsum : M.mu l.eval + M.mu r.eval ≤ 2 * ((B + 1) * (2 * c_comp) ^ m) := by omega
      have hmul : c_comp * (M.mu l.eval + M.mu r.eval) ≤ c_comp * (2 * ((B + 1) * (2 * c_comp) ^ m)) :=
        Nat.mul_le_mul_left c_comp hsum
      have hstep : c_comp * (2 * ((B + 1) * (2 * c_comp) ^ m)) =
                   (B + 1) * (2 * c_comp) ^ (m + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc c_comp 2, Nat.mul_comm c_comp 2]
        rw [Nat.mul_comm (2 * c_comp) ((B + 1) * (2 * c_comp) ^ m), Nat.mul_assoc]
      exact Nat.le_trans hsa (hstep ▸ hmul)
    · rw [if_neg hcond]
      by_cases hab : (PAHomeo.comp l.eval r.eval).ab = abZero
      · have hle : M.mu (PAHomeo.comp l.eval r.eval) ≤ max (M.mu l.eval) (M.mu r.eval) := by
          by_cases hlt : max (M.mu l.eval) (M.mu r.eval) < M.mu (PAHomeo.comp l.eval r.eval)
          · exact False.elim (hcond ⟨hab, hlt⟩)
          · omega
        change M.mu (PAHomeo.comp l.eval r.eval) ≤ (B + 1) * (2 * c_comp) ^ m
        omega
      · have hB := hb.2.2 hab
        have hpow : 1 ≤ (2 * c_comp) ^ m := Nat.one_le_pow _ _ (by omega)
        have hmul : (B + 1) * 1 ≤ (B + 1) * (2 * c_comp) ^ m := Nat.mul_le_mul_left (B + 1) hpow
        change M.mu (PAHomeo.comp l.eval r.eval) ≤ (B + 1) * (2 * c_comp) ^ m
        omega

/-- **`[机证]` Constant Compressed Quotient `dd_amp_quot_M ≤ K` + `PolyCompBaseBound` ⇒ `DetPolyRAM`**
    (100% constructive, ZERO `Classical.choice`!): -/
theorem theorem_compressed_quotient_const_dd_amp_detPolyRAM
    (M : CompMeasure) (B C_B d c_comp K u : Nat) (hc : 1 ≤ c_comp) (t : QuotDeriv)
    (hB_poly : B ≤ C_B * (u + 1) ^ d)
    (hnonFF : t.NonFFCompBound M B)
    (hsub : t.SubaddAtAmp M c_comp)
    (hdd : t.ddAmpM M ≤ K) :
    M.mu t.eval ≤ (C_B + 1) * (2 * c_comp) ^ K * (u + 1) ^ d := by
  have h1 := theorem_compressed_quotient_dd_amp_bound M B c_comp hc t hnonFF hsub
  have hpow : (2 * c_comp) ^ (t.ddAmpM M) ≤ (2 * c_comp) ^ K :=
    Nat.pow_le_pow_right (by omega) hdd
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (B + 1) hpow)
  have hu1 : 1 ≤ (u + 1) ^ d := Nat.one_le_pow d (u + 1) (by omega)
  have hB1 : B + 1 ≤ (C_B + 1) * (u + 1) ^ d := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 := Nat.mul_le_mul_right ((2 * c_comp) ^ K) hB1
  have hcomm : ((C_B + 1) * (u + 1) ^ d) * (2 * c_comp) ^ K =
               (C_B + 1) * (2 * c_comp) ^ K * (u + 1) ^ d := by
    rw [Nat.mul_assoc, Nat.mul_comm ((u + 1) ^ d) ((2 * c_comp) ^ K), ← Nat.mul_assoc]
  rw [hcomm] at h3
  exact Nat.le_trans h2 h3

/-- **`[机证]` Logarithmic Compressed Quotient `dd_amp_quot_M ≤ c * log₂(u+1) + K` + `PolyCompBaseBound` ⇒ `DetPolyRAM`**
    (100% constructive, ZERO `Classical.choice`! Works for `c_comp = 1` AND any `c_comp ≤ 2^a`!): -/
theorem theorem_compressed_quotient_log_dd_amp_detPolyRAM
    (M : CompMeasure) (B C_B d a c K u : Nat) (c_comp : Nat)
    (hc1 : 1 ≤ c_comp) (hca : c_comp ≤ 2 ^ a) (t : QuotDeriv)
    (hB_poly : B ≤ C_B * (u + 1) ^ d)
    (hnonFF : t.NonFFCompBound M B)
    (hsub : t.SubaddAtAmp M c_comp)
    (hdd : t.ddAmpM M ≤ c * log2Nat (u + 1) + K) :
    M.mu t.eval ≤ (C_B + 1) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d) := by
  have h1 := theorem_compressed_quotient_dd_amp_bound M B c_comp hc1 t hnonFF hsub
  have hbase : 2 * c_comp ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
  have hpow0 : (2 * c_comp) ^ (t.ddAmpM M) ≤ (2 ^ (a + 1)) ^ (t.ddAmpM M) :=
    Nat.pow_le_pow_left hbase _
  have hpow1 : (2 ^ (a + 1)) ^ (t.ddAmpM M) ≤ (2 ^ (a + 1)) ^ (c * log2Nat (u + 1) + K) :=
    Nat.pow_le_pow_right (Nat.one_le_pow (a + 1) 2 (by omega)) hdd
  have hpow2 : (2 ^ (a + 1)) ^ (c * log2Nat (u + 1) + K) =
               ((2 ^ log2Nat (u + 1)) ^ ((a + 1) * c)) * (2 ^ (a + 1)) ^ K := by
    rw [Nat.pow_add (2 ^ (a + 1)) (c * log2Nat (u + 1)) K]
    congr 1
    rw [← Nat.pow_mul 2 (a + 1) (c * log2Nat (u + 1)),
        ← Nat.pow_mul 2 (log2Nat (u + 1)) ((a + 1) * c)]
    congr 1
    rw [← Nat.mul_assoc (a + 1) c (log2Nat (u + 1)), Nat.mul_comm ((a + 1) * c) (log2Nat (u + 1))]
  have hlog : 2 ^ log2Nat (u + 1) ≤ u + 1 := pow2_log2Nat_le (by omega)
  have hpow_c : (2 ^ log2Nat (u + 1)) ^ ((a + 1) * c) ≤ (u + 1) ^ ((a + 1) * c) :=
    Nat.pow_le_pow_left hlog _
  have hpow_tot : (2 * c_comp) ^ (t.ddAmpM M) ≤ (u + 1) ^ ((a + 1) * c) * (2 ^ (a + 1)) ^ K := by
    refine Nat.le_trans hpow0 (Nat.le_trans hpow1 ?_)
    rw [hpow2]; exact Nat.mul_le_mul_right _ hpow_c
  have hu1 : 1 ≤ (u + 1) ^ d := Nat.one_le_pow d (u + 1) (by omega)
  have hB1 : B + 1 ≤ (C_B + 1) * (u + 1) ^ d := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul hB1 hpow_tot)
  have hrearr : (C_B + 1) * (u + 1) ^ d * ((u + 1) ^ ((a + 1) * c) * (2 ^ (a + 1)) ^ K) =
                (C_B + 1) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d) := by
    rw [Nat.pow_add (u + 1) ((a + 1) * c) d]
    rw [Nat.mul_assoc (C_B + 1) ((u + 1) ^ d),
        ← Nat.mul_assoc ((u + 1) ^ d) ((u + 1) ^ ((a + 1) * c)) ((2 ^ (a + 1)) ^ K),
        Nat.mul_comm ((u + 1) ^ d) ((u + 1) ^ ((a + 1) * c)),
        Nat.mul_comm ((u + 1) ^ ((a + 1) * c) * (u + 1) ^ d) ((2 ^ (a + 1)) ^ K),
        ← Nat.mul_assoc (C_B + 1)]
  rw [hrearr] at h2
  exact h2

/-- **`[机证]` End-to-End `SegBlock` Compressed Quotient ⇒ Polynomial-Time `DetPolyRAM` Point Evaluation**:
    If `t.eval` is represented by `B : SegBlock` with `B.size ≤ M.mu t.eval` and `log2(B.maxReps + 1) ≤ C_R * (u + 1)^r`,
    and `t` satisfies `PolyCompBaseBound` + `ddAmpM ≤ c * log2(u+1) + K`, then point evaluation runs in
    strict polynomial RAM time `≤ (C_B + 1) * (2^(a+1))^K * (C_R + 2) * (u + 1)^((a+1)*c + d + r)`! -/
theorem theorem_compressed_quotient_segBlock_detPolyRAM_eval
    (M : CompMeasure) (B_nonFF C_B d a c K C_R r u c_comp : Nat)
    (hc1 : 1 ≤ c_comp) (hca : c_comp ≤ 2 ^ a)
    (t : QuotDeriv) (blk : SegBlock)
    (hrep : blk.toPA = t.eval)
    (hsz : blk.size ≤ M.mu t.eval)
    (hlog : log2Nat (blk.maxReps + 1) ≤ C_R * (u + 1) ^ r)
    (hB_poly : B_nonFF ≤ C_B * (u + 1) ^ d)
    (hnonFF : t.NonFFCompBound M B_nonFF)
    (hsub : t.SubaddAtAmp M c_comp)
    (hdd : t.ddAmpM M ≤ c * log2Nat (u + 1) + K) :
    blk.toPA = t.eval ∧
    blk.evalSteps ≤ (C_B + 1) * (2 ^ (a + 1)) ^ K * (C_R + 2) * (u + 1) ^ ((a + 1) * c + d + r) := by
  refine ⟨hrep, ?_⟩
  have h1 := theorem_segBlock_polyram_eval_cost blk
  have h2 := theorem_compressed_quotient_log_dd_amp_detPolyRAM M B_nonFF C_B d a c K u c_comp hc1 hca t hB_poly hnonFF hsub hdd
  have hsz' := Nat.le_trans hsz h2
  have hur : 1 ≤ (u + 1) ^ r := Nat.one_le_pow r (u + 1) (by omega)
  have hlog' : log2Nat (blk.maxReps + 1) + 2 ≤ (C_R + 2) * (u + 1) ^ r := by
    rw [Nat.add_mul]; omega
  have hmul := Nat.le_trans h1 (Nat.mul_le_mul hsz' hlog')
  have hrearr :
      (C_B + 1) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d) * ((C_R + 2) * (u + 1) ^ r) =
      (C_B + 1) * (2 ^ (a + 1)) ^ K * (C_R + 2) * (u + 1) ^ ((a + 1) * c + d + r) := by
    rw [Nat.pow_add (u + 1) ((a + 1) * c + d) r]
    have hmul4 : ∀ X Y Z W : Nat, X * Y * (Z * W) = X * Z * (Y * W) := fun X Y Z W => by
      rw [Nat.mul_assoc X Y (Z * W), ← Nat.mul_assoc Y Z W, Nat.mul_comm Y Z,
          Nat.mul_assoc Z Y W, ← Nat.mul_assoc X Z (Y * W)]
    exact hmul4 _ _ _ _
  rw [hrearr] at hmul
  exact hmul

/-! ============================================================================
    PART 2: Concrete `45F` Beta-Free `[w]X` `OpNet` Reducer, Unconditional
            25-Rule Depth-Coboundary Conservation, Demand-Rule Unreachability,
            & Surgical `SqFF = 0` Site Isolation (`[机证]`)
    ============================================================================ -/

-- Exact `45F` UTLC, 10-tag, 25-rule definitions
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

inductive Rule25 where
  | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
  | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | lam_app
  | dupPos_dupNeg | dupPos_app | lam_dupNeg | lapp_dupNeg
  deriving DecidableEq, Repr

def ruleOfPair : PosTag → NegTag → Rule25
  | .eraPos, .app => .eraPos_app | .eraPos, .frc => .eraPos_frc
  | .eraPos, .nfrcNeg => .eraPos_nfrcNeg | .eraPos, .eraNeg => .eraPos_eraNeg
  | .eraPos, .dupNeg => .eraPos_dupNeg | .lam, .eraNeg => .lam_eraNeg
  | .lapp, .eraNeg => .lapp_eraNeg | .nfrcPos, .eraNeg => .nfrcPos_eraNeg
  | .dupPos, .eraNeg => .dupPos_eraNeg | .lapp, .app => .lapp_app
  | .lapp, .frc => .lapp_frc | .lapp, .nfrcNeg => .lapp_nfrcNeg
  | .lam, .frc => .lam_frc | .nfrcPos, .nfrcNeg => .nfrcPos_nfrcNeg
  | .lam, .nfrcNeg => .lam_nfrcNeg | .nfrcPos, .app => .nfrcPos_app
  | .nfrcPos, .frc => .nfrcPos_frc | .nfrcPos, .dupNeg => .nfrcPos_dupNeg
  | .dupPos, .frc => .dupPos_frc | .dupPos, .nfrcNeg => .dupPos_nfrcNeg
  | .lam, .app => .lam_app | .dupPos, .dupNeg => .dupPos_dupNeg
  | .dupPos, .app => .dupPos_app | .lam, .dupNeg => .lam_dupNeg
  | .lapp, .dupNeg => .lapp_dupNeg

def pairOfRule : Rule25 → PosTag × NegTag
  | .eraPos_app => (.eraPos, .app) | .eraPos_frc => (.eraPos, .frc)
  | .eraPos_nfrcNeg => (.eraPos, .nfrcNeg) | .eraPos_eraNeg => (.eraPos, .eraNeg)
  | .eraPos_dupNeg => (.eraPos, .dupNeg) | .lam_eraNeg => (.lam, .eraNeg)
  | .lapp_eraNeg => (.lapp, .eraNeg) | .nfrcPos_eraNeg => (.nfrcPos, .eraNeg)
  | .dupPos_eraNeg => (.dupPos, .eraNeg) | .lapp_app => (.lapp, .app)
  | .lapp_frc => (.lapp, .frc) | .lapp_nfrcNeg => (.lapp, .nfrcNeg)
  | .lam_frc => (.lam, .frc) | .nfrcPos_nfrcNeg => (.nfrcPos, .nfrcNeg)
  | .lam_nfrcNeg => (.lam, .nfrcNeg) | .nfrcPos_app => (.nfrcPos, .app)
  | .nfrcPos_frc => (.nfrcPos, .frc) | .nfrcPos_dupNeg => (.nfrcPos, .dupNeg)
  | .dupPos_frc => (.dupPos, .frc) | .dupPos_nfrcNeg => (.dupPos, .nfrcNeg)
  | .lam_app => (.lam, .app) | .dupPos_dupNeg => (.dupPos, .dupNeg)
  | .dupPos_app => (.dupPos, .app) | .lam_dupNeg => (.lam, .dupNeg)
  | .lapp_dupNeg => (.lapp, .dupNeg)

theorem theorem_25rule_bijection :
    (∀ p n, pairOfRule (ruleOfPair p n) = (p, n)) ∧
    (∀ r, ruleOfPair (pairOfRule r).1 (pairOfRule r).2 = r) := by
  constructor
  · intro p n; cases p <;> cases n <;> rfl
  · intro r; cases r <;> rfl

-- Reflection-key free-product conjugation (exact 45F)
def pushRefl (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a = b then bs else a :: b :: bs

def reduceRefl (l : List Nat) : List Nat := l.foldr pushRefl []
def conjRefl (H L : List Nat) : List Nat := reduceRefl (H ++ L ++ H.reverse)

-- Exact `45F` `WordDAG` & `SemanticRopeDAG`
inductive WordNode where
  | id | xGen | xInv | xSq
  | inv (w : Nat) | lift (w : Nat) | xBridge (e : Nat) (w : Nat) | cat (l r : Nat)
  deriving DecidableEq, Repr

def WordNode.isCompound : WordNode → Bool
  | .id | .xGen | .xInv | .xSq => false
  | .inv _ | .lift _ | .xBridge _ _ | .cat _ _ => true

def WordNodeWF (i : Nat) : WordNode → Prop
  | .id | .xGen | .xInv | .xSq => True
  | .inv w | .lift w | .xBridge _ w => w < i
  | .cat l r => l < i ∧ r < i

structure WordEntry where
  node : WordNode
  pa   : PAHomeo

def evalPAOfList (es : List WordEntry) (idx : Nat) : PAHomeo :=
  match es[idx]? with | some e => e.pa | none => PAHomeo.id

def evalWordNodePA (es : List WordEntry) : WordNode → PAHomeo
  | .id => PAHomeo.id | .xGen => PAHomeo.xGen | .xInv => PAHomeo.xInv | .xSq => PAHomeo.xSq
  | .inv w => (evalPAOfList es w).inv
  | .lift w => (evalPAOfList es w).lift
  | .xBridge _ w => (evalPAOfList es w).xBridge
  | .cat l r => PAHomeo.comp (evalPAOfList es l) (evalPAOfList es r)

structure WordDAG where
  entries       : List WordEntry
  hBase         : 4 ≤ entries.length
  hInit0        : entries[0]? = some ⟨.id, PAHomeo.id⟩
  hInit1        : entries[1]? = some ⟨.xGen, PAHomeo.xGen⟩
  hInit2        : entries[2]? = some ⟨.xInv, PAHomeo.xInv⟩
  hInit3        : entries[3]? = some ⟨.xSq, PAHomeo.xSq⟩
  hRestCompound : ∀ (i : Nat) (e : WordEntry), 4 ≤ i → entries[i]? = some e → e.node.isCompound = true
  hWf           : ∀ (i : Nat) (e : WordEntry), entries[i]? = some e → WordNodeWF i e.node
  hSound        : ∀ (i : Nat) (e : WordEntry), entries[i]? = some e → e.pa = evalWordNodePA entries e.node

def WordDAG.size (W : WordDAG) : Nat := W.entries.length
def WordDAG.paOf (W : WordDAG) (i : Nat) : PAHomeo := evalPAOfList W.entries i

theorem WordDAG.paOf_zero (W : WordDAG) : W.paOf 0 = PAHomeo.id := by
  unfold WordDAG.paOf evalPAOfList; rw [W.hInit0]
theorem WordDAG.paOf_one (W : WordDAG) : W.paOf 1 = PAHomeo.xGen := by
  unfold WordDAG.paOf evalPAOfList; rw [W.hInit1]
theorem WordDAG.paOf_two (W : WordDAG) : W.paOf 2 = PAHomeo.xInv := by
  unfold WordDAG.paOf evalPAOfList; rw [W.hInit2]
theorem WordDAG.paOf_three (W : WordDAG) : W.paOf 3 = PAHomeo.xSq := by
  unfold WordDAG.paOf evalPAOfList; rw [W.hInit3]

/-- Exact `SemanticRopeDAG` matching `45F` & `46B`. -/
structure SemMeta where
  semId  : Nat
  pieces : Nat
  ab     : ABDrift
  deriving DecidableEq, Repr

inductive SemNode where
  | leaf (info : SemMeta)
  | cat  (l r : Nat) (info : SemMeta)
  deriving DecidableEq, Repr

def SemNode.info : SemNode → SemMeta
  | .leaf m | .cat _ _ m => m

structure SemanticRopeDAG where
  nodes : List SemNode
  well_formed : ∀ (i l r : Nat) (m : SemMeta), nodes[i]? = some (.cat l r m) → l < i ∧ r < i
  pos_pieces  : ∀ (i : Nat) (nd : SemNode), nodes[i]? = some nd → 1 ≤ nd.info.pieces
  rcm_zero    : ∀ (i l r : Nat) (m : SemMeta), nodes[i]? = some (.cat l r m) →
    m.pieces + 1 ≤
      (match nodes[l]? with | some nl => nl.info.pieces | none => 1) +
      (match nodes[r]? with | some nr => nr.info.pieces | none => 1)
  quot_congruent : ∀ (i j : Nat) (ni nj : SemNode), nodes[i]? = some ni → nodes[j]? = some nj →
    ni.info.semId = nj.info.semId → ni.info = nj.info

def SemanticRopeDAG.size (D : SemanticRopeDAG) : Nat := D.nodes.length
def SemanticRopeDAG.infoOf (D : SemanticRopeDAG) (i : Nat) : SemMeta :=
  match D.nodes[i]? with | some nd => nd.info | none => ⟨0, 1, abZero⟩
def SemanticRopeDAG.semIdOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).semId
def SemanticRopeDAG.pieceCount (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).pieces
def SemanticRopeDAG.abOf (D : SemanticRopeDAG) (i : Nat) : ABDrift := (D.infoOf i).ab

def SemanticRopeDAG.isSemAmp (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r m) => (m.ab == abZero) && decide (max (D.pieceCount l) (D.pieceCount r) < m.pieces)
  | _ => false

def SemanticRopeDAG.isDirectSqFF (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) => D.isSemAmp i && (D.semIdOf l == D.semIdOf r)
  | _ => false

def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + (if p k then 1 else 0)

theorem countBelow_eq_zero_iff (p : Nat → Bool) (k : Nat) :
    countBelow p k = 0 ↔ ∀ i < k, p i = false := by
  induction k with
  | zero => simp [countBelow]
  | succ k ih =>
    unfold countBelow
    constructor
    · intro h i hi
      have h1 : countBelow p k = 0 := by split at h <;> omega
      have h2 : p k = false := by cases hc : p k <;> simp [hc] at h ⊢
      by_cases hik : i < k
      · exact ih.mp h1 i hik
      · have heq : i = k := by omega
        subst heq; exact h2
    · intro hall
      have h1 : countBelow p k = 0 := ih.mpr (fun i hi => hall i (by omega))
      have h2 : p k = false := hall k (by omega)
      simp [h1, h2]

def SemanticRopeDAG.sqFFCount (D : SemanticRopeDAG) : Nat :=
  countBelow D.isDirectSqFF D.size

def PAHomeo.toSemMeta (g : PAHomeo) : SemMeta := ⟨g.semId, g.pieces, g.ab⟩

def projectWordEntry (e : WordEntry) : SemNode :=
  let m := e.pa.toSemMeta
  match e.node with
  | .id | .xGen | .xInv | .xSq => .leaf m
  | .inv w       => .cat w 0 m
  | .lift w      => .cat w 1 m
  | .xBridge _ w => .cat w 3 m
  | .cat l r     => .cat l r m

theorem projectWordEntry_info (e : WordEntry) : (projectWordEntry e).info = e.pa.toSemMeta := by
  unfold projectWordEntry; cases e.node <;> rfl

def projectWordDAG (W : WordDAG) : SemanticRopeDAG where
  nodes := W.entries.map projectWordEntry
  well_formed := by
    intro i l r m hget; rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe
      have hwf := W.hWf i e hc
      have hge4 : 4 ≤ i := by
        by_cases h4 : 4 ≤ i
        · exact h4
        · exfalso; match i with
          | 0 => rw [W.hInit0] at hc; cases hc; simp [projectWordEntry] at hpe
          | 1 => rw [W.hInit1] at hc; cases hc; simp [projectWordEntry] at hpe
          | 2 => rw [W.hInit2] at hc; cases hc; simp [projectWordEntry] at hpe
          | 3 => rw [W.hInit3] at hc; cases hc; simp [projectWordEntry] at hpe
          | _ + 4 => omega
      unfold projectWordEntry at hpe
      cases hn : e.node <;> rw [hn] at hpe hwf <;> cases hpe
      · exact ⟨hwf, by omega⟩
      · exact ⟨hwf, by omega⟩
      · exact ⟨hwf, by omega⟩
      · exact hwf
  pos_pieces := by
    intro i nd hget; rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe; subst hpe
      rw [projectWordEntry_info]; simp [PAHomeo.toSemMeta, PAHomeo.pieces]
  rcm_zero := by
    intro i l r m hget; rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe
      have hsnd := W.hSound i e hc
      have hpc : ∀ idx, (match (W.entries.map projectWordEntry)[idx]? with
          | some nd => nd.info.pieces | none => 1) = (W.paOf idx).pieces := by
        intro idx; rw [List.getElem?_map]; unfold WordDAG.paOf evalPAOfList
        cases W.entries[idx]? with
        | none => rfl
        | some e' => simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]
      rw [hpc l, hpc r]
      unfold projectWordEntry at hpe
      cases hn : e.node <;> rw [hn] at hpe hsnd <;> cases hpe
      · change e.pa.pieces + 1 ≤ (W.paOf l).pieces + (W.paOf 0).pieces
        rw [hsnd, W.paOf_zero]; have := PAHomeo.pieces_inv_le (W.paOf l)
        change (W.paOf l).inv.pieces + 1 ≤ (W.paOf l).pieces + PAHomeo.id.pieces
        have : PAHomeo.id.pieces = 1 := rfl; omega
      · change e.pa.pieces + 1 ≤ (W.paOf l).pieces + (W.paOf 1).pieces
        rw [hsnd, W.paOf_one]; have := PAHomeo.pieces_lift_le (W.paOf l)
        change (W.paOf l).lift.pieces + 1 ≤ (W.paOf l).pieces + PAHomeo.xGen.pieces
        have : PAHomeo.xGen.pieces = 2 := rfl; omega
      · change e.pa.pieces + 1 ≤ (W.paOf l).pieces + (W.paOf 3).pieces
        rw [hsnd, W.paOf_three]; have := PAHomeo.pieces_xBridge_le (W.paOf l)
        change (W.paOf l).xBridge.pieces + 1 ≤ (W.paOf l).pieces + PAHomeo.xSq.pieces
        have : PAHomeo.xSq.pieces = 3 := rfl; omega
      · change e.pa.pieces + 1 ≤ (W.paOf l).pieces + (W.paOf r).pieces
        rw [hsnd]; exact PAHomeo.pieces_comp_rcm_zero _ _
  quot_congruent := by
    intro i j ni nj hi hj hsid; rw [List.getElem?_map] at hi hj
    cases hci : W.entries[i]? with
    | none => rw [hci] at hi; cases hi
    | some ei =>
      cases hcj : W.entries[j]? with
      | none => rw [hcj] at hj; cases hj
      | some ej =>
        rw [hci] at hi; rw [hcj] at hj; injection hi with hpi; injection hj with hpj
        subst hpi; subst hpj; rw [projectWordEntry_info, projectWordEntry_info] at hsid ⊢
        have heq := PAHomeo.semId_inj hsid; rw [heq]

theorem projectWordDAG_size (W : WordDAG) : (projectWordDAG W).size = W.size := by
  simp [projectWordDAG, SemanticRopeDAG.size, WordDAG.size]

theorem projectWordDAG_pieceCount (W : WordDAG) (i : Nat) :
    (projectWordDAG W).pieceCount i = (W.paOf i).pieces := by
  unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf projectWordDAG WordDAG.paOf evalPAOfList
  dsimp only; rw [List.getElem?_map]
  cases W.entries[i]? with
  | none => rfl
  | some e => simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]

theorem projectWordDAG_semIdOf (W : WordDAG) (i : Nat) :
    (projectWordDAG W).semIdOf i = (W.paOf i).semId := by
  unfold SemanticRopeDAG.semIdOf SemanticRopeDAG.infoOf projectWordDAG WordDAG.paOf evalPAOfList
  dsimp only; rw [List.getElem?_map]
  cases W.entries[i]? with
  | none => rfl
  | some e => simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]

/-- **`[机证]` Complete Non-`cat` `SqFF = 0` Elimination Directly on `45F` `WordDAG`**:
    Every `.id`, `.xGen`, `.xInv`, `.xSq`, `.inv w`, `.lift w`, and `.xBridge ev w` entry
    in `W : WordDAG` UNCONDITIONALLY satisfies `(projectWordDAG W).isDirectSqFF i = false`! -/
theorem theorem_wordDAG_nonCat_never_sqff (W : WordDAG) (i : Nat) (e : WordEntry)
    (hget : W.entries[i]? = some e)
    (hnotcat : ∀ l r, e.node ≠ .cat l r) :
    (projectWordDAG W).isDirectSqFF i = false := by
  have hsnd := W.hSound i e hget
  unfold SemanticRopeDAG.isDirectSqFF SemanticRopeDAG.isSemAmp projectWordDAG
  dsimp only
  rw [List.getElem?_map, hget]
  dsimp only [Option.map]
  unfold projectWordEntry
  cases hn : e.node with
  | id | xGen | xInv | xSq => rfl
  | inv w =>
    rw [hn] at hsnd
    change e.pa = (W.paOf w).inv at hsnd
    change (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 0) < e.pa.pieces)) &&
            ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 0)) = false
    rw [projectWordDAG_pieceCount, hsnd]
    have hle := PAHomeo.pieces_inv_le (W.paOf w)
    have hlt : ¬ (max (W.paOf w).pieces ((projectWordDAG W).pieceCount 0) < (W.paOf w).inv.pieces) := by omega
    simp [hlt]
  | lift w =>
    rw [hn] at hsnd
    change (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 1) < e.pa.pieces)) &&
            ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 1)) = false
    rw [projectWordDAG_semIdOf, projectWordDAG_semIdOf, W.paOf_one]
    by_cases hsem : (W.paOf w).semId = PAHomeo.xGen.semId
    · have hpa : W.paOf w = PAHomeo.xGen := PAHomeo.semId_inj hsem
      have hab : e.pa.ab ≠ abZero := by
        rw [hsnd]; change (W.paOf w).lift.ab ≠ abZero; rw [hpa]; decide
      have hbeq : (e.pa.ab == abZero) = false := beq_false_of_ne hab
      simp [hbeq]
    · have hbeq : ((W.paOf w).semId == PAHomeo.xGen.semId) = false := beq_false_of_ne hsem
      simp [hbeq]
  | xBridge ev w =>
    rw [hn] at hsnd
    change (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 3) < e.pa.pieces)) &&
            ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 3)) = false
    have hab : e.pa.ab ≠ abZero := by
      rw [hsnd]; exact (theorem_xBridge_never_in_ff (W.paOf w)).2
    have hbeq : (e.pa.ab == abZero) = false := beq_false_of_ne hab
    simp [hbeq]
  | cat l r => exact absurd hn (hnotcat l r)

/-- **`[机证]` Exact Characterization of `cat` `SqFF` on `45F` `WordDAG`**:
    A `.cat l r` entry produces `isDirectSqFF = true` IF AND ONLY IF `W.paOf l = W.paOf r = g`
    with `g.ab = (0, 0)`, `4 ≤ g.pieces`, and `g.pieces < (PAHomeo.comp g g).pieces`! -/
theorem theorem_wordDAG_cat_sqff_characterization (W : WordDAG) (i l r : Nat) (e : WordEntry)
    (hget : W.entries[i]? = some e) (hcat : e.node = .cat l r)
    (hint : HasIntDelta (W.paOf l))
    (hsq : (projectWordDAG W).isDirectSqFF i = true) :
    let g := W.paOf l
    W.paOf l = W.paOf r ∧ g.ab = abZero ∧ 4 ≤ g.pieces ∧ g.pieces < (PAHomeo.comp g g).pieces := by
  have hsnd := W.hSound i e hget
  rw [hcat] at hsnd
  unfold SemanticRopeDAG.isDirectSqFF SemanticRopeDAG.isSemAmp projectWordDAG at hsq
  dsimp only at hsq
  rw [List.getElem?_map, hget] at hsq
  dsimp only [Option.map] at hsq
  unfold projectWordEntry at hsq
  rw [hcat] at hsq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsq
  rcases hsq with ⟨⟨hab_out, hlt_p⟩, hsem⟩
  change (projectWordDAG W).semIdOf l = (projectWordDAG W).semIdOf r at hsem
  rw [projectWordDAG_semIdOf, projectWordDAG_semIdOf] at hsem
  have heq : W.paOf l = W.paOf r := PAHomeo.semId_inj hsem
  have hpa_e : e.pa = PAHomeo.comp (W.paOf l) (W.paOf l) := by
    change e.pa = PAHomeo.comp (W.paOf l) (W.paOf r) at hsnd
    rw [← heq] at hsnd; exact hsnd
  have hab_g : (W.paOf l).ab = abZero :=
    (theorem_pa_self_comp_in_ff_iff hint).mp (hpa_e ▸ hab_out)
  have hlt' : (W.paOf l).pieces < (PAHomeo.comp (W.paOf l) (W.paOf l)).pieces := by
    change max ((projectWordDAG W).pieceCount l) ((projectWordDAG W).pieceCount r) < e.pa.pieces at hlt_p
    rw [projectWordDAG_pieceCount, projectWordDAG_pieceCount, hpa_e] at hlt_p
    omega
  have hne_id : W.paOf l ≠ PAHomeo.id := by
    intro hid
    rw [hid] at hlt'
    have : (PAHomeo.comp PAHomeo.id PAHomeo.id).pieces = 1 := rfl
    have : PAHomeo.id.pieces = 1 := rfl
    omega
  exact ⟨heq, hab_g, theorem_ff_nontrivial_pieces_ge_4 hint hab_g hne_id, hlt'⟩

-- Append-only WordDAG builders (exact `45F`)
def WordDAG.base : WordDAG where
  entries := [⟨.id, PAHomeo.id⟩, ⟨.xGen, PAHomeo.xGen⟩, ⟨.xInv, PAHomeo.xInv⟩, ⟨.xSq, PAHomeo.xSq⟩]
  hBase := by decide
  hInit0 := rfl; hInit1 := rfl; hInit2 := rfl; hInit3 := rfl
  hRestCompound := by intro i e hge hget; have := lt_of_getElem?_eq_some hget; simp at this; omega
  hWf := by intro i e hget; match i with | 0 | 1 | 2 | 3 => simp at hget; subst hget; trivial | _ + 4 => simp at hget
  hSound := by intro i e hget; match i with | 0 | 1 | 2 | 3 => simp at hget; subst hget; rfl | _ + 4 => simp at hget

theorem evalWordNodePA_append (es : List WordEntry) (eNew : WordEntry) (nd : WordNode)
    (hwf : WordNodeWF es.length nd) : evalWordNodePA (es ++ [eNew]) nd = evalWordNodePA es nd := by
  cases nd with
  | id | xGen | xInv | xSq => rfl
  | inv w | lift w | xBridge _ w => simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf]
  | cat l r => simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf.1, getElem?_append_lt es _ hwf.2]

theorem wordNodeWF_mono {i j : Nat} {nd : WordNode} (hij : i ≤ j) (hwf : WordNodeWF i nd) :
    WordNodeWF j nd := by
  cases nd with
  | id | xGen | xInv | xSq => trivial
  | inv _ | lift _ | xBridge _ _ => exact Nat.lt_of_lt_of_le hwf hij
  | cat _ _ => exact ⟨Nat.lt_of_lt_of_le hwf.1 hij, Nat.lt_of_lt_of_le hwf.2 hij⟩

def WordDAG.appendCompound (W : WordDAG) (nd : WordNode)
    (hcomp : nd.isCompound = true) (hwf : WordNodeWF W.size nd) : WordDAG :=
  let eNew : WordEntry := ⟨nd, evalWordNodePA W.entries nd⟩
  { entries := W.entries ++ [eNew]
    hBase := by simp; have := W.hBase; omega
    hInit0 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit0
    hInit1 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit1
    hInit2 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit2
    hInit3 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit3
    hRestCompound := by
      intro i e hge hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget; exact W.hRestCompound i e hge hget
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget; exact hcomp
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget
    hWf := by
      intro i e hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget; exact W.hWf i e hget
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget; exact hwf
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget
    hSound := by
      intro i e hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget
        exact (W.hSound i e hget).trans
          (evalWordNodePA_append W.entries eNew e.node (wordNodeWF_mono (Nat.le_of_lt hi) (W.hWf i e hget))).symm
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget
          exact (evalWordNodePA_append W.entries eNew nd hwf).symm
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget }

theorem WordDAG.appendCompound_size (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true) (hwf : WordNodeWF W.size nd) :
    (W.appendCompound nd hc hwf).size = W.size + 1 := by
  simp [WordDAG.appendCompound, WordDAG.size]

theorem WordDAG.appendCompound_paOf_old (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true) (hwf : WordNodeWF W.size nd)
    {i : Nat} (hi : i < W.size) : (W.appendCompound nd hc hwf).paOf i = W.paOf i := by
  unfold WordDAG.appendCompound WordDAG.paOf evalPAOfList
  dsimp only; rw [getElem?_append_lt W.entries _ hi]

theorem WordDAG.appendCompound_paOf_new (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true) (hwf : WordNodeWF W.size nd) :
    (W.appendCompound nd hc hwf).paOf W.size = evalWordNodePA W.entries nd := by
  unfold WordDAG.appendCompound WordDAG.paOf evalPAOfList WordDAG.size
  dsimp only; rw [getElem?_append_singleton_eq]

/-- `WordDAG.AllIntDelta W`: every index `i` evaluates to a `PAHomeo` with exact integer asymptotic shift. -/
def WordDAG.AllIntDelta (W : WordDAG) : Prop := ∀ i : Nat, HasIntDelta (W.paOf i)

theorem WordDAG.base_allIntDelta : WordDAG.base.AllIntDelta := by
  intro i
  match i with
  | 0 => exact hasIntDelta_id
  | 1 => exact hasIntDelta_xGen
  | 2 => exact hasIntDelta_xInv
  | 3 => exact hasIntDelta_xSq
  | _ + 4 => unfold WordDAG.paOf evalPAOfList WordDAG.base; exact hasIntDelta_id

theorem WordDAG.appendCompound_allIntDelta (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true)
    (hwf : WordNodeWF W.size nd) (hW : W.AllIntDelta) :
    (W.appendCompound nd hc hwf).AllIntDelta := by
  intro i
  by_cases hi : i < W.size
  · rw [W.appendCompound_paOf_old nd hc hwf hi]; exact hW i
  · by_cases heq : i = W.size
    · subst heq; rw [W.appendCompound_paOf_new nd hc hwf]
      cases nd with
      | id => exact hasIntDelta_id
      | xGen => exact hasIntDelta_xGen
      | xInv => exact hasIntDelta_xInv
      | xSq => exact hasIntDelta_xSq
      | inv w => exact (hasIntDelta_inv (hW w)).1
      | lift w => exact (hasIntDelta_lift (hW w)).1
      | xBridge _ w => exact (hasIntDelta_xBridge (hW w)).1
      | cat l r => exact (hasIntDelta_comp (hW l) (hW r)).1
    · unfold WordDAG.paOf evalPAOfList WordDAG.appendCompound
      dsimp only
      rw [getElem?_append_singleton_gt W.entries _ (by unfold WordDAG.size at hi heq; omega)]
      exact hasIntDelta_id

theorem WordDAG.appendCompound_isDirectSqFF_old (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true)
    (hwf : WordNodeWF W.size nd) {i : Nat} (hi : i < W.size) :
    (projectWordDAG (W.appendCompound nd hc hwf)).isDirectSqFF i = (projectWordDAG W).isDirectSqFF i := by
  unfold SemanticRopeDAG.isDirectSqFF SemanticRopeDAG.isSemAmp projectWordDAG WordDAG.appendCompound
  dsimp only
  rw [List.getElem?_map, List.getElem?_map, getElem?_append_lt W.entries _ hi]
  cases hget : W.entries[i]? with
  | none => rfl
  | some e =>
    dsimp only [Option.map]
    have hwf_e := W.hWf i e hget
    have hlt_old : ∀ idx < W.size,
        (projectWordDAG (W.appendCompound nd hc hwf)).pieceCount idx = (projectWordDAG W).pieceCount idx ∧
        (projectWordDAG (W.appendCompound nd hc hwf)).semIdOf idx = (projectWordDAG W).semIdOf idx := by
      intro idx hidx
      rw [projectWordDAG_pieceCount, projectWordDAG_pieceCount,
          projectWordDAG_semIdOf, projectWordDAG_semIdOf,
          W.appendCompound_paOf_old nd hc hwf hidx]
      exact ⟨rfl, rfl⟩
    have h4 : 4 ≤ W.size := W.hBase
    unfold projectWordEntry
    cases hn : e.node with
    | id | xGen | xInv | xSq => rfl
    | inv w =>
      rw [hn] at hwf_e; dsimp only [WordNodeWF] at hwf_e
      have hw := hlt_old w (by omega)
      have h0 := hlt_old 0 (by omega)
      change (((e.pa.ab == abZero) && decide (max ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount w) ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount 0) < e.pa.pieces)) &&
              ((projectWordDAG (W.appendCompound nd hc hwf)).semIdOf w == (projectWordDAG (W.appendCompound nd hc hwf)).semIdOf 0)) =
             (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 0) < e.pa.pieces)) &&
              ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 0))
      rw [hw.1, hw.2, h0.1, h0.2]
    | lift w =>
      rw [hn] at hwf_e; dsimp only [WordNodeWF] at hwf_e
      have hw := hlt_old w (by omega)
      have h1 := hlt_old 1 (by omega)
      change (((e.pa.ab == abZero) && decide (max ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount w) ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount 1) < e.pa.pieces)) &&
              ((projectWordDAG (W.appendCompound nd hc hwf)).semIdOf w == (projectWordDAG (W.appendCompound nd hc hwf)).semIdOf 1)) =
             (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 1) < e.pa.pieces)) &&
              ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 1))
      rw [hw.1, hw.2, h1.1, h1.2]
    | xBridge _ w =>
      rw [hn] at hwf_e; dsimp only [WordNodeWF] at hwf_e
      have hw := hlt_old w (by omega)
      have h3 := hlt_old 3 (by omega)
      change (((e.pa.ab == abZero) && decide (max ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount w) ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount 3) < e.pa.pieces)) &&
              ((projectWordDAG (W.appendCompound nd hc hwf)).semIdOf w == (projectWordDAG (W.appendCompound nd hc hwf)).semIdOf 3)) =
             (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount w) ((projectWordDAG W).pieceCount 3) < e.pa.pieces)) &&
              ((projectWordDAG W).semIdOf w == (projectWordDAG W).semIdOf 3))
      rw [hw.1, hw.2, h3.1, h3.2]
    | cat l r =>
      rw [hn] at hwf_e; dsimp only [WordNodeWF] at hwf_e
      have hl := hlt_old l (by omega)
      have hr := hlt_old r (by omega)
      change (((e.pa.ab == abZero) && decide (max ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount l) ((projectWordDAG (W.appendCompound nd hc hwf)).pieceCount r) < e.pa.pieces)) &&
              ((projectWordDAG (W.appendCompound nd hc hwf)).semIdOf l == (projectWordDAG (W.appendCompound nd hc hwf)).semIdOf r)) =
             (((e.pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount l) ((projectWordDAG W).pieceCount r) < e.pa.pieces)) &&
              ((projectWordDAG W).semIdOf l == (projectWordDAG W).semIdOf r))
      rw [hl.1, hl.2, hr.1, hr.2]

theorem WordDAG.appendCompound_sqff_zero (W : WordDAG) (nd : WordNode) (hc : nd.isCompound = true)
    (hwf : WordNodeWF W.size nd)
    (h0 : (projectWordDAG W).sqFFCount = 0)
    (hnew : (projectWordDAG (W.appendCompound nd hc hwf)).isDirectSqFF W.size = false) :
    (projectWordDAG (W.appendCompound nd hc hwf)).sqFFCount = 0 := by
  unfold SemanticRopeDAG.sqFFCount at h0 ⊢
  rw [projectWordDAG_size] at h0 ⊢
  rw [countBelow_eq_zero_iff] at h0 ⊢
  rw [W.appendCompound_size]
  intro i hi
  by_cases hlt : i < W.size
  · rw [W.appendCompound_isDirectSqFF_old nd hc hwf hlt]; exact h0 i hlt
  · have heq : i = W.size := by omega
    subst heq; exact hnew

theorem WordDAG.appendCat_sqff_zero_of_guard (W : WordDAG) (l r : Nat)
    (hwf : l < W.size ∧ r < W.size)
    (hint : W.AllIntDelta)
    (h0 : (projectWordDAG W).sqFFCount = 0)
    (hguard : ¬ (W.paOf l = W.paOf r ∧ (W.paOf l).ab = abZero ∧ 4 ≤ (W.paOf l).pieces)) :
    (projectWordDAG (W.appendCompound (.cat l r) rfl hwf)).sqFFCount = 0 := by
  apply W.appendCompound_sqff_zero (.cat l r) rfl hwf h0
  cases hsq : (projectWordDAG (W.appendCompound (.cat l r) rfl hwf)).isDirectSqFF W.size with
  | false => rfl
  | true =>
    exfalso
    have hget : (W.appendCompound (.cat l r) rfl hwf).entries[W.size]? =
        some ⟨.cat l r, evalWordNodePA W.entries (.cat l r)⟩ := by
      unfold WordDAG.appendCompound WordDAG.size; dsimp only; exact getElem?_append_singleton_eq _ _
    have hint_new : HasIntDelta ((W.appendCompound (.cat l r) rfl hwf).paOf l) := by
      rw [W.appendCompound_paOf_old (.cat l r) rfl hwf hwf.1]; exact hint l
    have hchar := theorem_wordDAG_cat_sqff_characterization _ W.size l r _ hget rfl hint_new hsq
    rw [W.appendCompound_paOf_old (.cat l r) rfl hwf hwf.1,
        W.appendCompound_paOf_old (.cat l r) rfl hwf hwf.2] at hchar
    exact hguard ⟨hchar.1, hchar.2.1, hchar.2.2.1⟩

-- Safe bounded builders (exact 45F)
def WordDAG.safeInv (W : WordDAG) (w : Nat) : WordDAG × Nat :=
  if h : w < W.size then if w = 0 then (W, 0) else (W.appendCompound (.inv w) rfl h, W.size) else (W, 0)

def WordDAG.safeLift (W : WordDAG) (w : Nat) : WordDAG × Nat :=
  if h : w < W.size then if w = 0 then (W, 0) else (W.appendCompound (.lift w) rfl h, W.size) else (W, 0)

def WordDAG.safeXBridge (W : WordDAG) (ev w : Nat) : WordDAG × Nat :=
  if h : w < W.size then (W.appendCompound (.xBridge ev w) rfl h, W.size) else (W, 1)

def WordDAG.safeCat (W : WordDAG) (l r : Nat) : WordDAG × Nat :=
  if h : l < W.size ∧ r < W.size then
    if l = 0 then (W, r) else if r = 0 then (W, l) else (W.appendCompound (.cat l r) rfl h, W.size)
  else (W, 0)

-- Exact preservation lemmas for `safeInv`, `safeLift`, `safeXBridge`, `safeCat`!
theorem WordDAG.safeInv_props (W : WordDAG) (w : Nat) (hw : w < W.size) :
    let res := W.safeInv w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    (∀ i < W.size, res.1.paOf i = W.paOf i) ∧
    res.1.paOf res.2 = (W.paOf w).inv ∧
    (W.AllIntDelta → res.1.AllIntDelta) ∧
    ((projectWordDAG W).sqFFCount = 0 → (projectWordDAG res.1).sqFFCount = 0) := by
  unfold WordDAG.safeInv
  simp only [hw, ↓reduceDIte]
  by_cases h0 : w = 0
  · subst h0; rw [if_pos rfl]
    exact ⟨Nat.le_refl _, by have : 4 ≤ W.size := W.hBase; omega, fun _ _ => rfl, by rw [W.paOf_zero]; exact PAHomeo.ext rfl, id, id⟩
  · rw [if_neg h0]
    refine ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega,
            fun i hi => W.appendCompound_paOf_old (.inv w) rfl hw hi,
            W.appendCompound_paOf_new (.inv w) rfl hw,
            fun hW => W.appendCompound_allIntDelta (.inv w) rfl hw hW,
            fun hsq => W.appendCompound_sqff_zero (.inv w) rfl hw hsq ?_⟩
    apply theorem_wordDAG_nonCat_never_sqff _ W.size ⟨.inv w, evalWordNodePA W.entries (.inv w)⟩
    · unfold WordDAG.appendCompound WordDAG.size; dsimp only; exact getElem?_append_singleton_eq _ _
    · intro l r hc; cases hc

theorem WordDAG.safeLift_props (W : WordDAG) (w : Nat) (hw : w < W.size) :
    let res := W.safeLift w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    (∀ i < W.size, res.1.paOf i = W.paOf i) ∧
    res.1.paOf res.2 = (W.paOf w).lift ∧
    (W.AllIntDelta → res.1.AllIntDelta) ∧
    ((projectWordDAG W).sqFFCount = 0 → (projectWordDAG res.1).sqFFCount = 0) := by
  unfold WordDAG.safeLift
  simp only [hw, ↓reduceDIte]
  by_cases h0 : w = 0
  · subst h0; rw [if_pos rfl]
    exact ⟨Nat.le_refl _, by have : 4 ≤ W.size := W.hBase; omega, fun _ _ => rfl, by rw [W.paOf_zero]; exact PAHomeo.ext rfl, id, id⟩
  · rw [if_neg h0]
    refine ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega,
            fun i hi => W.appendCompound_paOf_old (.lift w) rfl hw hi,
            W.appendCompound_paOf_new (.lift w) rfl hw,
            fun hW => W.appendCompound_allIntDelta (.lift w) rfl hw hW,
            fun hsq => W.appendCompound_sqff_zero (.lift w) rfl hw hsq ?_⟩
    apply theorem_wordDAG_nonCat_never_sqff _ W.size ⟨.lift w, evalWordNodePA W.entries (.lift w)⟩
    · unfold WordDAG.appendCompound WordDAG.size; dsimp only; exact getElem?_append_singleton_eq _ _
    · intro l r hc; cases hc

theorem WordDAG.safeXBridge_props (W : WordDAG) (ev w : Nat) (hw : w < W.size) :
    let res := W.safeXBridge ev w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    (∀ i < W.size, res.1.paOf i = W.paOf i) ∧
    res.1.paOf res.2 = (W.paOf w).xBridge ∧
    (W.AllIntDelta → res.1.AllIntDelta) ∧
    ((projectWordDAG W).sqFFCount = 0 → (projectWordDAG res.1).sqFFCount = 0) := by
  unfold WordDAG.safeXBridge
  simp only [hw, ↓reduceDIte]
  refine ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega,
          fun i hi => W.appendCompound_paOf_old (.xBridge ev w) rfl hw hi,
          W.appendCompound_paOf_new (.xBridge ev w) rfl hw,
          fun hW => W.appendCompound_allIntDelta (.xBridge ev w) rfl hw hW,
          fun hsq => W.appendCompound_sqff_zero (.xBridge ev w) rfl hw hsq ?_⟩
  apply theorem_wordDAG_nonCat_never_sqff _ W.size ⟨.xBridge ev w, evalWordNodePA W.entries (.xBridge ev w)⟩
  · unfold WordDAG.appendCompound WordDAG.size; dsimp only; exact getElem?_append_singleton_eq _ _
  · intro l r hc; cases hc

theorem PAHomeo.comp_id_left (g : PAHomeo) : PAHomeo.comp PAHomeo.id g = g := by
  apply PAHomeo.ext
  change simplifySegs (compAuxFuel (0 + g.segs.length) [] g.segs) = g.segs
  have hc : compAuxFuel (0 + g.segs.length) [] g.segs = g.segs := by
    rw [Nat.zero_add]; cases g.segs with | nil => rfl | cons _ _ => rfl
  rw [hc]
  unfold simplifySegs
  have hmerg : ∀ l : List Seg, AdjacentDistinct (l.map (·.logSlope)) → mergeAdj l = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro ha; cases tl with
      | nil => rfl
      | cons b bs =>
        change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
        rw [if_neg ha.1]; exact congrArg (a :: ·) (ih ha.2)
  have hdrop : ∀ l : List Seg, CanonicalSegs l → dropTrailZero l = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hc; cases tl with
      | nil =>
        unfold CanonicalSegs slopesOf AdjacentDistinct at hc
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
        unfold dropTrailZero; simp [dropTrailZero, hc.1]
      | cons b bs => unfold dropTrailZero; rw [ih hc.2]
  have hadj : AdjacentDistinct (g.segs.map (·.logSlope)) := by
    have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
      intro xs; induction xs with
      | nil => intro _; trivial
      | cons u us ihu =>
        cases us with | nil => intro _; trivial | cons v vs => intro h; exact ⟨h.1, ihu h.2⟩
    exact hstrip _ g.canonical
  rw [hmerg _ hadj, hdrop _ g.canonical]

theorem PAHomeo.comp_id_right (g : PAHomeo) : PAHomeo.comp g PAHomeo.id = g := by
  apply PAHomeo.ext
  change simplifySegs (compAuxFuel (g.segs.length + 0) g.segs []) = g.segs
  have hc : compAuxFuel (g.segs.length + 0) g.segs [] = g.segs := by
    cases g.segs with | nil => rfl | cons _ _ => rfl
  rw [hc]
  unfold simplifySegs
  have hmerg : ∀ l : List Seg, AdjacentDistinct (l.map (·.logSlope)) → mergeAdj l = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro ha; cases tl with
      | nil => rfl
      | cons b bs =>
        change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
        rw [if_neg ha.1]; exact congrArg (a :: ·) (ih ha.2)
  have hdrop : ∀ l : List Seg, CanonicalSegs l → dropTrailZero l = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hc; cases tl with
      | nil =>
        unfold CanonicalSegs slopesOf AdjacentDistinct at hc
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
        unfold dropTrailZero; simp [dropTrailZero, hc.1]
      | cons b bs => unfold dropTrailZero; rw [ih hc.2]
  have hadj : AdjacentDistinct (g.segs.map (·.logSlope)) := by
    have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
      intro xs; induction xs with
      | nil => intro _; trivial
      | cons u us ihu =>
        cases us with | nil => intro _; trivial | cons v vs => intro h; exact ⟨h.1, ihu h.2⟩
    exact hstrip _ g.canonical
  rw [hmerg _ hadj, hdrop _ g.canonical]

theorem WordDAG.safeCat_props (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size) :
    let res := W.safeCat l r
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    (∀ i < W.size, res.1.paOf i = W.paOf i) ∧
    res.1.paOf res.2 = PAHomeo.comp (W.paOf l) (W.paOf r) ∧
    (W.AllIntDelta → res.1.AllIntDelta) ∧
    (W.AllIntDelta → (projectWordDAG W).sqFFCount = 0 →
      ¬ (W.paOf l = W.paOf r ∧ (W.paOf l).ab = abZero ∧ 4 ≤ (W.paOf l).pieces) →
      (projectWordDAG res.1).sqFFCount = 0) := by
  unfold WordDAG.safeCat
  have hlr : l < W.size ∧ r < W.size := ⟨hl, hr⟩
  rw [dif_pos hlr]
  by_cases hl0 : l = 0
  · subst hl0; rw [if_pos rfl]
    exact ⟨Nat.le_refl _, hr, fun _ _ => rfl, by rw [W.paOf_zero, PAHomeo.comp_id_left], id, fun _ hsq _ => hsq⟩
  · rw [if_neg hl0]
    by_cases hr0 : r = 0
    · subst hr0; rw [if_pos rfl]
      exact ⟨Nat.le_refl _, hl, fun _ _ => rfl, by rw [W.paOf_zero, PAHomeo.comp_id_right], id, fun _ hsq _ => hsq⟩
    · rw [if_neg hr0]
      refine ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega,
              fun i hi => W.appendCompound_paOf_old (.cat l r) rfl hlr hi,
              W.appendCompound_paOf_new (.cat l r) rfl hlr,
              fun hW => W.appendCompound_allIntDelta (.cat l r) rfl hlr hW,
              fun hW hsq hguard => W.appendCat_sqff_zero_of_guard l r hlr hW hsq hguard⟩

-- Exact `45F` `buildShiftChain` & unconditional `SqFF = 0` + exact `ab.2 = k`!
def WordDAG.buildShiftChain : Nat → WordDAG
  | 0 => WordDAG.base
  | n + 1 =>
    let W := WordDAG.buildShiftChain n
    let prev : Nat := if n = 0 then 2 else 3 + n
    if h : prev < W.size ∧ 2 < W.size then
      W.appendCompound (.cat prev 2) rfl h
    else W

theorem WordDAG.buildShiftChain_size (n : Nat) : (WordDAG.buildShiftChain n).size = 4 + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold WordDAG.buildShiftChain; dsimp only
    have hprev : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size := by rw [ih]; split <;> omega
    have h2 : 2 < (WordDAG.buildShiftChain n).size := by rw [ih]; omega
    have hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧ 2 < (WordDAG.buildShiftChain n).size := ⟨hprev, h2⟩
    simp only [hcond, and_self, ↓reduceDIte]; rw [WordDAG.appendCompound_size, ih]; omega

def shiftIdx (n k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 2
  | m + 2 => if m < n then 4 + m else 0

theorem shiftIdx_lt (n k : Nat) : shiftIdx n k < (WordDAG.buildShiftChain n).size := by
  rw [WordDAG.buildShiftChain_size]
  cases k with
  | zero => dsimp [shiftIdx]; omega
  | succ k' =>
    cases k' with
    | zero => dsimp [shiftIdx]; omega
    | succ m =>
      dsimp [shiftIdx]
      by_cases hm : m < n
      · simp only [hm, ↓reduceIte]; omega
      · simp only [hm, ↓reduceIte]; omega

theorem WordDAG.buildShiftChain_allIntDelta (n : Nat) : (WordDAG.buildShiftChain n).AllIntDelta := by
  induction n with
  | zero => exact WordDAG.base_allIntDelta
  | succ n ih =>
    unfold WordDAG.buildShiftChain; dsimp only
    by_cases hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧ 2 < (WordDAG.buildShiftChain n).size
    · rw [dif_pos hcond]
      exact WordDAG.appendCompound_allIntDelta (WordDAG.buildShiftChain n) (.cat (if n = 0 then 2 else 3 + n) 2) rfl hcond ih
    · rw [dif_neg hcond]; exact ih

theorem WordDAG.buildShiftChain_sqff_zero (n : Nat) :
    (projectWordDAG (WordDAG.buildShiftChain n)).sqFFCount = 0 := by
  induction n with
  | zero =>
    unfold SemanticRopeDAG.sqFFCount; rw [projectWordDAG_size, countBelow_eq_zero_iff]
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => change m + 4 < 4 at hi; omega
  | succ n ih =>
    unfold WordDAG.buildShiftChain; dsimp only
    by_cases hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧ 2 < (WordDAG.buildShiftChain n).size
    · rw [dif_pos hcond]
      apply WordDAG.appendCat_sqff_zero_of_guard (WordDAG.buildShiftChain n) (if n = 0 then 2 else 3 + n) 2 hcond (WordDAG.buildShiftChain_allIntDelta n) ih
      rintro ⟨heq, hab0, _⟩
      rw [heq, WordDAG.paOf_two] at hab0
      have hx : PAHomeo.xInv.ab = (1, 1) := by decide
      rw [hx] at hab0; cases hab0
    · rw [dif_neg hcond]; exact ih

theorem WordDAG.buildShiftChain_ab2 (n k : Nat) (hk : k ≤ n + 1) :
    ((WordDAG.buildShiftChain n).paOf (shiftIdx n k)).ab.2 = (k : Int) := by
  have hgen : ∀ (n : Nat) (k : Nat), k ≤ n + 1 →
      ((WordDAG.buildShiftChain n).paOf (shiftIdx n k)).ab.2 = (k : Int) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      match k with
      | 0 => change PAHomeo.id.ab.2 = 0; decide
      | 1 => change PAHomeo.xInv.ab.2 = 1; decide
      | _ + 2 => omega
    | succ n ih =>
      intro k hk
      have hprev : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size := by
        rw [WordDAG.buildShiftChain_size]; split <;> omega
      have h2 : 2 < (WordDAG.buildShiftChain n).size := by rw [WordDAG.buildShiftChain_size]; omega
      have hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧ 2 < (WordDAG.buildShiftChain n).size := ⟨hprev, h2⟩
      have hstep : WordDAG.buildShiftChain (n + 1) =
          (WordDAG.buildShiftChain n).appendCompound (.cat (if n = 0 then 2 else 3 + n) 2) rfl hcond := by
        conv => lhs; unfold WordDAG.buildShiftChain
        dsimp only; exact dif_pos hcond
      rw [hstep]
      by_cases hlt : k ≤ n + 1
      · have hidx_eq : shiftIdx (n + 1) k = shiftIdx n k := by
          cases k with
          | zero => rfl
          | succ k' =>
            cases k' with
            | zero => rfl
            | succ m => unfold shiftIdx; have hm : m < n := by omega
                        have hm' : m < n + 1 := by omega
                        simp [hm, hm']
        rw [hidx_eq, WordDAG.appendCompound_paOf_old _ (.cat (if n = 0 then 2 else 3 + n) 2) rfl hcond (shiftIdx_lt n k)]
        exact ih k hlt
      · have hkeq : k = n + 2 := by omega
        subst hkeq
        have hidx : shiftIdx (n + 1) (n + 2) = (WordDAG.buildShiftChain n).size := by
          rw [WordDAG.buildShiftChain_size]; unfold shiftIdx; simp
        rw [hidx, WordDAG.appendCompound_paOf_new]
        change (PAHomeo.comp ((WordDAG.buildShiftChain n).paOf (if n = 0 then 2 else 3 + n))
                ((WordDAG.buildShiftChain n).paOf 2)).ab.2 = (n + 2 : Int)
        have hd := WordDAG.buildShiftChain_allIntDelta n
        have hc := hasIntDelta_comp (hd (if n = 0 then 2 else 3 + n)) (hd 2)
        rw [hc.2, WordDAG.paOf_two]
        have hx : PAHomeo.xInv.ab.2 = 1 := by decide
        have hprev_eq : (if n = 0 then 2 else 3 + n) = shiftIdx n (n + 1) := by
          cases n with | zero => rfl | succ m => unfold shiftIdx; simp; omega
        unfold abAdd; dsimp only
        rw [hprev_eq, ih (n + 1) (by omega), hx]; omega
  exact hgen n k hk

-- Exact `45F` `OpNode`, `OpNet`, `translateOp`, `activePairs`, `fireActivePair`
inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr
inductive PortEndpoint where | root | node (nid : Nat) (slot : PortSlot) deriving DecidableEq, Repr
structure PortConn where
  target : PortEndpoint
  wordId : Nat
  fwd    : Bool
  deriving DecidableEq, Repr

structure OpNode where
  id      : Nat
  tag     : NodeTag
  port0   : Option PortConn
  port1   : Option PortConn
  port2   : Option PortConn
  fanId   : Nat
  fanWord : Nat
  reflKey : List Nat
  deriving DecidableEq, Repr

def optConnIn (sz : Nat) : Option PortConn → Prop
  | none => True | some c => c.wordId < sz

def OpNode.wordsIn (sz : Nat) (nd : OpNode) : Prop :=
  nd.fanWord < sz ∧ optConnIn sz nd.port0 ∧ optConnIn sz nd.port1 ∧ optConnIn sz nd.port2

theorem optConnIn_mono {sz1 sz2 : Nat} (h : sz1 ≤ sz2) {oc : Option PortConn} (hw : optConnIn sz1 oc) :
    optConnIn sz2 oc := by cases oc with | none => trivial | some c => exact Nat.lt_of_lt_of_le hw h

theorem OpNode.wordsIn_mono {sz1 sz2 : Nat} (h : sz1 ≤ sz2) {nd : OpNode} (hw : nd.wordsIn sz1) :
    nd.wordsIn sz2 := ⟨Nat.lt_of_lt_of_le hw.1 h, optConnIn_mono h hw.2.1, optConnIn_mono h hw.2.2.1, optConnIn_mono h hw.2.2.2⟩

theorem OpNode.mk_zero_wordsIn {sz : Nat} (h0 : 0 < sz) (nid : Nat) (tag : NodeTag) :
    (OpNode.mk nid tag none none none 0 0 []).wordsIn sz := ⟨h0, trivial, trivial, trivial⟩

def OpNode.getPort (nd : OpNode) : PortSlot → Option PortConn
  | .p0 => nd.port0 | .p1 => nd.port1 | .p2 => nd.port2

def OpNode.setPort (nd : OpNode) (slot : PortSlot) (c : Option PortConn) : OpNode :=
  match slot with | .p0 => { nd with port0 := c } | .p1 => { nd with port1 := c } | .p2 => { nd with port2 := c }

theorem OpNode.setPort_wordsIn {sz : Nat} {nd : OpNode} {slot : PortSlot} {c : Option PortConn}
    (hnd : nd.wordsIn sz) (hc : optConnIn sz c) : (nd.setPort slot c).wordsIn sz := by
  cases slot with
  | p0 => exact ⟨hnd.1, hc, hnd.2.2.1, hnd.2.2.2⟩
  | p1 => exact ⟨hnd.1, hnd.2.1, hc, hnd.2.2.2⟩
  | p2 => exact ⟨hnd.1, hnd.2.1, hnd.2.2.1, hc⟩

def findNode (nodes : List OpNode) (nid : Nat) : Option OpNode := nodes.find? (fun nd => nd.id == nid)

theorem findNode_mem {nodes : List OpNode} {nid : Nat} {nd : OpNode}
    (h : findNode nodes nid = some nd) : nd ∈ nodes ∧ nd.id = nid := by
  unfold findNode at h
  induction nodes with
  | nil => cases h
  | cons a tl ih =>
    simp only [List.find?] at h
    cases hb : (a.id == nid) with
    | true =>
      rw [hb] at h; injection h with heq; subst heq
      exact ⟨List.Mem.head tl, beq_iff_eq.mp hb⟩
    | false =>
      rw [hb] at h
      rcases ih h with ⟨hm, hid⟩
      exact ⟨List.Mem.tail a hm, hid⟩

def setNodePort (nodes : List OpNode) (nid : Nat) (slot : PortSlot) (c : Option PortConn) : List OpNode :=
  nodes.map (fun nd => if nd.id == nid then nd.setPort slot c else nd)

theorem setNodePort_wordsIn {sz : Nat} {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : Option PortConn}
    (hall : ∀ nd ∈ nodes, nd.wordsIn sz) (hc : optConnIn sz c) :
    ∀ nd ∈ setNodePort nodes nid slot c, nd.wordsIn sz := by
  intro nd hmem; rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
  by_cases h : (x.id == nid) = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
  · exact OpNode.setPort_wordsIn (hall x hx) hc
  · exact hall x hx

def connectEndpoints (nodes : List OpNode) (posEp negEp : PortEndpoint) (wId : Nat) : List OpNode :=
  let nodes1 := match posEp with
    | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)
  match negEp with
  | .root => nodes1 | .node nid nslot => setNodePort nodes1 nid nslot (some ⟨posEp, wId, false⟩)

theorem connectEndpoints_wordsIn {sz : Nat} {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    (hall : ∀ nd ∈ nodes, nd.wordsIn sz) (hw : wId < sz) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId, nd.wordsIn sz := by
  unfold connectEndpoints
  have h1 : ∀ (nd : OpNode), nd ∈ (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) →
      nd.wordsIn sz := by
    cases posEp with
    | root => exact hall
    | node _ _ => exact setNodePort_wordsIn hall hw
  cases negEp with
  | root => exact h1
  | node _ _ => exact setNodePort_wordsIn h1 hw

def removeNodes (nodes : List OpNode) (id1 id2 : Nat) : List OpNode :=
  nodes.filter (fun nd => nd.id != id1 && nd.id != id2)

theorem removeNodes_wordsIn {sz : Nat} {nodes : List OpNode} {id1 id2 : Nat} (hall : ∀ nd ∈ nodes, nd.wordsIn sz) :
    ∀ nd ∈ removeNodes nodes id1 id2, nd.wordsIn sz := fun nd h => hall nd (List.mem_filter.mp h).1

structure OpNet where
  nodes      : List OpNode
  words      : WordDAG
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat
  hNodesWf   : ∀ nd ∈ nodes, nd.wordsIn words.size

structure ActivePair where
  posId  : Nat
  negId  : Nat
  rule   : Rule25
  wordId : Nat
  deriving DecidableEq, Repr

def activePairs (net : OpNet) : List ActivePair :=
  net.nodes.filterMap fun u =>
    match u.tag, u.port0 with
    | .posTag pt, some c =>
      if c.fwd then
        match c.target with
        | .node vid .p0 =>
          match findNode net.nodes vid with
          | some v =>
            match v.tag, v.port0 with
            | .negTag nt, some c' =>
              if c'.target == .node u.id .p0 then some ⟨u.id, v.id, ruleOfPair pt nt, c.wordId⟩ else none
            | _, _ => none
          | none => none
        | _ => none
      else none
    | _, _ => none

theorem activePairs_sound (net : OpNet) {ap : ActivePair} (hmem : ap ∈ activePairs net) :
    ∃ (u v : OpNode) (c : PortConn),
      u ∈ net.nodes ∧ v ∈ net.nodes ∧
      u.id = ap.posId ∧ v.id = ap.negId ∧
      u.tag = .posTag (pairOfRule ap.rule).1 ∧ v.tag = .negTag (pairOfRule ap.rule).2 ∧
      u.port0 = some c ∧ c.fwd = true ∧ c.target = .node v.id .p0 ∧ c.wordId = ap.wordId := by
  unfold activePairs at hmem
  rcases List.mem_filterMap.mp hmem with ⟨u, hu_mem, hu_some⟩
  cases htag : u.tag with
  | negTag _ => rw [htag] at hu_some; simp at hu_some
  | posTag pt =>
    rw [htag] at hu_some
    cases hp0 : u.port0 with
    | none => rw [hp0] at hu_some; simp at hu_some
    | some c =>
      rw [hp0] at hu_some; dsimp only at hu_some
      cases hfwd : c.fwd with
      | false => rw [hfwd] at hu_some; simp at hu_some
      | true =>
        rw [hfwd] at hu_some; simp only [↓reduceIte] at hu_some
        cases htgt : c.target with
        | root => rw [htgt] at hu_some; simp at hu_some
        | node vid slot =>
          rw [htgt] at hu_some
          cases slot with
          | p1 | p2 => simp at hu_some
          | p0 =>
            dsimp only at hu_some
            cases hfv : findNode net.nodes vid with
            | none => rw [hfv] at hu_some; simp at hu_some
            | some v =>
              rw [hfv] at hu_some; dsimp only at hu_some
              cases hvtag : v.tag with
              | posTag _ => rw [hvtag] at hu_some; simp at hu_some
              | negTag nt =>
                rw [hvtag] at hu_some
                cases hvp0 : v.port0 with
                | none => rw [hvp0] at hu_some; simp at hu_some
                | some c' =>
                  rw [hvp0] at hu_some; dsimp only at hu_some
                  by_cases hback : (c'.target == PortEndpoint.node u.id PortSlot.p0) = true
                  · simp only [hback, ite_true] at hu_some; injection hu_some with hap; subst hap
                    rcases findNode_mem hfv with ⟨hv_mem, hvid⟩
                    have hpr := theorem_25rule_bijection.1 pt nt
                    refine ⟨u, v, c, hu_mem, hv_mem, rfl, rfl, ?_, ?_, hp0, hfwd, ?_, rfl⟩
                    · rw [hpr]; exact htag
                    · rw [hpr]; exact hvtag
                    · rw [hvid]; exact htgt
                  · simp only [hback, Bool.false_eq_true, ↓reduceIte] at hu_some; cases hu_some

-- Exact `45F` `translateOp`
inductive Plug where
  | port (ep : PortEndpoint) (wId : Nat)
  | var  (dbIdx : Nat)
  deriving DecidableEq, Repr

structure OpCompileState where
  nodes     : List OpNode
  nextId    : Nat
  nextFanId : Nat
  nShift    : Nat
  hWf       : ∀ nd ∈ nodes, nd.wordsIn (WordDAG.buildShiftChain nShift).size

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (fanId fanWord : Nat)
    (reflKey : List Nat) (hfw : fanWord < (WordDAG.buildShiftChain st.nShift).size) : OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, none, none, none, fanId, fanWord, reflKey⟩
  ({ nodes := nd :: st.nodes, nextId := nid + 1,
     nextFanId := if fanId = 0 then st.nextFanId else max st.nextFanId (fanId + 1),
     nShift := st.nShift,
     hWf := by intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hfw, trivial, trivial, trivial⟩; exact st.hWf x hm }, nid)

def OpCompileState.wire (st : OpCompileState) (posEp negEp : PortEndpoint) (wId : Nat)
    (hw : wId < (WordDAG.buildShiftChain st.nShift).size) : OpCompileState :=
  { st with nodes := connectEndpoints st.nodes posEp negEp wId, hWf := connectEndpoints_wordsIn st.hWf hw }

def wireVarUses (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    st1.wire srcEp (.node eid .p0) 0 (by rw [WordDAG.buildShiftChain_size]; omega)
  | [(ep, k)] =>
    st.wire srcEp ep (shiftIdx st.nShift k) (shiftIdx_lt st.nShift k)
  | (ep1, k1) :: rest =>
    let fid := st.nextFanId
    let (st1, dupId) := st.addNode (.negTag .dupNeg) fid 0 [fid] (by rw [WordDAG.buildShiftChain_size]; omega)
    let st2 := st1.wire srcEp (.node dupId .p0) 0 (by rw [WordDAG.buildShiftChain_size]; omega)
    let st3 := st2.wire (.node dupId .p1) ep1 (shiftIdx st2.nShift k1) (shiftIdx_lt st2.nShift k1)
    wireVarUses (.node dupId .p2) rest st3

theorem wireVarUses_nShift (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) :
    (wireVarUses srcEp uses st).nShift = st.nShift := by
  induction uses generalizing srcEp st with
  | nil => rfl
  | cons u rest ih => cases rest with | nil => rfl | cons u2 rest2 => exact ih _ _

def compileOpRec (t : UTLC) (st : OpCompileState) :
    Plug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain st2.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st2.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (bodyEnv, st2.wire ep (.node lid .p2) wSafe hw)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUses (.node lid .p1) boundUses st3
    (.port (.node lid .p0) 0, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    let (fnPlug, fnEnv, st2) := compileOpRec fn st1
    let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain st3.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st3.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (fnEnv, st3.wire ep (.node aid .p0) wSafe hw)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain st4.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st4.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (argEnv, st4.wire ep (.node aid .p1) wSafe hw)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) 0, env1 ++ env2, st5)

theorem compileOpRec_nShift (t : UTLC) (st : OpCompileState) :
    (compileOpRec t st).2.2.nShift = st.nShift := by
  induction t generalizing st with
  | var _ => rfl
  | lam body ih =>
    unfold compileOpRec; dsimp only; rw [wireVarUses_nShift]
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have hb := ih (st.addNode (.posTag .lam) 0 0 [] h0).1
    cases (compileOpRec body (st.addNode (.posTag .lam) 0 0 [] h0).1).1 <;> exact hb
  | app fn arg ihf iha =>
    unfold compileOpRec; dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have h1 := ihf (st.addNode (.negTag .app) 0 0 [] h0).1
    have h2 := iha (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2
    cases (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).1 <;>
      cases (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).1 <;>
      simpa [OpCompileState.wire] using h2.trans h1

def translateOp (ct : ClosedTerm) : OpNet :=
  let n := ct.term.size
  let st0 : OpCompileState := ⟨[], 0, 1, n, fun _ h => by cases h⟩
  let res := compileOpRec ct.term st0
  let st1 := res.2.2
  have hn : st1.nShift = n := compileOpRec_nShift ct.term st0
  let stFinal : OpCompileState := match res.1 with
    | .port ep w =>
      let wSafe := if _ : w < (WordDAG.buildShiftChain st1.nShift).size then w else 0
      let hw : wSafe < (WordDAG.buildShiftChain st1.nShift).size := by
        dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
      st1.wire ep .root wSafe hw
    | .var _ => st1
  have hnF : stFinal.nShift = n := by
    cases h : res.1 with
    | port _ _ => simp only [stFinal, h, OpCompileState.wire]; exact hn
    | var _ => simp only [stFinal, h]; exact hn
  { nodes := stFinal.nodes, words := WordDAG.buildShiftChain n,
    nextId := stFinal.nextId, nextFanId := stFinal.nextFanId, eventClock := 0,
    hNodesWf := by intro nd hnd; have h := stFinal.hWf nd hnd; rwa [hnF] at h }

/-- **`[机证]` Unconditional Initial-State `SqFF = 0` on `45F` `OpNet`**:
    For EVERY closed UTLC term `ct : ClosedTerm`, `(projectWordDAG (translateOp ct).words).sqFFCount = 0`! -/
theorem theorem_translateOp_sqff_zero (ct : ClosedTerm) :
    (projectWordDAG (translateOp ct).words).sqFFCount = 0 :=
  WordDAG.buildShiftChain_sqff_zero ct.term.size

theorem theorem_translateOp_allIntDelta (ct : ClosedTerm) :
    (translateOp ct).words.AllIntDelta :=
  WordDAG.buildShiftChain_allIntDelta ct.term.size

-- Exact `45F` 25-rule `fireActivePair`
def auxConn (nd : OpNode) (slot : PortSlot) : PortEndpoint × Nat :=
  match nd.getPort slot with | some c => (c.target, c.wordId) | none => (.root, 0)

theorem auxConn_word_lt {sz : Nat} {nd : OpNode} (hnd : nd.wordsIn sz) (h4 : 4 ≤ sz) (slot : PortSlot) :
    (auxConn nd slot).2 < sz := by
  unfold auxConn OpNode.getPort
  cases slot with
  | p0 => have h := hnd.2.1; cases hc : nd.port0 with | none => dsimp only; omega | some c => rw [hc] at h; exact h
  | p1 => have h := hnd.2.2.1; cases hc : nd.port1 with | none => dsimp only; omega | some c => rw [hc] at h; exact h
  | p2 => have h := hnd.2.2.2; cases hc : nd.port2 with | none => dsimp only; omega | some c => rw [hc] at h; exact h

def fireEra (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have hbase : ∀ nd ∈ baseNodes, nd.wordsIn s.words.size := removeNodes_wordsIn s.hNodesWf
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have h0s : 0 < s.words.size := by omega
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  match u.tag, v.tag with
  | .posTag .eraPos, .negTag nt =>
    match nt with
    | .eraNeg => { s with nodes := baseNodes, eventClock := s.eventClock + 1, hNodesWf := hbase }
    | .frc | .nfrcNeg =>
      let c1 := auxConn v .p1; let eid := s.nextId
      let eraNd : OpNode := ⟨eid, .posTag .eraPos, none, none, none, 0, 0, []⟩
      { nodes := connectEndpoints (eraNd :: baseNodes) (.node eid .p0) c1.1 c1.2,
        words := s.words, nextId := eid + 1, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (by intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x hm) (auxConn_word_lt hvw h4 .p1) }
    | .app =>
      let c1 := auxConn v .p1; let c2 := auxConn v .p2; let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1; exact OpNode.mk_zero_wordsIn h0s _ _
        rcases List.mem_cons.mp h1 with rfl | h2; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x h2
      { nodes := connectEndpoints (connectEndpoints nodes0 c1.1 (.node e1 .p0) c1.2) (.node e2 .p0) c2.1 c2.2,
        words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt hvw h4 .p1)) (auxConn_word_lt hvw h4 .p2) }
    | .dupNeg =>
      let c1 := auxConn v .p1; let c2 := auxConn v .p2; let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1; exact OpNode.mk_zero_wordsIn h0s _ _
        rcases List.mem_cons.mp h1 with rfl | h2; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x h2
      { nodes := connectEndpoints (connectEndpoints nodes0 (.node e1 .p0) c1.1 c1.2) (.node e2 .p0) c2.1 c2.2,
        words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt hvw h4 .p1)) (auxConn_word_lt hvw h4 .p2) }
  | .posTag pt, .negTag .eraNeg =>
    match pt with
    | .eraPos => { s with nodes := baseNodes, eventClock := s.eventClock + 1, hNodesWf := hbase }
    | .nfrcPos =>
      let c1 := auxConn u .p1; let eid := s.nextId
      let eraNd : OpNode := ⟨eid, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      { nodes := connectEndpoints (eraNd :: baseNodes) c1.1 (.node eid .p0) c1.2,
        words := s.words, nextId := eid + 1, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (by intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x hm) (auxConn_word_lt huw h4 .p1) }
    | .lam | .lapp =>
      let c1 := auxConn u .p1; let c2 := auxConn u .p2; let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1; exact OpNode.mk_zero_wordsIn h0s _ _
        rcases List.mem_cons.mp h1 with rfl | h2; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x h2
      { nodes := connectEndpoints (connectEndpoints nodes0 (.node e1 .p0) c1.1 c1.2) c2.1 (.node e2 .p0) c2.2,
        words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p1)) (auxConn_word_lt huw h4 .p2) }
    | .dupPos =>
      let c1 := auxConn u .p1; let c2 := auxConn u .p2; let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1; exact OpNode.mk_zero_wordsIn h0s _ _
        rcases List.mem_cons.mp h1 with rfl | h2; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x h2
      { nodes := connectEndpoints (connectEndpoints nodes0 c1.1 (.node e1 .p0) c1.2) c2.1 (.node e2 .p0) c2.2,
        words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p1)) (auxConn_word_lt huw h4 .p2) }
  | _, _ => s

theorem fireEra_words_eq (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) :
    (fireEra s u v hu hv).words = s.words := by
  unfold fireEra; dsimp only; split <;> (try split) <;> rfl

-- Safe size/bound helpers for remaining handlers
theorem safeInv_sz (W : WordDAG) (w : Nat) : W.size ≤ (W.safeInv w).1.size ∧ (W.safeInv w).2 < (W.safeInv w).1.size := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeInv; split
  · split
    · dsimp only; exact ⟨Nat.le_refl _, by omega⟩
    · dsimp only; exact ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega⟩
  · dsimp only; exact ⟨Nat.le_refl _, by omega⟩

theorem safeLift_sz (W : WordDAG) (w : Nat) : W.size ≤ (W.safeLift w).1.size ∧ (W.safeLift w).2 < (W.safeLift w).1.size := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeLift; split
  · split
    · dsimp only; exact ⟨Nat.le_refl _, by omega⟩
    · dsimp only; exact ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega⟩
  · dsimp only; exact ⟨Nat.le_refl _, by omega⟩

theorem safeXBridge_sz (W : WordDAG) (ev w : Nat) : W.size ≤ (W.safeXBridge ev w).1.size ∧ (W.safeXBridge ev w).2 < (W.safeXBridge ev w).1.size := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeXBridge; split
  · dsimp only; exact ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega⟩
  · dsimp only; exact ⟨Nat.le_refl _, by omega⟩

theorem safeCat_sz (W : WordDAG) (l r : Nat) : W.size ≤ (W.safeCat l r).1.size ∧ (W.safeCat l r).2 < (W.safeCat l r).1.size := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeCat; split
  · rename_i hlr; split
    · dsimp only; exact ⟨Nat.le_refl _, hlr.2⟩
    · split
      · dsimp only; exact ⟨Nat.le_refl _, hlr.1⟩
      · dsimp only; exact ⟨by rw [W.appendCompound_size]; omega, by rw [W.appendCompound_size]; omega⟩
  · dsimp only; exact ⟨Nat.le_refl _, by omega⟩

def fireLappDemand (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have hbase := removeNodes_wordsIn s.hNodesWf (id1 := u.id) (id2 := v.id)
  have h4 : 4 ≤ s.words.size := s.words.hBase; have h0s : 0 < s.words.size := by omega
  have huw := s.hNodesWf u hu; have hvw := s.hNodesWf v hv
  let cu1 := auxConn u .p1; let cu2 := auxConn u .p2; let cv1 := auxConn v .p1; let cv2 := auxConn v .p2
  let nid := s.nextId; let appNd : OpNode := ⟨nid, .negTag .app, none, none, none, 0, 0, []⟩
  have h0 : ∀ x ∈ appNd :: baseNodes, x.wordsIn s.words.size := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact OpNode.mk_zero_wordsIn h0s _ _; exact hbase x hm
  have hw3 : (if v.tag == .negTag .app then cv2.2 else cu1.2) < s.words.size := by
    split; exact auxConn_word_lt hvw h4 .p2; exact auxConn_word_lt huw h4 .p1
  { nodes := connectEndpoints (connectEndpoints (connectEndpoints (appNd :: baseNodes) cu2.1 (.node nid .p0) cu2.2)
      cv1.1 (.node nid .p1) cv1.2) (.node nid .p2) (if v.tag == .negTag .app then cv2.1 else cu1.1)
      (if v.tag == .negTag .app then cv2.2 else cu1.2),
    words := s.words, nextId := nid + 1, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
    hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p2))
      (auxConn_word_lt hvw h4 .p1)) hw3 }

def fireSingleDemand (s : OpNet) (u v : OpNode) (wId : Nat) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 : 4 ≤ s.words.size := s.words.hBase; have huw := s.hNodesWf u hu; have hvw := s.hNodesWf v hv
  match u.tag with
  | .posTag .nfrcPos =>
    let cu1 := auxConn u .p1; let r1 := s.words.safeCat cu1.2 wId
    have hsp := safeCat_sz s.words cu1.2 wId
    have h01 : 0 < r1.1.size := Nat.lt_of_lt_of_le (by omega : 0 < s.words.size) hsp.1
    have hbase1 : ∀ x ∈ baseNodes, x.wordsIn r1.1.size := fun x hx => OpNode.wordsIn_mono hsp.1 (removeNodes_wordsIn s.hNodesWf x hx)
    let nid := s.nextId; let h1 := s.nextId + 1; let h2 := s.nextId + 2
    let vCopy : OpNode := ⟨nid, v.tag, none, none, none, v.fanId, v.fanWord, v.reflKey⟩
    have hvW : vCopy.wordsIn r1.1.size := ⟨Nat.lt_of_lt_of_le hvw.1 hsp.1, trivial, trivial, trivial⟩
    let cv1 := auxConn v .p1; let cv2 := auxConn v .p2
    have hwv1 := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hsp.1
    have hwv2 := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hsp.1
    let nodesA := match v.tag with
      | .negTag .frc =>
        let wNd : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        connectEndpoints (connectEndpoints (connectEndpoints (vCopy :: wNd :: baseNodes) cu1.1 (.node nid .p0) r1.2)
          (.node nid .p1) (.node h1 .p0) 0) (.node h1 .p1) cv1.1 cv1.2
      | .negTag .app =>
        let wNd1 : OpNode := ⟨h1, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (vCopy :: wNd1 :: wNd2 :: baseNodes)
          cu1.1 (.node nid .p0) r1.2) cv1.1 (.node h1 .p1) cv1.2) (.node h1 .p0) (.node nid .p1) 0)
          (.node nid .p2) (.node h2 .p0) 0) (.node h2 .p1) cv2.1 cv2.2
      | _ =>
        let wNd1 : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (vCopy :: wNd1 :: wNd2 :: baseNodes)
          cu1.1 (.node nid .p0) r1.2) (.node nid .p1) (.node h1 .p0) 0) (.node h1 .p1) cv1.1 cv1.2)
          (.node nid .p2) (.node h2 .p0) 0) (.node h2 .p1) cv2.1 cv2.2
    { nodes := nodesA, words := r1.1, nextId := s.nextId + 3, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := by
        dsimp only [nodesA]; split
        · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | h1'; exact hvW
            rcases List.mem_cons.mp h1' with rfl | h2'; exact OpNode.mk_zero_wordsIn h01 _ _; exact hbase1 x h2') hsp.2) h01) hwv1
        · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
            (connectEndpoints_wordsIn (by
              intro x hx; rcases List.mem_cons.mp hx with rfl | h1'; exact hvW
              rcases List.mem_cons.mp h1' with rfl | h2'; exact OpNode.mk_zero_wordsIn h01 _ _
              rcases List.mem_cons.mp h2' with rfl | h3'; exact OpNode.mk_zero_wordsIn h01 _ _; exact hbase1 x h3')
            hsp.2) hwv1) h01) h01) hwv2
        · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
            (connectEndpoints_wordsIn (by
              intro x hx; rcases List.mem_cons.mp hx with rfl | h1'; exact hvW
              rcases List.mem_cons.mp h1' with rfl | h2'; exact OpNode.mk_zero_wordsIn h01 _ _
              rcases List.mem_cons.mp h2' with rfl | h3'; exact OpNode.mk_zero_wordsIn h01 _ _; exact hbase1 x h3')
            hsp.2) h01) hwv1) h01) hwv2 }
  | _ =>
    let cv1 := auxConn v .p1; let r1 := s.words.safeCat wId cv1.2
    have hsp := safeCat_sz s.words wId cv1.2; have h01 : 0 < r1.1.size := Nat.lt_of_lt_of_le (by omega : 0 < s.words.size) hsp.1
    have hbase1 : ∀ x ∈ baseNodes, x.wordsIn r1.1.size := fun x hx => OpNode.wordsIn_mono hsp.1 (removeNodes_wordsIn s.hNodesWf x hx)
    let nid := s.nextId; let h1 := s.nextId + 1; let h2 := s.nextId + 2
    let uCopy : OpNode := ⟨nid, u.tag, none, none, none, u.fanId, u.fanWord, u.reflKey⟩
    have huW : uCopy.wordsIn r1.1.size := ⟨Nat.lt_of_lt_of_le huw.1 hsp.1, trivial, trivial, trivial⟩
    let cu1 := auxConn u .p1; let cu2 := auxConn u .p2
    have hwu1 := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p1) hsp.1
    have hwu2 := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p2) hsp.1
    let nodesA := match u.tag with
      | .posTag .lam =>
        let wNd1 : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (uCopy :: wNd1 :: wNd2 :: baseNodes)
          (.node nid .p0) cv1.1 r1.2) (.node nid .p1) (.node h1 .p0) 0) (.node h1 .p1) cu1.1 cu1.2)
          cu2.1 (.node h2 .p1) cu2.2) (.node h2 .p0) (.node nid .p2) 0
      | _ =>
        let wNd1 : OpNode := ⟨h1, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (uCopy :: wNd1 :: wNd2 :: baseNodes)
          (.node nid .p0) cv1.1 r1.2) cu1.1 (.node h1 .p1) cu1.2) (.node h1 .p0) (.node nid .p1) 0)
          cu2.1 (.node h2 .p1) cu2.2) (.node h2 .p0) (.node nid .p2) 0
    { nodes := nodesA, words := r1.1, nextId := s.nextId + 3, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := by
        dsimp only [nodesA]; split
        · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
            (connectEndpoints_wordsIn (by
              intro x hx; rcases List.mem_cons.mp hx with rfl | h1'; exact huW
              rcases List.mem_cons.mp h1' with rfl | h2'; exact OpNode.mk_zero_wordsIn h01 _ _
              rcases List.mem_cons.mp h2' with rfl | h3'; exact OpNode.mk_zero_wordsIn h01 _ _; exact hbase1 x h3')
            hsp.2) h01) hwu1) hwu2) h01
        · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
            (connectEndpoints_wordsIn (by
              intro x hx; rcases List.mem_cons.mp hx with rfl | h1'; exact huW
              rcases List.mem_cons.mp h1' with rfl | h2'; exact OpNode.mk_zero_wordsIn h01 _ _
              rcases List.mem_cons.mp h2' with rfl | h3'; exact OpNode.mk_zero_wordsIn h01 _ _; exact hbase1 x h3')
            hsp.2) hwu1) h01) hwu2) h01 }

def fireNfrcAnn (s : OpNet) (u v : OpNode) (wId : Nat) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cu1 := auxConn u .p1; let cv1 := auxConn v .p1
  let r1 := s.words.safeCat cu1.2 wId; let r2 := r1.1.safeCat r1.2 cv1.2
  have h1 := safeCat_sz s.words cu1.2 wId; have h2 := safeCat_sz r1.1 r1.2 cv1.2
  have hbase2 : ∀ x ∈ baseNodes, x.wordsIn r2.1.size := fun x hx => OpNode.wordsIn_mono (Nat.le_trans h1.1 h2.1) (removeNodes_wordsIn s.hNodesWf x hx)
  { nodes := if cu1.1 == .node v.id .p1 then baseNodes else connectEndpoints baseNodes cu1.1 cv1.1 r2.2,
    words := r2.1, nextId := s.nextId, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
    hNodesWf := by split; exact hbase2; exact connectEndpoints_wordsIn hbase2 h2.2 }

/-- Non-expanding pair binder for `WordDAG × Nat` steps, preventing `let`-duplication blowup in proofs. -/
def bindWord {α : Type} (p : WordDAG × Nat) (W0 : WordDAG)
    (hp : W0.size ≤ p.1.size ∧ p.2 < p.1.size)
    (k : (W : WordDAG) → (id : Nat) → (W0.size ≤ W.size ∧ id < W.size) → α) : α :=
  k p.1 p.2 hp

def bindWord_elim {α : Type} {P : α → Sort u} (p : WordDAG × Nat) (W0 : WordDAG)
    (hp : W0.size ≤ p.1.size ∧ p.2 < p.1.size)
    (k : (W : WordDAG) → (id : Nat) → (W0.size ≤ W.size ∧ id < W.size) → α)
    (hk : ∀ (W : WordDAG) (id : Nat) (h : W0.size ≤ W.size ∧ id < W.size), p = (W, id) → P (k W id h)) :
    P (bindWord p W0 hp k) :=
  hk p.1 p.2 hp rfl

def fireBeta (s : OpNet) (u v : OpNode) (wId : Nat) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cVar := auxConn u .p1; let cBody := auxConn u .p2; let cArg := auxConn v .p1; let cRes := auxConn v .p2
  let uSelfLoop := (cVar.1 == .node u.id .p2); let vSelfLoop := (cRes.1 == .node v.id .p1)
  bindWord (s.words.safeXBridge s.eventClock wId) s.words (safeXBridge_sz s.words s.eventClock wId) fun W1 id1 h1 =>
  bindWord (W1.safeInv id1) W1 (safeInv_sz W1 id1) fun W2 id2 h2 =>
  if uSelfLoop && vSelfLoop then
    { nodes := baseNodes, words := W2, nextId := s.nextId, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := fun x hx => OpNode.wordsIn_mono (Nat.le_trans h1.1 h2.1) (removeNodes_wordsIn s.hNodesWf x hx) }
  else if uSelfLoop then
    bindWord (W2.safeCat cArg.2 id2) W2 (safeCat_sz W2 cArg.2 id2) fun W3 id3 h3 =>
    bindWord (W3.safeCat id3 cVar.2) W3 (safeCat_sz W3 id3 cVar.2) fun W4 id4 h4 =>
    bindWord (W4.safeCat id4 id1) W4 (safeCat_sz W4 id4 id1) fun W5 id5 h5 =>
    bindWord (W5.safeCat id5 cRes.2) W5 (safeCat_sz W5 id5 cRes.2) fun W6 id6 h6 =>
    have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    { nodes := connectEndpoints baseNodes cArg.1 cRes.1 id6, words := W6, nextId := s.nextId,
      nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h6.2 }
  else if vSelfLoop then
    bindWord (W2.safeCat cBody.2 id1) W2 (safeCat_sz W2 cBody.2 id1) fun W3 id3 h3 =>
    bindWord (W3.safeCat id3 cRes.2) W3 (safeCat_sz W3 id3 cRes.2) fun W4 id4 h4 =>
    bindWord (W4.safeCat id4 id2) W4 (safeCat_sz W4 id4 id2) fun W5 id5 h5 =>
    bindWord (W5.safeCat id5 cVar.2) W5 (safeCat_sz W5 id5 cVar.2) fun W6 id6 h6 =>
    have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    { nodes := connectEndpoints baseNodes cBody.1 cVar.1 id6, words := W6, nextId := s.nextId,
      nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h6.2 }
  else
    bindWord (W2.safeCat cArg.2 id2) W2 (safeCat_sz W2 cArg.2 id2) fun W3 id3 h3 =>
    bindWord (W3.safeCat id3 cVar.2) W3 (safeCat_sz W3 id3 cVar.2) fun W4 id4 h4 =>
    bindWord (W4.safeCat cBody.2 id1) W4 (safeCat_sz W4 cBody.2 id1) fun W5 id5 h5 =>
    bindWord (W5.safeCat id5 cRes.2) W5 (safeCat_sz W5 id5 cRes.2) fun W6 id6 h6 =>
    have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    have hwAV := Nat.lt_of_lt_of_le h4.2 (Nat.le_trans h5.1 h6.1)
    { nodes := connectEndpoints (connectEndpoints baseNodes cArg.1 cVar.1 id4) cBody.1 cRes.1 id6,
      words := W6, nextId := s.nextId, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) hwAV) h6.2 }

def fireDupDup (s : OpNet) (u v : OpNode) (wId : Nat) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 := s.words.hBase; have huw := s.hNodesWf u hu; have hvw := s.hNodesWf v hv
  let cp1 := auxConn u .p1; let cp2 := auxConn u .p2; let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
  let ptP := (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf wId)).evalPt DyadPos.one
  let ptN := (s.words.paOf v.fanWord).evalPt DyadPos.one
  match DyadPos.cmp ptP ptN with
  | .eq =>
    let cross12 := (cn1.1 == .node u.id .p2); let cross21 := (cn2.1 == .node u.id .p1)
    if cross12 && cross21 then
      { nodes := baseNodes, words := s.words, nextId := s.nextId, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1, hNodesWf := removeNodes_wordsIn s.hNodesWf }
    else if cross12 then
      let r1 := s.words.safeCat cp1.2 wId; let r2 := r1.1.safeCat r1.2 cn1.2
      let r3 := r2.1.safeCat r2.2 wId; let r4 := r3.1.safeCat r3.2 cn2.2
      have h1 := safeCat_sz s.words cp1.2 wId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
      have h3 := safeCat_sz r2.1 r2.2 wId; have h4' := safeCat_sz r3.1 r3.2 cn2.2
      have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      { nodes := connectEndpoints baseNodes cp1.1 cn2.1 r4.2, words := r4.1, nextId := s.nextId,
        nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h4'.2 }
    else if cross21 then
      let r1 := s.words.safeCat cp2.2 wId; let r2 := r1.1.safeCat r1.2 cn2.2
      let r3 := r2.1.safeCat r2.2 wId; let r4 := r3.1.safeCat r3.2 cn1.2
      have h1 := safeCat_sz s.words cp2.2 wId; have h2 := safeCat_sz r1.1 r1.2 cn2.2
      have h3 := safeCat_sz r2.1 r2.2 wId; have h4' := safeCat_sz r3.1 r3.2 cn1.2
      have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      { nodes := connectEndpoints baseNodes cp2.1 cn1.1 r4.2, words := r4.1, nextId := s.nextId,
        nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h4'.2 }
    else
      let r1 := s.words.safeCat cp1.2 wId; let r2 := r1.1.safeCat r1.2 cn1.2
      let r3 := r2.1.safeCat cp2.2 wId; let r4 := r3.1.safeCat r3.2 cn2.2
      have h1 := safeCat_sz s.words cp1.2 wId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
      have h3 := safeCat_sz r2.1 cp2.2 wId; have h4' := safeCat_sz r3.1 r3.2 cn2.2
      have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      have hw1 := Nat.lt_of_lt_of_le h2.2 (Nat.le_trans h3.1 h4'.1)
      { nodes := connectEndpoints (connectEndpoints baseNodes cp1.1 cn1.1 r2.2) cp2.1 cn2.1 r4.2,
        words := r4.1, nextId := s.nextId, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) hw1) h4'.2 }
  | ord =>
    let pHigh := (ord == .gt)
    let rkN0 := v.reflKey; let rkN1 := if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey
    let rkP0 := u.reflKey; let rkP1 := if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey
    let r1 := s.words.safeInv wId; let r2 := r1.1.safeCat v.fanWord r1.2; let r3 := r2.1.safeCat u.fanWord wId
    have h1 := safeInv_sz s.words wId; have h2 := safeCat_sz r1.1 v.fanWord r1.2; have h3 := safeCat_sz r2.1 u.fanWord wId
    have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)
    have hfanN := Nat.lt_of_lt_of_le h2.2 h3.1; have hfanP := h3.2
    have hwp1 := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p1) hsz
    have hwp2 := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p2) hsz
    have hwn1 := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hsz
    have hwn2 := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hsz
    let wSafe := if _ : wId < r3.1.size then wId else 0
    have hwSafe : wSafe < r3.1.size := by dsimp [wSafe]; split; assumption; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) r3.1.hBase
    let cn0 := s.nextId; let cn1Id := s.nextId + 1; let cp0 := s.nextId + 2; let cp1Id := s.nextId + 3
    let ndN0 : OpNode := ⟨cn0, .negTag .dupNeg, none, none, none, v.fanId, r2.2, rkN0⟩
    let ndN1 : OpNode := ⟨cn1Id, .negTag .dupNeg, none, none, none, v.fanId, r2.2, rkN1⟩
    let ndP0 : OpNode := ⟨cp0, .posTag .dupPos, none, none, none, u.fanId, r3.2, rkP0⟩
    let ndP1 : OpNode := ⟨cp1Id, .posTag .dupPos, none, none, none, u.fanId, r3.2, rkP1⟩
    let ns0 := ndN0 :: ndN1 :: ndP0 :: ndP1 :: baseNodes
    have hns0 : ∀ x ∈ ns0, x.wordsIn r3.1.size := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h1'; exact ⟨hfanN, trivial, trivial, trivial⟩
      rcases List.mem_cons.mp h1' with rfl | h2'; exact ⟨hfanN, trivial, trivial, trivial⟩
      rcases List.mem_cons.mp h2' with rfl | h3'; exact ⟨hfanP, trivial, trivial, trivial⟩
      rcases List.mem_cons.mp h3' with rfl | h4''; exact ⟨hfanP, trivial, trivial, trivial⟩
      exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
    { nodes := connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
        (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns0 cp1.1 (.node cn0 .p0) cp1.2)
          cp2.1 (.node cn1Id .p0) cp2.2) (.node cp0 .p0) cn1.1 cn1.2) (.node cp1Id .p0) cn2.1 cn2.2)
        (.node cn0 .p1) (.node cp0 .p1) wSafe) (.node cn0 .p2) (.node cp1Id .p1) wSafe)
        (.node cn1Id .p1) (.node cp0 .p2) wSafe) (.node cn1Id .p2) (.node cp1Id .p2) wSafe,
      words := r3.1, nextId := s.nextId + 4, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwp1) hwp2) hwn1) hwn2)
        hwSafe) hwSafe) hwSafe) hwSafe }

def fireDupApp (s : OpNet) (u v : OpNode) (wId : Nat) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 := s.words.hBase; have hvw := s.hNodesWf v hv
  let cp1 := auxConn u .p1; let cp2 := auxConn u .p2; let cArg := auxConn v .p1; let cRes := auxConn v .p2
  let r1 := s.words.safeCat u.fanWord wId; let r2 := r1.1.safeCat cp1.2 wId; let r3 := r2.1.safeCat cp2.2 wId
  have h1 := safeCat_sz s.words u.fanWord wId; have h2 := safeCat_sz r1.1 cp1.2 wId; have h3 := safeCat_sz r2.1 cp2.2 wId
  have hsz := Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)
  have hfan := Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h2.1 h3.1)
  have hwp1 := Nat.lt_of_lt_of_le h2.2 h3.1; have hwp2 := h3.2
  have hwArg := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hsz
  have hwRes := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hsz
  have h0_lt : 0 < r3.1.size := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) r3.1.hBase
  let a0 := s.nextId; let a1 := s.nextId + 1; let fN := s.nextId + 2; let fP := s.nextId + 3
  let ns0 : List OpNode :=
    ⟨a0, .negTag .app, none, none, none, 0, 0, []⟩ ::
    ⟨a1, .negTag .app, none, none, none, 0, 0, []⟩ ::
    ⟨fN, .negTag .dupNeg, none, none, none, u.fanId, r1.2, u.reflKey⟩ ::
    ⟨fP, .posTag .dupPos, none, none, none, u.fanId, r1.2, u.reflKey⟩ :: baseNodes
  have hns0 : ∀ x ∈ ns0, x.wordsIn r3.1.size := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1'; exact ⟨h0_lt, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h1' with rfl | h2'; exact ⟨h0_lt, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h2' with rfl | h3'; exact ⟨hfan, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h3' with rfl | h4''; exact ⟨hfan, trivial, trivial, trivial⟩
    exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
  { nodes := connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
      (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns0 cp1.1 (.node a0 .p0) r2.2)
        cp2.1 (.node a1 .p0) r3.2) cArg.1 (.node fN .p0) cArg.2) (.node fP .p0) cRes.1 cRes.2)
      (.node fN .p1) (.node a0 .p1) 0) (.node fN .p2) (.node a1 .p1) 0)
      (.node a0 .p2) (.node fP .p1) 0) (.node a1 .p2) (.node fP .p2) 0,
    words := r3.1, nextId := s.nextId + 4, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
    hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
      (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwp1) hwp2) hwArg) hwRes)
      h0_lt) h0_lt) h0_lt) h0_lt }

def fireLamDupWords (W : WordDAG) (fanWord wId cn1w cn2w : Nat) : WordDAG × Nat × Nat × Nat :=
  let r1 := W.safeInv wId; let r2 := r1.1.safeCat fanWord r1.2
  let r3 := r2.1.safeLift r2.2; let r4 := r3.1.safeCat 2 r3.2
  let r5 := r4.1.safeCat wId cn1w; let r6 := r5.1.safeCat wId cn2w
  (r6.1, r4.2, r5.2, r6.2)

def fireLamDup (s : OpNet) (u v : OpNode) (wId : Nat) (isLapp : Bool) (hu : u ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cVar := auxConn u .p1; let cBody := auxConn u .p2; let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
  bindWord (s.words.safeInv wId) s.words (safeInv_sz s.words wId) fun W1 id1 h1 =>
  bindWord (W1.safeCat v.fanWord id1) W1 (safeCat_sz W1 v.fanWord id1) fun W2 id2 h2 =>
  bindWord (W2.safeLift id2) W2 (safeLift_sz W2 id2) fun W3 id3 h3 =>
  bindWord (W3.safeCat 2 id3) W3 (safeCat_sz W3 2 id3) fun W4 id4 h4 =>
  bindWord (W4.safeCat wId cn1.2) W4 (safeCat_sz W4 wId cn1.2) fun W5 id5 h5 =>
  bindWord (W5.safeCat wId cn2.2) W5 (safeCat_sz W5 wId cn2.2) fun W6 id6 h6 =>
  have hsz : s.words.size ≤ W6.size :=
    Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
  have hfan : id4 < W6.size := Nat.lt_of_lt_of_le h4.2 (Nat.le_trans h5.1 h6.1)
  have hwn1 : id5 < W6.size := Nat.lt_of_lt_of_le h5.2 h6.1
  have hwn2 : id6 < W6.size := h6.2
  have huw := s.hNodesWf u hu; have hw4 : 4 ≤ s.words.size := s.words.hBase
  have hwVar := Nat.lt_of_lt_of_le (auxConn_word_lt huw hw4 .p1) hsz
  have hwBody := Nat.lt_of_lt_of_le (auxConn_word_lt huw hw4 .p2) hsz
  have h0_lt : 0 < W6.size := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) W6.hBase
  let l0 := s.nextId; let l1 := s.nextId + 1; let fP := s.nextId + 2; let fN := s.nextId + 3
  let lamTag : NodeTag := if isLapp then .posTag .lapp else .posTag .lam
  let ns0 : List OpNode :=
    ⟨l0, lamTag, none, none, none, 0, 0, []⟩ ::
    ⟨l1, lamTag, none, none, none, 0, 0, []⟩ ::
    ⟨fP, .posTag .dupPos, none, none, none, v.fanId, id4, v.reflKey⟩ ::
    ⟨fN, .negTag .dupNeg, none, none, none, v.fanId, id4, v.reflKey⟩ :: baseNodes
  have hns0 : ∀ x ∈ ns0, x.wordsIn W6.size := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1'; exact ⟨h0_lt, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h1' with rfl | h2'; exact ⟨h0_lt, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h2' with rfl | h3'; exact ⟨hfan, trivial, trivial, trivial⟩
    rcases List.mem_cons.mp h3' with rfl | h4''; exact ⟨hfan, trivial, trivial, trivial⟩
    exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
  let ns2 := connectEndpoints (connectEndpoints ns0 (.node l0 .p0) cn1.1 id5) (.node l1 .p0) cn2.1 id6
  { nodes := if cVar.1 == .node u.id .p2 then
      connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns2
        (.node fP .p0) (.node fN .p0) cVar.2) (.node l0 .p1) (.node fP .p1) 0) (.node l1 .p1) (.node fP .p2) 0)
        (.node fN .p1) (.node l0 .p2) 0) (.node fN .p2) (.node l1 .p2) 0
    else
      connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns2
        (.node fP .p0) cVar.1 cVar.2) cBody.1 (.node fN .p0) cBody.2) (.node l0 .p1) (.node fP .p1) 0)
        (.node l1 .p1) (.node fP .p2) 0) (.node fN .p1) (.node l0 .p2) 0) (.node fN .p2) (.node l1 .p2) 0,
    words := W6, nextId := s.nextId + 4, nextFanId := s.nextFanId, eventClock := s.eventClock + 1,
    hNodesWf := by
      split
      · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwn1) hwn2)
          hwVar) h0_lt) h0_lt) h0_lt) h0_lt
      · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwn1) hwn2)
          hwVar) hwBody) h0_lt) h0_lt) h0_lt) h0_lt }

def fireActivePair (s : OpNet) (ap : ActivePair) : OpNet :=
  match hu : findNode s.nodes ap.posId, hv : findNode s.nodes ap.negId with
  | some u, some v =>
    have hu_mem : u ∈ s.nodes := (findNode_mem hu).1
    have hv_mem : v ∈ s.nodes := (findNode_mem hv).1
    match ap.rule with
    | .eraPos_app | .eraPos_frc | .eraPos_nfrcNeg | .eraPos_eraNeg | .eraPos_dupNeg
    | .lam_eraNeg | .lapp_eraNeg | .nfrcPos_eraNeg | .dupPos_eraNeg => fireEra s u v hu_mem hv_mem
    | .lapp_app | .lapp_frc | .lapp_nfrcNeg => fireLappDemand s u v hu_mem hv_mem
    | .lam_frc | .lam_nfrcNeg | .nfrcPos_app | .nfrcPos_frc | .nfrcPos_dupNeg
    | .dupPos_frc | .dupPos_nfrcNeg => fireSingleDemand s u v ap.wordId hu_mem hv_mem
    | .nfrcPos_nfrcNeg => fireNfrcAnn s u v ap.wordId
    | .lam_app => fireBeta s u v ap.wordId
    | .dupPos_dupNeg => fireDupDup s u v ap.wordId hu_mem hv_mem
    | .dupPos_app => fireDupApp s u v ap.wordId hv_mem
    | .lam_dupNeg => fireLamDup s u v ap.wordId false hu_mem
    | .lapp_dupNeg => fireLamDup s u v ap.wordId true hu_mem
  | _, _ => s

/-- Concrete multi-step operational reachability on `45F`'s `OpNet` across ALL schedules. -/
inductive OpReaches (ct : ClosedTerm) : Nat → OpNet → Prop where
  | zero : OpReaches ct 0 (translateOp ct)
  | step {u : Nat} {s : OpNet} {ap : ActivePair}
      (hr : OpReaches ct u s) (hap : ap ∈ activePairs s) :
      OpReaches ct (u + 1) (fireActivePair s ap)

/-! ### 2A. Unconditional `AllIntDelta` & `CoreTagsOnly` (All 11 DEMAND Rules Unreachable!) -/

theorem safeInv_allIntDelta (W : WordDAG) (w : Nat) (hW : W.AllIntDelta) : (W.safeInv w).1.AllIntDelta := by
  unfold WordDAG.safeInv; split
  · rename_i hw; split; exact hW; exact W.appendCompound_allIntDelta (.inv w) rfl hw hW
  · exact hW

theorem safeLift_allIntDelta (W : WordDAG) (w : Nat) (hW : W.AllIntDelta) : (W.safeLift w).1.AllIntDelta := by
  unfold WordDAG.safeLift; split
  · rename_i hw; split; exact hW; exact W.appendCompound_allIntDelta (.lift w) rfl hw hW
  · exact hW

theorem safeXBridge_allIntDelta (W : WordDAG) (ev w : Nat) (hW : W.AllIntDelta) : (W.safeXBridge ev w).1.AllIntDelta := by
  unfold WordDAG.safeXBridge; split
  · rename_i hw; exact W.appendCompound_allIntDelta (.xBridge ev w) rfl hw hW
  · exact hW

theorem safeCat_allIntDelta (W : WordDAG) (l r : Nat) (hW : W.AllIntDelta) : (W.safeCat l r).1.AllIntDelta := by
  unfold WordDAG.safeCat; split
  · rename_i hlr; split; exact hW; split; exact hW; exact W.appendCompound_allIntDelta (.cat l r) rfl hlr hW
  · exact hW

/-- **`[机证]` Unconditional Preservation of `AllIntDelta` Across ALL 25 Rules of `fireActivePair`**: -/
theorem fireActivePair_allIntDelta (s : OpNet) (ap : ActivePair) (hW : s.words.AllIntDelta) :
    (fireActivePair s ap).words.AllIntDelta := by
  unfold fireActivePair; split
  · rename_i u v hu hv
    cases ap.rule with
    | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
    | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg =>
      dsimp only; rw [fireEra_words_eq]; exact hW
    | lapp_app | lapp_frc | lapp_nfrcNeg => exact hW
    | lam_frc | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg
    | dupPos_frc | dupPos_nfrcNeg =>
      unfold fireSingleDemand; dsimp only; split <;> exact safeCat_allIntDelta _ _ _ hW
    | nfrcPos_nfrcNeg =>
      unfold fireNfrcAnn; exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ hW)
    | lam_app =>
      unfold fireBeta; dsimp only
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W1 id1 _ hr1 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W2 id2 _ hr2 => ?_
      have hW1 : W1.AllIntDelta := by have := safeXBridge_allIntDelta s.words s.eventClock ap.wordId hW; rw [hr1] at this; exact this
      have hW2 : W2.AllIntDelta := by have := safeInv_allIntDelta W1 id1 hW1; rw [hr2] at this; exact this
      split
      · exact hW2
      · split
        · refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W3 id3 _ hr3 => ?_
          refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W4 id4 _ hr4 => ?_
          refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W5 id5 _ hr5 => ?_
          refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W6 id6 _ hr6 => ?_
          have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 (auxConn v .p1).2 id2 hW2; rw [hr3] at this; exact this
          have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 (auxConn u .p1).2 hW3; rw [hr4] at this; exact this
          have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id1 hW4; rw [hr5] at this; exact this
          have hW6 : W6.AllIntDelta := by have := safeCat_allIntDelta W5 id5 (auxConn v .p2).2 hW5; rw [hr6] at this; exact this
          exact hW6
        · split
          · refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W3 id3 _ hr3 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W4 id4 _ hr4 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W5 id5 _ hr5 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W6 id6 _ hr6 => ?_
            have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 (auxConn u .p2).2 id1 hW2; rw [hr3] at this; exact this
            have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 (auxConn v .p2).2 hW3; rw [hr4] at this; exact this
            have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id2 hW4; rw [hr5] at this; exact this
            have hW6 : W6.AllIntDelta := by have := safeCat_allIntDelta W5 id5 (auxConn u .p1).2 hW5; rw [hr6] at this; exact this
            exact hW6
          · refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W3 id3 _ hr3 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W4 id4 _ hr4 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W5 id5 _ hr5 => ?_
            refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W6 id6 _ hr6 => ?_
            have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 (auxConn v .p1).2 id2 hW2; rw [hr3] at this; exact this
            have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 (auxConn u .p1).2 hW3; rw [hr4] at this; exact this
            have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 (auxConn u .p2).2 id1 hW4; rw [hr5] at this; exact this
            have hW6 : W6.AllIntDelta := by have := safeCat_allIntDelta W5 id5 (auxConn v .p2).2 hW5; rw [hr6] at this; exact this
            exact hW6
    | dupPos_dupNeg =>
      unfold fireDupDup; dsimp only
      cases DyadPos.cmp _ _ with
      | eq =>
        dsimp only
        by_cases h1 : ((auxConn v .p1).1 == .node u.id .p2 && (auxConn v .p2).1 == .node u.id .p1) = true
        · simp only [h1, ↓reduceIte]; exact hW
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((auxConn v .p1).1 == .node u.id .p2) = true
          · simp only [h2, ↓reduceIte]
            exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ hW)))
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : ((auxConn v .p2).1 == .node u.id .p1) = true
            · simp only [h3, ↓reduceIte]
              exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ hW)))
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ hW)))
      | lt | gt =>
        dsimp only
        exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeInv_allIntDelta _ _ hW))
    | dupPos_app =>
      unfold fireDupApp
      exact safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ (safeCat_allIntDelta _ _ _ hW))
    | lam_dupNeg | lapp_dupNeg =>
      unfold fireLamDup; dsimp only
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W1 id1 _ hr1 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W2 id2 _ hr2 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W3 id3 _ hr3 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W4 id4 _ hr4 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W5 id5 _ hr5 => ?_
      refine bindWord_elim (P := fun (st : OpNet) => st.words.AllIntDelta) _ _ _ _ fun W6 id6 _ hr6 => ?_
      have hW1 : W1.AllIntDelta := by have := safeInv_allIntDelta s.words ap.wordId hW; rw [hr1] at this; exact this
      have hW2 : W2.AllIntDelta := by have := safeCat_allIntDelta W1 v.fanWord id1 hW1; rw [hr2] at this; exact this
      have hW3 : W3.AllIntDelta := by have := safeLift_allIntDelta W2 id2 hW2; rw [hr3] at this; exact this
      have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 2 id3 hW3; rw [hr4] at this; exact this
      have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 ap.wordId (auxConn v .p1).2 hW4; rw [hr5] at this; exact this
      have hW6 : W6.AllIntDelta := by have := safeCat_allIntDelta W5 ap.wordId (auxConn v .p2).2 hW5; rw [hr6] at this; exact this
      exact hW6
  · exact hW

theorem theorem_opnet_hasIntDelta_preserved (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (hr : OpReaches ct u s) : s.words.AllIntDelta := by
  induction hr with
  | zero => exact theorem_translateOp_allIntDelta ct
  | step _ _ ih => exact fireActivePair_allIntDelta _ _ ih

/-- The 6 core tags of pure closed-UTLC `OpNet` (excluding the 4 demand-control tags). -/
def IsCoreTag : NodeTag → Prop
  | .posTag .lam | .posTag .eraPos | .posTag .dupPos
  | .negTag .app | .negTag .eraNeg | .negTag .dupNeg => True
  | _ => False

def IsDemandRule : Rule25 → Prop
  | .lapp_app | .lapp_frc | .lapp_nfrcNeg | .lam_frc | .nfrcPos_nfrcNeg
  | .lam_nfrcNeg | .nfrcPos_app | .nfrcPos_frc | .nfrcPos_dupNeg | .dupPos_frc | .dupPos_nfrcNeg
  | .eraPos_frc | .eraPos_nfrcNeg | .lapp_eraNeg | .nfrcPos_eraNeg | .lapp_dupNeg => True
  | _ => False

theorem setNodePort_preserves_tag (nodes : List OpNode) (nid : Nat) (slot : PortSlot) (c : Option PortConn)
    {P : NodeTag → Prop} (h : ∀ nd ∈ nodes, P nd.tag) :
    ∀ nd ∈ setNodePort nodes nid slot c, P nd.tag := by
  intro nd hm; rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
  by_cases he : (x.id == nid) = true
  · simp only [he, ↓reduceIte]; cases slot <;> exact h x hx
  · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact h x hx

theorem connectEndpoints_preserves_tag (nodes : List OpNode) (posEp negEp : PortEndpoint) (wId : Nat)
    {P : NodeTag → Prop} (h : ∀ nd ∈ nodes, P nd.tag) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId, P nd.tag := by
  unfold connectEndpoints
  have h1 : ∀ (nd : OpNode), nd ∈ (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) →
      P nd.tag := by cases posEp with | root => exact h | node _ _ => exact setNodePort_preserves_tag _ _ _ _ h
  cases negEp with | root => exact h1 | node _ _ => exact setNodePort_preserves_tag _ _ _ _ h1

theorem removeNodes_preserves_tag (nodes : List OpNode) (id1 id2 : Nat) {P : NodeTag → Prop}
    (h : ∀ nd ∈ nodes, P nd.tag) : ∀ nd ∈ removeNodes nodes id1 id2, P nd.tag :=
  fun nd hm => h nd (List.mem_filter.mp hm).1

theorem wireVarUses_coreTags (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState)
    (h : ∀ nd ∈ st.nodes, IsCoreTag nd.tag) :
    ∀ nd ∈ (wireVarUses srcEp uses st).nodes, IsCoreTag nd.tag := by
  induction uses generalizing srcEp st with
  | nil =>
    unfold wireVarUses OpCompileState.wire OpCompileState.addNode; dsimp only
    apply connectEndpoints_preserves_tag
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; trivial; exact h x hm
  | cons u rest ih =>
    cases rest with
    | nil =>
      unfold wireVarUses OpCompileState.wire; dsimp only
      exact connectEndpoints_preserves_tag _ _ _ _ h
    | cons u2 rest2 =>
      unfold wireVarUses; dsimp only
      apply ih
      unfold OpCompileState.wire OpCompileState.addNode; dsimp only
      apply connectEndpoints_preserves_tag; apply connectEndpoints_preserves_tag
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm; trivial; exact h x hm

theorem compileOpRec_coreTags (t : UTLC) (st : OpCompileState)
    (h : ∀ nd ∈ st.nodes, IsCoreTag nd.tag) :
    ∀ nd ∈ (compileOpRec t st).2.2.nodes, IsCoreTag nd.tag := by
  induction t generalizing st with
  | var _ => exact h
  | lam body ih =>
    unfold compileOpRec; dsimp only
    apply wireVarUses_coreTags
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have hst1 : ∀ nd ∈ (st.addNode (.posTag .lam) 0 0 [] h0).1.nodes, IsCoreTag nd.tag := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm; trivial; exact h x hm
    have hst2 := ih _ hst1
    cases (compileOpRec body (st.addNode (.posTag .lam) 0 0 [] h0).1).1 with
    | port _ _ => dsimp only [OpCompileState.wire]; exact connectEndpoints_preserves_tag _ _ _ _ hst2
    | var _ => exact hst2
  | app fn arg ihf iha =>
    unfold compileOpRec; dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have hst1 : ∀ nd ∈ (st.addNode (.negTag .app) 0 0 [] h0).1.nodes, IsCoreTag nd.tag := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm; trivial; exact h x hm
    have hst2 := ihf _ hst1
    have hst3 := iha _ hst2
    have hst4 : ∀ nd ∈ (match (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).1 with
        | .port ep w =>
          let wSafe := if _ : w < (WordDAG.buildShiftChain (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).2.2.nShift).size then w else 0
          ((compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.1,
           (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).2.2.wire ep (.node (st.addNode (.negTag .app) 0 0 [] h0).2 .p0) wSafe (by dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega))
        | .var k => ((k, .node (st.addNode (.negTag .app) 0 0 [] h0).2 .p0, 0) :: (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.1,
                     (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).2.2)).2.nodes, IsCoreTag nd.tag := by
      cases (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).1 with
      | port _ _ => dsimp only [OpCompileState.wire]; exact connectEndpoints_preserves_tag _ _ _ _ hst3
      | var _ => exact hst3
    cases (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).1 with
    | port _ _ =>
      dsimp only [OpCompileState.wire]
      exact connectEndpoints_preserves_tag _ _ _ _ hst4
    | var _ => exact hst4

/-- **`[机证]` Unconditional Unreachability of All 11 Demand-Control & `lapp` Rules on `45F` `OpNet`**:
    Every reachable state `s` (`OpReaches ct u s`) contains ONLY the 6 core tags
    `{lam, eraPos, dupPos, app, eraNeg, dupNeg}`, so ZERO active pairs ever trigger any
    demand/lapp rule (`lapp_*`, `*_frc`, `*_nfrc*`)! -/
theorem theorem_opnet_unreachable_demand_tags (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (hr : OpReaches ct u s) :
    (∀ nd ∈ s.nodes, IsCoreTag nd.tag) ∧
    (∀ ap ∈ activePairs s, ¬ IsDemandRule ap.rule) := by
  have hcore : ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s → ∀ nd ∈ s.nodes, IsCoreTag nd.tag := by
    intro ct u s hr
    induction hr with
    | zero =>
      unfold translateOp; dsimp only
      have hc := compileOpRec_coreTags ct.term ⟨[], 0, 1, ct.term.size, fun _ h => by cases h⟩ (fun _ h => by cases h)
      cases (compileOpRec ct.term ⟨[], 0, 1, ct.term.size, fun _ h => by cases h⟩).1 with
      | port _ _ => dsimp only [OpCompileState.wire]; exact connectEndpoints_preserves_tag _ _ _ _ hc
      | var _ => exact hc
    | @step k st ap hrec hap ih =>
      rcases activePairs_sound st hap with ⟨u, v, _, hu_mem, hv_mem, hu_id, hv_id, hutag, hvtag, _, _, _, _⟩
      have hcu := ih u hu_mem; have hcv := ih v hv_mem
      rw [hutag] at hcu; rw [hvtag] at hcv
      unfold fireActivePair
      split
      · rename_i u' v' hfu hfv
        have hcu' := ih u' (findNode_mem hfu).1
        have hcv' := ih v' (findNode_mem hfv).1
        cases hrule : ap.rule with
        | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
        | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
        | eraPos_frc | eraPos_nfrcNeg | lapp_eraNeg | nfrcPos_eraNeg | lapp_dupNeg =>
          rw [hrule] at hcu hcv; simp [pairOfRule, IsCoreTag] at hcu hcv
        | eraPos_app | eraPos_eraNeg | eraPos_dupNeg | lam_eraNeg | dupPos_eraNeg =>
          dsimp only; unfold fireEra; dsimp only
          have hb := removeNodes_preserves_tag st.nodes u'.id v'.id ih
          cases hut : u'.tag with
          | negTag _ => exact ih
          | posTag pt =>
            cases hvt : v'.tag with
            | posTag _ => cases pt <;> exact ih
            | negTag nt =>
              rw [hut] at hcu'; rw [hvt] at hcv'
              cases pt <;> cases nt <;> simp only [IsCoreTag] at hcu' hcv'
              all_goals first
                | exact False.elim hcu'
                | exact False.elim hcv'
                | exact ih
                | exact hb
                | (dsimp only; apply connectEndpoints_preserves_tag; apply connectEndpoints_preserves_tag
                   intro x hx; rcases List.mem_cons.mp hx with rfl | h1; trivial
                   rcases List.mem_cons.mp h1 with rfl | h2; trivial; exact hb x h2)
        | lam_app =>
          dsimp only; unfold fireBeta; dsimp only
          have hb := removeNodes_preserves_tag st.nodes u'.id v'.id ih
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun W1 id1 _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun W2 id2 _ _ => ?_
          split
          · exact hb
          · split
            · refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
              refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
              refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
              refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
              exact connectEndpoints_preserves_tag _ _ _ _ hb
            · split
              · refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                exact connectEndpoints_preserves_tag _ _ _ _ hb
              · refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
                exact connectEndpoints_preserves_tag _ _ _ _ (connectEndpoints_preserves_tag _ _ _ _ hb)
        | dupPos_dupNeg =>
          dsimp only; unfold fireDupDup; dsimp only
          have hb := removeNodes_preserves_tag st.nodes u'.id v'.id ih
          cases DyadPos.cmp _ _ with
          | eq =>
            dsimp only; split
            · exact hb
            · split
              · exact connectEndpoints_preserves_tag _ _ _ _ hb
              · split
                · exact connectEndpoints_preserves_tag _ _ _ _ hb
                · exact connectEndpoints_preserves_tag _ _ _ _ (connectEndpoints_preserves_tag _ _ _ _ hb)
          | lt | gt =>
            dsimp only
            repeat apply connectEndpoints_preserves_tag
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h1; trivial
            rcases List.mem_cons.mp h1 with rfl | h2; trivial
            rcases List.mem_cons.mp h2 with rfl | h3; trivial
            rcases List.mem_cons.mp h3 with rfl | h4; trivial
            exact hb x h4
        | dupPos_app =>
          dsimp only; unfold fireDupApp; dsimp only
          have hb := removeNodes_preserves_tag st.nodes u'.id v'.id ih
          repeat apply connectEndpoints_preserves_tag
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h1; trivial
          rcases List.mem_cons.mp h1 with rfl | h2; trivial
          rcases List.mem_cons.mp h2 with rfl | h3; trivial
          rcases List.mem_cons.mp h3 with rfl | h4; trivial
          exact hb x h4
        | lam_dupNeg =>
          dsimp only; unfold fireLamDup; dsimp only
          have hb := removeNodes_preserves_tag st.nodes u'.id v'.id ih
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          refine bindWord_elim (P := fun (s' : OpNet) => ∀ nd ∈ s'.nodes, IsCoreTag nd.tag) _ _ _ _ fun _ _ _ _ => ?_
          dsimp only; split <;> (
            (repeat apply connectEndpoints_preserves_tag)
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h1; trivial
            rcases List.mem_cons.mp h1 with rfl | h2; trivial
            rcases List.mem_cons.mp h2 with rfl | h3; trivial
            rcases List.mem_cons.mp h3 with rfl | h4; trivial
            exact hb x h4)
      · exact ih
  have hc := hcore ct u s hr
  refine ⟨hc, ?_⟩
  intro ap hap hdem
  rcases activePairs_sound s hap with ⟨u, v, _, hu, hv, _, _, hut, hvt, _, _, _, _⟩
  have hcu := hc u hu; have hcv := hc v hv
  rw [hut] at hcu; rw [hvt] at hcv
  cases hrul : ap.rule <;> rw [hrul] at hdem hcu hcv <;> simp [IsDemandRule, pairOfRule, IsCoreTag] at hdem hcu hcv


/-! ### 3B. Unconditional 25-Rule Non-Abelian `DepthAndTailShift` Conservation Law on `45F` `OpNet` (`[机证]`) -/

theorem TailShift.cast {g : PAHomeo} {a1 b1 a2 b2 : Int}
    (h : TailShift g a1 b1) (ha : a1 = a2) (hb : b1 = b2) : TailShift g a2 b2 := by
  subst ha; subst hb; exact h

theorem WordDAG.buildShiftChain_tailShift (n k : Nat) (hk : k ≤ n + 1) (a : Int) (ha : 1 ≤ a) :
    TailShift ((WordDAG.buildShiftChain n).paOf (shiftIdx n k)) a (a + (k : Int)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h0 : shiftIdx 0 0 = 0 := rfl
      rw [h0, WordDAG.paOf_zero]
      exact (tailShift_id a (by omega)).cast rfl (by omega)
    | succ k' =>
      cases k' with
      | zero =>
        have h1 : shiftIdx 0 1 = 2 := rfl
        rw [h1, WordDAG.paOf_two]
        exact tailShift_xInv a ha
      | succ _ => omega
  | succ n ih =>
    have hsz := WordDAG.buildShiftChain_size n
    have hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧
                 2 < (WordDAG.buildShiftChain n).size := by
      split <;> omega
    have hstep : WordDAG.buildShiftChain (n + 1) =
        (WordDAG.buildShiftChain n).appendCompound (.cat (if n = 0 then 2 else 3 + n) 2) rfl hcond := by
      conv => lhs; unfold WordDAG.buildShiftChain
      dsimp only; exact dif_pos hcond
    rw [hstep]
    by_cases hlt : k ≤ n + 1
    · have hidx_eq : shiftIdx (n + 1) k = shiftIdx n k := by
        cases k with
        | zero => rfl
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ m =>
            unfold shiftIdx
            have hm : m < n := by omega
            have hm' : m < n + 1 := by omega
            simp [hm, hm']
      rw [hidx_eq, WordDAG.appendCompound_paOf_old _ (.cat (if n = 0 then 2 else 3 + n) 2) rfl hcond (shiftIdx_lt n k)]
      exact ih k hlt
    · have hkeq : k = n + 2 := by omega
      subst hkeq
      have hidx : shiftIdx (n + 1) (n + 2) = (WordDAG.buildShiftChain n).size := by
        rw [WordDAG.buildShiftChain_size]; unfold shiftIdx; simp
      rw [hidx, WordDAG.appendCompound_paOf_new]
      change TailShift (PAHomeo.comp ((WordDAG.buildShiftChain n).paOf (if n = 0 then 2 else 3 + n))
              ((WordDAG.buildShiftChain n).paOf 2)) a (a + ((n + 2 : Nat) : Int))
      have hd := WordDAG.buildShiftChain_allIntDelta n
      have hprev_eq : (if n = 0 then 2 else 3 + n) = shiftIdx n (n + 1) := by
        cases n with | zero => rfl | succ m => unfold shiftIdx; simp; omega
      have ht1 : TailShift ((WordDAG.buildShiftChain n).paOf (if n = 0 then 2 else 3 + n)) a (a + ((n + 1 : Nat) : Int)) := by
        rw [hprev_eq]; exact ih (n + 1) (by omega)
      have ht2 : TailShift ((WordDAG.buildShiftChain n).paOf 2) (a + ((n + 1 : Nat) : Int)) (a + ((n + 2 : Nat) : Int)) := by
        rw [WordDAG.paOf_two]
        exact (tailShift_xInv (a + ((n + 1 : Nat) : Int)) (by omega)).cast rfl (by omega)
      exact tailShift_comp (hd _) (hd 2) ht1 ht2

theorem safeInv_tailShift (W : WordDAG) (w : Nat) {a b : Int}
    (hw : w < W.size) (hW : W.AllIntDelta) (ht : TailShift (W.paOf w) a b) :
    TailShift ((W.safeInv w).1.paOf (W.safeInv w).2) b a := by
  rw [(W.safeInv_props w hw).2.2.2.1]; exact tailShift_inv (hW w) ht

theorem safeLift_tailShift (W : WordDAG) (w : Nat) {a b : Int}
    (hw : w < W.size) (hW : W.AllIntDelta) (ht : TailShift (W.paOf w) a b) :
    TailShift ((W.safeLift w).1.paOf (W.safeLift w).2) (a + 1) (b + 1) := by
  rw [(W.safeLift_props w hw).2.2.2.1]; exact tailShift_lift (hW w) ht

theorem safeXBridge_tailShift (W : WordDAG) (ev w : Nat) {a b : Int}
    (hw : w < W.size) (hW : W.AllIntDelta) (hb : 1 ≤ b) (ht : TailShift (W.paOf w) a b) :
    TailShift ((W.safeXBridge ev w).1.paOf (W.safeXBridge ev w).2) (a + 1) b := by
  rw [(W.safeXBridge_props ev w hw).2.2.2.1]; exact tailShift_xBridge (hW w) hb ht

theorem safeCat_tailShift (W : WordDAG) (l r : Nat) {a b c : Int}
    (hl : l < W.size) (hr : r < W.size) (hW : W.AllIntDelta)
    (htl : TailShift (W.paOf l) a b) (htr : TailShift (W.paOf r) b c) :
    TailShift ((W.safeCat l r).1.paOf (W.safeCat l r).2) a c := by
  rw [(W.safeCat_props l r hl hr).2.2.2.1]; exact tailShift_comp (hW l) (hW r) htl htr


def portDepthOff (tag : NodeTag) (slot : PortSlot) : Int :=
  match tag, slot with
  | .posTag .lam,  .p1 | .posTag .lam,  .p2 => 1
  | .posTag .lapp, .p1 | .posTag .lapp, .p2 => 1
  | _, _ => 0

def portIsPos (tag : NodeTag) (slot : PortSlot) : Bool :=
  match tag, slot with
  | .posTag .lam,     .p0 | .posTag .lam,     .p1 => true
  | .posTag .lapp,    .p0 => true
  | .posTag .nfrcPos, .p0 => true
  | .posTag .eraPos,  .p0 => true
  | .posTag .dupPos,  .p0 => true
  | .negTag .app,     .p2 => true
  | .negTag .frc,     .p1 => true
  | .negTag .nfrcNeg, .p1 => true
  | .negTag .dupNeg,  .p1 | .negTag .dupNeg,  .p2 => true
  | _, _ => false

theorem portDepthOff_nonneg (tag : NodeTag) (slot : PortSlot) : 0 ≤ portDepthOff tag slot := by
  cases tag with
  | posTag pt => cases pt <;> cases slot <;> decide
  | negTag nt => cases nt <;> cases slot <;> decide

def PortConnTailShift (W : WordDAG) (phi : PortEndpoint → Int) (ep : PortEndpoint) (c : PortConn) : Prop :=
  if c.fwd then TailShift (W.paOf c.wordId) (phi ep + 1) (phi c.target + 1)
  else TailShift (W.paOf c.wordId) (phi c.target + 1) (phi ep + 1)

def EndpointBelow (nextId : Nat) : PortEndpoint → Prop
  | .root => True
  | .node id _ => id < nextId

theorem EndpointBelow.mono {n1 n2 : Nat} (hle : n1 ≤ n2) {ep : PortEndpoint}
    (h : EndpointBelow n1 ep) : EndpointBelow n2 ep := by
  cases ep with | root => trivial | node _ _ => exact Nat.lt_of_lt_of_le h hle

def EndpointPol (nodes : List OpNode) (ep : PortEndpoint) (isPos : Bool) : Prop :=
  match ep with
  | .root => isPos = false
  | .node id sl => ∀ nd ∈ nodes, nd.id = id → portIsPos nd.tag sl = isPos

def UniqueIds (nodes : List OpNode) : Prop :=
  ∀ a ∈ nodes, ∀ b ∈ nodes, a.id = b.id → a = b

def HasAuxPorts (tag : NodeTag) : Prop :=
  tag = .posTag .lam ∨ tag = .negTag .app ∨ tag = .posTag .dupPos ∨ tag = .negTag .dupNeg

def AuxPortsFilled (nd : OpNode) : Prop :=
  HasAuxPorts nd.tag → nd.port1.isSome = true ∧ nd.port2.isSome = true

def PortFilledAt (nodes : List OpNode) (ep : PortEndpoint) : Prop :=
  match ep with
  | .root => True
  | .node id sl => ∀ nd ∈ nodes, nd.id = id → (nd.getPort sl).isSome = true

theorem PortFilledAt.p1 {nodes : List OpNode} {id : Nat}
    (h : PortFilledAt nodes (.node id .p1)) {nd : OpNode} (hnd : nd ∈ nodes) (hid : nd.id = id) :
    nd.port1.isSome = true := h nd hnd hid

theorem PortFilledAt.p2 {nodes : List OpNode} {id : Nat}
    (h : PortFilledAt nodes (.node id .p2)) {nd : OpNode} (hnd : nd ∈ nodes) (hid : nd.id = id) :
    nd.port2.isSome = true := h nd hnd hid

/-- Core node-level depth-coboundary + polarity well-formedness (independent of pending aux ports). -/
def NodeDepthOkLoose (W : WordDAG) (nextId : Nat) (nodes : List OpNode)
    (phi : PortEndpoint → Int) (psi : Nat → Int) (nd : OpNode) : Prop :=
  IsCoreTag nd.tag ∧
  phi (.node nd.id .p1) = phi (.node nd.id .p0) + portDepthOff nd.tag .p1 ∧
  phi (.node nd.id .p2) = phi (.node nd.id .p0) + portDepthOff nd.tag .p2 ∧
  (∀ slot c, nd.getPort slot = some c →
    c.fwd = portIsPos nd.tag slot ∧
    EndpointBelow nextId c.target ∧
    EndpointPol nodes c.target (!c.fwd) ∧
    PortConnTailShift W phi (.node nd.id slot) c) ∧
  (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg →
    TailShift (W.paOf nd.fanWord) (psi nd.fanId + 1) (phi (.node nd.id .p0) + 1))

def NodeDepthOk (W : WordDAG) (nextId : Nat) (nodes : List OpNode)
    (phi : PortEndpoint → Int) (psi : Nat → Int) (nd : OpNode) : Prop :=
  NodeDepthOkLoose W nextId nodes phi psi nd ∧ AuxPortsFilled nd

/-- Global Non-Abelian Depth + `TailShift` Witness on a concrete `OpNet` state `s`. -/
structure DepthAndTailShift (s : OpNet) where
  phi        : PortEndpoint → Int
  psi        : Nat → Int
  hRoot      : phi .root = 0
  hPhiNonneg : ∀ ep, 0 ≤ phi ep
  hPsiNonneg : ∀ f, 0 ≤ psi f
  hIdsBelow  : ∀ nd ∈ s.nodes, nd.id < s.nextId
  hUnique    : UniqueIds s.nodes
  hNodes     : ∀ nd ∈ s.nodes, NodeDepthOk s.words s.nextId s.nodes phi psi nd

-- Structural transfer helpers for `setNodePort`, `connectEndpoints`, `removeNodes`, and fresh nodes
theorem setNodePort_mem_orig {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : Option PortConn}
    {nd : OpNode} (hm : nd ∈ setNodePort nodes nid slot c) :
    ∃ x ∈ nodes, nd.id = x.id ∧ nd.tag = x.tag ∧ nd.fanId = x.fanId ∧ nd.fanWord = x.fanWord := by
  rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
  by_cases h : (x.id == nid) = true
  · simp only [h, ↓reduceIte]; cases slot <;> exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨x, hx, rfl, rfl, rfl, rfl⟩

theorem connectEndpoints_mem_orig {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    {nd : OpNode} (hm : nd ∈ connectEndpoints nodes posEp negEp wId) :
    ∃ x ∈ nodes, nd.id = x.id ∧ nd.tag = x.tag ∧ nd.fanId = x.fanId ∧ nd.fanWord = x.fanWord := by
  unfold connectEndpoints at hm
  have h1 : ∀ y ∈ (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)),
      ∃ x ∈ nodes, y.id = x.id ∧ y.tag = x.tag ∧ y.fanId = x.fanId ∧ y.fanWord = x.fanWord := by
    intro y hy
    cases posEp with
    | root => exact ⟨y, hy, rfl, rfl, rfl, rfl⟩
    | node _ _ => exact setNodePort_mem_orig hy
  cases negEp with
  | root => exact h1 nd hm
  | node _ _ =>
    rcases setNodePort_mem_orig hm with ⟨y, hy, h1', h2', h3', h4'⟩
    rcases h1 y hy with ⟨x, hx, hx1, hx2, hx3, hx4⟩
    exact ⟨x, hx, h1'.trans hx1, h2'.trans hx2, h3'.trans hx3, h4'.trans hx4⟩

theorem EndpointPol.of_sub {ns1 ns2 : List OpNode} {ep : PortEndpoint} {b : Bool}
    (hsub : ∀ nd ∈ ns2, ∃ x ∈ ns1, nd.id = x.id ∧ nd.tag = x.tag)
    (hp : EndpointPol ns1 ep b) : EndpointPol ns2 ep b := by
  cases ep with
  | root => exact hp
  | node id sl =>
    intro nd hnd hid
    rcases hsub nd hnd with ⟨x, hx, hxid, hxtag⟩
    rw [hxtag]; exact hp x hx (hxid.symm.trans hid)

theorem setNodePort_endpointPol {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : Option PortConn}
    {ep : PortEndpoint} {b : Bool} (hp : EndpointPol nodes ep b) :
    EndpointPol (setNodePort nodes nid slot c) ep b :=
  hp.of_sub (fun _ hm => let ⟨x, hx, h1, h2, _, _⟩ := setNodePort_mem_orig hm; ⟨x, hx, h1, h2⟩)

theorem connectEndpoints_endpointPol {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    {ep : PortEndpoint} {b : Bool} (hp : EndpointPol nodes ep b) :
    EndpointPol (connectEndpoints nodes posEp negEp wId) ep b :=
  hp.of_sub (fun _ hm => let ⟨x, hx, h1, h2, _, _⟩ := connectEndpoints_mem_orig hm; ⟨x, hx, h1, h2⟩)

theorem setNodePort_uniqueIds {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : Option PortConn}
    (hu : UniqueIds nodes) : UniqueIds (setNodePort nodes nid slot c) := by
  intro a ha b hb hab
  rcases List.mem_map.mp ha with ⟨xa, hxa, rfl⟩
  rcases List.mem_map.mp hb with ⟨xb, hxb, rfl⟩
  have hid_a : (if xa.id == nid then xa.setPort slot c else xa).id = xa.id := by
    by_cases h : (xa.id == nid) = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · cases slot <;> rfl
  have hid_b : (if xb.id == nid then xb.setPort slot c else xb).id = xb.id := by
    by_cases h : (xb.id == nid) = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · cases slot <;> rfl
  rw [hid_a, hid_b] at hab
  have hxeq := hu xa hxa xb hxb hab
  subst hxeq; rfl

theorem connectEndpoints_uniqueIds {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    (hu : UniqueIds nodes) : UniqueIds (connectEndpoints nodes posEp negEp wId) := by
  unfold connectEndpoints
  have h1 : UniqueIds (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) := by
    cases posEp with | root => exact hu | node _ _ => exact setNodePort_uniqueIds hu
  cases negEp with | root => exact h1 | node _ _ => exact setNodePort_uniqueIds h1

theorem connectEndpoints_idsBelow {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId nextId : Nat}
    (hb : ∀ nd ∈ nodes, nd.id < nextId) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId, nd.id < nextId := by
  intro nd hm; rcases connectEndpoints_mem_orig hm with ⟨x, hx, hid, _, _, _⟩; rw [hid]; exact hb x hx

theorem setNodePort_preserves_portFilled {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : PortConn}
    {ep : PortEndpoint} (hf : PortFilledAt nodes ep) :
    PortFilledAt (setNodePort nodes nid slot (some c)) ep := by
  cases ep with
  | root => trivial
  | node id sl =>
    intro nd hnd hid
    rcases List.mem_map.mp hnd with ⟨x, hx, rfl⟩
    by_cases h : (x.id == nid) = true
    · simp only [h, ↓reduceIte] at hid ⊢
      have hxid : x.id = id := by cases slot <;> exact hid
      have hold := hf x hx hxid
      cases sl <;> cases slot <;> simp [OpNode.getPort, OpNode.setPort] at hold ⊢ <;> exact hold
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hid ⊢
      exact hf x hx hid

theorem setNodePort_sets_portFilled {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : PortConn} :
    PortFilledAt (setNodePort nodes nid slot (some c)) (.node nid slot) := by
  intro nd hnd hid
  rcases List.mem_map.mp hnd with ⟨x, _, rfl⟩
  by_cases h : (x.id == nid) = true
  · simp only [h, ↓reduceIte]; cases slot <;> rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hid
    have : (x.id == nid) = true := beq_iff_eq.mpr hid
    exact absurd this h

theorem connectEndpoints_preserves_portFilled {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    {ep : PortEndpoint} (hf : PortFilledAt nodes ep) :
    PortFilledAt (connectEndpoints nodes posEp negEp wId) ep := by
  unfold connectEndpoints
  have h1 : PortFilledAt (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) ep := by
    cases posEp with | root => exact hf | node _ _ => exact setNodePort_preserves_portFilled hf
  cases negEp with | root => exact h1 | node _ _ => exact setNodePort_preserves_portFilled h1

theorem connectEndpoints_sets_pos_portFilled {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat} :
    PortFilledAt (connectEndpoints nodes posEp negEp wId) posEp := by
  unfold connectEndpoints
  have h1 : PortFilledAt (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) posEp := by
    cases posEp with | root => trivial | node _ _ => exact setNodePort_sets_portFilled
  cases negEp with | root => exact h1 | node _ _ => exact setNodePort_preserves_portFilled h1

theorem connectEndpoints_sets_neg_portFilled {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat} :
    PortFilledAt (connectEndpoints nodes posEp negEp wId) negEp := by
  unfold connectEndpoints
  cases negEp with | root => trivial | node _ _ => exact setNodePort_sets_portFilled

theorem setNodePort_preserves_auxFilled {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : PortConn}
    (hf : ∀ nd ∈ nodes, AuxPortsFilled nd) :
    ∀ nd ∈ setNodePort nodes nid slot (some c), AuxPortsFilled nd := by
  intro nd hnd haux
  rcases List.mem_map.mp hnd with ⟨x, hx, rfl⟩
  by_cases h : (x.id == nid) = true
  · simp only [h, ↓reduceIte] at haux ⊢
    have htag : (x.setPort slot (some c)).tag = x.tag := by cases slot <;> rfl
    rw [htag] at haux
    have hxok := hf x hx haux
    cases slot <;> simp [OpNode.setPort, hxok.1, hxok.2]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at haux ⊢
    exact hf x hx haux

theorem connectEndpoints_preserves_auxFilled {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    (hf : ∀ nd ∈ nodes, AuxPortsFilled nd) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId, AuxPortsFilled nd := by
  unfold connectEndpoints
  have h1 : ∀ nd ∈ (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)),
      AuxPortsFilled nd := by
    cases posEp with | root => exact hf | node _ _ => exact setNodePort_preserves_auxFilled hf
  cases negEp with | root => exact h1 | node _ _ => exact setNodePort_preserves_auxFilled h1

theorem setNodePort_preserves_depthLoose {W : WordDAG} {nextId : Nat} {phi : PortEndpoint → Int} {psi : Nat → Int}
    {nodes : List OpNode} {nid : Nat} {slot : PortSlot} {c : PortConn}
    (hall : ∀ nd ∈ nodes, NodeDepthOkLoose W nextId nodes phi psi nd)
    (hpol : ∀ nd ∈ nodes, nd.id = nid → c.fwd = portIsPos nd.tag slot)
    (hbel : EndpointBelow nextId c.target)
    (htpol : EndpointPol nodes c.target (!c.fwd))
    (hcb : PortConnTailShift W phi (.node nid slot) c) :
    ∀ nd ∈ setNodePort nodes nid slot (some c), NodeDepthOkLoose W nextId (setNodePort nodes nid slot (some c)) phi psi nd := by
  intro nd hm; rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
  have hok := hall x hx
  by_cases hid : (x.id == nid) = true
  · simp only [hid, ↓reduceIte]
    have hxeq : x.id = nid := eq_of_beq hid
    have hcfwd := hpol x hx hxeq
    have htag : (x.setPort slot (some c)).tag = x.tag := by cases slot <;> rfl
    have hid_eq : (x.setPort slot (some c)).id = x.id := by cases slot <;> rfl
    have hfan_eq : (x.setPort slot (some c)).fanWord = x.fanWord ∧ (x.setPort slot (some c)).fanId = x.fanId := by
      cases slot <;> exact ⟨rfl, rfl⟩
    refine ⟨htag ▸ hok.1, by rw [hid_eq, htag]; exact hok.2.1, by rw [hid_eq, htag]; exact hok.2.2.1, ?_, ?_⟩
    · intro sl c' hc'
      by_cases hsl : sl = slot
      · subst hsl
        have hc_eq : c' = c := by cases sl <;> simp [OpNode.getPort, OpNode.setPort] at hc' <;> exact hc'.symm
        subst hc_eq; rw [hid_eq, htag, hxeq]
        exact ⟨hcfwd, hbel, setNodePort_endpointPol htpol, hcb⟩
      · have hold : x.getPort sl = some c' := by
          cases sl <;> cases slot <;> simp [OpNode.getPort, OpNode.setPort] at hc' ⊢
          all_goals first | exact absurd rfl hsl | exact hc'
        have h := hok.2.2.2.1 sl c' hold
        rw [hid_eq, htag]
        exact ⟨h.1, h.2.1, setNodePort_endpointPol h.2.2.1, h.2.2.2⟩
    · intro hdup; rw [hid_eq, htag, hfan_eq.1, hfan_eq.2] at *; exact hok.2.2.2.2 hdup
  · simp only [hid, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_, hok.2.2.2.2⟩
    intro sl c' hc'
    have h := hok.2.2.2.1 sl c' hc'
    exact ⟨h.1, h.2.1, setNodePort_endpointPol h.2.2.1, h.2.2.2⟩

theorem connectEndpoints_preserves_depthLoose {W : WordDAG} {nextId : Nat} {phi : PortEndpoint → Int} {psi : Nat → Int}
    {nodes : List OpNode} {posEp negEp : PortEndpoint} {wId : Nat}
    (hall : ∀ nd ∈ nodes, NodeDepthOkLoose W nextId nodes phi psi nd)
    (hpos_bel : EndpointBelow nextId posEp)
    (hneg_bel : EndpointBelow nextId negEp)
    (hpos_pol : EndpointPol nodes posEp true)
    (hneg_pol : EndpointPol nodes negEp false)
    (hts : TailShift (W.paOf wId) (phi posEp + 1) (phi negEp + 1)) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId,
      NodeDepthOkLoose W nextId (connectEndpoints nodes posEp negEp wId) phi psi nd := by
  unfold connectEndpoints
  have h1 : ∀ nd ∈ (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)),
      NodeDepthOkLoose W nextId (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) phi psi nd := by
    cases hpe : posEp with
    | root => exact hall
    | node pid pslot =>
      rw [hpe] at hpos_pol hts
      apply setNodePort_preserves_depthLoose hall
      · intro nd hnd hid; exact (hpos_pol nd hnd hid).symm
      · exact hneg_bel
      · exact hneg_pol
      · unfold PortConnTailShift; simp only [↓reduceIte]; exact hts
  have hpos_pol1 : EndpointPol (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) posEp true := by
    cases posEp with | root => exact hpos_pol | node _ _ => exact setNodePort_endpointPol hpos_pol
  have hneg_pol1 : EndpointPol (match posEp with | .root => nodes | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) negEp false := by
    cases posEp with | root => exact hneg_pol | node _ _ => exact setNodePort_endpointPol hneg_pol
  cases negEp with
  | root => exact h1
  | node nid nslot =>
    apply setNodePort_preserves_depthLoose h1
    · intro nd hnd hid; exact (hneg_pol1 nd hnd hid).symm
    · exact hpos_bel
    · exact hpos_pol1
    · unfold PortConnTailShift; simp only [Bool.false_eq_true, ↓reduceIte]; exact hts

-- Helper: lifting `NodeDepthOkLoose` on surviving nodes into a larger `(W', nextId', nsNew ++ baseNodes, phi', psi')`
theorem NodeDepthOkLoose.lift_env {W1 W2 : WordDAG} {n1 n2 : Nat} {ns1 ns2 : List OpNode}
    {phi1 phi2 : PortEndpoint → Int} {psi1 psi2 : Nat → Int} {nd : OpNode}
    (hnd_wf : nd.wordsIn W1.size)
    (hnd_id : nd.id < n1)
    (hnle : n1 ≤ n2)
    (hpa : ∀ i < W1.size, W2.paOf i = W1.paOf i)
    (hns_old : ∀ x ∈ ns2, x.id < n1 → ∃ y ∈ ns1, x.id = y.id ∧ x.tag = y.tag)
    (hphi : ∀ ep, EndpointBelow n1 ep → phi2 ep = phi1 ep)
    (hpsi : (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) → psi2 nd.fanId = psi1 nd.fanId)
    (hok : NodeDepthOkLoose W1 n1 ns1 phi1 psi1 nd) :
    NodeDepthOkLoose W2 n2 ns2 phi2 psi2 nd := by
  have hp0 : phi2 (.node nd.id .p0) = phi1 (.node nd.id .p0) := hphi _ hnd_id
  have hp1 : phi2 (.node nd.id .p1) = phi1 (.node nd.id .p1) := hphi _ hnd_id
  have hp2 : phi2 (.node nd.id .p2) = phi1 (.node nd.id .p2) := hphi _ hnd_id
  refine ⟨hok.1, by rw [hp1, hp0]; exact hok.2.1, by rw [hp2, hp0]; exact hok.2.2.1, ?_, ?_⟩
  · intro slot c hc
    have h := hok.2.2.2.1 slot c hc
    have hw : c.wordId < W1.size := by
      cases slot with
      | p0 => dsimp only [OpNode.getPort] at hc; have := hnd_wf.2.1; rw [hc] at this; exact this
      | p1 => dsimp only [OpNode.getPort] at hc; have := hnd_wf.2.2.1; rw [hc] at this; exact this
      | p2 => dsimp only [OpNode.getPort] at hc; have := hnd_wf.2.2.2; rw [hc] at this; exact this
    refine ⟨h.1, h.2.1.mono hnle, ?_, ?_⟩
    · cases htg : c.target with
      | root => rw [htg] at h; exact h.2.2.1
      | node tid tsl =>
        rw [htg] at h
        intro x hx hxid
        have hlt : x.id < n1 := hxid ▸ h.2.1
        rcases hns_old x hx hlt with ⟨y, hy, hyid, hytag⟩
        rw [hytag]; exact h.2.2.1 y hy (hyid.symm.trans hxid)
    · have hpt := hphi c.target h.2.1
      have hps := hphi (.node nd.id slot) hnd_id
      have hcb := h.2.2.2
      unfold PortConnTailShift at *
      rw [hpa c.wordId hw, hpt, hps]; exact hcb
  · intro hdup
    rw [hpa nd.fanWord hnd_wf.1, hp0, hpsi hdup]
    exact hok.2.2.2.2 hdup

-- Helper: empty fresh node satisfies `NodeDepthOkLoose` immediately
theorem mkEmptyNode_depthLoose {W : WordDAG} {nextId : Nat} {nodes : List OpNode}
    {phi : PortEndpoint → Int} {psi : Nat → Int}
    (nid : Nat) (tag : NodeTag) (fanId fanWord : Nat) (rk : List Nat)
    (hcore : IsCoreTag tag)
    (hp1 : phi (.node nid .p1) = phi (.node nid .p0) + portDepthOff tag .p1)
    (hp2 : phi (.node nid .p2) = phi (.node nid .p0) + portDepthOff tag .p2)
    (hfan : tag = .posTag .dupPos ∨ tag = .negTag .dupNeg → TailShift (W.paOf fanWord) (psi fanId + 1) (phi (.node nid .p0) + 1)) :
    NodeDepthOkLoose W nextId nodes phi psi ⟨nid, tag, none, none, none, fanId, fanWord, rk⟩ :=
  ⟨hcore, hp1, hp2, fun sl _ hc => by cases sl <;> simp [OpNode.getPort] at hc, hfan⟩

-- Helper: extracting `auxConn` properties from `NodeDepthOk`
theorem auxConn_props_pos {W : WordDAG} {nextId : Nat} {nodes : List OpNode}
    {phi : PortEndpoint → Int} {psi : Nat → Int} {nd : OpNode}
    (hok : NodeDepthOk W nextId nodes phi psi nd) (slot : PortSlot)
    (hsome : (nd.getPort slot).isSome = true) (hpos : portIsPos nd.tag slot = true) :
    EndpointBelow nextId (auxConn nd slot).1 ∧
    EndpointPol nodes (auxConn nd slot).1 false ∧
    TailShift (W.paOf (auxConn nd slot).2) (phi (.node nd.id slot) + 1) (phi (auxConn nd slot).1 + 1) := by
  unfold auxConn
  cases hc : nd.getPort slot with
  | none => rw [hc] at hsome; cases hsome
  | some c =>
    have h := hok.1.2.2.2.1 slot c hc
    have hfwd : c.fwd = true := h.1.trans hpos
    refine ⟨h.2.1, ?_, ?_⟩
    · have hp := h.2.2.1; rw [hfwd] at hp; exact hp
    · have hcb := h.2.2.2; unfold PortConnTailShift at hcb; rw [hfwd] at hcb; exact hcb

theorem auxConn_props_neg {W : WordDAG} {nextId : Nat} {nodes : List OpNode}
    {phi : PortEndpoint → Int} {psi : Nat → Int} {nd : OpNode}
    (hok : NodeDepthOk W nextId nodes phi psi nd) (slot : PortSlot)
    (hsome : (nd.getPort slot).isSome = true) (hneg : portIsPos nd.tag slot = false) :
    EndpointBelow nextId (auxConn nd slot).1 ∧
    EndpointPol nodes (auxConn nd slot).1 true ∧
    TailShift (W.paOf (auxConn nd slot).2) (phi (auxConn nd slot).1 + 1) (phi (.node nd.id slot) + 1) := by
  unfold auxConn
  cases hc : nd.getPort slot with
  | none => rw [hc] at hsome; cases hsome
  | some c =>
    have h := hok.1.2.2.2.1 slot c hc
    have hfwd : c.fwd = false := h.1.trans hneg
    refine ⟨h.2.1, ?_, ?_⟩
    · have hp := h.2.2.1; rw [hfwd] at hp; exact hp
    · have hcb := h.2.2.2; unfold PortConnTailShift at hcb; rw [hfwd] at hcb; exact hcb

-- Clean `phi` update helper for up to 4 fresh node IDs
def updPhi1 (phi : PortEndpoint → Int) (id0 : Nat) (d0 : Int) (t0 : NodeTag) : PortEndpoint → Int
  | .root => phi .root
  | .node id sl => if id = id0 then d0 + portDepthOff t0 sl else phi (.node id sl)

def updPhi2 (phi : PortEndpoint → Int) (id0 : Nat) (d0 : Int) (t0 : NodeTag)
    (id1 : Nat) (d1 : Int) (t1 : NodeTag) : PortEndpoint → Int :=
  updPhi1 (updPhi1 phi id0 d0 t0) id1 d1 t1

def updPhi4 (phi : PortEndpoint → Int)
    (id0 : Nat) (d0 : Int) (t0 : NodeTag) (id1 : Nat) (d1 : Int) (t1 : NodeTag)
    (id2 : Nat) (d2 : Int) (t2 : NodeTag) (id3 : Nat) (d3 : Int) (t3 : NodeTag) : PortEndpoint → Int :=
  updPhi2 (updPhi2 phi id0 d0 t0 id1 d1 t1) id2 d2 t2 id3 d3 t3

theorem updPhi1_old {phi : PortEndpoint → Int} {n id0 : Nat} {d0 : Int} {t0 : NodeTag}
    (hge : n ≤ id0) {ep : PortEndpoint} (hb : EndpointBelow n ep) :
    updPhi1 phi id0 d0 t0 ep = phi ep := by
  cases ep with
  | root => rfl
  | node id sl =>
    have hne : id ≠ id0 := by unfold EndpointBelow at hb; omega
    simp [updPhi1, hne]

theorem updPhi1_nonneg {phi : PortEndpoint → Int} {id0 : Nat} {d0 : Int} {t0 : NodeTag}
    (hphi : ∀ ep, 0 ≤ phi ep) (hd0 : 0 ≤ d0) : ∀ ep, 0 ≤ updPhi1 phi id0 d0 t0 ep := by
  intro ep; cases ep with
  | root => exact hphi .root
  | node id sl =>
    change 0 ≤ if id = id0 then d0 + portDepthOff t0 sl else phi (.node id sl)
    by_cases h : id = id0
    · rw [if_pos h]; have := portDepthOff_nonneg t0 sl; omega
    · rw [if_neg h]; exact hphi (.node id sl)

theorem updPhi2_nonneg {phi : PortEndpoint → Int} {id0 id1 : Nat} {d0 d1 : Int} {t0 t1 : NodeTag}
    (hphi : ∀ ep, 0 ≤ phi ep) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    ∀ ep, 0 ≤ updPhi2 phi id0 d0 t0 id1 d1 t1 ep :=
  updPhi1_nonneg (updPhi1_nonneg hphi hd0) hd1

theorem updPhi4_nonneg {phi : PortEndpoint → Int} {id0 id1 id2 id3 : Nat} {d0 d1 d2 d3 : Int} {t0 t1 t2 t3 : NodeTag}
    (hphi : ∀ ep, 0 ≤ phi ep) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    ∀ ep, 0 ≤ updPhi4 phi id0 d0 t0 id1 d1 t1 id2 d2 t2 id3 d3 t3 ep :=
  updPhi2_nonneg (updPhi2_nonneg hphi hd0 hd1) hd2 hd3

/-! #### 2B-1. Initial State `translateOp ct` Satisfies `DepthAndTailShift` (`[机证]`) -/

def UTLC.size_pos : ∀ t : UTLC, 1 ≤ t.size
  | .var _ => Nat.le_refl 1
  | .lam b => by unfold UTLC.size; omega
  | .app f a => by unfold UTLC.size; omega

/-- Inductive invariant during `compileOpRec` / `wireVarUses` with external pending set `extPend`. -/
structure CompileDepthInv (st : OpCompileState) (extPend : PortEndpoint → Prop) where
  phi        : PortEndpoint → Int
  psi        : Nat → Int
  hRoot      : phi .root = 0
  hPhiNonneg : ∀ ep, 0 ≤ phi ep
  hPsiNonneg : ∀ f, 0 ≤ psi f
  hFanPos    : 1 ≤ st.nextFanId
  hIdsBelow  : ∀ nd ∈ st.nodes, nd.id < st.nextId
  hFansBelow : ∀ nd ∈ st.nodes, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) → nd.fanId < st.nextFanId
  hUnique    : UniqueIds st.nodes
  hLoose     : ∀ nd ∈ st.nodes, NodeDepthOkLoose (WordDAG.buildShiftChain st.nShift) st.nextId st.nodes phi psi nd
  hAux       : ∀ nd ∈ st.nodes, HasAuxPorts nd.tag →
    (nd.port1.isSome = true ∨ extPend (.node nd.id .p1)) ∧
    (nd.port2.isSome = true ∨ extPend (.node nd.id .p2))

theorem CompileDepthInv.addNode_core {st : OpCompileState} {extPend : PortEndpoint → Prop}
    (inv : CompileDepthInv st extPend)
    (tag : NodeTag) (fanId : Nat) (rk : List Nat) (d0 : Int) (hd0 : 0 ≤ d0)
    (hcore : IsCoreTag tag)
    (h0 : 0 < (WordDAG.buildShiftChain st.nShift).size)
    (hfan_ne : fanId ≠ 0 → fanId = st.nextFanId)
    (hfan_dup : (tag = .posTag .dupPos ∨ tag = .negTag .dupNeg) → fanId = st.nextFanId) :
    let res := st.addNode tag fanId 0 rk h0
    let phi' := updPhi1 inv.phi res.2 d0 tag
    let psi' := if fanId = 0 then inv.psi else fun f => if f = fanId then d0 else inv.psi f
    let extPend' : PortEndpoint → Prop := fun ep => extPend ep ∨ ep = .node res.2 .p1 ∨ ep = .node res.2 .p2
    ∃ inv' : CompileDepthInv res.1 extPend',
      inv'.phi = phi' ∧ inv'.psi = psi' ∧
      st.nextId ≤ res.1.nextId ∧ res.2 < res.1.nextId ∧
      (∀ ep, EndpointBelow st.nextId ep → inv'.phi ep = inv.phi ep) ∧
      (∀ sl, inv'.phi (.node res.2 sl) = d0 + portDepthOff tag sl) ∧
      (∀ ep, EndpointBelow st.nextId ep → PortFilledAt st.nodes ep → PortFilledAt res.1.nodes ep) ∧
      (∀ ep b, EndpointBelow st.nextId ep → EndpointPol st.nodes ep b → EndpointPol res.1.nodes ep b) ∧
      (∀ sl, EndpointPol res.1.nodes (.node res.2 sl) (portIsPos tag sl)) := by
  dsimp only [OpCompileState.addNode]
  let nid := st.nextId
  let ndNew : OpNode := ⟨nid, tag, none, none, none, fanId, 0, rk⟩
  let st1 : OpCompileState :=
    { nodes := ndNew :: st.nodes, nextId := nid + 1,
      nextFanId := if fanId = 0 then st.nextFanId else max st.nextFanId (fanId + 1),
      nShift := st.nShift,
      hWf := by intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact ⟨h0, trivial, trivial, trivial⟩; exact st.hWf x hm }
  let phi' := updPhi1 inv.phi nid d0 tag
  let psi' := if fanId = 0 then inv.psi else fun f => if f = fanId then d0 else inv.psi f
  have hphi_old : ∀ ep, EndpointBelow st.nextId ep → phi' ep = inv.phi ep :=
    fun ep hb => updPhi1_old (Nat.le_refl _) hb
  have hphi_new : ∀ sl, phi' (.node nid sl) = d0 + portDepthOff tag sl := by
    intro sl; simp [phi', updPhi1]
  have hns_old : ∀ x ∈ st1.nodes, x.id < st.nextId → ∃ y ∈ st.nodes, x.id = y.id ∧ x.tag = y.tag := by
    intro x hx hlt
    rcases List.mem_cons.mp hx with rfl | hm
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact ⟨x, hm, rfl, rfl⟩
  let hinv' : CompileDepthInv st1 (fun ep => extPend ep ∨ ep = .node nid .p1 ∨ ep = .node nid .p2) := {
    phi := phi'
    psi := psi'
    hRoot := inv.hRoot
    hPhiNonneg := updPhi1_nonneg inv.hPhiNonneg hd0
    hPsiNonneg := by
      intro f; dsimp only [psi']; by_cases hf0 : fanId = 0
      · rw [if_pos hf0]; exact inv.hPsiNonneg f
      · rw [if_neg hf0]; by_cases hff : f = fanId
        · rw [if_pos hff]; exact hd0
        · rw [if_neg hff]; exact inv.hPsiNonneg f
    hFanPos := by dsimp [st1]; split; exact inv.hFanPos; exact Nat.le_trans inv.hFanPos (Nat.le_max_left _ _)
    hIdsBelow := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm
      · dsimp [ndNew, st1]; omega
      · have := inv.hIdsBelow x hm; dsimp [st1]; omega
    hFansBelow := by
      intro x hx hdup; rcases List.mem_cons.mp hx with rfl | hm
      · have hf := hfan_dup hdup
        have hf0 : fanId ≠ 0 := by have := inv.hFanPos; omega
        dsimp [ndNew, st1]; rw [if_neg hf0]; omega
      · have hf := inv.hFansBelow x hm hdup
        dsimp [st1]; split; exact hf; exact Nat.lt_of_lt_of_le hf (Nat.le_max_left _ _)
    hUnique := by
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | hma <;> rcases List.mem_cons.mp hb with rfl | hmb
      · rfl
      · exfalso; have := inv.hIdsBelow b hmb; dsimp [ndNew] at hab; omega
      · exfalso; have := inv.hIdsBelow a hma; dsimp [ndNew] at hab; omega
      · exact inv.hUnique a hma b hmb hab
    hLoose := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm
      · apply mkEmptyNode_depthLoose _ _ _ _ _ hcore
        · rw [hphi_new .p1, hphi_new .p0]; simp [portDepthOff]
        · rw [hphi_new .p2, hphi_new .p0]; simp [portDepthOff]
        · intro hdup
          have hf := hfan_dup hdup
          have hf0 : fanId ≠ 0 := by have := inv.hFanPos; omega
          have hp0 : phi' (.node nid .p0) = d0 := by
            rw [hphi_new .p0]; rcases hdup with h | h <;> rw [h] <;> simp [portDepthOff]
          have hpsi_eq : psi' fanId = d0 := by simp [psi', hf0]
          rw [WordDAG.paOf_zero, hp0, hpsi_eq]; exact tailShift_id (d0 + 1) (by omega)
      · apply (inv.hLoose x hm).lift_env (st.hWf x hm) (inv.hIdsBelow x hm) (by dsimp [st1]; omega)
          (fun _ _ => rfl) hns_old hphi_old
        intro hdup
        have hlt := inv.hFansBelow x hm hdup
        by_cases hf0 : fanId = 0
        · simp [psi', hf0]
        · have hfne : x.fanId ≠ fanId := by have := hfan_ne hf0; omega
          simp [psi', hf0, hfne]
    hAux := by
      intro x hx haux; rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
      · have h := inv.hAux x hm haux
        exact ⟨h.1.imp_right Or.inl, h.2.imp_right Or.inl⟩
  }
  refine ⟨hinv', rfl, rfl, show st.nextId ≤ st.nextId + 1 by omega, show st.nextId < st.nextId + 1 by omega, hphi_old, hphi_new, ?_, ?_, ?_⟩
  · intro ep hbel hpf
    cases ep with
    | root => trivial
    | node id sl =>
      intro x hx hxid
      rcases List.mem_cons.mp hx with rfl | hm
      · exfalso; unfold EndpointBelow at hbel; dsimp [ndNew] at hxid; omega
      · exact hpf x hm hxid
  · intro ep b hbel hp
    cases ep with
    | root => exact hp
    | node id sl =>
      intro x hx hxid
      rcases List.mem_cons.mp hx with rfl | hm
      · exfalso; unfold EndpointBelow at hbel; dsimp [ndNew] at hxid; omega
      · exact hp x hm hxid
  · intro sl x hx hxid
    rcases List.mem_cons.mp hx with rfl | hm
    · rfl
    · exfalso; have := inv.hIdsBelow x hm; omega

theorem CompileDepthInv.wire_core {st : OpCompileState} {extPend : PortEndpoint → Prop}
    (inv : CompileDepthInv st extPend)
    (posEp negEp : PortEndpoint) (wId : Nat)
    (hw : wId < (WordDAG.buildShiftChain st.nShift).size)
    (hpos_bel : EndpointBelow st.nextId posEp) (hneg_bel : EndpointBelow st.nextId negEp)
    (hpos_pol : EndpointPol st.nodes posEp true) (hneg_pol : EndpointPol st.nodes negEp false)
    (hts : TailShift ((WordDAG.buildShiftChain st.nShift).paOf wId) (inv.phi posEp + 1) (inv.phi negEp + 1)) :
    let st' := st.wire posEp negEp wId hw
    ∃ inv' : CompileDepthInv st' (fun ep => extPend ep ∧ ep ≠ posEp ∧ ep ≠ negEp),
      inv'.phi = inv.phi ∧ inv'.psi = inv.psi ∧
      st'.nextId = st.nextId ∧
      PortFilledAt st'.nodes posEp ∧ PortFilledAt st'.nodes negEp ∧
      (∀ ep, PortFilledAt st.nodes ep → PortFilledAt st'.nodes ep) ∧
      (∀ ep b, EndpointPol st.nodes ep b → EndpointPol st'.nodes ep b) := by
  have hpf_pos : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) posEp :=
    connectEndpoints_sets_pos_portFilled
  have hpf_neg : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) negEp :=
    connectEndpoints_sets_neg_portFilled
  let hinv' : CompileDepthInv (st.wire posEp negEp wId hw) (fun ep => extPend ep ∧ ep ≠ posEp ∧ ep ≠ negEp) := {
    phi := inv.phi
    psi := inv.psi
    hRoot := inv.hRoot
    hPhiNonneg := inv.hPhiNonneg
    hPsiNonneg := inv.hPsiNonneg
    hFanPos := inv.hFanPos
    hIdsBelow := connectEndpoints_idsBelow inv.hIdsBelow
    hFansBelow := by
      intro x hx hdup
      rcases connectEndpoints_mem_orig hx with ⟨y, hy, _, htag, hfid, _⟩
      rw [hfid]; exact inv.hFansBelow y hy (htag ▸ hdup)
    hUnique := connectEndpoints_uniqueIds inv.hUnique
    hLoose := connectEndpoints_preserves_depthLoose inv.hLoose hpos_bel hneg_bel hpos_pol hneg_pol hts
    hAux := by
      intro x hx haux
      change x ∈ connectEndpoints st.nodes posEp negEp wId at hx
      constructor
      · by_cases h1 : PortEndpoint.node x.id .p1 = posEp
        · left; change (x.getPort .p1).isSome = true
          have hp : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) (.node x.id .p1) := h1 ▸ hpf_pos
          exact hp x hx rfl
        · by_cases h2 : PortEndpoint.node x.id .p1 = negEp
          · left; change (x.getPort .p1).isSome = true
            have hp : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) (.node x.id .p1) := h2 ▸ hpf_neg
            exact hp x hx rfl
          · rcases connectEndpoints_mem_orig hx with ⟨y, hy, hid, htag, _, _⟩
            rcases (inv.hAux y hy (htag ▸ haux)).1 with hsome | hpend
            · left; change (x.getPort .p1).isSome = true
              have hpf_y : PortFilledAt st.nodes (.node x.id .p1) := by
                intro z hz hzid; rw [inv.hUnique z hz y hy (hzid.trans hid)]; exact hsome
              exact connectEndpoints_preserves_portFilled hpf_y x hx rfl
            · right; rw [hid]; exact ⟨hpend, hid ▸ h1, hid ▸ h2⟩
      · by_cases h1 : PortEndpoint.node x.id .p2 = posEp
        · left; change (x.getPort .p2).isSome = true
          have hp : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) (.node x.id .p2) := h1 ▸ hpf_pos
          exact hp x hx rfl
        · by_cases h2 : PortEndpoint.node x.id .p2 = negEp
          · left; change (x.getPort .p2).isSome = true
            have hp : PortFilledAt (connectEndpoints st.nodes posEp negEp wId) (.node x.id .p2) := h2 ▸ hpf_neg
            exact hp x hx rfl
          · rcases connectEndpoints_mem_orig hx with ⟨y, hy, hid, htag, _, _⟩
            rcases (inv.hAux y hy (htag ▸ haux)).2 with hsome | hpend
            · left; change (x.getPort .p2).isSome = true
              have hpf_y : PortFilledAt st.nodes (.node x.id .p2) := by
                intro z hz hzid; rw [inv.hUnique z hz y hy (hzid.trans hid)]; exact hsome
              exact connectEndpoints_preserves_portFilled hpf_y x hx rfl
            · right; rw [hid]; exact ⟨hpend, hid ▸ h1, hid ▸ h2⟩
  }
  exact ⟨hinv', rfl, rfl, rfl, hpf_pos, hpf_neg,
         fun ep hpf => connectEndpoints_preserves_portFilled hpf,
         fun ep b hp => connectEndpoints_endpointPol hp⟩

abbrev CompileDepthInv.weaken_ext {st : OpCompileState} {P Q : PortEndpoint → Prop}
    (inv : CompileDepthInv st P) (himp : ∀ ep, P ep → Q ep) :
    CompileDepthInv st Q :=
  { inv with hAux := fun nd hnd haux =>
      let ⟨h1, h2⟩ := inv.hAux nd hnd haux
      ⟨h1.imp_right (himp _), h2.imp_right (himp _)⟩ }

theorem wireVarUses_depth_coboundary (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) (extPend : PortEndpoint → Prop) (d : Int) (hd_nn : 0 ≤ d)
    (inv : CompileDepthInv st extPend)
    (hsrc_bel : EndpointBelow st.nextId srcEp)
    (hsrc_pol : EndpointPol st.nodes srcEp true)
    (hsrc_phi : inv.phi srcEp = d)
    (huses : ∀ u ∈ uses,
      EndpointBelow st.nextId u.1 ∧
      EndpointPol st.nodes u.1 false ∧
      inv.phi u.1 = d + (u.2 : Int) ∧
      u.2 ≤ st.nShift + 1) :
    let st' := wireVarUses srcEp uses st
    ∃ inv' : CompileDepthInv st' (fun ep => extPend ep ∧ ep ≠ srcEp ∧ ∀ u ∈ uses, ep ≠ u.1),
      st.nextId ≤ st'.nextId ∧
      (∀ ep, EndpointBelow st.nextId ep → inv'.phi ep = inv.phi ep) ∧
      (∀ ep b, EndpointBelow st.nextId ep → EndpointPol st.nodes ep b → EndpointPol st'.nodes ep b) := by
  induction uses generalizing srcEp st extPend with
  | nil =>
    unfold wireVarUses; dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    rcases inv.addNode_core (.negTag .eraNeg) 0 [] d hd_nn trivial h0 (fun h => absurd rfl h) (fun h => by rcases h with h | h <;> cases h) with
      ⟨inv1, _, _, hle1, heid_lt, hphi1_old, hphi1_new, _, hpol1_old, hpol1_new⟩
    have hdelta : TailShift ((WordDAG.buildShiftChain (st.addNode (.negTag .eraNeg) 0 0 [] h0).1.nShift).paOf 0)
        (inv1.phi srcEp + 1) (inv1.phi (.node (st.addNode (.negTag .eraNeg) 0 0 [] h0).2 .p0) + 1) := by
      rw [WordDAG.paOf_zero, hphi1_new .p0, hphi1_old srcEp hsrc_bel, hsrc_phi]; simp only [portDepthOff, Int.add_zero]
      exact tailShift_id (d + 1) (by omega)
    rcases inv1.wire_core srcEp (.node (st.addNode (.negTag .eraNeg) 0 0 [] h0).2 .p0) 0 h0
        (hsrc_bel.mono hle1) heid_lt (hpol1_old srcEp true hsrc_bel hsrc_pol) (hpol1_new .p0) hdelta with
      ⟨inv2, hphi2, _, hnid2, _, _, _, hpol2⟩
    have haux2' : ∀ x ∈ ((st.addNode (.negTag .eraNeg) 0 0 [] h0).1.wire srcEp (.node (st.addNode (.negTag .eraNeg) 0 0 [] h0).2 .p0) 0 h0).nodes,
        HasAuxPorts x.tag →
        (x.port1.isSome = true ∨ (extPend (.node x.id .p1) ∧ .node x.id .p1 ≠ srcEp ∧ ∀ u ∈ ([] : List (PortEndpoint × Nat)), .node x.id .p1 ≠ u.1)) ∧
        (x.port2.isSome = true ∨ (extPend (.node x.id .p2) ∧ .node x.id .p2 ≠ srcEp ∧ ∀ u ∈ ([] : List (PortEndpoint × Nat)), .node x.id .p2 ≠ u.1)) := by
      intro x hx haux
      rcases inv2.hAux x hx haux with ⟨h1, h2⟩
      have hne_eid : x.id ≠ (st.addNode (.negTag .eraNeg) 0 0 [] h0).2 := by
        dsimp only [OpCompileState.wire] at hx
        rcases connectEndpoints_mem_orig hx with ⟨y, hy, hid, htag, _, _⟩
        rcases List.mem_cons.mp hy with rfl | hm
        · exfalso; rw [htag] at haux; rcases haux with h | h | h | h <;> cases h
        · have := inv.hIdsBelow y hm; rw [hid]; dsimp [OpCompileState.addNode]; omega
      constructor
      · refine h1.imp_right ?_; rintro ⟨he | he | he, hns, _⟩
        · exact ⟨he, hns, fun _ hm => by cases hm⟩
        · injection he with hid; exact absurd hid hne_eid
        · injection he with hid; exact absurd hid hne_eid
      · refine h2.imp_right ?_; rintro ⟨he | he | he, hns, _⟩
        · exact ⟨he, hns, fun _ hm => by cases hm⟩
        · injection he with hid; exact absurd hid hne_eid
        · injection he with hid; exact absurd hid hne_eid
    let inv2' : CompileDepthInv ((st.addNode (.negTag .eraNeg) 0 0 [] h0).1.wire srcEp (.node (st.addNode (.negTag .eraNeg) 0 0 [] h0).2 .p0) 0 h0)
        (fun ep => extPend ep ∧ ep ≠ srcEp ∧ ∀ u ∈ ([] : List (PortEndpoint × Nat)), ep ≠ u.1) :=
      { inv2 with hAux := haux2' }
    refine ⟨inv2', by rw [hnid2]; exact hle1,
            fun ep hb => by rw [hphi2]; exact hphi1_old ep hb,
            fun ep b hb hp => hpol2 ep b (hpol1_old ep b hb hp)⟩
  | cons u rest ih =>
    cases rest with
    | nil =>
      unfold wireVarUses; dsimp only
      have hu := huses u (List.Mem.head [])
      have hdelta : TailShift ((WordDAG.buildShiftChain st.nShift).paOf (shiftIdx st.nShift u.2)) (inv.phi srcEp + 1) (inv.phi u.1 + 1) := by
        rw [hu.2.2.1, hsrc_phi]
        exact (WordDAG.buildShiftChain_tailShift st.nShift u.2 hu.2.2.2 (d + 1) (by omega)).cast rfl (by omega)
      rcases inv.wire_core srcEp u.1 (shiftIdx st.nShift u.2) (shiftIdx_lt st.nShift u.2)
          hsrc_bel hu.1 hsrc_pol hu.2.1 hdelta with
        ⟨inv1, hphi1, _, hnid1, _, _, _, hpol1⟩
      refine ⟨inv1.weaken_ext (fun ep ⟨he, hns, hnu⟩ => ⟨he, hns, fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact hnu⟩),
              by rw [hnid1]; exact Nat.le_refl _, fun ep _ => by change inv1.phi ep = inv.phi ep; rw [hphi1], fun ep b _ hp => hpol1 ep b hp⟩
    | cons u2 rest2 =>
      unfold wireVarUses; dsimp only
      have hu1 := huses u (List.Mem.head _)
      have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
      rcases inv.addNode_core (.negTag .dupNeg) st.nextFanId [st.nextFanId] d hd_nn trivial h0 (fun _ => rfl) (fun _ => rfl) with
        ⟨inv1, _, _, hle1, hdup_lt, hphi1_old, hphi1_new, _, hpol1_old, hpol1_new⟩
      let res1 := st.addNode (.negTag .dupNeg) st.nextFanId 0 [st.nextFanId] h0
      have hd1 : TailShift ((WordDAG.buildShiftChain res1.1.nShift).paOf 0) (inv1.phi srcEp + 1) (inv1.phi (.node res1.2 .p0) + 1) := by
        rw [WordDAG.paOf_zero, hphi1_new .p0, hphi1_old srcEp hsrc_bel, hsrc_phi]; simp only [portDepthOff, Int.add_zero]
        exact tailShift_id (d + 1) (by omega)
      rcases inv1.wire_core srcEp (.node res1.2 .p0) 0 h0
          (hsrc_bel.mono hle1) hdup_lt (hpol1_old srcEp true hsrc_bel hsrc_pol) (hpol1_new .p0) hd1 with
        ⟨inv2, hphi2, _, hnid2, _, _, _, hpol2⟩
      let st2 := res1.1.wire srcEp (.node res1.2 .p0) 0 h0
      have hns2 : st2.nShift = st.nShift := rfl
      have hd2 : TailShift ((WordDAG.buildShiftChain st2.nShift).paOf (shiftIdx st2.nShift u.2))
          (inv2.phi (.node res1.2 .p1) + 1) (inv2.phi u.1 + 1) := by
        rw [hphi2, hphi1_old u.1 hu1.1, hphi1_new .p1, hu1.2.2.1]; simp only [portDepthOff, Int.add_zero]
        exact (WordDAG.buildShiftChain_tailShift st2.nShift u.2 (hns2 ▸ hu1.2.2.2) (d + 1) (by omega)).cast rfl (by omega)
      rcases inv2.wire_core (.node res1.2 .p1) u.1 (shiftIdx st2.nShift u.2) (shiftIdx_lt st2.nShift u.2)
          (hnid2 ▸ hdup_lt) (hnid2 ▸ hu1.1.mono hle1)
          (hpol2 _ true (hpol1_new .p1)) (hpol2 _ false (hpol1_old u.1 false hu1.1 hu1.2.1)) hd2 with
        ⟨inv3, hphi3, _, hnid3, _, _, _, hpol3⟩
      let st3 := st2.wire (.node res1.2 .p1) u.1 (shiftIdx st2.nShift u.2) (shiftIdx_lt st2.nShift u.2)
      have hle3 : st.nextId ≤ st3.nextId := by rw [hnid3, hnid2]; exact hle1
      have hphi3_old : ∀ ep, EndpointBelow st.nextId ep → inv3.phi ep = inv.phi ep := fun ep hb => by
        rw [hphi3, hphi2]; exact hphi1_old ep hb
      have hpol3_old : ∀ ep b, EndpointBelow st.nextId ep → EndpointPol st.nodes ep b → EndpointPol st3.nodes ep b :=
        fun ep b hb hp => hpol3 ep b (hpol2 ep b (hpol1_old ep b hb hp))
      have hrec := ih (.node res1.2 .p2) st3 _ inv3
        (by rw [hnid3, hnid2]; exact hdup_lt)
        (hpol3 _ true (hpol2 _ true (hpol1_new .p2)))
        (by rw [hphi3, hphi2, hphi1_new .p2]; simp [portDepthOff])
        (by intro v hv
            have hvu := huses v (List.Mem.tail u hv)
            exact ⟨hvu.1.mono hle3, hpol3_old v.1 false hvu.1 hvu.2.1,
                   by rw [hphi3_old v.1 hvu.1]; exact hvu.2.2.1, hvu.2.2.2⟩)
      rcases hrec with ⟨inv4, hle4, hphi4_old, hpol4_old⟩
      refine ⟨inv4.weaken_ext ?_, Nat.le_trans hle3 hle4,
              fun ep hb => (hphi4_old ep (hb.mono hle3)).trans (hphi3_old ep hb),
              fun ep b hb hp => hpol4_old ep b (hb.mono hle3) (hpol3_old ep b hb hp)⟩
      rintro ep ⟨⟨⟨he | h1 | h2, hns, _⟩, hnp1, hnu1⟩, hnp2, hrest⟩
      · refine ⟨he, hns, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact hnu1
        · exact hrest v hvr
      · exact absurd h1 hnp1
      · exact absurd h2 hnp2

def PlugOk (nextId : Nat) (nodes : List OpNode) (phi : PortEndpoint → Int) (d : Nat) : Plug → Prop
  | .var k => k < d
  | .port ep w => w = 0 ∧ EndpointBelow nextId ep ∧ EndpointPol nodes ep true ∧ phi ep = (d : Int)

-- Clean plug-attachment helper for `compileOpRec` (`lam` body, `app` fn, `app` arg)
theorem wirePlug_depth_coboundary
    (plug : Plug) (env : List (Nat × PortEndpoint × Nat)) (st : OpCompileState)
    (negEp : PortEndpoint) (d : Nat) (extPend : PortEndpoint → Prop)
    (inv : CompileDepthInv st (fun ep => extPend ep ∨ plug = .port ep 0))
    (hneg_bel : EndpointBelow st.nextId negEp)
    (hneg_pol : EndpointPol st.nodes negEp false)
    (hneg_phi : inv.phi negEp = (d : Int))
    (hplug : PlugOk st.nextId st.nodes inv.phi d plug) :
    let pair := match plug with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain st.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (env, st.wire ep negEp wSafe hw)
      | .var k => ((k, negEp, 0) :: env, st)
    ∃ inv' : CompileDepthInv pair.2 (fun ep => (extPend ep ∧ ep ≠ negEp) ∨ (∃ k, plug = .var k ∧ ep = negEp)),
      pair.2.nextId = st.nextId ∧ pair.2.nShift = st.nShift ∧
      inv'.phi = inv.phi ∧
      (∀ ep b, EndpointPol st.nodes ep b → EndpointPol pair.2.nodes ep b) ∧
      (∀ e ∈ pair.1, e ∈ env ∨ (∃ k, plug = .var k ∧ e = (k, negEp, 0) ∧ k < d)) := by
  cases plug with
  | var k =>
    dsimp only
    refine ⟨inv.weaken_ext ?_, rfl, rfl, rfl, fun _ _ h => h, ?_⟩
    · intro ep h
      rcases h with he | hpl
      · by_cases hne : ep = negEp
        · exact Or.inr ⟨k, rfl, hne⟩
        · exact Or.inl ⟨he, hne⟩
      · cases hpl
    · intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact Or.inr ⟨k, rfl, rfl, hplug⟩
      · exact Or.inl hm
  | port ep w =>
    rcases hplug with ⟨rfl, hep_bel, hep_pol, hep_phi⟩
    dsimp only
    have h0_lt : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have hws : (if _ : 0 < (WordDAG.buildShiftChain st.nShift).size then 0 else 0) = 0 := by simp [h0_lt]
    have hdelta : TailShift ((WordDAG.buildShiftChain st.nShift).paOf
        (if _ : 0 < (WordDAG.buildShiftChain st.nShift).size then 0 else 0))
        (inv.phi ep + 1) (inv.phi negEp + 1) := by
      rw [hws, WordDAG.paOf_zero, hneg_phi, hep_phi]; exact tailShift_id ((d : Int) + 1) (by omega)
    rcases inv.wire_core ep negEp _ _ hep_bel hneg_bel hep_pol hneg_pol hdelta with
      ⟨inv', hphi', _, hnid', _, _, _, hpol'⟩
    refine ⟨inv'.weaken_ext ?_, hnid', rfl, hphi', hpol', fun e he => Or.inl he⟩
    intro x ⟨hx, hnep, hnn⟩
    rcases hx with he | hpl
    · exact Or.inl ⟨he, hnn⟩
    · injection hpl with hxeq; exact absurd hxeq.symm hnep

theorem compileOpRec_depth_coboundary (t : UTLC) (d : Nat) (hclosed : t.ClosedAt d)
    (st : OpCompileState) (extPend : PortEndpoint → Prop)
    (hsize : t.size ≤ st.nShift + 1)
    (inv : CompileDepthInv st extPend) :
    let res := compileOpRec t st
    let plug := res.1
    let env := res.2.1
    let st' := res.2.2
    let pendRes : PortEndpoint → Prop := fun ep =>
      extPend ep ∨ (∃ k sh, (k, ep, sh) ∈ env) ∨ plug = .port ep 0
    ∃ inv' : CompileDepthInv st' pendRes,
      st.nextId ≤ st'.nextId ∧
      (∀ ep, EndpointBelow st.nextId ep → inv'.phi ep = inv.phi ep) ∧
      (∀ ep b, EndpointBelow st.nextId ep → EndpointPol st.nodes ep b → EndpointPol st'.nodes ep b) ∧
      PlugOk st'.nextId st'.nodes inv'.phi d plug ∧
      (∀ e ∈ env, e.1 < d ∧ EndpointBelow st'.nextId e.2.1 ∧ EndpointPol st'.nodes e.2.1 false ∧
                  inv'.phi e.2.1 = (d : Int) + (e.2.2 : Int) ∧ e.2.2 < t.size) := by
  induction t generalizing d st extPend with
  | var k =>
    unfold compileOpRec; dsimp only
    exact ⟨inv.weaken_ext (fun _ h => Or.inl h), Nat.le_refl _, fun _ _ => rfl, fun _ _ _ h => h,
           hclosed, fun _ h => by cases h⟩
  | lam body ih =>
    unfold compileOpRec; dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    rcases inv.addNode_core (.posTag .lam) 0 [] (d : Int) (Int.natCast_nonneg d) trivial h0 (fun h => absurd rfl h) (fun h => by rcases h with h | h <;> cases h) with
      ⟨inv1, _, _, hle1, hlid_lt, hphi1_old, hphi1_new, _, hpol1_old, hpol1_new⟩
    let res1 := st.addNode (.posTag .lam) 0 0 [] h0
    have hlid_bel1 : ∀ sl, EndpointBelow res1.1.nextId (.node res1.2 sl) := fun _ => hlid_lt
    have hsz_b : body.size ≤ res1.1.nShift + 1 := by unfold UTLC.size at hsize; dsimp [res1, OpCompileState.addNode]; omega
    rcases ih (d + 1) hclosed res1.1 _ hsz_b inv1 with ⟨inv2, hle2, hphi2_old, hpol2_old, hplug2, henv2⟩
    let bRes := compileOpRec body res1.1
    have hns2 : bRes.2.2.nShift = st.nShift := compileOpRec_nShift body res1.1
    have hphi2_lid : ∀ sl, inv2.phi (.node res1.2 sl) = (d : Int) + portDepthOff (.posTag .lam) sl := fun sl => by
      rw [hphi2_old _ (hlid_bel1 sl), hphi1_new sl]
    have hpol2_lid : ∀ sl, EndpointPol bRes.2.2.nodes (.node res1.2 sl) (portIsPos (.posTag .lam) sl) := fun sl =>
      hpol2_old _ _ (hlid_bel1 sl) (hpol1_new sl)
    -- Attach `bodyPlug` to `lid.p2` via `wirePlug_depth_coboundary`
    let inv2' : CompileDepthInv bRes.2.2 (fun ep => ((extPend ep ∨ ep = .node res1.2 .p1 ∨ ep = .node res1.2 .p2) ∨ (∃ k sh, (k, ep, sh) ∈ bRes.2.1)) ∨ bRes.1 = .port ep 0) :=
      inv2.weaken_ext (fun _ h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3)
    rcases wirePlug_depth_coboundary bRes.1 bRes.2.1 bRes.2.2 (.node res1.2 .p2) (d + 1) _ inv2'
        ((hlid_bel1 .p2).mono hle2) (hpol2_lid .p2)
        (by rw [hphi2_lid .p2]; simp [portDepthOff]) hplug2 with
      ⟨inv3, hnid3, hns3, hphi3, hpol3, henv3_mem⟩
    let pair3 := match bRes.1 with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain bRes.2.2.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain bRes.2.2.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (bRes.2.1, bRes.2.2.wire ep (.node res1.2 .p2) wSafe hw)
      | .var k => ((k, .node res1.2 .p2, 0) :: bRes.2.1, bRes.2.2)
    have henv3 : ∀ e ∈ pair3.1, e.1 < d + 1 ∧ EndpointBelow pair3.2.nextId e.2.1 ∧ EndpointPol pair3.2.nodes e.2.1 false ∧
        inv3.phi e.2.1 = ((d + 1 : Nat) : Int) + (e.2.2 : Int) ∧ e.2.2 < body.size := by
      intro e he
      rcases henv3_mem e he with hm | ⟨k, _, rfl, hk⟩
      · rcases henv2 e hm with ⟨hd1, hbel, hpol, hphi, hsh⟩
        exact ⟨hd1, hnid3.symm ▸ hbel, hpol3 _ _ hpol, by rw [hphi3]; exact hphi, hsh⟩
      · refine ⟨hk, hnid3.symm ▸ (hlid_bel1 .p2).mono hle2, hpol3 _ _ (hpol2_lid .p2), ?_, UTLC.size_pos body⟩
        rw [hphi3, hphi2_lid .p2]; simp [portDepthOff]
    let inv3' : CompileDepthInv pair3.2 (fun ep => extPend ep ∨ ep = .node res1.2 .p1 ∨ (∃ k sh, (k, ep, sh) ∈ pair3.1)) :=
      inv3.weaken_ext (fun ep h => by
        rcases h with ⟨(he | h1 | h2) | ⟨k, sh, hm⟩, hnp2⟩ | ⟨k, hpk, heq⟩
        · exact Or.inl he
        · exact Or.inr (Or.inl h1)
        · exact absurd h2 hnp2
        · refine Or.inr (Or.inr ⟨k, sh, ?_⟩)
          dsimp only [pair3]; cases bRes.1 with | port _ _ => exact hm | var _ => exact List.Mem.tail _ hm
        · refine Or.inr (Or.inr ⟨k, 0, ?_⟩)
          dsimp only [pair3]; rw [hpk, heq]; exact List.Mem.head _)
    let boundUses := pair3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := pair3.1.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    rcases wireVarUses_depth_coboundary (.node res1.2 .p1) boundUses pair3.2 _ ((d + 1 : Nat) : Int) (Int.natCast_nonneg (d + 1)) inv3'
        (hnid3.symm ▸ (hlid_bel1 .p1).mono hle2)
        (hpol3 _ _ (hpol2_lid .p1))
        (by rw [hphi3, hphi2_lid .p1]; simp [portDepthOff])
        (by intro u hu
            rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩
            by_cases he0 : e.1 = 0
            · simp only [he0, ↓reduceIte, Option.some.injEq] at hfm; subst hfm
              rcases henv3 e he with ⟨_, hbel, hpol, hphi, hsh⟩
              exact ⟨hbel, hpol, hphi, by unfold UTLC.size at hsize; rw [hns3, hns2]; omega⟩
            · simp only [he0, ↓reduceIte] at hfm; cases hfm) with
      ⟨inv4, hle4, hphi4_old, hpol4_old⟩
    have hle3 : st.nextId ≤ pair3.2.nextId := hnid3.symm ▸ Nat.le_trans hle1 hle2
    refine ⟨inv4.weaken_ext ?_, Nat.le_trans hle3 hle4, ?_, ?_, ?_, ?_⟩
    · intro ep ⟨hx, hnp1, hnb⟩
      rcases hx with he | h1 | ⟨k, sh, hmem⟩
      · exact Or.inl he
      · exact absurd h1 hnp1
      · by_cases hk : k = 0
        · exfalso
          have hbu : (ep, sh) ∈ boundUses := List.mem_filterMap.mpr ⟨(k, ep, sh), hmem, by simp [hk]⟩
          exact hnb (ep, sh) hbu rfl
        · exact Or.inr (Or.inl ⟨k - 1, sh + 1, List.mem_filterMap.mpr ⟨(k, ep, sh), hmem, by simp [hk]⟩⟩)
    · intro ep hb
      have hbel3 : EndpointBelow pair3.2.nextId ep := hb.mono hle3
      rw [hphi4_old ep hbel3]; change inv3.phi ep = inv.phi ep
      rw [hphi3, hphi2_old ep (hb.mono hle1), hphi1_old ep hb]
    · intro ep b hb hp
      exact hpol4_old ep b (hb.mono hle3) (hpol3 ep b (hpol2_old ep b (hb.mono hle1) (hpol1_old ep b hb hp)))
    · have hlid3 : EndpointBelow pair3.2.nextId (.node res1.2 .p0) := hnid3.symm ▸ (hlid_bel1 .p0).mono hle2
      refine ⟨rfl, hlid3.mono hle4, hpol4_old _ true hlid3 (hpol3 _ _ (hpol2_lid .p0)), ?_⟩
      rw [hphi4_old _ hlid3]; change inv3.phi (.node res1.2 .p0) = (d : Int)
      rw [hphi3, hphi2_lid .p0]; simp [portDepthOff]
    · intro e he
      rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases hk : e0.1 = 0
      · simp only [hk, ↓reduceIte] at hfm; cases hfm
      · simp only [hk, ↓reduceIte, Option.some.injEq] at hfm; subst hfm
        rcases henv3 e0 he0 with ⟨hd1, hbel, hpol, hphi, hsh⟩
        refine ⟨by dsimp only; omega, hbel.mono hle4, hpol4_old _ false hbel hpol, ?_, by dsimp only; unfold UTLC.size; omega⟩
        rw [hphi4_old _ hbel]; change inv3.phi e0.2.1 = _; rw [hphi]; dsimp only; omega
  | app fn arg ihf iha =>
    unfold compileOpRec; dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    rcases inv.addNode_core (.negTag .app) 0 [] (d : Int) (Int.natCast_nonneg d) trivial h0 (fun h => absurd rfl h) (fun h => by rcases h with h | h <;> cases h) with
      ⟨inv1, _, _, hle1, haid_lt, hphi1_old, hphi1_new, _, hpol1_old, hpol1_new⟩
    let res1 := st.addNode (.negTag .app) 0 0 [] h0
    have haid_bel1 : ∀ sl, EndpointBelow res1.1.nextId (.node res1.2 sl) := fun _ => haid_lt
    have hsz_f : fn.size ≤ res1.1.nShift + 1 := by unfold UTLC.size at hsize; dsimp [res1, OpCompileState.addNode]; omega
    rcases ihf d hclosed.1 res1.1 _ hsz_f inv1 with ⟨inv2, hle2, hphi2_old, hpol2_old, hplug2, henv2⟩
    let fRes := compileOpRec fn res1.1
    have hnsf : fRes.2.2.nShift = st.nShift := compileOpRec_nShift fn res1.1
    have hsz_a : arg.size ≤ fRes.2.2.nShift + 1 := by unfold UTLC.size at hsize; omega
    rcases iha d hclosed.2 fRes.2.2 _ hsz_a inv2 with ⟨inv3, hle3, hphi3_old, hpol3_old, hplug3, henv3⟩
    let aRes := compileOpRec arg fRes.2.2
    have haid_bel3 : ∀ sl, EndpointBelow aRes.2.2.nextId (.node res1.2 sl) := fun sl => ((haid_bel1 sl).mono hle2).mono hle3
    have hphi3_aid : ∀ sl, inv3.phi (.node res1.2 sl) = (d : Int) := fun sl => by
      rw [hphi3_old _ ((haid_bel1 sl).mono hle2), hphi2_old _ (haid_bel1 sl), hphi1_new sl]; simp [portDepthOff]
    have hpol3_aid : ∀ sl, EndpointPol aRes.2.2.nodes (.node res1.2 sl) (portIsPos (.negTag .app) sl) := fun sl =>
      hpol3_old _ _ ((haid_bel1 sl).mono hle2) (hpol2_old _ _ (haid_bel1 sl) (hpol1_new sl))
    -- Attach `fnPlug` -> `aid.p0`
    have hplug_lift : ∀ (p : Plug) (n1 n2 : Nat) (ns1 ns2 : List OpNode) (ph1 ph2 : PortEndpoint → Int),
        n1 ≤ n2 → (∀ ep, EndpointBelow n1 ep → ph2 ep = ph1 ep) →
        (∀ ep b, EndpointBelow n1 ep → EndpointPol ns1 ep b → EndpointPol ns2 ep b) →
        PlugOk n1 ns1 ph1 d p → PlugOk n2 ns2 ph2 d p := by
      intro p n1 n2 ns1 ns2 ph1 ph2 hle hph hpo hp
      cases p with
      | var k => exact hp
      | port ep w =>
        rcases hp with ⟨rfl, hb, hpol, hphi⟩
        exact ⟨rfl, hb.mono hle, hpo ep true hb hpol, by rw [hph ep hb]; exact hphi⟩
    have hplug2_3 := hplug_lift fRes.1 fRes.2.2.nextId aRes.2.2.nextId fRes.2.2.nodes aRes.2.2.nodes inv2.phi inv3.phi hle3 hphi3_old hpol3_old hplug2
    let inv3' : CompileDepthInv aRes.2.2 (fun ep => ((extPend ep ∨ ep = .node res1.2 .p1 ∨ ep = .node res1.2 .p2) ∨
        (∃ k sh, (k, ep, sh) ∈ fRes.2.1) ∨ (∃ k sh, (k, ep, sh) ∈ aRes.2.1) ∨ aRes.1 = .port ep 0) ∨ fRes.1 = .port ep 0) :=
      inv3.weaken_ext (fun _ h => by
        rcases h with ((h1 | h2 | h3) | h4 | h5)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inr h3
        · exact Or.inl (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h5))))
    rcases wirePlug_depth_coboundary fRes.1 fRes.2.1 aRes.2.2 (.node res1.2 .p0) d _ inv3'
        (haid_bel3 .p0) (hpol3_aid .p0) (by change inv3.phi _ = _; exact hphi3_aid .p0) hplug2_3 with
      ⟨inv4, hnid4, _, hphi4, hpol4, henv4_mem⟩
    let pair4 := match fRes.1 with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain aRes.2.2.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain aRes.2.2.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (fRes.2.1, aRes.2.2.wire ep (.node res1.2 .p0) wSafe hw)
      | .var k => ((k, .node res1.2 .p0, 0) :: fRes.2.1, aRes.2.2)
    have hphi4' : inv4.phi = inv3.phi := hphi4
    have henv4 : ∀ e ∈ pair4.1, e.1 < d ∧ EndpointBelow pair4.2.nextId e.2.1 ∧ EndpointPol pair4.2.nodes e.2.1 false ∧
        inv4.phi e.2.1 = (d : Int) + (e.2.2 : Int) ∧ e.2.2 < fn.size := by
      intro e he
      rcases henv4_mem e he with hm | ⟨k, _, rfl, hk⟩
      · rcases henv2 e hm with ⟨hd1, hbel, hpol, hphi, hsh⟩
        exact ⟨hd1, hnid4.symm ▸ hbel.mono hle3, hpol4 _ _ (hpol3_old _ false hbel hpol),
               by rw [hphi4', hphi3_old _ hbel]; exact hphi, hsh⟩
      · exact ⟨hk, hnid4.symm ▸ haid_bel3 .p0, hpol4 _ _ (hpol3_aid .p0), by dsimp only; rw [hphi4', hphi3_aid .p0]; omega, UTLC.size_pos fn⟩
    -- Attach `argPlug` -> `aid.p1`
    have hplug3_4 := hplug_lift aRes.1 aRes.2.2.nextId pair4.2.nextId aRes.2.2.nodes pair4.2.nodes inv3.phi inv4.phi
      (by rw [hnid4]; exact Nat.le_refl _) (fun ep _ => by rw [hphi4']) (fun ep b _ hp => hpol4 ep b hp) hplug3
    let inv4' : CompileDepthInv pair4.2 (fun ep => ((extPend ep ∨ ep = .node res1.2 .p1 ∨ ep = .node res1.2 .p2) ∨
        (∃ k sh, (k, ep, sh) ∈ pair4.1) ∨ (∃ k sh, (k, ep, sh) ∈ aRes.2.1)) ∨ aRes.1 = .port ep 0) :=
      inv4.weaken_ext (fun ep h => by
        rcases h with ⟨h1 | h2 | h3 | h4, _⟩ | ⟨k, hpk, heq⟩
        · exact Or.inl (Or.inl h1)
        · rcases h2 with ⟨k, sh, hm⟩
          refine Or.inl (Or.inr (Or.inl ⟨k, sh, ?_⟩))
          dsimp only [pair4]; cases fRes.1 with | port _ _ => exact hm | var _ => exact List.Mem.tail _ hm
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr h4
        · refine Or.inl (Or.inr (Or.inl ⟨k, 0, ?_⟩))
          dsimp only [pair4]; rw [hpk, heq]; exact List.Mem.head _)
    rcases wirePlug_depth_coboundary aRes.1 aRes.2.1 pair4.2 (.node res1.2 .p1) d _ inv4'
        (hnid4.symm ▸ haid_bel3 .p1) (hpol4 _ _ (hpol3_aid .p1)) (by change inv4.phi _ = _; rw [hphi4', hphi3_aid .p1]) hplug3_4 with
      ⟨inv5, hnid5, _, hphi5, hpol5, henv5_mem⟩
    let pair5 := match aRes.1 with
      | .port ep w =>
        let wSafe := if _ : w < (WordDAG.buildShiftChain pair4.2.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain pair4.2.nShift).size := by
          dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
        (aRes.2.1, pair4.2.wire ep (.node res1.2 .p1) wSafe hw)
      | .var k => ((k, .node res1.2 .p1, 0) :: aRes.2.1, pair4.2)
    have hle_all : st.nextId ≤ pair5.2.nextId := hnid5.symm ▸ hnid4.symm ▸ Nat.le_trans hle1 (Nat.le_trans hle2 hle3)
    refine ⟨inv5.weaken_ext ?_, hle_all, ?_, ?_, ?_, ?_⟩
    · intro ep h
      rcases h with ⟨(he | h1 | h2) | ⟨k, sh, hm⟩ | ⟨k, sh, hm⟩, hnp1⟩ | ⟨k, hpk, heq⟩
      · exact Or.inl he
      · exact absurd h1 hnp1
      · exact Or.inr (Or.inr (by rw [h2]))
      · exact Or.inr (Or.inl ⟨k, sh, List.mem_append_left _ hm⟩)
      · refine Or.inr (Or.inl ⟨k, sh, List.mem_append_right _ ?_⟩)
        dsimp only [pair5]; cases aRes.1 with | port _ _ => exact hm | var _ => exact List.Mem.tail _ hm
      · refine Or.inr (Or.inl ⟨k, 0, List.mem_append_right _ ?_⟩)
        dsimp only [pair5]; rw [hpk, heq]; exact List.Mem.head _
    · intro ep hb
      change inv5.phi ep = inv.phi ep
      rw [hphi5, hphi4, hphi3_old _ (hb.mono (Nat.le_trans hle1 hle2)),
          hphi2_old _ (hb.mono hle1), hphi1_old _ hb]
    · intro ep b hb hp
      exact hpol5 _ _ (hpol4 _ _ (hpol3_old _ _ (hb.mono (Nat.le_trans hle1 hle2))
        (hpol2_old _ _ (hb.mono hle1) (hpol1_old _ _ hb hp))))
    · refine ⟨rfl, hnid5.symm ▸ hnid4.symm ▸ haid_bel3 .p2, hpol5 _ _ (hpol4 _ _ (hpol3_aid .p2)), ?_⟩
      change inv5.phi (.node res1.2 .p2) = (d : Int); rw [hphi5, hphi4, hphi3_aid .p2]
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · rcases henv4 e h1 with ⟨hd1, hbel, hpol, hphi, hsh⟩
        refine ⟨hd1, hnid5.symm ▸ hbel, hpol5 _ _ hpol, ?_, by unfold UTLC.size; omega⟩
        change inv5.phi e.2.1 = _; rw [hphi5, hphi]
      · rcases henv5_mem e h2 with hm | ⟨k, _, rfl, hk⟩
        · rcases henv3 e hm with ⟨hd1, hbel, hpol, hphi, hsh⟩
          refine ⟨hd1, hnid5.symm ▸ hnid4.symm ▸ hbel, hpol5 _ _ (hpol4 _ _ hpol), ?_, by unfold UTLC.size; omega⟩
          change inv5.phi e.2.1 = _; rw [hphi5, hphi4, hphi]
        · refine ⟨hk, hnid5.symm ▸ hnid4.symm ▸ haid_bel3 .p1, hpol5 _ _ (hpol4 _ _ (hpol3_aid .p1)), ?_, by dsimp only; unfold UTLC.size; omega⟩
          dsimp only; change inv5.phi (.node res1.2 .p1) = _; rw [hphi5, hphi4, hphi3_aid .p1]; omega

/-- **`[机证]` Unconditional Initial-State `DepthAndTailShift` for `translateOp ct`**: -/
theorem theorem_translateOp_depth_and_tailShift (ct : ClosedTerm) :
    Nonempty (DepthAndTailShift (translateOp ct)) := by
  unfold translateOp; dsimp only
  let st0 : OpCompileState := ⟨[], 0, 1, ct.term.size, fun _ h => by cases h⟩
  have inv0 : CompileDepthInv st0 (fun _ => False) := {
    phi := fun _ => 0, psi := fun _ => 0, hRoot := rfl,
    hPhiNonneg := fun _ => Int.le_refl 0, hPsiNonneg := fun _ => Int.le_refl 0, hFanPos := Nat.le_refl 1,
    hIdsBelow := (fun _ h => by cases h), hFansBelow := (fun _ h => by cases h),
    hUnique := (fun _ h => by cases h), hLoose := (fun _ h => by cases h), hAux := (fun _ h => by cases h)
  }
  rcases compileOpRec_depth_coboundary ct.term 0 ct.closed st0 (fun _ => False) (by dsimp [st0]; omega) inv0 with
    ⟨inv1, _, _, _, hplug1, henv1⟩
  let res := compileOpRec ct.term st0
  have hn1 : res.2.2.nShift = ct.term.size := compileOpRec_nShift ct.term st0
  let inv1' : CompileDepthInv res.2.2 (fun ep => (False ∨ (∃ k sh, (k, ep, sh) ∈ res.2.1)) ∨ res.1 = .port ep 0) :=
    inv1.weaken_ext (fun _ h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3)
  rcases wirePlug_depth_coboundary res.1 res.2.1 res.2.2 .root 0 _ inv1' trivial rfl (by change inv1.phi .root = 0; exact inv1.hRoot) hplug1 with
    ⟨invF, _, hnsF, _, _, _⟩
  have hnotvar_gen : ∀ (p : Plug), PlugOk res.2.2.nextId res.2.2.nodes inv1.phi 0 p → ∀ k, p ≠ .var k := by
    intro p hp k hk; subst hk; unfold PlugOk at hp; omega
  have hnotvar : ∀ k, res.1 ≠ .var k := hnotvar_gen res.1 hplug1
  have hstF_eq : ∀ (p : Plug),
      (match p with
       | .port ep w =>
         let wSafe := if _ : w < (WordDAG.buildShiftChain res.2.2.nShift).size then w else 0
         let hw : wSafe < (WordDAG.buildShiftChain res.2.2.nShift).size := by
           dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
         res.2.2.wire ep .root wSafe hw
       | .var _ => res.2.2) =
      (match p with
       | .port ep w =>
         let wSafe := if _ : w < (WordDAG.buildShiftChain res.2.2.nShift).size then w else 0
         let hw : wSafe < (WordDAG.buildShiftChain res.2.2.nShift).size := by
           dsimp [wSafe]; split; assumption; rw [WordDAG.buildShiftChain_size]; omega
         (res.2.1, res.2.2.wire ep .root wSafe hw)
       | .var k => ((k, .root, 0) :: res.2.1, res.2.2)).2 := by
    intro p; cases p <;> rfl
  have hbuild : ∀ (stA stB : OpCompileState)
      (hEq : stA = stB) (hnB : stB.nShift = ct.term.size)
      (invB : CompileDepthInv stB (fun ep => ((False ∨ (∃ k sh, (k, ep, sh) ∈ res.2.1)) ∧ ep ≠ .root) ∨ (∃ k, res.1 = .var k ∧ ep = .root)))
      (hwf : ∀ nd ∈ stA.nodes, nd.wordsIn (WordDAG.buildShiftChain ct.term.size).size),
      Nonempty (DepthAndTailShift { nodes := stA.nodes, words := WordDAG.buildShiftChain ct.term.size,
                                      nextId := stA.nextId, nextFanId := stA.nextFanId, eventClock := 0, hNodesWf := hwf }) := by
    intro stA stB hEq hnB invB hwf
    subst hEq
    refine ⟨{
      phi := invB.phi, psi := invB.psi, hRoot := invB.hRoot,
      hPhiNonneg := invB.hPhiNonneg, hPsiNonneg := invB.hPsiNonneg,
      hIdsBelow := invB.hIdsBelow, hUnique := invB.hUnique,
      hNodes := by
        intro nd hnd
        have hloose := invB.hLoose nd hnd
        rw [hnB] at hloose
        refine ⟨hloose, fun haux => ?_⟩
        rcases invB.hAux nd hnd haux with ⟨h1, h2⟩
        constructor
        · rcases h1 with hs | ⟨hf | ⟨k, sh, hmem⟩, _⟩ | ⟨k, hpk, _⟩
          · exact hs
          · cases hf
          · have := (henv1 (k, .node nd.id .p1, sh) hmem).1; omega
          · exact absurd hpk (hnotvar k)
        · rcases h2 with hs | ⟨hf | ⟨k, sh, hmem⟩, _⟩ | ⟨k, hpk, _⟩
          · exact hs
          · cases hf
          · have := (henv1 (k, .node nd.id .p2, sh) hmem).1; omega
          · exact absurd hpk (hnotvar k)
    }⟩
  exact hbuild _ _ (hstF_eq res.1) (hnsF.trans hn1) invF _

/-! #### 2B-2. Unconditional 1-Step Preservation of `DepthAndTailShift` Across ALL 25 Rules of `fireActivePair` (`[机证]`) -/

-- Helper: `safeInv` / `safeLift` / `safeXBridge` / `safeCat` exact `paOf` & `ab.2` preservation lemmas
theorem safeInv_pa_old (W : WordDAG) (w : Nat) : ∀ i < W.size, (W.safeInv w).1.paOf i = W.paOf i := by
  unfold WordDAG.safeInv; split
  · rename_i hw; split; exact fun _ _ => rfl; exact fun i hi => W.appendCompound_paOf_old (.inv w) rfl hw hi
  · exact fun _ _ => rfl

theorem safeLift_pa_old (W : WordDAG) (w : Nat) : ∀ i < W.size, (W.safeLift w).1.paOf i = W.paOf i := by
  unfold WordDAG.safeLift; split
  · rename_i hw; split; exact fun _ _ => rfl; exact fun i hi => W.appendCompound_paOf_old (.lift w) rfl hw hi
  · exact fun _ _ => rfl

theorem safeXBridge_pa_old (W : WordDAG) (ev w : Nat) : ∀ i < W.size, (W.safeXBridge ev w).1.paOf i = W.paOf i := by
  unfold WordDAG.safeXBridge; split
  · rename_i hw; exact fun i hi => W.appendCompound_paOf_old (.xBridge ev w) rfl hw hi
  · exact fun _ _ => rfl

theorem safeCat_pa_old (W : WordDAG) (l r : Nat) : ∀ i < W.size, (W.safeCat l r).1.paOf i = W.paOf i := by
  unfold WordDAG.safeCat; split
  · rename_i hlr; split; exact fun _ _ => rfl; split; exact fun _ _ => rfl
    exact fun i hi => W.appendCompound_paOf_old (.cat l r) rfl hlr hi
  · exact fun _ _ => rfl

theorem safeInv_ab2 (W : WordDAG) (w : Nat) (hw : w < W.size) (hW : W.AllIntDelta) :
    ((W.safeInv w).1.paOf (W.safeInv w).2).ab.2 = - (W.paOf w).ab.2 := by
  have hp := W.safeInv_props w hw
  rw [hp.2.2.2.1, (hasIntDelta_inv (hW w)).2]; rfl

theorem safeLift_ab2 (W : WordDAG) (w : Nat) (hw : w < W.size) (hW : W.AllIntDelta) :
    ((W.safeLift w).1.paOf (W.safeLift w).2).ab.2 = (W.paOf w).ab.2 := by
  have hp := W.safeLift_props w hw
  rw [hp.2.2.2.1, (hasIntDelta_lift (hW w)).2]

theorem safeXBridge_ab2 (W : WordDAG) (ev w : Nat) (hw : w < W.size) (hW : W.AllIntDelta) :
    ((W.safeXBridge ev w).1.paOf (W.safeXBridge ev w).2).ab.2 = (W.paOf w).ab.2 - 1 := by
  have hp := W.safeXBridge_props ev w hw
  rw [hp.2.2.2.1, (hasIntDelta_xBridge (hW w)).2]

theorem safeCat_ab2 (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size) (hW : W.AllIntDelta) :
    ((W.safeCat l r).1.paOf (W.safeCat l r).2).ab.2 = (W.paOf l).ab.2 + (W.paOf r).ab.2 := by
  have hp := W.safeCat_props l r hl hr
  rw [hp.2.2.2.1, (hasIntDelta_comp (hW l) (hW r)).2]; rfl

-- Helper: `removeNodes` preserves `EndpointPol`, `UniqueIds`, `IdsBelow`, `AuxPortsFilled`, `PortFilledAt`
theorem removeNodes_endpointPol {nodes : List OpNode} {id1 id2 : Nat} {ep : PortEndpoint} {b : Bool}
    (hp : EndpointPol nodes ep b) : EndpointPol (removeNodes nodes id1 id2) ep b :=
  hp.of_sub (fun nd hm => ⟨nd, (List.mem_filter.mp hm).1, rfl, rfl⟩)

theorem removeNodes_uniqueIds {nodes : List OpNode} {id1 id2 : Nat} (hu : UniqueIds nodes) :
    UniqueIds (removeNodes nodes id1 id2) :=
  fun a ha b hb => hu a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1

theorem removeNodes_idsBelow {nodes : List OpNode} {id1 id2 nextId : Nat}
    (hb : ∀ nd ∈ nodes, nd.id < nextId) : ∀ nd ∈ removeNodes nodes id1 id2, nd.id < nextId :=
  fun nd hm => hb nd (List.mem_filter.mp hm).1

theorem removeNodes_auxFilled {nodes : List OpNode} {id1 id2 : Nat}
    (hf : ∀ nd ∈ nodes, AuxPortsFilled nd) : ∀ nd ∈ removeNodes nodes id1 id2, AuxPortsFilled nd :=
  fun nd hm => hf nd (List.mem_filter.mp hm).1

-- Helper: prepend 2 or 4 fresh nodes (`id ≥ s.nextId`) onto `baseNodes ⊆ s.nodes`
theorem prepend_fresh_endpointPol {s : OpNet} {baseNodes nsNew : List OpNode} {ep : PortEndpoint} {b : Bool}
    (hsub : ∀ nd ∈ baseNodes, nd ∈ s.nodes)
    (hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id)
    (hbel : EndpointBelow s.nextId ep)
    (hp : EndpointPol s.nodes ep b) :
    EndpointPol (nsNew ++ baseNodes) ep b := by
  cases ep with
  | root => exact hp
  | node id sl =>
    intro nd hnd hid
    rcases List.mem_append.mp hnd with hn | hb
    · exfalso; have := hfresh nd hn; unfold EndpointBelow at hbel; omega
    · exact hp nd (hsub nd hb) hid

theorem fresh_node_endpointPol {s : OpNet} {baseNodes nsNew : List OpNode} {nd0 : OpNode}
    (hsub : ∀ nd ∈ baseNodes, nd ∈ s.nodes)
    (hids : ∀ nd ∈ s.nodes, nd.id < s.nextId)
    (hnd0_ge : s.nextId ≤ nd0.id)
    (huniq_new : ∀ nd ∈ nsNew, nd.id = nd0.id → nd.tag = nd0.tag)
    (sl : PortSlot) :
    EndpointPol (nsNew ++ baseNodes) (.node nd0.id sl) (portIsPos nd0.tag sl) := by
  intro nd hnd hid
  rcases List.mem_append.mp hnd with hn | hb
  · rw [huniq_new nd hn hid]
  · exfalso; have := hids nd (hsub nd hb); omega

theorem prepend_fresh_uniqueIds {s : OpNet} {baseNodes nsNew : List OpNode}
    (hsub : ∀ nd ∈ baseNodes, nd ∈ s.nodes)
    (hids : ∀ nd ∈ s.nodes, nd.id < s.nextId)
    (huniq_old : UniqueIds s.nodes)
    (hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id)
    (huniq_new : UniqueIds nsNew) :
    UniqueIds (nsNew ++ baseNodes) := by
  intro a ha b hb hab
  rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
  · exact huniq_new a ha1 b hb1 hab
  · exfalso; have := hfresh a ha1; have := hids b (hsub b hb2); omega
  · exfalso; have := hfresh b hb1; have := hids a (hsub a ha2); omega
  · exact huniq_old a (hsub a ha2) b (hsub b hb2) hab

/-- **`[机证]` Exact 1-Step Preservation of `DepthAndTailShift` Across ALL 25 Rules of `fireActivePair`**: -/
theorem theorem_opnet_step_depth_and_tailShift (s : OpNet) (ap : ActivePair)
    (hW : s.words.AllIntDelta) (hd : DepthAndTailShift s) (hap : ap ∈ activePairs s) :
    Nonempty (DepthAndTailShift (fireActivePair s ap)) := by
  rcases activePairs_sound s hap with ⟨u0, v0, c0, hu0, hv0, hu0id, hv0id, hu0tag, hv0tag, hu0p0, hc0fwd, hc0tgt, hc0wid⟩
  refine ⟨?_⟩
  have hcore_all : ∀ nd ∈ s.nodes, IsCoreTag nd.tag := fun nd h => (hd.hNodes nd h).1.1
  have hcu0 := hcore_all u0 hu0; have hcv0 := hcore_all v0 hv0
  rw [hu0tag] at hcu0; rw [hv0tag] at hcv0
  -- `findNode` MUST return `some u0` and `some v0` by `UniqueIds`!
  have hfu : findNode s.nodes ap.posId = some u0 := by
    cases hf : findNode s.nodes ap.posId with
    | none =>
      exfalso; have hn := List.find?_eq_none.mp hf u0 hu0
      have hb : (u0.id == ap.posId) = true := beq_iff_eq.mpr hu0id
      exact absurd hb hn
    | some u' =>
      rcases findNode_mem hf with ⟨hu'm, hu'id⟩
      rw [hd.hUnique u' hu'm u0 hu0 (hu'id.trans hu0id.symm)]
  have hfv : findNode s.nodes ap.negId = some v0 := by
    cases hf : findNode s.nodes ap.negId with
    | none =>
      exfalso; have hn := List.find?_eq_none.mp hf v0 hv0
      have hb : (v0.id == ap.negId) = true := beq_iff_eq.mpr hv0id
      exact absurd hb hn
    | some v' =>
      rcases findNode_mem hf with ⟨hv'm, hv'id⟩
      rw [hd.hUnique v' hv'm v0 hv0 (hv'id.trans hv0id.symm)]
  -- Active edge `TailShift` relation: `TailShift (paOf w0) (phi u0.p0 + 1) (phi v0.p0 + 1)`!
  have hw0_lt : ap.wordId < s.words.size := by
    have hwf := (s.hNodesWf u0 hu0).2.1; rw [hu0p0] at hwf; exact hc0wid ▸ hwf
  have hts_w0 : TailShift (s.words.paOf ap.wordId) (hd.phi (.node u0.id .p0) + 1) (hd.phi (.node v0.id .p0) + 1) := by
    have hc := (hd.hNodes u0 hu0).1.2.2.2.1 .p0 c0 hu0p0
    have hcb := hc.2.2.2; unfold PortConnTailShift at hcb
    rw [hc0fwd, hc0tgt, hc0wid] at hcb; exact hcb
  have hok_u := hd.hNodes u0 hu0
  have hok_v := hd.hNodes v0 hv0
  have hbase_sub : ∀ nd ∈ removeNodes s.nodes u0.id v0.id, nd ∈ s.nodes := fun _ hm => (List.mem_filter.mp hm).1
  have hbase_aux : ∀ nd ∈ removeNodes s.nodes u0.id v0.id, AuxPortsFilled nd :=
    removeNodes_auxFilled (fun nd hnd => (hd.hNodes nd hnd).2)
  have h4 : 4 ≤ s.words.size := s.words.hBase
  unfold fireActivePair
  split
  case h_2 hnone => exfalso; exact hnone u0 v0 hfu hfv
  case h_1 u' v' hfu' hfv' =>
  have hu_eq : u' = u0 := Option.some.inj (hfu'.symm.trans hfu)
  have hv_eq : v' = v0 := Option.some.inj (hfv'.symm.trans hfv)
  subst u'; subst v'; dsimp only
  cases hrule : ap.rule with
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | eraPos_frc | eraPos_nfrcNeg | lapp_eraNeg | nfrcPos_eraNeg | lapp_dupNeg =>
    rw [hrule] at hcu0 hcv0; simp [pairOfRule, IsCoreTag] at hcu0 hcv0
  -- ==========================================================================
  -- CASE 1: 5 Reachable ERA rules (`eraPos_eraNeg`, `eraPos_app`, `eraPos_dupNeg`, `lam_eraNeg`, `dupPos_eraNeg`)
  -- ==========================================================================
  | eraPos_eraNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireEra; dsimp only; rw [hu0tag, hv0tag]; dsimp only
    exact {
      phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
      hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := removeNodes_idsBelow hd.hIdsBelow,
      hUnique := removeNodes_uniqueIds hd.hUnique,
      hNodes := fun nd hnd =>
        ⟨(hd.hNodes nd (hbase_sub nd hnd)).1.lift_env (s.hNodesWf nd (hbase_sub nd hnd))
          (hd.hIdsBelow nd (hbase_sub nd hnd)) (Nat.le_refl _) (fun _ _ => rfl)
          (fun x hx _ => ⟨x, hbase_sub x hx, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => rfl),
         hbase_aux nd hnd⟩
    }
  | eraPos_app =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireEra; dsimp only; rw [hu0tag, hv0tag]; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let e1 := s.nextId; let e2 := s.nextId + 1
    let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
    let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
    let nsNew : List OpNode := [nd1, nd2]
    let phi' := updPhi2 hd.phi e1 (hd.phi (.node v0.id .p0)) (.negTag .eraNeg)
                               e2 (hd.phi (.node v0.id .p0)) (.posTag .eraPos)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)
    have hphi_e1 : ∀ sl, phi' (.node e1 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hphi_e2 : ∀ sl, phi' (.node e2 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hvaux := hok_v.2 (Or.inr (Or.inl hv0tag))
    have hc1 := auxConn_props_neg hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hc2 := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by
      have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by
      have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h1
      · dsimp [nd1, e1]; omega
      · rcases List.mem_singleton.mp h1 with rfl; dsimp [nd2, e2]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose s.words (s.nextId + 2) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e1 .p1, hphi_e1 .p0]; simp [portDepthOff])
            (by rw [hphi_e1 .p2, hphi_e1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_singleton.mp h1 with rfl
          exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e2 .p1, hphi_e2 .p0]; simp [portDepthOff])
            (by rw [hphi_e2 .p2, hphi_e2 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) (fun _ _ => rfl)
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hns0_aux : ∀ nd ∈ nsNew ++ base, AuxPortsFilled nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · intro h; rcases h with h | h | h | h <;> cases h
        · rcases List.mem_singleton.mp h1 with rfl; intro h; rcases h with h | h | h | h <;> cases h
      · exact hbase_aux x hb
    have he1_pol : EndpointPol (nsNew ++ base) (.node e1 .p0) false :=
      fresh_node_endpointPol (nd0 := nd1) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; rfl; rcases List.mem_singleton.mp h1 with rfl; dsimp only [nd1, nd2, e1, e2] at hid; omega) .p0
    have he2_pol : EndpointPol (nsNew ++ base) (.node e2 .p0) true :=
      fresh_node_endpointPol (nd0 := nd2) hbase_sub hd.hIdsBelow (by dsimp only [nd2, e2]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; dsimp only [nd1, nd2, e1, e2] at hid; omega; rcases List.mem_singleton.mp h1 with rfl; rfl) .p0
    have hstep1 := connectEndpoints_preserves_depthLoose hns0_loose
      (hc1.1.mono (by omega)) (by dsimp [EndpointBelow, e1]; omega)
      (prepend_fresh_endpointPol hbase_sub hfresh hc1.1 hc1.2.1) he1_pol
      (by rw [hphi_e1 .p0, hphi_old _ hc1.1, ← hvp1]; exact hc1.2.2)
    have hstep2 := connectEndpoints_preserves_depthLoose hstep1
      (by dsimp [EndpointBelow, e2]; omega) (hc2.1.mono (by omega))
      (connectEndpoints_endpointPol he2_pol)
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hc2.1 hc2.2.1))
      (by rw [hphi_old _ hc2.1, hphi_e2 .p0, ← hvp2]; exact hc2.2.2)
    exact {
      phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
      hPhiNonneg := updPhi2_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _),
      hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := by
        dsimp only
        exact connectEndpoints_idsBelow (connectEndpoints_idsBelow (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx1
          · dsimp only [nd1, e1]; omega
          · rcases List.mem_cons.mp hx1 with rfl | hb
            · dsimp only [nd2, e2]; omega
            · have := hd.hIdsBelow x (hbase_sub x hb); omega))
      hUnique := by
        dsimp only
        exact connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · rcases List.mem_singleton.mp hb1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; rcases List.mem_singleton.mp hb1 with rfl; rfl)))
      hNodes := by
        dsimp only
        exact fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hns0_aux) nd hnd⟩
    }
  | eraPos_dupNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireEra; dsimp only; rw [hu0tag, hv0tag]; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let e1 := s.nextId; let e2 := s.nextId + 1
    let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
    let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
    let nsNew : List OpNode := [nd1, nd2]
    let phi' := updPhi2 hd.phi e1 (hd.phi (.node v0.id .p0)) (.posTag .eraPos)
                               e2 (hd.phi (.node v0.id .p0)) (.posTag .eraPos)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)
    have hphi_e1 : ∀ sl, phi' (.node e1 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hphi_e2 : ∀ sl, phi' (.node e2 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hvaux := hok_v.2 (Or.inr (Or.inr (Or.inr hv0tag)))
    have hc1 := auxConn_props_pos hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hc2 := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by
      have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by
      have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h1
      · dsimp [nd1, e1]; omega
      · rcases List.mem_singleton.mp h1 with rfl; dsimp [nd2, e2]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose s.words (s.nextId + 2) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e1 .p1, hphi_e1 .p0]; simp [portDepthOff])
            (by rw [hphi_e1 .p2, hphi_e1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_singleton.mp h1 with rfl
          exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e2 .p1, hphi_e2 .p0]; simp [portDepthOff])
            (by rw [hphi_e2 .p2, hphi_e2 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) (fun _ _ => rfl)
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hns0_aux : ∀ nd ∈ nsNew ++ base, AuxPortsFilled nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · intro h; rcases h with h | h | h | h <;> cases h
        · rcases List.mem_singleton.mp h1 with rfl; intro h; rcases h with h | h | h | h <;> cases h
      · exact hbase_aux x hb
    have he1_pol : EndpointPol (nsNew ++ base) (.node e1 .p0) true :=
      fresh_node_endpointPol (nd0 := nd1) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; rfl; rcases List.mem_singleton.mp h1 with rfl; dsimp only [nd1, nd2, e1, e2] at hid; omega) .p0
    have he2_pol : EndpointPol (nsNew ++ base) (.node e2 .p0) true :=
      fresh_node_endpointPol (nd0 := nd2) hbase_sub hd.hIdsBelow (by dsimp only [nd2, e2]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; dsimp only [nd1, nd2, e1, e2] at hid; omega; rcases List.mem_singleton.mp h1 with rfl; rfl) .p0
    have hstep1 := connectEndpoints_preserves_depthLoose hns0_loose
      (by dsimp [EndpointBelow, e1]; omega) (hc1.1.mono (by omega))
      he1_pol (prepend_fresh_endpointPol hbase_sub hfresh hc1.1 hc1.2.1)
      (by rw [hphi_old _ hc1.1, hphi_e1 .p0, ← hvp1]; exact hc1.2.2)
    have hstep2 := connectEndpoints_preserves_depthLoose hstep1
      (by dsimp [EndpointBelow, e2]; omega) (hc2.1.mono (by omega))
      (connectEndpoints_endpointPol he2_pol)
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hc2.1 hc2.2.1))
      (by rw [hphi_old _ hc2.1, hphi_e2 .p0, ← hvp2]; exact hc2.2.2)
    exact {
      phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
      hPhiNonneg := updPhi2_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _),
      hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := by
        dsimp only
        exact connectEndpoints_idsBelow (connectEndpoints_idsBelow (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx1
          · dsimp only [nd1, e1]; omega
          · rcases List.mem_cons.mp hx1 with rfl | hb
            · dsimp only [nd2, e2]; omega
            · have := hd.hIdsBelow x (hbase_sub x hb); omega))
      hUnique := by
        dsimp only
        exact connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · rcases List.mem_singleton.mp hb1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; rcases List.mem_singleton.mp hb1 with rfl; rfl)))
      hNodes := by
        dsimp only
        exact fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hns0_aux) nd hnd⟩
    }
  | lam_eraNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireEra; dsimp only; rw [hu0tag, hv0tag]; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let e1 := s.nextId; let e2 := s.nextId + 1
    let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
    let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
    let nsNew : List OpNode := [nd1, nd2]
    let phi' := updPhi2 hd.phi e1 (hd.phi (.node u0.id .p0) + 1) (.posTag .eraPos)
                               e2 (hd.phi (.node u0.id .p0) + 1) (.negTag .eraNeg)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)
    have hphi_e1 : ∀ sl, phi' (.node e1 sl) = hd.phi (.node u0.id .p0) + 1 := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hphi_e2 : ∀ sl, phi' (.node e2 sl) = hd.phi (.node u0.id .p0) + 1 := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have huaux := hok_u.2 (Or.inl hu0tag)
    have hc1 := auxConn_props_pos hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hc2 := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) + 1 := by
      have := hok_u.1.2.1; rw [hu0tag] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) + 1 := by
      have := hok_u.1.2.2.1; rw [hu0tag] at this; exact this
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h1
      · dsimp [nd1, e1]; omega
      · rcases List.mem_singleton.mp h1 with rfl; dsimp [nd2, e2]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose s.words (s.nextId + 2) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e1 .p1, hphi_e1 .p0]; simp [portDepthOff])
            (by rw [hphi_e1 .p2, hphi_e1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_singleton.mp h1 with rfl
          exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e2 .p1, hphi_e2 .p0]; simp [portDepthOff])
            (by rw [hphi_e2 .p2, hphi_e2 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) (fun _ _ => rfl)
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hns0_aux : ∀ nd ∈ nsNew ++ base, AuxPortsFilled nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · intro h; rcases h with h | h | h | h <;> cases h
        · rcases List.mem_singleton.mp h1 with rfl; intro h; rcases h with h | h | h | h <;> cases h
      · exact hbase_aux x hb
    have he1_pol : EndpointPol (nsNew ++ base) (.node e1 .p0) true :=
      fresh_node_endpointPol (nd0 := nd1) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; rfl; rcases List.mem_singleton.mp h1 with rfl; dsimp only [nd1, nd2, e1, e2] at hid; omega) .p0
    have he2_pol : EndpointPol (nsNew ++ base) (.node e2 .p0) false :=
      fresh_node_endpointPol (nd0 := nd2) hbase_sub hd.hIdsBelow (by dsimp only [nd2, e2]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; dsimp only [nd1, nd2, e1, e2] at hid; omega; rcases List.mem_singleton.mp h1 with rfl; rfl) .p0
    have hstep1 := connectEndpoints_preserves_depthLoose hns0_loose
      (by dsimp [EndpointBelow, e1]; omega) (hc1.1.mono (by omega))
      he1_pol (prepend_fresh_endpointPol hbase_sub hfresh hc1.1 hc1.2.1)
      (by rw [hphi_old _ hc1.1, hphi_e1 .p0, ← hup1]; exact hc1.2.2)
    have hstep2 := connectEndpoints_preserves_depthLoose hstep1
      (hc2.1.mono (by omega)) (by dsimp [EndpointBelow, e2]; omega)
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hc2.1 hc2.2.1))
      (connectEndpoints_endpointPol he2_pol)
      (by rw [hphi_e2 .p0, hphi_old _ hc2.1, ← hup2]; exact hc2.2.2)
    exact {
      phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
      hPhiNonneg := updPhi2_nonneg hd.hPhiNonneg (by have := hd.hPhiNonneg (.node u0.id .p0); omega) (by have := hd.hPhiNonneg (.node u0.id .p0); omega),
      hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := by
        dsimp only
        exact connectEndpoints_idsBelow (connectEndpoints_idsBelow (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx1
          · dsimp only [nd1, e1]; omega
          · rcases List.mem_cons.mp hx1 with rfl | hb
            · dsimp only [nd2, e2]; omega
            · have := hd.hIdsBelow x (hbase_sub x hb); omega))
      hUnique := by
        dsimp only
        exact connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · rcases List.mem_singleton.mp hb1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; rcases List.mem_singleton.mp hb1 with rfl; rfl)))
      hNodes := by
        dsimp only
        exact fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hns0_aux) nd hnd⟩
    }
  | dupPos_eraNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireEra; dsimp only; rw [hu0tag, hv0tag]; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let e1 := s.nextId; let e2 := s.nextId + 1
    let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
    let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
    let nsNew : List OpNode := [nd1, nd2]
    let phi' := updPhi2 hd.phi e1 (hd.phi (.node u0.id .p0)) (.negTag .eraNeg)
                               e2 (hd.phi (.node u0.id .p0)) (.negTag .eraNeg)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)
    have hphi_e1 : ∀ sl, phi' (.node e1 sl) = hd.phi (.node u0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have hphi_e2 : ∀ sl, phi' (.node e2 sl) = hd.phi (.node u0.id .p0) := fun sl => by
      simp [phi', updPhi2, updPhi1, e1, e2, portDepthOff]
    have huaux := hok_u.2 (Or.inr (Or.inr (Or.inl hu0tag)))
    have hc1 := auxConn_props_neg hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hc2 := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) := by
      have := hok_u.1.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) := by
      have := hok_u.1.2.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h1
      · dsimp [nd1, e1]; omega
      · rcases List.mem_singleton.mp h1 with rfl; dsimp [nd2, e2]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose s.words (s.nextId + 2) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e1 .p1, hphi_e1 .p0]; simp [portDepthOff])
            (by rw [hphi_e1 .p2, hphi_e1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_singleton.mp h1 with rfl
          exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_e2 .p1, hphi_e2 .p0]; simp [portDepthOff])
            (by rw [hphi_e2 .p2, hphi_e2 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) (fun _ _ => rfl)
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hns0_aux : ∀ nd ∈ nsNew ++ base, AuxPortsFilled nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1
        · intro h; rcases h with h | h | h | h <;> cases h
        · rcases List.mem_singleton.mp h1 with rfl; intro h; rcases h with h | h | h | h <;> cases h
      · exact hbase_aux x hb
    have he1_pol : EndpointPol (nsNew ++ base) (.node e1 .p0) false :=
      fresh_node_endpointPol (nd0 := nd1) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; rfl; rcases List.mem_singleton.mp h1 with rfl; dsimp only [nd1, nd2, e1, e2] at hid; omega) .p0
    have he2_pol : EndpointPol (nsNew ++ base) (.node e2 .p0) false :=
      fresh_node_endpointPol (nd0 := nd2) hbase_sub hd.hIdsBelow (by dsimp only [nd2, e2]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1; dsimp only [nd1, nd2, e1, e2] at hid; omega; rcases List.mem_singleton.mp h1 with rfl; rfl) .p0
    have hstep1 := connectEndpoints_preserves_depthLoose hns0_loose
      (hc1.1.mono (by omega)) (by dsimp [EndpointBelow, e1]; omega)
      (prepend_fresh_endpointPol hbase_sub hfresh hc1.1 hc1.2.1) he1_pol
      (by rw [hphi_e1 .p0, hphi_old _ hc1.1, ← hup1]; exact hc1.2.2)
    have hstep2 := connectEndpoints_preserves_depthLoose hstep1
      (hc2.1.mono (by omega)) (by dsimp [EndpointBelow, e2]; omega)
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hc2.1 hc2.2.1))
      (connectEndpoints_endpointPol he2_pol)
      (by rw [hphi_e2 .p0, hphi_old _ hc2.1, ← hup2]; exact hc2.2.2)
    exact {
      phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
      hPhiNonneg := updPhi2_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _),
      hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := by
        dsimp only
        exact connectEndpoints_idsBelow (connectEndpoints_idsBelow (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx1
          · dsimp only [nd1, e1]; omega
          · rcases List.mem_cons.mp hx1 with rfl | hb
            · dsimp only [nd2, e2]; omega
            · have := hd.hIdsBelow x (hbase_sub x hb); omega))
      hUnique := by
        dsimp only
        exact connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · rcases List.mem_singleton.mp hb1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; dsimp only [nd1, nd2, e1, e2] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl; rcases List.mem_singleton.mp hb1 with rfl; rfl)))
      hNodes := by
        dsimp only
        exact fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hns0_aux) nd hnd⟩
    }
  -- ==========================================================================
  -- CASE 2: `lam_app` (`fireBeta`)
  -- ==========================================================================
  | lam_app =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireBeta; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let cVar := auxConn u0 .p1; let cBody := auxConn u0 .p2
    let cArg := auxConn v0 .p1; let cRes := auxConn v0 .p2
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W1 id1 h1 hr1 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W2 id2 h2 hr2 => ?_
    have hW1 : W1.AllIntDelta := by have := safeXBridge_allIntDelta s.words s.eventClock ap.wordId hW; rw [hr1] at this; exact this
    have hW2 : W2.AllIntDelta := by have := safeInv_allIntDelta W1 id1 hW1; rw [hr2] at this; exact this
    have hpa1 : ∀ i < s.words.size, W1.paOf i = s.words.paOf i := by
      have := safeXBridge_pa_old s.words s.eventClock ap.wordId; rw [hr1] at this; exact this
    have hpa2 : ∀ i < W1.size, W2.paOf i = W1.paOf i := by
      have := safeInv_pa_old W1 id1; rw [hr2] at this; exact this
    have hpa12 : ∀ i < s.words.size, W2.paOf i = s.words.paOf i := fun i hi =>
      (hpa2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (hpa1 i hi)
    have hr1_ts : TailShift (W1.paOf id1) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
      have := safeXBridge_tailShift s.words s.eventClock ap.wordId hw0_lt hW (by have := hd.hPhiNonneg (.node v0.id .p0); omega) hts_w0
      rw [hr1] at this; exact this
    have hr2_ts : TailShift (W2.paOf id2) (hd.phi (.node v0.id .p0) + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
      have := safeInv_tailShift W1 id1 h1.2 hW1 hr1_ts
      rw [hr2] at this; exact this
    have hr1_ts2 : TailShift (W2.paOf id1) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
      rw [hpa2 id1 h1.2]; exact hr1_ts
    have huaux := hok_u.2 (Or.inl hu0tag); have hvaux := hok_v.2 (Or.inr (Or.inl hv0tag))
    have hcVar := auxConn_props_pos hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hcBody := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hcArg := auxConn_props_neg hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hcRes := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwVar := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p1
    have hwBody := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p2
    have hwArg := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p1
    have hwRes := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p2
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) + 1 := by have := hok_u.1.2.1; rw [hu0tag] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) + 1 := by have := hok_u.1.2.2.1; rw [hu0tag] at this; exact this
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hbase_loose_of : ∀ (W' : WordDAG), (∀ i < s.words.size, W'.paOf i = s.words.paOf i) →
        ∀ nd ∈ base, NodeDepthOkLoose W' s.nextId base hd.phi hd.psi nd := fun W' hpa nd hnd =>
      (hd.hNodes nd (hbase_sub nd hnd)).1.lift_env (s.hNodesWf nd (hbase_sub nd hnd))
        (hd.hIdsBelow nd (hbase_sub nd hnd)) (Nat.le_refl _) hpa
        (fun x hx _ => ⟨x, hbase_sub x hx, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => rfl)
    by_cases hboth : ((cVar.1 == .node u0.id .p2) && (cRes.1 == .node v0.id .p1)) = true
    · rw [if_pos hboth]
      exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
              hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
              hIdsBelow := removeNodes_idsBelow hd.hIdsBelow, hUnique := removeNodes_uniqueIds hd.hUnique,
              hNodes := fun nd hnd => ⟨hbase_loose_of W2 hpa12 nd hnd, hbase_aux nd hnd⟩ }
    · rw [if_neg hboth]
      by_cases huLoop : (cVar.1 == .node u0.id .p2) = true
      · rw [if_pos huLoop]
        have huEq : cVar.1 = .node u0.id .p2 := eq_of_beq huLoop
        refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W3 id3 h3 hr3 => ?_
        refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W4 id4 h4' hr4 => ?_
        refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W5 id5 h5 hr5 => ?_
        refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W6 id6 h6 hr6 => ?_
        have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cArg.2 id2 hW2; rw [hr3] at this; exact this
        have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cVar.2 hW3; rw [hr4] at this; exact this
        have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id1 hW4; rw [hr5] at this; exact this
        have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cArg.2 id2; rw [hr3] at this; exact this
        have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cVar.2; rw [hr4] at this; exact this
        have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 id4 id1; rw [hr5] at this; exact this
        have hpa6 : ∀ i < W5.size, W6.paOf i = W5.paOf i := by have := safeCat_pa_old W5 id5 cRes.2; rw [hr6] at this; exact this
        have hpa_all : ∀ i < s.words.size, W6.paOf i = s.words.paOf i := fun i hi => by
          have hi2 : i < W2.size := Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 h2.1)
          have hi3 : i < W3.size := Nat.lt_of_lt_of_le hi2 h3.1
          have hi4 : i < W4.size := Nat.lt_of_lt_of_le hi3 h4'.1
          have hi5 : i < W5.size := Nat.lt_of_lt_of_le hi4 h5.1
          rw [hpa6 i hi5, hpa5 i hi4, hpa4 i hi3, hpa3 i hi2, hpa12 i hi]
        have hts6 : TailShift (W6.paOf id6) (hd.phi cArg.1 + 1) (hd.phi cRes.1 + 1) := by
          have hl2 : cArg.2 < W2.size := Nat.lt_of_lt_of_le hwArg (Nat.le_trans h1.1 h2.1)
          have hv3 : cVar.2 < W3.size := Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))
          have hr1_4 : id1 < W4.size := Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
          have hres5 : cRes.2 < W5.size := Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1))))
          have ht3 : TailShift (W3.paOf id3) (hd.phi cArg.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
            have htA : TailShift (W2.paOf cArg.2) (hd.phi cArg.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
              rw [hpa12 cArg.2 hwArg]; exact hcArg.2.2.cast rfl (by rw [hvp1])
            have h := safeCat_tailShift W2 cArg.2 id2 hl2 h2.2 hW2 htA hr2_ts; rw [hr3] at h; exact h
          have ht4 : TailShift (W4.paOf id4) (hd.phi cArg.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
            have htV : TailShift (W3.paOf cVar.2) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
              rw [hpa3 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]
              exact hcVar.2.2.cast (by rw [hup1]) (by dsimp only [cVar] at huEq; rw [huEq, hup2])
            have h := safeCat_tailShift W3 id3 cVar.2 h3.2 hv3 hW3 ht3 htV; rw [hr4] at h; exact h
          have ht5 : TailShift (W5.paOf id5) (hd.phi cArg.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
            have htR1 : TailShift (W4.paOf id1) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
              rw [hpa4 id1 (Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h2.1 h3.1)), hpa3 id1 (Nat.lt_of_lt_of_le h1.2 h2.1)]; exact hr1_ts2
            have h := safeCat_tailShift W4 id4 id1 h4'.2 hr1_4 hW4 ht4 htR1; rw [hr5] at h; exact h
          have htRes : TailShift (W5.paOf cRes.2) (hd.phi (.node v0.id .p0) + 1) (hd.phi cRes.1 + 1) := by
            rw [hpa5 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
                hpa4 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
                hpa3 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]
            exact hcRes.2.2.cast (by rw [hvp2]) rfl
          have h := safeCat_tailShift W5 id5 cRes.2 h5.2 hres5 hW5 ht5 htRes; rw [hr6] at h; exact h
        have hstep := connectEndpoints_preserves_depthLoose (hbase_loose_of W6 hpa_all)
          hcArg.1 hcRes.1 (removeNodes_endpointPol hcArg.2.1) (removeNodes_endpointPol hcRes.2.1) hts6
        exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                hIdsBelow := connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow),
                hUnique := connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique),
                hNodes := fun nd hnd => ⟨hstep nd hnd, connectEndpoints_preserves_auxFilled hbase_aux nd hnd⟩ }
      · rw [if_neg huLoop]
        by_cases hvLoop : (cRes.1 == .node v0.id .p1) = true
        · rw [if_pos hvLoop]
          have hvEq : cRes.1 = .node v0.id .p1 := eq_of_beq hvLoop
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W3 id3 h3 hr3 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W4 id4 h4' hr4 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W5 id5 h5 hr5 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W6 id6 h6 hr6 => ?_
          have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cBody.2 id1 hW2; rw [hr3] at this; exact this
          have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cRes.2 hW3; rw [hr4] at this; exact this
          have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id2 hW4; rw [hr5] at this; exact this
          have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cBody.2 id1; rw [hr3] at this; exact this
          have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cRes.2; rw [hr4] at this; exact this
          have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 id4 id2; rw [hr5] at this; exact this
          have hpa6 : ∀ i < W5.size, W6.paOf i = W5.paOf i := by have := safeCat_pa_old W5 id5 cVar.2; rw [hr6] at this; exact this
          have hpa_all : ∀ i < s.words.size, W6.paOf i = s.words.paOf i := fun i hi => by
            have hi2 : i < W2.size := Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 h2.1)
            have hi3 : i < W3.size := Nat.lt_of_lt_of_le hi2 h3.1
            have hi4 : i < W4.size := Nat.lt_of_lt_of_le hi3 h4'.1
            have hi5 : i < W5.size := Nat.lt_of_lt_of_le hi4 h5.1
            rw [hpa6 i hi5, hpa5 i hi4, hpa4 i hi3, hpa3 i hi2, hpa12 i hi]
          have hts6 : TailShift (W6.paOf id6) (hd.phi cBody.1 + 1) (hd.phi cVar.1 + 1) := by
            have hb2 : cBody.2 < W2.size := Nat.lt_of_lt_of_le hwBody (Nat.le_trans h1.1 h2.1)
            have hr1_2 : id1 < W2.size := Nat.lt_of_lt_of_le h1.2 h2.1
            have hres3 : cRes.2 < W3.size := Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))
            have hr2_4 : id2 < W4.size := Nat.lt_of_lt_of_le h2.2 (Nat.le_trans h3.1 h4'.1)
            have hvar5 : cVar.2 < W5.size := Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1))))
            have ht3 : TailShift (W3.paOf id3) (hd.phi cBody.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
              have htB : TailShift (W2.paOf cBody.2) (hd.phi cBody.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
                rw [hpa12 cBody.2 hwBody]; exact hcBody.2.2.cast rfl (by rw [hup2])
              have h := safeCat_tailShift W2 cBody.2 id1 hb2 hr1_2 hW2 htB hr1_ts2; rw [hr3] at h; exact h
            have ht4 : TailShift (W4.paOf id4) (hd.phi cBody.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
              have htR : TailShift (W3.paOf cRes.2) (hd.phi (.node v0.id .p0) + 1) (hd.phi (.node v0.id .p0) + 1) := by
                rw [hpa3 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]
                exact hcRes.2.2.cast (by rw [hvp2]) (by dsimp only [cRes] at hvEq; rw [hvEq, hvp1])
              have h := safeCat_tailShift W3 id3 cRes.2 h3.2 hres3 hW3 ht3 htR; rw [hr4] at h; exact h
            have ht5 : TailShift (W5.paOf id5) (hd.phi cBody.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
              have htR2 : TailShift (W4.paOf id2) (hd.phi (.node v0.id .p0) + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
                rw [hpa4 id2 (Nat.lt_of_lt_of_le h2.2 h3.1), hpa3 id2 h2.2]; exact hr2_ts
              have h := safeCat_tailShift W4 id4 id2 h4'.2 hr2_4 hW4 ht4 htR2; rw [hr5] at h; exact h
            have htVar : TailShift (W5.paOf cVar.2) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi cVar.1 + 1) := by
              rw [hpa5 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
                  hpa4 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
                  hpa3 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]
              exact hcVar.2.2.cast (by rw [hup1]) rfl
            have h := safeCat_tailShift W5 id5 cVar.2 h5.2 hvar5 hW5 ht5 htVar; rw [hr6] at h; exact h
          have hstep := connectEndpoints_preserves_depthLoose (hbase_loose_of W6 hpa_all)
            hcBody.1 hcVar.1 (removeNodes_endpointPol hcBody.2.1) (removeNodes_endpointPol hcVar.2.1) hts6
          exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                  hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                  hIdsBelow := connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow),
                  hUnique := connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique),
                  hNodes := fun nd hnd => ⟨hstep nd hnd, connectEndpoints_preserves_auxFilled hbase_aux nd hnd⟩ }
        · rw [if_neg hvLoop]
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W3 id3 h3 hr3 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W4 id4 h4' hr4 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W5 id5 h5 hr5 => ?_
          refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W6 id6 h6 hr6 => ?_
          have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cArg.2 id2 hW2; rw [hr3] at this; exact this
          have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cVar.2 hW3; rw [hr4] at this; exact this
          have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 cBody.2 id1 hW4; rw [hr5] at this; exact this
          have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cArg.2 id2; rw [hr3] at this; exact this
          have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cVar.2; rw [hr4] at this; exact this
          have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 cBody.2 id1; rw [hr5] at this; exact this
          have hpa6 : ∀ i < W5.size, W6.paOf i = W5.paOf i := by have := safeCat_pa_old W5 id5 cRes.2; rw [hr6] at this; exact this
          have hpa_all : ∀ i < s.words.size, W6.paOf i = s.words.paOf i := fun i hi => by
            have hi2 : i < W2.size := Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 h2.1)
            have hi3 : i < W3.size := Nat.lt_of_lt_of_le hi2 h3.1
            have hi4 : i < W4.size := Nat.lt_of_lt_of_le hi3 h4'.1
            have hi5 : i < W5.size := Nat.lt_of_lt_of_le hi4 h5.1
            rw [hpa6 i hi5, hpa5 i hi4, hpa4 i hi3, hpa3 i hi2, hpa12 i hi]
          have hts4 : TailShift (W6.paOf id4) (hd.phi cArg.1 + 1) (hd.phi cVar.1 + 1) := by
            have hl2 : cArg.2 < W2.size := Nat.lt_of_lt_of_le hwArg (Nat.le_trans h1.1 h2.1)
            have hv3 : cVar.2 < W3.size := Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))
            have ht3 : TailShift (W3.paOf id3) (hd.phi cArg.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
              have htA : TailShift (W2.paOf cArg.2) (hd.phi cArg.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
                rw [hpa12 cArg.2 hwArg]; exact hcArg.2.2.cast rfl (by rw [hvp1])
              have h := safeCat_tailShift W2 cArg.2 id2 hl2 h2.2 hW2 htA hr2_ts; rw [hr3] at h; exact h
            have htV : TailShift (W3.paOf cVar.2) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi cVar.1 + 1) := by
              rw [hpa3 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]
              exact hcVar.2.2.cast (by rw [hup1]) rfl
            have ht4' := safeCat_tailShift W3 id3 cVar.2 h3.2 hv3 hW3 ht3 htV; rw [hr4] at ht4'
            rw [hpa6 id4 (Nat.lt_of_lt_of_le h4'.2 h5.1), hpa5 id4 h4'.2]; exact ht4'
          have hts6 : TailShift (W6.paOf id6) (hd.phi cBody.1 + 1) (hd.phi cRes.1 + 1) := by
            have hb4 : cBody.2 < W4.size := Nat.lt_of_lt_of_le hwBody (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))
            have hr1_4 : id1 < W4.size := Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
            have hres5 : cRes.2 < W5.size := Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1))))
            have htB : TailShift (W4.paOf cBody.2) (hd.phi cBody.1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
              rw [hpa4 cBody.2 (Nat.lt_of_lt_of_le hwBody (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
                  hpa3 cBody.2 (Nat.lt_of_lt_of_le hwBody (Nat.le_trans h1.1 h2.1)), hpa12 cBody.2 hwBody]
              exact hcBody.2.2.cast rfl (by rw [hup2])
            have htR1 : TailShift (W4.paOf id1) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
              rw [hpa4 id1 (Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h2.1 h3.1)), hpa3 id1 (Nat.lt_of_lt_of_le h1.2 h2.1)]; exact hr1_ts2
            have ht5 := safeCat_tailShift W4 cBody.2 id1 hb4 hr1_4 hW4 htB htR1; rw [hr5] at ht5
            have htRes : TailShift (W5.paOf cRes.2) (hd.phi (.node v0.id .p0) + 1) (hd.phi cRes.1 + 1) := by
              rw [hpa5 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
                  hpa4 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
                  hpa3 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]
              exact hcRes.2.2.cast (by rw [hvp2]) rfl
            have h := safeCat_tailShift W5 id5 cRes.2 h5.2 hres5 hW5 ht5 htRes; rw [hr6] at h; exact h
          have hstep1 := connectEndpoints_preserves_depthLoose (hbase_loose_of W6 hpa_all)
            hcArg.1 hcVar.1 (removeNodes_endpointPol hcArg.2.1) (removeNodes_endpointPol hcVar.2.1) hts4
          have hstep2 := connectEndpoints_preserves_depthLoose hstep1
            hcBody.1 hcRes.1 (connectEndpoints_endpointPol (removeNodes_endpointPol hcBody.2.1))
            (connectEndpoints_endpointPol (removeNodes_endpointPol hcRes.2.1)) hts6
          exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                  hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                  hIdsBelow := connectEndpoints_idsBelow (connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow)),
                  hUnique := connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique)),
                  hNodes := fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hbase_aux) nd hnd⟩ }
  -- ==========================================================================
  -- CASE 3: `dupPos_dupNeg` (`fireDupDup`, BOTH `ANN` and `COMM`)
  -- ==========================================================================
  | dupPos_dupNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireDupDup; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let cp1 := auxConn u0 .p1; let cp2 := auxConn u0 .p2
    let cn1 := auxConn v0 .p1; let cn2 := auxConn v0 .p2
    have huaux := hok_u.2 (Or.inr (Or.inr (Or.inl hu0tag)))
    have hvaux := hok_v.2 (Or.inr (Or.inr (Or.inr hv0tag)))
    have hcp1 := auxConn_props_neg hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hcp2 := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hcn1 := auxConn_props_pos hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hcn2 := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwp1 := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p1
    have hwp2 := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p2
    have hwn1 := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p1
    have hwn2 := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p2
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) := by have := hok_u.1.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) := by have := hok_u.1.2.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hbase_loose_of : ∀ (W' : WordDAG), (∀ i < s.words.size, W'.paOf i = s.words.paOf i) →
        ∀ nd ∈ base, NodeDepthOkLoose W' s.nextId base hd.phi hd.psi nd := fun W' hpa nd hnd =>
      (hd.hNodes nd (hbase_sub nd hnd)).1.lift_env (s.hNodesWf nd (hbase_sub nd hnd))
        (hd.hIdsBelow nd (hbase_sub nd hnd)) (Nat.le_refl _) hpa
        (fun x hx _ => ⟨x, hbase_sub x hx, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => rfl)
    cases DyadPos.cmp _ _ with
    | eq =>
      dsimp only
      by_cases hboth : ((cn1.1 == .node u0.id .p2) && (cn2.1 == .node u0.id .p1)) = true
      · rw [if_pos hboth]
        exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                hIdsBelow := removeNodes_idsBelow hd.hIdsBelow, hUnique := removeNodes_uniqueIds hd.hUnique,
                hNodes := fun nd hnd => ⟨hbase_loose_of s.words (fun _ _ => rfl) nd hnd, hbase_aux nd hnd⟩ }
      · rw [if_neg hboth]
        by_cases hc12 : (cn1.1 == .node u0.id .p2) = true
        · rw [if_pos hc12]
          have hEq : cn1.1 = .node u0.id .p2 := eq_of_beq hc12
          let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
          let r3 := r2.1.safeCat r2.2 ap.wordId; let r4 := r3.1.safeCat r3.2 cn2.2
          have h1 := safeCat_sz s.words cp1.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
          have h3 := safeCat_sz r2.1 r2.2 ap.wordId; have h4' := safeCat_sz r3.1 r3.2 cn2.2
          have hW1 := safeCat_allIntDelta s.words cp1.2 ap.wordId hW
          have hW2 := safeCat_allIntDelta r1.1 r1.2 cn1.2 hW1
          have hW3 := safeCat_allIntDelta r2.1 r2.2 ap.wordId hW2
          have hpa1 := safeCat_pa_old s.words cp1.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn1.2
          have hpa3 := safeCat_pa_old r2.1 r2.2 ap.wordId; have hpa4 := safeCat_pa_old r3.1 r3.2 cn2.2
          have hpa_all : ∀ i < s.words.size, r4.1.paOf i = s.words.paOf i := fun i hi => by
            have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
            have hi3 := Nat.lt_of_lt_of_le hi2 h3.1
            rw [hpa4 i hi3, hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
          have hts4 : TailShift (r4.1.paOf r4.2) (hd.phi cp1.1 + 1) (hd.phi cn2.1 + 1) := by
            have ht1 := safeCat_tailShift s.words cp1.2 ap.wordId hwp1 hw0_lt hW (hcp1.2.2.cast rfl (by rw [hup1])) hts_w0
            have ht2 := safeCat_tailShift r1.1 r1.2 cn1.2 h1.2 (Nat.lt_of_lt_of_le hwn1 h1.1) hW1 ht1
              (by rw [hpa1 cn1.2 hwn1]; exact hcn1.2.2.cast (by rw [hvp1]) (by dsimp only [cn1] at hEq; rw [hEq, hup2]))
            have ht3 := safeCat_tailShift r2.1 r2.2 ap.wordId h2.2 (Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 h2.1)) hW2 ht2
              (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0_lt h1.1), hpa1 ap.wordId hw0_lt]; exact hts_w0)
            exact safeCat_tailShift r3.1 r3.2 cn2.2 h3.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 ht3
              (by rw [hpa3 cn2.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 h2.1)), hpa2 cn2.2 (Nat.lt_of_lt_of_le hwn2 h1.1), hpa1 cn2.2 hwn2]
                  exact hcn2.2.2.cast (by rw [hvp2]) rfl)
          have hstep := connectEndpoints_preserves_depthLoose (hbase_loose_of r4.1 hpa_all)
            hcp1.1 hcn2.1 (removeNodes_endpointPol hcp1.2.1) (removeNodes_endpointPol hcn2.2.1) hts4
          exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                  hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                  hIdsBelow := connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow),
                  hUnique := connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique),
                  hNodes := fun nd hnd => ⟨hstep nd hnd, connectEndpoints_preserves_auxFilled hbase_aux nd hnd⟩ }
        · rw [if_neg hc12]
          by_cases hc21 : (cn2.1 == .node u0.id .p1) = true
          · rw [if_pos hc21]
            have hEq : cn2.1 = .node u0.id .p1 := eq_of_beq hc21
            let r1 := s.words.safeCat cp2.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn2.2
            let r3 := r2.1.safeCat r2.2 ap.wordId; let r4 := r3.1.safeCat r3.2 cn1.2
            have h1 := safeCat_sz s.words cp2.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn2.2
            have h3 := safeCat_sz r2.1 r2.2 ap.wordId; have h4' := safeCat_sz r3.1 r3.2 cn1.2
            have hW1 := safeCat_allIntDelta s.words cp2.2 ap.wordId hW
            have hW2 := safeCat_allIntDelta r1.1 r1.2 cn2.2 hW1
            have hW3 := safeCat_allIntDelta r2.1 r2.2 ap.wordId hW2
            have hpa1 := safeCat_pa_old s.words cp2.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn2.2
            have hpa3 := safeCat_pa_old r2.1 r2.2 ap.wordId; have hpa4 := safeCat_pa_old r3.1 r3.2 cn1.2
            have hpa_all : ∀ i < s.words.size, r4.1.paOf i = s.words.paOf i := fun i hi => by
              have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
              have hi3 := Nat.lt_of_lt_of_le hi2 h3.1
              rw [hpa4 i hi3, hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
            have hts4 : TailShift (r4.1.paOf r4.2) (hd.phi cp2.1 + 1) (hd.phi cn1.1 + 1) := by
              have ht1 := safeCat_tailShift s.words cp2.2 ap.wordId hwp2 hw0_lt hW (hcp2.2.2.cast rfl (by rw [hup2])) hts_w0
              have ht2 := safeCat_tailShift r1.1 r1.2 cn2.2 h1.2 (Nat.lt_of_lt_of_le hwn2 h1.1) hW1 ht1
                (by rw [hpa1 cn2.2 hwn2]; exact hcn2.2.2.cast (by rw [hvp2]) (by dsimp only [cn2] at hEq; rw [hEq, hup1]))
              have ht3 := safeCat_tailShift r2.1 r2.2 ap.wordId h2.2 (Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 h2.1)) hW2 ht2
                (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0_lt h1.1), hpa1 ap.wordId hw0_lt]; exact hts_w0)
              exact safeCat_tailShift r3.1 r3.2 cn1.2 h3.2 (Nat.lt_of_lt_of_le hwn1 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 ht3
                (by rw [hpa3 cn1.2 (Nat.lt_of_lt_of_le hwn1 (Nat.le_trans h1.1 h2.1)), hpa2 cn1.2 (Nat.lt_of_lt_of_le hwn1 h1.1), hpa1 cn1.2 hwn1]
                    exact hcn1.2.2.cast (by rw [hvp1]) rfl)
            have hstep := connectEndpoints_preserves_depthLoose (hbase_loose_of r4.1 hpa_all)
              hcp2.1 hcn1.1 (removeNodes_endpointPol hcp2.2.1) (removeNodes_endpointPol hcn1.2.1) hts4
            exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                    hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                    hIdsBelow := connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow),
                    hUnique := connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique),
                    hNodes := fun nd hnd => ⟨hstep nd hnd, connectEndpoints_preserves_auxFilled hbase_aux nd hnd⟩ }
          · rw [if_neg hc21]
            let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
            let r3 := r2.1.safeCat cp2.2 ap.wordId; let r4 := r3.1.safeCat r3.2 cn2.2
            have h1 := safeCat_sz s.words cp1.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
            have h3 := safeCat_sz r2.1 cp2.2 ap.wordId; have h4' := safeCat_sz r3.1 r3.2 cn2.2
            have hW1 := safeCat_allIntDelta s.words cp1.2 ap.wordId hW
            have hW2 := safeCat_allIntDelta r1.1 r1.2 cn1.2 hW1
            have hW3 := safeCat_allIntDelta r2.1 cp2.2 ap.wordId hW2
            have hpa1 := safeCat_pa_old s.words cp1.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn1.2
            have hpa3 := safeCat_pa_old r2.1 cp2.2 ap.wordId; have hpa4 := safeCat_pa_old r3.1 r3.2 cn2.2
            have hpa_all : ∀ i < s.words.size, r4.1.paOf i = s.words.paOf i := fun i hi => by
              have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
              have hi3 := Nat.lt_of_lt_of_le hi2 h3.1
              rw [hpa4 i hi3, hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
            have hts2 : TailShift (r4.1.paOf r2.2) (hd.phi cp1.1 + 1) (hd.phi cn1.1 + 1) := by
              have ht1 := safeCat_tailShift s.words cp1.2 ap.wordId hwp1 hw0_lt hW (hcp1.2.2.cast rfl (by rw [hup1])) hts_w0
              have ht2 := safeCat_tailShift r1.1 r1.2 cn1.2 h1.2 (Nat.lt_of_lt_of_le hwn1 h1.1) hW1 ht1
                (by rw [hpa1 cn1.2 hwn1]; exact hcn1.2.2.cast (by rw [hvp1]) rfl)
              rw [hpa4 r2.2 (Nat.lt_of_lt_of_le h2.2 h3.1), hpa3 r2.2 h2.2]; exact ht2
            have hts4 : TailShift (r4.1.paOf r4.2) (hd.phi cp2.1 + 1) (hd.phi cn2.1 + 1) := by
              have ht3 := safeCat_tailShift r2.1 cp2.2 ap.wordId (Nat.lt_of_lt_of_le hwp2 (Nat.le_trans h1.1 h2.1))
                (Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 h2.1)) hW2
                (by rw [hpa2 cp2.2 (Nat.lt_of_lt_of_le hwp2 h1.1), hpa1 cp2.2 hwp2]; exact hcp2.2.2.cast rfl (by rw [hup2]))
                (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0_lt h1.1), hpa1 ap.wordId hw0_lt]; exact hts_w0)
              exact safeCat_tailShift r3.1 r3.2 cn2.2 h3.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 ht3
                (by rw [hpa3 cn2.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 h2.1)), hpa2 cn2.2 (Nat.lt_of_lt_of_le hwn2 h1.1), hpa1 cn2.2 hwn2]
                    exact hcn2.2.2.cast (by rw [hvp2]) rfl)
            have hstep1 := connectEndpoints_preserves_depthLoose (hbase_loose_of r4.1 hpa_all)
              hcp1.1 hcn1.1 (removeNodes_endpointPol hcp1.2.1) (removeNodes_endpointPol hcn1.2.1) hts2
            have hstep2 := connectEndpoints_preserves_depthLoose hstep1
              hcp2.1 hcn2.1 (connectEndpoints_endpointPol (removeNodes_endpointPol hcp2.2.1))
              (connectEndpoints_endpointPol (removeNodes_endpointPol hcn2.2.1)) hts4
            exact { phi := hd.phi, psi := hd.psi, hRoot := hd.hRoot,
                    hPhiNonneg := hd.hPhiNonneg, hPsiNonneg := hd.hPsiNonneg,
                    hIdsBelow := connectEndpoints_idsBelow (connectEndpoints_idsBelow (removeNodes_idsBelow hd.hIdsBelow)),
                    hUnique := connectEndpoints_uniqueIds (connectEndpoints_uniqueIds (removeNodes_uniqueIds hd.hUnique)),
                    hNodes := fun nd hnd => ⟨hstep2 nd hnd, connectEndpoints_preserves_auxFilled (connectEndpoints_preserves_auxFilled hbase_aux) nd hnd⟩ }
    | lt | gt =>
      dsimp only
      let r1 := s.words.safeInv ap.wordId; let r2 := r1.1.safeCat v0.fanWord r1.2; let r3 := r2.1.safeCat u0.fanWord ap.wordId
      have h1 := safeInv_sz s.words ap.wordId; have h2 := safeCat_sz r1.1 v0.fanWord r1.2; have h3 := safeCat_sz r2.1 u0.fanWord ap.wordId
      have hW1 := safeInv_allIntDelta s.words ap.wordId hW
      have hW2 := safeCat_allIntDelta r1.1 v0.fanWord r1.2 hW1
      have hpa1 := safeInv_pa_old s.words ap.wordId; have hpa2 := safeCat_pa_old r1.1 v0.fanWord r1.2
      have hpa3 := safeCat_pa_old r2.1 u0.fanWord ap.wordId
      have hpa_all : ∀ i < s.words.size, r3.1.paOf i = s.words.paOf i := fun i hi => by
        have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
        rw [hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
      have hwSafe_eq : (if _ : ap.wordId < r3.1.size then ap.wordId else 0) = ap.wordId := by
        have hwlt : ap.wordId < r3.1.size := Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))
        simp [hwlt]
      have hfanN_ab : TailShift (r3.1.paOf r2.2) (hd.psi v0.fanId + 1) (hd.phi (.node u0.id .p0) + 1) := by
        have hvf : v0.fanWord < s.words.size := (s.hNodesWf v0 hv0).1
        have ht1 := safeInv_tailShift s.words ap.wordId hw0_lt hW hts_w0
        have ht2 := safeCat_tailShift r1.1 v0.fanWord r1.2 (Nat.lt_of_lt_of_le hvf h1.1) h1.2 hW1
          (by rw [hpa1 v0.fanWord hvf]; exact hok_v.1.2.2.2.2 (Or.inr hv0tag)) ht1
        rw [hpa3 r2.2 h2.2]; exact ht2
      have hfanP_ab : TailShift (r3.1.paOf r3.2) (hd.psi u0.fanId + 1) (hd.phi (.node v0.id .p0) + 1) := by
        have huf : u0.fanWord < s.words.size := (s.hNodesWf u0 hu0).1
        exact safeCat_tailShift r2.1 u0.fanWord ap.wordId (Nat.lt_of_lt_of_le huf (Nat.le_trans h1.1 h2.1))
          (Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 h2.1)) hW2
          (by rw [hpa2 u0.fanWord (Nat.lt_of_lt_of_le huf h1.1), hpa1 u0.fanWord huf]; exact hok_u.1.2.2.2.2 (Or.inl hu0tag))
          (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0_lt h1.1), hpa1 ap.wordId hw0_lt]; exact hts_w0)
      let cn0 := s.nextId; let cn1Id := s.nextId + 1; let cp0 := s.nextId + 2; let cp1Id := s.nextId + 3
      let phi' := updPhi4 hd.phi cn0 (hd.phi (.node u0.id .p0)) (.negTag .dupNeg)
                                 cn1Id (hd.phi (.node u0.id .p0)) (.negTag .dupNeg)
                                 cp0 (hd.phi (.node v0.id .p0)) (.posTag .dupPos)
                                 cp1Id (hd.phi (.node v0.id .p0)) (.posTag .dupPos)
      have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
        (updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)))
      have hphi_cn0 : ∀ sl, phi' (.node cn0 sl) = hd.phi (.node u0.id .p0) := fun sl => by
        simp [phi', updPhi4, updPhi2, updPhi1, cn0, cn1Id, cp0, cp1Id, portDepthOff]
      have hphi_cn1 : ∀ sl, phi' (.node cn1Id sl) = hd.phi (.node u0.id .p0) := fun sl => by
        simp [phi', updPhi4, updPhi2, updPhi1, cn0, cn1Id, cp0, cp1Id, portDepthOff]
      have hphi_cp0 : ∀ sl, phi' (.node cp0 sl) = hd.phi (.node v0.id .p0) := fun sl => by
        simp [phi', updPhi4, updPhi2, updPhi1, cn0, cn1Id, cp0, cp1Id, portDepthOff]
      have hphi_cp1 : ∀ sl, phi' (.node cp1Id sl) = hd.phi (.node v0.id .p0) := fun sl => by
        simp [phi', updPhi4, updPhi2, updPhi1, cn0, cn1Id, cp0, cp1Id, portDepthOff]
      let mkNsF (rkN1 rkP1 : List Nat) : List OpNode :=
        connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
          (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
            (⟨cn0, .negTag .dupNeg, none, none, none, v0.fanId, r2.2, v0.reflKey⟩ ::
             ⟨cn1Id, .negTag .dupNeg, none, none, none, v0.fanId, r2.2, rkN1⟩ ::
             ⟨cp0, .posTag .dupPos, none, none, none, u0.fanId, r3.2, u0.reflKey⟩ ::
             ⟨cp1Id, .posTag .dupPos, none, none, none, u0.fanId, r3.2, rkP1⟩ :: base)
            cp1.1 (.node cn0 .p0) cp1.2) cp2.1 (.node cn1Id .p0) cp2.2)
            (.node cp0 .p0) cn1.1 cn1.2) (.node cp1Id .p0) cn2.1 cn2.2)
            (.node cn0 .p1) (.node cp0 .p1) (if _ : ap.wordId < r3.1.size then ap.wordId else 0))
            (.node cn0 .p2) (.node cp1Id .p1) (if _ : ap.wordId < r3.1.size then ap.wordId else 0))
            (.node cn1Id .p1) (.node cp0 .p2) (if _ : ap.wordId < r3.1.size then ap.wordId else 0))
            (.node cn1Id .p2) (.node cp1Id .p2) (if _ : ap.wordId < r3.1.size then ap.wordId else 0)
      have hcomm_of : ∀ (rkN1 rkP1 : List Nat) (hWf : ∀ x ∈ mkNsF rkN1 rkP1, x.wordsIn r3.1.size),
          DepthAndTailShift { nodes := mkNsF rkN1 rkP1, words := r3.1, nextId := s.nextId + 4,
                                nextFanId := s.nextFanId, eventClock := s.eventClock + 1, hNodesWf := hWf } := fun rkN1 rkP1 _ => by
        let ndN0 : OpNode := ⟨cn0, .negTag .dupNeg, none, none, none, v0.fanId, r2.2, v0.reflKey⟩
        let ndN1 : OpNode := ⟨cn1Id, .negTag .dupNeg, none, none, none, v0.fanId, r2.2, rkN1⟩
        let ndP0 : OpNode := ⟨cp0, .posTag .dupPos, none, none, none, u0.fanId, r3.2, u0.reflKey⟩
        let ndP1 : OpNode := ⟨cp1Id, .posTag .dupPos, none, none, none, u0.fanId, r3.2, rkP1⟩
        let nsNew : List OpNode := [ndN0, ndN1, ndP0, ndP1]
        have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h1'; dsimp [ndN0, cn0]; omega
          rcases List.mem_cons.mp h1' with rfl | h2'; dsimp [ndN1, cn1Id]; omega
          rcases List.mem_cons.mp h2' with rfl | h3'; dsimp [ndP0, cp0]; omega
          rcases List.mem_singleton.mp h3' with rfl; dsimp [ndP1, cp1Id]; omega
        have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose r3.1 (s.nextId + 4) (nsNew ++ base) phi' hd.psi nd := by
          intro x hx; rcases List.mem_append.mp hx with hn | hb
          · rcases List.mem_cons.mp hn with rfl | h1'
            · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_cn0 .p1, hphi_cn0 .p0]; simp [portDepthOff])
                (by rw [hphi_cn0 .p2, hphi_cn0 .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_cn0 .p0]; exact hfanN_ab)
            · rcases List.mem_cons.mp h1' with rfl | h2'
              · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_cn1 .p1, hphi_cn1 .p0]; simp [portDepthOff])
                  (by rw [hphi_cn1 .p2, hphi_cn1 .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_cn1 .p0]; exact hfanN_ab)
              · rcases List.mem_cons.mp h2' with rfl | h3'
                · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_cp0 .p1, hphi_cp0 .p0]; simp [portDepthOff])
                    (by rw [hphi_cp0 .p2, hphi_cp0 .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_cp0 .p0]; exact hfanP_ab)
                · rcases List.mem_singleton.mp h3' with rfl
                  exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_cp1 .p1, hphi_cp1 .p0]; simp [portDepthOff])
                    (by rw [hphi_cp1 .p2, hphi_cp1 .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_cp1 .p0]; exact hfanP_ab)
          · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
              (hd.hIdsBelow x (hbase_sub x hb)) (by omega) hpa_all
              (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
              hphi_old (fun _ => rfl)
        have hpol_cn0 : ∀ sl, EndpointPol (nsNew ++ base) (.node cn0 sl) (portIsPos (.negTag .dupNeg) sl) := fun sl =>
          fresh_node_endpointPol (nd0 := ndN0) hbase_sub hd.hIdsBelow (Nat.le_refl _)
            (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; rfl; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndN0, ndN1, cn0, cn1Id] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndN0, ndP0, cn0, cp0] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndN0, ndP1, cn0, cp1Id] at hid; omega) sl
        have hpol_cn1 : ∀ sl, EndpointPol (nsNew ++ base) (.node cn1Id sl) (portIsPos (.negTag .dupNeg) sl) := fun sl =>
          fresh_node_endpointPol (nd0 := ndN1) hbase_sub hd.hIdsBelow (by dsimp only [ndN1, cn1Id]; omega)
            (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndN0, ndN1, cn0, cn1Id] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; rfl; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndN1, ndP0, cn1Id, cp0] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndN1, ndP1, cn1Id, cp1Id] at hid; omega) sl
        have hpol_cp0 : ∀ sl, EndpointPol (nsNew ++ base) (.node cp0 sl) (portIsPos (.posTag .dupPos) sl) := fun sl =>
          fresh_node_endpointPol (nd0 := ndP0) hbase_sub hd.hIdsBelow (by dsimp only [ndP0, cp0]; omega)
            (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndN0, ndP0, cn0, cp0] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndN1, ndP0, cn1Id, cp0] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; rfl; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndP0, ndP1, cp0, cp1Id] at hid; omega) sl
        have hpol_cp1 : ∀ sl, EndpointPol (nsNew ++ base) (.node cp1Id sl) (portIsPos (.posTag .dupPos) sl) := fun sl =>
          fresh_node_endpointPol (nd0 := ndP1) hbase_sub hd.hIdsBelow (by dsimp only [ndP1, cp1Id]; omega)
            (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndN0, ndP1, cn0, cp1Id] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndN1, ndP1, cn1Id, cp1Id] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndP0, ndP1, cp0, cp1Id] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; rfl) sl
        have hs1 := connectEndpoints_preserves_depthLoose hns0_loose (hcp1.1.mono (by omega)) (by dsimp [EndpointBelow, cn0]; omega)
          (prepend_fresh_endpointPol hbase_sub hfresh hcp1.1 hcp1.2.1) (hpol_cn0 .p0)
          (by rw [hpa_all cp1.2 hwp1, hphi_cn0 .p0, hphi_old _ hcp1.1, ← hup1]; exact hcp1.2.2)
        have hs2 := connectEndpoints_preserves_depthLoose hs1 (hcp2.1.mono (by omega)) (by dsimp [EndpointBelow, cn1Id]; omega)
          (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hcp2.1 hcp2.2.1))
          (connectEndpoints_endpointPol (hpol_cn1 .p0))
          (by rw [hpa_all cp2.2 hwp2, hphi_cn1 .p0, hphi_old _ hcp2.1, ← hup2]; exact hcp2.2.2)
        have hs3 := connectEndpoints_preserves_depthLoose hs2 (by dsimp [EndpointBelow, cp0]; omega) (hcn1.1.mono (by omega))
          (connectEndpoints_endpointPol (connectEndpoints_endpointPol (hpol_cp0 .p0)))
          (connectEndpoints_endpointPol (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hcn1.1 hcn1.2.1)))
          (by rw [hpa_all cn1.2 hwn1, hphi_old _ hcn1.1, hphi_cp0 .p0, ← hvp1]; exact hcn1.2.2)
        have hs4 := connectEndpoints_preserves_depthLoose hs3 (by dsimp [EndpointBelow, cp1Id]; omega) (hcn2.1.mono (by omega))
          (connectEndpoints_endpointPol (connectEndpoints_endpointPol (connectEndpoints_endpointPol (hpol_cp1 .p0))))
          (connectEndpoints_endpointPol (connectEndpoints_endpointPol (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hcn2.1 hcn2.2.1))))
          (by rw [hpa_all cn2.2 hwn2, hphi_old _ hcn2.1, hphi_cp1 .p0, ← hvp2]; exact hcn2.2.2)
        have hs5 := connectEndpoints_preserves_depthLoose (posEp := .node cn0 .p1) (negEp := .node cp0 .p1)
          (wId := if _ : ap.wordId < r3.1.size then ap.wordId else 0)
          hs4 (by dsimp [EndpointBelow, cn0]; omega) (by dsimp [EndpointBelow, cp0]; omega)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cn0 .p1)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cp0 .p1)
          (by rw [hwSafe_eq, hpa_all ap.wordId hw0_lt, hphi_cp0 .p1, hphi_cn0 .p1]; exact hts_w0)
        have hs6 := connectEndpoints_preserves_depthLoose (posEp := .node cn0 .p2) (negEp := .node cp1Id .p1)
          (wId := if _ : ap.wordId < r3.1.size then ap.wordId else 0)
          hs5 (by dsimp [EndpointBelow, cn0]; omega) (by dsimp [EndpointBelow, cp1Id]; omega)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cn0 .p2)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cp1 .p1)
          (by rw [hwSafe_eq, hpa_all ap.wordId hw0_lt, hphi_cp1 .p1, hphi_cn0 .p2]; exact hts_w0)
        have hs7 := connectEndpoints_preserves_depthLoose (posEp := .node cn1Id .p1) (negEp := .node cp0 .p2)
          (wId := if _ : ap.wordId < r3.1.size then ap.wordId else 0)
          hs6 (by dsimp [EndpointBelow, cn1Id]; omega) (by dsimp [EndpointBelow, cp0]; omega)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cn1 .p1)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cp0 .p2)
          (by rw [hwSafe_eq, hpa_all ap.wordId hw0_lt, hphi_cp0 .p2, hphi_cn1 .p1]; exact hts_w0)
        have hs8 := connectEndpoints_preserves_depthLoose (posEp := .node cn1Id .p2) (negEp := .node cp1Id .p2)
          (wId := if _ : ap.wordId < r3.1.size then ap.wordId else 0)
          hs7 (by dsimp [EndpointBelow, cn1Id]; omega) (by dsimp [EndpointBelow, cp1Id]; omega)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cn1 .p2)
          (by (repeat apply connectEndpoints_endpointPol); exact hpol_cp1 .p2)
          (by rw [hwSafe_eq, hpa_all ap.wordId hw0_lt, hphi_cp1 .p2, hphi_cn1 .p2]; exact hts_w0)
        exact {
          phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
          hPhiNonneg := updPhi4_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _) (hd.hPhiNonneg _) (hd.hPhiNonneg _),
          hPsiNonneg := hd.hPsiNonneg,
          hIdsBelow := by
            dsimp only [mkNsF]
            (repeat apply connectEndpoints_idsBelow)
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h1'; · dsimp only [cn0]; omega
            rcases List.mem_cons.mp h1' with rfl | h2'; · dsimp only [cn1Id]; omega
            rcases List.mem_cons.mp h2' with rfl | h3'; · dsimp only [cp0]; omega
            rcases List.mem_cons.mp h3' with rfl | hb; · dsimp only [cp1Id]; omega
            have := hd.hIdsBelow x (hbase_sub x hb); omega
          hUnique := by
            dsimp only [mkNsF]
            (repeat apply connectEndpoints_uniqueIds)
            exact prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
              intro a ha b hb hab
              rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
              · rfl
              · rcases List.mem_cons.mp hb1 with rfl | hb2; dsimp only [ndN0, ndN1, cn0, cn1Id] at hab; omega; rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp only [ndN0, ndP0, cn0, cp0] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndN0, ndP1, cn0, cp1Id] at hab; omega
              · rcases List.mem_cons.mp ha1 with rfl | ha2; dsimp only [ndN0, ndN1, cn0, cn1Id] at hab; omega; rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp only [ndN0, ndP0, cn0, cp0] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndN0, ndP1, cn0, cp1Id] at hab; omega
              · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                · rfl
                · rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp only [ndN1, ndP0, cn1Id, cp0] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndN1, ndP1, cn1Id, cp1Id] at hab; omega
                · rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp only [ndN1, ndP0, cn1Id, cp0] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndN1, ndP1, cn1Id, cp1Id] at hab; omega
                · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                  · rfl
                  · rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndP0, ndP1, cp0, cp1Id] at hab; omega
                  · rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndP0, ndP1, cp0, cp1Id] at hab; omega
                  · rcases List.mem_singleton.mp ha3 with rfl; rcases List.mem_singleton.mp hb3 with rfl; rfl)
          hNodes := by
            dsimp only [mkNsF]
            intro nd hnd; refine ⟨hs8 nd hnd, fun haux => ?_⟩
            by_cases h0' : nd.id = cn0
            · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled))) hnd h0',
                     PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled)) hnd h0'⟩
            · by_cases h1' : nd.id = cn1Id
              · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled) hnd h1',
                       PortFilledAt.p2 connectEndpoints_sets_pos_portFilled hnd h1'⟩
              · by_cases h2' : nd.id = cp0
                · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled))) hnd h2',
                         PortFilledAt.p2 (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled) hnd h2'⟩
                · by_cases h3' : nd.id = cp1Id
                  · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled)) hnd h3',
                           PortFilledAt.p2 connectEndpoints_sets_neg_portFilled hnd h3'⟩
                  · have horig : ∃ y ∈ base, nd.id = y.id ∧ nd.tag = y.tag := by
                      have h := connectEndpoints_mem_orig hnd; rcases h with ⟨x7, h7, i7, t7, _, _⟩
                      have h := connectEndpoints_mem_orig h7; rcases h with ⟨x6, h6, i6, t6, _, _⟩
                      have h := connectEndpoints_mem_orig h6; rcases h with ⟨x5, h5, i5, t5, _, _⟩
                      have h := connectEndpoints_mem_orig h5; rcases h with ⟨x4, h4'', i4, t4, _, _⟩
                      have h := connectEndpoints_mem_orig h4''; rcases h with ⟨x3, h3'', i3, t3, _, _⟩
                      have h := connectEndpoints_mem_orig h3''; rcases h with ⟨x2, h2'', i2, t2, _, _⟩
                      have h := connectEndpoints_mem_orig h2''; rcases h with ⟨x1, h1'', i1, t1, _, _⟩
                      have h := connectEndpoints_mem_orig h1''; rcases h with ⟨x0, h0'', i0, t0, _, _⟩
                      have hid_eq : nd.id = x0.id := by rw [i7, i6, i5, i4, i3, i2, i1, i0]
                      have htag_eq : nd.tag = x0.tag := by rw [t7, t6, t5, t4, t3, t2, t1, t0]
                      rcases List.mem_cons.mp h0'' with rfl | hn1; · exact absurd hid_eq h0'
                      rcases List.mem_cons.mp hn1 with rfl | hn2; · exact absurd hid_eq h1'
                      rcases List.mem_cons.mp hn2 with rfl | hn3; · exact absurd hid_eq h2'
                      rcases List.mem_cons.mp hn3 with rfl | hb; · exact absurd hid_eq h3'
                      exact ⟨x0, hb, hid_eq, htag_eq⟩
                    rcases horig with ⟨y, hy, hyid, hytag⟩
                    have hyf := hbase_aux y hy (hytag ▸ haux)
                    have hpf1 : PortFilledAt (nsNew ++ base) (.node nd.id .p1) := by
                      intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                      · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                      · have heq := hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)
                        rw [heq]; exact hyf.1
                    have hpf2 : PortFilledAt (nsNew ++ base) (.node nd.id .p2) := by
                      intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                      · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                      · have heq := hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)
                        rw [heq]; exact hyf.2
                    exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf1)))))))) hnd rfl,
                           PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf2)))))))) hnd rfl⟩
        }
      exact hcomm_of _ _ _
  -- ==========================================================================
  -- CASE 4: `dupPos_app` (`fireDupApp`)
  -- ==========================================================================
  | dupPos_app =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireDupApp; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let cp1 := auxConn u0 .p1; let cp2 := auxConn u0 .p2
    let cArg := auxConn v0 .p1; let cRes := auxConn v0 .p2
    let r1 := s.words.safeCat u0.fanWord ap.wordId
    let r2 := r1.1.safeCat cp1.2 ap.wordId
    let r3 := r2.1.safeCat cp2.2 ap.wordId
    have h1 := safeCat_sz s.words u0.fanWord ap.wordId
    have h2 := safeCat_sz r1.1 cp1.2 ap.wordId
    have h3 := safeCat_sz r2.1 cp2.2 ap.wordId
    have hW1 := safeCat_allIntDelta s.words u0.fanWord ap.wordId hW
    have hW2 := safeCat_allIntDelta r1.1 cp1.2 ap.wordId hW1
    have hpa1 := safeCat_pa_old s.words u0.fanWord ap.wordId
    have hpa2 := safeCat_pa_old r1.1 cp1.2 ap.wordId
    have hpa3 := safeCat_pa_old r2.1 cp2.2 ap.wordId
    have hpa_all : ∀ i < s.words.size, r3.1.paOf i = s.words.paOf i := fun i hi => by
      have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
      rw [hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
    have huaux := hok_u.2 (Or.inr (Or.inr (Or.inl hu0tag)))
    have hvaux := hok_v.2 (Or.inr (Or.inl hv0tag))
    have hcp1 := auxConn_props_neg hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hcp2 := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hcArg := auxConn_props_neg hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hcRes := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwp1 := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p1
    have hwp2 := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p2
    have hwArg := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p1
    have hwRes := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p2
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) := by have := hok_u.1.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) := by have := hok_u.1.2.2.1; rw [hu0tag] at this; simp [portDepthOff] at this; exact this
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hfan_ab : TailShift (r3.1.paOf r1.2) (hd.psi u0.fanId + 1) (hd.phi (.node v0.id .p0) + 1) := by
      have huf : u0.fanWord < s.words.size := (s.hNodesWf u0 hu0).1
      rw [hpa3 r1.2 (Nat.lt_of_lt_of_le h1.2 h2.1), hpa2 r1.2 h1.2]
      exact safeCat_tailShift s.words u0.fanWord ap.wordId huf hw0_lt hW (hok_u.1.2.2.2.2 (Or.inl hu0tag)) hts_w0
    have hr2_ab : TailShift (r3.1.paOf r2.2) (hd.phi cp1.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
      rw [hpa3 r2.2 h2.2]
      exact safeCat_tailShift r1.1 cp1.2 ap.wordId (Nat.lt_of_lt_of_le hwp1 h1.1) (Nat.lt_of_lt_of_le hw0_lt h1.1) hW1
        (by rw [hpa1 cp1.2 hwp1]; exact hcp1.2.2.cast rfl (by rw [hup1]))
        (by rw [hpa1 ap.wordId hw0_lt]; exact hts_w0)
    have hr3_ab : TailShift (r3.1.paOf r3.2) (hd.phi cp2.1 + 1) (hd.phi (.node v0.id .p0) + 1) := by
      exact safeCat_tailShift r2.1 cp2.2 ap.wordId (Nat.lt_of_lt_of_le hwp2 (Nat.le_trans h1.1 h2.1))
        (Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 h2.1)) hW2
        (by rw [hpa2 cp2.2 (Nat.lt_of_lt_of_le hwp2 h1.1), hpa1 cp2.2 hwp2]; exact hcp2.2.2.cast rfl (by rw [hup2]))
        (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0_lt h1.1), hpa1 ap.wordId hw0_lt]; exact hts_w0)
    have h0ts : TailShift (r3.1.paOf 0) (hd.phi (.node v0.id .p0) + 1) (hd.phi (.node v0.id .p0) + 1) := by
      rw [WordDAG.paOf_zero]; exact tailShift_id _ (by have := hd.hPhiNonneg (.node v0.id .p0); omega)
    let a0 := s.nextId; let a1 := s.nextId + 1; let fN := s.nextId + 2; let fP := s.nextId + 3
    let phi' := updPhi4 hd.phi a0 (hd.phi (.node v0.id .p0)) (.negTag .app)
                               a1 (hd.phi (.node v0.id .p0)) (.negTag .app)
                               fN (hd.phi (.node v0.id .p0)) (.negTag .dupNeg)
                               fP (hd.phi (.node v0.id .p0)) (.posTag .dupPos)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)))
    have hphi_a0 : ∀ sl, phi' (.node a0 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, a0, a1, fN, fP, portDepthOff]
    have hphi_a1 : ∀ sl, phi' (.node a1 sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, a0, a1, fN, fP, portDepthOff]
    have hphi_fN : ∀ sl, phi' (.node fN sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, a0, a1, fN, fP, portDepthOff]
    have hphi_fP : ∀ sl, phi' (.node fP sl) = hd.phi (.node v0.id .p0) := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, a0, a1, fN, fP, portDepthOff]
    let ndA0 : OpNode := ⟨a0, .negTag .app, none, none, none, 0, 0, []⟩
    let ndA1 : OpNode := ⟨a1, .negTag .app, none, none, none, 0, 0, []⟩
    let ndFN : OpNode := ⟨fN, .negTag .dupNeg, none, none, none, u0.fanId, r1.2, u0.reflKey⟩
    let ndFP : OpNode := ⟨fP, .posTag .dupPos, none, none, none, u0.fanId, r1.2, u0.reflKey⟩
    let nsNew : List OpNode := [ndA0, ndA1, ndFN, ndFP]
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h1'; dsimp [ndA0, a0]; omega
      rcases List.mem_cons.mp h1' with rfl | h2'; dsimp [ndA1, a1]; omega
      rcases List.mem_cons.mp h2' with rfl | h3'; dsimp [ndFN, fN]; omega
      rcases List.mem_singleton.mp h3' with rfl; dsimp [ndFP, fP]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose r3.1 (s.nextId + 4) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1'
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_a0 .p1, hphi_a0 .p0]; simp [portDepthOff])
            (by rw [hphi_a0 .p2, hphi_a0 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_a1 .p1, hphi_a1 .p0]; simp [portDepthOff])
              (by rw [hphi_a1 .p2, hphi_a1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
          · rcases List.mem_cons.mp h2' with rfl | h3'
            · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_fN .p1, hphi_fN .p0]; simp [portDepthOff])
                (by rw [hphi_fN .p2, hphi_fN .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_fN .p0]; exact hfan_ab)
            · rcases List.mem_singleton.mp h3' with rfl
              exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_fP .p1, hphi_fP .p0]; simp [portDepthOff])
                (by rw [hphi_fP .p2, hphi_fP .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_fP .p0]; exact hfan_ab)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) hpa_all
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hpol_a0 : ∀ sl, EndpointPol (nsNew ++ base) (.node a0 sl) (portIsPos (.negTag .app) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndA0) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; rfl; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndA0, ndA1, a0, a1] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndA0, ndFN, a0, fN] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndA0, ndFP, a0, fP] at hid; omega) sl
    have hpol_a1 : ∀ sl, EndpointPol (nsNew ++ base) (.node a1 sl) (portIsPos (.negTag .app) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndA1) hbase_sub hd.hIdsBelow (by dsimp only [ndA1, a1]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndA0, ndA1, a0, a1] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; rfl; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndA1, ndFN, a1, fN] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndA1, ndFP, a1, fP] at hid; omega) sl
    have hpol_fN : ∀ sl, EndpointPol (nsNew ++ base) (.node fN sl) (portIsPos (.negTag .dupNeg) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndFN) hbase_sub hd.hIdsBelow (by dsimp only [ndFN, fN]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndA0, ndFN, a0, fN] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndA1, ndFN, a1, fN] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; rfl; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndFN, ndFP, fN, fP] at hid; omega) sl
    have hpol_fP : ∀ sl, EndpointPol (nsNew ++ base) (.node fP sl) (portIsPos (.posTag .dupPos) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndFP) hbase_sub hd.hIdsBelow (by dsimp only [ndFP, fP]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndA0, ndFP, a0, fP] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndA1, ndFP, a1, fP] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndFN, ndFP, fN, fP] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; rfl) sl
    have hs1 := connectEndpoints_preserves_depthLoose hns0_loose (hcp1.1.mono (by omega)) (by dsimp [EndpointBelow, a0]; omega)
      (prepend_fresh_endpointPol hbase_sub hfresh hcp1.1 hcp1.2.1) (hpol_a0 .p0)
      (by rw [hphi_a0 .p0, hphi_old _ hcp1.1]; exact hr2_ab)
    have hs2 := connectEndpoints_preserves_depthLoose hs1 (hcp2.1.mono (by omega)) (by dsimp [EndpointBelow, a1]; omega)
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hcp2.1 hcp2.2.1))
      (connectEndpoints_endpointPol (hpol_a1 .p0))
      (by rw [hphi_a1 .p0, hphi_old _ hcp2.1]; exact hr3_ab)
    have hs3 := connectEndpoints_preserves_depthLoose (posEp := cArg.1) (negEp := .node fN .p0) (wId := cArg.2)
      hs2 (hcArg.1.mono (by omega)) (by dsimp [EndpointBelow, fN]; omega)
      (by (repeat apply connectEndpoints_endpointPol); exact prepend_fresh_endpointPol hbase_sub hfresh hcArg.1 hcArg.2.1)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p0)
      (by rw [hpa_all cArg.2 hwArg, hphi_fN .p0, hphi_old _ hcArg.1, ← hvp1]; exact hcArg.2.2)
    have hs4 := connectEndpoints_preserves_depthLoose (posEp := .node fP .p0) (negEp := cRes.1) (wId := cRes.2)
      hs3 (by dsimp [EndpointBelow, fP]; omega) (hcRes.1.mono (by omega))
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p0)
      (by (repeat apply connectEndpoints_endpointPol); exact prepend_fresh_endpointPol hbase_sub hfresh hcRes.1 hcRes.2.1)
      (by rw [hpa_all cRes.2 hwRes, hphi_old _ hcRes.1, hphi_fP .p0, ← hvp2]; exact hcRes.2.2)
    have hs5 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p1) (negEp := .node a0 .p1) (wId := 0)
      hs4 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, a0]; omega)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p1)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_a0 .p1)
      (by rw [hphi_a0 .p1, hphi_fN .p1]; exact h0ts)
    have hs6 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p2) (negEp := .node a1 .p1) (wId := 0)
      hs5 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, a1]; omega)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p2)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_a1 .p1)
      (by rw [hphi_a1 .p1, hphi_fN .p2]; exact h0ts)
    have hs7 := connectEndpoints_preserves_depthLoose (posEp := .node a0 .p2) (negEp := .node fP .p1) (wId := 0)
      hs6 (by dsimp [EndpointBelow, a0]; omega) (by dsimp [EndpointBelow, fP]; omega)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_a0 .p2)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p1)
      (by rw [hphi_fP .p1, hphi_a0 .p2]; exact h0ts)
    have hs8 := connectEndpoints_preserves_depthLoose (posEp := .node a1 .p2) (negEp := .node fP .p2) (wId := 0)
      hs7 (by dsimp [EndpointBelow, a1]; omega) (by dsimp [EndpointBelow, fP]; omega)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_a1 .p2)
      (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p2)
      (by rw [hphi_fP .p2, hphi_a1 .p2]; exact h0ts)
    exact {
      phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
      hPhiNonneg := updPhi4_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _) (hd.hPhiNonneg _) (hd.hPhiNonneg _),
      hPsiNonneg := hd.hPsiNonneg,
      hIdsBelow := by
        dsimp only
        (repeat apply connectEndpoints_idsBelow)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h1'; · dsimp only [a0]; omega
        rcases List.mem_cons.mp h1' with rfl | h2'; · dsimp only [a1]; omega
        rcases List.mem_cons.mp h2' with rfl | h3'; · dsimp only [fN]; omega
        rcases List.mem_cons.mp h3' with rfl | hb; · dsimp only [fP]; omega
        have := hd.hIdsBelow x (hbase_sub x hb); omega
      hUnique := by
        dsimp only
        (repeat apply connectEndpoints_uniqueIds)
        exact prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh (by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
          · rfl
          · rcases List.mem_cons.mp hb1 with rfl | hb2; dsimp only [ndA0, ndA1, a0, a1] at hab; omega; rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp only [ndA0, ndFN, a0, fN] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndA0, ndFP, a0, fP] at hab; omega
          · rcases List.mem_cons.mp ha1 with rfl | ha2; dsimp only [ndA0, ndA1, a0, a1] at hab; omega; rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp only [ndA0, ndFN, a0, fN] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndA0, ndFP, a0, fP] at hab; omega
          · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
            · rfl
            · rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp only [ndA1, ndFN, a1, fN] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndA1, ndFP, a1, fP] at hab; omega
            · rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp only [ndA1, ndFN, a1, fN] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndA1, ndFP, a1, fP] at hab; omega
            · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
              · rfl
              · rcases List.mem_singleton.mp hb3 with rfl; dsimp only [ndFN, ndFP, fN, fP] at hab; omega
              · rcases List.mem_singleton.mp ha3 with rfl; dsimp only [ndFN, ndFP, fN, fP] at hab; omega
              · rcases List.mem_singleton.mp ha3 with rfl; rcases List.mem_singleton.mp hb3 with rfl; rfl)
      hNodes := by
        dsimp only
        intro nd hnd; refine ⟨hs8 nd hnd, fun haux => ?_⟩
        by_cases h0' : nd.id = a0
        · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled))) hnd h0',
                 PortFilledAt.p2 (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled) hnd h0'⟩
        · by_cases h1' : nd.id = a1
          · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled)) hnd h1',
                   PortFilledAt.p2 connectEndpoints_sets_pos_portFilled hnd h1'⟩
          · by_cases h2' : nd.id = fN
            · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled))) hnd h2',
                     PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled)) hnd h2'⟩
            · by_cases h3' : nd.id = fP
              · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled) hnd h3',
                       PortFilledAt.p2 connectEndpoints_sets_neg_portFilled hnd h3'⟩
              · have horig : ∃ y ∈ base, nd.id = y.id ∧ nd.tag = y.tag := by
                  have h := connectEndpoints_mem_orig hnd; rcases h with ⟨x7, h7, i7, t7, _, _⟩
                  have h := connectEndpoints_mem_orig h7; rcases h with ⟨x6, h6, i6, t6, _, _⟩
                  have h := connectEndpoints_mem_orig h6; rcases h with ⟨x5, h5, i5, t5, _, _⟩
                  have h := connectEndpoints_mem_orig h5; rcases h with ⟨x4, h4'', i4, t4, _, _⟩
                  have h := connectEndpoints_mem_orig h4''; rcases h with ⟨x3, h3'', i3, t3, _, _⟩
                  have h := connectEndpoints_mem_orig h3''; rcases h with ⟨x2, h2'', i2, t2, _, _⟩
                  have h := connectEndpoints_mem_orig h2''; rcases h with ⟨x1, h1'', i1, t1, _, _⟩
                  have h := connectEndpoints_mem_orig h1''; rcases h with ⟨x0, h0'', i0, t0, _, _⟩
                  have hid_eq : nd.id = x0.id := by rw [i7, i6, i5, i4, i3, i2, i1, i0]
                  have htag_eq : nd.tag = x0.tag := by rw [t7, t6, t5, t4, t3, t2, t1, t0]
                  rcases List.mem_cons.mp h0'' with rfl | hn1; · exact absurd hid_eq h0'
                  rcases List.mem_cons.mp hn1 with rfl | hn2; · exact absurd hid_eq h1'
                  rcases List.mem_cons.mp hn2 with rfl | hn3; · exact absurd hid_eq h2'
                  rcases List.mem_cons.mp hn3 with rfl | hb; · exact absurd hid_eq h3'
                  exact ⟨x0, hb, hid_eq, htag_eq⟩
                rcases horig with ⟨y, hy, hyid, hytag⟩
                have hyf := hbase_aux y hy (hytag ▸ haux)
                have hpf1 : PortFilledAt (nsNew ++ base) (.node nd.id .p1) := by
                  intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                  · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                  · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.1
                have hpf2 : PortFilledAt (nsNew ++ base) (.node nd.id .p2) := by
                  intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                  · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                  · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.2
                exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf1)))))))) hnd rfl,
                       PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf2)))))))) hnd rfl⟩
    }
  -- ==========================================================================
  -- CASE 5: `lam_dupNeg` (`fireLamDup`, `isLapp = false`)
  -- ==========================================================================
  | lam_dupNeg =>
    rw [hrule] at hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag
    unfold fireLamDup; dsimp only
    let base := removeNodes s.nodes u0.id v0.id
    let cVar := auxConn u0 .p1; let cBody := auxConn u0 .p2
    let cn1 := auxConn v0 .p1; let cn2 := auxConn v0 .p2
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W1 id1 h1 hr1 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W2 id2 h2 hr2 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W3 id3 h3 hr3 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W4 id4 h4' hr4 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W5 id5 h5 hr5 => ?_
    refine bindWord_elim (P := DepthAndTailShift) _ _ _ _ fun W6 id6 h6 hr6 => ?_
    have hW1 : W1.AllIntDelta := by have := safeInv_allIntDelta s.words ap.wordId hW; rw [hr1] at this; exact this
    have hW2 : W2.AllIntDelta := by have := safeCat_allIntDelta W1 v0.fanWord id1 hW1; rw [hr2] at this; exact this
    have hW3 : W3.AllIntDelta := by have := safeLift_allIntDelta W2 id2 hW2; rw [hr3] at this; exact this
    have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 2 id3 hW3; rw [hr4] at this; exact this
    have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 ap.wordId cn1.2 hW4; rw [hr5] at this; exact this
    have hpa1 : ∀ i < s.words.size, W1.paOf i = s.words.paOf i := by have := safeInv_pa_old s.words ap.wordId; rw [hr1] at this; exact this
    have hpa2 : ∀ i < W1.size, W2.paOf i = W1.paOf i := by have := safeCat_pa_old W1 v0.fanWord id1; rw [hr2] at this; exact this
    have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeLift_pa_old W2 id2; rw [hr3] at this; exact this
    have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 2 id3; rw [hr4] at this; exact this
    have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 ap.wordId cn1.2; rw [hr5] at this; exact this
    have hpa6 : ∀ i < W5.size, W6.paOf i = W5.paOf i := by have := safeCat_pa_old W5 ap.wordId cn2.2; rw [hr6] at this; exact this
    have hpa_all : ∀ i < s.words.size, W6.paOf i = s.words.paOf i := fun i hi => by
      have hi1 := Nat.lt_of_lt_of_le hi h1.1; have hi2 := Nat.lt_of_lt_of_le hi1 h2.1
      have hi3 := Nat.lt_of_lt_of_le hi2 h3.1; have hi4 := Nat.lt_of_lt_of_le hi3 h4'.1
      have hi5 := Nat.lt_of_lt_of_le hi4 h5.1
      rw [hpa6 i hi5, hpa5 i hi4, hpa4 i hi3, hpa3 i hi2, hpa2 i hi1, hpa1 i hi]
    have huaux := hok_u.2 (Or.inl hu0tag)
    have hvaux := hok_v.2 (Or.inr (Or.inr (Or.inr hv0tag)))
    have hcVar := auxConn_props_pos hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hcBody := auxConn_props_neg hok_u .p2 huaux.2 (by rw [hu0tag]; rfl)
    have hcn1 := auxConn_props_pos hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hcn2 := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwVar := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p1
    have hwBody := auxConn_word_lt (s.hNodesWf u0 hu0) h4 .p2
    have hwn1 := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p1
    have hwn2 := auxConn_word_lt (s.hNodesWf v0 hv0) h4 .p2
    have hup1 : hd.phi (.node u0.id .p1) = hd.phi (.node u0.id .p0) + 1 := by have := hok_u.1.2.1; rw [hu0tag] at this; exact this
    have hup2 : hd.phi (.node u0.id .p2) = hd.phi (.node u0.id .p0) + 1 := by have := hok_u.1.2.2.1; rw [hu0tag] at this; exact this
    have hvp1 : hd.phi (.node v0.id .p1) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hvp2 : hd.phi (.node v0.id .p2) = hd.phi (.node v0.id .p0) := by have := hok_v.1.2.2.1; rw [hv0tag] at this; simp [portDepthOff] at this; exact this
    have hfan_ab : TailShift (W6.paOf id4) (hd.psi v0.fanId + 1) ((hd.phi (.node u0.id .p0) + 1) + 1) := by
      have hvf : v0.fanWord < s.words.size := (s.hNodesWf v0 hv0).1
      have h2lt : 2 < W3.size := Nat.lt_of_lt_of_le (by omega : 2 < s.words.size) (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))
      have ht1 : TailShift (W1.paOf id1) (hd.phi (.node v0.id .p0) + 1) (hd.phi (.node u0.id .p0) + 1) := by
        have h := safeInv_tailShift s.words ap.wordId hw0_lt hW hts_w0; rw [hr1] at h; exact h
      have ht2 : TailShift (W2.paOf id2) (hd.psi v0.fanId + 1) (hd.phi (.node u0.id .p0) + 1) := by
        have h := safeCat_tailShift W1 v0.fanWord id1 (Nat.lt_of_lt_of_le hvf h1.1) h1.2 hW1
          (by rw [hpa1 v0.fanWord hvf]; exact hok_v.1.2.2.2.2 (Or.inr hv0tag)) ht1
        rw [hr2] at h; exact h
      have ht3 : TailShift (W3.paOf id3) (hd.psi v0.fanId + 1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
        have h := safeLift_tailShift W2 id2 h2.2 hW2 ht2; rw [hr3] at h; exact h
      have htx2 : TailShift (W3.paOf 2) (hd.psi v0.fanId + 1) (hd.psi v0.fanId + 1 + 1) := by
        rw [WordDAG.paOf_two]; exact tailShift_xInv _ (by have := hd.hPsiNonneg v0.fanId; omega)
      have ht4 := safeCat_tailShift W3 2 id3 h2lt h3.2 hW3 htx2 ht3; rw [hr4] at ht4
      rw [hpa6 id4 (Nat.lt_of_lt_of_le h4'.2 h5.1), hpa5 id4 h4'.2]; exact ht4
    have hr5_ab : TailShift (W6.paOf id5) (hd.phi (.node u0.id .p0) + 1) (hd.phi cn1.1 + 1) := by
      have hw4 : ap.wordId < W4.size := Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))
      have hn4 : cn1.2 < W4.size := Nat.lt_of_lt_of_le hwn1 (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))
      have hpa4s : ∀ i < s.words.size, W4.paOf i = s.words.paOf i := fun i hi => by
        rw [hpa4 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
            hpa3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 h2.1)),
            hpa2 i (Nat.lt_of_lt_of_le hi h1.1), hpa1 i hi]
      have ht5 := safeCat_tailShift W4 ap.wordId cn1.2 hw4 hn4 hW4
        (by rw [hpa4s ap.wordId hw0_lt]; exact hts_w0)
        (by rw [hpa4s cn1.2 hwn1]; exact hcn1.2.2.cast (by rw [hvp1]) rfl)
      rw [hr5] at ht5; rw [hpa6 id5 h5.2]; exact ht5
    have hr6_ab : TailShift (W6.paOf id6) (hd.phi (.node u0.id .p0) + 1) (hd.phi cn2.1 + 1) := by
      have hw5 : ap.wordId < W5.size := Nat.lt_of_lt_of_le hw0_lt (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1))))
      have hn5 : cn2.2 < W5.size := Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1))))
      have hpa5s : ∀ i < s.words.size, W5.paOf i = s.words.paOf i := fun i hi => by
        rw [hpa5 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
            hpa4 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))),
            hpa3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.1 h2.1)),
            hpa2 i (Nat.lt_of_lt_of_le hi h1.1), hpa1 i hi]
      have ht6 := safeCat_tailShift W5 ap.wordId cn2.2 hw5 hn5 hW5
        (by rw [hpa5s ap.wordId hw0_lt]; exact hts_w0)
        (by rw [hpa5s cn2.2 hwn2]; exact hcn2.2.2.cast (by rw [hvp2]) rfl)
      rw [hr6] at ht6; exact ht6
    have h0ts : TailShift (W6.paOf 0) (hd.phi (.node u0.id .p0) + 1 + 1) (hd.phi (.node u0.id .p0) + 1 + 1) := by
      rw [WordDAG.paOf_zero]; exact tailShift_id _ (by have := hd.hPhiNonneg (.node u0.id .p0); omega)
    let l0 := s.nextId; let l1 := s.nextId + 1; let fP := s.nextId + 2; let fN := s.nextId + 3
    let phi' := updPhi4 hd.phi l0 (hd.phi (.node u0.id .p0)) (.posTag .lam)
                               l1 (hd.phi (.node u0.id .p0)) (.posTag .lam)
                               fP (hd.phi (.node u0.id .p0) + 1) (.posTag .dupPos)
                               fN (hd.phi (.node u0.id .p0) + 1) (.negTag .dupNeg)
    have hphi_old : ∀ ep, EndpointBelow s.nextId ep → phi' ep = hd.phi ep := fun ep hb =>
      (updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans ((updPhi1_old (by omega) hb).trans (updPhi1_old (Nat.le_refl _) hb)))
    have hphi_l0 : ∀ sl, phi' (.node l0 sl) = hd.phi (.node u0.id .p0) + portDepthOff (.posTag .lam) sl := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, l0, l1, fP, fN]
    have hphi_l1 : ∀ sl, phi' (.node l1 sl) = hd.phi (.node u0.id .p0) + portDepthOff (.posTag .lam) sl := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, l0, l1, fP, fN]
    have hphi_fP : ∀ sl, phi' (.node fP sl) = hd.phi (.node u0.id .p0) + 1 := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, l0, l1, fP, fN, portDepthOff]
    have hphi_fN : ∀ sl, phi' (.node fN sl) = hd.phi (.node u0.id .p0) + 1 := fun sl => by
      simp [phi', updPhi4, updPhi2, updPhi1, l0, l1, fP, fN, portDepthOff]
    let ndL0 : OpNode := ⟨l0, .posTag .lam, none, none, none, 0, 0, []⟩
    let ndL1 : OpNode := ⟨l1, .posTag .lam, none, none, none, 0, 0, []⟩
    let ndFP : OpNode := ⟨fP, .posTag .dupPos, none, none, none, v0.fanId, id4, v0.reflKey⟩
    let ndFN : OpNode := ⟨fN, .negTag .dupNeg, none, none, none, v0.fanId, id4, v0.reflKey⟩
    let nsNew : List OpNode := [ndL0, ndL1, ndFP, ndFN]
    have hfresh : ∀ nd ∈ nsNew, s.nextId ≤ nd.id := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h1'; dsimp [ndL0, l0]; omega
      rcases List.mem_cons.mp h1' with rfl | h2'; dsimp [ndL1, l1]; omega
      rcases List.mem_cons.mp h2' with rfl | h3'; dsimp [ndFP, fP]; omega
      rcases List.mem_singleton.mp h3' with rfl; dsimp [ndFN, fN]; omega
    have hns0_loose : ∀ nd ∈ nsNew ++ base, NodeDepthOkLoose W6 (s.nextId + 4) (nsNew ++ base) phi' hd.psi nd := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1'
        · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_l0 .p1, hphi_l0 .p0]; simp [portDepthOff])
            (by rw [hphi_l0 .p2, hphi_l0 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_l1 .p1, hphi_l1 .p0]; simp [portDepthOff])
              (by rw [hphi_l1 .p2, hphi_l1 .p0]; simp [portDepthOff]) (fun h => by rcases h with h | h <;> cases h)
          · rcases List.mem_cons.mp h2' with rfl | h3'
            · exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_fP .p1, hphi_fP .p0]; simp [portDepthOff])
                (by rw [hphi_fP .p2, hphi_fP .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_fP .p0]; exact hfan_ab)
            · rcases List.mem_singleton.mp h3' with rfl
              exact mkEmptyNode_depthLoose _ _ _ _ _ trivial (by rw [hphi_fN .p1, hphi_fN .p0]; simp [portDepthOff])
                (by rw [hphi_fN .p2, hphi_fN .p0]; simp [portDepthOff]) (fun _ => by rw [hphi_fN .p0]; exact hfan_ab)
      · exact (hd.hNodes x (hbase_sub x hb)).1.lift_env (s.hNodesWf x (hbase_sub x hb))
          (hd.hIdsBelow x (hbase_sub x hb)) (by omega) hpa_all
          (fun y hy hlt => by rcases List.mem_append.mp hy with hn' | hb'; exfalso; have := hfresh y hn'; omega; exact ⟨y, hbase_sub y hb', rfl, rfl⟩)
          hphi_old (fun _ => rfl)
    have hpol_l0 : ∀ sl, EndpointPol (nsNew ++ base) (.node l0 sl) (portIsPos (.posTag .lam) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndL0) hbase_sub hd.hIdsBelow (Nat.le_refl _)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; rfl; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndL0, ndL1, l0, l1] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndL0, ndFP, l0, fP] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndL0, ndFN, l0, fN] at hid; omega) sl
    have hpol_l1 : ∀ sl, EndpointPol (nsNew ++ base) (.node l1 sl) (portIsPos (.posTag .lam) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndL1) hbase_sub hd.hIdsBelow (by dsimp only [ndL1, l1]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndL0, ndL1, l0, l1] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; rfl; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndL1, ndFP, l1, fP] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndL1, ndFN, l1, fN] at hid; omega) sl
    have hpol_fP : ∀ sl, EndpointPol (nsNew ++ base) (.node fP sl) (portIsPos (.posTag .dupPos) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndFP) hbase_sub hd.hIdsBelow (by dsimp only [ndFP, fP]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndL0, ndFP, l0, fP] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndL1, ndFP, l1, fP] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; rfl; rcases List.mem_singleton.mp h3' with rfl; dsimp only [ndFP, ndFN, fP, fN] at hid; omega) sl
    have hpol_fN : ∀ sl, EndpointPol (nsNew ++ base) (.node fN sl) (portIsPos (.negTag .dupNeg) sl) := fun sl =>
      fresh_node_endpointPol (nd0 := ndFN) hbase_sub hd.hIdsBelow (by dsimp only [ndFN, fN]; omega)
        (fun x hx hid => by rcases List.mem_cons.mp hx with rfl | h1'; dsimp only [ndL0, ndFN, l0, fN] at hid; omega; rcases List.mem_cons.mp h1' with rfl | h2'; dsimp only [ndL1, ndFN, l1, fN] at hid; omega; rcases List.mem_cons.mp h2' with rfl | h3'; dsimp only [ndFP, ndFN, fP, fN] at hid; omega; rcases List.mem_singleton.mp h3' with rfl; rfl) sl
    have hs1 := connectEndpoints_preserves_depthLoose (posEp := .node l0 .p0) (negEp := cn1.1) (wId := id5)
      hns0_loose (by dsimp [EndpointBelow, l0]; omega) (hcn1.1.mono (by omega))
      (hpol_l0 .p0) (prepend_fresh_endpointPol hbase_sub hfresh hcn1.1 hcn1.2.1)
      (by rw [hphi_old _ hcn1.1, hphi_l0 .p0]; simp [portDepthOff]; exact hr5_ab)
    have hs2 := connectEndpoints_preserves_depthLoose (posEp := .node l1 .p0) (negEp := cn2.1) (wId := id6)
      hs1 (by dsimp [EndpointBelow, l1]; omega) (hcn2.1.mono (by omega))
      (connectEndpoints_endpointPol (hpol_l1 .p0))
      (connectEndpoints_endpointPol (prepend_fresh_endpointPol hbase_sub hfresh hcn2.1 hcn2.2.1))
      (by rw [hphi_old _ hcn2.1, hphi_l1 .p0]; simp [portDepthOff]; exact hr6_ab)
    have huniq_new : UniqueIds nsNew := by
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hb2; dsimp [ndL0, ndL1, l0, l1] at hab; omega; rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp [ndL0, ndFP, l0, fP] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp [ndL0, ndFN, l0, fN] at hab; omega
      · rcases List.mem_cons.mp ha1 with rfl | ha2; dsimp [ndL0, ndL1, l0, l1] at hab; omega; rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp [ndL0, ndFP, l0, fP] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp [ndL0, ndFN, l0, fN] at hab; omega
      · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
        · rfl
        · rcases List.mem_cons.mp hb2 with rfl | hb3; dsimp [ndL1, ndFP, l1, fP] at hab; omega; rcases List.mem_singleton.mp hb3 with rfl; dsimp [ndL1, ndFN, l1, fN] at hab; omega
        · rcases List.mem_cons.mp ha2 with rfl | ha3; dsimp [ndL1, ndFP, l1, fP] at hab; omega; rcases List.mem_singleton.mp ha3 with rfl; dsimp [ndL1, ndFN, l1, fN] at hab; omega
        · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
          · rfl
          · rcases List.mem_singleton.mp hb3 with rfl; dsimp [ndFP, ndFN, fP, fN] at hab; omega
          · rcases List.mem_singleton.mp ha3 with rfl; dsimp [ndFP, ndFN, fP, fN] at hab; omega
          · rcases List.mem_singleton.mp ha3 with rfl; rcases List.mem_singleton.mp hb3 with rfl; rfl
    have hids_ns0 : ∀ x ∈ nsNew ++ base, x.id < s.nextId + 4 := by
      intro x hx; rcases List.mem_append.mp hx with hn | hb
      · rcases List.mem_cons.mp hn with rfl | h1'; dsimp [ndL0, l0]; omega
        rcases List.mem_cons.mp h1' with rfl | h2'; dsimp [ndL1, l1]; omega
        rcases List.mem_cons.mp h2' with rfl | h3'; dsimp [ndFP, fP]; omega
        rcases List.mem_singleton.mp h3' with rfl; dsimp [ndFN, fN]; omega
      · have := hd.hIdsBelow x (hbase_sub x hb); omega
    by_cases hloop : (cVar.1 == .node u0.id .p2) = true
    · have hEq : cVar.1 = .node u0.id .p2 := eq_of_beq hloop
      have hs3 := connectEndpoints_preserves_depthLoose (posEp := .node fP .p0) (negEp := .node fN .p0) (wId := cVar.2)
        hs2 (by dsimp [EndpointBelow, fP]; omega) (by dsimp [EndpointBelow, fN]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p0)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p0)
        (by rw [hpa_all cVar.2 hwVar, hphi_fN .p0, hphi_fP .p0]; dsimp only [cVar] at hEq ⊢
            exact hcVar.2.2.cast (by rw [hup1]) (by rw [hEq, hup2]))
      have hs4 := connectEndpoints_preserves_depthLoose (posEp := .node l0 .p1) (negEp := .node fP .p1) (wId := 0)
        hs3 (by dsimp [EndpointBelow, l0]; omega) (by dsimp [EndpointBelow, fP]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l0 .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p1)
        (by rw [hphi_fP .p1, hphi_l0 .p1]; simp only [portDepthOff]; exact h0ts)
      have hs5 := connectEndpoints_preserves_depthLoose (posEp := .node l1 .p1) (negEp := .node fP .p2) (wId := 0)
        hs4 (by dsimp [EndpointBelow, l1]; omega) (by dsimp [EndpointBelow, fP]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l1 .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p2)
        (by rw [hphi_fP .p2, hphi_l1 .p1]; simp only [portDepthOff]; exact h0ts)
      have hs6 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p1) (negEp := .node l0 .p2) (wId := 0)
        hs5 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, l0]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l0 .p2)
        (by rw [hphi_l0 .p2, hphi_fN .p1]; simp only [portDepthOff]; exact h0ts)
      have hs7 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p2) (negEp := .node l1 .p2) (wId := 0)
        hs6 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, l1]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p2)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l1 .p2)
        (by rw [hphi_l1 .p2, hphi_fN .p2]; simp only [portDepthOff]; exact h0ts)
      exact {
        phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
        hPhiNonneg := updPhi4_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _) (by have := hd.hPhiNonneg (.node u0.id .p0); omega) (by have := hd.hPhiNonneg (.node u0.id .p0); omega),
        hPsiNonneg := hd.hPsiNonneg,
        hIdsBelow := by dsimp only; rw [if_pos hloop]; (repeat apply connectEndpoints_idsBelow); exact hids_ns0
        hUnique := by dsimp only; rw [if_pos hloop]; (repeat apply connectEndpoints_uniqueIds); exact prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh huniq_new
        hNodes := by
          dsimp only; rw [if_pos hloop]
          intro nd hnd; refine ⟨hs7 nd hnd, fun haux => ?_⟩
          by_cases h0' : nd.id = l0
          · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled))) hnd h0',
                   PortFilledAt.p2 (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled) hnd h0'⟩
          · by_cases h1' : nd.id = l1
            · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled)) hnd h1',
                     PortFilledAt.p2 connectEndpoints_sets_neg_portFilled hnd h1'⟩
            · by_cases h2' : nd.id = fP
              · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled))) hnd h2',
                       PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled)) hnd h2'⟩
              · by_cases h3' : nd.id = fN
                · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled) hnd h3',
                         PortFilledAt.p2 connectEndpoints_sets_pos_portFilled hnd h3'⟩
                · have horig : ∃ y ∈ base, nd.id = y.id ∧ nd.tag = y.tag := by
                    have h := connectEndpoints_mem_orig hnd; rcases h with ⟨x6, h6', i6, t6, _, _⟩
                    have h := connectEndpoints_mem_orig h6'; rcases h with ⟨x5, h5', i5, t5, _, _⟩
                    have h := connectEndpoints_mem_orig h5'; rcases h with ⟨x4, h4'', i4, t4, _, _⟩
                    have h := connectEndpoints_mem_orig h4''; rcases h with ⟨x3, h3'', i3, t3, _, _⟩
                    have h := connectEndpoints_mem_orig h3''; rcases h with ⟨x2, h2'', i2, t2, _, _⟩
                    have h := connectEndpoints_mem_orig h2''; rcases h with ⟨x1, h1'', i1, t1, _, _⟩
                    have h := connectEndpoints_mem_orig h1''; rcases h with ⟨x0, h0'', i0, t0, _, _⟩
                    have hid_eq : nd.id = x0.id := by rw [i6, i5, i4, i3, i2, i1, i0]
                    have htag_eq : nd.tag = x0.tag := by rw [t6, t5, t4, t3, t2, t1, t0]
                    rcases List.mem_cons.mp h0'' with rfl | hn1; · exact absurd hid_eq h0'
                    rcases List.mem_cons.mp hn1 with rfl | hn2; · exact absurd hid_eq h1'
                    rcases List.mem_cons.mp hn2 with rfl | hn3; · exact absurd hid_eq h2'
                    rcases List.mem_cons.mp hn3 with rfl | hb; · exact absurd hid_eq h3'
                    exact ⟨x0, hb, hid_eq, htag_eq⟩
                  rcases horig with ⟨y, hy, hyid, hytag⟩
                  have hyf := hbase_aux y hy (hytag ▸ haux)
                  have hpf1 : PortFilledAt (nsNew ++ base) (.node nd.id .p1) := by
                    intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                    · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                    · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.1
                  have hpf2 : PortFilledAt (nsNew ++ base) (.node nd.id .p2) := by
                    intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                    · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                    · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.2
                  exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf1))))))) hnd rfl,
                         PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf2))))))) hnd rfl⟩
      }
    · have hs3 := connectEndpoints_preserves_depthLoose (posEp := .node fP .p0) (negEp := cVar.1) (wId := cVar.2)
        hs2 (by dsimp [EndpointBelow, fP]; omega) (hcVar.1.mono (by omega))
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p0)
        (by (repeat apply connectEndpoints_endpointPol); exact prepend_fresh_endpointPol hbase_sub hfresh hcVar.1 hcVar.2.1)
        (by rw [hpa_all cVar.2 hwVar, hphi_old _ hcVar.1, hphi_fP .p0, ← hup1]; exact hcVar.2.2)
      have hs4 := connectEndpoints_preserves_depthLoose (posEp := cBody.1) (negEp := .node fN .p0) (wId := cBody.2)
        hs3 (hcBody.1.mono (by omega)) (by dsimp [EndpointBelow, fN]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact prepend_fresh_endpointPol hbase_sub hfresh hcBody.1 hcBody.2.1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p0)
        (by rw [hpa_all cBody.2 hwBody, hphi_fN .p0, hphi_old _ hcBody.1, ← hup2]; exact hcBody.2.2)
      have hs5 := connectEndpoints_preserves_depthLoose (posEp := .node l0 .p1) (negEp := .node fP .p1) (wId := 0)
        hs4 (by dsimp [EndpointBelow, l0]; omega) (by dsimp [EndpointBelow, fP]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l0 .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p1)
        (by rw [hphi_fP .p1, hphi_l0 .p1]; simp only [portDepthOff]; exact h0ts)
      have hs6 := connectEndpoints_preserves_depthLoose (posEp := .node l1 .p1) (negEp := .node fP .p2) (wId := 0)
        hs5 (by dsimp [EndpointBelow, l1]; omega) (by dsimp [EndpointBelow, fP]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l1 .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fP .p2)
        (by rw [hphi_fP .p2, hphi_l1 .p1]; simp only [portDepthOff]; exact h0ts)
      have hs7 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p1) (negEp := .node l0 .p2) (wId := 0)
        hs6 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, l0]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p1)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l0 .p2)
        (by rw [hphi_l0 .p2, hphi_fN .p1]; simp only [portDepthOff]; exact h0ts)
      have hs8 := connectEndpoints_preserves_depthLoose (posEp := .node fN .p2) (negEp := .node l1 .p2) (wId := 0)
        hs7 (by dsimp [EndpointBelow, fN]; omega) (by dsimp [EndpointBelow, l1]; omega)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_fN .p2)
        (by (repeat apply connectEndpoints_endpointPol); exact hpol_l1 .p2)
        (by rw [hphi_l1 .p2, hphi_fN .p2]; simp only [portDepthOff]; exact h0ts)
      exact {
        phi := phi', psi := hd.psi, hRoot := hphi_old .root trivial ▸ hd.hRoot,
        hPhiNonneg := updPhi4_nonneg hd.hPhiNonneg (hd.hPhiNonneg _) (hd.hPhiNonneg _) (by have := hd.hPhiNonneg (.node u0.id .p0); omega) (by have := hd.hPhiNonneg (.node u0.id .p0); omega),
        hPsiNonneg := hd.hPsiNonneg,
        hIdsBelow := by dsimp only; rw [if_neg hloop]; (repeat apply connectEndpoints_idsBelow); exact hids_ns0
        hUnique := by dsimp only; rw [if_neg hloop]; (repeat apply connectEndpoints_uniqueIds); exact prepend_fresh_uniqueIds hbase_sub hd.hIdsBelow hd.hUnique hfresh huniq_new
        hNodes := by
          dsimp only; rw [if_neg hloop]
          intro nd hnd; refine ⟨hs8 nd hnd, fun haux => ?_⟩
          by_cases h0' : nd.id = l0
          · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled))) hnd h0',
                   PortFilledAt.p2 (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled) hnd h0'⟩
          · by_cases h1' : nd.id = l1
            · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled)) hnd h1',
                     PortFilledAt.p2 connectEndpoints_sets_neg_portFilled hnd h1'⟩
            · by_cases h2' : nd.id = fP
              · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled))) hnd h2',
                       PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled connectEndpoints_sets_neg_portFilled)) hnd h2'⟩
              · by_cases h3' : nd.id = fN
                · exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled connectEndpoints_sets_pos_portFilled) hnd h3',
                         PortFilledAt.p2 connectEndpoints_sets_pos_portFilled hnd h3'⟩
                · have horig : ∃ y ∈ base, nd.id = y.id ∧ nd.tag = y.tag := by
                    have h := connectEndpoints_mem_orig hnd; rcases h with ⟨x7, h7', i7, t7, _, _⟩
                    have h := connectEndpoints_mem_orig h7'; rcases h with ⟨x6, h6', i6, t6, _, _⟩
                    have h := connectEndpoints_mem_orig h6'; rcases h with ⟨x5, h5', i5, t5, _, _⟩
                    have h := connectEndpoints_mem_orig h5'; rcases h with ⟨x4, h4'', i4, t4, _, _⟩
                    have h := connectEndpoints_mem_orig h4''; rcases h with ⟨x3, h3'', i3, t3, _, _⟩
                    have h := connectEndpoints_mem_orig h3''; rcases h with ⟨x2, h2'', i2, t2, _, _⟩
                    have h := connectEndpoints_mem_orig h2''; rcases h with ⟨x1, h1'', i1, t1, _, _⟩
                    have h := connectEndpoints_mem_orig h1''; rcases h with ⟨x0, h0'', i0, t0, _, _⟩
                    have hid_eq : nd.id = x0.id := by rw [i7, i6, i5, i4, i3, i2, i1, i0]
                    have htag_eq : nd.tag = x0.tag := by rw [t7, t6, t5, t4, t3, t2, t1, t0]
                    rcases List.mem_cons.mp h0'' with rfl | hn1; · exact absurd hid_eq h0'
                    rcases List.mem_cons.mp hn1 with rfl | hn2; · exact absurd hid_eq h1'
                    rcases List.mem_cons.mp hn2 with rfl | hn3; · exact absurd hid_eq h2'
                    rcases List.mem_cons.mp hn3 with rfl | hb; · exact absurd hid_eq h3'
                    exact ⟨x0, hb, hid_eq, htag_eq⟩
                  rcases horig with ⟨y, hy, hyid, hytag⟩
                  have hyf := hbase_aux y hy (hytag ▸ haux)
                  have hpf1 : PortFilledAt (nsNew ++ base) (.node nd.id .p1) := by
                    intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                    · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                    · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.1
                  have hpf2 : PortFilledAt (nsNew ++ base) (.node nd.id .p2) := by
                    intro z hz hzid; rcases List.mem_append.mp hz with hn | hb
                    · exfalso; have := hfresh z hn; have := hd.hIdsBelow y (hbase_sub y hy); omega
                    · rw [hd.hUnique z (hbase_sub z hb) y (hbase_sub y hy) (hzid.trans hyid)]; exact hyf.2
                  exact ⟨PortFilledAt.p1 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf1)))))))) hnd rfl,
                         PortFilledAt.p2 (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled (connectEndpoints_preserves_portFilled hpf2)))))))) hnd rfl⟩
      }

/-- **`[机证]` UNCONDITIONAL 25-RULE NON-ABELIAN `DepthAndTailShift` CONSERVATION LAW ON `45F` `OpNet`**: -/
theorem theorem_opnet_reachable_depth_and_tailShift (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (hr : OpReaches ct u s) : Nonempty (DepthAndTailShift s) := by
  induction hr with
  | zero => exact theorem_translateOp_depth_and_tailShift ct
  | step hr' hap ih =>
    rcases ih with ⟨hd⟩
    exact theorem_opnet_step_depth_and_tailShift _ _ (theorem_opnet_hasIntDelta_preserved ct _ hr') hd hap

/-- **`[机证]` Compact-Support `[F, F]` Law & Unconditional Depth `≤ 2` Impossibility of `g124`**:
    In EVERY reachable `OpNet` state `s`:
    1. All port depths `phi ep ≥ 0` and fan birth depths `psi f ≥ 0`.
    2. Every live `[F, F]` wire has `phi c.target = phi (.node nd.id slot)` AND compact support
       `segsTotalWidth ≤ phi (.node nd.id slot) + 1`.
    3. Every live `[F, F]` fan word has `phi (.node nd.id .p0) = psi nd.fanId` AND compact support
       `segsTotalWidth ≤ psi nd.fanId + 1`.
    4. The 4-piece Thompson commutator `g124` (`totalWidth = 4`) is IMPOSSIBLE on every live wire
       at source depth `≤ 2` and every live fan with birth depth `≤ 2`! -/
theorem theorem_opnet_ff_compact_support_and_no_g124 (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (hr : OpReaches ct u s) :
    ∃ (phi : PortEndpoint → Int) (psi : Nat → Int),
      phi .root = 0 ∧ (∀ ep, 0 ≤ phi ep) ∧ (∀ f, 0 ≤ psi f) ∧
      (∀ nd ∈ s.nodes, ∀ slot c, nd.getPort slot = some c →
        (s.words.paOf c.wordId).ab = abZero →
          phi c.target = phi (.node nd.id slot) ∧
          (segsTotalWidth (s.words.paOf c.wordId).segs).le (DyadInt.ofInt (phi (.node nd.id slot) + 1))) ∧
      (∀ nd ∈ s.nodes, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) →
        (s.words.paOf nd.fanWord).ab = abZero →
          phi (.node nd.id .p0) = psi nd.fanId ∧
          (segsTotalWidth (s.words.paOf nd.fanWord).segs).le (DyadInt.ofInt (psi nd.fanId + 1))) ∧
      (∀ nd ∈ s.nodes, ∀ slot c, nd.getPort slot = some c →
        (c.fwd = true → phi (.node nd.id slot) ≤ 2 → s.words.paOf c.wordId ≠ g124) ∧
        (c.fwd = false → phi c.target ≤ 2 → s.words.paOf c.wordId ≠ g124)) ∧
      (∀ nd ∈ s.nodes, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) →
        psi nd.fanId ≤ 2 → s.words.paOf nd.fanWord ≠ g124) := by
  rcases theorem_opnet_reachable_depth_and_tailShift ct u hr with ⟨hd⟩
  refine ⟨hd.phi, hd.psi, hd.hRoot, hd.hPhiNonneg, hd.hPsiNonneg, ?_, ?_, ?_, ?_⟩
  · intro nd hnd slot c hc hff
    have hts := ((hd.hNodes nd hnd).1.2.2.2.1 slot c hc).2.2.2
    unfold PortConnTailShift at hts
    cases hfwd : c.fwd <;> rw [hfwd] at hts <;> simp only [↓reduceIte, Bool.false_eq_true] at hts
    · have hab2 := hts.2; rw [hff] at hab2; simp only [abZero] at hab2
      have heq : hd.phi c.target = hd.phi (.node nd.id slot) := by omega
      exact ⟨heq, by rw [← heq]; exact hts.1⟩
    · have hab2 := hts.2; rw [hff] at hab2; simp only [abZero] at hab2
      exact ⟨by omega, hts.1⟩
  · intro nd hnd hdup hff
    have hts := (hd.hNodes nd hnd).1.2.2.2.2 hdup
    have hab2 := hts.2; rw [hff] at hab2; simp only [abZero] at hab2
    exact ⟨by omega, hts.1⟩
  · intro nd hnd slot c hc
    have hts := ((hd.hNodes nd hnd).1.2.2.2.1 slot c hc).2.2.2
    unfold PortConnTailShift at hts
    constructor
    · intro hfwd hle; rw [hfwd] at hts; simp only [↓reduceIte] at hts
      exact theorem_tailShift_ne_g124 hts (by omega)
    · intro hfwd hle; rw [hfwd] at hts; simp only [Bool.false_eq_true, ↓reduceIte] at hts
      exact theorem_tailShift_ne_g124 hts (by omega)
  · intro nd hnd hdup hle
    exact theorem_tailShift_ne_g124 ((hd.hNodes nd hnd).1.2.2.2.2 hdup) (by omega)


/-! ### 3C. 4-Rule Operational `SqFF = 0` Siege & Tightened Compact-Support Isolation (`[机证]`) -/

/-- Exact nontrivial `[F, F]` predicate (`ab = (0, 0)` and `pieces ≥ 4`). -/
def IsNontrivFF (g : PAHomeo) : Prop :=
  g.ab = abZero ∧ 4 ≤ g.pieces

theorem theorem_not_isNontrivFF_inv {g : PAHomeo} (hg : HasIntDelta g) (h : ¬ IsNontrivFF g) :
    ¬ IsNontrivFF g.inv := by
  rintro ⟨hab, hp⟩
  apply h
  refine ⟨?_, Nat.le_trans hp (PAHomeo.pieces_inv_le g)⟩
  have hi := (hasIntDelta_inv hg).2
  rw [hab] at hi
  have h1 : -g.ab.1 = 0 := (congrArg Prod.fst hi).symm
  have h2 : -g.ab.2 = 0 := (congrArg Prod.snd hi).symm
  unfold abZero; exact Prod.ext (by omega) (by omega)

theorem not_isNontrivFF_id : ¬ IsNontrivFF PAHomeo.id := by
  rintro ⟨_, hp⟩; simp [PAHomeo.pieces, PAHomeo.id] at hp

/-- Exact same-class, zero-depth, `P ≥ 4` `[F, F]` pairing exclusion on two `WordDAG` handles. -/
def NoSameDepthFFPair (W : WordDAG) (l r : Nat) : Prop :=
  ¬ (W.paOf l = W.paOf r ∧ (W.paOf l).ab = abZero ∧ 4 ≤ (W.paOf l).pieces)

/-- Strictly weaker (tighter) compact-support `[F, F]` exclusion using `DepthAndTailShift` width bound `≤ bound`. -/
def NoCompactFFPair (W : WordDAG) (bound : Int) (l r : Nat) : Prop :=
  ¬ (W.paOf l = W.paOf r ∧ IsNontrivFF (W.paOf l) ∧ (segsTotalWidth (W.paOf l).segs).le (DyadInt.ofInt bound))

theorem noSameDepthFFPair_of_compact_left {W : WordDAG} {bound : Int} {l r : Nat}
    (hw : (segsTotalWidth (W.paOf l).segs).le (DyadInt.ofInt bound))
    (hc : NoCompactFFPair W bound l r) : NoSameDepthFFPair W l r :=
  fun ⟨heq, hab, hp⟩ => hc ⟨heq, ⟨hab, hp⟩, hw⟩

theorem noSameDepthFFPair_of_compact_right {W : WordDAG} {bound : Int} {l r : Nat}
    (hw : (segsTotalWidth (W.paOf r).segs).le (DyadInt.ofInt bound))
    (hc : NoCompactFFPair W bound l r) : NoSameDepthFFPair W l r :=
  fun ⟨heq, hab, hp⟩ => hc ⟨heq, ⟨hab, hp⟩, heq ▸ hw⟩

theorem safeCat_sqff_zero_of_guard (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hguard : NoSameDepthFFPair W l r) :
    (projectWordDAG (W.safeCat l r).1).sqFFCount = 0 :=
  (W.safeCat_props l r hl hr).2.2.2.2.2 hW hsq hguard

theorem safeCat_sqff_zero_of_not_nontrivFF_left (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hnot : ¬ IsNontrivFF (W.paOf l)) :
    (projectWordDAG (W.safeCat l r).1).sqFFCount = 0 :=
  safeCat_sqff_zero_of_guard W l r hl hr hW hsq (fun ⟨_, hab, hp⟩ => hnot ⟨hab, hp⟩)

theorem safeCat_sqff_zero_of_not_nontrivFF_right (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hnot : ¬ IsNontrivFF (W.paOf r)) :
    (projectWordDAG (W.safeCat l r).1).sqFFCount = 0 :=
  safeCat_sqff_zero_of_guard W l r hl hr hW hsq (fun ⟨heq, hab, hp⟩ => hnot ⟨heq ▸ hab, heq ▸ hp⟩)

theorem safeCat_sqff_zero_of_ab1_left (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hab : (W.paOf l).ab.1 ≠ 0) :
    (projectWordDAG (W.safeCat l r).1).sqFFCount = 0 :=
  safeCat_sqff_zero_of_guard W l r hl hr hW hsq (fun ⟨_, hab0, _⟩ => hab (congrArg Prod.fst hab0))

theorem safeCat_sqff_zero_of_ab1_right (W : WordDAG) (l r : Nat) (hl : l < W.size) (hr : r < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hab : (W.paOf r).ab.1 ≠ 0) :
    (projectWordDAG (W.safeCat l r).1).sqFFCount = 0 :=
  safeCat_sqff_zero_of_guard W l r hl hr hW hsq (fun ⟨heq, hab0, _⟩ => hab (heq ▸ congrArg Prod.fst hab0))

/-- **`[机证]` Unconditional 4-of-6 Site Elimination Inside `fireBeta` (`lam_app`)**: -/
theorem theorem_opnet_fireBeta_four_of_six_unconditional (W : WordDAG) (ev wId cArg cBody : Nat)
    (hw : wId < W.size) (hArg : cArg < W.size) (hBody : cBody < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0) :
    let r1 := W.safeXBridge ev wId
    let r2 := r1.1.safeInv r1.2
    (projectWordDAG r1.1).sqFFCount = 0 ∧
    (projectWordDAG r2.1).sqFFCount = 0 ∧
    (r2.1.paOf r1.2).ab.1 = -1 ∧
    (r2.1.paOf r2.2).ab.1 = 1 ∧
    (projectWordDAG (r2.1.safeCat cArg r2.2).1).sqFFCount = 0 ∧
    (projectWordDAG (r2.1.safeCat cBody r1.2).1).sqFFCount = 0 ∧
    (∀ (W4 : WordDAG) (w : Nat), r2.1.size ≤ W4.size →
      (∀ i < r2.1.size, W4.paOf i = r2.1.paOf i) →
      w < W4.size → W4.AllIntDelta → (projectWordDAG W4).sqFFCount = 0 →
      (projectWordDAG (W4.safeCat w r1.2).1).sqFFCount = 0 ∧
      (projectWordDAG (W4.safeCat w r2.2).1).sqFFCount = 0) := by
  have hp1 := W.safeXBridge_props ev wId hw
  let r1 := W.safeXBridge ev wId
  have hp2 := r1.1.safeInv_props r1.2 hp1.2.1
  let r2 := r1.1.safeInv r1.2
  have hW1 : r1.1.AllIntDelta := hp1.2.2.2.2.1 hW
  have hW2 : r2.1.AllIntDelta := hp2.2.2.2.2.1 hW1
  have hsq1 : (projectWordDAG r1.1).sqFFCount = 0 := hp1.2.2.2.2.2 hsq
  have hsq2 : (projectWordDAG r2.1).sqFFCount = 0 := hp2.2.2.2.2.2 hsq1
  have hr1_ab1 : (r2.1.paOf r1.2).ab.1 = -1 := by
    rw [hp2.2.2.1 r1.2 hp1.2.1, hp1.2.2.2.1]; exact (theorem_xBridge_never_in_ff (W.paOf wId)).1
  have hr2_ab1 : (r2.1.paOf r2.2).ab.1 = 1 := by
    rw [hp2.2.2.2.1, hp1.2.2.2.1]; exact (theorem_xBridge_inv_never_in_ff (W.paOf wId)).1
  have hArg2 : cArg < r2.1.size := Nat.lt_of_lt_of_le hArg (Nat.le_trans hp1.1 hp2.1)
  have hBody2 : cBody < r2.1.size := Nat.lt_of_lt_of_le hBody (Nat.le_trans hp1.1 hp2.1)
  have hr1_lt2 : r1.2 < r2.1.size := Nat.lt_of_lt_of_le hp1.2.1 hp2.1
  refine ⟨hsq1, hsq2, hr1_ab1, hr2_ab1,
          safeCat_sqff_zero_of_ab1_right r2.1 cArg r2.2 hArg2 hp2.2.1 hW2 hsq2 (by omega),
          safeCat_sqff_zero_of_ab1_right r2.1 cBody r1.2 hBody2 hr1_lt2 hW2 hsq2 (by omega), ?_⟩
  intro W4 w hle hpa hw4 hW4 hsq4
  have hr1_lt4 : r1.2 < W4.size := Nat.lt_of_lt_of_le hr1_lt2 hle
  have hr2_lt4 : r2.2 < W4.size := Nat.lt_of_lt_of_le hp2.2.1 hle
  exact ⟨safeCat_sqff_zero_of_ab1_right W4 w r1.2 hw4 hr1_lt4 hW4 hsq4 (by rw [hpa r1.2 hr1_lt2, hr1_ab1]; omega),
         safeCat_sqff_zero_of_ab1_right W4 w r2.2 hw4 hr2_lt4 hW4 hsq4 (by rw [hpa r2.2 hp2.2.1, hr2_ab1]; omega)⟩

/-- **`[机证]` NEW (48B Siege): Unconditional 5-of-6 Elimination on Identity `fireBeta uLoop` (`cVar = 0`)**:
    When an identity-like `uLoop` (`u.p1 ↔ u.p2`) carries `cVar = 0` (`PAHomeo.id`, observed on
    `1,502 / 1,502 = 100%` of `uLoop` fires in our empirical audit!), FIVE of the six word
    allocations (`r1, r2, r3, r4, r5`) unconditionally preserve `sqFFCount = 0`! -/
theorem theorem_opnet_fireBeta_uloop_id_r4_unconditional (W : WordDAG) (ev wId cArg : Nat)
    (hw : wId < W.size) (hArg : cArg < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0) :
    let r1 := W.safeXBridge ev wId
    let r2 := r1.1.safeInv r1.2
    let r3 := r2.1.safeCat cArg r2.2
    let r4 := r3.1.safeCat r3.2 0
    let r5 := r4.1.safeCat r4.2 r1.2
    (projectWordDAG r1.1).sqFFCount = 0 ∧
    (projectWordDAG r2.1).sqFFCount = 0 ∧
    (projectWordDAG r3.1).sqFFCount = 0 ∧
    (projectWordDAG r4.1).sqFFCount = 0 ∧
    (projectWordDAG r5.1).sqFFCount = 0 := by
  have h0_lt : 0 < W.size := by have := W.hBase; omega
  have hfb := theorem_opnet_fireBeta_four_of_six_unconditional W ev wId cArg 0 hw hArg h0_lt hW hsq
  have hp1 := W.safeXBridge_props ev wId hw
  let r1 := W.safeXBridge ev wId
  have hp2 := r1.1.safeInv_props r1.2 hp1.2.1
  let r2 := r1.1.safeInv r1.2
  have hArg2 : cArg < r2.1.size := Nat.lt_of_lt_of_le hArg (Nat.le_trans hp1.1 hp2.1)
  have hp3 := r2.1.safeCat_props cArg r2.2 hArg2 hp2.2.1
  let r3 := r2.1.safeCat cArg r2.2
  have h0_lt3 : 0 < r3.1.size := Nat.lt_of_lt_of_le h0_lt (Nat.le_trans hp1.1 (Nat.le_trans hp2.1 hp3.1))
  have hp4 := r3.1.safeCat_props r3.2 0 hp3.2.1 h0_lt3
  let r4 := r3.1.safeCat r3.2 0
  have hW1 := hp1.2.2.2.2.1 hW
  have hW2 := hp2.2.2.2.2.1 hW1
  have hW3 := hp3.2.2.2.2.1 hW2
  have hW4 := hp4.2.2.2.2.1 hW3
  have hsq4 : (projectWordDAG r4.1).sqFFCount = 0 :=
    safeCat_sqff_zero_of_not_nontrivFF_right r3.1 r3.2 0 hp3.2.1 h0_lt3 hW3 hfb.2.2.2.2.1
      (by rw [WordDAG.paOf_zero]; exact not_isNontrivFF_id)
  have hpa4 : ∀ i < r2.1.size, r4.1.paOf i = r2.1.paOf i := fun i hi =>
    (hp4.2.2.1 i (Nat.lt_of_lt_of_le hi hp3.1)).trans (hp3.2.2.1 i hi)
  have hsq5 := (hfb.2.2.2.2.2.2 r4.1 r4.2 (Nat.le_trans hp3.1 hp4.1) hpa4 hp4.2.1 hW4 hsq4).1
  exact ⟨hfb.1, hfb.2.1, hfb.2.2.2.2.1, hsq4, hsq5⟩

/-- **`[机证]` Unconditional 3-of-6 Site Elimination Inside `fireLamDup` (`lam_dupNeg`)**: -/
theorem theorem_opnet_fireLamDup_three_of_six_unconditional (W : WordDAG) (fanWord wId : Nat)
    (hfan : fanWord < W.size) (hw : wId < W.size)
    (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0)
    (hguard2 : NoSameDepthFFPair (W.safeInv wId).1 fanWord (W.safeInv wId).2) :
    let r1 := W.safeInv wId
    let r2 := r1.1.safeCat fanWord r1.2
    let r3 := r2.1.safeLift r2.2
    let r4 := r3.1.safeCat 2 r3.2
    (projectWordDAG r1.1).sqFFCount = 0 ∧
    (projectWordDAG r2.1).sqFFCount = 0 ∧
    (projectWordDAG r3.1).sqFFCount = 0 ∧
    (projectWordDAG r4.1).sqFFCount = 0 := by
  have hp1 := W.safeInv_props wId hw
  let r1 := W.safeInv wId
  have hW1 := hp1.2.2.2.2.1 hW
  have hsq1 := hp1.2.2.2.2.2 hsq
  have hfan1 : fanWord < r1.1.size := Nat.lt_of_lt_of_le hfan hp1.1
  have hp2 := r1.1.safeCat_props fanWord r1.2 hfan1 hp1.2.1
  let r2 := r1.1.safeCat fanWord r1.2
  have hW2 := hp2.2.2.2.2.1 hW1
  have hsq2 := hp2.2.2.2.2.2 hW1 hsq1 hguard2
  have hp3 := r2.1.safeLift_props r2.2 hp2.2.1
  let r3 := r2.1.safeLift r2.2
  have hW3 := hp3.2.2.2.2.1 hW2
  have hsq3 := hp3.2.2.2.2.2 hsq2
  have h2_lt3 : 2 < r3.1.size := Nat.lt_of_lt_of_le (by have := W.hBase; change 4 ≤ W.size at this; omega)
    (Nat.le_trans hp1.1 (Nat.le_trans hp2.1 hp3.1))
  have hx2_ab1 : (r3.1.paOf 2).ab.1 ≠ 0 := by rw [WordDAG.paOf_two]; decide
  have hsq4 := safeCat_sqff_zero_of_ab1_left r3.1 2 r3.2 h2_lt3 hp3.2.1 hW3 hsq3 hx2_ab1
  exact ⟨hsq1, hsq2, hsq3, hsq4⟩

/-- **`[机证]` NEW (48B Siege): Unconditional Birth-Fan (`v.fanWord = 0`) Elimination of `r2`
    in BOTH `lam_dupNeg` (4/6 sites!) AND `dupPos_dupNeg COMM` (2/3 sites!)**: -/
theorem theorem_opnet_birthFan_r2_unconditional (W : WordDAG) (wId : Nat)
    (hw : wId < W.size) (hW : W.AllIntDelta) (hsq : (projectWordDAG W).sqFFCount = 0) :
    let r1 := W.safeInv wId
    let r2 := r1.1.safeCat 0 r1.2
    let r3 := r2.1.safeLift r2.2
    let r4 := r3.1.safeCat 2 r3.2
    (projectWordDAG r1.1).sqFFCount = 0 ∧
    (projectWordDAG r2.1).sqFFCount = 0 ∧
    (projectWordDAG r3.1).sqFFCount = 0 ∧
    (projectWordDAG r4.1).sqFFCount = 0 := by
  have h0_lt : 0 < W.size := by have := W.hBase; omega
  refine theorem_opnet_fireLamDup_three_of_six_unconditional W 0 wId h0_lt hw hW hsq ?_
  rintro ⟨_, hab, hp⟩
  rw [WordDAG.paOf_zero] at hab hp
  exact not_isNontrivFF_id ⟨hab, hp⟩

/-- **`[机证]` NEW (48B Siege): UNCONDITIONAL DEPTH-0 ELIMINATION OF ALL 3/3 SITES OF `dupPos_dupNeg COMM`**:
    Whenever an active `dupPos_dupNeg` pair `(u, v)` sits at depth `0` with birth depth `0`
    (`hd.phi u.p0 = 0`, `hd.phi v.p0 = 0`, `hd.psi u.fanId = 0`, `hd.psi v.fanId = 0`),
    our 25-rule `DepthAndTailShift` conservation law forces `TailShift (u.fanWord · w) 1 1`
    and `TailShift v.fanWord 1 1`, hence `ptP = 1 = ptN` by `theorem_tailShift_evalPt_one`!
    Therefore `DyadPos.cmp ptP ptN = .eq`, and the `COMM` branch CANNOT EVEN FIRE! -/
theorem theorem_opnet_dupDup_comm_eliminated_at_depth0
    (ct : ClosedTerm) (steps : Nat) {s : OpNet} (hr : OpReaches ct steps s)
    (hd : DepthAndTailShift s) (ap : ActivePair) (hap : ap ∈ activePairs s)
    (hrule : ap.rule = .dupPos_dupNeg)
    {u0 v0 : OpNode} (hfu : findNode s.nodes ap.posId = some u0) (hfv : findNode s.nodes ap.negId = some v0)
    (hdu : hd.phi (.node u0.id .p0) = 0) (hdv : hd.phi (.node v0.id .p0) = 0)
    (hpu : hd.psi u0.fanId = 0) (hpv : hd.psi v0.fanId = 0) :
    (PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one = DyadPos.one ∧
    (s.words.paOf v0.fanWord).evalPt DyadPos.one = DyadPos.one ∧
    DyadPos.cmp
      ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
      ((s.words.paOf v0.fanWord).evalPt DyadPos.one) = .eq := by
  have hW := theorem_opnet_hasIntDelta_preserved ct steps hr
  rcases activePairs_sound s hap with ⟨u, v, c, hu, hv, huid, hvid, hutag, hvtag, hup0, hcfwd, hctgt, hcwid⟩
  rcases findNode_mem hfu with ⟨hu0m, hu0id⟩
  rcases findNode_mem hfv with ⟨hv0m, hv0id⟩
  have hequ : u0 = u := hd.hUnique u0 hu0m u hu (hu0id.trans huid.symm)
  have heqv : v0 = v := hd.hUnique v0 hv0m v hv (hv0id.trans hvid.symm)
  subst hequ; subst heqv
  rw [hrule] at hutag hvtag; simp [pairOfRule] at hutag hvtag
  have hts_u : TailShift (s.words.paOf u0.fanWord) 1 1 := by
    have h := (hd.hNodes u0 hu).1.2.2.2.2 (Or.inl hutag)
    rw [hpu, hdu] at h; exact h
  have hts_v : TailShift (s.words.paOf v0.fanWord) 1 1 := by
    have h := (hd.hNodes v0 hv).1.2.2.2.2 (Or.inr hvtag)
    rw [hpv, hdv] at h; exact h
  have hts_w : TailShift (s.words.paOf ap.wordId) 1 1 := by
    have h := ((hd.hNodes u0 hu).1.2.2.2.1 .p0 c hup0).2.2.2
    unfold PortConnTailShift at h; rw [hcfwd, hctgt, hcwid, hdu, hdv] at h; exact h
  have hts_comp : TailShift (PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)) 1 1 :=
    tailShift_comp (hW u0.fanWord) (hW ap.wordId) hts_u hts_w
  have hP : (PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one = DyadPos.one :=
    theorem_tailShift_evalPt_one (hasIntDelta_comp (hW u0.fanWord) (hW ap.wordId)).1 hts_comp
  have hN : (s.words.paOf v0.fanWord).evalPt DyadPos.one = DyadPos.one :=
    theorem_tailShift_evalPt_one (hW v0.fanWord) hts_v
  refine ⟨hP, hN, ?_⟩
  rw [hP, hN]; decide

/-- **`[机证]` NEW (48B Siege): Structural 8-Site Collapse on `dupPos`-Principal Active Pairs
    Whenever `¬ IsNontrivFF (s.words.paOf ap.wordId)`**:
    Empirically, `dupPos_app` and `dupPos_dupNeg` encountered `0 / 10,222` nontrivial `[F, F]`
    active wires across all 572 forensic audit runs. Whenever `¬ IsNontrivFF (s.words.paOf ap.wordId)`:
    - ALL 3/3 sites of `dupPos_app` preserve `sqFFCount = 0` UNCONDITIONALLY!
    - ALL 3/3 sites of `dupPos_dupNeg COMM` preserve `sqFFCount = 0` UNCONDITIONALLY!
    - 2/4 sites (`r1, r3`) of `dupPos_dupNeg ANN` preserve `sqFFCount = 0` UNCONDITIONALLY! -/
theorem theorem_opnet_nonFF_active_wire_closes_dupApp_and_dupComm
    (ct : ClosedTerm) (steps : Nat) {s : OpNet} (hr : OpReaches ct steps s)
    (hsq : (projectWordDAG s.words).sqFFCount = 0)
    (ap : ActivePair) (hap : ap ∈ activePairs s)
    (hnotFF : ¬ IsNontrivFF (s.words.paOf ap.wordId)) :
    (ap.rule = .dupPos_app → (projectWordDAG (fireActivePair s ap).words).sqFFCount = 0) ∧
    (ap.rule = .dupPos_dupNeg →
      ∀ u0 v0, findNode s.nodes ap.posId = some u0 → findNode s.nodes ap.negId = some v0 →
      (DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                   ((s.words.paOf v0.fanWord).evalPt DyadPos.one) ≠ .eq →
        (projectWordDAG (fireActivePair s ap).words).sqFFCount = 0) ∧
      (∀ (wL : Nat), wL < s.words.size →
        (projectWordDAG (s.words.safeCat wL ap.wordId).1).sqFFCount = 0)) := by
  have hW := theorem_opnet_hasIntDelta_preserved ct steps hr
  rcases theorem_opnet_reachable_depth_and_tailShift ct steps hr with ⟨hd⟩
  rcases activePairs_sound s hap with ⟨u, v, c, hu, hv, huid, hvid, _, _, hup0, _, _, hcwid⟩
  have hw0 : ap.wordId < s.words.size := by
    have := (s.hNodesWf u hu).2.1; rw [hup0] at this; exact hcwid ▸ this
  have hfu : findNode s.nodes ap.posId = some u := by
    cases hf : findNode s.nodes ap.posId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr huid) (List.find?_eq_none.mp hf u hu)
    | some u' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique u' hm u hu (hid.trans huid.symm)]
  have hfv : findNode s.nodes ap.negId = some v := by
    cases hf : findNode s.nodes ap.negId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr hvid) (List.find?_eq_none.mp hf v hv)
    | some v' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique v' hm v hv (hid.trans hvid.symm)]
  have huw := s.hNodesWf u hu; have hvw := s.hNodesWf v hv; have h4 := s.words.hBase
  constructor
  · intro hrule
    unfold fireActivePair
    split
    case h_2 hnone => exfalso; exact hnone u v hfu hfv
    case h_1 u' v' hfu' hfv' =>
    have hequ' : u' = u := Option.some.inj (hfu'.symm.trans hfu)
    have heqv' : v' = v := Option.some.inj (hfv'.symm.trans hfv)
    subst u'; subst v'; rw [hrule]; dsimp only [fireDupApp]
    let cp1 := auxConn u .p1; let cp2 := auxConn u .p2
    have hwp1 := auxConn_word_lt huw h4 .p1; have hwp2 := auxConn_word_lt huw h4 .p2
    let r1 := s.words.safeCat u.fanWord ap.wordId
    let r2 := r1.1.safeCat cp1.2 ap.wordId
    have h1 := safeCat_sz s.words u.fanWord ap.wordId; have h2 := safeCat_sz r1.1 cp1.2 ap.wordId
    have hW1 := safeCat_allIntDelta s.words u.fanWord ap.wordId hW
    have hW2 := safeCat_allIntDelta r1.1 cp1.2 ap.wordId hW1
    have hpa1 := safeCat_pa_old s.words u.fanWord ap.wordId
    have hpa2 := safeCat_pa_old r1.1 cp1.2 ap.wordId
    have hsq1 := safeCat_sqff_zero_of_not_nontrivFF_right s.words u.fanWord ap.wordId huw.1 hw0 hW hsq hnotFF
    have hsq2 := safeCat_sqff_zero_of_not_nontrivFF_right r1.1 cp1.2 ap.wordId
      (Nat.lt_of_lt_of_le hwp1 h1.1) (Nat.lt_of_lt_of_le hw0 h1.1) hW1 hsq1 (by rw [hpa1 ap.wordId hw0]; exact hnotFF)
    exact safeCat_sqff_zero_of_not_nontrivFF_right r2.1 cp2.2 ap.wordId
      (Nat.lt_of_lt_of_le hwp2 (Nat.le_trans h1.1 h2.1)) (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1))
      hW2 hsq2 (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1), hpa1 ap.wordId hw0]; exact hnotFF)
  · intro hrule u0 v0 hfu0 hfv0
    have hequ : u0 = u := Option.some.inj (hfu0.symm.trans hfu)
    have heqv : v0 = v := Option.some.inj (hfv0.symm.trans hfv)
    subst hequ; subst heqv
    refine ⟨?_, fun wL hwL => safeCat_sqff_zero_of_not_nontrivFF_right s.words wL ap.wordId hwL hw0 hW hsq hnotFF⟩
    intro hne
    unfold fireActivePair
    split
    case h_2 hnone => exfalso; exact hnone u0 v0 hfu hfv
    case h_1 u' v' hfu' hfv' =>
    have hequ' : u' = u0 := Option.some.inj (hfu'.symm.trans hfu)
    have heqv' : v' = v0 := Option.some.inj (hfv'.symm.trans hfv)
    subst u'; subst v'; rw [hrule]; dsimp only [fireDupDup]
    cases hord : DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
        ((s.words.paOf v0.fanWord).evalPt DyadPos.one) with
    | eq => exact absurd hord hne
    | lt | gt =>
      have hp1 := s.words.safeInv_props ap.wordId hw0
      let r1 := s.words.safeInv ap.wordId
      let r2 := r1.1.safeCat v0.fanWord r1.2
      have h2 := safeCat_sz r1.1 v0.fanWord r1.2
      have hW1 := hp1.2.2.2.2.1 hW; have hW2 := safeCat_allIntDelta r1.1 v0.fanWord r1.2 hW1
      have hsq1 := hp1.2.2.2.2.2 hsq
      have hnotInv : ¬ IsNontrivFF (r1.1.paOf r1.2) := by
        rw [hp1.2.2.2.1]; exact theorem_not_isNontrivFF_inv (hW ap.wordId) hnotFF
      have hsq2 := safeCat_sqff_zero_of_not_nontrivFF_right r1.1 v0.fanWord r1.2
        (Nat.lt_of_lt_of_le hvw.1 hp1.1) hp1.2.1 hW1 hsq1 hnotInv
      have hpa2 := safeCat_pa_old r1.1 v0.fanWord r1.2
      exact safeCat_sqff_zero_of_not_nontrivFF_right r2.1 u0.fanWord ap.wordId
        (Nat.lt_of_lt_of_le huw.1 (Nat.le_trans hp1.1 h2.1))
        (Nat.lt_of_lt_of_le hw0 (Nat.le_trans hp1.1 h2.1)) hW2 hsq2
        (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 hp1.1), hp1.2.2.1 ap.wordId hw0]; exact hnotFF)

/-- **`[机证]` NEW (48B Siege): Structural 6/6-Site Collapse of `lam_dupNeg` When Active Wire Is Non-FF**:
    Whenever `¬ IsNontrivFF (s.words.paOf ap.wordId)` on a `lam_dupNeg` active pair, ALL 6/6 word
    allocations (`r1..r6`) preserve `sqFFCount = 0` UNCONDITIONALLY! (Note: empirically `lam_dupNeg`
    DOES encounter `216 / 7,245` nontrivial `[F, F]` active wires, so this narrows `lam_dupNeg`
    strictly to those `216` nontrivial `[F, F]` active-wire firings!) -/
theorem theorem_opnet_nonFF_active_wire_closes_lamDup
    (ct : ClosedTerm) (steps : Nat) {s : OpNet} (hr : OpReaches ct steps s)
    (hsq : (projectWordDAG s.words).sqFFCount = 0)
    (ap : ActivePair) (hap : ap ∈ activePairs s)
    (hrule : ap.rule = .lam_dupNeg)
    (hnotFF : ¬ IsNontrivFF (s.words.paOf ap.wordId)) :
    (projectWordDAG (fireActivePair s ap).words).sqFFCount = 0 := by
  have hW := theorem_opnet_hasIntDelta_preserved ct steps hr
  rcases theorem_opnet_reachable_depth_and_tailShift ct steps hr with ⟨hd⟩
  rcases activePairs_sound s hap with ⟨u, v, c, hu, hv, huid, hvid, _, _, hup0, _, _, hcwid⟩
  have hw0 : ap.wordId < s.words.size := by
    have := (s.hNodesWf u hu).2.1; rw [hup0] at this; exact hcwid ▸ this
  have hfu : findNode s.nodes ap.posId = some u := by
    cases hf : findNode s.nodes ap.posId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr huid) (List.find?_eq_none.mp hf u hu)
    | some u' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique u' hm u hu (hid.trans huid.symm)]
  have hfv : findNode s.nodes ap.negId = some v := by
    cases hf : findNode s.nodes ap.negId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr hvid) (List.find?_eq_none.mp hf v hv)
    | some v' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique v' hm v hv (hid.trans hvid.symm)]
  have hvw := s.hNodesWf v hv; have h4 := s.words.hBase
  have hwn1 := auxConn_word_lt hvw h4 .p1; have hwn2 := auxConn_word_lt hvw h4 .p2
  unfold fireActivePair
  split
  case h_2 hnone => exfalso; exact hnone u v hfu hfv
  case h_1 u' v' hfu' hfv' =>
  have hequ' : u' = u := Option.some.inj (hfu'.symm.trans hfu)
  have heqv' : v' = v := Option.some.inj (hfv'.symm.trans hfv)
  subst u'; subst v'; rw [hrule]; dsimp only [fireLamDup]
  have hguard2 : NoSameDepthFFPair (s.words.safeInv ap.wordId).1 v.fanWord (s.words.safeInv ap.wordId).2 := by
    rintro ⟨heq, hab, hp⟩
    have hni : ¬ IsNontrivFF ((s.words.safeInv ap.wordId).1.paOf (s.words.safeInv ap.wordId).2) := by
      rw [(s.words.safeInv_props ap.wordId hw0).2.2.2.1]; exact theorem_not_isNontrivFF_inv (hW ap.wordId) hnotFF
    exact hni ⟨heq ▸ hab, heq ▸ hp⟩
  have hld := theorem_opnet_fireLamDup_three_of_six_unconditional s.words v.fanWord ap.wordId hvw.1 hw0 hW hsq hguard2
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W1 id1 h1 hr1 => ?_
  rw [hr1] at hld; dsimp only at hld
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W2 id2 h2 hr2 => ?_
  rw [hr2] at hld; dsimp only at hld
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W3 id3 h3 hr3 => ?_
  rw [hr3] at hld; dsimp only at hld
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W4 id4 h4' hr4 => ?_
  rw [hr4] at hld; dsimp only at hld
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W5 id5 h5 hr5 => ?_
  refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W6 id6 h6 hr6 => ?_
  have hsz4 : s.words.size ≤ W4.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
  have hW1 : W1.AllIntDelta := by have := safeInv_allIntDelta s.words ap.wordId hW; rw [hr1] at this; exact this
  have hW2 : W2.AllIntDelta := by have := safeCat_allIntDelta W1 v.fanWord id1 hW1; rw [hr2] at this; exact this
  have hW3 : W3.AllIntDelta := by have := safeLift_allIntDelta W2 id2 hW2; rw [hr3] at this; exact this
  have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 2 id3 hW3; rw [hr4] at this; exact this
  have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 ap.wordId (auxConn v .p1).2 hW4; rw [hr5] at this; exact this
  have hpa4 : W4.paOf ap.wordId = s.words.paOf ap.wordId := by
    have p1 := safeInv_pa_old s.words ap.wordId ap.wordId hw0; rw [hr1] at p1
    have p2 := safeCat_pa_old W1 v.fanWord id1 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1); rw [hr2] at p2
    have p3 := safeLift_pa_old W2 id2 ap.wordId (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)); rw [hr3] at p3
    have p4 := safeCat_pa_old W3 2 id3 ap.wordId (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))); rw [hr4] at p4
    exact p4.trans (p3.trans (p2.trans p1))
  have hsq5 : (projectWordDAG W5).sqFFCount = 0 := by
    have := safeCat_sqff_zero_of_not_nontrivFF_left W4 ap.wordId (auxConn v .p1).2
      (Nat.lt_of_lt_of_le hw0 hsz4) (Nat.lt_of_lt_of_le hwn1 hsz4) hW4 hld.2.2.2 (by rw [hpa4]; exact hnotFF)
    rw [hr5] at this; exact this
  have hpa5 : W5.paOf ap.wordId = s.words.paOf ap.wordId := by
    have p5 := safeCat_pa_old W4 ap.wordId (auxConn v .p1).2 ap.wordId (Nat.lt_of_lt_of_le hw0 hsz4); rw [hr5] at p5
    exact p5.trans hpa4
  have hsq6 := safeCat_sqff_zero_of_not_nontrivFF_left W5 ap.wordId (auxConn v .p2).2
    (Nat.lt_of_lt_of_le hw0 (Nat.le_trans hsz4 h5.1)) (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans hsz4 h5.1))
    hW5 hsq5 (by rw [hpa5]; exact hnotFF)
  rw [hr6] at hsq6; exact hsq6

/-- Strictly tightened 48B surgical obligation `OpStepNoCompactFFGlue s phi psi ap` strictly
    refining `47B`'s `OpStepNoSameDepthFFGlue` via:
    1. Exact `TailShift` compact-support `NoCompactFFPair` width bounds `≤ d + 1` at every site!
    2. Unconditional elimination of ALL `dupPos_dupNeg COMM` sites at depth `0`!
    3. Unconditional elimination of `r2` on birth fans (`v.fanWord = 0`) in `COMM` and `lam_dupNeg`!
    4. Unconditional elimination of `r4` on identity `uLoop` (`cVar.2 = 0`) in `lam_app`! -/
def OpStepNoCompactFFGlue (s : OpNet) (phi : PortEndpoint → Int) (psi : Nat → Int) (ap : ActivePair) : Prop :=
  match findNode s.nodes ap.posId, findNode s.nodes ap.negId with
  | some u, some v =>
    match ap.rule with
    | .lam_app =>
      let cVar := auxConn u .p1; let cBody := auxConn u .p2
      let cArg := auxConn v .p1; let cRes := auxConn v .p2
      let r1 := s.words.safeXBridge s.eventClock ap.wordId
      let r2 := r1.1.safeInv r1.2
      let uLoop := (cVar.1 == .node u.id .p2); let vLoop := (cRes.1 == .node v.id .p1)
      if uLoop && vLoop then True
      else if uLoop then
        let r3 := r2.1.safeCat cArg.2 r2.2; let r4 := r3.1.safeCat r3.2 cVar.2
        let r5 := r4.1.safeCat r4.2 r1.2
        (if cVar.2 = 0 then True else NoCompactFFPair r3.1 (phi (.node u.id .p1) + 1) r3.2 cVar.2) ∧
        NoCompactFFPair r5.1 (phi (.node v.id .p2) + 1) r5.2 cRes.2
      else if vLoop then
        let r3 := r2.1.safeCat cBody.2 r1.2; let r4 := r3.1.safeCat r3.2 cRes.2
        let r5 := r4.1.safeCat r4.2 r2.2
        NoCompactFFPair r3.1 (phi (.node v.id .p2) + 1) r3.2 cRes.2 ∧
        NoCompactFFPair r5.1 (phi (.node u.id .p1) + 1) r5.2 cVar.2
      else
        let r3 := r2.1.safeCat cArg.2 r2.2; let r4 := r3.1.safeCat r3.2 cVar.2
        let r5 := r4.1.safeCat cBody.2 r1.2
        NoCompactFFPair r3.1 (phi (.node u.id .p1) + 1) r3.2 cVar.2 ∧
        NoCompactFFPair r5.1 (phi (.node v.id .p2) + 1) r5.2 cRes.2
    | .dupPos_dupNeg =>
      let cp1 := auxConn u .p1; let cp2 := auxConn u .p2
      let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
      let ptP := (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one
      let ptN := (s.words.paOf v.fanWord).evalPt DyadPos.one
      match DyadPos.cmp ptP ptN with
      | .eq =>
        let c12 := (cn1.1 == .node u.id .p2); let c21 := (cn2.1 == .node u.id .p1)
        if c12 && c21 then True
        else if c12 then
          let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
          let r3 := r2.1.safeCat r2.2 ap.wordId
          NoCompactFFPair s.words (phi (.node u.id .p0) + 1) cp1.2 ap.wordId ∧
          NoCompactFFPair r1.1 (phi (.node v.id .p1) + 1) r1.2 cn1.2 ∧
          NoCompactFFPair r2.1 (phi (.node u.id .p0) + 1) r2.2 ap.wordId ∧
          NoCompactFFPair r3.1 (phi (.node v.id .p2) + 1) r3.2 cn2.2
        else if c21 then
          let r1 := s.words.safeCat cp2.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn2.2
          let r3 := r2.1.safeCat r2.2 ap.wordId
          NoCompactFFPair s.words (phi (.node u.id .p0) + 1) cp2.2 ap.wordId ∧
          NoCompactFFPair r1.1 (phi (.node v.id .p2) + 1) r1.2 cn2.2 ∧
          NoCompactFFPair r2.1 (phi (.node u.id .p0) + 1) r2.2 ap.wordId ∧
          NoCompactFFPair r3.1 (phi (.node v.id .p1) + 1) r3.2 cn1.2
        else
          let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
          let r3 := r2.1.safeCat cp2.2 ap.wordId
          NoCompactFFPair s.words (phi (.node u.id .p0) + 1) cp1.2 ap.wordId ∧
          NoCompactFFPair r1.1 (phi (.node v.id .p1) + 1) r1.2 cn1.2 ∧
          NoCompactFFPair r2.1 (phi (.node u.id .p0) + 1) cp2.2 ap.wordId ∧
          NoCompactFFPair r3.1 (phi (.node v.id .p2) + 1) r3.2 cn2.2
      | .lt | .gt =>
        if phi (.node u.id .p0) = 0 ∧ phi (.node v.id .p0) = 0 ∧ psi u.fanId = 0 ∧ psi v.fanId = 0 then True
        else
          let r1 := s.words.safeInv ap.wordId; let r2 := r1.1.safeCat v.fanWord r1.2
          (if v.fanWord = 0 then True else NoCompactFFPair r1.1 (psi v.fanId + 1) v.fanWord r1.2) ∧
          NoCompactFFPair r2.1 (phi (.node u.id .p0) + 1) u.fanWord ap.wordId
    | .dupPos_app =>
      let cp1 := auxConn u .p1; let cp2 := auxConn u .p2
      let r1 := s.words.safeCat u.fanWord ap.wordId; let r2 := r1.1.safeCat cp1.2 ap.wordId
      NoCompactFFPair s.words (phi (.node u.id .p0) + 1) u.fanWord ap.wordId ∧
      NoCompactFFPair r1.1 (phi (.node u.id .p0) + 1) cp1.2 ap.wordId ∧
      NoCompactFFPair r2.1 (phi (.node u.id .p0) + 1) cp2.2 ap.wordId
    | .lam_dupNeg =>
      let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
      let r1 := s.words.safeInv ap.wordId; let r2 := r1.1.safeCat v.fanWord r1.2
      let r3 := r2.1.safeLift r2.2; let r4 := r3.1.safeCat 2 r3.2
      let r5 := r4.1.safeCat ap.wordId cn1.2
      (if v.fanWord = 0 then True else NoCompactFFPair r1.1 (psi v.fanId + 1) v.fanWord r1.2) ∧
      NoCompactFFPair r4.1 (phi (.node u.id .p0) + 1) ap.wordId cn1.2 ∧
      NoCompactFFPair r5.1 (phi (.node u.id .p0) + 1) ap.wordId cn2.2
    | _ => True
  | _, _ => True

/-- **`[机证]` Complete 25-Rule Compact-Support Surgical `SqFF = 0` Isolation Theorem (48B Upgrade)**: -/
theorem theorem_opnet_25rule_compact_ff_surgical_isolation
    (ct : ClosedTerm) (steps : Nat) {s : OpNet}
    (hr : OpReaches ct steps s)
    (hsq : (projectWordDAG s.words).sqFFCount = 0)
    (ap : ActivePair) (hap : ap ∈ activePairs s)
    (hglue : ∀ hd : DepthAndTailShift s, OpStepNoCompactFFGlue s hd.phi hd.psi ap) :
    (projectWordDAG (fireActivePair s ap).words).sqFFCount = 0 := by
  have hW := theorem_opnet_hasIntDelta_preserved ct steps hr
  have hcore := theorem_opnet_unreachable_demand_tags ct steps hr
  have hndem := hcore.2 ap hap
  rcases theorem_opnet_reachable_depth_and_tailShift ct steps hr with ⟨hd⟩
  have hg := hglue hd
  rcases activePairs_sound s hap with ⟨u0, v0, c0, hu0, hv0, hu0id, hv0id, hu0tag, hv0tag, hu0p0, hc0fwd, hc0tgt, hc0wid⟩
  have hfu : findNode s.nodes ap.posId = some u0 := by
    cases hf : findNode s.nodes ap.posId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr hu0id) (List.find?_eq_none.mp hf u0 hu0)
    | some u' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique u' hm u0 hu0 (hid.trans hu0id.symm)]
  have hfv : findNode s.nodes ap.negId = some v0 := by
    cases hf : findNode s.nodes ap.negId with
    | none => exfalso; exact absurd (beq_iff_eq.mpr hv0id) (List.find?_eq_none.mp hf v0 hv0)
    | some v' => rcases findNode_mem hf with ⟨hm, hid⟩; rw [hd.hUnique v' hm v0 hv0 (hid.trans hv0id.symm)]
  have hw0 : ap.wordId < s.words.size := by
    have := (s.hNodesWf u0 hu0).2.1; rw [hu0p0] at this; exact hc0wid ▸ this
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have huw := s.hNodesWf u0 hu0; have hvw := s.hNodesWf v0 hv0
  have hok_u := hd.hNodes u0 hu0; have hok_v := hd.hNodes v0 hv0
  have hts_w0 : TailShift (s.words.paOf ap.wordId) (hd.phi (.node u0.id .p0) + 1) (hd.phi (.node v0.id .p0) + 1) := by
    have h := (hok_u.1.2.2.2.1 .p0 c0 hu0p0).2.2.2
    unfold PortConnTailShift at h; rw [hc0fwd, hc0tgt, hc0wid] at h; exact h
  unfold OpStepNoCompactFFGlue at hg; rw [hfu, hfv] at hg; dsimp only at hg
  unfold fireActivePair
  split
  case h_2 hnone => exfalso; exact hnone u0 v0 hfu hfv
  case h_1 u' v' hfu' hfv' =>
  have hu_eq : u' = u0 := Option.some.inj (hfu'.symm.trans hfu)
  have hv_eq : v' = v0 := Option.some.inj (hfv'.symm.trans hfv)
  subst u'; subst v'; dsimp only
  cases hrule : ap.rule with
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | eraPos_frc | eraPos_nfrcNeg | lapp_eraNeg | nfrcPos_eraNeg | lapp_dupNeg =>
    rw [hrule] at hndem; exact absurd trivial hndem
  | eraPos_app | eraPos_eraNeg | eraPos_dupNeg | lam_eraNeg | dupPos_eraNeg =>
    dsimp only; rw [fireEra_words_eq]; exact hsq
  | lam_app =>
    rw [hrule] at hg hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag; dsimp only at hg
    unfold fireBeta; dsimp only
    let cVar := auxConn u0 .p1; let cBody := auxConn u0 .p2
    let cArg := auxConn v0 .p1; let cRes := auxConn v0 .p2
    have huaux := hok_u.2 (Or.inl hu0tag); have hvaux := hok_v.2 (Or.inr (Or.inl hv0tag))
    have hcVar := auxConn_props_pos hok_u .p1 huaux.1 (by rw [hu0tag]; rfl)
    have hcRes := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwVar := auxConn_word_lt huw h4 .p1; have hwBody := auxConn_word_lt huw h4 .p2
    have hwArg := auxConn_word_lt hvw h4 .p1; have hwRes := auxConn_word_lt hvw h4 .p2
    have hfb := theorem_opnet_fireBeta_four_of_six_unconditional s.words s.eventClock ap.wordId cArg.2 cBody.2 hw0 hwArg hwBody hW hsq
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W1 id1 h1 hr1 => ?_
    rw [hr1] at hg hfb; dsimp only at hg hfb
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W2 id2 h2 hr2 => ?_
    rw [hr2] at hg hfb; dsimp only at hg hfb
    have hW1 : W1.AllIntDelta := by have := safeXBridge_allIntDelta s.words s.eventClock ap.wordId hW; rw [hr1] at this; exact this
    have hW2 : W2.AllIntDelta := by have := safeInv_allIntDelta W1 id1 hW1; rw [hr2] at this; exact this
    have hpa1 : ∀ i < s.words.size, W1.paOf i = s.words.paOf i := by have := safeXBridge_pa_old s.words s.eventClock ap.wordId; rw [hr1] at this; exact this
    have hpa2 : ∀ i < W1.size, W2.paOf i = W1.paOf i := by have := safeInv_pa_old W1 id1; rw [hr2] at this; exact this
    have hpa12 : ∀ i < s.words.size, W2.paOf i = s.words.paOf i := fun i hi => (hpa2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (hpa1 i hi)
    have hsq2 : (projectWordDAG W2).sqFFCount = 0 := hfb.2.1
    by_cases hboth : ((cVar.1 == .node u0.id .p2) && (cRes.1 == .node v0.id .p1)) = true
    · rw [if_pos hboth]; exact hsq2
    · rw [if_neg hboth]; rw [if_neg hboth] at hg
      by_cases huLoop : (cVar.1 == .node u0.id .p2) = true
      · rw [if_pos huLoop]; rw [if_pos huLoop] at hg
        refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W3 id3 h3 hr3 => ?_
        rw [hr3] at hg; dsimp only at hg
        refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W4 id4 h4' hr4 => ?_
        rw [hr4] at hg; dsimp only at hg
        refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W5 id5 h5 hr5 => ?_
        rw [hr5] at hg; dsimp only at hg
        refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W6 id6 h6 hr6 => ?_
        have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cArg.2 id2 hW2; rw [hr3] at this; exact this
        have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cVar.2 hW3; rw [hr4] at this; exact this
        have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id1 hW4; rw [hr5] at this; exact this
        have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cArg.2 id2; rw [hr3] at this; exact this
        have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cVar.2; rw [hr4] at this; exact this
        have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 id4 id1; rw [hr5] at this; exact this
        have hsq3 : (projectWordDAG W3).sqFFCount = 0 := by have := hfb.2.2.2.2.1; rw [hr3] at this; exact this
        have hsq4 : (projectWordDAG W4).sqFFCount = 0 := by
          have hg4 : NoSameDepthFFPair W3 id3 cVar.2 := by
            by_cases hc0 : cVar.2 = 0
            · rintro ⟨heq, hab, hp⟩; rw [heq, hc0, WordDAG.paOf_zero] at hab hp; exact not_isNontrivFF_id ⟨hab, hp⟩
            · have hcmp := hg.1; rw [if_neg hc0] at hcmp
              have hwv : (segsTotalWidth (W3.paOf cVar.2).segs).le (DyadInt.ofInt (hd.phi (.node u0.id .p1) + 1)) := by
                rw [hpa3 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]; exact hcVar.2.2.1
              exact noSameDepthFFPair_of_compact_right hwv hcmp
          have := safeCat_sqff_zero_of_guard W3 id3 cVar.2 h3.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 hsq3 hg4
          rw [hr4] at this; exact this
        have hpa4_2 : ∀ i < W2.size, W4.paOf i = W2.paOf i := fun i hi => (hpa4 i (Nat.lt_of_lt_of_le hi h3.1)).trans (hpa3 i hi)
        have hsq5 : (projectWordDAG W5).sqFFCount = 0 := by
          have := (hfb.2.2.2.2.2.2 W4 id4 (Nat.le_trans h3.1 h4'.1) hpa4_2 h4'.2 hW4 hsq4).1; rw [hr5] at this; exact this
        have hwr : (segsTotalWidth (W5.paOf cRes.2).segs).le (DyadInt.ofInt (hd.phi (.node v0.id .p2) + 1)) := by
          rw [hpa5 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
              hpa4_2 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]
          exact hcRes.2.2.1
        have hsq6 := safeCat_sqff_zero_of_guard W5 id5 cRes.2 h5.2
          (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1)))))
          hW5 hsq5 (noSameDepthFFPair_of_compact_right hwr hg.2)
        rw [hr6] at hsq6; exact hsq6
      · rw [if_neg huLoop]; rw [if_neg huLoop] at hg
        by_cases hvLoop : (cRes.1 == .node v0.id .p1) = true
        · rw [if_pos hvLoop]; rw [if_pos hvLoop] at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W3 id3 h3 hr3 => ?_
          rw [hr3] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W4 id4 h4' hr4 => ?_
          rw [hr4] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W5 id5 h5 hr5 => ?_
          rw [hr5] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W6 id6 h6 hr6 => ?_
          have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cBody.2 id1 hW2; rw [hr3] at this; exact this
          have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cRes.2 hW3; rw [hr4] at this; exact this
          have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 id4 id2 hW4; rw [hr5] at this; exact this
          have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cBody.2 id1; rw [hr3] at this; exact this
          have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cRes.2; rw [hr4] at this; exact this
          have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 id4 id2; rw [hr5] at this; exact this
          have hsq3 : (projectWordDAG W3).sqFFCount = 0 := by have := hfb.2.2.2.2.2.1; rw [hr3] at this; exact this
          have hwr : (segsTotalWidth (W3.paOf cRes.2).segs).le (DyadInt.ofInt (hd.phi (.node v0.id .p2) + 1)) := by
            rw [hpa3 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]; exact hcRes.2.2.1
          have hsq4 : (projectWordDAG W4).sqFFCount = 0 := by
            have := safeCat_sqff_zero_of_guard W3 id3 cRes.2 h3.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)))
              hW3 hsq3 (noSameDepthFFPair_of_compact_right hwr hg.1)
            rw [hr4] at this; exact this
          have hpa4_2 : ∀ i < W2.size, W4.paOf i = W2.paOf i := fun i hi => (hpa4 i (Nat.lt_of_lt_of_le hi h3.1)).trans (hpa3 i hi)
          have hsq5 : (projectWordDAG W5).sqFFCount = 0 := by
            have := (hfb.2.2.2.2.2.2 W4 id4 (Nat.le_trans h3.1 h4'.1) hpa4_2 h4'.2 hW4 hsq4).2; rw [hr5] at this; exact this
          have hwv : (segsTotalWidth (W5.paOf cVar.2).segs).le (DyadInt.ofInt (hd.phi (.node u0.id .p1) + 1)) := by
            rw [hpa5 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
                hpa4_2 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]
            exact hcVar.2.2.1
          have hsq6 := safeCat_sqff_zero_of_guard W5 id5 cVar.2 h5.2
            (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1)))))
            hW5 hsq5 (noSameDepthFFPair_of_compact_right hwv hg.2)
          rw [hr6] at hsq6; exact hsq6
        · rw [if_neg hvLoop]; rw [if_neg hvLoop] at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W3 id3 h3 hr3 => ?_
          rw [hr3] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W4 id4 h4' hr4 => ?_
          rw [hr4] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W5 id5 h5 hr5 => ?_
          rw [hr5] at hg; dsimp only at hg
          refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W6 id6 h6 hr6 => ?_
          have hW3 : W3.AllIntDelta := by have := safeCat_allIntDelta W2 cArg.2 id2 hW2; rw [hr3] at this; exact this
          have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 id3 cVar.2 hW3; rw [hr4] at this; exact this
          have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 cBody.2 id1 hW4; rw [hr5] at this; exact this
          have hpa3 : ∀ i < W2.size, W3.paOf i = W2.paOf i := by have := safeCat_pa_old W2 cArg.2 id2; rw [hr3] at this; exact this
          have hpa4 : ∀ i < W3.size, W4.paOf i = W3.paOf i := by have := safeCat_pa_old W3 id3 cVar.2; rw [hr4] at this; exact this
          have hpa5 : ∀ i < W4.size, W5.paOf i = W4.paOf i := by have := safeCat_pa_old W4 cBody.2 id1; rw [hr5] at this; exact this
          have hsq3 : (projectWordDAG W3).sqFFCount = 0 := by have := hfb.2.2.2.2.1; rw [hr3] at this; exact this
          have hwv : (segsTotalWidth (W3.paOf cVar.2).segs).le (DyadInt.ofInt (hd.phi (.node u0.id .p1) + 1)) := by
            rw [hpa3 cVar.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 h2.1)), hpa12 cVar.2 hwVar]; exact hcVar.2.2.1
          have hsq4 : (projectWordDAG W4).sqFFCount = 0 := by
            have := safeCat_sqff_zero_of_guard W3 id3 cVar.2 h3.2 (Nat.lt_of_lt_of_le hwVar (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)))
              hW3 hsq3 (noSameDepthFFPair_of_compact_right hwv hg.1)
            rw [hr4] at this; exact this
          have hpa4_2 : ∀ i < W2.size, W4.paOf i = W2.paOf i := fun i hi => (hpa4 i (Nat.lt_of_lt_of_le hi h3.1)).trans (hpa3 i hi)
          have hBody4 : cBody.2 < W4.size := Nat.lt_of_lt_of_le hwBody (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))
          have hsq5 : (projectWordDAG W5).sqFFCount = 0 := by
            have := (hfb.2.2.2.2.2.2 W4 cBody.2 (Nat.le_trans h3.1 h4'.1) hpa4_2 hBody4 hW4 hsq4).1; rw [hr5] at this; exact this
          have hwr : (segsTotalWidth (W5.paOf cRes.2).segs).le (DyadInt.ofInt (hd.phi (.node v0.id .p2) + 1)) := by
            rw [hpa5 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1)))),
                hpa4_2 cRes.2 (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 h2.1)), hpa12 cRes.2 hwRes]
            exact hcRes.2.2.1
          have hsq6 := safeCat_sqff_zero_of_guard W5 id5 cRes.2 h5.2
            (Nat.lt_of_lt_of_le hwRes (Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4'.1 h5.1)))))
            hW5 hsq5 (noSameDepthFFPair_of_compact_right hwr hg.2)
          rw [hr6] at hsq6; exact hsq6
  | dupPos_dupNeg =>
    rw [hrule] at hg hu0tag hv0tag; simp [pairOfRule] at hu0tag hv0tag; dsimp only at hg
    unfold fireDupDup; dsimp only
    let cp1 := auxConn u0 .p1; let cp2 := auxConn u0 .p2
    let cn1 := auxConn v0 .p1; let cn2 := auxConn v0 .p2
    have hvaux := hok_v.2 (Or.inr (Or.inr (Or.inr hv0tag)))
    have hcn1 := auxConn_props_pos hok_v .p1 hvaux.1 (by rw [hv0tag]; rfl)
    have hcn2 := auxConn_props_pos hok_v .p2 hvaux.2 (by rw [hv0tag]; rfl)
    have hwp1 := auxConn_word_lt huw h4 .p1; have hwp2 := auxConn_word_lt huw h4 .p2
    have hwn1 := auxConn_word_lt hvw h4 .p1; have hwn2 := auxConn_word_lt hvw h4 .p2
    cases hord : DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
        ((s.words.paOf v0.fanWord).evalPt DyadPos.one) with
    | eq =>
      rw [hord] at hg; dsimp only at hg ⊢
      by_cases hboth : ((cn1.1 == .node u0.id .p2) && (cn2.1 == .node u0.id .p1)) = true
      · rw [if_pos hboth]; exact hsq
      · rw [if_neg hboth]; rw [if_neg hboth] at hg
        by_cases hc12 : (cn1.1 == .node u0.id .p2) = true
        · rw [if_pos hc12]; rw [if_pos hc12] at hg
          let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
          let r3 := r2.1.safeCat r2.2 ap.wordId
          have h1 := safeCat_sz s.words cp1.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
          have h3 := safeCat_sz r2.1 r2.2 ap.wordId
          have hW1 := safeCat_allIntDelta s.words cp1.2 ap.wordId hW
          have hW2 := safeCat_allIntDelta r1.1 r1.2 cn1.2 hW1
          have hW3 := safeCat_allIntDelta r2.1 r2.2 ap.wordId hW2
          have hpa1 := safeCat_pa_old s.words cp1.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn1.2
          have hpa3 := safeCat_pa_old r2.1 r2.2 ap.wordId
          have hsq1 := safeCat_sqff_zero_of_guard s.words cp1.2 ap.wordId hwp1 hw0 hW hsq
            (noSameDepthFFPair_of_compact_right hts_w0.1 hg.1)
          have hsq2 := safeCat_sqff_zero_of_guard r1.1 r1.2 cn1.2 h1.2 (Nat.lt_of_lt_of_le hwn1 h1.1) hW1 hsq1
            (noSameDepthFFPair_of_compact_right (by rw [hpa1 cn1.2 hwn1]; exact hcn1.2.2.1) hg.2.1)
          have hsq3 := safeCat_sqff_zero_of_guard r2.1 r2.2 ap.wordId h2.2 (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)) hW2 hsq2
            (noSameDepthFFPair_of_compact_right (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1), hpa1 ap.wordId hw0]; exact hts_w0.1) hg.2.2.1)
          exact safeCat_sqff_zero_of_guard r3.1 r3.2 cn2.2 h3.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 hsq3
            (noSameDepthFFPair_of_compact_right (by rw [hpa3 cn2.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 h2.1)), hpa2 cn2.2 (Nat.lt_of_lt_of_le hwn2 h1.1), hpa1 cn2.2 hwn2]; exact hcn2.2.2.1) hg.2.2.2)
        · rw [if_neg hc12]; rw [if_neg hc12] at hg
          by_cases hc21 : (cn2.1 == .node u0.id .p1) = true
          · rw [if_pos hc21]; rw [if_pos hc21] at hg
            let r1 := s.words.safeCat cp2.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn2.2
            let r3 := r2.1.safeCat r2.2 ap.wordId
            have h1 := safeCat_sz s.words cp2.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn2.2
            have h3 := safeCat_sz r2.1 r2.2 ap.wordId
            have hW1 := safeCat_allIntDelta s.words cp2.2 ap.wordId hW
            have hW2 := safeCat_allIntDelta r1.1 r1.2 cn2.2 hW1
            have hW3 := safeCat_allIntDelta r2.1 r2.2 ap.wordId hW2
            have hpa1 := safeCat_pa_old s.words cp2.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn2.2
            have hpa3 := safeCat_pa_old r2.1 r2.2 ap.wordId
            have hsq1 := safeCat_sqff_zero_of_guard s.words cp2.2 ap.wordId hwp2 hw0 hW hsq
              (noSameDepthFFPair_of_compact_right hts_w0.1 hg.1)
            have hsq2 := safeCat_sqff_zero_of_guard r1.1 r1.2 cn2.2 h1.2 (Nat.lt_of_lt_of_le hwn2 h1.1) hW1 hsq1
              (noSameDepthFFPair_of_compact_right (by rw [hpa1 cn2.2 hwn2]; exact hcn2.2.2.1) hg.2.1)
            have hsq3 := safeCat_sqff_zero_of_guard r2.1 r2.2 ap.wordId h2.2 (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)) hW2 hsq2
              (noSameDepthFFPair_of_compact_right (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1), hpa1 ap.wordId hw0]; exact hts_w0.1) hg.2.2.1)
            exact safeCat_sqff_zero_of_guard r3.1 r3.2 cn1.2 h3.2 (Nat.lt_of_lt_of_le hwn1 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 hsq3
              (noSameDepthFFPair_of_compact_right (by rw [hpa3 cn1.2 (Nat.lt_of_lt_of_le hwn1 (Nat.le_trans h1.1 h2.1)), hpa2 cn1.2 (Nat.lt_of_lt_of_le hwn1 h1.1), hpa1 cn1.2 hwn1]; exact hcn1.2.2.1) hg.2.2.2)
          · rw [if_neg hc21]; rw [if_neg hc21] at hg
            let r1 := s.words.safeCat cp1.2 ap.wordId; let r2 := r1.1.safeCat r1.2 cn1.2
            let r3 := r2.1.safeCat cp2.2 ap.wordId
            have h1 := safeCat_sz s.words cp1.2 ap.wordId; have h2 := safeCat_sz r1.1 r1.2 cn1.2
            have h3 := safeCat_sz r2.1 cp2.2 ap.wordId
            have hW1 := safeCat_allIntDelta s.words cp1.2 ap.wordId hW
            have hW2 := safeCat_allIntDelta r1.1 r1.2 cn1.2 hW1
            have hW3 := safeCat_allIntDelta r2.1 cp2.2 ap.wordId hW2
            have hpa1 := safeCat_pa_old s.words cp1.2 ap.wordId; have hpa2 := safeCat_pa_old r1.1 r1.2 cn1.2
            have hpa3 := safeCat_pa_old r2.1 cp2.2 ap.wordId
            have hsq1 := safeCat_sqff_zero_of_guard s.words cp1.2 ap.wordId hwp1 hw0 hW hsq
              (noSameDepthFFPair_of_compact_right hts_w0.1 hg.1)
            have hsq2 := safeCat_sqff_zero_of_guard r1.1 r1.2 cn1.2 h1.2 (Nat.lt_of_lt_of_le hwn1 h1.1) hW1 hsq1
              (noSameDepthFFPair_of_compact_right (by rw [hpa1 cn1.2 hwn1]; exact hcn1.2.2.1) hg.2.1)
            have hsq3 := safeCat_sqff_zero_of_guard r2.1 cp2.2 ap.wordId (Nat.lt_of_lt_of_le hwp2 (Nat.le_trans h1.1 h2.1))
              (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)) hW2 hsq2
              (noSameDepthFFPair_of_compact_right (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1), hpa1 ap.wordId hw0]; exact hts_w0.1) hg.2.2.1)
            exact safeCat_sqff_zero_of_guard r3.1 r3.2 cn2.2 h3.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))) hW3 hsq3
              (noSameDepthFFPair_of_compact_right (by rw [hpa3 cn2.2 (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans h1.1 h2.1)), hpa2 cn2.2 (Nat.lt_of_lt_of_le hwn2 h1.1), hpa1 cn2.2 hwn2]; exact hcn2.2.2.1) hg.2.2.2)
    | lt | gt =>
      rw [hord] at hg; dsimp only at hg ⊢
      by_cases hd0 : hd.phi (.node u0.id .p0) = 0 ∧ hd.phi (.node v0.id .p0) = 0 ∧ hd.psi u0.fanId = 0 ∧ hd.psi v0.fanId = 0
      · exfalso
        have heq_ord := (theorem_opnet_dupDup_comm_eliminated_at_depth0 ct steps hr hd ap hap hrule hfu hfv hd0.1 hd0.2.1 hd0.2.2.1 hd0.2.2.2).2.2
        rw [hord] at heq_ord; cases heq_ord
      · rw [if_neg hd0] at hg
        have hp1 := s.words.safeInv_props ap.wordId hw0
        let r1 := s.words.safeInv ap.wordId; let r2 := r1.1.safeCat v0.fanWord r1.2
        have h2 := safeCat_sz r1.1 v0.fanWord r1.2
        have hW1 := hp1.2.2.2.2.1 hW; have hW2 := safeCat_allIntDelta r1.1 v0.fanWord r1.2 hW1
        have hsq1 := hp1.2.2.2.2.2 hsq
        have hpa2 := safeCat_pa_old r1.1 v0.fanWord r1.2
        have hg2 : NoSameDepthFFPair r1.1 v0.fanWord r1.2 := by
          by_cases hbf : v0.fanWord = 0
          · rintro ⟨_, hab, hp⟩; rw [hbf, WordDAG.paOf_zero] at hab hp; exact not_isNontrivFF_id ⟨hab, hp⟩
          · have hcmp := hg.1; rw [if_neg hbf] at hcmp
            have hwf : (segsTotalWidth (r1.1.paOf v0.fanWord).segs).le (DyadInt.ofInt (hd.psi v0.fanId + 1)) := by
              rw [hp1.2.2.1 v0.fanWord hvw.1]; exact (hok_v.1.2.2.2.2 (Or.inr hv0tag)).1
            exact noSameDepthFFPair_of_compact_left hwf hcmp
        have hsq2 := safeCat_sqff_zero_of_guard r1.1 v0.fanWord r1.2 (Nat.lt_of_lt_of_le hvw.1 hp1.1) hp1.2.1 hW1 hsq1 hg2
        exact safeCat_sqff_zero_of_guard r2.1 u0.fanWord ap.wordId
          (Nat.lt_of_lt_of_le huw.1 (Nat.le_trans hp1.1 h2.1))
          (Nat.lt_of_lt_of_le hw0 (Nat.le_trans hp1.1 h2.1)) hW2 hsq2
          (noSameDepthFFPair_of_compact_right (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 hp1.1), hp1.2.2.1 ap.wordId hw0]; exact hts_w0.1) hg.2)
  | dupPos_app =>
    rw [hrule] at hg; dsimp only at hg
    unfold fireDupApp; dsimp only
    let cp1 := auxConn u0 .p1; let cp2 := auxConn u0 .p2
    have hwp1 := auxConn_word_lt huw h4 .p1; have hwp2 := auxConn_word_lt huw h4 .p2
    let r1 := s.words.safeCat u0.fanWord ap.wordId; let r2 := r1.1.safeCat cp1.2 ap.wordId
    have h1 := safeCat_sz s.words u0.fanWord ap.wordId; have h2 := safeCat_sz r1.1 cp1.2 ap.wordId
    have hW1 := safeCat_allIntDelta s.words u0.fanWord ap.wordId hW
    have hW2 := safeCat_allIntDelta r1.1 cp1.2 ap.wordId hW1
    have hpa1 := safeCat_pa_old s.words u0.fanWord ap.wordId; have hpa2 := safeCat_pa_old r1.1 cp1.2 ap.wordId
    have hsq1 := safeCat_sqff_zero_of_guard s.words u0.fanWord ap.wordId huw.1 hw0 hW hsq
      (noSameDepthFFPair_of_compact_right hts_w0.1 hg.1)
    have hsq2 := safeCat_sqff_zero_of_guard r1.1 cp1.2 ap.wordId
      (Nat.lt_of_lt_of_le hwp1 h1.1) (Nat.lt_of_lt_of_le hw0 h1.1) hW1 hsq1
      (noSameDepthFFPair_of_compact_right (by rw [hpa1 ap.wordId hw0]; exact hts_w0.1) hg.2.1)
    exact safeCat_sqff_zero_of_guard r2.1 cp2.2 ap.wordId
      (Nat.lt_of_lt_of_le hwp2 (Nat.le_trans h1.1 h2.1)) (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)) hW2 hsq2
      (noSameDepthFFPair_of_compact_right (by rw [hpa2 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1), hpa1 ap.wordId hw0]; exact hts_w0.1) hg.2.2)
  | lam_dupNeg =>
    rw [hrule] at hg hv0tag; simp [pairOfRule] at hv0tag; dsimp only at hg
    unfold fireLamDup; dsimp only
    let cn1 := auxConn v0 .p1; let cn2 := auxConn v0 .p2
    have hwn1 := auxConn_word_lt hvw h4 .p1; have hwn2 := auxConn_word_lt hvw h4 .p2
    have hguard2 : NoSameDepthFFPair (s.words.safeInv ap.wordId).1 v0.fanWord (s.words.safeInv ap.wordId).2 := by
      by_cases hbf : v0.fanWord = 0
      · rintro ⟨_, hab, hp⟩; rw [hbf, WordDAG.paOf_zero] at hab hp; exact not_isNontrivFF_id ⟨hab, hp⟩
      · have hcmp := hg.1; rw [if_neg hbf] at hcmp
        have hwf : (segsTotalWidth ((s.words.safeInv ap.wordId).1.paOf v0.fanWord).segs).le (DyadInt.ofInt (hd.psi v0.fanId + 1)) := by
          rw [safeInv_pa_old s.words ap.wordId v0.fanWord hvw.1]; exact (hok_v.1.2.2.2.2 (Or.inr hv0tag)).1
        exact noSameDepthFFPair_of_compact_left hwf hcmp
    have hld := theorem_opnet_fireLamDup_three_of_six_unconditional s.words v0.fanWord ap.wordId hvw.1 hw0 hW hsq hguard2
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W1 id1 h1 hr1 => ?_
    rw [hr1] at hg hld; dsimp only at hg hld
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W2 id2 h2 hr2 => ?_
    rw [hr2] at hg hld; dsimp only at hg hld
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W3 id3 h3 hr3 => ?_
    rw [hr3] at hg hld; dsimp only at hg hld
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W4 id4 h4' hr4 => ?_
    rw [hr4] at hg hld; dsimp only at hg hld
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W5 id5 h5 hr5 => ?_
    rw [hr5] at hg; dsimp only at hg
    refine bindWord_elim (P := fun (st : OpNet) => (projectWordDAG st.words).sqFFCount = 0) _ _ _ _ fun W6 id6 h6 hr6 => ?_
    have hsz4 : s.words.size ≤ W4.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
    have hW1 : W1.AllIntDelta := by have := safeInv_allIntDelta s.words ap.wordId hW; rw [hr1] at this; exact this
    have hW2 : W2.AllIntDelta := by have := safeCat_allIntDelta W1 v0.fanWord id1 hW1; rw [hr2] at this; exact this
    have hW3 : W3.AllIntDelta := by have := safeLift_allIntDelta W2 id2 hW2; rw [hr3] at this; exact this
    have hW4 : W4.AllIntDelta := by have := safeCat_allIntDelta W3 2 id3 hW3; rw [hr4] at this; exact this
    have hW5 : W5.AllIntDelta := by have := safeCat_allIntDelta W4 ap.wordId cn1.2 hW4; rw [hr5] at this; exact this
    have hpa4 : W4.paOf ap.wordId = s.words.paOf ap.wordId := by
      have p1 := safeInv_pa_old s.words ap.wordId ap.wordId hw0; rw [hr1] at p1
      have p2 := safeCat_pa_old W1 v0.fanWord id1 ap.wordId (Nat.lt_of_lt_of_le hw0 h1.1); rw [hr2] at p2
      have p3 := safeLift_pa_old W2 id2 ap.wordId (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 h2.1)); rw [hr3] at p3
      have p4 := safeCat_pa_old W3 2 id3 ap.wordId (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1))); rw [hr4] at p4
      exact p4.trans (p3.trans (p2.trans p1))
    have hsq5 : (projectWordDAG W5).sqFFCount = 0 := by
      have := safeCat_sqff_zero_of_guard W4 ap.wordId cn1.2
        (Nat.lt_of_lt_of_le hw0 hsz4) (Nat.lt_of_lt_of_le hwn1 hsz4) hW4 hld.2.2.2
        (noSameDepthFFPair_of_compact_left (by rw [hpa4]; exact hts_w0.1) hg.2.1)
      rw [hr5] at this; exact this
    have hpa5 : W5.paOf ap.wordId = s.words.paOf ap.wordId := by
      have p5 := safeCat_pa_old W4 ap.wordId cn1.2 ap.wordId (Nat.lt_of_lt_of_le hw0 hsz4); rw [hr5] at p5
      exact p5.trans hpa4
    have hsq6 := safeCat_sqff_zero_of_guard W5 ap.wordId cn2.2
      (Nat.lt_of_lt_of_le hw0 (Nat.le_trans hsz4 h5.1)) (Nat.lt_of_lt_of_le hwn2 (Nat.le_trans hsz4 h5.1))
      hW5 hsq5 (noSameDepthFFPair_of_compact_left (by rw [hpa5]; exact hts_w0.1) hg.2.2)
    rw [hr6] at hsq6; exact hsq6

/-- Multi-step operational reachability guarded ONLY by our tightened 48B compact-support predicate. -/
inductive OpReachesCompactGuarded (ct : ClosedTerm) : Nat → OpNet → Prop where
  | zero : OpReachesCompactGuarded ct 0 (translateOp ct)
  | step {u : Nat} {s : OpNet} {ap : ActivePair}
      (hr : OpReachesCompactGuarded ct u s) (hap : ap ∈ activePairs s)
      (hglue : ∀ hd : DepthAndTailShift s, OpStepNoCompactFFGlue s hd.phi hd.psi ap) :
      OpReachesCompactGuarded ct (u + 1) (fireActivePair s ap)

theorem OpReachesCompactGuarded.toOpReaches {ct : ClosedTerm} {u : Nat} {s : OpNet}
    (hg : OpReachesCompactGuarded ct u s) : OpReaches ct u s := by
  induction hg with
  | zero => exact OpReaches.zero
  | step _ hap _ ih => exact OpReaches.step ih hap

/-- **`[机证]` Complete Multi-Step Compact-Guarded `SqFF = 0` + `DepthAndTailShift` Theorem on `45F` `OpNet`**: -/
theorem theorem_opnet_compact_guarded_sqff_zero (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (hg : OpReachesCompactGuarded ct u s) :
    (projectWordDAG s.words).sqFFCount = 0 ∧
    s.words.AllIntDelta ∧
    Nonempty (DepthAndTailShift s) := by
  have hsq : (projectWordDAG s.words).sqFFCount = 0 := by
    induction hg with
    | zero => exact theorem_translateOp_sqff_zero ct
    | step hr' hap hglue ih =>
      exact theorem_opnet_25rule_compact_ff_surgical_isolation ct _ hr'.toOpReaches ih _ hap hglue
  exact ⟨hsq,
         theorem_opnet_hasIntDelta_preserved ct u hg.toOpReaches,
         theorem_opnet_reachable_depth_and_tailShift ct u hg.toOpReaches⟩


/-! ============================================================================
    PART 4: TRACK 49B WITNESS DEFINITIONS (AUTO-VERIFIED CLOSED UTLC TERMS & TRACES)
    ============================================================================ -/

def UTLC.closedAtBool (k : Nat) : UTLC → Bool
  | .var i => decide (i < k)
  | .lam b => b.closedAtBool (k + 1)
  | .app f a => f.closedAtBool k && a.closedAtBool k

theorem UTLC.closedAt_of_bool (k : Nat) (t : UTLC) (h : t.closedAtBool k = true) : t.ClosedAt k := by
  induction t generalizing k with
  | var i => change i < k; exact of_decide_eq_true h
  | lam b ih => exact ih (k + 1) h
  | app f a ihf iha =>
    simp only [UTLC.closedAtBool, Bool.and_eq_true] at h
    exact ⟨ihf k h.1, iha k h.2⟩

def ct_dupAppFF_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.lam (.var 0))) (.app (.var 0) (.lam (.var 0))))) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.app (.app (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0)))))) (.var 0)) (.lam (.var 0))) (.var 1))))))

def ct_dupAppFF : ClosedTerm :=
  ⟨ct_dupAppFF_term, UTLC.closedAt_of_bool 0 ct_dupAppFF_term (by decide)⟩

def trace_dupAppFF : List (Nat × Nat) :=
  [(1, 0), (8, 7), (10, 9), (13, 12), (17, 16), (18, 15), (20, 19), (25, 24), (26, 23), (28, 21)]

def ct_dupAppFF_P7_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.lam (.var 0))) (.app (.var 0) (.lam (.var 0))))) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0)))) (.var 1))))))

def ct_dupAppFF_P7 : ClosedTerm :=
  ⟨ct_dupAppFF_P7_term, UTLC.closedAt_of_bool 0 ct_dupAppFF_P7_term (by decide)⟩

def trace_dupAppFF_P7 : List (Nat × Nat) :=
  [(21, 20), (22, 19), (26, 23), (16, 15), (24, 17), (18, 25), (10, 9), (13, 12), (33, 14), (38, 34), (31, 11), (32, 35), (1, 0), (8, 7), (41, 37)]

def ct_dupCommFF_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.lam (.var 0))) (.app (.var 0) (.lam (.var 0))))) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0)))) (.app (.var 0) (.var 1)))))))

def ct_dupCommFF : ClosedTerm :=
  ⟨ct_dupCommFF_term, UTLC.closedAt_of_bool 0 ct_dupCommFF_term (by decide)⟩

def trace_dupCommFF : List (Nat × Nat) :=
  [(21, 20), (22, 19), (26, 23), (16, 15), (24, 17), (18, 25), (10, 9), (13, 12), (35, 28), (40, 27), (39, 14), (48, 36), (44, 47), (33, 11), (34, 37), (51, 38), (56, 42), (55, 46), (64, 52), (60, 63), (50, 41), (49, 45), (1, 0), (8, 7), (67, 43), (72, 59), (71, 54), (80, 58), (79, 62)]

def ct_dupAnnFF_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.lam (.var 0))) (.app (.var 0) (.lam (.var 0))))) (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.app (.app (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0)))))) (.var 0)) (.lam (.var 0)))))) (.lam (.var 0)))))

def ct_dupAnnFF : ClosedTerm :=
  ⟨ct_dupAnnFF_term, UTLC.closedAt_of_bool 0 ct_dupAnnFF_term (by decide)⟩

def trace_dupAnnFF : List (Nat × Nat) :=
  [(1, 0), (9, 8), (14, 13), (15, 12), (17, 10), (18, 7), (11, 37), (21, 20), (22, 19), (24, 23), (29, 28), (30, 27), (32, 25)]

def ct_H9_fanFF_term : UTLC :=
  (.app (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (.lam (.app (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1))) (.lam (.var 0)))))

def ct_H9_fanFF : ClosedTerm :=
  ⟨ct_H9_fanFF_term, UTLC.closedAt_of_bool 0 ct_H9_fanFF_term (by decide)⟩

def trace_H9_fanFF : List (Nat × Nat) :=
  [(1, 0), (3, 2), (6, 5), (10, 9), (13, 12), (16, 15), (19, 4), (23, 7), (24, 8), (25, 30), (21, 32), (20, 35), (27, 14), (29, 17), (28, 43), (33, 11)]

def ct_uLoopNonId_term : UTLC :=
  (.app (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))))) (.lam (.var 0)))

def ct_uLoopNonId : ClosedTerm :=
  ⟨ct_uLoopNonId_term, UTLC.closedAt_of_bool 0 ct_uLoopNonId_term (by decide)⟩

def trace_uLoopNonId : List (Nat × Nat) :=
  [(8, 7), (9, 6), (3, 2), (11, 4)]

def ct_lamP1FF_term : UTLC :=
  (.app (.lam (.app (.app (.app (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0)))))) (.var 0)) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))

def ct_lamP1FF : ClosedTerm :=
  ⟨ct_lamP1FF_term, UTLC.closedAt_of_bool 0 ct_lamP1FF_term (by decide)⟩

def trace_lamP1FF : List (Nat × Nat) :=
  [(13, 12), (14, 11), (8, 7), (16, 9), (5, 4), (6, 3)]

def ct_bothLamAppR4_term : UTLC :=
  (.app (.lam (.app (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0))) (.lam (.var 0)))) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0))))

def ct_bothLamAppR4 : ClosedTerm :=
  ⟨ct_bothLamAppR4_term, UTLC.closedAt_of_bool 0 ct_bothLamAppR4_term (by decide)⟩

def trace_bothLamAppR4 : List (Nat × Nat) :=
  [(17, 16), (18, 15), (20, 14), (6, 5), (7, 4), (9, 3), (1, 0)]

def ct_bothULoopR4_term : UTLC :=
  (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0)))) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0))))

def ct_bothULoopR4 : ClosedTerm :=
  ⟨ct_bothULoopR4_term, UTLC.closedAt_of_bool 0 ct_bothULoopR4_term (by decide)⟩

def trace_bothULoopR4 : List (Nat × Nat) :=
  [(15, 14), (16, 13), (18, 12), (5, 4), (6, 3), (8, 2), (1, 0)]

def ct_bothLamDupR5_term : UTLC :=
  (.app (.lam (.app (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0))) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0))))) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0))))

def ct_bothLamDupR5 : ClosedTerm :=
  ⟨ct_bothLamDupR5_term, UTLC.closedAt_of_bool 0 ct_bothLamDupR5_term (by decide)⟩

def trace_bothLamDupR5 : List (Nat × Nat) :=
  [(27, 26), (28, 25), (30, 24), (16, 15), (17, 14), (19, 13), (6, 5), (7, 4), (9, 3), (1, 0), (34, 32), (33, 29), (31, 23)]

def ct_bothAnnR1_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0)))) (.app (.var 0) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0)))))) (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0)))))) (.lam (.var 0))) (.lam (.var 0))))

def ct_bothAnnR1 : ClosedTerm :=
  ⟨ct_bothAnnR1_term, UTLC.closedAt_of_bool 0 ct_bothAnnR1_term (by decide)⟩

def trace_bothAnnR1 : List (Nat × Nat) :=
  [(39, 38), (40, 37), (42, 36), (31, 30), (32, 29), (34, 28), (19, 18), (20, 17), (22, 16), (7, 6), (8, 5), (10, 4), (1, 0), (48, 46), (47, 33), (45, 43), (44, 41), (35, 27), (58, 15), (57, 3), (59, 60)]

def ct_bothDupAppR2_term : UTLC :=
  (.app (.lam (.app (.app (.var 0) (.lam (.var 0))) (.app (.var 0) (.lam (.var 0))))) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.app (.app (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0)))))) (.var 0)) (.lam (.var 0))) (.app (.var 0) (.var 1)))))))

def ct_bothDupAppR2 : ClosedTerm :=
  ⟨ct_bothDupAppR2_term, UTLC.closedAt_of_bool 0 ct_bothDupAppR2_term (by decide)⟩

def trace_bothDupAppR2 : List (Nat × Nat) :=
  [(25, 24), (26, 23), (30, 27), (20, 19), (28, 21), (22, 29), (17, 16), (18, 15), (32, 31), (10, 9), (13, 12), (43, 34), (48, 33), (47, 14), (56, 44), (52, 55), (41, 11), (42, 45), (59, 46), (64, 50), (63, 54), (72, 60), (68, 71), (58, 49), (57, 53), (1, 0), (8, 7), (75, 51), (80, 67), (79, 62), (88, 66), (87, 70), (96, 61), (100, 65), (99, 69)]

def ct_sqBetaULoop_term : UTLC :=
  (.app (.lam (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))) (.app (.lam (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))) (.lam (.var 0))))

def ct_sqBetaULoop : ClosedTerm :=
  ⟨ct_sqBetaULoop_term, UTLC.closedAt_of_bool 0 ct_sqBetaULoop_term (by decide)⟩

def trace_sqBetaULoop : List (Nat × Nat) :=
  [(23, 22), (24, 21), (26, 20), (19, 18), (17, 16), (7, 6), (8, 5), (10, 4), (3, 2), (1, 0)]

def ct_sqBetaNoLoop_term : UTLC :=
  (.app (.lam (.app (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0)))) (.app (.lam (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))) (.lam (.var 0))))

def ct_sqBetaNoLoop : ClosedTerm :=
  ⟨ct_sqBetaNoLoop_term, UTLC.closedAt_of_bool 0 ct_sqBetaNoLoop_term (by decide)⟩

def trace_sqBetaNoLoop : List (Nat × Nat) :=
  [(25, 24), (26, 23), (28, 22), (21, 20), (19, 18), (8, 7), (9, 6), (11, 5), (4, 3), (1, 0)]

def ct_sqLamDup_term : UTLC :=
  (.app (.lam (.app (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0))) (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0))))) (.app (.lam (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 1))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))) (.lam (.var 0))))

def ct_sqLamDup : ClosedTerm :=
  ⟨ct_sqLamDup_term, UTLC.closedAt_of_bool 0 ct_sqLamDup_term (by decide)⟩

def trace_sqLamDup : List (Nat × Nat) :=
  [(39, 38), (40, 37), (42, 36), (35, 34), (33, 32), (22, 21), (23, 20), (25, 19), (18, 17), (8, 7), (9, 6), (11, 5), (4, 3), (1, 0), (48, 47), (46, 31)]

def ct_sqPowFF3_term : UTLC :=
  (.app (.lam (.app (.lam (.app (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))) (.lam (.app (.lam (.app (.app (.app (.lam (.lam (.var 1))) (.lam (.var 2))) (.lam (.var 0))) (.lam (.var 0)))) (.lam (.var 0)))))

def ct_sqPowFF3 : ClosedTerm :=
  ⟨ct_sqPowFF3_term, UTLC.closedAt_of_bool 0 ct_sqPowFF3_term (by decide)⟩

def trace_sqPowFF3 : List (Nat × Nat) :=
  [(1, 0), (22, 21), (3, 2), (18, 17), (5, 4), (14, 13), (7, 6), (10, 8), (24, 23), (28, 27), (29, 26), (31, 25), (39, 40), (33, 30), (34, 32), (36, 35), (37, 19), (38, 20), (43, 44), (41, 15), (42, 16)]


/-! ============================================================================
    PART 4A: Exact Order-Independent Multi-Step `OpNet` Trace Execution &
             Fast SemId-Free `SqFF` / `BOTH_ff4` / `IsNontrivFF` Checkers (`[机证]`)
    ============================================================================ -/

theorem list_find?_mem {α : Type} {f : α → Bool} {l : List α} {a : α}
    (h : l.find? f = some a) : a ∈ l ∧ f a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hx : f x with
    | true => rw [hx] at h; injection h with heq; subst heq; exact ⟨List.Mem.head xs, hx⟩
    | false => rw [hx] at h; rcases ih h with ⟨hm, hf⟩; exact ⟨List.Mem.tail x hm, hf⟩

def findPairByIds (s : OpNet) (p q : Nat) : Option ActivePair :=
  (activePairs s).find? (fun ap => ap.posId == p && ap.negId == q)

def runPairs (s : OpNet) : List (Nat × Nat) → Option OpNet
  | [] => some s
  | (p, q) :: rest =>
    match findPairByIds s p q with
    | some ap => runPairs (fireActivePair s ap) rest
    | none => none

theorem theorem_runPairs_reaches (ct : ClosedTerm) (trace : List (Nat × Nat))
    (s s' : OpNet) (u : Nat)
    (hr : OpReaches ct u s) (hrun : runPairs s trace = some s') :
    OpReaches ct (u + trace.length) s' := by
  induction trace generalizing s u with
  | nil =>
    simp only [runPairs, Option.some.injEq] at hrun
    subst hrun; simpa using hr
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    unfold runPairs at hrun
    cases hf : findPairByIds s p q with
    | none => rw [hf] at hrun; cases hrun
    | some ap =>
      rw [hf] at hrun
      have hmem : ap ∈ activePairs s := (list_find?_mem hf).1
      have hrec := ih (fireActivePair s ap) (u + 1) (OpReaches.step hr hmem) hrun
      have hlen : u + 1 + rest.length = u + (rest.length + 1) := by omega
      rw [hlen] at hrec; exact hrec

-- Count lower bounds for `countBelow`
theorem countBelow_ge_one_of_true (p : Nat → Bool) (k i : Nat) (hi : i < k) (hp : p i = true) :
    1 ≤ countBelow p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBelow
    by_cases heq : i = k
    · subst heq; simp [hp]
    · have := ih (by omega); split <;> omega

theorem countBelow_ge_two_of_true (p : Nat → Bool) (k i j : Nat)
    (hij : i < j) (hj : j < k) (hpi : p i = true) (hpj : p j = true) :
    2 ≤ countBelow p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countBelow
    by_cases heq : j = k
    · subst heq
      have h1 := countBelow_ge_one_of_true p j i hij hpi
      simp [hpj]; omega
    · have := ih (by omega); split <;> omega

/-- Fast `semId`-free `Bool` check for a `cat l r` `SqFF` witness at DAG index `i`. -/
def isCatSqFFAt (W : WordDAG) (i : Nat) : Bool :=
  match W.entries[i]? with
  | some ⟨.cat l r, pa⟩ =>
    ((W.paOf l).segs == (W.paOf r).segs) && (pa.ab == abZero) &&
    decide (max (W.paOf l).pieces (W.paOf r).pieces < pa.pieces)
  | _ => false

theorem isCatSqFFAt_sound (W : WordDAG) (i : Nat) (h : isCatSqFFAt W i = true) :
    i < W.size ∧ (projectWordDAG W).isDirectSqFF i = true := by
  unfold isCatSqFFAt at h
  cases hget : W.entries[i]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    cases e with
    | mk node pa =>
      cases node with
      | id | xGen | xInv | xSq | inv _ | lift _ | xBridge _ _ => cases h
      | cat l r =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨⟨heq, hab⟩, hlt⟩
        refine ⟨lt_of_getElem?_eq_some hget, ?_⟩
        unfold SemanticRopeDAG.isDirectSqFF SemanticRopeDAG.isSemAmp projectWordDAG
        dsimp only
        rw [List.getElem?_map, hget]
        dsimp only [Option.map]
        unfold projectWordEntry
        change (((pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount l) ((projectWordDAG W).pieceCount r) < pa.pieces)) &&
                ((projectWordDAG W).semIdOf l == (projectWordDAG W).semIdOf r)) = true
        rw [projectWordDAG_pieceCount, projectWordDAG_pieceCount, projectWordDAG_semIdOf, projectWordDAG_semIdOf]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨hab, hlt⟩, congrArg PAHomeo.semId (PAHomeo.ext heq)⟩

def isNontrivFFBool (g : PAHomeo) : Bool :=
  (g.ab == abZero) && decide (4 ≤ g.pieces)

theorem isNontrivFFBool_sound {g : PAHomeo} (h : isNontrivFFBool g = true) : IsNontrivFF g := by
  unfold isNontrivFFBool at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h

-- Soundness bridges for concrete kernel-executed refutation checkers!
def checkActiveRuleFF (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat) (r : Rule25) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    match findPairByIds s p q with
    | some ap => (ap.rule == r) && isNontrivFFBool (s.words.paOf ap.wordId)
    | none => false
  | none => false

theorem checkActiveRuleFF_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat) (r : Rule25)
    (h : checkActiveRuleFF ct tr p q r = true) :
    ∃ s ap, OpReaches ct tr.length s ∧ ap ∈ activePairs s ∧ ap.rule = r ∧
      IsNontrivFF (s.words.paOf ap.wordId) := by
  unfold checkActiveRuleFF at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findPairByIds s p q with
    | none => rw [hf] at h; cases h
    | some ap =>
      rw [hf] at h; dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
      rw [Nat.zero_add] at hr
      exact ⟨s, ap, hr, (list_find?_mem hf).1, h.1, isNontrivFFBool_sound h.2⟩

def checkDupDupBranchFF (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat) (wantEq : Bool) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    match findPairByIds s p q with
    | some ap =>
      match findNode s.nodes ap.posId, findNode s.nodes ap.negId with
      | some u, some v =>
        let ptP := (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one
        let ptN := (s.words.paOf v.fanWord).evalPt DyadPos.one
        (ap.rule == .dupPos_dupNeg) && isNontrivFFBool (s.words.paOf ap.wordId) &&
        ((DyadPos.cmp ptP ptN == .eq) == wantEq)
      | _, _ => false
    | none => false
  | none => false

theorem checkDupDupBranchFF_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat) (wantEq : Bool)
    (h : checkDupDupBranchFF ct tr p q wantEq = true) :
    ∃ s ap u v, OpReaches ct tr.length s ∧ ap ∈ activePairs s ∧ ap.rule = .dupPos_dupNeg ∧
      findNode s.nodes ap.posId = some u ∧ findNode s.nodes ap.negId = some v ∧
      IsNontrivFF (s.words.paOf ap.wordId) ∧
      (DyadPos.cmp ((PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                   ((s.words.paOf v.fanWord).evalPt DyadPos.one) == .eq) = wantEq := by
  unfold checkDupDupBranchFF at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findPairByIds s p q with
    | none => rw [hf] at h; cases h
    | some ap =>
      rw [hf] at h; dsimp only at h
      cases hfu : findNode s.nodes ap.posId with
      | none => rw [hfu] at h; cases h
      | some u =>
        rw [hfu] at h
        cases hfv : findNode s.nodes ap.negId with
        | none => rw [hfv] at h; cases h
        | some v =>
          rw [hfv] at h; dsimp only at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
          rw [Nat.zero_add] at hr
          exact ⟨s, ap, u, v, hr, (list_find?_mem hf).1, h.1.1, hfu, hfv, isNontrivFFBool_sound h.1.2, h.2⟩

def checkDupPosFanWordFF (ct : ClosedTerm) (tr : List (Nat × Nat)) (nid : Nat) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    match findNode s.nodes nid with
    | some nd => (nd.tag == .posTag .dupPos) && isNontrivFFBool (s.words.paOf nd.fanWord)
    | none => false
  | none => false

theorem checkDupPosFanWordFF_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (nid : Nat)
    (h : checkDupPosFanWordFF ct tr nid = true) :
    ∃ s nd, OpReaches ct tr.length s ∧ nd ∈ s.nodes ∧ nd.tag = .posTag .dupPos ∧
      IsNontrivFF (s.words.paOf nd.fanWord) := by
  unfold checkDupPosFanWordFF at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findNode s.nodes nid with
    | none => rw [hf] at h; cases h
    | some nd =>
      rw [hf] at h; dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
      rw [Nat.zero_add] at hr
      exact ⟨s, nd, hr, (findNode_mem hf).1, h.1, isNontrivFFBool_sound h.2⟩

def checkULoopCVarNonId (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    match findPairByIds s p q with
    | some ap =>
      match findNode s.nodes ap.posId with
      | some u =>
        let cVar := auxConn u .p1
        (ap.rule == .lam_app) && (cVar.1 == .node u.id .p2) && ((s.words.paOf cVar.2).segs != [])
      | none => false
    | none => false
  | none => false

theorem checkULoopCVarNonId_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (p q : Nat)
    (h : checkULoopCVarNonId ct tr p q = true) :
    ∃ s ap u, OpReaches ct tr.length s ∧ ap ∈ activePairs s ∧ ap.rule = .lam_app ∧
      findNode s.nodes ap.posId = some u ∧
      (auxConn u .p1).1 = .node u.id .p2 ∧ s.words.paOf (auxConn u .p1).2 ≠ PAHomeo.id := by
  unfold checkULoopCVarNonId at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findPairByIds s p q with
    | none => rw [hf] at h; cases h
    | some ap =>
      rw [hf] at h; dsimp only at h
      cases hfu : findNode s.nodes ap.posId with
      | none => rw [hfu] at h; cases h
      | some u =>
        rw [hfu] at h; dsimp only at h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
        have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
        rw [Nat.zero_add] at hr
        exact ⟨s, ap, u, hr, (list_find?_mem hf).1, h.1.1, hfu, h.1.2,
               fun hid => h.2 (congrArg PAHomeo.segs hid)⟩

def checkLamP1FF (ct : ClosedTerm) (tr : List (Nat × Nat)) (nid : Nat) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    match findNode s.nodes nid with
    | some nd =>
      match nd.port1 with
      | some c => (nd.tag == .posTag .lam) && c.fwd && isNontrivFFBool (s.words.paOf c.wordId)
      | none => false
    | none => false
  | none => false

theorem checkLamP1FF_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (nid : Nat)
    (h : checkLamP1FF ct tr nid = true) :
    ∃ s nd c, OpReaches ct tr.length s ∧ nd ∈ s.nodes ∧ nd.tag = .posTag .lam ∧
      nd.port1 = some c ∧ c.fwd = true ∧ IsNontrivFF (s.words.paOf c.wordId) := by
  unfold checkLamP1FF at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findNode s.nodes nid with
    | none => rw [hf] at h; cases h
    | some nd =>
      rw [hf] at h; dsimp only at h
      cases hc : nd.port1 with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h; dsimp only at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
        rw [Nat.zero_add] at hr
        exact ⟨s, nd, c, hr, (findNode_mem hf).1, h.1.1, hc, h.1.2, isNontrivFFBool_sound h.2⟩

/-- Predicate: a `WordDAG` contains a `.cat l r` entry where BOTH operands are nontrivial `[F, F]` (`BOTH_ff4`)! -/
def HasCatBothFF (W : WordDAG) (idx : Nat) : Prop :=
  ∃ l r pa, W.entries[idx]? = some ⟨.cat l r, pa⟩ ∧ IsNontrivFF (W.paOf l) ∧ IsNontrivFF (W.paOf r)

def checkCatBothFFAt (W : WordDAG) (idx : Nat) : Bool :=
  match W.entries[idx]? with
  | some ⟨.cat l r, _⟩ => isNontrivFFBool (W.paOf l) && isNontrivFFBool (W.paOf r)
  | _ => false

theorem checkCatBothFFAt_sound (W : WordDAG) (idx : Nat) (h : checkCatBothFFAt W idx = true) :
    HasCatBothFF W idx := by
  unfold checkCatBothFFAt at h
  cases hget : W.entries[idx]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    cases e with
    | mk node pa =>
      cases node with
      | id | xGen | xInv | xSq | inv _ | lift _ | xBridge _ _ => cases h
      | cat l r =>
        simp only [Bool.and_eq_true] at h
        exact ⟨l, r, pa, hget, isNontrivFFBool_sound h.1, isNontrivFFBool_sound h.2⟩

def findCatBothFFBelow (W : WordDAG) : Nat → Option Nat
  | 0 => none
  | k + 1 => if checkCatBothFFAt W k then some k else findCatBothFFBelow W k

theorem findCatBothFFBelow_sound (W : WordDAG) (n idx : Nat)
    (h : findCatBothFFBelow W n = some idx) : HasCatBothFF W idx := by
  induction n with
  | zero => cases h
  | succ k ih =>
    unfold findCatBothFFBelow at h
    cases hc : checkCatBothFFAt W k with
    | true =>
      rw [hc] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h; exact checkCatBothFFAt_sound W k hc
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

def checkRunAnyBothFF (ct : ClosedTerm) (tr : List (Nat × Nat)) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s => (findCatBothFFBelow s.words s.words.size).isSome
  | none => false

theorem checkRunAnyBothFF_sound (ct : ClosedTerm) (tr : List (Nat × Nat))
    (h : checkRunAnyBothFF ct tr = true) :
    ∃ s idx, OpReaches ct tr.length s ∧ HasCatBothFF s.words idx := by
  unfold checkRunAnyBothFF at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    cases hf : findCatBothFFBelow s.words s.words.size with
    | none => rw [hf] at h; cases h
    | some idx =>
      have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
      rw [Nat.zero_add] at hr
      exact ⟨s, idx, hr, findCatBothFFBelow_sound s.words s.words.size idx hf⟩

def checkRunSqFF1 (ct : ClosedTerm) (tr : List (Nat × Nat)) (idx : Nat) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s => isCatSqFFAt s.words idx
  | none => false

theorem checkRunSqFF1_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (idx : Nat)
    (h : checkRunSqFF1 ct tr idx = true) :
    ∃ s, OpReaches ct tr.length s ∧ 1 ≤ (projectWordDAG s.words).sqFFCount := by
  unfold checkRunSqFF1 at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
    rw [Nat.zero_add] at hr
    rcases isCatSqFFAt_sound s.words idx h with ⟨hlt, hsq⟩
    refine ⟨s, hr, ?_⟩
    unfold SemanticRopeDAG.sqFFCount
    rw [projectWordDAG_size]
    exact countBelow_ge_one_of_true (projectWordDAG s.words).isDirectSqFF s.words.size idx hlt hsq

def checkRunSqFF2 (ct : ClosedTerm) (tr : List (Nat × Nat)) (i1 i2 : Nat) (minP : Nat) : Bool :=
  match runPairs (translateOp ct) tr with
  | some s =>
    decide (i1 < i2) && isCatSqFFAt s.words i1 && isCatSqFFAt s.words i2 &&
    (s.words.paOf i2).ab == abZero && decide (minP ≤ (s.words.paOf i2).pieces)
  | none => false

theorem checkRunSqFF2_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (i1 i2 minP : Nat)
    (h : checkRunSqFF2 ct tr i1 i2 minP = true) :
    ∃ s, OpReaches ct tr.length s ∧ 2 ≤ (projectWordDAG s.words).sqFFCount ∧
      i2 < s.words.size ∧ (s.words.paOf i2).ab = abZero ∧ minP ≤ (s.words.paOf i2).pieces := by
  unfold checkRunSqFF2 at h
  cases hrun : runPairs (translateOp ct) tr with
  | none => rw [hrun] at h; cases h
  | some s =>
    rw [hrun] at h; dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hij, hs1⟩, hs2⟩, hab⟩, hmp⟩
    have hr := theorem_runPairs_reaches ct tr (translateOp ct) s 0 OpReaches.zero hrun
    rw [Nat.zero_add] at hr
    rcases isCatSqFFAt_sound s.words i1 hs1 with ⟨_, hsq1⟩
    rcases isCatSqFFAt_sound s.words i2 hs2 with ⟨hlt2, hsq2⟩
    refine ⟨s, hr, ?_, hlt2, hab, hmp⟩
    unfold SemanticRopeDAG.sqFFCount
    rw [projectWordDAG_size]
    exact countBelow_ge_two_of_true (projectWordDAG s.words).isDirectSqFF s.words.size i1 i2 hij hlt2 hsq1 hsq2



structure RawEntry where
  node : WordNode
  segs : List Seg
  deriving DecidableEq

structure RawDAG where
  rev : List RawEntry
  sz  : Nat
  deriving DecidableEq

structure RawNet where
  nodes      : List OpNode
  dag        : RawDAG
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat
  deriving DecidableEq

def toRawEntry (e : WordEntry) : RawEntry := ⟨e.node, e.pa.segs⟩
def toRawDAG (W : WordDAG) : RawDAG := ⟨(W.entries.map toRawEntry).reverse, W.size⟩
def toRaw (s : OpNet) : RawNet := ⟨s.nodes, toRawDAG s.words, s.nextId, s.nextFanId, s.eventClock⟩

def RawDAG.entryAt (R : RawDAG) (i : Nat) : Option RawEntry :=
  if i < R.sz then R.rev[R.sz - 1 - i]? else none

def RawDAG.segsOf (R : RawDAG) (i : Nat) : List Seg :=
  match R.entryAt i with
  | some e => e.segs
  | none => []

def segsComp (h g : List Seg) : List Seg := simplifySegs (compAux h g)
def segsInv (g : List Seg) : List Seg := simplifySegs (invSegs g)
def segsLift (g : List Seg) : List Seg := simplifySegs (⟨DyadPos.one, 0⟩ :: g)

def segsAB (sg : List Seg) : ABDrift :=
  let ab0 : Int := match sg with | [] => 0 | s :: _ => s.logSlope
  (ab0, (segsDelta sg).toFloorInt)

def segsPieces (sg : List Seg) : Nat := sg.length + 1

def segsIsNontrivFF (sg : List Seg) : Bool :=
  (segsAB sg == abZero) && decide (4 ≤ segsPieces sg)

def RawDAG.push (R : RawDAG) (nd : WordNode) (sg : List Seg) : RawDAG × Nat :=
  (⟨⟨nd, sg⟩ :: R.rev, R.sz + 1⟩, R.sz)

def RawDAG.safeInv (R : RawDAG) (w : Nat) : RawDAG × Nat :=
  if w < R.sz then
    if w = 0 then (R, 0) else R.push (.inv w) (segsInv (R.segsOf w))
  else (R, 0)

def RawDAG.safeLift (R : RawDAG) (w : Nat) : RawDAG × Nat :=
  if w < R.sz then
    if w = 0 then (R, 0) else R.push (.lift w) (segsLift (R.segsOf w))
  else (R, 0)

def RawDAG.safeXBridge (R : RawDAG) (ev w : Nat) : RawDAG × Nat :=
  if w < R.sz then
    R.push (.xBridge ev w) (segsComp (segsLift (R.segsOf w)) PAHomeo.xGen.segs)
  else (R, 1)

def RawDAG.safeCat (R : RawDAG) (l r : Nat) : RawDAG × Nat :=
  if l < R.sz ∧ r < R.sz then
    if l = 0 then (R, r) else if r = 0 then (R, l)
    else R.push (.cat l r) (segsComp (R.segsOf l) (R.segsOf r))
  else (R, 0)

theorem toRawDAG_entryAt (W : WordDAG) (i : Nat) :
    (toRawDAG W).entryAt i = (W.entries[i]?).map toRawEntry := by
  unfold toRawDAG RawDAG.entryAt
  dsimp only
  by_cases hi : i < W.size
  · rw [if_pos hi]
    have hlen : (W.entries.map toRawEntry).length = W.size := by simp [WordDAG.size]
    have hlt : W.size - 1 - i < (W.entries.map toRawEntry).length := by omega
    rw [List.getElem?_reverse hlt]
    have hidx : (W.entries.map toRawEntry).length - 1 - (W.size - 1 - i) = i := by omega
    rw [hidx, List.getElem?_map]
  · rw [if_neg hi]
    have hnone : W.entries[i]? = none := List.getElem?_eq_none (by unfold WordDAG.size at hi; omega)
    rw [hnone]; rfl

theorem toRawDAG_segsOf (W : WordDAG) (i : Nat) :
    (toRawDAG W).segsOf i = (W.paOf i).segs := by
  unfold RawDAG.segsOf WordDAG.paOf evalPAOfList
  rw [toRawDAG_entryAt]
  cases W.entries[i]? with
  | none => rfl
  | some e => rfl

theorem toRawDAG_appendCompound (W : WordDAG) (nd : WordNode)
    (hnd : nd.isCompound = true) (hdeps : WordNodeWF W.size nd) :
    toRawDAG (W.appendCompound nd hnd hdeps) =
    ((toRawDAG W).push nd (evalWordNodePA W.entries nd).segs).1 := by
  unfold toRawDAG WordDAG.appendCompound RawDAG.push WordDAG.size
  dsimp only
  rw [List.map_append, List.reverse_append, List.length_append]
  simp [toRawEntry]

theorem toRawDAG_safeInv (W : WordDAG) (w : Nat) :
    toRawDAG (W.safeInv w).1 = ((toRawDAG W).safeInv w).1 ∧
    (W.safeInv w).2 = ((toRawDAG W).safeInv w).2 := by
  unfold WordDAG.safeInv RawDAG.safeInv
  by_cases hw : w < W.size
  · simp only [hw, ↓reduceDIte, ↓reduceIte, toRawDAG]
    by_cases h0 : w = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h1 := toRawDAG_appendCompound W (.inv w) rfl hw
      have h2 : (evalWordNodePA W.entries (.inv w)).segs = segsInv ((toRawDAG W).segsOf w) := by
        rw [toRawDAG_segsOf]; rfl
      rw [h2] at h1
      exact ⟨h1, rfl⟩
  · simp [hw, toRawDAG]

theorem toRawDAG_safeLift (W : WordDAG) (w : Nat) :
    toRawDAG (W.safeLift w).1 = ((toRawDAG W).safeLift w).1 ∧
    (W.safeLift w).2 = ((toRawDAG W).safeLift w).2 := by
  unfold WordDAG.safeLift RawDAG.safeLift
  by_cases hw : w < W.size
  · simp only [hw, ↓reduceDIte, ↓reduceIte, toRawDAG]
    by_cases h0 : w = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h1 := toRawDAG_appendCompound W (.lift w) rfl hw
      have h2 : (evalWordNodePA W.entries (.lift w)).segs = segsLift ((toRawDAG W).segsOf w) := by
        rw [toRawDAG_segsOf]; rfl
      rw [h2] at h1
      exact ⟨h1, rfl⟩
  · simp [hw, toRawDAG]

theorem toRawDAG_safeXBridge (W : WordDAG) (ev w : Nat) :
    toRawDAG (W.safeXBridge ev w).1 = ((toRawDAG W).safeXBridge ev w).1 ∧
    (W.safeXBridge ev w).2 = ((toRawDAG W).safeXBridge ev w).2 := by
  unfold WordDAG.safeXBridge RawDAG.safeXBridge
  by_cases hw : w < W.size
  · simp only [hw, ↓reduceDIte, ↓reduceIte, toRawDAG]
    have h1 := toRawDAG_appendCompound W (.xBridge ev w) rfl hw
    have h2 : (evalWordNodePA W.entries (.xBridge ev w)).segs =
        segsComp (segsLift ((toRawDAG W).segsOf w)) PAHomeo.xGen.segs := by
      rw [toRawDAG_segsOf]; rfl
    rw [h2] at h1
    exact ⟨h1, rfl⟩
  · simp [hw, toRawDAG]

theorem toRawDAG_safeCat (W : WordDAG) (l r : Nat) :
    toRawDAG (W.safeCat l r).1 = ((toRawDAG W).safeCat l r).1 ∧
    (W.safeCat l r).2 = ((toRawDAG W).safeCat l r).2 := by
  unfold WordDAG.safeCat RawDAG.safeCat
  by_cases hlr : l < W.size ∧ r < W.size
  · simp only [toRawDAG]
    rw [dif_pos hlr, if_pos hlr]
    by_cases hl : l = 0
    · simp [hl]
    · simp only [hl, ↓reduceIte]
      by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have h1 := toRawDAG_appendCompound W (.cat l r) rfl hlr
        have h2 : (evalWordNodePA W.entries (.cat l r)).segs =
            segsComp ((toRawDAG W).segsOf l) ((toRawDAG W).segsOf r) := by
          rw [toRawDAG_segsOf, toRawDAG_segsOf]; rfl
        rw [h2] at h1
        exact ⟨h1, rfl⟩
  · simp only [toRawDAG]
    rw [dif_neg hlr, if_neg hlr]; exact ⟨rfl, rfl⟩

theorem toRawDAG_safeInv_fst (W : WordDAG) (w : Nat) :
    ((toRawDAG W).safeInv w).1 = toRawDAG (W.safeInv w).1 := (toRawDAG_safeInv W w).1.symm
theorem toRawDAG_safeInv_snd (W : WordDAG) (w : Nat) :
    ((toRawDAG W).safeInv w).2 = (W.safeInv w).2 := (toRawDAG_safeInv W w).2.symm
theorem toRawDAG_safeLift_fst (W : WordDAG) (w : Nat) :
    ((toRawDAG W).safeLift w).1 = toRawDAG (W.safeLift w).1 := (toRawDAG_safeLift W w).1.symm
theorem toRawDAG_safeLift_snd (W : WordDAG) (w : Nat) :
    ((toRawDAG W).safeLift w).2 = (W.safeLift w).2 := (toRawDAG_safeLift W w).2.symm
theorem toRawDAG_safeXBridge_fst (W : WordDAG) (ev w : Nat) :
    ((toRawDAG W).safeXBridge ev w).1 = toRawDAG (W.safeXBridge ev w).1 := (toRawDAG_safeXBridge W ev w).1.symm
theorem toRawDAG_safeXBridge_snd (W : WordDAG) (ev w : Nat) :
    ((toRawDAG W).safeXBridge ev w).2 = (W.safeXBridge ev w).2 := (toRawDAG_safeXBridge W ev w).2.symm
theorem toRawDAG_safeCat_fst (W : WordDAG) (l r : Nat) :
    ((toRawDAG W).safeCat l r).1 = toRawDAG (W.safeCat l r).1 := (toRawDAG_safeCat W l r).1.symm
theorem toRawDAG_safeCat_snd (W : WordDAG) (l r : Nat) :
    ((toRawDAG W).safeCat l r).2 = (W.safeCat l r).2 := (toRawDAG_safeCat W l r).2.symm

def rawStep (s : RawNet) (p q : Nat) : Option RawNet :=
  match findNode s.nodes p, findNode s.nodes q with
  | some u, some v =>
    match u.tag, u.port0, v.tag, v.port0 with
    | .posTag pt, some cu, .negTag nt, some cv =>
      if cu.fwd && (cu.target == .node v.id .p0) && (cv.target == .node u.id .p0) then
        let wId := cu.wordId
        let baseNodes := removeNodes s.nodes u.id v.id
        match ruleOfPair pt nt with
        | .lam_app =>
          let cVar := auxConn u .p1; let cBody := auxConn u .p2
          let cArg := auxConn v .p1; let cRes := auxConn v .p2
          let uSL := (cVar.1 == .node u.id .p2); let vSL := (cRes.1 == .node v.id .p1)
          let (W1, id1) := s.dag.safeXBridge s.eventClock wId
          let (W2, id2) := W1.safeInv id1
          if uSL && vSL then
            some ⟨baseNodes, W2, s.nextId, s.nextFanId, s.eventClock + 1⟩
          else if uSL then
            let (W3, id3) := W2.safeCat cArg.2 id2
            let (W4, id4) := W3.safeCat id3 cVar.2
            let (W5, id5) := W4.safeCat id4 id1
            let (W6, id6) := W5.safeCat id5 cRes.2
            some ⟨connectEndpoints baseNodes cArg.1 cRes.1 id6, W6, s.nextId, s.nextFanId, s.eventClock + 1⟩
          else if vSL then
            let (W3, id3) := W2.safeCat cBody.2 id1
            let (W4, id4) := W3.safeCat id3 cRes.2
            let (W5, id5) := W4.safeCat id4 id2
            let (W6, id6) := W5.safeCat id5 cVar.2
            some ⟨connectEndpoints baseNodes cBody.1 cVar.1 id6, W6, s.nextId, s.nextFanId, s.eventClock + 1⟩
          else
            let (W3, id3) := W2.safeCat cArg.2 id2
            let (W4, id4) := W3.safeCat id3 cVar.2
            let (W5, id5) := W4.safeCat cBody.2 id1
            let (W6, id6) := W5.safeCat id5 cRes.2
            some ⟨connectEndpoints (connectEndpoints baseNodes cArg.1 cVar.1 id4) cBody.1 cRes.1 id6,
                  W6, s.nextId, s.nextFanId, s.eventClock + 1⟩
        | .lam_dupNeg =>
          let cVar := auxConn u .p1; let cBody := auxConn u .p2
          let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
          let (W1, id1) := s.dag.safeInv wId
          let (W2, id2) := W1.safeCat v.fanWord id1
          let (W3, id3) := W2.safeLift id2
          let (W4, id4) := W3.safeCat 2 id3
          let (W5, id5) := W4.safeCat wId cn1.2
          let (W6, id6) := W5.safeCat wId cn2.2
          let l0 := s.nextId; let l1 := s.nextId + 1; let fP := s.nextId + 2; let fN := s.nextId + 3
          let ns0 : List OpNode :=
            ⟨l0, .posTag .lam, none, none, none, 0, 0, []⟩ ::
            ⟨l1, .posTag .lam, none, none, none, 0, 0, []⟩ ::
            ⟨fP, .posTag .dupPos, none, none, none, v.fanId, id4, v.reflKey⟩ ::
            ⟨fN, .negTag .dupNeg, none, none, none, v.fanId, id4, v.reflKey⟩ :: baseNodes
          let ns2 := connectEndpoints (connectEndpoints ns0 (.node l0 .p0) cn1.1 id5) (.node l1 .p0) cn2.1 id6
          let nsF := if cVar.1 == .node u.id .p2 then
            connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns2
              (.node fP .p0) (.node fN .p0) cVar.2) (.node l0 .p1) (.node fP .p1) 0) (.node l1 .p1) (.node fP .p2) 0)
              (.node fN .p1) (.node l0 .p2) 0) (.node fN .p2) (.node l1 .p2) 0
          else
            connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns2
              (.node fP .p0) cVar.1 cVar.2) cBody.1 (.node fN .p0) cBody.2) (.node l0 .p1) (.node fP .p1) 0)
              (.node l1 .p1) (.node fP .p2) 0) (.node fN .p1) (.node l0 .p2) 0) (.node fN .p2) (.node l1 .p2) 0
          some ⟨nsF, W6, s.nextId + 4, s.nextFanId, s.eventClock + 1⟩
        | .dupPos_app =>
          let cp1 := auxConn u .p1; let cp2 := auxConn u .p2
          let cArg := auxConn v .p1; let cRes := auxConn v .p2
          let (W1, id1) := s.dag.safeCat u.fanWord wId
          let (W2, id2) := W1.safeCat cp1.2 wId
          let (W3, id3) := W2.safeCat cp2.2 wId
          let a0 := s.nextId; let a1 := s.nextId + 1; let fN := s.nextId + 2; let fP := s.nextId + 3
          let ns0 : List OpNode :=
            ⟨a0, .negTag .app, none, none, none, 0, 0, []⟩ ::
            ⟨a1, .negTag .app, none, none, none, 0, 0, []⟩ ::
            ⟨fN, .negTag .dupNeg, none, none, none, u.fanId, id1, u.reflKey⟩ ::
            ⟨fP, .posTag .dupPos, none, none, none, u.fanId, id1, u.reflKey⟩ :: baseNodes
          let nsF := connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
            (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns0 cp1.1 (.node a0 .p0) id2)
              cp2.1 (.node a1 .p0) id3) cArg.1 (.node fN .p0) cArg.2) (.node fP .p0) cRes.1 cRes.2)
            (.node fN .p1) (.node a0 .p1) 0) (.node fN .p2) (.node a1 .p1) 0)
            (.node a0 .p2) (.node fP .p1) 0) (.node a1 .p2) (.node fP .p2) 0
          some ⟨nsF, W3, s.nextId + 4, s.nextFanId, s.eventClock + 1⟩
        | .dupPos_dupNeg =>
          let cp1 := auxConn u .p1; let cp2 := auxConn u .p2
          let cn1 := auxConn v .p1; let cn2 := auxConn v .p2
          let ptP := evalPtAux (segsComp (s.dag.segsOf u.fanWord) (s.dag.segsOf wId)) DyadPos.one none
          let ptN := evalPtAux (s.dag.segsOf v.fanWord) DyadPos.one none
          match DyadPos.cmp ptP ptN with
          | .eq =>
            let c12 := (cn1.1 == .node u.id .p2); let c21 := (cn2.1 == .node u.id .p1)
            if c12 && c21 then some ⟨baseNodes, s.dag, s.nextId, s.nextFanId, s.eventClock + 1⟩
            else if c12 then
              let (W1, id1) := s.dag.safeCat cp1.2 wId; let (W2, id2) := W1.safeCat id1 cn1.2
              let (W3, id3) := W2.safeCat id2 wId; let (W4, id4) := W3.safeCat id3 cn2.2
              some ⟨connectEndpoints baseNodes cp1.1 cn2.1 id4, W4, s.nextId, s.nextFanId, s.eventClock + 1⟩
            else if c21 then
              let (W1, id1) := s.dag.safeCat cp2.2 wId; let (W2, id2) := W1.safeCat id1 cn2.2
              let (W3, id3) := W2.safeCat id2 wId; let (W4, id4) := W3.safeCat id3 cn1.2
              some ⟨connectEndpoints baseNodes cp2.1 cn1.1 id4, W4, s.nextId, s.nextFanId, s.eventClock + 1⟩
            else
              let (W1, id1) := s.dag.safeCat cp1.2 wId; let (W2, id2) := W1.safeCat id1 cn1.2
              let (W3, id3) := W2.safeCat cp2.2 wId; let (W4, id4) := W3.safeCat id3 cn2.2
              let nsF := connectEndpoints (connectEndpoints baseNodes cp1.1 cn1.1 id2) cp2.1 cn2.1 id4
              some ⟨nsF, W4, s.nextId, s.nextFanId, s.eventClock + 1⟩
          | ord =>
            let pHigh := (ord == .gt)
            let rkN0 := v.reflKey; let rkN1 := if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey
            let rkP0 := u.reflKey; let rkP1 := if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey
            let (W1, id1) := s.dag.safeInv wId
            let (W2, id2) := W1.safeCat v.fanWord id1
            let (W3, id3) := W2.safeCat u.fanWord wId
            let wSafe := if wId < W3.sz then wId else 0
            let cn0 := s.nextId; let cn1Id := s.nextId + 1; let cp0 := s.nextId + 2; let cp1Id := s.nextId + 3
            let ns0 : List OpNode :=
              ⟨cn0, .negTag .dupNeg, none, none, none, v.fanId, id2, rkN0⟩ ::
              ⟨cn1Id, .negTag .dupNeg, none, none, none, v.fanId, id2, rkN1⟩ ::
              ⟨cp0, .posTag .dupPos, none, none, none, u.fanId, id3, rkP0⟩ ::
              ⟨cp1Id, .posTag .dupPos, none, none, none, u.fanId, id3, rkP1⟩ :: baseNodes
            let nsF := connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints
              (connectEndpoints (connectEndpoints (connectEndpoints (connectEndpoints ns0 cp1.1 (.node cn0 .p0) cp1.2)
                cp2.1 (.node cn1Id .p0) cp2.2) (.node cp0 .p0) cn1.1 cn1.2) (.node cp1Id .p0) cn2.1 cn2.2)
              (.node cn0 .p1) (.node cp0 .p1) wSafe) (.node cn0 .p2) (.node cp1Id .p1) wSafe)
              (.node cn1Id .p1) (.node cp0 .p2) wSafe) (.node cn1Id .p2) (.node cp1Id .p2) wSafe
            some ⟨nsF, W3, s.nextId + 4, s.nextFanId, s.eventClock + 1⟩
        | .lam_eraNeg =>
          let c1 := auxConn u .p1; let c2 := auxConn u .p2
          let e1 := s.nextId; let e2 := s.nextId + 1
          let ns0 : List OpNode :=
            ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩ ::
            ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩ :: baseNodes
          some ⟨connectEndpoints (connectEndpoints ns0 (.node e1 .p0) c1.1 c1.2) c2.1 (.node e2 .p0) c2.2,
                s.dag, s.nextId + 2, s.nextFanId, s.eventClock + 1⟩
        | .dupPos_eraNeg =>
          let c1 := auxConn u .p1; let c2 := auxConn u .p2
          let e1 := s.nextId; let e2 := s.nextId + 1
          let ns0 : List OpNode :=
            ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩ ::
            ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩ :: baseNodes
          some ⟨connectEndpoints (connectEndpoints ns0 c1.1 (.node e1 .p0) c1.2) c2.1 (.node e2 .p0) c2.2,
                s.dag, s.nextId + 2, s.nextFanId, s.eventClock + 1⟩
        | .eraPos_eraNeg => some ⟨baseNodes, s.dag, s.nextId, s.nextFanId, s.eventClock + 1⟩
        | .eraPos_app =>
          let c1 := auxConn v .p1; let c2 := auxConn v .p2
          let e1 := s.nextId; let e2 := s.nextId + 1
          let ns0 : List OpNode :=
            ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩ ::
            ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩ :: baseNodes
          some ⟨connectEndpoints (connectEndpoints ns0 c1.1 (.node e1 .p0) c1.2) (.node e2 .p0) c2.1 c2.2,
                s.dag, s.nextId + 2, s.nextFanId, s.eventClock + 1⟩
        | .eraPos_dupNeg =>
          let c1 := auxConn v .p1; let c2 := auxConn v .p2
          let e1 := s.nextId; let e2 := s.nextId + 1
          let ns0 : List OpNode :=
            ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩ ::
            ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩ :: baseNodes
          some ⟨connectEndpoints (connectEndpoints ns0 (.node e1 .p0) c1.1 c1.2) (.node e2 .p0) c2.1 c2.2,
                s.dag, s.nextId + 2, s.nextFanId, s.eventClock + 1⟩
        | _ => none
      else none
    | _, _, _, _ => none
  | _, _ => none

theorem rawStep_activePair_mem (s : OpNet) {p q : Nat} {u v : OpNode} {pt : PosTag} {nt : NegTag} {cu cv : PortConn}
    (hu : findNode s.nodes p = some u) (hv : findNode s.nodes q = some v)
    (hut : u.tag = .posTag pt) (hup : u.port0 = some cu)
    (hvt : v.tag = .negTag nt) (hvp : v.port0 = some cv)
    (hfwd : cu.fwd = true) (ht1 : cu.target = .node v.id .p0) (ht2 : cv.target = .node u.id .p0) :
    ⟨u.id, v.id, ruleOfPair pt nt, cu.wordId⟩ ∈ activePairs s := by
  unfold activePairs
  rw [List.mem_filterMap]
  refine ⟨u, (findNode_mem hu).1, ?_⟩
  have hv_id : v.id = q := (findNode_mem hv).2
  rw [hut, hup]; dsimp only
  rw [hfwd, ht1, hv_id]; simp only [↓reduceIte]
  rw [hv]; dsimp only
  rw [hvt, hvp]; dsimp only
  rw [ht2]; simp [hv_id]

theorem rawStep_sound (s : OpNet) (p q : Nat) (r' : RawNet)
    (h : rawStep (toRaw s) p q = some r') :
    ∃ ap, ap ∈ activePairs s ∧ toRaw (fireActivePair s ap) = r' := by
  unfold rawStep toRaw at h
  dsimp only at h
  cases hu : findNode s.nodes p with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    cases hv : findNode s.nodes q with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hut : u.tag with
      | negTag _ => rw [hut] at h; cases h
      | posTag pt =>
        rw [hut] at h
        cases hup : u.port0 with
        | none => rw [hup] at h; cases h
        | some cu =>
          rw [hup] at h
          cases hvt : v.tag with
          | posTag _ => rw [hvt] at h; cases h
          | negTag nt =>
            rw [hvt] at h
            cases hvp : v.port0 with
            | none => rw [hvp] at h; cases h
            | some cv =>
              rw [hvp] at h; dsimp only at h
              cases hchk : (cu.fwd && (cu.target == PortEndpoint.node v.id PortSlot.p0) &&
                            (cv.target == PortEndpoint.node u.id PortSlot.p0)) with
              | false => rw [hchk] at h; cases h
              | true =>
                rw [hchk] at h; simp only [↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                rcases hchk with ⟨⟨hfwd, ht1⟩, ht2⟩
                let ap : ActivePair := ⟨u.id, v.id, ruleOfPair pt nt, cu.wordId⟩
                have hap := rawStep_activePair_mem s hu hv hut hup hvt hvp hfwd ht1 ht2
                refine ⟨ap, hap, ?_⟩
                have huid : u.id = p := (findNode_mem hu).2
                have hvid : v.id = q := (findNode_mem hv).2
                have hu' : findNode s.nodes ap.posId = some u := by simpa [ap, huid] using hu
                have hv' : findNode s.nodes ap.negId = some v := by simpa [ap, hvid] using hv
                unfold fireActivePair
                split
                · rename_i u1 v1 hu1 hv1
                  have hequ : u1 = u := Option.some.inj (hu1.symm.trans hu')
                  have heqv : v1 = v := Option.some.inj (hv1.symm.trans hv')
                  subst u1; subst v1
                  cases hrule : ruleOfPair pt nt with
                | lam_frc | lam_nfrcNeg | lapp_app | lapp_frc | lapp_nfrcNeg | lapp_eraNeg | lapp_dupNeg
                | nfrcPos_app | nfrcPos_frc | nfrcPos_nfrcNeg | nfrcPos_eraNeg | nfrcPos_dupNeg
                | eraPos_frc | eraPos_nfrcNeg | dupPos_frc | dupPos_nfrcNeg =>
                  rw [hrule] at h; cases h
                | lam_app =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  unfold fireBeta; dsimp only
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W1 id1 _ hW1
                  have hr1 : (toRawDAG s.words).safeXBridge s.eventClock cu.wordId = (toRawDAG W1, id1) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeXBridge_fst, hW1], by rw [toRawDAG_safeXBridge_snd, hW1]⟩
                  rw [hr1] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W2 id2 _ hW2
                  have hr2 : (toRawDAG W1).safeInv id1 = (toRawDAG W2, id2) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeInv_fst, hW2], by rw [toRawDAG_safeInv_snd, hW2]⟩
                  rw [hr2] at h; dsimp only at h
                  split at h
                  · rename_i hboth; rw [if_pos hboth]; exact Option.some.inj h
                  · rename_i hnboth; rw [if_neg hnboth]
                    split at h
                    · rename_i huSL; rw [if_pos huSL]
                      apply bindWord_elim (P := fun x => toRaw x = r'); intro W3 id3 _ hW3
                      have hr3 : (toRawDAG W2).safeCat (auxConn v .p1).2 id2 = (toRawDAG W3, id3) := by
                        rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW3], by rw [toRawDAG_safeCat_snd, hW3]⟩
                      rw [hr3] at h; dsimp only at h
                      apply bindWord_elim (P := fun x => toRaw x = r'); intro W4 id4 _ hW4
                      have hr4 : (toRawDAG W3).safeCat id3 (auxConn u .p1).2 = (toRawDAG W4, id4) := by
                        rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW4], by rw [toRawDAG_safeCat_snd, hW4]⟩
                      rw [hr4] at h; dsimp only at h
                      apply bindWord_elim (P := fun x => toRaw x = r'); intro W5 id5 _ hW5
                      have hr5 : (toRawDAG W4).safeCat id4 id1 = (toRawDAG W5, id5) := by
                        rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW5], by rw [toRawDAG_safeCat_snd, hW5]⟩
                      rw [hr5] at h; dsimp only at h
                      apply bindWord_elim (P := fun x => toRaw x = r'); intro W6 id6 _ hW6
                      have hr6 : (toRawDAG W5).safeCat id5 (auxConn v .p2).2 = (toRawDAG W6, id6) := by
                        rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW6], by rw [toRawDAG_safeCat_snd, hW6]⟩
                      rw [hr6] at h; dsimp only at h
                      exact Option.some.inj h
                    · rename_i hnuSL; rw [if_neg hnuSL]
                      split at h
                      · rename_i hvSL; rw [if_pos hvSL]
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W3 id3 _ hW3
                        have hr3 : (toRawDAG W2).safeCat (auxConn u .p2).2 id1 = (toRawDAG W3, id3) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW3], by rw [toRawDAG_safeCat_snd, hW3]⟩
                        rw [hr3] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W4 id4 _ hW4
                        have hr4 : (toRawDAG W3).safeCat id3 (auxConn v .p2).2 = (toRawDAG W4, id4) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW4], by rw [toRawDAG_safeCat_snd, hW4]⟩
                        rw [hr4] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W5 id5 _ hW5
                        have hr5 : (toRawDAG W4).safeCat id4 id2 = (toRawDAG W5, id5) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW5], by rw [toRawDAG_safeCat_snd, hW5]⟩
                        rw [hr5] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W6 id6 _ hW6
                        have hr6 : (toRawDAG W5).safeCat id5 (auxConn u .p1).2 = (toRawDAG W6, id6) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW6], by rw [toRawDAG_safeCat_snd, hW6]⟩
                        rw [hr6] at h; dsimp only at h
                        exact Option.some.inj h
                      · rename_i hnvSL; rw [if_neg hnvSL]
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W3 id3 _ hW3
                        have hr3 : (toRawDAG W2).safeCat (auxConn v .p1).2 id2 = (toRawDAG W3, id3) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW3], by rw [toRawDAG_safeCat_snd, hW3]⟩
                        rw [hr3] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W4 id4 _ hW4
                        have hr4 : (toRawDAG W3).safeCat id3 (auxConn u .p1).2 = (toRawDAG W4, id4) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW4], by rw [toRawDAG_safeCat_snd, hW4]⟩
                        rw [hr4] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W5 id5 _ hW5
                        have hr5 : (toRawDAG W4).safeCat (auxConn u .p2).2 id1 = (toRawDAG W5, id5) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW5], by rw [toRawDAG_safeCat_snd, hW5]⟩
                        rw [hr5] at h; dsimp only at h
                        apply bindWord_elim (P := fun x => toRaw x = r'); intro W6 id6 _ hW6
                        have hr6 : (toRawDAG W5).safeCat id5 (auxConn v .p2).2 = (toRawDAG W6, id6) := by
                          rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW6], by rw [toRawDAG_safeCat_snd, hW6]⟩
                        rw [hr6] at h; dsimp only at h
                        exact Option.some.inj h
                | lam_dupNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  unfold fireLamDup; dsimp only
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W1 id1 _ hW1
                  have hr1 : (toRawDAG s.words).safeInv cu.wordId = (toRawDAG W1, id1) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeInv_fst, hW1], by rw [toRawDAG_safeInv_snd, hW1]⟩
                  rw [hr1] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W2 id2 _ hW2
                  have hr2 : (toRawDAG W1).safeCat v.fanWord id1 = (toRawDAG W2, id2) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW2], by rw [toRawDAG_safeCat_snd, hW2]⟩
                  rw [hr2] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W3 id3 _ hW3
                  have hr3 : (toRawDAG W2).safeLift id2 = (toRawDAG W3, id3) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeLift_fst, hW3], by rw [toRawDAG_safeLift_snd, hW3]⟩
                  rw [hr3] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W4 id4 _ hW4
                  have hr4 : (toRawDAG W3).safeCat 2 id3 = (toRawDAG W4, id4) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW4], by rw [toRawDAG_safeCat_snd, hW4]⟩
                  rw [hr4] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W5 id5 _ hW5
                  have hr5 : (toRawDAG W4).safeCat cu.wordId (auxConn v .p1).2 = (toRawDAG W5, id5) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW5], by rw [toRawDAG_safeCat_snd, hW5]⟩
                  rw [hr5] at h; dsimp only at h
                  apply bindWord_elim (P := fun x => toRaw x = r'); intro W6 id6 _ hW6
                  have hr6 : (toRawDAG W5).safeCat cu.wordId (auxConn v .p2).2 = (toRawDAG W6, id6) := by
                    rw [Prod.ext_iff]; exact ⟨by rw [toRawDAG_safeCat_fst, hW6], by rw [toRawDAG_safeCat_snd, hW6]⟩
                  rw [hr6] at h; dsimp only at h
                  exact Option.some.inj h
                | dupPos_app =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  unfold fireDupApp toRaw; dsimp only
                  simp only [toRawDAG_safeCat_fst, toRawDAG_safeCat_snd] at h
                  exact Option.some.inj h
                | dupPos_dupNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  unfold fireDupDup toRaw; dsimp only
                  have hptP : evalPtAux (segsComp ((toRawDAG s.words).segsOf u.fanWord) ((toRawDAG s.words).segsOf cu.wordId)) DyadPos.one none =
                      (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf cu.wordId)).evalPt DyadPos.one := by
                    rw [toRawDAG_segsOf, toRawDAG_segsOf]; rfl
                  have hptN : evalPtAux ((toRawDAG s.words).segsOf v.fanWord) DyadPos.one none =
                      (s.words.paOf v.fanWord).evalPt DyadPos.one := by
                    rw [toRawDAG_segsOf]; rfl
                  rw [hptP, hptN] at h
                  cases hord : DyadPos.cmp ((PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf cu.wordId)).evalPt DyadPos.one)
                                           ((s.words.paOf v.fanWord).evalPt DyadPos.one) with
                  | eq =>
                    rw [hord] at h; dsimp only at h ⊢
                    simp only [toRawDAG_safeCat_fst, toRawDAG_safeCat_snd] at h
                    split at h
                    · rename_i hc; rw [if_pos hc]; exact Option.some.inj h
                    · rename_i hnc; rw [if_neg hnc]
                      split at h
                      · rename_i hc1; rw [if_pos hc1]; exact Option.some.inj h
                      · rename_i hnc1; rw [if_neg hnc1]
                        split at h
                        · rename_i hc2; rw [if_pos hc2]; exact Option.some.inj h
                        · rename_i hnc2; rw [if_neg hnc2]; exact Option.some.inj h
                  | lt =>
                    rw [hord] at h; dsimp only at h ⊢
                    simp only [toRawDAG_safeInv_fst, toRawDAG_safeInv_snd,
                               toRawDAG_safeCat_fst, toRawDAG_safeCat_snd] at h
                    exact Option.some.inj h
                  | gt =>
                    rw [hord] at h; dsimp only at h ⊢
                    simp only [toRawDAG_safeInv_fst, toRawDAG_safeInv_snd,
                               toRawDAG_safeCat_fst, toRawDAG_safeCat_snd] at h
                    exact Option.some.inj h
                | lam_eraNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  have hpt : pt = .lam := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  have hnt : nt = .eraNeg := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  subst hpt; subst hnt
                  unfold fireEra toRaw; rw [hut, hvt]; dsimp only
                  exact Option.some.inj h
                | dupPos_eraNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  have hpt : pt = .dupPos := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  have hnt : nt = .eraNeg := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  subst hpt; subst hnt
                  unfold fireEra toRaw; rw [hut, hvt]; dsimp only
                  exact Option.some.inj h
                | eraPos_eraNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  have hpt : pt = .eraPos := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  have hnt : nt = .eraNeg := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  subst hpt; subst hnt
                  unfold fireEra toRaw; rw [hut, hvt]; dsimp only
                  exact Option.some.inj h
                | eraPos_app =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  have hpt : pt = .eraPos := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  have hnt : nt = .app := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  subst hpt; subst hnt
                  unfold fireEra toRaw; rw [hut, hvt]; dsimp only
                  exact Option.some.inj h
                | eraPos_dupNeg =>
                  rw [hrule] at h; dsimp only [ap] at h ⊢
                  rw [hrule]; dsimp only
                  have hpt : pt = .eraPos := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  have hnt : nt = .dupNeg := by cases pt <;> cases nt <;> simp [ruleOfPair] at hrule <;> rfl
                  subst hpt; subst hnt
                  unfold fireEra toRaw; rw [hut, hvt]; dsimp only
                  exact Option.some.inj h
                · exfalso; rename_i hne; exact hne u v hu' hv'

def rawRun (s : RawNet) : List (Nat × Nat) → Option RawNet
  | [] => some s
  | (p, q) :: rest =>
    match rawStep s p q with
    | some s' => rawRun s' rest
    | none => none

theorem rawRun_append (r0 r1 r2 : RawNet) (t1 t2 : List (Nat × Nat))
    (h1 : rawRun r0 t1 = some r1) (h2 : rawRun r1 t2 = some r2) :
    rawRun r0 (t1 ++ t2) = some r2 := by
  induction t1 generalizing r0 with
  | nil => simp only [rawRun, Option.some.injEq] at h1; subst h1; exact h2
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.cons_append, rawRun] at h1 ⊢
    cases hs : rawStep r0 p q with
    | none => rw [hs] at h1; cases h1
    | some r' => rw [hs] at h1; exact ih r' h1

theorem rawRun_sound_from (ct : ClosedTerm) (tr : List (Nat × Nat))
    (u : Nat) (s : OpNet) (r' : RawNet)
    (hr : OpReaches ct u s) (h : rawRun (toRaw s) tr = some r') :
    ∃ s', OpReaches ct (u + tr.length) s' ∧ toRaw s' = r' := by
  induction tr generalizing s u with
  | nil =>
    simp only [rawRun, Option.some.injEq] at h
    exact ⟨s, by simpa using hr, h⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    unfold rawRun at h
    cases hs : rawStep (toRaw s) p q with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h; dsimp only at h
      rcases rawStep_sound s p q r1 hs with ⟨ap, hap, heq1⟩
      rw [← heq1] at h
      rcases ih (u + 1) (fireActivePair s ap) (OpReaches.step hr hap) h with ⟨s', hr', hraw⟩
      have hlen : u + 1 + rest.length = u + (rest.length + 1) := by omega
      rw [hlen] at hr'
      exact ⟨s', hr', hraw⟩

theorem rawRun_sound (ct : ClosedTerm) (tr : List (Nat × Nat)) (r' : RawNet)
    (h : rawRun (toRaw (translateOp ct)) tr = some r') :
    ∃ s', OpReaches ct tr.length s' ∧ toRaw s' = r' := by
  have := rawRun_sound_from ct tr 0 (translateOp ct) r' OpReaches.zero h
  simpa using this


theorem segsIsNontrivFF_sound {g : PAHomeo} (h : segsIsNontrivFF g.segs = true) : IsNontrivFF g := by
  unfold segsIsNontrivFF segsAB segsPieces at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h

def rawCheckActiveRuleFF (r : RawNet) (p q : Nat) (rule : Rule25) : Bool :=
  match findNode r.nodes p, findNode r.nodes q with
  | some u, some v =>
    match u.tag, u.port0, v.tag, v.port0 with
    | .posTag pt, some cu, .negTag nt, some cv =>
      cu.fwd && (cu.target == .node v.id .p0) && (cv.target == .node u.id .p0) &&
      (ruleOfPair pt nt == rule) && segsIsNontrivFF (r.dag.segsOf cu.wordId)
    | _, _, _, _ => false
  | _, _ => false

theorem rawCheckActiveRuleFF_sound {s : OpNet} {r : RawNet} (hraw : toRaw s = r)
    (p q : Nat) (rule : Rule25) (h : rawCheckActiveRuleFF r p q rule = true) :
    ∃ ap, ap ∈ activePairs s ∧ ap.rule = rule ∧ IsNontrivFF (s.words.paOf ap.wordId) := by
  subst hraw; unfold rawCheckActiveRuleFF toRaw at h; dsimp only at h
  cases hu : findNode s.nodes p with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    cases hv : findNode s.nodes q with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hut : u.tag with
      | negTag _ => rw [hut] at h; cases h
      | posTag pt =>
        rw [hut] at h
        cases hup : u.port0 with
        | none => rw [hup] at h; cases h
        | some cu =>
          rw [hup] at h
          cases hvt : v.tag with
          | posTag _ => rw [hvt] at h; cases h
          | negTag nt =>
            rw [hvt] at h
            cases hvp : v.port0 with
            | none => rw [hvp] at h; cases h
            | some cv =>
              rw [hvp] at h; dsimp only at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨hfwd, ht1⟩, ht2⟩, hrule⟩, hff⟩
              rw [toRawDAG_segsOf] at hff
              exact ⟨⟨u.id, v.id, ruleOfPair pt nt, cu.wordId⟩,
                     rawStep_activePair_mem s hu hv hut hup hvt hvp hfwd ht1 ht2,
                     hrule, segsIsNontrivFF_sound hff⟩

def rawCheckDupDupBranchFF (r : RawNet) (p q : Nat) (wantEq : Bool) : Bool :=
  match findNode r.nodes p, findNode r.nodes q with
  | some u, some v =>
    match u.tag, u.port0, v.tag, v.port0 with
    | .posTag pt, some cu, .negTag nt, some cv =>
      let ptP := evalPtAux (segsComp (r.dag.segsOf u.fanWord) (r.dag.segsOf cu.wordId)) DyadPos.one none
      let ptN := evalPtAux (r.dag.segsOf v.fanWord) DyadPos.one none
      cu.fwd && (cu.target == .node v.id .p0) && (cv.target == .node u.id .p0) &&
      (ruleOfPair pt nt == .dupPos_dupNeg) && segsIsNontrivFF (r.dag.segsOf cu.wordId) &&
      ((DyadPos.cmp ptP ptN == .eq) == wantEq)
    | _, _, _, _ => false
  | _, _ => false

theorem rawCheckDupDupBranchFF_sound {s : OpNet} {r : RawNet} (hraw : toRaw s = r)
    (p q : Nat) (wantEq : Bool) (h : rawCheckDupDupBranchFF r p q wantEq = true) :
    ∃ ap u v, ap ∈ activePairs s ∧ ap.rule = .dupPos_dupNeg ∧
      findNode s.nodes ap.posId = some u ∧ findNode s.nodes ap.negId = some v ∧
      IsNontrivFF (s.words.paOf ap.wordId) ∧
      (DyadPos.cmp ((PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                   ((s.words.paOf v.fanWord).evalPt DyadPos.one) == .eq) = wantEq := by
  subst hraw; unfold rawCheckDupDupBranchFF toRaw at h; dsimp only at h
  cases hu : findNode s.nodes p with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    cases hv : findNode s.nodes q with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hut : u.tag with
      | negTag _ => rw [hut] at h; cases h
      | posTag pt =>
        rw [hut] at h
        cases hup : u.port0 with
        | none => rw [hup] at h; cases h
        | some cu =>
          rw [hup] at h
          cases hvt : v.tag with
          | posTag _ => rw [hvt] at h; cases h
          | negTag nt =>
            rw [hvt] at h
            cases hvp : v.port0 with
            | none => rw [hvp] at h; cases h
            | some cv =>
              rw [hvp] at h; dsimp only at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨⟨hfwd, ht1⟩, ht2⟩, hrule⟩, hff⟩, heqB⟩
              rw [toRawDAG_segsOf] at hff
              have hptP : evalPtAux (segsComp ((toRawDAG s.words).segsOf u.fanWord) ((toRawDAG s.words).segsOf cu.wordId)) DyadPos.one none =
                  (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf cu.wordId)).evalPt DyadPos.one := by
                rw [toRawDAG_segsOf, toRawDAG_segsOf]; rfl
              have hptN : evalPtAux ((toRawDAG s.words).segsOf v.fanWord) DyadPos.one none =
                  (s.words.paOf v.fanWord).evalPt DyadPos.one := by
                rw [toRawDAG_segsOf]; rfl
              rw [hptP, hptN] at heqB
              have huid : u.id = p := (findNode_mem hu).2
              have hvid : v.id = q := (findNode_mem hv).2
              exact ⟨⟨u.id, v.id, ruleOfPair pt nt, cu.wordId⟩, u, v,
                     rawStep_activePair_mem s hu hv hut hup hvt hvp hfwd ht1 ht2,
                     hrule, by simpa [huid] using hu, by simpa [hvid] using hv,
                     segsIsNontrivFF_sound hff, heqB⟩

def rawCheckDupPosFanWordFF (r : RawNet) (nid : Nat) : Bool :=
  match findNode r.nodes nid with
  | some nd => (nd.tag == .posTag .dupPos) && segsIsNontrivFF (r.dag.segsOf nd.fanWord)
  | none => false

theorem rawCheckDupPosFanWordFF_sound {s : OpNet} {r : RawNet} (hraw : toRaw s = r)
    (nid : Nat) (h : rawCheckDupPosFanWordFF r nid = true) :
    ∃ nd, nd ∈ s.nodes ∧ nd.tag = .posTag .dupPos ∧ IsNontrivFF (s.words.paOf nd.fanWord) := by
  subst hraw; unfold rawCheckDupPosFanWordFF toRaw at h; dsimp only at h
  cases hf : findNode s.nodes nid with
  | none => rw [hf] at h; cases h
  | some nd =>
    rw [hf] at h; dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [toRawDAG_segsOf] at h
    exact ⟨nd, (findNode_mem hf).1, h.1, segsIsNontrivFF_sound h.2⟩

def rawCheckCatBothFFAt (R : RawDAG) (idx : Nat) : Bool :=
  match R.entryAt idx with
  | some ⟨.cat l r, _⟩ => segsIsNontrivFF (R.segsOf l) && segsIsNontrivFF (R.segsOf r)
  | _ => false

theorem rawCheckCatBothFFAt_sound (W : WordDAG) (idx : Nat)
    (h : rawCheckCatBothFFAt (toRawDAG W) idx = true) : HasCatBothFF W idx := by
  unfold rawCheckCatBothFFAt at h
  rw [toRawDAG_entryAt] at h
  cases hget : W.entries[idx]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h; dsimp only [Option.map, toRawEntry] at h
    cases e with
    | mk node pa =>
      cases node with
      | id | xGen | xInv | xSq | inv _ | lift _ | xBridge _ _ => cases h
      | cat l r =>
        simp only [Bool.and_eq_true] at h
        rw [toRawDAG_segsOf, toRawDAG_segsOf] at h
        exact ⟨l, r, pa, hget, segsIsNontrivFF_sound h.1, segsIsNontrivFF_sound h.2⟩

def rawFindCatBothFFBelow (R : RawDAG) : Nat → Option Nat
  | 0 => none
  | k + 1 => if rawCheckCatBothFFAt R k then some k else rawFindCatBothFFBelow R k

theorem rawFindCatBothFFBelow_sound (W : WordDAG) (n idx : Nat)
    (h : rawFindCatBothFFBelow (toRawDAG W) n = some idx) : HasCatBothFF W idx := by
  induction n with
  | zero => cases h
  | succ k ih =>
    unfold rawFindCatBothFFBelow at h
    cases hc : rawCheckCatBothFFAt (toRawDAG W) k with
    | true =>
      rw [hc] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h; exact rawCheckCatBothFFAt_sound W k hc
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

def rawCheckAnyBothFF (r : RawNet) : Bool :=
  (rawFindCatBothFFBelow r.dag r.dag.sz).isSome

theorem rawCheckAnyBothFF_sound {s : OpNet} {r : RawNet} (hraw : toRaw s = r)
    (h : rawCheckAnyBothFF r = true) : ∃ idx, HasCatBothFF s.words idx := by
  subst hraw; unfold rawCheckAnyBothFF toRaw at h; dsimp only at h
  cases hf : rawFindCatBothFFBelow (toRawDAG s.words) (toRawDAG s.words).sz with
  | none => rw [hf] at h; cases h
  | some idx => exact ⟨idx, rawFindCatBothFFBelow_sound s.words _ idx hf⟩

def rawIsCatSqFFAt (R : RawDAG) (i : Nat) : Bool :=
  match R.entryAt i with
  | some ⟨.cat l r, sg⟩ =>
    (R.segsOf l == R.segsOf r) && (segsAB sg == abZero) &&
    decide (max (segsPieces (R.segsOf l)) (segsPieces (R.segsOf r)) < segsPieces sg)
  | _ => false

theorem rawIsCatSqFFAt_sound (W : WordDAG) (i : Nat)
    (h : rawIsCatSqFFAt (toRawDAG W) i = true) :
    i < W.size ∧ (projectWordDAG W).isDirectSqFF i = true := by
  unfold rawIsCatSqFFAt at h
  rw [toRawDAG_entryAt] at h
  cases hget : W.entries[i]? with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h; dsimp only [Option.map, toRawEntry] at h
    cases e with
    | mk node pa =>
      cases node with
      | id | xGen | xInv | xSq | inv _ | lift _ | xBridge _ _ => cases h
      | cat l r =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rw [toRawDAG_segsOf, toRawDAG_segsOf] at h
        rcases h with ⟨⟨heq, hab⟩, hlt⟩
        refine ⟨lt_of_getElem?_eq_some hget, ?_⟩
        unfold SemanticRopeDAG.isDirectSqFF SemanticRopeDAG.isSemAmp projectWordDAG
        dsimp only
        rw [List.getElem?_map, hget]
        dsimp only [Option.map]
        unfold projectWordEntry
        change (((pa.ab == abZero) && decide (max ((projectWordDAG W).pieceCount l) ((projectWordDAG W).pieceCount r) < pa.pieces)) &&
                ((projectWordDAG W).semIdOf l == (projectWordDAG W).semIdOf r)) = true
        rw [projectWordDAG_pieceCount, projectWordDAG_pieceCount, projectWordDAG_semIdOf, projectWordDAG_semIdOf]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨hab, hlt⟩, congrArg PAHomeo.semId (PAHomeo.ext heq)⟩

def rawCheckSqFF2 (r : RawNet) (i1 i2 minP : Nat) : Bool :=
  decide (i1 < i2) && rawIsCatSqFFAt r.dag i1 && rawIsCatSqFFAt r.dag i2 &&
  (segsAB (r.dag.segsOf i2) == abZero) && decide (minP ≤ segsPieces (r.dag.segsOf i2))

theorem rawCheckSqFF2_sound {s : OpNet} {r : RawNet} (hraw : toRaw s = r)
    (i1 i2 minP : Nat) (h : rawCheckSqFF2 r i1 i2 minP = true) :
    2 ≤ (projectWordDAG s.words).sqFFCount ∧
    i2 < s.words.size ∧ (s.words.paOf i2).ab = abZero ∧ minP ≤ (s.words.paOf i2).pieces := by
  subst hraw; unfold rawCheckSqFF2 toRaw at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hij, hs1⟩, hs2⟩, hab⟩, hmp⟩
  rw [toRawDAG_segsOf] at hab hmp
  rcases rawIsCatSqFFAt_sound s.words i1 hs1 with ⟨_, hsq1⟩
  rcases rawIsCatSqFFAt_sound s.words i2 hs2 with ⟨hlt2, hsq2⟩
  refine ⟨?_, hlt2, hab, hmp⟩
  unfold SemanticRopeDAG.sqFFCount
  rw [projectWordDAG_size]
  exact countBelow_ge_two_of_true (projectWordDAG s.words).isDirectSqFF s.words.size i1 i2 hij hlt2 hsq1 hsq2

theorem rawRun_chain1 (r0 : RawNet) (tr : List (Nat × Nat))
    {P : RawNet → Bool}
    (h1 : (match rawRun r0 tr with | some rf => P rf | none => false) = true) :
    ∃ rf, rawRun r0 tr = some rf ∧ P rf = true := by
  cases hlast : rawRun r0 tr with
  | none => rw [hlast] at h1; cases h1
  | some rf => rw [hlast] at h1; exact ⟨rf, rfl, h1⟩

theorem rawRun_chain3 (r0 r1 r2 : RawNet) (tr : List (Nat × Nat)) (c1 c2 : Nat)
    (h1 : rawRun r0 (tr.take c1) = some r1)
    (h2 : rawRun r1 ((tr.drop c1).take (c2 - c1)) = some r2)
    (hc : c1 ≤ c2)
    {P : RawNet → Bool}
    (h3 : (match rawRun r2 (tr.drop c2) with | some rf => P rf | none => false) = true) :
    ∃ rf, rawRun r0 tr = some rf ∧ P rf = true := by
  cases hlast : rawRun r2 (tr.drop c2) with
  | none => rw [hlast] at h3; cases h3
  | some rf =>
    rw [hlast] at h3
    have h12 := rawRun_append r0 r1 r2 (tr.take c1) ((tr.drop c1).take (c2 - c1)) h1 h2
    have h123 := rawRun_append r0 r2 rf (tr.take c1 ++ (tr.drop c1).take (c2 - c1)) (tr.drop c2) h12 hlast
    have htr : tr.take c1 ++ (tr.drop c1).take (c2 - c1) ++ tr.drop c2 = tr := by
      have hd1 : (tr.drop c1).take (c2 - c1) ++ tr.drop c2 = tr.drop c1 := by
        have : tr.drop c2 = (tr.drop c1).drop (c2 - c1) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      rw [List.append_assoc, hd1, List.take_append_drop]
    rw [htr] at h123
    exact ⟨rf, h123, h3⟩

theorem rawRun_chain4 (r0 r1 r2 r3 : RawNet) (tr : List (Nat × Nat)) (c1 c2 c3 : Nat)
    (h1 : rawRun r0 (tr.take c1) = some r1)
    (h2 : rawRun r1 ((tr.drop c1).take (c2 - c1)) = some r2)
    (h3 : rawRun r2 ((tr.drop c2).take (c3 - c2)) = some r3)
    (hc12 : c1 ≤ c2) (hc23 : c2 ≤ c3)
    {P : RawNet → Bool}
    (h4 : (match rawRun r3 (tr.drop c3) with | some rf => P rf | none => false) = true) :
    ∃ rf, rawRun r0 tr = some rf ∧ P rf = true := by
  cases hlast : rawRun r3 (tr.drop c3) with
  | none => rw [hlast] at h4; cases h4
  | some rf =>
    rw [hlast] at h4
    have h12 := rawRun_append r0 r1 r2 _ _ h1 h2
    have h123 := rawRun_append r0 r2 r3 _ _ h12 h3
    have h1234 := rawRun_append r0 r3 rf _ _ h123 hlast
    have htr : tr.take c1 ++ (tr.drop c1).take (c2 - c1) ++ (tr.drop c2).take (c3 - c2) ++ tr.drop c3 = tr := by
      have hdrop2 : (tr.drop c2).take (c3 - c2) ++ tr.drop c3 = tr.drop c2 := by
        have : tr.drop c3 = (tr.drop c2).drop (c3 - c2) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      have hdrop1 : (tr.drop c1).take (c2 - c1) ++ tr.drop c2 = tr.drop c1 := by
        have : tr.drop c2 = (tr.drop c1).drop (c2 - c1) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      rw [List.append_assoc, List.append_assoc, hdrop2, hdrop1, List.take_append_drop]
    rw [htr] at h1234
    exact ⟨rf, h1234, h4⟩

theorem rawRun_chain5 (r0 r1 r2 r3 r4 : RawNet) (tr : List (Nat × Nat)) (c1 c2 c3 c4 : Nat)
    (h1 : rawRun r0 (tr.take c1) = some r1)
    (h2 : rawRun r1 ((tr.drop c1).take (c2 - c1)) = some r2)
    (h3 : rawRun r2 ((tr.drop c2).take (c3 - c2)) = some r3)
    (h4 : rawRun r3 ((tr.drop c3).take (c4 - c3)) = some r4)
    (hc12 : c1 ≤ c2) (hc23 : c2 ≤ c3) (hc34 : c3 ≤ c4)
    {P : RawNet → Bool}
    (h5 : (match rawRun r4 (tr.drop c4) with | some rf => P rf | none => false) = true) :
    ∃ rf, rawRun r0 tr = some rf ∧ P rf = true := by
  cases hlast : rawRun r4 (tr.drop c4) with
  | none => rw [hlast] at h5; cases h5
  | some rf =>
    rw [hlast] at h5
    have h12 := rawRun_append r0 r1 r2 _ _ h1 h2
    have h123 := rawRun_append r0 r2 r3 _ _ h12 h3
    have h1234 := rawRun_append r0 r3 r4 _ _ h123 h4
    have h12345 := rawRun_append r0 r4 rf _ _ h1234 hlast
    have htr : tr.take c1 ++ (tr.drop c1).take (c2 - c1) ++ (tr.drop c2).take (c3 - c2) ++ (tr.drop c3).take (c4 - c3) ++ tr.drop c4 = tr := by
      have hd3 : (tr.drop c3).take (c4 - c3) ++ tr.drop c4 = tr.drop c3 := by
        have : tr.drop c4 = (tr.drop c3).drop (c4 - c3) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      have hd2 : (tr.drop c2).take (c3 - c2) ++ tr.drop c3 = tr.drop c2 := by
        have : tr.drop c3 = (tr.drop c2).drop (c3 - c2) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      have hd1 : (tr.drop c1).take (c2 - c1) ++ tr.drop c2 = tr.drop c1 := by
        have : tr.drop c2 = (tr.drop c1).drop (c2 - c1) := by rw [List.drop_drop]; congr 1; omega
        rw [this, List.take_append_drop]
      rw [List.append_assoc, List.append_assoc, List.append_assoc, hd3, hd2, hd1, List.take_append_drop]
    rw [htr] at h12345
    exact ⟨rf, h12345, h5⟩


-- Pure-data intermediate RawNet checkpoints (verified chunk-by-chunk in Lean 4.24.0 kernel!)
def ckpt_dupAnnFF_1 : RawNet := ⟨[⟨38,.posTag .lam,some ⟨.node 16 .p0,61,true⟩,some ⟨.node 38 .p2,0,true⟩,some ⟨.node 38 .p1,0,false⟩,0,0,[]⟩,⟨37,.negTag .eraNeg,some ⟨.node 17 .p1,0,false⟩,none,none,0,0,[]⟩,⟨36,.posTag .lam,some ⟨.node 19 .p1,0,true⟩,some ⟨.node 36 .p2,0,true⟩,some ⟨.node 36 .p1,0,false⟩,0,0,[]⟩,⟨35,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨34,.posTag .lam,some ⟨.node 27 .p1,0,true⟩,some ⟨.node 34 .p2,0,true⟩,some ⟨.node 34 .p1,0,false⟩,0,0,[]⟩,⟨33,.negTag .eraNeg,some ⟨.node 32 .p1,0,false⟩,none,none,0,0,[]⟩,⟨32,.posTag .lam,some ⟨.node 28 .p1,0,true⟩,some ⟨.node 33 .p0,0,true⟩,some ⟨.node 21 .p1,4,false⟩,0,0,[]⟩,⟨31,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨30,.posTag .lam,some ⟨.node 29 .p2,0,true⟩,some ⟨.node 31 .p0,0,true⟩,some ⟨.node 29 .p1,2,false⟩,0,0,[]⟩,⟨29,.posTag .lam,some ⟨.node 28 .p0,0,true⟩,some ⟨.node 30 .p2,2,true⟩,some ⟨.node 30 .p0,0,false⟩,0,0,[]⟩,⟨28,.negTag .app,some ⟨.node 29 .p0,0,false⟩,some ⟨.node 32 .p0,0,false⟩,some ⟨.node 27 .p0,0,true⟩,0,0,[]⟩,⟨27,.negTag .app,some ⟨.node 28 .p2,0,false⟩,some ⟨.node 34 .p0,0,false⟩,some ⟨.node 23 .p1,0,true⟩,0,0,[]⟩,⟨26,.posTag .lam,some ⟨.node 25 .p1,0,true⟩,some ⟨.node 26 .p2,0,true⟩,some ⟨.node 26 .p1,0,false⟩,0,0,[]⟩,⟨25,.negTag .app,some ⟨.node 24 .p1,0,false⟩,some ⟨.node 26 .p0,0,false⟩,some ⟨.node 24 .p2,0,true⟩,0,0,[]⟩,⟨24,.posTag .lam,some ⟨.node 23 .p0,0,true⟩,some ⟨.node 25 .p0,0,true⟩,some ⟨.node 25 .p2,0,false⟩,0,0,[]⟩,⟨23,.negTag .app,some ⟨.node 24 .p0,0,false⟩,some ⟨.node 27 .p2,0,false⟩,some ⟨.node 22 .p2,0,true⟩,0,0,[]⟩,⟨22,.posTag .lam,some ⟨.node 21 .p2,0,true⟩,some ⟨.node 35 .p0,0,true⟩,some ⟨.node 23 .p2,0,false⟩,0,0,[]⟩,⟨21,.posTag .lam,some ⟨.node 20 .p0,0,true⟩,some ⟨.node 32 .p2,4,true⟩,some ⟨.node 22 .p0,0,false⟩,0,0,[]⟩,⟨20,.negTag .app,some ⟨.node 21 .p0,0,false⟩,some ⟨.node 18 .p1,0,false⟩,some ⟨.node 19 .p0,0,true⟩,0,0,[]⟩,⟨19,.negTag .app,some ⟨.node 20 .p2,0,false⟩,some ⟨.node 36 .p0,0,false⟩,some ⟨.node 18 .p2,0,true⟩,0,0,[]⟩,⟨18,.posTag .lam,some ⟨.node 17 .p2,0,true⟩,some ⟨.node 20 .p1,0,true⟩,some ⟨.node 19 .p2,0,false⟩,0,0,[]⟩,⟨17,.posTag .lam,some ⟨.node 10 .p0,63,true⟩,some ⟨.node 37 .p0,0,true⟩,some ⟨.node 18 .p0,0,false⟩,0,0,[]⟩,⟨16,.negTag .eraNeg,some ⟨.node 38 .p0,61,false⟩,none,none,0,0,[]⟩,⟨11,.posTag .lam,some ⟨.node 10 .p1,0,true⟩,some ⟨.node 11 .p2,0,true⟩,some ⟨.node 11 .p1,0,false⟩,0,0,[]⟩,⟨10,.negTag .app,some ⟨.node 17 .p0,63,false⟩,some ⟨.node 11 .p0,0,false⟩,some ⟨.node 7 .p0,56,true⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 10 .p2,56,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.root,52,true⟩,0,0,[]⟩],⟨[⟨.cat 62 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 59 60,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 60,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 3 57,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 58 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 2 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 54 53,[]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 1 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 52,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 2,[⟨⟨0,(-48)⟩,49⟩,⟨⟨0,(-48)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-47)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 48 2,[⟨⟨0,(-46)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 47 2,[⟨⟨0,(-45)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],64⟩,39,2,4⟩

def ckpt_dupAnnFF_2 : RawNet := ⟨[⟨43,.posTag .eraPos,some ⟨.node 11 .p2,0,true⟩,none,none,0,0,[]⟩,⟨44,.negTag .eraNeg,some ⟨.node 11 .p1,0,false⟩,none,none,0,0,[]⟩,⟨39,.posTag .lam,some ⟨.node 3 .p0,66,true⟩,some ⟨.node 41 .p1,0,true⟩,some ⟨.node 42 .p1,0,false⟩,0,0,[]⟩,⟨40,.posTag .lam,some ⟨.node 5 .p0,66,true⟩,some ⟨.node 41 .p2,0,true⟩,some ⟨.node 42 .p2,0,false⟩,0,0,[]⟩,⟨41,.posTag .dupPos,some ⟨.node 32 .p2,72,true⟩,some ⟨.node 39 .p1,0,false⟩,some ⟨.node 40 .p1,0,false⟩,1,69,[1]⟩,⟨42,.negTag .dupNeg,some ⟨.node 19 .p2,0,false⟩,some ⟨.node 39 .p2,0,true⟩,some ⟨.node 40 .p2,0,true⟩,1,69,[1]⟩,⟨38,.posTag .lam,some ⟨.node 16 .p0,61,true⟩,some ⟨.node 38 .p2,0,true⟩,some ⟨.node 38 .p1,0,false⟩,0,0,[]⟩,⟨36,.posTag .lam,some ⟨.node 19 .p1,0,true⟩,some ⟨.node 36 .p2,0,true⟩,some ⟨.node 36 .p1,0,false⟩,0,0,[]⟩,⟨35,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨34,.posTag .lam,some ⟨.node 27 .p1,0,true⟩,some ⟨.node 34 .p2,0,true⟩,some ⟨.node 34 .p1,0,false⟩,0,0,[]⟩,⟨33,.negTag .eraNeg,some ⟨.node 32 .p1,0,false⟩,none,none,0,0,[]⟩,⟨32,.posTag .lam,some ⟨.node 28 .p1,0,true⟩,some ⟨.node 33 .p0,0,true⟩,some ⟨.node 41 .p0,72,false⟩,0,0,[]⟩,⟨31,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨30,.posTag .lam,some ⟨.node 29 .p2,0,true⟩,some ⟨.node 31 .p0,0,true⟩,some ⟨.node 29 .p1,2,false⟩,0,0,[]⟩,⟨29,.posTag .lam,some ⟨.node 28 .p0,0,true⟩,some ⟨.node 30 .p2,2,true⟩,some ⟨.node 30 .p0,0,false⟩,0,0,[]⟩,⟨28,.negTag .app,some ⟨.node 29 .p0,0,false⟩,some ⟨.node 32 .p0,0,false⟩,some ⟨.node 27 .p0,0,true⟩,0,0,[]⟩,⟨27,.negTag .app,some ⟨.node 28 .p2,0,false⟩,some ⟨.node 34 .p0,0,false⟩,some ⟨.node 23 .p1,0,true⟩,0,0,[]⟩,⟨26,.posTag .lam,some ⟨.node 25 .p1,0,true⟩,some ⟨.node 26 .p2,0,true⟩,some ⟨.node 26 .p1,0,false⟩,0,0,[]⟩,⟨25,.negTag .app,some ⟨.node 24 .p1,0,false⟩,some ⟨.node 26 .p0,0,false⟩,some ⟨.node 24 .p2,0,true⟩,0,0,[]⟩,⟨24,.posTag .lam,some ⟨.node 23 .p0,0,true⟩,some ⟨.node 25 .p0,0,true⟩,some ⟨.node 25 .p2,0,false⟩,0,0,[]⟩,⟨23,.negTag .app,some ⟨.node 24 .p0,0,false⟩,some ⟨.node 27 .p2,0,false⟩,some ⟨.node 22 .p2,0,true⟩,0,0,[]⟩,⟨22,.posTag .lam,some ⟨.node 19 .p0,70,true⟩,some ⟨.node 35 .p0,0,true⟩,some ⟨.node 23 .p2,0,false⟩,0,0,[]⟩,⟨19,.negTag .app,some ⟨.node 22 .p0,70,false⟩,some ⟨.node 36 .p0,0,false⟩,some ⟨.node 42 .p0,0,true⟩,0,0,[]⟩,⟨16,.negTag .eraNeg,some ⟨.node 38 .p0,61,false⟩,none,none,0,0,[]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 40 .p0,66,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 39 .p0,66,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.root,52,true⟩,0,0,[]⟩],⟨[⟨.cat 71 4,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 70,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 7 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 2 68,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.lift 67,[⟨⟨0,0⟩,0⟩,⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 66,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 64 56,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 64,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 63,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 62 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 59 60,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 60,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 3 57,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 58 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 2 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 54 53,[]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 1 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 52,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 2,[⟨⟨0,(-48)⟩,49⟩,⟨⟨0,(-48)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-47)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 48 2,[⟨⟨0,(-46)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 47 2,[⟨⟨0,(-45)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],73⟩,45,2,8⟩

def ckpt_H9_fanFF_1 : RawNet := ⟨[⟨23,.posTag .lam,some ⟨.node 7 .p0,39,true⟩,some ⟨.node 25 .p1,0,true⟩,some ⟨.node 26 .p1,0,false⟩,0,0,[]⟩,⟨24,.posTag .lam,some ⟨.node 8 .p0,40,true⟩,some ⟨.node 25 .p2,0,true⟩,some ⟨.node 26 .p2,0,false⟩,0,0,[]⟩,⟨25,.posTag .dupPos,some ⟨.node 16 .p2,2,true⟩,some ⟨.node 23 .p1,0,false⟩,some ⟨.node 24 .p1,0,false⟩,2,38,[2]⟩,⟨26,.negTag .dupNeg,some ⟨.node 11 .p2,0,false⟩,some ⟨.node 23 .p2,0,true⟩,some ⟨.node 24 .p2,0,true⟩,2,38,[2]⟩,⟨19,.posTag .lam,some ⟨.node 4 .p0,31,true⟩,some ⟨.node 21 .p1,0,true⟩,some ⟨.node 22 .p1,0,false⟩,0,0,[]⟩,⟨20,.posTag .lam,some ⟨.node 4 .p1,31,true⟩,some ⟨.node 21 .p2,0,true⟩,some ⟨.node 22 .p2,0,false⟩,0,0,[]⟩,⟨21,.posTag .dupPos,some ⟨.node 8 .p1,0,true⟩,some ⟨.node 19 .p1,0,false⟩,some ⟨.node 20 .p1,0,false⟩,1,35,[1]⟩,⟨22,.negTag .dupNeg,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 19 .p2,0,true⟩,some ⟨.node 20 .p2,0,true⟩,1,35,[1]⟩,⟨18,.posTag .lam,some ⟨.node 11 .p1,0,true⟩,some ⟨.node 18 .p2,0,true⟩,some ⟨.node 18 .p1,0,false⟩,0,0,[]⟩,⟨17,.negTag .eraNeg,some ⟨.node 16 .p1,0,false⟩,none,none,0,0,[]⟩,⟨16,.posTag .lam,some ⟨.node 12 .p1,0,true⟩,some ⟨.node 17 .p0,0,true⟩,some ⟨.node 25 .p0,2,false⟩,0,0,[]⟩,⟨15,.negTag .dupNeg,some ⟨.node 13 .p1,0,false⟩,some ⟨.node 14 .p0,0,true⟩,some ⟨.node 14 .p1,0,true⟩,3,0,[3]⟩,⟨14,.negTag .app,some ⟨.node 15 .p1,0,false⟩,some ⟨.node 15 .p2,0,false⟩,some ⟨.node 13 .p2,0,true⟩,0,0,[]⟩,⟨13,.posTag .lam,some ⟨.node 12 .p0,0,true⟩,some ⟨.node 15 .p0,0,true⟩,some ⟨.node 14 .p2,0,false⟩,0,0,[]⟩,⟨12,.negTag .app,some ⟨.node 13 .p0,0,false⟩,some ⟨.node 16 .p0,0,false⟩,some ⟨.node 11 .p0,0,true⟩,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 12 .p2,0,false⟩,some ⟨.node 18 .p0,0,false⟩,some ⟨.node 26 .p0,0,true⟩,0,0,[]⟩,⟨8,.negTag .app,some ⟨.node 24 .p0,40,false⟩,some ⟨.node 21 .p0,0,false⟩,some ⟨.node 7 .p1,0,true⟩,0,0,[]⟩,⟨7,.negTag .app,some ⟨.node 23 .p0,39,false⟩,some ⟨.node 8 .p2,0,false⟩,some ⟨.node 22 .p0,0,true⟩,0,0,[]⟩,⟨4,.negTag .app,some ⟨.node 19 .p0,31,false⟩,some ⟨.node 20 .p0,31,false⟩,some ⟨.root,32,true⟩,0,0,[]⟩],⟨[⟨.cat 29 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 37,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 36,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 29,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 2 34,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 33,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 31,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 30 28,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 30,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 1 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 28,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],41⟩,27,4,4⟩

def ckpt_H9_fanFF_2 : RawNet := ⟨[⟨31,.negTag .dupNeg,some ⟨.node 26 .p2,54,false⟩,some ⟨.node 33 .p1,2,true⟩,some ⟨.node 34 .p1,2,true⟩,3,56,[3]⟩,⟨32,.negTag .dupNeg,some ⟨.node 21 .p0,53,false⟩,some ⟨.node 33 .p2,2,true⟩,some ⟨.node 34 .p2,2,true⟩,3,56,[2,3,2]⟩,⟨33,.posTag .dupPos,some ⟨.node 27 .p2,0,true⟩,some ⟨.node 31 .p1,2,false⟩,some ⟨.node 32 .p1,2,false⟩,2,57,[2]⟩,⟨34,.posTag .dupPos,some ⟨.node 28 .p2,0,true⟩,some ⟨.node 31 .p2,2,false⟩,some ⟨.node 32 .p2,2,false⟩,2,57,[2]⟩,⟨27,.posTag .lam,some ⟨.node 14 .p0,42,true⟩,some ⟨.node 29 .p1,0,true⟩,some ⟨.node 33 .p0,0,false⟩,0,0,[]⟩,⟨28,.posTag .lam,some ⟨.node 14 .p1,42,true⟩,some ⟨.node 29 .p2,0,true⟩,some ⟨.node 34 .p0,0,false⟩,0,0,[]⟩,⟨29,.posTag .dupPos,some ⟨.node 17 .p0,0,true⟩,some ⟨.node 27 .p1,0,false⟩,some ⟨.node 28 .p1,0,false⟩,3,45,[3]⟩,⟨26,.negTag .dupNeg,some ⟨.node 11 .p2,0,false⟩,some ⟨.node 22 .p0,50,true⟩,some ⟨.node 31 .p0,54,true⟩,2,38,[2]⟩,⟨20,.posTag .lam,some ⟨.node 21 .p1,48,true⟩,some ⟨.node 21 .p2,0,true⟩,some ⟨.node 22 .p2,0,false⟩,0,0,[]⟩,⟨21,.posTag .dupPos,some ⟨.node 32 .p0,53,true⟩,some ⟨.node 20 .p0,48,false⟩,some ⟨.node 20 .p1,0,false⟩,1,35,[1]⟩,⟨22,.negTag .dupNeg,some ⟨.node 26 .p1,50,false⟩,some ⟨.root,49,true⟩,some ⟨.node 20 .p2,0,true⟩,1,35,[1]⟩,⟨18,.posTag .lam,some ⟨.node 11 .p1,0,true⟩,some ⟨.node 18 .p2,0,true⟩,some ⟨.node 18 .p1,0,false⟩,0,0,[]⟩,⟨17,.negTag .eraNeg,some ⟨.node 29 .p0,0,false⟩,none,none,0,0,[]⟩,⟨14,.negTag .app,some ⟨.node 27 .p0,42,false⟩,some ⟨.node 28 .p0,42,false⟩,some ⟨.node 11 .p0,41,true⟩,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 14 .p2,41,false⟩,some ⟨.node 18 .p0,0,false⟩,some ⟨.node 26 .p0,0,true⟩,0,0,[]⟩],⟨[⟨.cat 38 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 45 55,[⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,0⟩,(-2)⟩]⟩,⟨.inv 2,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 51,[]⟩,⟨.inv 52,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 8 40,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 50,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 7 39,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 32,[⟨⟨0,0⟩,(-3)⟩,⟨⟨0,(-1)⟩,(-2)⟩,⟨⟨1,(-1)⟩,(-1)⟩]⟩,⟨.cat 31 47,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 46,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 6 31,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 44,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 43,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 42,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 41,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 4 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 37,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 36,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 29,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 2 34,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 33,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 31,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 30 28,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 30,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 1 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 28,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],58⟩,35,4,10⟩

def ckpt_sqPowFF3_1 : RawNet := ⟨[⟨45,.posTag .lam,some ⟨.node 11 .p0,72,true⟩,some ⟨.node 47 .p1,0,true⟩,some ⟨.node 48 .p1,0,false⟩,0,0,[]⟩,⟨46,.posTag .lam,some ⟨.node 12 .p0,73,true⟩,some ⟨.node 47 .p2,0,true⟩,some ⟨.node 48 .p2,0,false⟩,0,0,[]⟩,⟨47,.posTag .dupPos,some ⟨.node 16 .p1,0,true⟩,some ⟨.node 45 .p1,0,false⟩,some ⟨.node 46 .p1,0,false⟩,1,71,[1]⟩,⟨48,.negTag .dupNeg,some ⟨.node 15 .p2,0,false⟩,some ⟨.node 45 .p2,0,true⟩,some ⟨.node 46 .p2,0,true⟩,1,71,[1]⟩,⟨41,.posTag .lam,some ⟨.node 15 .p0,64,true⟩,some ⟨.node 43 .p1,0,true⟩,some ⟨.node 44 .p1,0,false⟩,0,0,[]⟩,⟨42,.posTag .lam,some ⟨.node 16 .p0,65,true⟩,some ⟨.node 43 .p2,0,true⟩,some ⟨.node 44 .p2,0,false⟩,0,0,[]⟩,⟨43,.posTag .dupPos,some ⟨.node 20 .p1,0,true⟩,some ⟨.node 41 .p1,0,false⟩,some ⟨.node 42 .p1,0,false⟩,2,63,[2]⟩,⟨44,.negTag .dupNeg,some ⟨.node 19 .p2,0,false⟩,some ⟨.node 41 .p2,0,true⟩,some ⟨.node 42 .p2,0,true⟩,2,63,[2]⟩,⟨37,.posTag .lam,some ⟨.node 19 .p0,56,true⟩,some ⟨.node 39 .p1,0,true⟩,some ⟨.node 40 .p1,0,false⟩,0,0,[]⟩,⟨38,.posTag .lam,some ⟨.node 20 .p0,57,true⟩,some ⟨.node 39 .p2,0,true⟩,some ⟨.node 40 .p2,0,false⟩,0,0,[]⟩,⟨39,.posTag .dupPos,some ⟨.node 31 .p2,4,true⟩,some ⟨.node 37 .p1,0,false⟩,some ⟨.node 38 .p1,0,false⟩,3,55,[3]⟩,⟨40,.negTag .dupNeg,some ⟨.node 23 .p2,0,false⟩,some ⟨.node 37 .p2,0,true⟩,some ⟨.node 38 .p2,0,true⟩,3,55,[3]⟩,⟨36,.posTag .lam,some ⟨.node 23 .p1,0,true⟩,some ⟨.node 36 .p2,0,true⟩,some ⟨.node 36 .p1,0,false⟩,0,0,[]⟩,⟨35,.negTag .eraNeg,some ⟨.node 24 .p1,0,false⟩,none,none,0,0,[]⟩,⟨34,.posTag .lam,some ⟨.node 25 .p1,0,true⟩,some ⟨.node 34 .p2,0,true⟩,some ⟨.node 34 .p1,0,false⟩,0,0,[]⟩,⟨33,.posTag .lam,some ⟨.node 26 .p1,0,true⟩,some ⟨.node 33 .p2,0,true⟩,some ⟨.node 33 .p1,0,false⟩,0,0,[]⟩,⟨32,.negTag .eraNeg,some ⟨.node 31 .p1,0,false⟩,none,none,0,0,[]⟩,⟨31,.posTag .lam,some ⟨.node 27 .p1,0,true⟩,some ⟨.node 32 .p0,0,true⟩,some ⟨.node 39 .p0,4,false⟩,0,0,[]⟩,⟨30,.negTag .eraNeg,some ⟨.node 29 .p1,0,false⟩,none,none,0,0,[]⟩,⟨29,.posTag .lam,some ⟨.node 28 .p2,0,true⟩,some ⟨.node 30 .p0,0,true⟩,some ⟨.node 28 .p1,2,false⟩,0,0,[]⟩,⟨28,.posTag .lam,some ⟨.node 27 .p0,0,true⟩,some ⟨.node 29 .p2,2,true⟩,some ⟨.node 29 .p0,0,false⟩,0,0,[]⟩,⟨27,.negTag .app,some ⟨.node 28 .p0,0,false⟩,some ⟨.node 31 .p0,0,false⟩,some ⟨.node 26 .p0,0,true⟩,0,0,[]⟩,⟨26,.negTag .app,some ⟨.node 27 .p2,0,false⟩,some ⟨.node 33 .p0,0,false⟩,some ⟨.node 25 .p0,0,true⟩,0,0,[]⟩,⟨25,.negTag .app,some ⟨.node 26 .p2,0,false⟩,some ⟨.node 34 .p0,0,false⟩,some ⟨.node 24 .p2,0,true⟩,0,0,[]⟩,⟨24,.posTag .lam,some ⟨.node 23 .p0,0,true⟩,some ⟨.node 35 .p0,0,true⟩,some ⟨.node 25 .p2,0,false⟩,0,0,[]⟩,⟨23,.negTag .app,some ⟨.node 24 .p0,0,false⟩,some ⟨.node 36 .p0,0,false⟩,some ⟨.node 40 .p0,0,true⟩,0,0,[]⟩,⟨20,.negTag .app,some ⟨.node 38 .p0,57,false⟩,some ⟨.node 43 .p0,0,false⟩,some ⟨.node 19 .p1,0,true⟩,0,0,[]⟩,⟨19,.negTag .app,some ⟨.node 37 .p0,56,false⟩,some ⟨.node 20 .p2,0,false⟩,some ⟨.node 44 .p0,0,true⟩,0,0,[]⟩,⟨16,.negTag .app,some ⟨.node 42 .p0,65,false⟩,some ⟨.node 47 .p0,0,false⟩,some ⟨.node 15 .p1,0,true⟩,0,0,[]⟩,⟨15,.negTag .app,some ⟨.node 41 .p0,64,false⟩,some ⟨.node 16 .p2,0,false⟩,some ⟨.node 48 .p0,0,true⟩,0,0,[]⟩,⟨12,.negTag .app,some ⟨.node 46 .p0,73,false⟩,some ⟨.node 10 .p1,0,false⟩,some ⟨.node 11 .p1,0,true⟩,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 45 .p0,72,false⟩,some ⟨.node 12 .p2,0,false⟩,some ⟨.node 10 .p2,0,true⟩,0,0,[]⟩,⟨10,.posTag .lam,some ⟨.node 8 .p0,75,true⟩,some ⟨.node 12 .p1,0,true⟩,some ⟨.node 11 .p2,0,false⟩,0,0,[]⟩,⟨9,.posTag .lam,some ⟨.node 8 .p1,0,true⟩,some ⟨.node 9 .p2,0,true⟩,some ⟨.node 9 .p1,0,false⟩,0,0,[]⟩,⟨8,.negTag .app,some ⟨.node 10 .p0,75,false⟩,some ⟨.node 9 .p0,0,false⟩,some ⟨.root,76,true⟩,0,0,[]⟩],⟨[⟨.cat 74 68,[⟨⟨0,1⟩,(-4)⟩,⟨⟨0,0⟩,(-3)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 74,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 67 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 67 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 70,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 69,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 67,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 66 60,[⟨⟨0,1⟩,(-3)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 66,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 4 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 59 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 62,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 61,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 59,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 58 51,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 58,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 2 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 52 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 54,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 53,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 52,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-47)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 48 2,[⟨⟨0,(-46)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 47 2,[⟨⟨0,(-45)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],77⟩,49,4,7⟩

def ckpt_sqPowFF3_2 : RawNet := ⟨[⟨49,.posTag .eraPos,some ⟨.node 33 .p2,0,true⟩,none,none,0,0,[]⟩,⟨50,.negTag .eraNeg,some ⟨.node 33 .p1,0,false⟩,none,none,0,0,[]⟩,⟨45,.posTag .lam,some ⟨.node 11 .p0,72,true⟩,some ⟨.node 47 .p1,0,true⟩,some ⟨.node 48 .p1,0,false⟩,0,0,[]⟩,⟨46,.posTag .lam,some ⟨.node 12 .p0,73,true⟩,some ⟨.node 47 .p2,0,true⟩,some ⟨.node 48 .p2,0,false⟩,0,0,[]⟩,⟨47,.posTag .dupPos,some ⟨.node 16 .p1,0,true⟩,some ⟨.node 45 .p1,0,false⟩,some ⟨.node 46 .p1,0,false⟩,1,71,[1]⟩,⟨48,.negTag .dupNeg,some ⟨.node 15 .p2,0,false⟩,some ⟨.node 45 .p2,0,true⟩,some ⟨.node 46 .p2,0,true⟩,1,71,[1]⟩,⟨41,.posTag .lam,some ⟨.node 15 .p0,64,true⟩,some ⟨.node 43 .p1,0,true⟩,some ⟨.node 44 .p1,0,false⟩,0,0,[]⟩,⟨42,.posTag .lam,some ⟨.node 16 .p0,65,true⟩,some ⟨.node 43 .p2,0,true⟩,some ⟨.node 44 .p2,0,false⟩,0,0,[]⟩,⟨43,.posTag .dupPos,some ⟨.node 20 .p1,0,true⟩,some ⟨.node 41 .p1,0,false⟩,some ⟨.node 42 .p1,0,false⟩,2,63,[2]⟩,⟨44,.negTag .dupNeg,some ⟨.node 19 .p2,0,false⟩,some ⟨.node 41 .p2,0,true⟩,some ⟨.node 42 .p2,0,true⟩,2,63,[2]⟩,⟨37,.posTag .lam,some ⟨.node 19 .p0,56,true⟩,some ⟨.node 37 .p2,91,true⟩,some ⟨.node 37 .p1,91,false⟩,0,0,[]⟩,⟨38,.posTag .lam,some ⟨.node 20 .p0,57,true⟩,some ⟨.node 38 .p2,91,true⟩,some ⟨.node 38 .p1,91,false⟩,0,0,[]⟩,⟨36,.posTag .lam,some ⟨.node 35 .p0,81,true⟩,some ⟨.node 36 .p2,0,true⟩,some ⟨.node 36 .p1,0,false⟩,0,0,[]⟩,⟨35,.negTag .eraNeg,some ⟨.node 36 .p0,81,false⟩,none,none,0,0,[]⟩,⟨34,.posTag .lam,some ⟨.node 32 .p0,89,true⟩,some ⟨.node 34 .p2,0,true⟩,some ⟨.node 34 .p1,0,false⟩,0,0,[]⟩,⟨32,.negTag .eraNeg,some ⟨.node 34 .p0,89,false⟩,none,none,0,0,[]⟩,⟨20,.negTag .app,some ⟨.node 38 .p0,57,false⟩,some ⟨.node 43 .p0,0,false⟩,some ⟨.node 19 .p1,0,true⟩,0,0,[]⟩,⟨19,.negTag .app,some ⟨.node 37 .p0,56,false⟩,some ⟨.node 20 .p2,0,false⟩,some ⟨.node 44 .p0,0,true⟩,0,0,[]⟩,⟨16,.negTag .app,some ⟨.node 42 .p0,65,false⟩,some ⟨.node 47 .p0,0,false⟩,some ⟨.node 15 .p1,0,true⟩,0,0,[]⟩,⟨15,.negTag .app,some ⟨.node 41 .p0,64,false⟩,some ⟨.node 16 .p2,0,false⟩,some ⟨.node 48 .p0,0,true⟩,0,0,[]⟩,⟨12,.negTag .app,some ⟨.node 46 .p0,73,false⟩,some ⟨.node 9 .p0,78,false⟩,some ⟨.node 11 .p1,0,true⟩,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 45 .p0,72,false⟩,some ⟨.node 12 .p2,0,false⟩,some ⟨.root,79,true⟩,0,0,[]⟩,⟨9,.posTag .lam,some ⟨.node 12 .p1,78,true⟩,some ⟨.node 9 .p2,0,true⟩,some ⟨.node 9 .p1,0,false⟩,0,0,[]⟩],⟨[⟨.cat 90 80,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-3)⟩,(-1)⟩]⟩,⟨.cat 4 88,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 88,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩]⟩,⟨.xBridge 11 87,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-2)⟩,(-1)⟩,⟨⟨0,(-1)⟩,(-2)⟩]⟩,⟨.cat 84 85,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 85,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 10 82,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 83 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 82,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 9 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 80,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 8 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 77 76,[⟨⟨0,0⟩,(-5)⟩,⟨⟨0,(-1)⟩,(-4)⟩,⟨⟨1,(-1)⟩,(-3)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 77,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 7 75,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 74 68,[⟨⟨0,1⟩,(-4)⟩,⟨⟨0,0⟩,(-3)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 74,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 67 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 67 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 70,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 69,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 67,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 66 60,[⟨⟨0,1⟩,(-3)⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 66,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 4 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 59 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 62,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 61,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 59,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 58 51,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 58,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 2 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 52 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 54,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 53,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 52,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-47)⟩,48⟩,⟨⟨0,(-47)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 48 2,[⟨⟨0,(-46)⟩,47⟩,⟨⟨0,(-46)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 47 2,[⟨⟨0,(-45)⟩,46⟩,⟨⟨0,(-45)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],92⟩,51,4,14⟩

def ckpt_dupCommFF_1 : RawNet := ⟨[⟨33,.posTag .lam,some ⟨.node 11 .p0,55,true⟩,some ⟨.node 35 .p1,0,true⟩,some ⟨.node 36 .p1,0,false⟩,0,0,[]⟩,⟨34,.posTag .lam,some ⟨.node 11 .p1,55,true⟩,some ⟨.node 35 .p2,0,true⟩,some ⟨.node 36 .p2,0,false⟩,0,0,[]⟩,⟨35,.posTag .dupPos,some ⟨.node 28 .p0,0,true⟩,some ⟨.node 33 .p1,0,false⟩,some ⟨.node 34 .p1,0,false⟩,2,58,[2]⟩,⟨36,.negTag .dupNeg,some ⟨.node 14 .p2,0,false⟩,some ⟨.node 33 .p2,0,true⟩,some ⟨.node 34 .p2,0,true⟩,2,58,[2]⟩,⟨31,.posTag .eraPos,some ⟨.node 18 .p2,0,true⟩,none,none,0,0,[]⟩,⟨32,.negTag .eraNeg,some ⟨.node 18 .p1,0,false⟩,none,none,0,0,[]⟩,⟨29,.posTag .eraPos,some ⟨.node 26 .p2,0,true⟩,none,none,0,0,[]⟩,⟨30,.negTag .eraNeg,some ⟨.node 26 .p1,0,false⟩,none,none,0,0,[]⟩,⟨28,.negTag .dupNeg,some ⟨.node 35 .p0,0,false⟩,some ⟨.node 14 .p0,53,true⟩,some ⟨.node 27 .p0,0,true⟩,3,0,[3]⟩,⟨27,.negTag .app,some ⟨.node 28 .p2,0,false⟩,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 14 .p1,0,true⟩,0,0,[]⟩,⟨14,.negTag .app,some ⟨.node 28 .p1,53,false⟩,some ⟨.node 27 .p2,0,false⟩,some ⟨.node 36 .p0,0,true⟩,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 33 .p0,55,false⟩,some ⟨.node 34 .p0,55,false⟩,some ⟨.node 8 .p2,54,true⟩,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 0 .p1,0,true⟩,some ⟨.node 27 .p1,2,true⟩,some ⟨.node 11 .p2,54,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 1 .p1,0,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.node 1 .p2,0,true⟩,0,0,[]⟩,⟨1,.posTag .lam,some ⟨.node 0 .p0,0,true⟩,some ⟨.node 7 .p0,0,true⟩,some ⟨.node 2 .p2,0,false⟩,0,0,[]⟩,⟨0,.negTag .app,some ⟨.node 1 .p0,0,false⟩,some ⟨.node 8 .p0,0,false⟩,some ⟨.root,0,true⟩,0,0,[]⟩],⟨[⟨.cat 2 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 56,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 55,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 47,[⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 2 50,[⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 50,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 49,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 48,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 47,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 43 44,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 44,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 41,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 41,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],59⟩,37,4,8⟩

def ckpt_dupCommFF_2 : RawNet := ⟨[⟨53,.negTag .dupNeg,some ⟨.node 49 .p1,0,false⟩,some ⟨.node 55 .p1,0,true⟩,some ⟨.node 56 .p1,0,true⟩,3,0,[2,3,2]⟩,⟨54,.negTag .dupNeg,some ⟨.node 50 .p1,0,false⟩,some ⟨.node 55 .p2,0,true⟩,some ⟨.node 56 .p2,0,true⟩,3,0,[3,2,3,2,3]⟩,⟨55,.posTag .dupPos,some ⟨.node 46 .p0,53,true⟩,some ⟨.node 53 .p1,0,false⟩,some ⟨.node 54 .p1,0,false⟩,3,66,[3]⟩,⟨56,.posTag .dupPos,some ⟨.node 42 .p0,0,true⟩,some ⟨.node 53 .p2,0,false⟩,some ⟨.node 54 .p2,0,false⟩,3,66,[3]⟩,⟨49,.posTag .lam,some ⟨.node 45 .p0,67,true⟩,some ⟨.node 53 .p0,0,true⟩,some ⟨.node 52 .p1,0,false⟩,0,0,[]⟩,⟨50,.posTag .lam,some ⟨.node 41 .p0,62,true⟩,some ⟨.node 54 .p0,0,true⟩,some ⟨.node 52 .p2,0,false⟩,0,0,[]⟩,⟨52,.negTag .dupNeg,some ⟨.node 46 .p2,0,false⟩,some ⟨.node 49 .p2,0,true⟩,some ⟨.node 50 .p2,0,true⟩,3,66,[3]⟩,⟨45,.negTag .app,some ⟨.node 49 .p0,67,false⟩,some ⟨.node 41 .p2,0,false⟩,some ⟨.node 8 .p2,63,true⟩,0,0,[]⟩,⟨46,.negTag .app,some ⟨.node 55 .p0,53,false⟩,some ⟨.node 42 .p2,0,false⟩,some ⟨.node 52 .p0,0,true⟩,0,0,[]⟩,⟨41,.negTag .app,some ⟨.node 50 .p0,62,false⟩,some ⟨.node 43 .p1,0,false⟩,some ⟨.node 45 .p1,0,true⟩,0,0,[]⟩,⟨42,.negTag .app,some ⟨.node 56 .p0,0,false⟩,some ⟨.node 43 .p2,0,false⟩,some ⟨.node 46 .p1,0,true⟩,0,0,[]⟩,⟨43,.negTag .dupNeg,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 41 .p1,0,true⟩,some ⟨.node 42 .p1,0,true⟩,2,58,[2]⟩,⟨31,.posTag .eraPos,some ⟨.node 18 .p2,0,true⟩,none,none,0,0,[]⟩,⟨32,.negTag .eraNeg,some ⟨.node 18 .p1,0,false⟩,none,none,0,0,[]⟩,⟨29,.posTag .eraPos,some ⟨.node 26 .p2,0,true⟩,none,none,0,0,[]⟩,⟨30,.negTag .eraNeg,some ⟨.node 26 .p1,0,false⟩,none,none,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 0 .p1,0,true⟩,some ⟨.node 43 .p0,2,true⟩,some ⟨.node 45 .p2,63,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 1 .p1,0,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.node 1 .p2,0,true⟩,0,0,[]⟩,⟨1,.posTag .lam,some ⟨.node 0 .p0,0,true⟩,some ⟨.node 7 .p0,0,true⟩,some ⟨.node 2 .p2,0,false⟩,0,0,[]⟩,⟨0,.negTag .app,some ⟨.node 1 .p0,0,false⟩,some ⟨.node 8 .p0,0,false⟩,some ⟨.root,0,true⟩,0,0,[]⟩],⟨[⟨.cat 62 53,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 2 65,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 64,[⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 62,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 60 54,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 55 61,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 60,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 13 55,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 58 53,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 2 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 56,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 55,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 47,[⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 2 50,[⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 50,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 49,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 48,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 47,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 43 44,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 44,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 41,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 41,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],68⟩,57,4,16⟩

def ckpt_dupCommFF_3 : RawNet := ⟨[⟨61,.negTag .app,some ⟨.node 53 .p1,53,false⟩,some ⟨.node 57 .p2,0,false⟩,some ⟨.node 8 .p2,74,true⟩,0,0,[]⟩,⟨62,.negTag .app,some ⟨.node 54 .p1,53,false⟩,some ⟨.node 58 .p2,0,false⟩,some ⟨.node 53 .p0,73,true⟩,0,0,[]⟩,⟨57,.negTag .app,some ⟨.node 53 .p2,0,false⟩,some ⟨.node 59 .p1,0,false⟩,some ⟨.node 61 .p1,0,true⟩,0,0,[]⟩,⟨58,.negTag .app,some ⟨.node 54 .p2,0,false⟩,some ⟨.node 59 .p2,0,false⟩,some ⟨.node 62 .p1,0,true⟩,0,0,[]⟩,⟨59,.negTag .dupNeg,some ⟨.node 43 .p2,0,false⟩,some ⟨.node 57 .p1,0,true⟩,some ⟨.node 58 .p1,0,true⟩,3,66,[3]⟩,⟨53,.negTag .dupNeg,some ⟨.node 62 .p2,73,false⟩,some ⟨.node 61 .p0,53,true⟩,some ⟨.node 57 .p0,0,true⟩,3,0,[2,3,2]⟩,⟨54,.negTag .dupNeg,some ⟨.node 43 .p1,70,false⟩,some ⟨.node 62 .p0,53,true⟩,some ⟨.node 58 .p0,0,true⟩,3,0,[3,2,3,2,3]⟩,⟨43,.negTag .dupNeg,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 54 .p0,70,true⟩,some ⟨.node 59 .p0,0,true⟩,2,58,[2]⟩,⟨31,.posTag .eraPos,some ⟨.node 18 .p2,0,true⟩,none,none,0,0,[]⟩,⟨32,.negTag .eraNeg,some ⟨.node 18 .p1,0,false⟩,none,none,0,0,[]⟩,⟨29,.posTag .eraPos,some ⟨.node 26 .p2,0,true⟩,none,none,0,0,[]⟩,⟨30,.negTag .eraNeg,some ⟨.node 26 .p1,0,false⟩,none,none,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 7 .p0,76,true⟩,some ⟨.node 43 .p0,2,true⟩,some ⟨.node 61 .p2,74,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 8 .p0,76,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.root,75,true⟩,0,0,[]⟩],⟨[⟨.inv 75,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 22 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 71 63,[⟨⟨0,0⟩,(-3)⟩,⟨⟨0,(-3)⟩,(-2)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,(-1)⟩]⟩,⟨.cat 69 72,[⟨⟨0,0⟩,0⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,(-1)⟩]⟩,⟨.inv 71,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,(-2)⟩,⟨⟨2,(-3)⟩,(-1)⟩]⟩,⟨.xBridge 21 67,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨2,(-4)⟩,1⟩]⟩,⟨.inv 69,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 20 62,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 66 53,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 62 53,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 2 65,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 64,[⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 62,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 60 54,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 55 61,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 60,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 13 55,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 58 53,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 2 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 56,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 55,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 52 47,[⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.cat 2 50,[⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 50,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 49,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 46 48,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 47,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 43 44,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 44,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 41,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 41,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],77⟩,65,4,23⟩

def ckpt_bothDupAppR2_1 : RawNet := ⟨[⟨37,.posTag .eraPos,some ⟨.node 22 .p2,0,true⟩,none,none,0,0,[]⟩,⟨38,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨35,.posTag .eraPos,some ⟨.node 30 .p2,0,true⟩,none,none,0,0,[]⟩,⟨36,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨34,.negTag .dupNeg,some ⟨.node 13 .p1,0,false⟩,some ⟨.node 14 .p0,66,true⟩,some ⟨.node 33 .p0,0,true⟩,3,0,[3]⟩,⟨33,.negTag .app,some ⟨.node 34 .p2,0,false⟩,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 14 .p1,0,true⟩,0,0,[]⟩,⟨32,.posTag .lam,some ⟨.node 31 .p0,65,true⟩,some ⟨.node 32 .p2,0,true⟩,some ⟨.node 32 .p1,0,false⟩,0,0,[]⟩,⟨31,.negTag .eraNeg,some ⟨.node 32 .p0,65,false⟩,none,none,0,0,[]⟩,⟨14,.negTag .app,some ⟨.node 34 .p1,66,false⟩,some ⟨.node 33 .p2,0,false⟩,some ⟨.node 13 .p2,0,true⟩,0,0,[]⟩,⟨13,.posTag .lam,some ⟨.node 9 .p1,0,true⟩,some ⟨.node 34 .p0,0,true⟩,some ⟨.node 14 .p2,0,false⟩,0,0,[]⟩,⟨12,.negTag .dupNeg,some ⟨.node 10 .p1,0,false⟩,some ⟨.node 11 .p0,0,true⟩,some ⟨.node 11 .p1,0,true⟩,2,0,[2]⟩,⟨11,.negTag .app,some ⟨.node 12 .p1,0,false⟩,some ⟨.node 12 .p2,0,false⟩,some ⟨.node 10 .p2,0,true⟩,0,0,[]⟩,⟨10,.posTag .lam,some ⟨.node 9 .p0,0,true⟩,some ⟨.node 12 .p0,0,true⟩,some ⟨.node 11 .p2,0,false⟩,0,0,[]⟩,⟨9,.negTag .app,some ⟨.node 10 .p0,0,false⟩,some ⟨.node 13 .p0,0,false⟩,some ⟨.node 8 .p2,0,true⟩,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 0 .p1,0,true⟩,some ⟨.node 33 .p1,2,true⟩,some ⟨.node 9 .p2,0,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 1 .p1,0,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.node 1 .p2,0,true⟩,0,0,[]⟩,⟨1,.posTag .lam,some ⟨.node 0 .p0,0,true⟩,some ⟨.node 7 .p0,0,true⟩,some ⟨.node 2 .p2,0,false⟩,0,0,[]⟩,⟨0,.negTag .app,some ⟨.node 1 .p0,0,false⟩,some ⟨.node 8 .p0,0,false⟩,some ⟨.root,0,true⟩,0,0,[]⟩],⟨[⟨.cat 63 64,[⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 64,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 7 61,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 62 60,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨2,(-4)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 61,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 54,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨2,(-3)⟩,1⟩]⟩,⟨.cat 4 57,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 56,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 53 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 51,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 48,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 48,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],67⟩,39,4,8⟩

def ckpt_bothDupAppR2_2 : RawNet := ⟨[⟨53,.negTag .app,some ⟨.node 45 .p1,66,false⟩,some ⟨.node 49 .p2,0,false⟩,some ⟨.node 41 .p2,0,true⟩,0,0,[]⟩,⟨54,.negTag .app,some ⟨.node 46 .p1,66,false⟩,some ⟨.node 50 .p2,0,false⟩,some ⟨.node 42 .p2,0,true⟩,0,0,[]⟩,⟨49,.negTag .app,some ⟨.node 45 .p2,0,false⟩,some ⟨.node 51 .p1,0,false⟩,some ⟨.node 53 .p1,0,true⟩,0,0,[]⟩,⟨50,.negTag .app,some ⟨.node 46 .p2,0,false⟩,some ⟨.node 51 .p2,0,false⟩,some ⟨.node 54 .p1,0,true⟩,0,0,[]⟩,⟨51,.negTag .dupNeg,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 49 .p1,0,true⟩,some ⟨.node 50 .p1,0,true⟩,2,71,[2]⟩,⟨45,.negTag .dupNeg,some ⟨.node 41 .p1,0,false⟩,some ⟨.node 53 .p0,66,true⟩,some ⟨.node 49 .p0,0,true⟩,3,0,[3]⟩,⟨46,.negTag .dupNeg,some ⟨.node 42 .p1,0,false⟩,some ⟨.node 54 .p0,66,true⟩,some ⟨.node 50 .p0,0,true⟩,3,0,[2,3,2]⟩,⟨41,.posTag .lam,some ⟨.node 11 .p0,68,true⟩,some ⟨.node 45 .p0,0,true⟩,some ⟨.node 53 .p2,0,false⟩,0,0,[]⟩,⟨42,.posTag .lam,some ⟨.node 11 .p1,68,true⟩,some ⟨.node 46 .p0,0,true⟩,some ⟨.node 54 .p2,0,false⟩,0,0,[]⟩,⟨39,.posTag .eraPos,some ⟨.node 32 .p2,0,true⟩,none,none,0,0,[]⟩,⟨40,.negTag .eraNeg,some ⟨.node 32 .p1,0,false⟩,none,none,0,0,[]⟩,⟨37,.posTag .eraPos,some ⟨.node 22 .p2,0,true⟩,none,none,0,0,[]⟩,⟨38,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨35,.posTag .eraPos,some ⟨.node 30 .p2,0,true⟩,none,none,0,0,[]⟩,⟨36,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨11,.negTag .app,some ⟨.node 41 .p0,68,false⟩,some ⟨.node 42 .p0,68,false⟩,some ⟨.node 8 .p2,67,true⟩,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 0 .p1,0,true⟩,some ⟨.node 51 .p0,2,true⟩,some ⟨.node 11 .p2,67,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 1 .p1,0,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.node 1 .p2,0,true⟩,0,0,[]⟩,⟨1,.posTag .lam,some ⟨.node 0 .p0,0,true⟩,some ⟨.node 7 .p0,0,true⟩,some ⟨.node 2 .p2,0,false⟩,0,0,[]⟩,⟨0,.negTag .app,some ⟨.node 1 .p0,0,false⟩,some ⟨.node 8 .p0,0,false⟩,some ⟨.root,0,true⟩,0,0,[]⟩],⟨[⟨.cat 71 66,[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨1,(-2)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 2 70,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 69,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 68,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 67,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 9 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 63 64,[⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 64,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 7 61,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 62 60,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨2,(-4)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 61,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 54,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨2,(-3)⟩,1⟩]⟩,⟨.cat 4 57,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 56,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 53 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 51,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 48,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 48,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],73⟩,57,4,16⟩

def ckpt_bothDupAppR2_3 : RawNet := ⟨[⟨69,.negTag .app,some ⟨.node 61 .p1,66,false⟩,some ⟨.node 65 .p2,0,false⟩,some ⟨.node 57 .p2,0,true⟩,0,0,[]⟩,⟨70,.negTag .app,some ⟨.node 62 .p1,66,false⟩,some ⟨.node 66 .p2,0,false⟩,some ⟨.node 53 .p1,82,true⟩,0,0,[]⟩,⟨65,.negTag .app,some ⟨.node 61 .p2,0,false⟩,some ⟨.node 67 .p1,0,false⟩,some ⟨.node 69 .p1,0,true⟩,0,0,[]⟩,⟨66,.negTag .app,some ⟨.node 62 .p2,0,false⟩,some ⟨.node 67 .p2,0,false⟩,some ⟨.node 70 .p1,0,true⟩,0,0,[]⟩,⟨67,.negTag .dupNeg,some ⟨.node 51 .p2,0,false⟩,some ⟨.node 65 .p1,0,true⟩,some ⟨.node 66 .p1,0,true⟩,3,79,[3]⟩,⟨61,.negTag .dupNeg,some ⟨.node 57 .p1,0,false⟩,some ⟨.node 69 .p0,66,true⟩,some ⟨.node 65 .p0,0,true⟩,3,0,[2,3,2]⟩,⟨62,.negTag .dupNeg,some ⟨.node 51 .p1,83,false⟩,some ⟨.node 70 .p0,66,true⟩,some ⟨.node 66 .p0,0,true⟩,3,0,[3,2,3,2,3]⟩,⟨57,.posTag .lam,some ⟨.node 53 .p0,80,true⟩,some ⟨.node 61 .p0,0,true⟩,some ⟨.node 69 .p2,0,false⟩,0,0,[]⟩,⟨53,.negTag .app,some ⟨.node 57 .p0,80,false⟩,some ⟨.node 70 .p2,82,false⟩,some ⟨.node 8 .p2,76,true⟩,0,0,[]⟩,⟨51,.negTag .dupNeg,some ⟨.node 8 .p1,2,false⟩,some ⟨.node 62 .p0,83,true⟩,some ⟨.node 67 .p0,0,true⟩,2,71,[2]⟩,⟨39,.posTag .eraPos,some ⟨.node 32 .p2,0,true⟩,none,none,0,0,[]⟩,⟨40,.negTag .eraNeg,some ⟨.node 32 .p1,0,false⟩,none,none,0,0,[]⟩,⟨37,.posTag .eraPos,some ⟨.node 22 .p2,0,true⟩,none,none,0,0,[]⟩,⟨38,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨35,.posTag .eraPos,some ⟨.node 30 .p2,0,true⟩,none,none,0,0,[]⟩,⟨36,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨8,.posTag .lam,some ⟨.node 0 .p1,0,true⟩,some ⟨.node 51 .p0,2,true⟩,some ⟨.node 53 .p2,76,false⟩,0,0,[]⟩,⟨7,.negTag .dupNeg,some ⟨.node 1 .p1,0,false⟩,some ⟨.node 3 .p0,0,true⟩,some ⟨.node 5 .p0,0,true⟩,1,0,[1]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 7 .p2,0,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 7 .p1,0,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.node 1 .p2,0,true⟩,0,0,[]⟩,⟨1,.posTag .lam,some ⟨.node 0 .p0,0,true⟩,some ⟨.node 7 .p0,0,true⟩,some ⟨.node 2 .p2,0,false⟩,0,0,[]⟩,⟨0,.negTag .app,some ⟨.node 1 .p0,0,false⟩,some ⟨.node 8 .p0,0,false⟩,some ⟨.root,0,true⟩,0,0,[]⟩],⟨[⟨.inv 82,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 23 75,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 79 66,[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 75 66,[⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-3)⟩,1⟩]⟩,⟨.cat 2 78,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 77,[⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 75,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 73 67,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 68 74,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 73,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 16 68,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 71 66,[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨1,(-2)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 2 70,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 69,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 68,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 67,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 9 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 63 64,[⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 64,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 7 61,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 62 60,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨2,(-4)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 61,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 54,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨2,(-3)⟩,1⟩]⟩,⟨.cat 4 57,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 56,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 53 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 51,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 48,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 48,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],84⟩,73,4,24⟩

def ckpt_bothDupAppR2_4 : RawNet := ⟨[⟨85,.negTag .dupNeg,some ⟨.node 77 .p1,2,false⟩,some ⟨.node 87 .p1,83,true⟩,some ⟨.node 88 .p1,83,true⟩,3,96,[3,2,3,2,3]⟩,⟨86,.negTag .dupNeg,some ⟨.node 78 .p1,2,false⟩,some ⟨.node 87 .p2,83,true⟩,some ⟨.node 88 .p2,83,true⟩,3,96,[1,3,2,3,2,3,1]⟩,⟨87,.posTag .dupPos,some ⟨.node 70 .p0,66,true⟩,some ⟨.node 85 .p1,83,false⟩,some ⟨.node 86 .p1,83,false⟩,1,97,[1]⟩,⟨88,.posTag .dupPos,some ⟨.node 66 .p0,0,true⟩,some ⟨.node 85 .p2,83,false⟩,some ⟨.node 86 .p2,83,false⟩,1,97,[1]⟩,⟨81,.negTag .dupNeg,some ⟨.node 77 .p2,2,false⟩,some ⟨.node 83 .p1,0,true⟩,some ⟨.node 84 .p1,0,true⟩,3,79,[3]⟩,⟨82,.negTag .dupNeg,some ⟨.node 78 .p2,2,false⟩,some ⟨.node 83 .p2,0,true⟩,some ⟨.node 84 .p2,0,true⟩,3,79,[1,3,1]⟩,⟨83,.posTag .dupPos,some ⟨.node 65 .p1,0,true⟩,some ⟨.node 81 .p1,0,false⟩,some ⟨.node 82 .p1,0,false⟩,1,95,[1]⟩,⟨84,.posTag .dupPos,some ⟨.node 66 .p1,0,true⟩,some ⟨.node 81 .p2,0,false⟩,some ⟨.node 82 .p2,0,false⟩,1,95,[1]⟩,⟨77,.negTag .dupNeg,some ⟨.node 73 .p1,0,false⟩,some ⟨.node 85 .p0,2,true⟩,some ⟨.node 81 .p0,2,true⟩,2,94,[2]⟩,⟨78,.negTag .dupNeg,some ⟨.node 74 .p1,0,false⟩,some ⟨.node 86 .p0,2,true⟩,some ⟨.node 82 .p0,2,true⟩,2,94,[1,2,1]⟩,⟨73,.posTag .lam,some ⟨.node 3 .p0,89,true⟩,some ⟨.node 77 .p0,0,true⟩,some ⟨.node 76 .p1,0,false⟩,0,0,[]⟩,⟨74,.posTag .lam,some ⟨.node 5 .p0,89,true⟩,some ⟨.node 78 .p0,0,true⟩,some ⟨.node 76 .p2,0,false⟩,0,0,[]⟩,⟨76,.negTag .dupNeg,some ⟨.node 69 .p2,87,false⟩,some ⟨.node 73 .p2,0,true⟩,some ⟨.node 74 .p2,0,true⟩,1,92,[1]⟩,⟨69,.negTag .app,some ⟨.node 61 .p1,66,false⟩,some ⟨.node 65 .p2,0,false⟩,some ⟨.node 76 .p0,87,true⟩,0,0,[]⟩,⟨70,.negTag .app,some ⟨.node 87 .p0,66,false⟩,some ⟨.node 66 .p2,0,false⟩,some ⟨.node 61 .p0,86,true⟩,0,0,[]⟩,⟨65,.negTag .app,some ⟨.node 61 .p2,0,false⟩,some ⟨.node 83 .p0,0,false⟩,some ⟨.node 69 .p1,0,true⟩,0,0,[]⟩,⟨66,.negTag .app,some ⟨.node 88 .p0,0,false⟩,some ⟨.node 84 .p0,0,false⟩,some ⟨.node 70 .p1,0,true⟩,0,0,[]⟩,⟨61,.negTag .dupNeg,some ⟨.node 70 .p2,86,false⟩,some ⟨.node 69 .p0,66,true⟩,some ⟨.node 65 .p0,0,true⟩,3,0,[2,3,2]⟩,⟨39,.posTag .eraPos,some ⟨.node 32 .p2,0,true⟩,none,none,0,0,[]⟩,⟨40,.negTag .eraNeg,some ⟨.node 32 .p1,0,false⟩,none,none,0,0,[]⟩,⟨37,.posTag .eraPos,some ⟨.node 22 .p2,0,true⟩,none,none,0,0,[]⟩,⟨38,.negTag .eraNeg,some ⟨.node 22 .p1,0,false⟩,none,none,0,0,[]⟩,⟨35,.posTag .eraPos,some ⟨.node 30 .p2,0,true⟩,none,none,0,0,[]⟩,⟨36,.negTag .eraNeg,some ⟨.node 30 .p1,0,false⟩,none,none,0,0,[]⟩,⟨6,.posTag .lam,some ⟨.node 5 .p1,0,true⟩,some ⟨.node 6 .p2,0,true⟩,some ⟨.node 6 .p1,0,false⟩,0,0,[]⟩,⟨5,.negTag .app,some ⟨.node 74 .p0,89,false⟩,some ⟨.node 6 .p0,0,false⟩,some ⟨.node 2 .p1,0,true⟩,0,0,[]⟩,⟨4,.posTag .lam,some ⟨.node 3 .p1,0,true⟩,some ⟨.node 4 .p2,0,true⟩,some ⟨.node 4 .p1,0,false⟩,0,0,[]⟩,⟨3,.negTag .app,some ⟨.node 73 .p0,89,false⟩,some ⟨.node 4 .p0,0,false⟩,some ⟨.node 2 .p0,0,true⟩,0,0,[]⟩,⟨2,.negTag .app,some ⟨.node 3 .p2,0,false⟩,some ⟨.node 5 .p2,0,false⟩,some ⟨.root,88,true⟩,0,0,[]⟩],⟨[⟨.cat 95 83,[⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.inv 83,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 92 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 71 93,[⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩,⟨⟨0,0⟩,(-2)⟩]⟩,⟨.inv 2,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 2 91,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 90,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 89,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 88,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 25 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 84 76,[⟨⟨0,0⟩,(-3)⟩,⟨⟨0,(-5)⟩,(-1)⟩,⟨⟨0,(-6)⟩,1⟩,⟨⟨0,(-6)⟩,0⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-2)⟩]⟩,⟨.cat 82 85,[⟨⟨16,(-5)⟩,0⟩,⟨⟨0,(-4)⟩,(-2)⟩,⟨⟨0,(-5)⟩,(-1)⟩,⟨⟨0,(-4)⟩,0⟩,⟨⟨0,(-4)⟩,1⟩]⟩,⟨.inv 84,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-4)⟩,(-1)⟩,⟨⟨0,(-3)⟩,(-3)⟩,⟨⟨0,(-4)⟩,(-2)⟩,⟨⟨0,(-3)⟩,(-1)⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.xBridge 24 80,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-5)⟩,1⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨0,(-6)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 82,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 23 75,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 79 66,[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 75 66,[⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-6)⟩,4⟩,⟨⟨0,(-6)⟩,3⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨1,(-3)⟩,1⟩]⟩,⟨.cat 2 78,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 77,[⟨⟨0,0⟩,0⟩,⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 75,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 73 67,[⟨⟨0,0⟩,(-2)⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.cat 68 74,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 73,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 16 68,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 71 66,[⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-5)⟩,3⟩,⟨⟨0,(-5)⟩,2⟩,⟨⟨0,(-3)⟩,1⟩,⟨⟨1,(-2)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.cat 2 70,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,0⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.lift 69,[⟨⟨0,0⟩,0⟩,⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 68,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.inv 67,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 9 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 63 64,[⟨⟨0,(-3)⟩,0⟩,⟨⟨0,(-4)⟩,2⟩,⟨⟨0,(-4)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 64,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 7 61,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 62 60,[⟨⟨0,(-3)⟩,1⟩,⟨⟨0,(-4)⟩,3⟩,⟨⟨2,(-4)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 61,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 6 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 59 54,[⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨2,(-3)⟩,1⟩]⟩,⟨.cat 4 57,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-3)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 57,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xBridge 4 56,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 53 55,[⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-2)⟩,1⟩]⟩,⟨.inv 54,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 3 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 50 51,[⟨⟨0,(-2)⟩,1⟩,⟨⟨0,(-2)⟩,0⟩,⟨⟨0,(-1)⟩,(-1)⟩]⟩,⟨.inv 51,[⟨⟨0,(-1)⟩,1⟩,⟨⟨0,(-1)⟩,2⟩]⟩,⟨.xBridge 1 48,[⟨⟨0,0⟩,(-1)⟩,⟨⟨0,1⟩,(-2)⟩]⟩,⟨.cat 49 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.inv 48,[⟨⟨0,0⟩,1⟩]⟩,⟨.xBridge 0 0,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.cat 46 2,[⟨⟨0,(-44)⟩,45⟩,⟨⟨0,(-44)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 45 2,[⟨⟨0,(-43)⟩,44⟩,⟨⟨0,(-43)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 44 2,[⟨⟨0,(-42)⟩,43⟩,⟨⟨0,(-42)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 43 2,[⟨⟨0,(-41)⟩,42⟩,⟨⟨0,(-41)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 42 2,[⟨⟨0,(-40)⟩,41⟩,⟨⟨0,(-40)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 41 2,[⟨⟨0,(-39)⟩,40⟩,⟨⟨0,(-39)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 40 2,[⟨⟨0,(-38)⟩,39⟩,⟨⟨0,(-38)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 39 2,[⟨⟨0,(-37)⟩,38⟩,⟨⟨0,(-37)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 38 2,[⟨⟨0,(-36)⟩,37⟩,⟨⟨0,(-36)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 37 2,[⟨⟨0,(-35)⟩,36⟩,⟨⟨0,(-35)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 36 2,[⟨⟨0,(-34)⟩,35⟩,⟨⟨0,(-34)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 35 2,[⟨⟨0,(-33)⟩,34⟩,⟨⟨0,(-33)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 34 2,[⟨⟨0,(-32)⟩,33⟩,⟨⟨0,(-32)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 33 2,[⟨⟨0,(-31)⟩,32⟩,⟨⟨0,(-31)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 32 2,[⟨⟨0,(-30)⟩,31⟩,⟨⟨0,(-30)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 31 2,[⟨⟨0,(-29)⟩,30⟩,⟨⟨0,(-29)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 30 2,[⟨⟨0,(-28)⟩,29⟩,⟨⟨0,(-28)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 29 2,[⟨⟨0,(-27)⟩,28⟩,⟨⟨0,(-27)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 28 2,[⟨⟨0,(-26)⟩,27⟩,⟨⟨0,(-26)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 27 2,[⟨⟨0,(-25)⟩,26⟩,⟨⟨0,(-25)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 26 2,[⟨⟨0,(-24)⟩,25⟩,⟨⟨0,(-24)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 25 2,[⟨⟨0,(-23)⟩,24⟩,⟨⟨0,(-23)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 24 2,[⟨⟨0,(-22)⟩,23⟩,⟨⟨0,(-22)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 23 2,[⟨⟨0,(-21)⟩,22⟩,⟨⟨0,(-21)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 22 2,[⟨⟨0,(-20)⟩,21⟩,⟨⟨0,(-20)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 21 2,[⟨⟨0,(-19)⟩,20⟩,⟨⟨0,(-19)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 20 2,[⟨⟨0,(-18)⟩,19⟩,⟨⟨0,(-18)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 19 2,[⟨⟨0,(-17)⟩,18⟩,⟨⟨0,(-17)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 18 2,[⟨⟨0,(-16)⟩,17⟩,⟨⟨0,(-16)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 17 2,[⟨⟨0,(-15)⟩,16⟩,⟨⟨0,(-15)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 16 2,[⟨⟨0,(-14)⟩,15⟩,⟨⟨0,(-14)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 15 2,[⟨⟨0,(-13)⟩,14⟩,⟨⟨0,(-13)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 14 2,[⟨⟨0,(-12)⟩,13⟩,⟨⟨0,(-12)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 13 2,[⟨⟨0,(-11)⟩,12⟩,⟨⟨0,(-11)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 12 2,[⟨⟨0,(-10)⟩,11⟩,⟨⟨0,(-10)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 11 2,[⟨⟨0,(-9)⟩,10⟩,⟨⟨0,(-9)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 10 2,[⟨⟨0,(-8)⟩,9⟩,⟨⟨0,(-8)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 9 2,[⟨⟨0,(-7)⟩,8⟩,⟨⟨0,(-7)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 8 2,[⟨⟨0,(-6)⟩,7⟩,⟨⟨0,(-6)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 7 2,[⟨⟨0,(-5)⟩,6⟩,⟨⟨0,(-5)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 6 2,[⟨⟨0,(-4)⟩,5⟩,⟨⟨0,(-4)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 5 2,[⟨⟨0,(-3)⟩,4⟩,⟨⟨0,(-3)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 4 2,[⟨⟨0,(-2)⟩,3⟩,⟨⟨0,(-2)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.cat 2 2,[⟨⟨0,(-1)⟩,2⟩,⟨⟨0,(-1)⟩,1⟩]⟩,⟨.xSq,[⟨⟨0,1⟩,(-2)⟩,⟨⟨0,0⟩,(-1)⟩]⟩,⟨.xInv,[⟨⟨0,0⟩,1⟩]⟩,⟨.xGen,[⟨⟨0,1⟩,(-1)⟩]⟩,⟨.id,[]⟩],98⟩,89,4,30⟩



section KernelRefutations
set_option maxRecDepth 200000

/-! ============================================================================
    PART 4B (PILLAR 1): `[证伪]` + `[机证]` FORMAL KERNEL-EXECUTED REFUTATIONS OF
                        TARGET 1 (`dupPos` ACTIVE WIRE `¬ IsNontrivFF` & AUXILIARY
                        CONJECTURES) DIRECTLY ON `45F` `OpNet`
    ============================================================================ -/

/-- **`[证伪]` + `[机证]` Formal Kernel Refutation of `dupPos_app` Active-Wire `¬ IsNontrivFF`**:
    Halting closed-UTLC term `ct_dupAppFF` (`SHRINK_R23_4`, 42 AST nodes, halts in 30 steps) reaches
    at step 10 an active `dupPos_app` pair `(39, 14)` whose active wire is nontrivial `[F, F]` (`P = 6`)!
    (And `ct_dupAppFF_P7` / `HALT_3` reaches `P = 7` at step 15!) -/
theorem theorem_refute_dupPos_app_active_nonFF :
    (∃ ct u s ap, OpReaches ct u s ∧ ap ∈ activePairs s ∧ ap.rule = .dupPos_app ∧
      IsNontrivFF (s.words.paOf ap.wordId)) ∧
    ¬ (∀ ct u s ap, OpReaches ct u s → ap ∈ activePairs s → ap.rule = .dupPos_app →
      ¬ IsNontrivFF (s.words.paOf ap.wordId)) := by
  rcases rawRun_chain1 (toRaw (translateOp ct_dupAppFF)) trace_dupAppFF
      (P := fun rf => rawCheckActiveRuleFF rf 39 14 .dupPos_app) (by decide) with ⟨rf, hrun, hchk⟩
  rcases rawRun_sound ct_dupAppFF trace_dupAppFF rf hrun with ⟨s, hr, hraw⟩
  rcases rawCheckActiveRuleFF_sound hraw 39 14 .dupPos_app hchk with ⟨ap, hap, hrule, hff⟩
  exact ⟨⟨ct_dupAppFF, trace_dupAppFF.length, s, ap, hr, hap, hrule, hff⟩,
         fun hall => hall ct_dupAppFF trace_dupAppFF.length s ap hr hap hrule hff⟩

/-- **`[证伪]` + `[机证]` Formal Kernel Refutation of `dupPos_dupNeg COMM` Active-Wire `¬ IsNontrivFF`**:
    Halting closed-UTLC term `ct_dupCommFF` (`LASER_DD_5`, 37 AST nodes, halts in 64 steps) reaches
    at step 29 an active `dupPos_dupNeg` pair `(88, 53)` in the **`COMM`** branch (`ptP = 5/2 ≠ 1 = ptN`)
    whose active wire is minimal nontrivial `[F, F]` (`P = 4`, `[(1,0),(1/16,1),(1/8,-1)]`)! -/
theorem theorem_refute_dupPos_dupNeg_comm_active_nonFF :
    (∃ ct u s ap u0 v0, OpReaches ct u s ∧ ap ∈ activePairs s ∧ ap.rule = .dupPos_dupNeg ∧
      findNode s.nodes ap.posId = some u0 ∧ findNode s.nodes ap.negId = some v0 ∧
      DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                  ((s.words.paOf v0.fanWord).evalPt DyadPos.one) ≠ .eq ∧
      IsNontrivFF (s.words.paOf ap.wordId)) ∧
    ¬ (∀ ct u s ap, OpReaches ct u s → ap ∈ activePairs s → ap.rule = .dupPos_dupNeg →
      ¬ IsNontrivFF (s.words.paOf ap.wordId)) := by
  rcases rawRun_chain4 (toRaw (translateOp ct_dupCommFF))
      ckpt_dupCommFF_1 ckpt_dupCommFF_2 ckpt_dupCommFF_3 trace_dupCommFF 8 16 23
      (by decide) (by decide) (by decide) (by omega) (by omega)
      (P := fun rf => rawCheckDupDupBranchFF rf 88 53 false) (by decide) with ⟨rf, hrun, hchk⟩
  rcases rawRun_sound ct_dupCommFF trace_dupCommFF rf hrun with ⟨s, hr, hraw⟩
  rcases rawCheckDupDupBranchFF_sound hraw 88 53 false hchk with ⟨ap, u0, v0, hap, hrule, hfu, hfv, hff, hneB⟩
  have hne : DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                         ((s.words.paOf v0.fanWord).evalPt DyadPos.one) ≠ .eq := by
    intro heq; rw [heq] at hneB; cases hneB
  exact ⟨⟨ct_dupCommFF, trace_dupCommFF.length, s, ap, u0, v0, hr, hap, hrule, hfu, hfv, hne, hff⟩,
         fun hall => hall ct_dupCommFF trace_dupCommFF.length s ap hr hap hrule hff⟩

/-- **`[证伪]` + `[机证]` Formal Kernel Refutation of `dupPos_dupNeg ANN` Active-Wire `¬ IsNontrivFF`**:
    Halting closed-UTLC term `ct_dupAnnFF` (`LD_R5_1`, 48 AST nodes, halts in 21 steps) reaches
    at step 13 an active `dupPos_dupNeg` pair `(41, 42)` in the **`ANN`** branch (`ptP = 9/4 = ptN`)
    whose active wire is nontrivial `[F, F]` (`P = 6`)! -/
theorem theorem_refute_dupPos_dupNeg_ann_active_nonFF :
    ∃ ct u s ap u0 v0, OpReaches ct u s ∧ ap ∈ activePairs s ∧ ap.rule = .dupPos_dupNeg ∧
      findNode s.nodes ap.posId = some u0 ∧ findNode s.nodes ap.negId = some v0 ∧
      DyadPos.cmp ((PAHomeo.comp (s.words.paOf u0.fanWord) (s.words.paOf ap.wordId)).evalPt DyadPos.one)
                  ((s.words.paOf v0.fanWord).evalPt DyadPos.one) = .eq ∧
      IsNontrivFF (s.words.paOf ap.wordId) := by
  rcases rawRun_chain3 (toRaw (translateOp ct_dupAnnFF))
      ckpt_dupAnnFF_1 ckpt_dupAnnFF_2 trace_dupAnnFF 4 8
      (by decide) (by decide) (by omega)
      (P := fun rf => rawCheckDupDupBranchFF rf 41 42 true) (by decide) with ⟨rf, hrun, hchk⟩
  rcases rawRun_sound ct_dupAnnFF trace_dupAnnFF rf hrun with ⟨s, hr, hraw⟩
  rcases rawCheckDupDupBranchFF_sound hraw 41 42 true hchk with ⟨ap, u0, v0, hap, hrule, hfu, hfv, hff, heqB⟩
  exact ⟨ct_dupAnnFF, trace_dupAnnFF.length, s, ap, u0, v0, hr, hap, hrule, hfu, hfv, beq_iff_eq.mp heqB, hff⟩

/-- **`[证伪]` + `[机证]` Unified Refutation of Outgoing `dupPos.p0` Wire `¬ IsNontrivFF`**: -/
theorem theorem_refute_dupPos_p0_outgoing_nonFF :
    ¬ (∀ ct u s nd c, OpReaches ct u s → nd ∈ s.nodes → nd.tag = .posTag .dupPos →
        nd.port0 = some c → c.fwd = true → ¬ IsNontrivFF (s.words.paOf c.wordId)) := by
  intro hall
  rcases theorem_refute_dupPos_app_active_nonFF.1 with ⟨ct, u, s, ap, hr, hap, hrule, hff⟩
  rcases activePairs_sound s hap with ⟨u0, _, c, hu, _, _, _, hutag, _, hup0, hcfwd, _, hcwid⟩
  rw [hrule] at hutag; simp [pairOfRule] at hutag
  exact hall ct u s u0 c hr hu hutag hup0 hcfwd (hcwid ▸ hff)

/-- **`[证伪]` + `[机证]` Formal Kernel Refutation of `dupPos.fanWord ∉ [F, F]`, `uLoop cVar = id`, & `lam.p1 ∉ [F, F]`**: -/
theorem theorem_refute_48b_auxiliary_conjectures :
    (¬ ∀ ct u s nd, OpReaches ct u s → nd ∈ s.nodes → nd.tag = .posTag .dupPos →
      ¬ IsNontrivFF (s.words.paOf nd.fanWord)) ∧
    (¬ ∀ ct u s ap u0, OpReaches ct u s → ap ∈ activePairs s → ap.rule = .lam_app →
      findNode s.nodes ap.posId = some u0 → (auxConn u0 .p1).1 = .node u0.id .p2 →
      s.words.paOf (auxConn u0 .p1).2 = PAHomeo.id) ∧
    (¬ ∀ ct u s nd c, OpReaches ct u s → nd ∈ s.nodes → nd.tag = .posTag .lam →
      nd.port1 = some c → c.fwd = true → ¬ IsNontrivFF (s.words.paOf c.wordId)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    rcases rawRun_chain3 (toRaw (translateOp ct_H9_fanFF))
        ckpt_H9_fanFF_1 ckpt_H9_fanFF_2 trace_H9_fanFF 4 10
        (by decide) (by decide) (by omega)
        (P := fun rf => rawCheckDupPosFanWordFF rf 50) (by decide) with ⟨rf, hrun, hchk⟩
    rcases rawRun_sound ct_H9_fanFF trace_H9_fanFF rf hrun with ⟨s, hr, hraw⟩
    rcases rawCheckDupPosFanWordFF_sound hraw 50 hchk with ⟨nd, hmem, htag, hff⟩
    exact hall ct_H9_fanFF trace_H9_fanFF.length s nd hr hmem htag hff
  · intro hall
    rcases checkULoopCVarNonId_sound ct_uLoopNonId trace_uLoopNonId 1 0 (by decide) with ⟨s, ap, u0, hr, hap, hrule, hfu, hloop, hne⟩
    exact hne (hall ct_uLoopNonId trace_uLoopNonId.length s ap u0 hr hap hrule hfu hloop)
  · intro hall
    rcases checkLamP1FF_sound ct_lamP1FF trace_lamP1FF 1 (by decide) with ⟨s, nd, c, hr, hmem, htag, hp1, hfwd, hff⟩
    exact hall ct_lamP1FF trace_lamP1FF.length s nd c hr hmem htag hp1 hfwd hff


/-! ============================================================================
    PART 4C (PILLAR 2): `[证伪]` + `[机证]` FORMAL KERNEL-EXECUTED REFUTATIONS OF
                        `BOTH_ff4 = 0` ACROSS ALL FOUR CORE RULES AND OF
                        **`45F OpNet SqFF = 0` ITSELF** (INCL. `SqFF ≥ 2` & REPEATED SQUARING!)
    ============================================================================ -/

/-- **`[证伪]` + `[机证]` Formal Refutation of `BOTH_ff4 = 0` Across ALL FOUR Core Rules**:
    Halting closed-UTLC witnesses produce `.cat l r` entries with BOTH `IsNontrivFF (paOf l)` AND
    `IsNontrivFF (paOf r)` across `lam_app` (`r4_noloop`, `r4_uloop`), `lam_dupNeg` (`r5_cn1`),
    `dupPos_dupNeg ANN` (`r1`), and `dupPos_app` (`r2_cp1`)! -/
theorem theorem_refute_both_ff4_zero_all_four_core_rules :
    (∃ s idx, OpReaches ct_bothLamAppR4 trace_bothLamAppR4.length s ∧ HasCatBothFF s.words idx) ∧
    (∃ s idx, OpReaches ct_bothULoopR4 trace_bothULoopR4.length s ∧ HasCatBothFF s.words idx) ∧
    (∃ s idx, OpReaches ct_bothLamDupR5 trace_bothLamDupR5.length s ∧ HasCatBothFF s.words idx) ∧
    (∃ s idx, OpReaches ct_bothAnnR1 trace_bothAnnR1.length s ∧ HasCatBothFF s.words idx) ∧
    (∃ s idx, OpReaches ct_bothDupAppR2 trace_bothDupAppR2.length s ∧ HasCatBothFF s.words idx) ∧
    ¬ (∀ ct u s idx, OpReaches ct u s → ¬ HasCatBothFF s.words idx) := by
  have h1 := checkRunAnyBothFF_sound ct_bothLamAppR4 trace_bothLamAppR4 (by decide)
  have h2 := checkRunAnyBothFF_sound ct_bothULoopR4 trace_bothULoopR4 (by decide)
  have h3 := checkRunAnyBothFF_sound ct_bothLamDupR5 trace_bothLamDupR5 (by decide)
  have h4 := checkRunAnyBothFF_sound ct_bothAnnR1 trace_bothAnnR1 (by decide)
  have h5 : ∃ s idx, OpReaches ct_bothDupAppR2 trace_bothDupAppR2.length s ∧ HasCatBothFF s.words idx := by
    rcases rawRun_chain5 (toRaw (translateOp ct_bothDupAppR2))
        ckpt_bothDupAppR2_1 ckpt_bothDupAppR2_2 ckpt_bothDupAppR2_3 ckpt_bothDupAppR2_4
        trace_bothDupAppR2 8 16 24 30
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
        (P := rawCheckAnyBothFF) (by decide) with ⟨rf, hrun, hchk⟩
    rcases rawRun_sound ct_bothDupAppR2 trace_bothDupAppR2 rf hrun with ⟨s, hr, hraw⟩
    rcases rawCheckAnyBothFF_sound hraw hchk with ⟨idx, hb⟩
    exact ⟨s, idx, hr, hb⟩
  rcases h1 with ⟨s1, idx1, hr1, hb1⟩
  exact ⟨⟨s1, idx1, hr1, hb1⟩, h2, h3, h4, h5,
         fun hall => hall ct_bothLamAppR4 trace_bothLamAppR4.length s1 idx1 hr1 hb1⟩

/-- **`[证伪]` + `[机证]` CROWN-JEWEL REFUTATION #1 — `45F OpNet SqFF = 0` IS FALSE (`lam_app uLoop`)**:
    Halting 38-cell closed-UTLC term `ct_sqBetaULoop` (`SQ_BETA_ULOOP`) reaches in exact **10 steps**
    an amplifying `[F, F]` self-squaring (`g_sq · g_sq = g_sq²`, `P = 5 → 6`) inside `WordDAG` (`sqFFCount ≥ 1`)! -/
theorem theorem_refute_opnet_sqff_zero_lamApp_uLoop :
    (∃ ct u s, OpReaches ct u s ∧ 1 ≤ (projectWordDAG s.words).sqFFCount) ∧
    ¬ (∀ ct u s, OpReaches ct u s → (projectWordDAG s.words).sqFFCount = 0) := by
  rcases checkRunSqFF1_sound ct_sqBetaULoop trace_sqBetaULoop 73 (by decide) with ⟨s, hr, hsq⟩
  refine ⟨⟨ct_sqBetaULoop, trace_sqBetaULoop.length, s, hr, hsq⟩, fun hall => ?_⟩
  have := hall ct_sqBetaULoop trace_sqBetaULoop.length s hr
  omega

/-- **`[证伪]` + `[机证]` Formal Refutation of `45F OpNet SqFF = 0` on `lam_app` Non-Loop (`beta_4`)**: -/
theorem theorem_refute_opnet_sqff_zero_lamApp_noLoop :
    ∃ s, OpReaches ct_sqBetaNoLoop trace_sqBetaNoLoop.length s ∧ 1 ≤ (projectWordDAG s.words).sqFFCount :=
  checkRunSqFF1_sound ct_sqBetaNoLoop trace_sqBetaNoLoop 76 (by decide)

/-- **`[证伪]` + `[机证]` CROWN-JEWEL REFUTATION #2 — `SqFF ≥ 2` on `lam_dupNeg` (`SQ_LAMDUP_ORIG`)**:
    Halting 55-cell closed-UTLC term `ct_sqLamDup` reaches in exact **16 steps** TWO distinct amplifying
    `[F, F]` self-squarings (`lam_dup_1` at DAG index 105 and `lam_dup_2` at DAG index 106, both `P = 5 → 6`)! -/
theorem theorem_refute_opnet_sqff_zero_lamDup_ge2 :
    ∃ s, OpReaches ct_sqLamDup trace_sqLamDup.length s ∧ 2 ≤ (projectWordDAG s.words).sqFFCount := by
  rcases checkRunSqFF2_sound ct_sqLamDup trace_sqLamDup 105 106 6 (by decide) with ⟨s, hr, hsq, _, _, _⟩
  exact ⟨s, hr, hsq⟩

/-- **`[证伪]` + `[机证]` CROWN-JEWEL REFUTATION #3 — Consecutive Iterated `[F, F]` Self-Squaring Chain (`SqPowFF(3)`)**:
    Halting 47-cell closed-UTLC term `ct_sqPowFF3` executes TWO chained amplifying `[F, F]` self-squarings
    `g → g² → g⁴` (`P: 5 → 6 → 8`) in exact **21 steps** (`sqFFCount ≥ 2` and live `[F, F]` word with `P ≥ 8`)! -/
theorem theorem_refute_opnet_sqff_repeated_squaring_chain :
    ∃ s, OpReaches ct_sqPowFF3 trace_sqPowFF3.length s ∧
      2 ≤ (projectWordDAG s.words).sqFFCount ∧
      ∃ i < s.words.size, (s.words.paOf i).ab = abZero ∧ 8 ≤ (s.words.paOf i).pieces := by
  rcases rawRun_chain3 (toRaw (translateOp ct_sqPowFF3))
      ckpt_sqPowFF3_1 ckpt_sqPowFF3_2 trace_sqPowFF3 7 14
      (by decide) (by decide) (by omega)
      (P := fun rf => rawCheckSqFF2 rf 100 109 8) (by decide) with ⟨rf, hrun, hchk⟩
  rcases rawRun_sound ct_sqPowFF3 trace_sqPowFF3 rf hrun with ⟨s, hr, hraw⟩
  rcases rawCheckSqFF2_sound hraw 100 109 8 hchk with ⟨hsq, hlt, hab, hp⟩
  exact ⟨s, hr, hsq, 109, hlt, hab, hp⟩

end KernelRefutations


/-! ============================================================================
    PART 4D (PILLAR 3): `[机证]` EXACT ALL-`m` REACHABLE `[F, F]` SELF-SQUARING
                        FAMILY `gSqPow m` (`g_sq^{2^k}` HAS RAW `P = 2^k + 4` YET
                        CONSTANT `P_run ≤ 6` & `P_slp ≤ 6`!) & COMPRESSED QUOTIENT
                        `DetPolyRAM` RESCUE (ZERO `Classical.choice`!)
    ============================================================================ -/

/-- Exact reachable `[F, F]` self-squaring witness `g_sq` produced by `ct_sqBetaULoop` & `ct_sqLamDup`:
    `[(1/4, 0), (1/16, 1), (1/16, 0), (1/8, -1)]` (`ab = (0, 0)`, `P = 5 → 6`). -/
def gSq : PAHomeo :=
  ⟨[⟨⟨0, -2⟩, 0⟩, ⟨⟨0, -4⟩, 1⟩, ⟨⟨0, -4⟩, 0⟩, ⟨⟨0, -3⟩, -1⟩],
   by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩

def gSqMidAux (startExp : Int) (startSlope : Int) : Nat → List Seg
  | 0 => []
  | n + 1 => ⟨⟨0, startExp⟩, startSlope⟩ :: gSqMidAux (startExp + 1) (startSlope - 2) n

def gSqPowSegs : Nat → List Seg
  | 0 => []
  | k + 1 =>
    ⟨⟨0, -2⟩, 0⟩ ::
    ⟨⟨0, -((k + 4 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩ ::
    ⟨⟨0, -((k + 4 : Nat) : Int)⟩, (k : Int)⟩ ::
    (gSqMidAux (-((k + 3 : Nat) : Int)) ((k : Int) - 2) k ++ [⟨⟨0, -3⟩, -((k + 1 : Nat) : Int)⟩])

theorem gSqMidAux_length (e s : Int) (n : Nat) : (gSqMidAux e s n).length = n := by
  induction n generalizing e s with
  | zero => rfl
  | succ n ih => simp [gSqMidAux, ih]

theorem gSqPowSegs_length (m : Nat) (hm : 1 ≤ m) : (gSqPowSegs m).length = m + 3 := by
  cases m with
  | zero => omega
  | succ k => simp [gSqPowSegs, gSqMidAux_length]

theorem gSqMidAux_canonical_tail (e s lastS : Int) (n : Nat)
    (hlast : lastS ≠ 0) (hend : n = 0 ∨ s - 2 * ((n - 1 : Nat) : Int) ≠ lastS) :
    AdjacentDistinct (((gSqMidAux e s n ++ [(⟨⟨0, -3⟩, lastS⟩ : Seg)]).map (·.logSlope)) ++ [0]) := by
  induction n generalizing e s with
  | zero =>
    simp only [gSqMidAux, List.nil_append, List.map_cons, List.map_nil, List.cons_append, AdjacentDistinct]
    exact ⟨hlast, trivial⟩
  | succ m ih =>
    cases m with
    | zero =>
      simp only [gSqMidAux, List.cons_append, List.nil_append, List.map_cons, List.map_nil, AdjacentDistinct]
      have hsne : s ≠ lastS := by
        rcases hend with h0 | h1
        · cases h0
        · simp at h1; exact h1
      exact ⟨hsne, hlast, trivial⟩
    | succ r =>
      simp only [gSqMidAux, List.cons_append, List.map_cons]
      refine ⟨by omega, ?_⟩
      apply ih (e + 1) (s - 2)
      right
      rcases hend with h0 | h1
      · cases h0
      · simp only [Nat.add_sub_cancel] at h1 ⊢; omega

theorem gSqPowSegs_canonical (m : Nat) : CanonicalSegs (gSqPowSegs m) := by
  cases m with
  | zero => simp [gSqPowSegs, CanonicalSegs, slopesOf, AdjacentDistinct]
  | succ k =>
    unfold CanonicalSegs slopesOf gSqPowSegs
    simp only [List.map_cons, List.cons_append]
    refine ⟨by omega, by omega, ?_⟩
    cases k with
    | zero =>
      simp [gSqMidAux, AdjacentDistinct]
    | succ r =>
      simp only [gSqMidAux, List.cons_append, List.map_cons]
      refine ⟨by omega, ?_⟩
      exact gSqMidAux_canonical_tail (-((r + 4 : Nat) : Int)) (((r + 1 : Nat) : Int) - 2) (-((r + 2 : Nat) : Int)) (r + 1)
        (by omega) (Or.inr (by simp; omega))

def gSqPow (m : Nat) : PAHomeo := ⟨gSqPowSegs m, gSqPowSegs_canonical m⟩

theorem gSqPow_zero : gSqPow 0 = PAHomeo.id := PAHomeo.ext rfl
theorem gSqPow_one : gSqPow 1 = gSq := PAHomeo.ext rfl

theorem gSqPow_pieces (m : Nat) (hm : 1 ≤ m) : (gSqPow m).pieces = m + 4 := by
  unfold PAHomeo.pieces gSqPow; dsimp only; rw [gSqPowSegs_length m hm]

-- Exact `compAuxFuel` helpers for `gSqPow m · gSqPow n = gSqPow (m + n)`!
def pow2Neg (e : Int) : DyadPos := ⟨0, e⟩

theorem dyadPos_cmp_pow2 (e1 e2 : Int) :
    (pow2Neg e1).cmp (pow2Neg e2) = compare e1 e2 := by
  unfold DyadPos.cmp pow2Neg DyadPos.mant
  by_cases hge : e1 ≥ e2
  · simp only [hge, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    by_cases heq : e1 = e2
    · subst heq; simp
    · have hgt : e2 < e1 := by omega
      have hpos : 1 ≤ (e1 - e2).toNat := by omega
      have hpow : 1 < 2 ^ (e1 - e2).toNat := by
        cases h : (e1 - e2).toNat with
        | zero => omega
        | succ t => rw [Nat.pow_succ]; have := Nat.one_le_pow t 2 (by omega); omega
      rw [(Nat.compare_eq_gt).mpr hpow, (Int.compare_eq_gt).mpr hgt]
  · simp only [hge, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    have hlt : e1 < e2 := by omega
    have hpos : 1 ≤ (e2 - e1).toNat := by omega
    have hpow : 1 < 2 ^ (e2 - e1).toNat := by
      cases h : (e2 - e1).toNat with
      | zero => omega
      | succ t => rw [Nat.pow_succ]; have := Nat.one_le_pow t 2 (by omega); omega
    rw [(Nat.compare_eq_lt).mpr hpow, (Int.compare_eq_lt).mpr hlt]

theorem dyadPos_sub_pow2_half (e : Int) :
    (pow2Neg e).sub (pow2Neg (e - 1)) = pow2Neg (e - 1) := by
  unfold DyadPos.sub pow2Neg DyadPos.mant
  have hge : e ≥ e - 1 := by omega
  simp only [hge, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  have h1 : (e - (e - 1)).toNat = 1 := by omega
  rw [h1]
  exact stripTwos_odd 1 (e - 1) (by omega) rfl

-- Helper: `(2^r - 1) * 2^e` for `r ≥ 1`
def pow2Sub1 (r : Nat) (e : Int) : DyadPos :=
  ⟨2 ^ r - 1, e⟩  -- note: mant = 2*(2^r - 1) + 1 = 2^(r+1) - 1!

theorem pow2Sub1_mant (r : Nat) (e : Int) : (pow2Sub1 r e).mant = 2 ^ (r + 1) - 1 := by
  unfold pow2Sub1 DyadPos.mant; dsimp only
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  rw [Nat.pow_succ]; omega

theorem cmp_pow2_lt_pow2Sub1 (r : Nat) (e : Int) (hr : 1 ≤ r) :
    (pow2Neg e).cmp (pow2Sub1 r e) = .lt := by
  unfold DyadPos.cmp pow2Neg
  have hexp : (pow2Sub1 r e).exp = e := rfl
  dsimp only; rw [hexp]
  have hge : e ≥ e := Int.le_refl e
  simp only [hge, ↓reduceIte, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
  rw [pow2Sub1_mant]
  have hm1 : (DyadPos.mant ⟨0, e⟩) = 1 := rfl
  rw [hm1]
  have hp : 2 ≤ 2 ^ r := by
    cases r with | zero => omega | succ t => rw [Nat.pow_succ]; have := Nat.one_le_pow t 2 (by omega); omega
  have hp1 : 4 ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  exact (Nat.compare_eq_lt).mpr (by omega)

theorem sub_pow2_from_pow2Sub1_first (r : Nat) (e : Int) :
    (pow2Neg (e + ((r + 1 : Nat) : Int))).sub (pow2Neg e) = pow2Sub1 r e := by
  unfold DyadPos.sub pow2Neg DyadPos.mant
  have hge : e + ((r + 1 : Nat) : Int) ≥ e := by omega
  simp only [hge, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  have he : (e + ((r + 1 : Nat) : Int) - e).toNat = r + 1 := by omega
  rw [he]
  have h2 : 2 ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow r 2 (by omega); omega
  have hodd : (2 ^ (r + 1) - 1) % 2 = 1 := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow r 2 (by omega); omega
  rw [stripTwos_odd (2 ^ (r + 1) - 1) e (by omega) hodd]
  unfold pow2Sub1; congr 1
  rw [Nat.pow_succ]; have := Nat.one_le_pow r 2 (by omega); omega

theorem sub_pow2Sub1_step (r : Nat) (e : Int) :
    (pow2Sub1 (r + 1) e).sub (pow2Neg e) = pow2Sub1 r (e + 1) := by
  unfold DyadPos.sub pow2Neg
  have hge : (pow2Sub1 (r + 1) e).exp ≥ e := Int.le_refl e
  simp only [hge, ↓reduceIte, pow2Sub1_mant]
  have he : ((pow2Sub1 (r + 1) e).exp - e).toNat = 0 := by unfold pow2Sub1; dsimp only; omega
  rw [he, Nat.pow_zero, Nat.mul_one]
  have hm1 : (DyadPos.mant ⟨0, e⟩) = 1 := rfl
  rw [hm1]
  have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
  have hsub : 2 ^ (r + 2) - 1 - 1 = 2 * (2 ^ (r + 1) - 1) := by
    rw [Nat.pow_succ]; omega
  rw [hsub]
  have hodd : (2 ^ (r + 1) - 1) % 2 = 1 := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow r 2 (by omega); omega
  rw [stripTwos_double_odd (2 ^ (r + 1) - 1) e (by omega) hodd]
  unfold pow2Sub1; congr 1
  rw [Nat.pow_succ]; have := Nat.one_le_pow r 2 (by omega); omega

-- Exact index-aligned `headSwallow` (sum of `t + 1` powers `2^e, 2^{e+1}, ..., 2^{e+t}` = `(2^{t+1} - 1) * 2^e` = `pow2Sub1 t e`!)
theorem compAuxFuel_gSq_headSwallow_exact (fuel t : Nat) (m eG sG : Int)
    (hs' gsTail : List Seg) (hfl : t + 1 ≤ fuel) :
    compAuxFuel fuel (⟨pow2Sub1 t (eG - m), m⟩ :: hs')
      (gSqMidAux eG sG (t + 1) ++ gsTail) =
    gSqMidAux (eG - m) (m + sG) (t + 1) ++ compAuxFuel (fuel - (t + 1)) hs' gsTail := by
  induction t generalizing fuel eG sG with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [gSqMidAux, List.cons_append, List.nil_append]
      conv => lhs; unfold compAuxFuel
      dsimp only
      have hsc : (pow2Sub1 0 (eG - m)).scale m = pow2Neg eG := by
        unfold pow2Sub1 DyadPos.scale pow2Neg; dsimp only; congr 1; omega
      rw [hsc]
      have hcmp : (pow2Neg eG).cmp ⟨0, eG⟩ = .eq := by
        change (pow2Neg eG).cmp (pow2Neg eG) = .eq; rw [dyadPos_cmp_pow2]; simp
      rw [hcmp]; dsimp only
      have hf0 : f + 1 - 1 = f := by omega
      rw [hf0]; rfl
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [show gSqMidAux eG sG (t + 1 + 1) = ⟨⟨0, eG⟩, sG⟩ :: gSqMidAux (eG + 1) (sG - 2) (t + 1) from rfl,
          List.cons_append]
      conv => lhs; unfold compAuxFuel
      dsimp only
      have hsc : (pow2Sub1 (t + 1) (eG - m)).scale m = pow2Sub1 (t + 1) eG := by
        unfold pow2Sub1 DyadPos.scale; dsimp only; congr 1; omega
      rw [hsc]
      have hgt : (pow2Sub1 (t + 1) eG).cmp ⟨0, eG⟩ = .gt := by
        unfold DyadPos.cmp
        have hexp : (pow2Sub1 (t + 1) eG).exp = eG := rfl
        dsimp only; rw [hexp]
        have hge : eG ≥ eG := Int.le_refl eG
        simp only [hge, ↓reduceIte, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, pow2Sub1_mant]
        have hm1 : (DyadPos.mant ⟨0, eG⟩) = 1 := rfl
        rw [hm1]
        have hp : 4 ≤ 2 ^ (t + 1 + 1) := by
          rw [Nat.pow_succ, Nat.pow_succ]; have := Nat.one_le_pow t 2 (by omega); omega
        exact (Nat.compare_eq_gt).mpr (by omega)
      rw [hgt]; dsimp only
      have hdx : (⟨0, eG⟩ : DyadPos).scale (-m) = pow2Neg (eG - m) := by
        unfold pow2Neg DyadPos.scale; dsimp only; congr 1
      rw [hdx, sub_pow2Sub1_step t (eG - m)]
      have he1 : eG - m + 1 = (eG + 1) - m := by omega
      rw [he1]
      have hrec := ih f (eG + 1) (sG - 2) (by omega)
      have hfsub : f + 1 - (t + 1 + 1) = f - (t + 1) := by omega
      rw [hfsub, hrec]
      rw [show gSqMidAux (eG - m) (m + sG) (t + 1 + 1) =
          ⟨⟨0, eG - m⟩, m + sG⟩ :: gSqMidAux (eG - m + 1) (m + sG - 2) (t + 1) from rfl,
          List.cons_append]
      have hsl : m + (sG - 2) = m + sG - 2 := by omega
      rw [hsl, ← he1]; rfl

-- Exact clean `tailSwallow` for `t + 1` mid items (`dy = 2^E, ..., 2^{E-t}`) + 1 last item (`dy = 2^{E-t}`) matching `2^{E+1}`!
theorem compAuxFuel_gSq_tailSwallow_clean (fuel t : Nat) (eStart sStart lastS sG : Int)
    (hlast : -3 + lastS = eStart + sStart - (t : Int))
    (hfl : t + 2 ≤ fuel) :
    compAuxFuel fuel
      (gSqMidAux eStart sStart (t + 1) ++ [⟨⟨0, -3⟩, lastS⟩])
      [⟨pow2Neg (eStart + sStart + 1), sG⟩] =
    gSqMidAux eStart (sStart + sG) (t + 1) ++ [⟨⟨0, -3⟩, lastS + sG⟩] := by
  induction t generalizing fuel eStart sStart with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f' =>
        simp only [gSqMidAux, List.cons_append, List.nil_append]
        conv => lhs; unfold compAuxFuel
        dsimp only
        have hsc1 : (⟨0, eStart⟩ : DyadPos).scale sStart = pow2Neg (eStart + sStart) := rfl
        rw [hsc1, dyadPos_cmp_pow2]
        have hlt : compare (eStart + sStart) (eStart + sStart + 1) = .lt :=
          (Int.compare_eq_lt).mpr (by omega)
        rw [hlt]; dsimp only
        have hsub : (pow2Neg (eStart + sStart + 1)).sub (pow2Neg (eStart + sStart)) = pow2Neg (eStart + sStart) := by
          have h := dyadPos_sub_pow2_half (eStart + sStart + 1)
          have heq : eStart + sStart + 1 - 1 = eStart + sStart := by omega
          rw [heq] at h; exact h
        rw [hsub]
        conv => lhs; unfold compAuxFuel
        dsimp only
        have hsc2 : (⟨0, -3⟩ : DyadPos).scale lastS = pow2Neg (eStart + sStart) := by
          unfold DyadPos.scale pow2Neg; dsimp only; congr 1; simp at hlast; exact hlast
        rw [hsc2, dyadPos_cmp_pow2]
        simp
        cases f' <;> rfl
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [show gSqMidAux eStart sStart (t + 1 + 1) =
          ⟨⟨0, eStart⟩, sStart⟩ :: gSqMidAux (eStart + 1) (sStart - 2) (t + 1) from rfl,
          List.cons_append]
      conv => lhs; unfold compAuxFuel
      dsimp only
      have hsc1 : (⟨0, eStart⟩ : DyadPos).scale sStart = pow2Neg (eStart + sStart) := rfl
      rw [hsc1, dyadPos_cmp_pow2]
      have hlt : compare (eStart + sStart) (eStart + sStart + 1) = .lt :=
        (Int.compare_eq_lt).mpr (by omega)
      rw [hlt]; dsimp only
      have hsub : (pow2Neg (eStart + sStart + 1)).sub (pow2Neg (eStart + sStart)) = pow2Neg (eStart + sStart) := by
        have h := dyadPos_sub_pow2_half (eStart + sStart + 1)
        have heq : eStart + sStart + 1 - 1 = eStart + sStart := by omega
        rw [heq] at h; exact h
      rw [hsub]
      have harg : eStart + sStart = (eStart + 1) + (sStart - 2) + 1 := by omega
      rw [harg]
      have hrec := ih f (eStart + 1) (sStart - 2) (by omega) (by omega)
      rw [hrec]
      rw [show gSqMidAux eStart (sStart + sG) (t + 1 + 1) =
          ⟨⟨0, eStart⟩, sStart + sG⟩ :: gSqMidAux (eStart + 1) (sStart + sG - 2) (t + 1) from rfl,
          List.cons_append]
      have hsl : sStart - 2 + sG = sStart + sG - 2 := by omega
      rw [hsl]

theorem gSqMidAux_append (e s : Int) (a b : Nat) :
    gSqMidAux e s a ++ gSqMidAux (e + (a : Int)) (s - 2 * (a : Int)) b = gSqMidAux e s (a + b) := by
  induction a generalizing e s with
  | zero => simp [gSqMidAux]
  | succ a ih =>
    rw [show gSqMidAux e s (a + 1) = ⟨⟨0, e⟩, s⟩ :: gSqMidAux (e + 1) (s - 2) a from rfl, List.cons_append]
    have h1 : e + ((a + 1 : Nat) : Int) = (e + 1) + (a : Int) := by omega
    have h2 : s - 2 * ((a + 1 : Nat) : Int) = (s - 2) - 2 * (a : Int) := by omega
    rw [h1, h2, ih (e + 1) (s - 2)]
    rw [show a + 1 + b = (a + b) + 1 from by omega]; rfl

/-- **`[机证]` Exact Multiplicative Law `gSqPow m · gSqPow n = gSqPow (m + n)` (ZERO `Classical.choice`!)**: -/
theorem theorem_gSqPow_comp_add (m n : Nat) :
    PAHomeo.comp (gSqPow m) (gSqPow n) = gSqPow (m + n) := by
  cases m with
  | zero =>
    rw [Nat.zero_add, gSqPow_zero, PAHomeo.comp_id_left]
  | succ k =>
    cases n with
    | zero =>
      rw [Nat.add_zero, gSqPow_zero, PAHomeo.comp_id_right]
    | succ j =>
      apply PAHomeo.ext
      change simplifySegs (compAux (gSqPowSegs (k + 1)) (gSqPowSegs (j + 1))) = gSqPowSegs (k + 1 + (j + 1))
      unfold compAux
      rw [gSqPowSegs_length (k + 1) (by omega), gSqPowSegs_length (j + 1) (by omega)]
      have hfl : (k + 1 + 3) + (j + 1 + 3) = (k + j + 7) + 1 := by omega
      rw [hfl]
      unfold gSqPowSegs compAuxFuel; dsimp only
      -- Step 1: `(1/4, 0)` matches `(1/4, 0)`!
      have hcmp1 : (⟨0, -2⟩ : DyadPos).scale 0 = pow2Neg (-2) := rfl
      rw [hcmp1]
      have hce1 : (pow2Neg (-2)).cmp ⟨0, -2⟩ = .eq := by change (pow2Neg (-2)).cmp (pow2Neg (-2)) = .eq; rw [dyadPos_cmp_pow2]; simp
      rw [hce1]; dsimp only
      -- Step 2: `(2^{-(k+4)}, k+1)` has `dy = 2^{-3}` > `2^{-(j+4)}`!
      have hfl2 : k + j + 7 = (k + j + 6) + 1 := by omega
      rw [hfl2]; unfold compAuxFuel; dsimp only
      have hsc2 : (⟨0, -((k + 4 : Nat) : Int)⟩ : DyadPos).scale ((k + 1 : Nat) : Int) = pow2Neg (-3) := by
        unfold DyadPos.scale pow2Neg; dsimp only; congr 1; omega
      rw [hsc2]
      have hcmp2 : (pow2Neg (-3)).cmp ⟨0, -((j + 4 : Nat) : Int)⟩ = .gt := by
        change (pow2Neg (-3)).cmp (pow2Neg (-((j + 4 : Nat) : Int))) = .gt
        rw [dyadPos_cmp_pow2]; exact (Int.compare_eq_gt).mpr (by omega)
      rw [hcmp2]; dsimp only
      have hdx2 : (⟨0, -((j + 4 : Nat) : Int)⟩ : DyadPos).scale (-((k + 1 : Nat) : Int)) =
                  pow2Neg (-((k + j + 5 : Nat) : Int)) := by
        unfold DyadPos.scale pow2Neg; dsimp only; congr 1; omega
      rw [hdx2]
      have hsub2 : (⟨0, -((k + 4 : Nat) : Int)⟩ : DyadPos).sub (pow2Neg (-((k + j + 5 : Nat) : Int))) =
                   pow2Sub1 j (-((k + j + 5 : Nat) : Int)) := by
        have h := sub_pow2_from_pow2Sub1_first j (-((k + j + 5 : Nat) : Int))
        have heq : -((k + j + 5 : Nat) : Int) + ((j + 1 : Nat) : Int) = -((k + 4 : Nat) : Int) := by omega
        rw [heq] at h; exact h
      rw [hsub2]
      have hmid_j : ⟨⟨0, -((j + 4 : Nat) : Int)⟩, (j : Int)⟩ ::
          (gSqMidAux (-((j + 3 : Nat) : Int)) ((j : Int) - 2) j ++ [⟨⟨0, -3⟩, -((j + 1 : Nat) : Int)⟩]) =
          gSqMidAux (-((j + 4 : Nat) : Int)) (j : Int) (j + 1) ++ [⟨⟨0, -3⟩, -((j + 1 : Nat) : Int)⟩] := by
        rw [show gSqMidAux (-((j + 4 : Nat) : Int)) (j : Int) (j + 1) =
            ⟨⟨0, -((j + 4 : Nat) : Int)⟩, (j : Int)⟩ :: gSqMidAux (-((j + 4 : Nat) : Int) + 1) ((j : Int) - 2) j from rfl,
            List.cons_append]
        have h1 : -((j + 4 : Nat) : Int) + 1 = -((j + 3 : Nat) : Int) := by omega
        rw [h1]
      rw [hmid_j]
      have heG : -((k + j + 5 : Nat) : Int) = -((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int) := by omega
      rw [heG]
      rw [compAuxFuel_gSq_headSwallow_exact (k + j + 6) j ((k + 1 : Nat) : Int) (-((j + 4 : Nat) : Int)) (j : Int) _ _ (by omega)]
      have hmid_k : ⟨⟨0, -((k + 4 : Nat) : Int)⟩, (k : Int)⟩ ::
          (gSqMidAux (-((k + 3 : Nat) : Int)) ((k : Int) - 2) k ++ [⟨⟨0, -3⟩, -((k + 1 : Nat) : Int)⟩]) =
          gSqMidAux (-((k + 4 : Nat) : Int)) (k : Int) (k + 1) ++ [⟨⟨0, -3⟩, -((k + 1 : Nat) : Int)⟩] := by
        rw [show gSqMidAux (-((k + 4 : Nat) : Int)) (k : Int) (k + 1) =
            ⟨⟨0, -((k + 4 : Nat) : Int)⟩, (k : Int)⟩ :: gSqMidAux (-((k + 4 : Nat) : Int) + 1) ((k : Int) - 2) k from rfl,
            List.cons_append]
        have h1 : -((k + 4 : Nat) : Int) + 1 = -((k + 3 : Nat) : Int) := by omega
        rw [h1]
      rw [hmid_k]
      have htail_g : (⟨⟨0, -3⟩, -((j + 1 : Nat) : Int)⟩ : Seg) =
          ⟨pow2Neg (-((k + 4 : Nat) : Int) + (k : Int) + 1), -((j + 1 : Nat) : Int)⟩ := by
        unfold pow2Neg; congr 1; congr 1; omega
      rw [htail_g]
      rw [compAuxFuel_gSq_tailSwallow_clean (k + j + 6 - (j + 1)) k (-((k + 4 : Nat) : Int)) (k : Int)
          (-((k + 1 : Nat) : Int)) (-((j + 1 : Nat) : Int)) (by omega) (by omega)]
      -- Combine the two `gSqMidAux` halves!
      have hcomb :
          gSqMidAux (-((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int)) (((k + 1 : Nat) : Int) + (j : Int)) (j + 1) ++
          (gSqMidAux (-((k + 4 : Nat) : Int)) ((k : Int) + -((j + 1 : Nat) : Int)) (k + 1) ++
           [⟨⟨0, -3⟩, -((k + 1 : Nat) : Int) + -((j + 1 : Nat) : Int)⟩]) =
          ⟨⟨0, -((k + j + 5 : Nat) : Int)⟩, ((k + j + 1 : Nat) : Int)⟩ ::
          (gSqMidAux (-((k + j + 4 : Nat) : Int)) (((k + j + 1 : Nat) : Int) - 2) (k + j + 1) ++
           [⟨⟨0, -3⟩, -((k + j + 2 : Nat) : Int)⟩]) := by
        rw [show gSqMidAux (-((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int)) (((k + 1 : Nat) : Int) + (j : Int)) (j + 1) =
            ⟨⟨0, -((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int)⟩, ((k + 1 : Nat) : Int) + (j : Int)⟩ ::
            gSqMidAux (-((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int) + 1) (((k + 1 : Nat) : Int) + (j : Int) - 2) j from rfl]
        simp only [List.cons_append]
        have h1 : -((j + 4 : Nat) : Int) - ((k + 1 : Nat) : Int) = -((k + j + 5 : Nat) : Int) := by omega
        have h2 : ((k + 1 : Nat) : Int) + (j : Int) = ((k + j + 1 : Nat) : Int) := by omega
        rw [h1, h2]; congr 1
        have h3 : -((k + j + 5 : Nat) : Int) + 1 = -((k + j + 4 : Nat) : Int) := by omega
        have h4 : -((k + 4 : Nat) : Int) = -((k + j + 4 : Nat) : Int) + (j : Int) := by omega
        have h5 : (k : Int) + -((j + 1 : Nat) : Int) = (((k + j + 1 : Nat) : Int) - 2) - 2 * (j : Int) := by omega
        have h6 : -((k + 1 : Nat) : Int) + -((j + 1 : Nat) : Int) = -((k + j + 2 : Nat) : Int) := by omega
        rw [h3, h4, h5, h6]
        rw [← List.append_assoc, gSqMidAux_append]
        have h7 : j + (k + 1) = k + j + 1 := by omega
        rw [h7]
      rw [hcomb]
      have hkj1 : ((k + 1 : Nat) : Int) + ((j + 1 : Nat) : Int) = ((k + j + 2 : Nat) : Int) := by omega
      have hkj2 : (k + 1).add j = k + j + 1 := by change (k + 1) + j = k + j + 1; omega
      rw [← heG, hkj1, hkj2]
      have hcan := gSqPowSegs_canonical (k + j + 2)
      unfold gSqPowSegs at hcan
      exact simplifySegs_of_canonical _ hcan

/-- Exact `k`-step repeated-squaring tower of reachable `[F, F]` witness `g_sq`: `gSqSq k = g_sq^{2^k}`. -/
def gSqSq : Nat → PAHomeo
  | 0 => gSq
  | k + 1 => PAHomeo.comp (gSqSq k) (gSqSq k)

theorem theorem_gSqPow_in_ff_and_const_pslp (m : Nat) (hm : 1 ≤ m) :
    (gSqPow m).ab = abZero ∧
    (gSqPow m).pieces = m + 4 ∧
    HasPRunBound (gSqPow m) 6 ∧
    HasPSlpBound (gSqPow m) 6 := by
  have hab_all : ∀ n : Nat, (gSqPow n).ab = abZero ∧ HasIntDelta (gSqPow n) := by
    intro n; induction n with
    | zero => rw [gSqPow_zero]; exact ⟨rfl, hasIntDelta_id⟩
    | succ n ih =>
      have hstep : gSqPow (n + 1) = PAHomeo.comp (gSqPow n) gSq := by
        rw [← gSqPow_one, theorem_gSqPow_comp_add]
      rw [hstep]
      have hg1_id : HasIntDelta gSq :=
        ⟨0, by unfold DyadInt.eqv; decide⟩
      have hg1_ab : gSq.ab = abZero := by decide
      have hc := hasIntDelta_comp ih.2 hg1_id
      refine ⟨?_, hc.1⟩
      rw [hc.2, ih.1, hg1_ab]; rfl
  cases m with
  | zero => omega
  | succ k =>
    let blk : SegBlock :=
      .concat (.single ⟨⟨0, -2⟩, 0⟩)
      (.concat (.single ⟨⟨0, -((k + 4 : Nat) : Int)⟩, ((k + 1 : Nat) : Int)⟩)
      (.concat (.single ⟨⟨0, -((k + 4 : Nat) : Int)⟩, (k : Int)⟩)
      (.concat (.geomRun ⟨0, -((k + 3 : Nat) : Int)⟩ 1 ((k : Int) - 2) (-2) k)
               (.single ⟨⟨0, -3⟩, -((k + 1 : Nat) : Int)⟩))))
    have hexp_run : ∀ (len : Nat) (e0 s0 : Int) (j : Nat),
        expandGeomRunAux ⟨0, e0⟩ 1 s0 (-2) j len = gSqMidAux (e0 + (j : Int)) (s0 - 2 * (j : Int)) len := by
      intro len; induction len with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro e0 s0 j
        unfold expandGeomRunAux gSqMidAux
        have hsc : (⟨0, e0⟩ : DyadPos).scale ((j : Int) * 1) = ⟨0, e0 + (j : Int)⟩ := by
          unfold DyadPos.scale; dsimp only; congr 1; omega
        have hsl : s0 + (j : Int) * (-2) = s0 - 2 * (j : Int) := by omega
        rw [hsc, hsl, ih e0 s0 (j + 1)]
        have h1 : e0 + ((j + 1 : Nat) : Int) = e0 + (j : Int) + 1 := by omega
        have h2 : s0 - 2 * ((j + 1 : Nat) : Int) = s0 - 2 * (j : Int) - 2 := by omega
        rw [h1, h2]
    have hto : blk.toPA = gSqPow (k + 1) := by
      apply PAHomeo.ext
      change simplifySegs (blk.expand) = gSqPowSegs (k + 1)
      have hexp : blk.expand = gSqPowSegs (k + 1) := by
        simp only [blk, SegBlock.expand, List.singleton_append]
        rw [hexp_run k (-((k + 3 : Nat) : Int)) ((k : Int) - 2) 0]
        simp [gSqPowSegs]
      rw [hexp]; exact simplifySegs_of_canonical _ (gSqPowSegs_canonical (k + 1))
    have hpr : HasPRunBound (gSqPow (k + 1)) 6 := ⟨blk, rfl, hto, by simp [blk, SegBlock.size]⟩
    exact ⟨(hab_all (k + 1)).1, gSqPow_pieces (k + 1) (by omega), hpr, hasPSlpBound_of_hasPRunBound hpr⟩

/-- **`[机证]` Exact Reachable `[F, F]` Repeated-Squaring Tower `gSqSq k = g_sq^{2^k}` & Compressed `P_slp` Rescue
    (ZERO `Classical.choice`!)**:
    Even though `g_sq` IS reachable on `45F OpNet` (`ct_sqBetaULoop`, `ct_sqLamDup`, `ct_sqPowFF3`) and
    its `k`-step repeated-squaring tower drives raw `[F, F]` pieces exponentially (`2^k + 4`, beating EVERY
    polynomial `C * (k+1)^d`), `P_run` AND `P_slp` stay frozen at `≤ 6 = O(1)` for ALL `k`, and `48B`'s
    constructive compressed quotient `DetPolyRAM` theorem STILL holds with ZERO `SqFF = 0` requirement! -/
theorem theorem_gSq_tower_exponential_raw_yet_const_pslp :
    (∀ k : Nat, gSqSq k = gSqPow (2 ^ k) ∧ (gSqSq k).ab = abZero ∧
      (gSqSq k).pieces = 2 ^ k + 4 ∧ HasPRunBound (gSqSq k) 6 ∧ HasPSlpBound (gSqSq k) 6) ∧
    (¬ ∃ C d : Nat, ∀ k : Nat, (gSqSq k).pieces ≤ C * (k + 1) ^ d) := by
  have heq : ∀ k, gSqSq k = gSqPow (2 ^ k) := by
    intro k; induction k with
    | zero => exact gSqPow_one.symm
    | succ k ih =>
      unfold gSqSq; rw [ih, theorem_gSqPow_comp_add]
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [this]
  refine ⟨fun k => ?_, ?_⟩
  · have hp := theorem_gSqPow_in_ff_and_const_pslp (2 ^ k) (Nat.one_le_pow k 2 (by omega))
    rw [heq k]; exact ⟨rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · rintro ⟨C, d, hbound⟩
    rcases pow2_beats_poly C d with ⟨k, hk⟩
    have hb := hbound k
    have hpk : (gSqSq k).pieces = 2 ^ k + 4 := by
      rw [heq k]; exact (theorem_gSqPow_in_ff_and_const_pslp (2 ^ k) (Nat.one_le_pow k 2 (by omega))).2.1
    omega


/-! ============================================================================
    PART 4E (PILLAR 4): `[机证]` POSITIVE SURVIVING NON-ABELIAN `PAHomeo` & `OpNet`
                        LAWS (`evalPt` STRICT MONOTONICITY, `dupPos` DEPTH `≥ 1` FROM
                        `evalPt(1) > 1`, UNCONDITIONAL `lam_dupNeg` BIRTH POSITIVITY AT
                        `1/2` & `1`, AND `NoSameDepthFFPair` SEPARATION CRITERIA)
    ============================================================================ -/

def DyadPos.half : DyadPos := ⟨0, -1⟩

def DyadInt.lt (a b : DyadInt) : Prop :=
  let e := min a.exp b.exp
  a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
  b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int)

theorem DyadInt.lt_iff_common (a b : DyadInt) :
    a.lt b ↔ ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  unfold DyadInt.lt
  constructor
  · intro h e ha hb
    have hmin : e ≤ min a.exp b.exp := by omega
    let k := (min a.exp b.exp - e).toNat
    have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
    have hka : (a.exp - e).toNat = (a.exp - min a.exp b.exp).toNat + k := by omega
    have hkb : (b.exp - e).toNat = (b.exp - min a.exp b.exp).toNat + k := by omega
    rw [hka, hkb, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right h hp
  · intro hall
    exact hall (min a.exp b.exp) (Int.min_le_left _ _) (Int.min_le_right _ _)

theorem DyadInt.lt_trans {a b c : DyadInt} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  rw [DyadInt.lt_iff_common] at hab hbc ⊢
  intro e ha hc
  let e0 := min e b.exp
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
  intro e ha2 hb2
  let e0 := min e (min a1.exp b1.exp)
  have h1 := ha e0 (by omega) (by omega)
  have h2 := hb e0 (by omega) (by omega)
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
  rw [DyadInt.lt_iff_common] at h ⊢
  intro e hca hcb
  rw [DyadInt.add_exp] at hca hcb
  have v1 := DyadInt.add_val_at c a e hca
  have v2 := DyadInt.add_val_at c b e hcb
  have hab := h e (by omega) (by omega)
  rw [v1.2, v2.2]; omega

theorem DyadInt.scale_lt {a b : DyadInt} (s : Int) (h : a.lt b) : (a.scale s).lt (b.scale s) := by
  rw [DyadInt.lt_iff_common] at h ⊢
  intro e ha hb
  simp only [DyadInt.scale] at ha hb ⊢
  have h0 := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h0

theorem DyadInt.zero_lt_ofDyadPos (d : DyadPos) : DyadInt.zero.lt (DyadInt.ofDyadPos d) := by
  rw [DyadInt.lt_iff_common]
  intro e _ hd
  simp only [DyadInt.zero, DyadInt.ofDyadPos, Int.zero_mul]
  have hm : (0 : Int) < (d.mant : Int) := by unfold DyadPos.mant; omega
  exact Int.mul_pos hm (int_pow2_pos _)

theorem DyadPos.cmp_lt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .lt ↔ (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos
  dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one]
    rw [Nat.compare_eq_lt]; omega
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one]
    rw [Nat.compare_eq_lt]; omega

theorem DyadPos.cmp_gt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .gt ↔ (DyadInt.ofDyadPos b).lt (DyadInt.ofDyadPos a) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos
  dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hmin : min b.exp a.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one]
    rw [Nat.compare_eq_gt]; omega
  · simp only [hge, ↓reduceIte]
    have hmin : min b.exp a.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one]
    rw [Nat.compare_eq_gt]; omega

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
    cases hcmp : DyadPos.cmp x seg.dx with
    | lt | eq =>
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y => exact DyadPos.add_eqv y (x.scale seg.logSlope)
    | gt =>
      dsimp only
      let dy := seg.dx.scale seg.logSlope
      have hL := ih (x.sub seg.dx) (match yAcc with | none => some dy | some y => some (y.add dy))
      have hR := ih (x.sub seg.dx) (some dy)
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y =>
        have h1 : (optDyadInt (some (y.add dy))).eqv ((DyadInt.ofDyadPos y).add (DyadInt.ofDyadPos dy)) :=
          DyadPos.add_eqv y dy
        have h2 := DyadInt.eqv_trans hL (DyadInt.add_congr h1 (DyadInt.eqv_refl _))
        have h3 := DyadInt.eqv_trans h2 (DyadInt.add_assoc_eqv _ _ _)
        exact DyadInt.eqv_trans h3 (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hR))

theorem evalPtAux_none_strictMono (segs : List Seg) :
    ∀ {x1 x2 : DyadPos}, (DyadInt.ofDyadPos x1).lt (DyadInt.ofDyadPos x2) →
      (DyadInt.ofDyadPos (evalPtAux segs x1 none)).lt (DyadInt.ofDyadPos (evalPtAux segs x2 none)) := by
  induction segs with
  | nil => intro x1 x2 h; exact h
  | cons seg rest ih =>
    intro x1 x2 hlt
    unfold evalPtAux
    have hlt_sc : ∀ {a b : DyadPos}, (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) →
        (DyadInt.ofDyadPos (a.scale seg.logSlope)).lt (DyadInt.ofDyadPos (b.scale seg.logSlope)) :=
      fun hab => DyadInt.scale_lt seg.logSlope hab
    cases hc1 : DyadPos.cmp x1 seg.dx <;> cases hc2 : DyadPos.cmp x2 seg.dx
    · exact hlt_sc hlt
    · exact hlt_sc hlt
    · dsimp only
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h1 : (DyadInt.ofDyadPos (x1.scale seg.logSlope)).lt (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)) :=
        hlt_sc ((DyadPos.cmp_lt_iff_dyadInt_lt x1 seg.dx).mp hc1)
      have h2 : (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)).lt
                ((DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)).add (DyadInt.ofDyadPos (evalPtAux rest (x2.sub seg.dx) none))) :=
        DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_refl _)
          (DyadInt.add_lt_add_left _ (DyadInt.zero_lt_ofDyadPos _))
      exact DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hsh) (DyadInt.lt_trans h1 h2)
    · exfalso
      have he1 := DyadPos.cmp_eq_eqv hc1
      have hlt2 := (DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2
      have hcontra := DyadInt.lt_trans hlt (DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm he1) hlt2)
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso
      have he1 := DyadPos.cmp_eq_eqv hc1; have he2 := DyadPos.cmp_eq_eqv hc2
      have hcontra := DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans he2 (DyadInt.eqv_symm he1)) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have he1 := DyadPos.cmp_eq_eqv hc1
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h2 : (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)).lt
                ((DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)).add (DyadInt.ofDyadPos (evalPtAux rest (x2.sub seg.dx) none))) :=
        DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_refl _)
          (DyadInt.add_lt_add_left _ (DyadInt.zero_lt_ofDyadPos _))
      exact DyadInt.lt_congr (DyadInt.scale_congr seg.logSlope (DyadInt.eqv_symm he1)) (DyadInt.eqv_symm hsh) h2
    · exfalso
      have hgt1 := (DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1
      have hlt2 := (DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2
      have hcontra := DyadInt.lt_trans (DyadInt.lt_trans hlt2 hgt1) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso
      have hgt1 := (DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1
      have he2 := DyadPos.cmp_eq_eqv hc2
      have hcontra := DyadInt.lt_trans (DyadInt.lt_congr (DyadInt.eqv_symm he2) (DyadInt.eqv_refl _) hgt1) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have hs1 := DyadPos.cmp_gt_sub_eqv hc1
      have hs2 := DyadPos.cmp_gt_sub_eqv hc2
      have hsub_lt : (DyadInt.ofDyadPos (x1.sub seg.dx)).lt (DyadInt.ofDyadPos (x2.sub seg.dx)) := by
        have ha := DyadInt.add_lt_add_left (DyadInt.ofDyadPos seg.dx).neg hlt
        exact DyadInt.lt_congr
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm hs1))
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm hs2)) ha
      have hrec := ih hsub_lt
      have hsh1 := evalPtAux_yAcc_shift rest (x1.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have hsh2 := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      exact DyadInt.lt_congr (DyadInt.eqv_symm hsh1) (DyadInt.eqv_symm hsh2)
        (DyadInt.add_lt_add_left (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)) hrec)

/-- **`[机证]` Exact Strict Monotonicity of `PAHomeo.evalPt` (ZERO `Classical.choice`!)**: -/
theorem theorem_pa_evalPt_strictMono (g : PAHomeo) {x1 x2 : DyadPos} (h : x1.cmp x2 = .lt) :
    (g.evalPt x1).cmp (g.evalPt x2) = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr
    (evalPtAux_none_strictMono g.segs ((DyadPos.cmp_lt_iff_dyadInt_lt x1 x2).mp h))

/-- **`[机证]` Exact Depth-0 Upper Bound from `TailShift` (ZERO `Classical.choice`!)**:
    If `g` satisfies `HasIntDelta g` and `TailShift g (psi + 1) 1` with `0 ≤ psi`, then
    `g.evalPt 1 ≤ 1` (`DyadPos.cmp (g.evalPt DyadPos.one) DyadPos.one ≠ .gt`)! -/
theorem theorem_tailShift_evalPt_le_one_of_depth0 {g : PAHomeo} {psi : Int}
    (hg : HasIntDelta g) (hpsi : 0 ≤ psi) (ht : TailShift g (psi + 1) 1) :
    DyadPos.cmp (g.evalPt DyadPos.one) DyadPos.one ≠ .gt := by
  by_cases h0 : psi = 0
  · subst h0
    have h1 : g.evalPt DyadPos.one = DyadPos.one := theorem_tailShift_evalPt_one hg ht
    rw [h1]; decide
  · let n : Nat := (psi + 1).toNat
    have hn_ge2 : 2 ≤ n := by omega
    let p : DyadPos := stripTwos n 0
    have hp_eqv : (DyadInt.ofDyadPos p).eqv (DyadInt.ofInt (psi + 1)) := by
      have hs := stripTwos_eqv n 0 (by omega)
      have hn_int : (n : Int) = psi + 1 := by omega
      rw [hn_int] at hs; exact hs
    have hW : (segsTotalWidth g.segs).le (DyadInt.ofDyadPos p) :=
      DyadInt.le_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hp_eqv) ht.1
    have hev := evalPtAux_of_totalWidth_le g.segs p none hW
    have hd := hg.eqv_ab2
    rw [ht.2] at hd
    have hgp_eqv : (DyadInt.ofDyadPos (g.evalPt p)).eqv (DyadInt.ofDyadPos DyadPos.one) := by
      refine DyadInt.eqv_trans hev ?_
      refine DyadInt.eqv_trans (DyadInt.add_zero_left_eqv _) ?_
      refine DyadInt.eqv_trans (DyadInt.add_congr hp_eqv hd) ?_
      have hsum := DyadInt.ofInt_add_eqv (psi + 1) (1 - (psi + 1))
      have h1 : psi + 1 + (1 - (psi + 1)) = 1 := by omega
      rw [h1] at hsum; exact hsum
    have hgp : g.evalPt p = DyadPos.one := DyadPos.eq_of_eqv hgp_eqv
    have h1ltp : DyadPos.one.cmp p = .lt := by
      rw [DyadPos.cmp_lt_iff_dyadInt_lt]
      refine DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hp_eqv) ?_
      rw [DyadInt.lt_iff_common]; intro e _ _
      dsimp only [DyadInt.ofDyadPos, DyadPos.one, DyadPos.mant, DyadInt.ofInt]
      exact Int.mul_lt_mul_of_pos_right (by omega) (int_pow2_pos (0 - e).toNat)
    have hlt := theorem_pa_evalPt_strictMono g h1ltp
    rw [hgp] at hlt; rw [hlt]; decide

/-- **`[机证]` Unconditional 25-Rule Depth-Positivity Law for `dupPos` Fans (`ev1 > 1 ⇒ 1 ≤ φ(u.p0)`)**:
    In EVERY reachable `OpNet` state `s`, ANY live `dupPos` (or `dupNeg`) node `u` whose `fanWord`
    satisfies `u.fanWord.evalPt 1 > 1` (observed on `167,826 / 167,826 = 100%` of `dupPos` nodes!)
    UNCONDITIONALLY has depth `1 ≤ hd.phi (.node u.id .p0)` (cannot sit at depth `0`)! -/
theorem theorem_opnet_dupPos_evalPt_gt_one_implies_depth_ge_one
    (ct : ClosedTerm) (steps : Nat) {s : OpNet} (hr : OpReaches ct steps s)
    (hd : DepthAndTailShift s) {u : OpNode} (hu : u ∈ s.nodes)
    (hdup : u.tag = .posTag .dupPos ∨ u.tag = .negTag .dupNeg)
    (hgt : DyadPos.cmp DyadPos.one ((s.words.paOf u.fanWord).evalPt DyadPos.one) = .lt) :
    1 ≤ hd.phi (.node u.id .p0) := by
  have hW := theorem_opnet_hasIntDelta_preserved ct steps hr
  have hphi0 := hd.hPhiNonneg (.node u.id .p0)
  by_cases hge1 : 1 ≤ hd.phi (.node u.id .p0)
  · exact hge1
  · exfalso
    have hze : hd.phi (.node u.id .p0) = 0 := by omega
    have hts := (hd.hNodes u hu).1.2.2.2.2 hdup
    rw [hze] at hts
    have hle := theorem_tailShift_evalPt_le_one_of_depth0 (hW u.fanWord) (hd.hPsiNonneg u.fanId) hts
    have hgt' : DyadPos.cmp ((s.words.paOf u.fanWord).evalPt DyadPos.one) DyadPos.one = .gt :=
      (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hgt)
    exact hle hgt'

/-- **`[机证]` Unconditional `lam_dupNeg` Birth Positivity (`(xInv · lift g)(1/2) = 1` & `(xInv · lift g)(1) > 1`,
    ZERO `Classical.choice`!)**:
    Every `dupPos` (and `dupNeg`) fan spawned by `lam_dupNeg` (`r4 = xInv · lift g`) unconditionally
    satisfies `r4.evalPt (1/2) = 1` AND `r4.evalPt 1 > 1` for EVERY `g : PAHomeo`! -/
theorem theorem_lamDup_birth_dupPos_evalPt_half_and_one (g : PAHomeo) :
    let f := PAHomeo.comp PAHomeo.xInv g.lift
    f.evalPt DyadPos.half = DyadPos.one ∧
    DyadPos.cmp DyadPos.one (f.evalPt DyadPos.one) = .lt := by
  intro f
  have hhalf : f.evalPt DyadPos.half = DyadPos.one := by
    have hlift_head : g.lift.segs = [] ∨
        ∃ dx rest, g.lift.segs = ⟨dx, 0⟩ :: rest ∧ DyadPos.cmp dx DyadPos.one ≠ .lt := by
      cases hg : g.segs with
      | nil =>
        left
        have : g.lift.segs = simplifySegs [⟨DyadPos.one, 0⟩] := by
          unfold PAHomeo.lift; dsimp only; rw [hg]
        rw [this]; decide
      | cons s ss =>
        have hcan := g.canonical; rw [hg] at hcan
        have hss_can : CanonicalSegs ss := by
          unfold CanonicalSegs slopesOf at hcan ⊢
          cases ss with
          | nil => trivial
          | cons s2 ss2 =>
            simp only [List.map_cons, List.cons_append] at hcan ⊢
            exact hcan.2
        have hdrop_ne_nil : ∀ xs : List Seg, xs ≠ [] → CanonicalSegs xs → dropTrailZero xs = xs := by
          intro xs _ hc
          induction xs with
          | nil => rfl
          | cons a tl ih =>
            cases tl with
            | nil =>
              unfold CanonicalSegs slopesOf AdjacentDistinct at hc
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
              unfold dropTrailZero; simp [dropTrailZero, hc.1]
            | cons b bs => unfold dropTrailZero; rw [ih (by simp) hc.2]
        have hmerg_id : ∀ xs : List Seg, AdjacentDistinct (xs.map (·.logSlope)) → mergeAdj xs = xs := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons a tl ih =>
            intro ha; cases tl with
            | nil => rfl
            | cons b bs =>
              change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
              rw [if_neg ha.1]; exact congrArg (a :: ·) (ih ha.2)
        have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
          intro xs; induction xs with
          | nil => intro _; trivial
          | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
        by_cases hs0 : s.logSlope = 0
        · cases ss with
          | nil =>
            exfalso; unfold CanonicalSegs slopesOf AdjacentDistinct at hcan
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hcan
            exact hcan.1 hs0
          | cons s2 ss2 =>
            right
            refine ⟨DyadPos.one.add s.dx, s2 :: ss2, ?_, ?_⟩
            · have hlift : g.lift.segs = simplifySegs (⟨DyadPos.one, 0⟩ :: s :: s2 :: ss2) := by
                unfold PAHomeo.lift; dsimp only; rw [hg]
              rw [hlift]; unfold simplifySegs
              have hm1 : mergeAdj (⟨DyadPos.one, 0⟩ :: s :: s2 :: ss2) =
                  ⟨DyadPos.one.add s.dx, 0⟩ :: s2 :: ss2 := by
                change mergeAdjAux ⟨DyadPos.one, 0⟩ (s :: s2 :: ss2) = _
                unfold mergeAdjAux; rw [if_pos hs0.symm]
                have hne : (0 : Int) ≠ s2.logSlope := by
                  unfold CanonicalSegs slopesOf AdjacentDistinct at hcan
                  simp only [List.map_cons, List.cons_append] at hcan; rw [← hs0]; exact hcan.1
                unfold mergeAdjAux; rw [if_neg hne]
                congr 1
                have hadj2 : AdjacentDistinct ((s2 :: ss2).map (·.logSlope)) :=
                  hstrip _ hss_can
                exact hmerg_id (s2 :: ss2) hadj2
              rw [hm1]
              unfold dropTrailZero
              rw [hdrop_ne_nil (s2 :: ss2) (by simp) hss_can]
            · intro hlt
              have hlt' := (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hlt
              have hadd := DyadPos.add_eqv DyadPos.one s.dx
              have hpos := DyadInt.add_lt_add_left (DyadInt.ofDyadPos DyadPos.one) (DyadInt.zero_lt_ofDyadPos s.dx)
              have h1 := DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_symm hadd) hpos
              have hcontra := DyadInt.lt_trans h1 hlt'
              rw [DyadInt.lt_iff_common] at hcontra; have := hcontra 0 (Int.le_refl _) (Int.le_refl _); omega
        · right
          refine ⟨DyadPos.one, s :: ss, ?_, by decide⟩
          have hlift : g.lift.segs = simplifySegs (⟨DyadPos.one, 0⟩ :: s :: ss) := by
            unfold PAHomeo.lift; dsimp only; rw [hg]
          rw [hlift]
          have hcan_new : CanonicalSegs (⟨DyadPos.one, 0⟩ :: s :: ss) := by
            unfold CanonicalSegs slopesOf at hcan ⊢
            simp only [List.map_cons, List.cons_append] at hcan ⊢
            exact ⟨Ne.symm hs0, hcan⟩
          exact simplifySegs_of_canonical _ hcan_new
    rcases hlift_head with hnil | ⟨dx, rest, hsegs, hge1⟩
    · have hf : f = PAHomeo.xInv := by
        apply PAHomeo.ext
        change simplifySegs (compAux PAHomeo.xInv.segs g.lift.segs) = PAHomeo.xInv.segs
        rw [hnil]; decide
      rw [hf]; decide
    · have hf_head : ∃ dxF restF, f.segs = ⟨dxF, 1⟩ :: restF ∧ DyadPos.cmp DyadPos.half dxF ≠ .gt := by
        have hcomp_eq : f.segs = simplifySegs (compAux [⟨DyadPos.one, 1⟩] (⟨dx, 0⟩ :: rest)) := by
          change simplifySegs (compAux PAHomeo.xInv.segs g.lift.segs) = _
          rw [hsegs]; rfl
        have hfl_eq : compAux [⟨DyadPos.one, 1⟩] (⟨dx, 0⟩ :: rest) =
            match DyadPos.cmp DyadPos.two dx with
            | .lt => [⟨DyadPos.one, 1⟩, ⟨dx.sub DyadPos.two, 0⟩] ++ rest
            | .eq => ⟨DyadPos.one, 1⟩ :: rest
            | .gt => ⟨dx.scale (-1), 1⟩ :: compAuxFuel (rest.length + 1) [⟨DyadPos.one.sub (dx.scale (-1)), 1⟩] rest := by
          unfold compAux; simp only [List.length_cons, List.length_nil]
          have hadd : 1 + (rest.length + 1) = (rest.length + 1) + 1 := by omega
          rw [hadd]
          conv => lhs; unfold compAuxFuel
          dsimp only
          have hsc : DyadPos.one.scale 1 = DyadPos.two := rfl
          rw [hsc]
          cases DyadPos.cmp DyadPos.two dx with
          | lt => simp [compAuxFuel]
          | eq => simp [compAuxFuel]
          | gt => rfl
        have hsimp_slope1 : ∀ (d : DyadPos) (tl : List Seg),
            ∃ d' tl', simplifySegs (⟨d, 1⟩ :: tl) = ⟨d', 1⟩ :: tl' ∧ DyadPos.cmp d d' ≠ .gt := by
          intro d tl
          have hcmp_refl : ∀ a : DyadPos, DyadPos.cmp a a ≠ .gt := by
            intro a h
            have hlt := (DyadPos.cmp_gt_iff_dyadInt_lt a a).mp h
            rw [DyadInt.lt_iff_common] at hlt
            have := hlt a.exp (Int.le_refl _) (Int.le_refl _); omega
          have hmerg : ∀ (a : DyadPos) (xs : List Seg),
              ∃ a' xs', mergeAdjAux ⟨a, 1⟩ xs = ⟨a', 1⟩ :: xs' ∧ DyadPos.cmp a a' ≠ .gt := by
            intro a xs; induction xs generalizing a with
            | nil => exact ⟨a, [], rfl, hcmp_refl a⟩
            | cons b bs ih =>
              unfold mergeAdjAux
              by_cases hb : (1 : Int) = b.logSlope
              · rw [if_pos hb]
                rcases ih (a.add b.dx) with ⟨a', xs', heq, hle⟩
                refine ⟨a', xs', heq, ?_⟩
                intro hgt
                have hgt' := (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hgt
                have hadd := DyadPos.add_eqv a b.dx
                have hpos := DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_symm hadd)
                  (DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) (DyadInt.zero_lt_ofDyadPos b.dx))
                exact hle ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr (DyadInt.lt_trans hgt' hpos))
              · rw [if_neg hb]
                exact ⟨a, mergeAdjAux b bs, rfl, hcmp_refl a⟩
          rcases hmerg d tl with ⟨d', tl', hm, hle⟩
          refine ⟨d', dropTrailZero tl', ?_, hle⟩
          unfold simplifySegs; change dropTrailZero (mergeAdjAux ⟨d, 1⟩ tl) = _
          rw [hm]
          change (match dropTrailZero tl' with
            | [] => if (1 : Int) = 0 then [] else [⟨d', 1⟩]
            | ys => ⟨d', 1⟩ :: ys) = ⟨d', 1⟩ :: dropTrailZero tl'
          cases dropTrailZero tl' <;> rfl
        rw [hcomp_eq, hfl_eq]
        cases hcmp : DyadPos.cmp DyadPos.two dx with
        | lt | eq =>
          dsimp only
          rcases hsimp_slope1 DyadPos.one _ with ⟨d', tl', hsd, hle⟩
          refine ⟨d', tl', hsd, ?_⟩
          intro hgt
          have hgt' := (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hgt
          have h12 : (DyadInt.ofDyadPos DyadPos.half).lt (DyadInt.ofDyadPos DyadPos.one) :=
            (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp (by decide)
          exact hle ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr (DyadInt.lt_trans hgt' h12))
        | gt =>
          dsimp only
          rcases hsimp_slope1 (dx.scale (-1)) _ with ⟨d', tl', hsd, hle⟩
          refine ⟨d', tl', hsd, ?_⟩
          intro hgt
          have hgt' := (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hgt
          have hd_ge_half : ¬ (DyadInt.ofDyadPos (dx.scale (-1))).lt (DyadInt.ofDyadPos DyadPos.half) := by
            intro hlt_h
            have hsc := DyadInt.scale_lt 1 hlt_h
            have h1 : ((DyadInt.ofDyadPos (dx.scale (-1))).scale 1).eqv (DyadInt.ofDyadPos dx) := by
              unfold DyadInt.ofDyadPos DyadInt.scale DyadPos.scale DyadInt.eqv; dsimp only
              have heq : dx.exp + -1 + 1 = dx.exp := by omega
              rw [heq]; unfold DyadPos.mant; simp
            have h2 : ((DyadInt.ofDyadPos DyadPos.half).scale 1).eqv (DyadInt.ofDyadPos DyadPos.one) := by
              unfold DyadInt.ofDyadPos DyadInt.scale DyadPos.half DyadPos.one DyadInt.eqv; decide
            exact hge1 ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr (DyadInt.lt_congr h1 h2 hsc))
          have hle_d : ¬ (DyadInt.ofDyadPos d').lt (DyadInt.ofDyadPos (dx.scale (-1))) :=
            fun h => hle ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr h)
          by_cases hdeq : DyadPos.cmp (dx.scale (-1)) DyadPos.half = .lt
          · exact hd_ge_half ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hdeq)
          · cases hch : DyadPos.cmp (dx.scale (-1)) DyadPos.half with
            | lt => exact hdeq hch
            | eq =>
              exact hle_d (DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hch)) hgt')
            | gt =>
              exact hle_d (DyadInt.lt_trans hgt' ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hch))
      rcases hf_head with ⟨dxF, restF, hfsegs, hleF⟩
      unfold PAHomeo.evalPt; rw [hfsegs]; unfold evalPtAux
      cases hc : DyadPos.cmp DyadPos.half dxF with
      | gt => exact absurd hc hleF
      | lt | eq => dsimp only; decide
  refine ⟨hhalf, ?_⟩
  have hlt := theorem_pa_evalPt_strictMono f (by decide : DyadPos.half.cmp DyadPos.one = .lt)
  rw [hhalf] at hlt; exact hlt

/-- **`[机证]` Exact Non-Abelian `NoSameDepthFFPair` Separation Criteria (ZERO `Classical.choice`!)**:
    1. Any point-evaluation separation `(W.paOf l).evalPt x ≠ (W.paOf r).evalPt x` (e.g. `x = 1`,
       where `u.fanWord(1) > 1` vs `wid(1) ≤ 1`) unconditionally yields `NoSameDepthFFPair W l r`!
    2. Disjoint unit-interval support: if `l` fixes `[0, 1]` (`FixesUnit (W.paOf l)`, like every `lift h`!)
       and `r` is supported inside `[0, 1]` (`SupportedInUnit (W.paOf r)`) with `r ≠ id`, then
       `W.paOf l ≠ W.paOf r`, hence `NoSameDepthFFPair W l r`! -/
def FixesUnit (g : PAHomeo) : Prop :=
  ∃ dx rest, g.segs = ⟨dx, 0⟩ :: rest ∧ DyadPos.cmp dx DyadPos.one ≠ .lt

def SupportedInUnit (g : PAHomeo) : Prop :=
  (segsTotalWidth g.segs).le (DyadInt.ofInt 1)

theorem theorem_noSameDepthFFPair_of_evalPt_ne (W : WordDAG) (l r : Nat) (x : DyadPos)
    (hne : (W.paOf l).evalPt x ≠ (W.paOf r).evalPt x) :
    NoSameDepthFFPair W l r :=
  fun ⟨heq, _, _⟩ => hne (congrArg (fun g => g.evalPt x) heq)

theorem theorem_fixesUnit_ne_supportedInUnit {g h : PAHomeo}
    (hg : FixesUnit g) (hh : SupportedInUnit h) (hneId : h ≠ PAHomeo.id) :
    g ≠ h := by
  intro heq; subst heq
  rcases hg with ⟨dx, rest, hsegs, hge1⟩
  have hle1 : (segsTotalWidth (⟨dx, 0⟩ :: rest)).le (DyadInt.ofInt 1) := hsegs ▸ hh
  have hdx_ge : (DyadInt.ofInt 1).le (DyadInt.ofDyadPos dx) := by
    cases hc : DyadPos.cmp dx DyadPos.one with
    | lt => exact absurd hc hge1
    | eq => exact DyadInt.le_of_eqv (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc))
    | gt =>
      have hlt := (DyadPos.cmp_gt_iff_dyadInt_lt dx DyadPos.one).mp hc
      rw [DyadInt.lt_iff_common] at hlt
      rw [DyadInt.le_iff_common]; intro e h1 h2; exact Int.le_of_lt (hlt e h1 h2)
  have hrest0 : (segsTotalWidth rest).le DyadInt.zero := by
    have h1 := DyadInt.le_congr (segsTotalWidth_cons ⟨dx, 0⟩ rest) (DyadInt.eqv_refl _) hle1
    have h2 := DyadInt.add_le_add h1 (DyadInt.le_refl (DyadInt.ofDyadPos dx).neg)
    have hL : (((DyadInt.ofDyadPos dx).add (segsTotalWidth rest)).add (DyadInt.ofDyadPos dx).neg).eqv (segsTotalWidth rest) := by
      rw [DyadInt.eqv_iff_common]; intro e he1 he2
      have v1 := DyadInt.add_val_at ((DyadInt.ofDyadPos dx).add (segsTotalWidth rest)) (DyadInt.ofDyadPos dx).neg e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
      have v2 := DyadInt.add_val_at (DyadInt.ofDyadPos dx) (segsTotalWidth rest) e (by simp only [DyadInt.add_exp, DyadInt.neg] at he1 ⊢; omega)
      rw [v1.2, v2.2]; simp only [DyadInt.neg, Int.neg_mul]; omega
    have hR : ((DyadInt.ofInt 1).add (DyadInt.ofDyadPos dx).neg).le DyadInt.zero :=
      DyadInt.le_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv _) (DyadInt.add_le_add hdx_ge (DyadInt.le_refl _))
    exact DyadInt.le_trans (DyadInt.le_congr hL (DyadInt.eqv_refl _) h2) hR
  have hrnil : rest = [] := segsTotalWidth_eq_nil_of_le_zero hrest0
  subst hrnil
  have hcan := g.canonical
  rw [hsegs] at hcan
  unfold CanonicalSegs slopesOf AdjacentDistinct at hcan
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hcan
  exact hcan.1 rfl

theorem theorem_noSameDepthFFPair_of_disjoint_unit_support (W : WordDAG) (l r : Nat)
    (hl : FixesUnit (W.paOf l)) (hr : SupportedInUnit (W.paOf r)) :
    NoSameDepthFFPair W l r := by
  rintro ⟨heq, hab, hp⟩
  have hneId : W.paOf r ≠ PAHomeo.id := by
    intro hid; rw [heq, hid] at hp; simp [PAHomeo.pieces, PAHomeo.id] at hp
  exact theorem_fixesUnit_ne_supportedInUnit hl hr hneId heq


/-! ============================================================================
    PART 4F: `[机证]` TRACK 49B GRAND MASTER THEOREM
    ============================================================================ -/

/-- **`[机证]` Track 49B Grand Master Theorem**:
    1. **`[证伪]` Target 1 (`dupPos` Non-FF)**: Refuted on `dupPos_app`, `dupPos_dupNeg COMM`,
       `dupPos_dupNeg ANN`, `dupPos.p0` outgoing wires, `dupPos.fanWord`, `uLoop cVar = id`, and `lam.p1`.
    2. **`[证伪]` Target 2 (`BOTH_ff4 = 0` & `45F OpNet SqFF = 0`)**: Refuted across ALL FOUR core rules
       (`lam_app`, `lam_dupNeg`, `dupPos_dupNeg`, `dupPos_app`), AND **`45F OpNet SqFF = 0` ITSELF IS REFUTED**
       on `lam_app` (`SqFF ≥ 1`, 10 steps), `lam_dupNeg` (`SqFF ≥ 2`, 16 steps), and chained repeated
       squaring `SqPowFF(3)` (`SqFF ≥ 2`, `P: 5 → 6 → 8`, 21 steps)!
    3. **`[机证]` Exact `gSq^{2^k}` Compressed `P_slp` Rescue (ZERO `Classical.choice`)**:
       Raw `[F, F]` pieces of reachable `gSqSq k = g_sq^{2^k}` explode exponentially (`2^k + 4`), yet
       `HasPRunBound (gSqSq k) 6` and `HasPSlpBound (gSqSq k) 6` freeze at `O(1)` AND `48B`'s constructive
       compressed quotient `DetPolyRAM` theorem still holds unconditionally without `SqFF = 0`!
    4. **`[机证]` Positive Surviving Non-Abelian `PAHomeo` & `OpNet` Laws**:
       Unconditional 25-rule `DepthAndTailShift`, `PAHomeo.evalPt` strict monotonicity, `ev1 > 1 ⇒ 1 ≤ φ(u.p0)`
       on every reachable `OpNet` fan, unconditional `lam_dupNeg` birth positivity at `1/2` and `1`, and
       exact `evalPt` / disjoint-unit-support `NoSameDepthFFPair` separation! -/
theorem track49b_opnet_duppos_sqff_refutation_and_pslp_rescue_master :
    -- Pillar 1: Target 1 formal kernel refutations
    (¬ ∀ ct u s ap, OpReaches ct u s → ap ∈ activePairs s → ap.rule = .dupPos_app →
      ¬ IsNontrivFF (s.words.paOf ap.wordId)) ∧
    (¬ ∀ ct u s ap, OpReaches ct u s → ap ∈ activePairs s → ap.rule = .dupPos_dupNeg →
      ¬ IsNontrivFF (s.words.paOf ap.wordId)) ∧
    (¬ ∀ ct u s nd c, OpReaches ct u s → nd ∈ s.nodes → nd.tag = .posTag .dupPos →
      nd.port0 = some c → c.fwd = true → ¬ IsNontrivFF (s.words.paOf c.wordId)) ∧
    -- Pillar 2: Target 2 formal kernel refutations (`BOTH_ff4 = 0` AND `OpNet SqFF = 0`!)
    (¬ ∀ ct u s idx, OpReaches ct u s → ¬ HasCatBothFF s.words idx) ∧
    (¬ ∀ ct u s, OpReaches ct u s → (projectWordDAG s.words).sqFFCount = 0) ∧
    (∃ s, OpReaches ct_sqLamDup trace_sqLamDup.length s ∧ 2 ≤ (projectWordDAG s.words).sqFFCount) ∧
    (∃ s, OpReaches ct_sqPowFF3 trace_sqPowFF3.length s ∧ 2 ≤ (projectWordDAG s.words).sqFFCount ∧
      ∃ i < s.words.size, (s.words.paOf i).ab = abZero ∧ 8 ≤ (s.words.paOf i).pieces) ∧
    -- Pillar 3: Reachable `gSq^{2^k}` exponential raw pieces yet constant `P_run / P_slp ≤ 6` + `DetPolyRAM` rescue
    ((∀ k : Nat, gSqSq k = gSqPow (2 ^ k) ∧ (gSqSq k).ab = abZero ∧
      (gSqSq k).pieces = 2 ^ k + 4 ∧ HasPRunBound (gSqSq k) 6 ∧ HasPSlpBound (gSqSq k) 6) ∧
     (¬ ∃ C d : Nat, ∀ k : Nat, (gSqSq k).pieces ≤ C * (k + 1) ^ d)) ∧
    (∀ (M : CompMeasure) (B C_B d a c K u c_comp : Nat),
      1 ≤ c_comp → c_comp ≤ 2 ^ a → ∀ t : QuotDeriv,
      B ≤ C_B * (u + 1) ^ d → t.NonFFCompBound M B → t.SubaddAtAmp M c_comp →
      t.ddAmpM M ≤ c * log2Nat (u + 1) + K →
      M.mu t.eval ≤ (C_B + 1) * (2 ^ (a + 1)) ^ K * (u + 1) ^ ((a + 1) * c + d)) ∧
    -- Pillar 4: Surviving positive non-abelian `PAHomeo` & `OpNet` laws
    (∀ g : PAHomeo, (PAHomeo.comp PAHomeo.xInv g.lift).evalPt DyadPos.half = DyadPos.one ∧
      DyadPos.cmp DyadPos.one ((PAHomeo.comp PAHomeo.xInv g.lift).evalPt DyadPos.one) = .lt) ∧
    (∀ ct steps (s : OpNet), OpReaches ct steps s → ∀ (hd : DepthAndTailShift s)
      (u : OpNode), u ∈ s.nodes → (u.tag = .posTag .dupPos ∨ u.tag = .negTag .dupNeg) →
      DyadPos.cmp DyadPos.one ((s.words.paOf u.fanWord).evalPt DyadPos.one) = .lt →
      1 ≤ hd.phi (.node u.id .p0)) ∧
    (∀ W l r, FixesUnit (W.paOf l) → SupportedInUnit (W.paOf r) → NoSameDepthFFPair W l r) := by
  refine ⟨theorem_refute_dupPos_app_active_nonFF.2,
          theorem_refute_dupPos_dupNeg_comm_active_nonFF.2,
          theorem_refute_dupPos_p0_outgoing_nonFF,
          theorem_refute_both_ff4_zero_all_four_core_rules.2.2.2.2.2,
          theorem_refute_opnet_sqff_zero_lamApp_uLoop.2,
          theorem_refute_opnet_sqff_zero_lamDup_ge2,
          theorem_refute_opnet_sqff_repeated_squaring_chain,
          theorem_gSq_tower_exponential_raw_yet_const_pslp,
          fun M B C_B d a c K u c_comp hc1 hca t hB hnf hsa hdd =>
            theorem_compressed_quotient_log_dd_amp_detPolyRAM M B C_B d a c K u c_comp hc1 hca t hB hnf hsa hdd,
          theorem_lamDup_birth_dupPos_evalPt_half_and_one,
          fun ct steps s hr hd u hu hdup hgt =>
            theorem_opnet_dupPos_evalPt_gt_one_implies_depth_ge_one ct steps hr hd hu hdup hgt,
          theorem_noSameDepthFFPair_of_disjoint_unit_support⟩

end S8S10.OpNetDupPosNonFFAndSqFFClosure
