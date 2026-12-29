/-!
# Sprint 67 — Track 67B4 (`s8s10-cdd101`):
# PR #9 §4 Audit: Coalescing-OFF Exact `M_g = |T_g^final|` Equality vs
# Coalescing-ON `M_g = |T_g^final| + J_g` Decomposition, Monotone Dyadic
# Merge Ceiling (`J_g ≤ P_g - |T_g^final| < P_g`), & General-`k`
# `|T_g^final| = 1` vs `J_g = 2^k - 1` Fill-and-Merge Separation

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across both code and comments
- 100% constructive across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses depend on zero
   foundational postulates).
-/

namespace S8S10.CoalesceFreeMissEquality

/-! Zero-postulate constructive `BEq` reflexivity lemmas (avoiding `Ord` instances). -/
theorem nat_beq_self (n : Nat) : (n == n) = true :=
  decide_eq_true (rfl : n = n)

theorem int_beq_self (z : Int) : (z == z) = true :=
  decide_eq_true (rfl : z = z)

theorem bool_beq_self (b : Bool) : (b == b) = true := by
  cases b <;> rfl

theorem listBool_beq_self : ∀ (xs : List Bool), (xs == xs) = true
  | [] => rfl
  | b :: rest => by
    show ((b == b) && (rest == rest)) = true
    rw [bool_beq_self b, listBool_beq_self rest]; rfl

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad`, Binary Fractional Semantics
--            `fracVal`, Canonical `BitPoint`, & Piecewise-Dyadic `DyadHomeo`
-- =============================================================================

structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

instance instDecidableLe (a b : Dyad) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)))

def Pos (a : Dyad) : Prop := 0 < a.num

def addNat (n : Nat) (a : Dyad) : Dyad :=
  ⟨a.num + (n : Int) * (2 ^ a.exp : Int), a.exp⟩

def addInt (k : Int) (a : Dyad) : Dyad :=
  ⟨a.num + k * (2 ^ a.exp : Int), a.exp⟩

def subNat (a : Dyad) (n : Nat) : Dyad :=
  ⟨a.num - (n : Int) * (2 ^ a.exp : Int), a.exp⟩

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩

def double (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl _ => omega
  | inr _ => omega

theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc
    omega

theorem eqv_refl (a : Dyad) : Eqv a a := rfl

theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  unfold Eqv at h1 h2 ⊢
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

theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  unfold Le at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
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

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  unfold Eqv at h ⊢; unfold half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem double_congr {a b : Dyad} (h : Eqv a b) : Eqv (double a) (double b) := by
  unfold Eqv at h ⊢; unfold double; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem double_half (a : Dyad) : Eqv (double (half a)) a := by
  unfold Eqv double half; dsimp only
  rw [Int.pow_succ]
  calc
    2 * a.num * (2 ^ a.exp : Int)
        = a.num * 2 * (2 ^ a.exp : Int) := by rw [Int.mul_comm 2 a.num]
    _ = a.num * ((2 ^ a.exp : Int) * 2) := by
          rw [Int.mul_assoc, Int.mul_comm 2 (2 ^ a.exp : Int)]

theorem addInt_congr {a b : Dyad} (k : Int) (h : Eqv a b) : Eqv (addInt k a) (addInt k b) := by
  unfold Eqv at h ⊢; unfold addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, h]
  have e1 : k * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = k * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  rw [e1]

theorem addNat_congr {a b : Dyad} (n : Nat) (h : Eqv a b) : Eqv (addNat n a) (addNat n b) :=
  addInt_congr (n : Int) h

theorem addNat_zero (a : Dyad) : Eqv (addNat 0 a) a := by
  unfold Eqv addNat; simp

theorem addInt_addInt (k1 k2 : Int) (a : Dyad) :
    Eqv (addInt k2 (addInt k1 a)) (addInt (k1 + k2) a) := by
  unfold Eqv addInt; dsimp only
  have e : (k1 + k2) * (2 ^ a.exp : Int) = k1 * (2 ^ a.exp : Int) + k2 * (2 ^ a.exp : Int) :=
    Int.add_mul k1 k2 _
  rw [e, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; omega

theorem addNat_addNat (n1 n2 : Nat) (a : Dyad) :
    Eqv (addNat n2 (addNat n1 a)) (addNat (n1 + n2) a) := by
  have h := addInt_addInt (n1 : Int) (n2 : Int) a
  unfold Eqv addInt at h; unfold Eqv addNat; dsimp only at h ⊢
  have hn : ((n1 + n2 : Nat) : Int) = (n1 : Int) + (n2 : Int) := Int.natCast_add n1 n2
  rw [hn]; exact h

theorem half_addNat_one_one : Eqv (half (addNat 1 one)) one := by
  unfold Eqv half addNat one; decide

theorem half_le_half {a b : Dyad} : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · intro h; exact int_mul_le_cancel_right_pos (by decide : (0 : Int) < 2) h
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (by decide : (0 : Int) ≤ 2)

theorem addNat_le_addNat {a b : Dyad} (n : Nat) : Le (addNat n a) (addNat n b) ↔ Le a b := by
  unfold Le addNat; dsimp only
  rw [Int.add_mul, Int.add_mul]
  have e : (n : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
           (n : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  rw [e]; constructor <;> intro h <;> omega

theorem addNat_pos (n : Nat) {a : Dyad} (ha : Pos a) : Pos (addNat n a) := by
  unfold Pos at ha ⊢; unfold addNat; dsimp only
  have hnn : (0 : Int) ≤ (n : Int) * (2 ^ a.exp : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_of_lt (pow2_pos_int a.exp))
  omega

theorem half_pos {a : Dyad} (ha : Pos a) : Pos (half a) := ha

theorem le_eqv_left {a a' b : Dyad} (heq : Eqv a a') (hle : Le a b) : Le a' b :=
  le_trans (le_of_eqv (eqv_symm heq)) hle

theorem le_eqv_right {a b b' : Dyad} (heq : Eqv b b') (hle : Le a b) : Le a b' :=
  le_trans hle (le_of_eqv heq)

end Dyad

/-! ### Part 0.2: Binary Fractional Valuation `fracVal` & Canonical `BitPoint` -/

def fracVal : List Bool → Dyad
  | [] => Dyad.one
  | false :: rest => Dyad.half (fracVal rest)
  | true :: rest => Dyad.half (Dyad.addNat 1 (fracVal rest))

theorem fracVal_pos (bs : List Bool) : Dyad.Pos (fracVal bs) := by
  induction bs with
  | nil => unfold fracVal Dyad.Pos Dyad.one; decide
  | cons b tl ih =>
    cases b with
    | false => exact Dyad.half_pos ih
    | true => exact Dyad.half_pos (Dyad.addNat_pos 1 ih)

theorem fracVal_le_one (bs : List Bool) : Dyad.Le (fracVal bs) Dyad.one := by
  induction bs with
  | nil => exact Dyad.le_refl _
  | cons b tl ih =>
    cases b with
    | false =>
      have h1 : Dyad.Le (Dyad.half (fracVal tl)) (Dyad.half Dyad.one) := Dyad.half_le_half.mpr ih
      have h2 : Dyad.Le (Dyad.half Dyad.one) Dyad.one := by unfold Dyad.Le Dyad.half Dyad.one; decide
      exact Dyad.le_trans h1 h2
    | true =>
      have h1 : Dyad.Le (Dyad.addNat 1 (fracVal tl)) (Dyad.addNat 1 Dyad.one) :=
        (Dyad.addNat_le_addNat 1).mpr ih
      have h2 : Dyad.Le (Dyad.half (Dyad.addNat 1 (fracVal tl))) (Dyad.half (Dyad.addNat 1 Dyad.one)) :=
        Dyad.half_le_half.mpr h1
      exact Dyad.le_eqv_right Dyad.half_addNat_one_one h2

theorem fracVal_congr_append {p q1 q2 : List Bool} (h : Dyad.Eqv (fracVal q1) (fracVal q2)) :
    Dyad.Eqv (fracVal (p ++ q1)) (fracVal (p ++ q2)) := by
  induction p with
  | nil => exact h
  | cons b tl ih =>
    cases b with
    | false => exact Dyad.half_congr ih
    | true => exact Dyad.half_congr (Dyad.addNat_congr 1 ih)

theorem fracVal_replicate_true (m : Nat) : Dyad.Eqv (fracVal (List.replicate m true)) Dyad.one := by
  induction m with
  | zero => exact Dyad.eqv_refl _
  | succ k ih =>
    exact Dyad.eqv_trans (Dyad.half_congr (Dyad.addNat_congr 1 ih)) Dyad.half_addNat_one_one

theorem fracVal_append_replicate_true (p : List Bool) (m : Nat) :
    Dyad.Eqv (fracVal (p ++ List.replicate m true)) (fracVal p) := by
  have h := fracVal_congr_append (p := p) (q2 := []) (fracVal_replicate_true m)
  rw [List.append_nil] at h; exact h

theorem fracVal_append_true (p : List Bool) :
    Dyad.Eqv (fracVal (p ++ [true])) (fracVal p) :=
  fracVal_append_replicate_true p 1

/-- Canonical stripping of trailing `true` bits (`0.p 111... = 0.(p ++ [true]) 111...`). -/
def stripTrailingTrueRev : List Bool → List Bool
  | [] => []
  | true :: tl => stripTrailingTrueRev tl
  | false :: tl => false :: tl

def stripTrailingTrue (bs : List Bool) : List Bool :=
  (stripTrailingTrueRev bs.reverse).reverse

theorem stripTrailingTrueRev_append_true (xs : List Bool) :
    Dyad.Eqv (fracVal (stripTrailingTrueRev xs).reverse) (fracVal xs.reverse) := by
  induction xs with
  | nil => exact Dyad.eqv_refl _
  | cons b tl ih =>
    cases b with
    | false => exact Dyad.eqv_refl _
    | true =>
      simp only [stripTrailingTrueRev, List.reverse_cons]
      exact Dyad.eqv_trans ih (Dyad.eqv_symm (fracVal_append_true tl.reverse))

theorem fracVal_stripTrailingTrue (bs : List Bool) :
    Dyad.Eqv (fracVal (stripTrailingTrue bs)) (fracVal bs) := by
  unfold stripTrailingTrue
  have h := stripTrailingTrueRev_append_true bs.reverse
  rw [List.reverse_reverse] at h
  exact h

theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem list_getD_eq_default {α : Type} (xs : List α) (d : α) {i : Nat} (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

/-- Infinite bit expansion of a finite bitstring (padded on the right with `true` bits). -/
def infBit (bs : List Bool) (i : Nat) : Bool :=
  bs.getD i true

theorem infBit_stripTrailingTrue (bs : List Bool) (j : Nat) :
    infBit (stripTrailingTrue bs) j = infBit bs j := by
  have hrev : ∀ (xs : List Bool) (i : Nat),
      infBit (stripTrailingTrueRev xs).reverse i = infBit xs.reverse i := by
    intro xs
    induction xs with
    | nil => intro i; rfl
    | cons b tl ih =>
      cases b with
      | false => intro i; rfl
      | true =>
        intro i
        simp only [stripTrailingTrueRev, List.reverse_cons]
        rw [ih i]
        unfold infBit
        by_cases hlt : i < tl.reverse.length
        · rw [list_getD_eq_getElem _ _ hlt]
          have hlt2 : i < (tl.reverse ++ [true]).length := by simp [List.length_append, List.length_reverse] at hlt ⊢; omega
          rw [list_getD_eq_getElem _ _ hlt2, List.getElem_append_left hlt]
        · rw [list_getD_eq_default _ _ (by omega)]
          by_cases heq : i = tl.reverse.length
          · subst heq
            have hlt2 : tl.reverse.length < (tl.reverse ++ [true]).length := by simp
            rw [list_getD_eq_getElem _ _ hlt2, List.getElem_append_right (Nat.le_refl _)]
            simp
          · rw [list_getD_eq_default _ _ (by simp [List.length_append, List.length_reverse] at hlt heq ⊢; omega)]
  unfold stripTrailingTrue
  have h := hrev bs.reverse j
  rw [List.reverse_reverse] at h
  exact h

/-- Concrete dyadic point `slot + 0.frac 111... ∈ (slot, slot + 1]`. -/
structure BitPoint where
  slot : Nat
  frac : List Bool
  deriving DecidableEq, Repr

def bitPointOne : BitPoint := ⟨0, []⟩

def evalBitPoint (x : BitPoint) : Dyad :=
  Dyad.addNat x.slot (fracVal x.frac)

theorem evalBitPoint_strip (s : Nat) (bs : List Bool) :
    Dyad.Eqv (evalBitPoint ⟨s, stripTrailingTrue bs⟩) (evalBitPoint ⟨s, bs⟩) :=
  Dyad.addNat_congr s (fracVal_stripTrailingTrue bs)

/-! ### Part 0.3: Piecewise-Dyadic Homeomorphisms (`DyadHomeo`) & Thompson `F` Generators -/

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {a b}, Dyad.Eqv a b → Dyad.Eqv (fwd a) (fwd b)
  pos : ∀ {a}, Dyad.Pos a → Dyad.Pos (fwd a)

namespace DyadHomeo

def id : DyadHomeo where
  fwd x := x
  congr h := h
  pos h := h

def comp (f g : DyadHomeo) : DyadHomeo where
  fwd x := g.fwd (f.fwd x)
  congr h := g.congr (f.congr h)
  pos h := g.pos (f.pos h)

/-- `lift h`: fixes `(0, 1]` and conjugates `h` onto `(1, ∞)` by `+1`. -/
def lift (h : DyadHomeo) : DyadHomeo where
  fwd x :=
    if decide (Dyad.Le x Dyad.one) then x
    else Dyad.addNat 1 (h.fwd (Dyad.subNat x 1))
  congr := by
    intro a b hab
    have hiff : Dyad.Le a Dyad.one ↔ Dyad.Le b Dyad.one :=
      ⟨Dyad.le_eqv_left hab, Dyad.le_eqv_left (Dyad.eqv_symm hab)⟩
    by_cases ha : Dyad.Le a Dyad.one
    · have hb : Dyad.Le b Dyad.one := hiff.mp ha
      rw [if_pos (decide_eq_true ha), if_pos (decide_eq_true hb)]
      exact hab
    · have hb : ¬ Dyad.Le b Dyad.one := fun h' => ha (hiff.mpr h')
      rw [if_neg (by rw [decide_eq_false ha]; decide), if_neg (by rw [decide_eq_false hb]; decide)]
      apply Dyad.addNat_congr 1
      apply h.congr
      unfold Dyad.Eqv at hab ⊢; unfold Dyad.subNat; dsimp only
      rw [Int.sub_mul, Int.sub_mul, hab]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have e : (1 : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
               (1 : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
      rw [h1, e]
  pos := by
    intro a ha
    by_cases h1 : Dyad.Le a Dyad.one
    · rw [if_pos (decide_eq_true h1)]; exact ha
    · rw [if_neg (by rw [decide_eq_false h1]; decide)]
      apply Dyad.addNat_pos 1
      apply h.pos
      unfold Dyad.Le Dyad.one at h1; unfold Dyad.Pos Dyad.subNat; dsimp only at h1 ⊢
      omega

/-- Thompson generator `x_0`: `(0, 2] ↦ (0, 1]` with slope `1/2`, `(2, ∞) ↦ (1, ∞)` with shift `-1`. -/
def genx : DyadHomeo where
  fwd x :=
    if decide (Dyad.Le x Dyad.two) then Dyad.half x
    else Dyad.subNat x 1
  congr := by
    intro a b hab
    have hiff : Dyad.Le a Dyad.two ↔ Dyad.Le b Dyad.two :=
      ⟨Dyad.le_eqv_left hab, Dyad.le_eqv_left (Dyad.eqv_symm hab)⟩
    by_cases ha : Dyad.Le a Dyad.two
    · have hb : Dyad.Le b Dyad.two := hiff.mp ha
      rw [if_pos (decide_eq_true ha), if_pos (decide_eq_true hb)]
      exact Dyad.half_congr hab
    · have hb : ¬ Dyad.Le b Dyad.two := fun h' => ha (hiff.mpr h')
      rw [if_neg (by rw [decide_eq_false ha]; decide), if_neg (by rw [decide_eq_false hb]; decide)]
      unfold Dyad.Eqv at hab ⊢; unfold Dyad.subNat; dsimp only
      rw [Int.sub_mul, Int.sub_mul, hab]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have e : (1 : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
               (1 : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
      rw [h1, e]
  pos := by
    intro a ha
    by_cases h2 : Dyad.Le a Dyad.two
    · rw [if_pos (decide_eq_true h2)]; exact Dyad.half_pos ha
    · rw [if_neg (by rw [decide_eq_false h2]; decide)]
      unfold Dyad.Le Dyad.two at h2; unfold Dyad.Pos Dyad.subNat; dsimp only at h2 ⊢
      have hp := Dyad.pow2_pos_int a.exp
      omega

/-- Inverse Thompson generator `X_0 = x_0^{-1}`: `(0, 1] ↦ (0, 2]` slope `2`, `(1, ∞) ↦ (2, ∞)` shift `+1`. -/
def genX : DyadHomeo where
  fwd x :=
    if decide (Dyad.Le x Dyad.one) then Dyad.double x
    else Dyad.addNat 1 x
  congr := by
    intro a b hab
    have hiff : Dyad.Le a Dyad.one ↔ Dyad.Le b Dyad.one :=
      ⟨Dyad.le_eqv_left hab, Dyad.le_eqv_left (Dyad.eqv_symm hab)⟩
    by_cases ha : Dyad.Le a Dyad.one
    · have hb : Dyad.Le b Dyad.one := hiff.mp ha
      rw [if_pos (decide_eq_true ha), if_pos (decide_eq_true hb)]
      exact Dyad.double_congr hab
    · have hb : ¬ Dyad.Le b Dyad.one := fun h' => ha (hiff.mpr h')
      rw [if_neg (by rw [decide_eq_false ha]; decide), if_neg (by rw [decide_eq_false hb]; decide)]
      exact Dyad.addNat_congr 1 hab
  pos := by
    intro a ha
    by_cases h1 : Dyad.Le a Dyad.one
    · rw [if_pos (decide_eq_true h1)]
      unfold Dyad.Pos at ha ⊢; unfold Dyad.double; dsimp only; omega
    · rw [if_neg (by rw [decide_eq_false h1]; decide)]
      exact Dyad.addNat_pos 1 ha

theorem lift_slot0 (h : DyadHomeo) (bs : List Bool) :
    Dyad.Eqv ((lift h).fwd (evalBitPoint ⟨0, bs⟩)) (evalBitPoint ⟨0, bs⟩) := by
  unfold lift; dsimp only
  have hle : Dyad.Le (evalBitPoint ⟨0, bs⟩) Dyad.one :=
    Dyad.le_eqv_left (Dyad.eqv_symm (Dyad.addNat_zero (fracVal bs))) (fracVal_le_one bs)
  rw [if_pos (decide_eq_true hle)]
  exact Dyad.eqv_refl _

theorem lift_slotSucc (h : DyadHomeo) (s : Nat) (bs : List Bool) :
    Dyad.Eqv ((lift h).fwd (evalBitPoint ⟨s + 1, bs⟩))
             (Dyad.addNat 1 (h.fwd (evalBitPoint ⟨s, bs⟩))) := by
  unfold lift; dsimp only
  have hgt : ¬ Dyad.Le (evalBitPoint ⟨s + 1, bs⟩) Dyad.one := by
    intro hle
    unfold evalBitPoint Dyad.Le Dyad.addNat Dyad.one at hle; dsimp only at hle
    have hp := fracVal_pos bs; unfold Dyad.Pos at hp
    have h2 := Dyad.pow2_pos_int (fracVal bs).exp
    have hmul : (1 : Int) * (2 ^ (fracVal bs).exp : Int) ≤
                ((s + 1 : Nat) : Int) * (2 ^ (fracVal bs).exp : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2)
    omega
  rw [if_neg (by rw [decide_eq_false hgt]; decide)]
  apply Dyad.addNat_congr 1
  apply h.congr
  unfold Dyad.Eqv evalBitPoint Dyad.subNat Dyad.addNat; dsimp only
  have hs : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by omega
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  congr 1
  rw [hs, h1, Int.add_mul, Int.one_mul, ← Int.add_assoc, Int.add_sub_cancel]

theorem genx_slot0 (bs : List Bool) :
    Dyad.Eqv (genx.fwd (evalBitPoint ⟨0, bs⟩)) (evalBitPoint ⟨0, false :: bs⟩) := by
  unfold genx; dsimp only
  have hle : Dyad.Le (evalBitPoint ⟨0, bs⟩) Dyad.two := by
    have h1 := Dyad.le_eqv_left (Dyad.eqv_symm (Dyad.addNat_zero (fracVal bs))) (fracVal_le_one bs)
    exact Dyad.le_trans h1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  rw [if_pos (decide_eq_true hle)]
  have h0 := Dyad.half_congr (Dyad.addNat_zero (fracVal bs))
  exact Dyad.eqv_trans h0 (Dyad.eqv_symm (Dyad.addNat_zero (fracVal (false :: bs))))

theorem genx_slot1 (bs : List Bool) :
    Dyad.Eqv (genx.fwd (evalBitPoint ⟨1, bs⟩)) (evalBitPoint ⟨0, true :: bs⟩) := by
  unfold genx; dsimp only
  have hle : Dyad.Le (evalBitPoint ⟨1, bs⟩) Dyad.two := by
    have h1 := (Dyad.addNat_le_addNat 1).mpr (fracVal_le_one bs)
    exact Dyad.le_trans h1 (by unfold Dyad.Le Dyad.addNat Dyad.one Dyad.two; decide)
  rw [if_pos (decide_eq_true hle)]
  exact Dyad.eqv_symm (Dyad.addNat_zero (Dyad.half (Dyad.addNat 1 (fracVal bs))))

theorem genx_slotGe2 (s : Nat) (hs : 2 ≤ s) (bs : List Bool) :
    Dyad.Eqv (genx.fwd (evalBitPoint ⟨s, bs⟩)) (evalBitPoint ⟨s - 1, bs⟩) := by
  unfold genx; dsimp only
  have hgt : ¬ Dyad.Le (evalBitPoint ⟨s, bs⟩) Dyad.two := by
    intro hle
    unfold evalBitPoint Dyad.Le Dyad.addNat Dyad.two at hle; dsimp only at hle
    have hp := fracVal_pos bs; unfold Dyad.Pos at hp
    have h2 := Dyad.pow2_pos_int (fracVal bs).exp
    have hmul : (2 : Int) * (2 ^ (fracVal bs).exp : Int) ≤ (s : Int) * (2 ^ (fracVal bs).exp : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2)
    omega
  rw [if_neg (by rw [decide_eq_false hgt]; decide)]
  unfold Dyad.Eqv evalBitPoint Dyad.subNat Dyad.addNat; dsimp only
  have hsub : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  congr 1
  rw [hsub, h1, Int.sub_mul, Int.one_mul, Int.add_sub_assoc]

theorem genX_slot0_false (bs : List Bool) :
    Dyad.Eqv (genX.fwd (evalBitPoint ⟨0, false :: bs⟩)) (evalBitPoint ⟨0, bs⟩) := by
  unfold genX; dsimp only
  have hle : Dyad.Le (evalBitPoint ⟨0, false :: bs⟩) Dyad.one :=
    Dyad.le_eqv_left (Dyad.eqv_symm (Dyad.addNat_zero _)) (fracVal_le_one _)
  rw [if_pos (decide_eq_true hle)]
  have h1 := Dyad.double_congr (Dyad.addNat_zero (Dyad.half (fracVal bs)))
  have h2 := Dyad.double_half (fracVal bs)
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 h2) (Dyad.eqv_symm (Dyad.addNat_zero (fracVal bs)))

theorem genX_slot0_true (bs : List Bool) :
    Dyad.Eqv (genX.fwd (evalBitPoint ⟨0, true :: bs⟩)) (evalBitPoint ⟨1, bs⟩) := by
  unfold genX; dsimp only
  have hle : Dyad.Le (evalBitPoint ⟨0, true :: bs⟩) Dyad.one :=
    Dyad.le_eqv_left (Dyad.eqv_symm (Dyad.addNat_zero _)) (fracVal_le_one _)
  rw [if_pos (decide_eq_true hle)]
  have h1 := Dyad.double_congr (Dyad.addNat_zero (Dyad.half (Dyad.addNat 1 (fracVal bs))))
  exact Dyad.eqv_trans h1 (Dyad.double_half (Dyad.addNat 1 (fracVal bs)))

theorem genX_slotGe1 (s : Nat) (hs : 1 ≤ s) (bs : List Bool) :
    Dyad.Eqv (genX.fwd (evalBitPoint ⟨s, bs⟩)) (evalBitPoint ⟨s + 1, bs⟩) := by
  unfold genX; dsimp only
  have hgt : ¬ Dyad.Le (evalBitPoint ⟨s, bs⟩) Dyad.one := by
    intro hle
    unfold evalBitPoint Dyad.Le Dyad.addNat Dyad.one at hle; dsimp only at hle
    have hp := fracVal_pos bs; unfold Dyad.Pos at hp
    have h2 := Dyad.pow2_pos_int (fracVal bs).exp
    have hmul : (1 : Int) * (2 ^ (fracVal bs).exp : Int) ≤ (s : Int) * (2 ^ (fracVal bs).exp : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt h2)
    omega
  rw [if_neg (by rw [decide_eq_false hgt]; decide)]
  exact Dyad.addNat_addNat s 1 (fracVal bs)

end DyadHomeo

-- =============================================================================
-- SECTION 1: Dyadic `BitPiece`, Executable Leaf / Lift / Composition Synthesis,
--            Exact Sister-Cell & Ray Coalescing, & Monotone Coverage Lemmas
-- =============================================================================

/-- Concrete dyadic piecewise-affine piece:
    - `cell s1 p1 s2 p2`: covers `(s1 + 0.p1 000..., s1 + 0.p1 111...]` and maps
      `s1 + 0.p1 tail ↦ s2 + 0.p2 tail` (slope `2^{|p1| - |p2|}`).
    - `ray r sh`: covers `(r, ∞)` and maps `x ↦ x + sh` (slope `1`). -/
inductive BitPiece where
  | cell (s1 : Nat) (p1 : List Bool) (s2 : Nat) (p2 : List Bool)
  | ray  (r : Nat) (sh : Int)
  deriving DecidableEq, Repr

/-- Exact prefix stripping of a dyadic bit-pattern `p` from a finite bitstring `fx`
    (with implicit infinite trailing `true` padding). -/
def stripBitPrefix : List Bool → List Bool → Option (List Bool)
  | [], fx => some fx
  | b :: pb, [] =>
    if b then stripBitPrefix pb [] else none
  | b :: pb, x :: fx =>
    if b == x then stripBitPrefix pb fx else none

theorem stripBitPrefix_some_eqv : ∀ (p fx tail : List Bool),
    stripBitPrefix p fx = some tail →
    Dyad.Eqv (fracVal fx) (fracVal (p ++ tail))
  | [], fx, tail, h => by cases h; exact Dyad.eqv_refl _
  | b :: pb, [], tail, h => by
    cases b with
    | false => cases h
    | true =>
      dsimp only [stripBitPrefix] at h
      have ih := stripBitPrefix_some_eqv pb [] tail h
      have h1 := Dyad.half_congr (Dyad.addNat_congr 1 ih)
      exact Dyad.eqv_trans (Dyad.eqv_symm Dyad.half_addNat_one_one) h1
  | b :: pb, x :: fx, tail, h => by
    dsimp only [stripBitPrefix] at h
    by_cases hbx : (b == x) = true
    · rw [if_pos hbx] at h
      have heq : b = x := beq_iff_eq.mp hbx
      subst heq
      have ih := stripBitPrefix_some_eqv pb fx tail h
      cases b with
      | false => exact Dyad.half_congr ih
      | true => exact Dyad.half_congr (Dyad.addNat_congr 1 ih)
    · rw [if_neg hbx] at h; cases h

theorem stripBitPrefix_append_eq_some {p q fx tail : List Bool} :
    stripBitPrefix (p ++ q) fx = some tail ↔
    ∃ mid, stripBitPrefix p fx = some mid ∧ stripBitPrefix q mid = some tail := by
  induction p generalizing fx with
  | nil => simp [stripBitPrefix]
  | cons b pb ih =>
    cases fx with
    | nil =>
      cases b with
      | false => simp [stripBitPrefix]
      | true => simp only [List.cons_append, stripBitPrefix, ↓reduceIte]; exact ih
    | cons x fx' =>
      simp only [List.cons_append, stripBitPrefix]
      by_cases hbx : (b == x) = true
      · rw [if_pos hbx, if_pos hbx]; exact ih
      · rw [if_neg hbx, if_neg hbx]; simp

theorem stripBitPrefix_false_true_disjoint (p fx : List Bool) :
    ¬ ( (stripBitPrefix (p ++ [false]) fx).isSome = true ∧
        (stripBitPrefix (p ++ [true]) fx).isSome = true ) := by
  intro ⟨h0, h1⟩
  cases c0 : stripBitPrefix (p ++ [false]) fx with
  | none => rw [c0] at h0; cases h0
  | some t0 =>
    cases c1 : stripBitPrefix (p ++ [true]) fx with
    | none => rw [c1] at h1; cases h1
    | some t1 =>
      rcases stripBitPrefix_append_eq_some.mp c0 with ⟨m0, hm0, hf0⟩
      rcases stripBitPrefix_append_eq_some.mp c1 with ⟨m1, hm1, ht1⟩
      rw [hm0] at hm1; cases hm1
      cases m0 with
      | nil => cases hf0
      | cons b rest =>
        cases b with
        | false => cases ht1
        | true => cases hf0

theorem stripBitPrefix_split_last (p fx : List Bool) :
    (stripBitPrefix p fx).isSome = true ↔
    (stripBitPrefix (p ++ [false]) fx).isSome = true ∨
    (stripBitPrefix (p ++ [true]) fx).isSome = true := by
  constructor
  · intro h
    cases hp : stripBitPrefix p fx with
    | none => rw [hp] at h; cases h
    | some mid =>
      cases mid with
      | nil =>
        right
        have h1 : stripBitPrefix (p ++ [true]) fx = some [] :=
          stripBitPrefix_append_eq_some.mpr ⟨[], hp, rfl⟩
        rw [h1]; rfl
      | cons b rest =>
        cases b with
        | false =>
          left
          have h0 : stripBitPrefix (p ++ [false]) fx = some rest :=
            stripBitPrefix_append_eq_some.mpr ⟨false :: rest, hp, rfl⟩
          rw [h0]; rfl
        | true =>
          right
          have h1 : stripBitPrefix (p ++ [true]) fx = some rest :=
            stripBitPrefix_append_eq_some.mpr ⟨true :: rest, hp, rfl⟩
          rw [h1]; rfl
  · intro h
    rcases h with h0 | h1
    · cases c0 : stripBitPrefix (p ++ [false]) fx with
      | none => rw [c0] at h0; cases h0
      | some t0 =>
        rcases stripBitPrefix_append_eq_some.mp c0 with ⟨mid, hmid, _⟩
        rw [hmid]; rfl
    · cases c1 : stripBitPrefix (p ++ [true]) fx with
      | none => rw [c1] at h1; cases h1
      | some t1 =>
        rcases stripBitPrefix_append_eq_some.mp c1 with ⟨mid, hmid, _⟩
        rw [hmid]; rfl

theorem stripBitPrefix_some_iff_infBit (p fx : List Bool) :
    (stripBitPrefix p fx).isSome = true ↔ ∀ i, i < p.length → infBit fx i = p.getD i true := by
  induction p generalizing fx with
  | nil => simp [stripBitPrefix]
  | cons b pb ih =>
    cases fx with
    | nil =>
      cases b with
      | false =>
        simp only [stripBitPrefix, ↓reduceIte, Option.isSome, Bool.false_eq_true, false_iff]
        intro h; have h0 := h 0 (by simp); simp [infBit] at h0
      | true =>
        simp only [stripBitPrefix, ↓reduceIte]
        rw [ih []]
        constructor
        · intro h i hi
          cases i with
          | zero => rfl
          | succ j => exact h j (by simp at hi; omega)
        · intro h j hj; exact h (j + 1) (by simp; omega)
    | cons x fx' =>
      dsimp only [stripBitPrefix]
      by_cases hbx : (b == x) = true
      · rw [if_pos hbx]
        have heq : b = x := beq_iff_eq.mp hbx; subst heq
        rw [ih fx']
        constructor
        · intro h i hi
          cases i with
          | zero => rfl
          | succ j => exact h j (by simp at hi; omega)
        · intro h j hj; exact h (j + 1) (by simp; omega)
      · rw [if_neg hbx]
        simp only [Option.isSome, Bool.false_eq_true, false_iff]
        intro h; have h0 := h 0 (by simp); simp [infBit] at h0
        exact hbx (beq_iff_eq.mpr h0.symm)

def BitPiece.coversBool (pc : BitPiece) (x : BitPoint) : Bool :=
  match pc with
  | .cell s1 p1 _ _ => (x.slot == s1) && (stripBitPrefix p1 x.frac).isSome
  | .ray r sh => decide (r ≤ x.slot) && decide (0 ≤ (x.slot : Int) + sh)

def BitPiece.Covers (pc : BitPiece) (x : BitPoint) : Prop :=
  pc.coversBool x = true

def BitPiece.Sound (pc : BitPiece) (h : DyadHomeo) : Prop :=
  match pc with
  | .cell s1 p1 s2 p2 =>
    ∀ tail : List Bool,
      Dyad.Eqv (h.fwd (evalBitPoint ⟨s1, p1 ++ tail⟩))
               (evalBitPoint ⟨s2, p2 ++ tail⟩)
  | .ray r sh =>
    ∀ (s : Nat) (bs : List Bool), r ≤ s →
      0 ≤ (s : Int) + sh ∧
      Dyad.Eqv (h.fwd (evalBitPoint ⟨s, bs⟩))
               (evalBitPoint ⟨((s : Int) + sh).toNat, bs⟩)

def applyBitPiece (pc : BitPiece) (x : BitPoint) : Option BitPoint :=
  match pc with
  | .cell s1 p1 s2 p2 =>
    if x.slot == s1 then
      match stripBitPrefix p1 x.frac with
      | some tail => some ⟨s2, stripTrailingTrue (p2 ++ tail)⟩
      | none => none
    else none
  | .ray r sh =>
    if decide (r ≤ x.slot) && decide (0 ≤ (x.slot : Int) + sh) then
      some ⟨((x.slot : Int) + sh).toNat, x.frac⟩
    else none

theorem applyBitPiece_isSome_iff_covers (pc : BitPiece) (x : BitPoint) :
    (applyBitPiece pc x).isSome = true ↔ pc.Covers x := by
  cases pc with
  | cell s1 p1 s2 p2 =>
    unfold applyBitPiece BitPiece.Covers BitPiece.coversBool; dsimp only
    by_cases hs : (x.slot == s1) = true
    · rw [if_pos hs, hs, Bool.true_and]
      cases stripBitPrefix p1 x.frac <;> simp
    · have hsf : (x.slot == s1) = false := by
        cases h' : (x.slot == s1) with | false => rfl | true => exact False.elim (hs h')
      rw [if_neg hs, hsf, Bool.false_and]; simp
  | ray r sh =>
    unfold applyBitPiece BitPiece.Covers BitPiece.coversBool; dsimp only
    by_cases hc : (decide (r ≤ x.slot) && decide (0 ≤ (x.slot : Int) + sh)) = true
    · rw [if_pos hc, hc]; simp
    · rw [if_neg hc]; simp [hc]

theorem applyBitPiece_getD_eq_some {pc : BitPiece} {x d : BitPoint}
    (hcov : pc.Covers x) : applyBitPiece pc x = some ((applyBitPiece pc x).getD d) := by
  have hsome := (applyBitPiece_isSome_iff_covers pc x).mpr hcov
  cases h : applyBitPiece pc x with
  | none => rw [h] at hsome; cases hsome
  | some y => rfl

theorem applyBitPiece_sound (pc : BitPiece) (h : DyadHomeo) (x y : BitPoint)
    (hs : pc.Sound h) (happ : applyBitPiece pc x = some y) :
    pc.Covers x ∧ Dyad.Eqv (evalBitPoint y) (h.fwd (evalBitPoint x)) := by
  have hcov : pc.Covers x := (applyBitPiece_isSome_iff_covers pc x).mp (by rw [happ]; rfl)
  refine ⟨hcov, ?_⟩
  cases pc with
  | cell s1 p1 s2 p2 =>
    unfold applyBitPiece at happ; dsimp only at happ
    by_cases hslot : (x.slot == s1) = true
    · rw [if_pos hslot] at happ
      have hs1 : x.slot = s1 := beq_iff_eq.mp hslot
      cases hst : stripBitPrefix p1 x.frac with
      | none => rw [hst] at happ; cases happ
      | some tail =>
        rw [hst] at happ; cases happ
        have hfx := stripBitPrefix_some_eqv p1 x.frac tail hst
        have hx : Dyad.Eqv (evalBitPoint x) (evalBitPoint ⟨s1, p1 ++ tail⟩) := by
          unfold evalBitPoint; rw [hs1]; exact Dyad.addNat_congr s1 hfx
        have h1 := evalBitPoint_strip s2 (p2 ++ tail)
        have h2 := Dyad.eqv_symm (hs tail)
        have h3 := h.congr (Dyad.eqv_symm hx)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)
    · rw [if_neg hslot] at happ; cases happ
  | ray r sh =>
    unfold applyBitPiece at happ; dsimp only at happ
    by_cases hc : (decide (r ≤ x.slot) && decide (0 ≤ (x.slot : Int) + sh)) = true
    · rw [if_pos hc] at happ; cases happ
      have hr : r ≤ x.slot := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
      exact Dyad.eqv_symm (hs x.slot x.frac hr).2
    · rw [if_neg hc] at happ; cases happ

/-! ### Part 1.2: Executable Leaf Synthesis (`genx`, `genX`, `subdivId`), `lift`, & `comp` -/

def evalLeafGenx (x : BitPoint) : BitPiece :=
  if x.slot == 0 then .cell 0 [] 0 [false]
  else if x.slot == 1 then .cell 1 [] 0 [true]
  else .ray 2 (-1)

theorem evalLeafGenx_spec (x : BitPoint) :
    (evalLeafGenx x).Sound DyadHomeo.genx ∧ (evalLeafGenx x).Covers x := by
  unfold evalLeafGenx
  by_cases h0 : (x.slot == 0) = true
  · rw [if_pos h0]
    have hx0 : x.slot = 0 := beq_iff_eq.mp h0
    refine ⟨fun tail => DyadHomeo.genx_slot0 tail, ?_⟩
    unfold BitPiece.Covers BitPiece.coversBool; rw [hx0]; rfl
  · rw [if_neg h0]
    by_cases h1 : (x.slot == 1) = true
    · rw [if_pos h1]
      have hx1 : x.slot = 1 := beq_iff_eq.mp h1
      refine ⟨fun tail => DyadHomeo.genx_slot1 tail, ?_⟩
      unfold BitPiece.Covers BitPiece.coversBool; rw [hx1]; rfl
    · rw [if_neg h1]
      have hx0 : x.slot ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hx1 : x.slot ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
      refine ⟨fun s bs hs => ⟨by omega, ?_⟩, ?_⟩
      · have htn : ((s : Int) + (-1)).toNat = s - 1 := by omega
        rw [htn]; exact DyadHomeo.genx_slotGe2 s hs bs
      · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
        rw [decide_eq_true (by omega : 2 ≤ x.slot), decide_eq_true (by omega : 0 ≤ (x.slot : Int) + (-1))]; rfl

def evalLeafGenX (x : BitPoint) : BitPiece :=
  if x.slot == 0 then
    match x.frac with
    | false :: _ => .cell 0 [false] 0 []
    | _ => .cell 0 [true] 1 []
  else .ray 1 1

theorem evalLeafGenX_spec (x : BitPoint) :
    (evalLeafGenX x).Sound DyadHomeo.genX ∧ (evalLeafGenX x).Covers x := by
  unfold evalLeafGenX
  by_cases h0 : (x.slot == 0) = true
  · rw [if_pos h0]
    have hx0 : x.slot = 0 := beq_iff_eq.mp h0
    cases hfr : x.frac with
    | nil =>
      refine ⟨fun tail => DyadHomeo.genX_slot0_true tail, ?_⟩
      unfold BitPiece.Covers BitPiece.coversBool; rw [hx0, hfr]; rfl
    | cons b tl =>
      cases b with
      | false =>
        refine ⟨fun tail => DyadHomeo.genX_slot0_false tail, ?_⟩
        unfold BitPiece.Covers BitPiece.coversBool; rw [hx0, hfr]; rfl
      | true =>
        refine ⟨fun tail => DyadHomeo.genX_slot0_true tail, ?_⟩
        unfold BitPiece.Covers BitPiece.coversBool; rw [hx0, hfr]; rfl
  · rw [if_neg h0]
    have hx0 : x.slot ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    refine ⟨fun s bs hs => ⟨by omega, ?_⟩, ?_⟩
    · have htn : ((s : Int) + 1).toNat = s + 1 := by omega
      rw [htn]; exact DyadHomeo.genX_slotGe1 s hs bs
    · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
      rw [decide_eq_true (by omega : 1 ≤ x.slot), decide_eq_true (by omega : 0 ≤ (x.slot : Int) + 1)]; rfl

/-- Pads or truncates `fx` to exact length `k` using implicit trailing `true` bits. -/
def padBits : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, [] => true :: padBits k []
  | k + 1, b :: tl => b :: padBits k tl

theorem padBits_append (p tl : List Bool) : padBits p.length (p ++ tl) = p := by
  induction p with
  | nil => rfl
  | cons b pb ih => simp [padBits, ih]

theorem stripBitPrefix_padBits_isSome (k : Nat) (fx : List Bool) :
    (stripBitPrefix (padBits k fx) fx).isSome = true := by
  induction k generalizing fx with
  | zero => rfl
  | succ k ih =>
    cases fx with
    | nil => simp only [padBits, stripBitPrefix, ↓reduceIte]; exact ih []
    | cons b tl => simp only [padBits, stripBitPrefix, bool_beq_self, ↓reduceIte]; exact ih tl

/-- Identity leaf subdivided to exact dyadic depth `k` on `(0, 1]` and `ray 1 0` on `(1, ∞)`.
    100% semantically sound for `DyadHomeo.id`. -/
def evalLeafSubdivId (k : Nat) (x : BitPoint) : BitPiece :=
  if x.slot == 0 then
    let p := padBits k x.frac
    .cell 0 p 0 p
  else .ray 1 0

theorem evalLeafSubdivId_spec (k : Nat) (x : BitPoint) :
    (evalLeafSubdivId k x).Sound DyadHomeo.id ∧ (evalLeafSubdivId k x).Covers x := by
  unfold evalLeafSubdivId
  by_cases h0 : (x.slot == 0) = true
  · rw [if_pos h0]
    have hx0 : x.slot = 0 := beq_iff_eq.mp h0
    refine ⟨fun _ => Dyad.eqv_refl _, ?_⟩
    unfold BitPiece.Covers BitPiece.coversBool; dsimp only
    rw [hx0, nat_beq_self, Bool.true_and]
    exact stripBitPrefix_padBits_isSome k x.frac
  · rw [if_neg h0]
    have hx0 : x.slot ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    refine ⟨fun s _ _ => ⟨by omega, ?_⟩, ?_⟩
    · have htn : ((s : Int) + 0).toNat = s := by omega
      rw [htn]; exact Dyad.eqv_refl _
    · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
      rw [decide_eq_true (by omega : 1 ≤ x.slot), decide_eq_true (by omega : 0 ≤ (x.slot : Int) + 0)]; rfl

def liftBitPiece : BitPiece → BitPiece
  | .cell s1 p1 s2 p2 => .cell (s1 + 1) p1 (s2 + 1) p2
  | .ray r sh => .ray (r + 1) sh

theorem liftBitPiece_sound {pc : BitPiece} {h : DyadHomeo} (hs : pc.Sound h) :
    (liftBitPiece pc).Sound (DyadHomeo.lift h) := by
  cases pc with
  | cell s1 p1 s2 p2 =>
    intro tail
    have h1 := DyadHomeo.lift_slotSucc h s1 (p1 ++ tail)
    have h2 := Dyad.addNat_congr 1 (hs tail)
    have h3 := Dyad.addNat_addNat s2 1 (fracVal (p2 ++ tail))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)
  | ray r sh =>
    intro s bs hge
    cases s with
    | zero => exact False.elim (by omega)
    | succ s' =>
      rcases hs s' bs (by omega) with ⟨hnn, heq⟩
      refine ⟨by omega, ?_⟩
      have h1 := DyadHomeo.lift_slotSucc h s' bs
      have h2 := Dyad.addNat_congr 1 heq
      have h3 := Dyad.addNat_addNat ((s' : Int) + sh).toNat 1 (fracVal bs)
      have htn : ((s' : Int) + sh).toNat + 1 = (((s' + 1 : Nat) : Int) + sh).toNat := by omega
      rw [htn] at h3
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)

theorem liftBitPiece_covers {pc : BitPiece} {s : Nat} {fx : List Bool}
    (hcov : pc.Covers ⟨s, fx⟩) : (liftBitPiece pc).Covers ⟨s + 1, fx⟩ := by
  cases pc with
  | cell s1 p1 s2 p2 =>
    unfold liftBitPiece; unfold BitPiece.Covers BitPiece.coversBool at hcov ⊢; dsimp only at hcov ⊢
    rcases Bool.and_eq_true_iff.mp hcov with ⟨hs, hp⟩
    have hse : s = s1 := beq_iff_eq.mp hs
    rw [hse, nat_beq_self, Bool.true_and]; exact hp
  | ray r sh =>
    unfold liftBitPiece; unfold BitPiece.Covers BitPiece.coversBool at hcov ⊢; dsimp only at hcov ⊢
    rcases Bool.and_eq_true_iff.mp hcov with ⟨hr, hnn⟩
    have hr' := of_decide_eq_true hr
    have hnn' := of_decide_eq_true hnn
    rw [decide_eq_true (by omega : r + 1 ≤ s + 1),
        decide_eq_true (by omega : 0 ≤ ((s + 1 : Nat) : Int) + sh)]; rfl

def alignBitPrefixes : List Bool → List Bool → Option (List Bool × List Bool)
  | [], r => some (r, [])
  | b1 :: q, [] => some ([], b1 :: q)
  | b1 :: q, b2 :: r =>
    if b1 == b2 then alignBitPrefixes q r else none

theorem alignBitPrefixes_spec (q r ei eo : List Bool)
    (h : alignBitPrefixes q r = some (ei, eo)) :
    q ++ ei = r ++ eo := by
  induction q generalizing r with
  | nil => cases h; simp
  | cons b1 q' ih =>
    cases r with
    | nil => cases h; simp
    | cons b2 r' =>
      dsimp only [alignBitPrefixes] at h
      by_cases hb : (b1 == b2) = true
      · rw [if_pos hb] at h
        have heq : b1 = b2 := beq_iff_eq.mp hb; subst heq
        have hr := ih r' h; simp [hr]
      · rw [if_neg hb] at h; cases h

theorem alignBitPrefixes_complete_of_shared_point : ∀ (q r t1 t2 : List Bool),
    Dyad.Eqv (fracVal (q ++ t1)) (fracVal (r ++ t2)) →
    (stripBitPrefix r (stripTrailingTrue (q ++ t1))).isSome = true →
    ∃ ei eo, alignBitPrefixes q r = some (ei, eo) ∧
      (stripBitPrefix ei t1).isSome = true := by
  intro q
  induction q with
  | nil =>
    intro r t1 _ _ hst
    refine ⟨r, [], rfl, ?_⟩
    simp only [List.nil_append] at hst
    rw [stripBitPrefix_some_iff_infBit] at hst ⊢
    intro i hi
    have h1 := hst i hi
    rw [infBit_stripTrailingTrue] at h1
    exact h1
  | cons b1 q' ih =>
    intro r t1 t2 heq hst
    cases r with
    | nil => exact ⟨[], b1 :: q', rfl, rfl⟩
    | cons b2 r' =>
      rw [stripBitPrefix_some_iff_infBit] at hst
      have h0 := hst 0 (by simp)
      rw [infBit_stripTrailingTrue] at h0
      simp [infBit] at h0
      subst h0
      dsimp only [alignBitPrefixes]
      rw [if_pos (bool_beq_self b1)]
      have hst' : (stripBitPrefix r' (stripTrailingTrue (q' ++ t1))).isSome = true := by
        rw [stripBitPrefix_some_iff_infBit]
        intro j hj
        have h1 := hst (j + 1) (by simp; omega)
        rw [infBit_stripTrailingTrue] at h1 ⊢
        exact h1
      have heq' : Dyad.Eqv (fracVal (q' ++ t1)) (fracVal (r' ++ t2)) := by
        cases b1 with
        | false =>
          have hd := Dyad.double_congr heq
          exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.double_half _)) (Dyad.eqv_trans hd (Dyad.double_half _))
        | true =>
          have hd := Dyad.double_congr heq
          have h2 := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.double_half _)) (Dyad.eqv_trans hd (Dyad.double_half _))
          unfold Dyad.Eqv at h2 ⊢; unfold Dyad.addNat at h2; dsimp only at h2 ⊢
          rw [Int.add_mul, Int.add_mul] at h2
          have h1 : ((1 : Nat) : Int) = 1 := rfl
          have e : (1 : Int) * (2 ^ (fracVal (q'.append t1)).exp : Int) * (2 ^ (fracVal (r'.append t2)).exp : Int) =
                   (1 : Int) * (2 ^ (fracVal (r'.append t2)).exp : Int) * (2 ^ (fracVal (q'.append t1)).exp : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (2 ^ (fracVal (q'.append t1)).exp : Int) _, ← Int.mul_assoc]
          rw [h1, e] at h2
          have hcancel : ∀ a b c : Int, a + c = b + c → a = b := fun _ _ _ h => by omega
          exact hcancel _ _ _ h2
      exact ih r' t1 t2 heq' hst'

def compBitPiece (a b : BitPiece) (x : BitPoint) : BitPiece :=
  match a, b with
  | .ray r1 sh1, .ray r2 sh2 =>
    let rNew := max r1 (if sh1 < (r2 : Int) then ((r2 : Int) - sh1).toNat else 0)
    .ray rNew (sh1 + sh2)
  | .ray _ sh1, .cell s2 p2 s3 p3 =>
    let s1 := ((s2 : Int) - sh1).toNat
    .cell s1 p2 s3 p3
  | .cell s1 p1 s2 p2, .ray _ sh2 =>
    .cell s1 p1 ((s2 : Int) + sh2).toNat p2
  | .cell s1 p1 s2 p2, .cell s2' p2' s3 p3 =>
    if s2 == s2' then
      match alignBitPrefixes p2 p2' with
      | some (ei, eo) => .cell s1 (p1 ++ ei) s3 (p3 ++ eo)
      | none => .cell x.slot x.frac x.slot x.frac
    else .cell x.slot x.frac x.slot x.frac

theorem compBitPiece_spec (a b : BitPiece) (f g : DyadHomeo) (x y z : BitPoint)
    (hsa : a.Sound f) (hsb : b.Sound g)
    (hy : applyBitPiece a x = some y) (hz : applyBitPiece b y = some z) :
    (compBitPiece a b x).Sound (DyadHomeo.comp f g) ∧ (compBitPiece a b x).Covers x := by
  cases a with
  | ray r1 sh1 =>
    unfold applyBitPiece at hy; dsimp only at hy
    by_cases hca : (decide (r1 ≤ x.slot) && decide (0 ≤ (x.slot : Int) + sh1)) = true
    · rw [if_pos hca] at hy; cases hy
      have hr1 : r1 ≤ x.slot := of_decide_eq_true (Bool.and_eq_true_iff.mp hca).1
      have hnn1 : 0 ≤ (x.slot : Int) + sh1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hca).2
      cases b with
      | ray r2 sh2 =>
        unfold applyBitPiece at hz; dsimp only at hz
        by_cases hcb : (decide (r2 ≤ ((x.slot : Int) + sh1).toNat) &&
            decide (0 ≤ (((x.slot : Int) + sh1).toNat : Int) + sh2)) = true
        · rw [if_pos hcb] at hz; cases hz
          have hr2 : r2 ≤ ((x.slot : Int) + sh1).toNat := of_decide_eq_true (Bool.and_eq_true_iff.mp hcb).1
          have hnn2 : 0 ≤ (((x.slot : Int) + sh1).toNat : Int) + sh2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcb).2
          unfold compBitPiece; dsimp only
          refine ⟨fun s bs hs => ?_, ?_⟩
          · have hs1 : r1 ≤ s := Nat.le_trans (Nat.le_max_left _ _) hs
            have hsr : (if sh1 < (r2 : Int) then ((r2 : Int) - sh1).toNat else 0) ≤ s :=
              Nat.le_trans (Nat.le_max_right _ _) hs
            rcases hsa s bs hs1 with ⟨hnn1s, heq1⟩
            have hs2 : r2 ≤ ((s : Int) + sh1).toNat := by
              by_cases hlt : sh1 < (r2 : Int)
              · rw [if_pos hlt] at hsr; omega
              · rw [if_neg hlt] at hsr; omega
            rcases hsb ((s : Int) + sh1).toNat bs hs2 with ⟨hnn2s, heq2⟩
            refine ⟨by omega, ?_⟩
            have htn : ((((s : Int) + sh1).toNat : Int) + sh2).toNat = ((s : Int) + (sh1 + sh2)).toNat := by omega
            rw [htn] at heq2
            exact Dyad.eqv_trans (g.congr heq1) heq2
          · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
            have hle_max : max r1 (if sh1 < (r2 : Int) then ((r2 : Int) - sh1).toNat else 0) ≤ x.slot := by
              apply Nat.max_le.mpr
              refine ⟨hr1, ?_⟩
              by_cases hlt : sh1 < (r2 : Int)
              · rw [if_pos hlt]; omega
              · rw [if_neg hlt]; omega
            rw [decide_eq_true hle_max, decide_eq_true (by omega : 0 ≤ (x.slot : Int) + (sh1 + sh2))]; rfl
        · rw [if_neg hcb] at hz; cases hz
      | cell s2 p2 s3 p3 =>
        unfold applyBitPiece at hz; dsimp only at hz
        by_cases hsb_eq : (((x.slot : Int) + sh1).toNat == s2) = true
        · rw [if_pos hsb_eq] at hz
          have hs2eq : ((x.slot : Int) + sh1).toNat = s2 := beq_iff_eq.mp hsb_eq
          cases hst : stripBitPrefix p2 x.frac with
          | none => rw [hst] at hz; cases hz
          | some tail =>
            rw [hst] at hz; cases hz
            unfold compBitPiece; dsimp only
            have hs1eq : ((s2 : Int) - sh1).toNat = x.slot := by omega
            refine ⟨fun t => ?_, ?_⟩
            · rw [hs1eq]
              rcases hsa x.slot (p2 ++ t) hr1 with ⟨_, heq1⟩
              rw [hs2eq] at heq1
              exact Dyad.eqv_trans (g.congr heq1) (hsb t)
            · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
              rw [hs1eq, nat_beq_self, Bool.true_and, hst]; rfl
        · rw [if_neg hsb_eq] at hz; cases hz
    · rw [if_neg hca] at hy; cases hy
  | cell s1 p1 s2 p2 =>
    unfold applyBitPiece at hy; dsimp only at hy
    by_cases hslot : (x.slot == s1) = true
    · rw [if_pos hslot] at hy
      have hs1 : x.slot = s1 := beq_iff_eq.mp hslot
      cases hst1 : stripBitPrefix p1 x.frac with
      | none => rw [hst1] at hy; cases hy
      | some t1 =>
        rw [hst1] at hy; cases hy
        cases b with
        | ray r2 sh2 =>
          unfold applyBitPiece at hz; dsimp only at hz
          by_cases hcb : (decide (r2 ≤ s2) && decide (0 ≤ (s2 : Int) + sh2)) = true
          · rw [if_pos hcb] at hz; cases hz
            have hr2 : r2 ≤ s2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcb).1
            unfold compBitPiece; dsimp only
            refine ⟨fun t => ?_, ?_⟩
            · exact Dyad.eqv_trans (g.congr (hsa t)) (hsb s2 (p2 ++ t) hr2).2
            · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
              rw [hs1, nat_beq_self, Bool.true_and, hst1]; rfl
          · rw [if_neg hcb] at hz; cases hz
        | cell s2' p2' s3 p3 =>
          unfold applyBitPiece at hz; dsimp only at hz
          by_cases hs2eq : (s2 == s2') = true
          · rw [if_pos hs2eq] at hz
            have heq_s2 : s2 = s2' := beq_iff_eq.mp hs2eq
            cases hst2 : stripBitPrefix p2' (stripTrailingTrue (p2 ++ t1)) with
            | none => rw [hst2] at hz; cases hz
            | some t2 =>
              rw [hst2] at hz; cases hz
              have hEqv1 := fracVal_stripTrailingTrue (p2 ++ t1)
              have hEqv2 := stripBitPrefix_some_eqv p2' (stripTrailingTrue (p2 ++ t1)) t2 hst2
              have hEqv := Dyad.eqv_trans (Dyad.eqv_symm hEqv1) hEqv2
              rcases alignBitPrefixes_complete_of_shared_point p2 p2' t1 t2 hEqv (by rw [hst2]; rfl) with ⟨ei, eo, hal, hei⟩
              unfold compBitPiece; dsimp only
              rw [if_pos hs2eq, hal]; dsimp only
              have hal_eq := alignBitPrefixes_spec p2 p2' ei eo hal
              refine ⟨fun t => ?_, ?_⟩
              · have h1 : p1 ++ ei ++ t = p1 ++ (ei ++ t) := List.append_assoc p1 ei t
                have h2 : p2 ++ (ei ++ t) = p2' ++ (eo ++ t) := by
                  rw [← List.append_assoc, hal_eq, List.append_assoc]
                have h3 : p3 ++ eo ++ t = p3 ++ (eo ++ t) := List.append_assoc p3 eo t
                rw [h1, h3]
                have ha1 := hsa (ei ++ t)
                rw [h2, heq_s2] at ha1
                exact Dyad.eqv_trans (g.congr ha1) (hsb (eo ++ t))
              · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
                rw [hs1, nat_beq_self, Bool.true_and]
                cases cei : stripBitPrefix ei t1 with
                | none => rw [cei] at hei; cases hei
                | some t3 =>
                  have hcomb : stripBitPrefix (p1 ++ ei) x.frac = some t3 :=
                    stripBitPrefix_append_eq_some.mpr ⟨t1, hst1, cei⟩
                  rw [hcomb]; rfl
          · rw [if_neg hs2eq] at hz; cases hz
    · rw [if_neg hslot] at hy; cases hy

/-! ### Part 1.3: Computable Subsumption, Exact Sister-Cell / Ray Coalescing, & Conservation -/

def isPrefixBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefixBool xs ys

theorem isPrefixBool_true_iff : ∀ (p q : List Bool),
    isPrefixBool p q = true ↔ ∃ suf, q = p ++ suf
  | [], q => ⟨fun _ => ⟨q, rfl⟩, fun _ => rfl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), fun h => by rcases h with ⟨_, h⟩; cases h⟩
  | x :: xs, y :: ys => by
    unfold isPrefixBool
    rw [Bool.and_eq_true_iff, beq_iff_eq, isPrefixBool_true_iff]
    constructor
    · rintro ⟨rfl, suf, rfl⟩; exact ⟨suf, rfl⟩
    · rintro ⟨suf, h⟩; cases h; exact ⟨rfl, suf, rfl⟩

theorem isPrefixBool_refl (p : List Bool) : isPrefixBool p p = true :=
  (isPrefixBool_true_iff p p).mpr ⟨[], (List.append_nil p).symm⟩

def pieceSubsumesBool (a b : BitPiece) : Bool :=
  match a, b with
  | .ray r1 sh1, .ray r2 sh2 => decide (r1 ≤ r2) && (sh1 == sh2)
  | .ray r1 sh1, .cell s1 _ s2 _ =>
    decide (r1 ≤ s1) && decide (0 ≤ (s1 : Int) + sh1) && (s2 == ((s1 : Int) + sh1).toNat)
  | .cell s1a p1a s2a p2a, .cell s1b p1b s2b p2b =>
    (s1a == s1b) && (s2a == s2b) &&
    isPrefixBool p1a p1b && isPrefixBool p2a p2b &&
    (p1b.drop p1a.length == p2b.drop p2a.length)
  | .cell _ _ _ _, .ray _ _ => false

theorem pieceSubsumesBool_refl (a : BitPiece) : pieceSubsumesBool a a = true := by
  cases a with
  | ray r sh =>
    unfold pieceSubsumesBool; dsimp only
    rw [decide_eq_true (Nat.le_refl r), int_beq_self]; rfl
  | cell s1 p1 s2 p2 =>
    unfold pieceSubsumesBool; dsimp only
    rw [nat_beq_self, nat_beq_self, isPrefixBool_refl, isPrefixBool_refl,
        List.drop_length, List.drop_length, listBool_beq_self]; rfl

theorem pieceSubsumesBool_covers {a b : BitPiece} (hs : pieceSubsumesBool a b = true)
    (x : BitPoint) (hcov : b.Covers x) : a.Covers x := by
  cases a with
  | ray r1 sh1 =>
    cases b with
    | ray r2 sh2 =>
      unfold pieceSubsumesBool at hs; unfold BitPiece.Covers BitPiece.coversBool at hcov ⊢; dsimp only at hs hcov ⊢
      rcases Bool.and_eq_true_iff.mp hs with ⟨hr, hsh⟩
      rcases Bool.and_eq_true_iff.mp hcov with ⟨hx, hnn⟩
      have hr' := of_decide_eq_true hr
      have hx' := of_decide_eq_true hx
      have hnn' := of_decide_eq_true hnn
      have hsh' : sh1 = sh2 := beq_iff_eq.mp hsh; subst hsh'
      rw [decide_eq_true (Nat.le_trans hr' hx'), decide_eq_true hnn']; rfl
    | cell s1 p1 s2 p2 =>
      unfold pieceSubsumesBool at hs; unfold BitPiece.Covers BitPiece.coversBool at hcov ⊢; dsimp only at hs hcov ⊢
      rcases Bool.and_eq_true_iff.mp hs with ⟨h1, _⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨hr, hnn⟩
      rcases Bool.and_eq_true_iff.mp hcov with ⟨hslot, _⟩
      have hseq : x.slot = s1 := beq_iff_eq.mp hslot
      rw [hseq, hr, hnn]; rfl
  | cell s1a p1a s2a p2a =>
    cases b with
    | ray _ _ => cases hs
    | cell s1b p1b s2b p2b =>
      unfold pieceSubsumesBool at hs; unfold BitPiece.Covers BitPiece.coversBool at hcov ⊢; dsimp only at hs hcov ⊢
      rcases Bool.and_eq_true_iff.mp hs with ⟨h1, _⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
      rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, hp1⟩
      rcases Bool.and_eq_true_iff.mp h3 with ⟨hs1, _⟩
      rcases Bool.and_eq_true_iff.mp hcov with ⟨hxs, hst⟩
      have he1 : s1a = s1b := beq_iff_eq.mp hs1
      have he2 : x.slot = s1b := beq_iff_eq.mp hxs
      rcases (isPrefixBool_true_iff p1a p1b).mp hp1 with ⟨suf, rfl⟩
      rw [he1, he2, nat_beq_self, Bool.true_and]
      cases c : stripBitPrefix (p1a ++ suf) x.frac with
      | none => rw [c] at hst; cases hst
      | some _ =>
        rcases stripBitPrefix_append_eq_some.mp c with ⟨mid, hmid, _⟩
        rw [hmid]; rfl

theorem pieceSubsumesBool_trans {a b c : BitPiece}
    (h1 : pieceSubsumesBool a b = true) (h2 : pieceSubsumesBool b c = true) :
    pieceSubsumesBool a c = true := by
  cases a with
  | ray r1 sh1 =>
    cases b with
    | ray r2 sh2 =>
      unfold pieceSubsumesBool at h1; dsimp only at h1
      rcases Bool.and_eq_true_iff.mp h1 with ⟨hr12, hsh12⟩
      have hsh : sh1 = sh2 := beq_iff_eq.mp hsh12; subst hsh
      have hr : r1 ≤ r2 := of_decide_eq_true hr12
      cases c with
      | ray r3 sh3 =>
        unfold pieceSubsumesBool at h2 ⊢; dsimp only at h2 ⊢
        rcases Bool.and_eq_true_iff.mp h2 with ⟨hr23, hsh23⟩
        rw [decide_eq_true (Nat.le_trans hr (of_decide_eq_true hr23)), hsh23]; rfl
      | cell s1 p1 s2 p2 =>
        unfold pieceSubsumesBool at h2 ⊢; dsimp only at h2 ⊢
        rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, hs2⟩
        rcases Bool.and_eq_true_iff.mp h2a with ⟨hr2s, hnn⟩
        rw [decide_eq_true (Nat.le_trans hr (of_decide_eq_true hr2s)), hnn, hs2]; rfl
    | cell s1b p1b s2b p2b =>
      unfold pieceSubsumesBool at h1; dsimp only at h1
      rcases Bool.and_eq_true_iff.mp h1 with ⟨h1a, hs2b⟩
      rcases Bool.and_eq_true_iff.mp h1a with ⟨hr1s, hnn1⟩
      cases c with
      | ray _ _ => cases h2
      | cell s1c p1c s2c p2c =>
        unfold pieceSubsumesBool at h2 ⊢; dsimp only at h2 ⊢
        rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, _⟩
        rcases Bool.and_eq_true_iff.mp h2a with ⟨h2b, _⟩
        rcases Bool.and_eq_true_iff.mp h2b with ⟨h2c, _⟩
        rcases Bool.and_eq_true_iff.mp h2c with ⟨hs1eq, hs2eq⟩
        have e1 : s1b = s1c := beq_iff_eq.mp hs1eq; subst e1
        have e2 : s2b = s2c := beq_iff_eq.mp hs2eq; subst e2
        rw [hr1s, hnn1, hs2b]; rfl
  | cell s1a p1a s2a p2a =>
    cases b with
    | ray _ _ => cases h1
    | cell s1b p1b s2b p2b =>
      cases c with
      | ray _ _ => cases h2
      | cell s1c p1c s2c p2c =>
        unfold pieceSubsumesBool at h1 h2 ⊢; dsimp only at h1 h2 ⊢
        rcases Bool.and_eq_true_iff.mp h1 with ⟨h1a, hd1⟩
        rcases Bool.and_eq_true_iff.mp h1a with ⟨h1b, hp2ab⟩
        rcases Bool.and_eq_true_iff.mp h1b with ⟨h1c, hp1ab⟩
        rcases Bool.and_eq_true_iff.mp h1c with ⟨hs1ab, hs2ab⟩
        rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, hd2⟩
        rcases Bool.and_eq_true_iff.mp h2a with ⟨h2b, hp2bc⟩
        rcases Bool.and_eq_true_iff.mp h2b with ⟨h2c, hp1bc⟩
        rcases Bool.and_eq_true_iff.mp h2c with ⟨hs1bc, hs2bc⟩
        have e1 : s1a = s1b := beq_iff_eq.mp hs1ab; subst e1
        have e2 : s2a = s2b := beq_iff_eq.mp hs2ab; subst e2
        have e3 : s1a = s1c := beq_iff_eq.mp hs1bc; subst e3
        have e4 : s2a = s2c := beq_iff_eq.mp hs2bc; subst e4
        rcases (isPrefixBool_true_iff p1a p1b).mp hp1ab with ⟨u1, rfl⟩
        rcases (isPrefixBool_true_iff p2a p2b).mp hp2ab with ⟨u2, rfl⟩
        rcases (isPrefixBool_true_iff (p1a ++ u1) p1c).mp hp1bc with ⟨v1, rfl⟩
        rcases (isPrefixBool_true_iff (p2a ++ u2) p2c).mp hp2bc with ⟨v2, rfl⟩
        have hu : u1 = u2 := by have := beq_iff_eq.mp hd1; simp at this; exact this
        have hv : v1 = v2 := by have := beq_iff_eq.mp hd2; simp at this; exact this
        subst hu; subst hv
        rw [nat_beq_self, nat_beq_self]
        rw [(isPrefixBool_true_iff p1a ((p1a ++ u1) ++ v1)).mpr ⟨u1 ++ v1, List.append_assoc _ _ _⟩]
        rw [(isPrefixBool_true_iff p2a ((p2a ++ u1) ++ v1)).mpr ⟨u1 ++ v1, List.append_assoc _ _ _⟩]
        rw [List.append_assoc, List.append_assoc, List.drop_left, List.drop_left, listBool_beq_self]; rfl

def splitLast? : List Bool → Option (List Bool × Bool)
  | [] => none
  | [b] => some ([], b)
  | b :: c :: rest =>
    match splitLast? (c :: rest) with
    | some (init, last) => some (b :: init, last)
    | none => none

theorem splitLast?_some_eq : ∀ (xs init : List Bool) (last : Bool),
    splitLast? xs = some (init, last) → xs = init ++ [last]
  | [], _, _, h => by cases h
  | [_], _, _, h => by cases h; rfl
  | b :: c :: rest, init, last, h => by
    unfold splitLast? at h
    cases hc : splitLast? (c :: rest) with
    | none => rw [hc] at h; cases h
    | some pair =>
      rcases pair with ⟨i', l'⟩
      rw [hc] at h; cases h
      have ih := splitLast?_some_eq (c :: rest) i' last hc
      simp [ih]

theorem splitLast?_append_singleton (p : List Bool) (b : Bool) :
    splitLast? (p ++ [b]) = some (p, b) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, splitLast?] at ih ⊢
      rw [ih]

def tryCoalesceSister (a b : BitPiece) : Option BitPiece :=
  match a, b with
  | .cell s1a p1a s2a p2a, .cell s1b p1b s2b p2b =>
    if s1a == s1b && s2a == s2b then
      match splitLast? p1a, splitLast? p2a, splitLast? p1b, splitLast? p2b with
      | some (par1a, b1a), some (par2a, b2a), some (par1b, b1b), some (par2b, b2b) =>
        if par1a == par1b && par2a == par2b && b1a == b2a && b1b == b2b && (b1a != b1b) then
          some (.cell s1a par1a s2a par2a)
        else none
      | _, _, _, _ => none
    else none
  | _, _ => none

/-- **THEOREM (Exact Same-Affine-Piece Sister-Cell Merge Soundness & Domain Union)**:
    Sister-cell merging ONLY merges two strictly disjoint dyadic cells on the exact same
    affine extension (`s1a = s1b`, `s2a = s2b`, `|p1a| - |p2a| = |par1| - |par2|`),
    strictly decreases prefix depth by `1`, preserves `BitPiece.Sound`, and covers the
    EXACT union `m.Covers x ↔ a.Covers x ∨ b.Covers x`. -/
theorem theorem_sister_merge_same_affine_piece (a b m : BitPiece)
    (hm : tryCoalesceSister a b = some m) :
    (∃ s1 p1 s2 p2 bit,
      a = .cell s1 (p1 ++ [bit]) s2 (p2 ++ [bit]) ∧
      b = .cell s1 (p1 ++ [!bit]) s2 (p2 ++ [!bit]) ∧
      m = .cell s1 p1 s2 p2) ∧
    (∀ x, ¬ (a.Covers x ∧ b.Covers x)) ∧
    (∀ x, m.Covers x ↔ a.Covers x ∨ b.Covers x) ∧
    (pieceSubsumesBool m a = true ∧ pieceSubsumesBool m b = true) ∧
    (∀ h : DyadHomeo, a.Sound h → b.Sound h → m.Sound h) := by
  cases a with
  | ray _ _ => cases hm
  | cell s1a p1a s2a p2a =>
    cases b with
    | ray _ _ => cases hm
    | cell s1b p1b s2b p2b =>
      unfold tryCoalesceSister at hm; dsimp only at hm
      by_cases hs : (s1a == s1b && s2a == s2b) = true
      · rw [if_pos hs] at hm
        rcases Bool.and_eq_true_iff.mp hs with ⟨hs1, hs2⟩
        have es1 : s1a = s1b := beq_iff_eq.mp hs1; subst es1
        have es2 : s2a = s2b := beq_iff_eq.mp hs2; subst es2
        cases h1a : splitLast? p1a with
        | none => rw [h1a] at hm; cases hm
        | some pa1 =>
          rcases pa1 with ⟨par1a, b1a⟩
          cases h2a : splitLast? p2a with
          | none => rw [h1a, h2a] at hm; cases hm
          | some pa2 =>
            rcases pa2 with ⟨par2a, b2a⟩
            cases h1b : splitLast? p1b with
            | none => rw [h1a, h2a, h1b] at hm; cases hm
            | some pb1 =>
              rcases pb1 with ⟨par1b, b1b⟩
              cases h2b : splitLast? p2b with
              | none => rw [h1a, h2a, h1b, h2b] at hm; cases hm
              | some pb2 =>
                rcases pb2 with ⟨par2b, b2b⟩
                rw [h1a, h2a, h1b, h2b] at hm; dsimp only at hm
                by_cases hc : (par1a == par1b && par2a == par2b && b1a == b2a && b1b == b2b && (b1a != b1b)) = true
                · rw [if_pos hc] at hm; cases hm
                  rcases Bool.and_eq_true_iff.mp hc with ⟨hc1, hne⟩
                  rcases Bool.and_eq_true_iff.mp hc1 with ⟨hc2, hb12b⟩
                  rcases Bool.and_eq_true_iff.mp hc2 with ⟨hc3, hb12a⟩
                  rcases Bool.and_eq_true_iff.mp hc3 with ⟨hp1, hp2⟩
                  have ep1 : par1a = par1b := beq_iff_eq.mp hp1; subst ep1
                  have ep2 : par2a = par2b := beq_iff_eq.mp hp2; subst ep2
                  have eb1 : b1a = b2a := beq_iff_eq.mp hb12a; subst eb1
                  have eb2 : b1b = b2b := beq_iff_eq.mp hb12b; subst eb2
                  have enot : b1b = !b1a := by cases b1a <;> cases b1b <;> simp at hne ⊢
                  subst enot
                  have eq1a := splitLast?_some_eq p1a par1a b1a h1a
                  have eq2a := splitLast?_some_eq p2a par2a b1a h2a
                  have eq1b := splitLast?_some_eq p1b par1a (!b1a) h1b
                  have eq2b := splitLast?_some_eq p2b par2a (!b1a) h2b
                  subst eq1a; subst eq2a; subst eq1b; subst eq2b
                  refine ⟨⟨s1a, par1a, s2a, par2a, b1a, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
                  · intro x ⟨ha, hb⟩
                    unfold BitPiece.Covers BitPiece.coversBool at ha hb
                    rcases Bool.and_eq_true_iff.mp ha with ⟨_, ha'⟩
                    rcases Bool.and_eq_true_iff.mp hb with ⟨_, hb'⟩
                    cases b1a with
                    | false => exact stripBitPrefix_false_true_disjoint par1a x.frac ⟨ha', hb'⟩
                    | true => exact stripBitPrefix_false_true_disjoint par1a x.frac ⟨hb', ha'⟩
                  · intro x
                    unfold BitPiece.Covers BitPiece.coversBool; dsimp only
                    by_cases hxs : (x.slot == s1a) = true
                    · rw [hxs, Bool.true_and, Bool.true_and, Bool.true_and]
                      cases b1a with
                      | false => exact stripBitPrefix_split_last par1a x.frac
                      | true =>
                        rw [stripBitPrefix_split_last par1a x.frac]
                        exact ⟨fun h => h.symm, fun h => h.symm⟩
                    · have hxf : (x.slot == s1a) = false := by
                        cases h' : (x.slot == s1a) with | false => rfl | true => exact False.elim (hxs h')
                      rw [hxf]; simp
                  · constructor
                    · unfold pieceSubsumesBool; dsimp only
                      rw [nat_beq_self, nat_beq_self]
                      rw [(isPrefixBool_true_iff par1a (par1a ++ [b1a])).mpr ⟨[b1a], rfl⟩]
                      rw [(isPrefixBool_true_iff par2a (par2a ++ [b1a])).mpr ⟨[b1a], rfl⟩]
                      rw [List.drop_left, List.drop_left, listBool_beq_self]; rfl
                    · unfold pieceSubsumesBool; dsimp only
                      rw [nat_beq_self, nat_beq_self]
                      rw [(isPrefixBool_true_iff par1a (par1a ++ [!b1a])).mpr ⟨[!b1a], rfl⟩]
                      rw [(isPrefixBool_true_iff par2a (par2a ++ [!b1a])).mpr ⟨[!b1a], rfl⟩]
                      rw [List.drop_left, List.drop_left, listBool_beq_self]; rfl
                  · intro h hsa hsb tail
                    cases tail with
                    | nil =>
                      have htr := Dyad.addNat_congr s1a (fracVal_append_true par1a)
                      have htr2 := Dyad.addNat_congr s2a (fracVal_append_true par2a)
                      cases b1a with
                      | false =>
                        have hsub := hsb []
                        simp only [List.append_nil] at hsub ⊢
                        exact Dyad.eqv_trans (h.congr (Dyad.eqv_symm htr)) (Dyad.eqv_trans hsub htr2)
                      | true =>
                        have hsub := hsa []
                        simp only [List.append_nil] at hsub ⊢
                        exact Dyad.eqv_trans (h.congr (Dyad.eqv_symm htr)) (Dyad.eqv_trans hsub htr2)
                    | cons bit rest =>
                      have heq1 : par1a ++ bit :: rest = (par1a ++ [bit]) ++ rest := by simp
                      have heq2 : par2a ++ bit :: rest = (par2a ++ [bit]) ++ rest := by simp
                      rw [heq1, heq2]
                      cases b1a <;> cases bit
                      · exact hsa rest
                      · exact hsb rest
                      · exact hsb rest
                      · exact hsa rest
                · rw [if_neg hc] at hm; cases hm
      · rw [if_neg hs] at hm; cases hm

def tryCoalescePair (a b : BitPiece) : Option BitPiece :=
  if pieceSubsumesBool a b then some a
  else if pieceSubsumesBool b a then some b
  else
    match a, b with
    | .ray r1 sh1, .ray r2 sh2 =>
      if sh1 == sh2 then some (.ray (min r1 r2) sh1) else none
    | .ray r sh, .cell s1 p1 s2 p2 =>
      if p1.isEmpty && p2.isEmpty && (s1 + 1 == r) &&
         decide (0 ≤ (s1 : Int) + sh) && (s2 == ((s1 : Int) + sh).toNat) then
        some (.ray s1 sh)
      else none
    | .cell s1 p1 s2 p2, .ray r sh =>
      if p1.isEmpty && p2.isEmpty && (s1 + 1 == r) &&
         decide (0 ≤ (s1 : Int) + sh) && (s2 == ((s1 : Int) + sh).toNat) then
        some (.ray s1 sh)
      else none
    | .cell _ _ _ _, .cell _ _ _ _ => tryCoalesceSister a b

theorem tryCoalescePair_spec (a b m : BitPiece) (hm : tryCoalescePair a b = some m) :
    (∀ x, m.Covers x ↔ a.Covers x ∨ b.Covers x) ∧
    (pieceSubsumesBool m a = true ∧ pieceSubsumesBool m b = true) ∧
    (∀ h : DyadHomeo, a.Sound h → b.Sound h → m.Sound h) := by
  unfold tryCoalescePair at hm
  by_cases h1 : pieceSubsumesBool a b = true
  · rw [if_pos h1] at hm; cases hm
    refine ⟨fun x => ⟨fun ha => Or.inl ha, fun h => h.elim id (pieceSubsumesBool_covers h1 x)⟩,
            ⟨pieceSubsumesBool_refl a, h1⟩, fun _ hsa _ => hsa⟩
  · rw [if_neg h1] at hm
    by_cases h2 : pieceSubsumesBool b a = true
    · rw [if_pos h2] at hm; cases hm
      refine ⟨fun x => ⟨fun hb => Or.inr hb, fun h => h.elim (pieceSubsumesBool_covers h2 x) id⟩,
              ⟨h2, pieceSubsumesBool_refl b⟩, fun _ _ hsb => hsb⟩
    · rw [if_neg h2] at hm
      cases a with
      | ray r1 sh1 =>
        cases b with
        | ray r2 sh2 =>
          dsimp only at hm
          by_cases hsh : (sh1 == sh2) = true
          · rw [if_pos hsh] at hm; cases hm
            have esh : sh1 = sh2 := beq_iff_eq.mp hsh; subst esh
            refine ⟨fun x => ?_, ?_, fun h hsa hsb s bs hs => ?_⟩
            · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
              constructor
              · intro h
                rcases Bool.and_eq_true_iff.mp h with ⟨hm1, hnn⟩
                have hmin : min r1 r2 ≤ x.slot := of_decide_eq_true hm1
                by_cases hr : r1 ≤ r2
                · left; rw [decide_eq_true (by omega : r1 ≤ x.slot), hnn]; rfl
                · right; rw [decide_eq_true (by omega : r2 ≤ x.slot), hnn]; rfl
              · intro h
                rcases h with ha | hb
                · rcases Bool.and_eq_true_iff.mp ha with ⟨hx, hnn⟩
                  have h1' := of_decide_eq_true hx
                  rw [decide_eq_true (Nat.le_trans (Nat.min_le_left _ _) h1'), hnn]; rfl
                · rcases Bool.and_eq_true_iff.mp hb with ⟨hx, hnn⟩
                  have h2' := of_decide_eq_true hx
                  rw [decide_eq_true (Nat.le_trans (Nat.min_le_right _ _) h2'), hnn]; rfl
            · unfold pieceSubsumesBool; dsimp only
              exact ⟨by rw [decide_eq_true (Nat.min_le_left _ _), int_beq_self]; rfl,
                     by rw [decide_eq_true (Nat.min_le_right _ _), int_beq_self]; rfl⟩
            · by_cases hr : r1 ≤ s
              · exact hsa s bs hr
              · exact hsb s bs (by omega)
          · rw [if_neg hsh] at hm; cases hm
        | cell s1 p1 s2 p2 =>
          dsimp only at hm
          by_cases hre : (p1.isEmpty && p2.isEmpty && (s1 + 1 == r1) &&
              decide (0 ≤ (s1 : Int) + sh1) && (s2 == ((s1 : Int) + sh1).toNat)) = true
          · rw [if_pos hre] at hm; cases hm
            rcases Bool.and_eq_true_iff.mp hre with ⟨hre1, hs2⟩
            rcases Bool.and_eq_true_iff.mp hre1 with ⟨hre2, hnn⟩
            rcases Bool.and_eq_true_iff.mp hre2 with ⟨hre3, hr1eq⟩
            rcases Bool.and_eq_true_iff.mp hre3 with ⟨hp1e, hp2e⟩
            cases p1 with | cons _ _ => cases hp1e | nil =>
            cases p2 with | cons _ _ => cases hp2e | nil =>
            have er1 : s1 + 1 = r1 := beq_iff_eq.mp hr1eq; subst er1
            have es2 : s2 = ((s1 : Int) + sh1).toNat := beq_iff_eq.mp hs2; subst es2
            have hnn' := of_decide_eq_true hnn
            refine ⟨fun x => ?_, ?_, fun h hsa hsb s bs hs => ?_⟩
            · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
              constructor
              · intro hm'
                rcases Bool.and_eq_true_iff.mp hm' with ⟨hge, hnnx⟩
                have hge' := of_decide_eq_true hge
                by_cases heq : x.slot = s1
                · right; rw [heq, nat_beq_self]; rfl
                · left; rw [decide_eq_true (by omega : s1 + 1 ≤ x.slot), hnnx]; rfl
              · intro h
                rcases h with ha | hb
                · rcases Bool.and_eq_true_iff.mp ha with ⟨hge, hnnx⟩
                  have hge' := of_decide_eq_true hge
                  rw [decide_eq_true (by omega : s1 ≤ x.slot), hnnx]; rfl
                · rcases Bool.and_eq_true_iff.mp hb with ⟨hxs, _⟩
                  have hxe : x.slot = s1 := beq_iff_eq.mp hxs
                  rw [hxe, decide_eq_true (Nat.le_refl s1), hnn]; rfl
            · unfold pieceSubsumesBool; dsimp only
              exact ⟨by rw [decide_eq_true (by omega : s1 ≤ s1 + 1), int_beq_self]; rfl,
                     by rw [decide_eq_true (Nat.le_refl s1), hnn, nat_beq_self]; rfl⟩
            · by_cases heq : s = s1
              · subst heq; exact ⟨hnn', hsb bs⟩
              · exact hsa s bs (by omega)
          · rw [if_neg hre] at hm; cases hm
      | cell s1 p1 s2 p2 =>
        cases b with
        | ray r2 sh2 =>
          dsimp only at hm
          by_cases hre : (p1.isEmpty && p2.isEmpty && (s1 + 1 == r2) &&
              decide (0 ≤ (s1 : Int) + sh2) && (s2 == ((s1 : Int) + sh2).toNat)) = true
          · rw [if_pos hre] at hm; cases hm
            rcases Bool.and_eq_true_iff.mp hre with ⟨hre1, hs2⟩
            rcases Bool.and_eq_true_iff.mp hre1 with ⟨hre2, hnn⟩
            rcases Bool.and_eq_true_iff.mp hre2 with ⟨hre3, hr2eq⟩
            rcases Bool.and_eq_true_iff.mp hre3 with ⟨hp1e, hp2e⟩
            cases p1 with | cons _ _ => cases hp1e | nil =>
            cases p2 with | cons _ _ => cases hp2e | nil =>
            have er2 : s1 + 1 = r2 := beq_iff_eq.mp hr2eq; subst er2
            have es2 : s2 = ((s1 : Int) + sh2).toNat := beq_iff_eq.mp hs2; subst es2
            have hnn' := of_decide_eq_true hnn
            refine ⟨fun x => ?_, ?_, fun h hsa hsb s bs hs => ?_⟩
            · unfold BitPiece.Covers BitPiece.coversBool; dsimp only
              constructor
              · intro hm'
                rcases Bool.and_eq_true_iff.mp hm' with ⟨hge, hnnx⟩
                have hge' := of_decide_eq_true hge
                by_cases heq : x.slot = s1
                · left; rw [heq, nat_beq_self]; rfl
                · right; rw [decide_eq_true (by omega : s1 + 1 ≤ x.slot), hnnx]; rfl
              · intro h
                rcases h with ha | hb
                · rcases Bool.and_eq_true_iff.mp ha with ⟨hxs, _⟩
                  have hxe : x.slot = s1 := beq_iff_eq.mp hxs
                  rw [hxe, decide_eq_true (Nat.le_refl s1), hnn]; rfl
                · rcases Bool.and_eq_true_iff.mp hb with ⟨hge, hnnx⟩
                  have hge' := of_decide_eq_true hge
                  rw [decide_eq_true (by omega : s1 ≤ x.slot), hnnx]; rfl
            · unfold pieceSubsumesBool; dsimp only
              exact ⟨by rw [decide_eq_true (Nat.le_refl s1), hnn, nat_beq_self]; rfl,
                     by rw [decide_eq_true (by omega : s1 ≤ s1 + 1), int_beq_self]; rfl⟩
            · by_cases heq : s = s1
              · subst heq; exact ⟨hnn', hsa bs⟩
              · exact hsb s bs (by omega)
          · rw [if_neg hre] at hm; cases hm
        | cell s1b p1b s2b p2b =>
          have hs := theorem_sister_merge_same_affine_piece (.cell s1 p1 s2 p2) (.cell s1b p1b s2b p2b) m hm
          exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-! ### Part 1.4: Cascading Table Insertion (`insertGateTable`) & Exact Conservation -/

def TableSound (h : DyadHomeo) (tbl : List BitPiece) : Prop :=
  ∀ p ∈ tbl, p.Sound h

def tableCovers (tbl : List BitPiece) (x : BitPoint) : Prop :=
  ∃ p ∈ tbl, p.Covers x

def lookupTable : List BitPiece → BitPoint → Option (BitPiece × BitPoint)
  | [], _ => none
  | p :: ps, x =>
    match applyBitPiece p x with
    | some y => some (p, y)
    | none => lookupTable ps x

theorem lookupTable_spec (h : DyadHomeo) (tbl : List BitPiece) (x : BitPoint)
    (hs : TableSound h tbl) :
    (∀ pc y, lookupTable tbl x = some (pc, y) →
      pc ∈ tbl ∧ pc.Sound h ∧ pc.Covers x ∧ applyBitPiece pc x = some y ∧
      Dyad.Eqv (evalBitPoint y) (h.fwd (evalBitPoint x))) ∧
    (lookupTable tbl x = none → ¬ tableCovers tbl x) := by
  induction tbl with
  | nil =>
    exact ⟨(fun _ _ h => nomatch h), fun _ h => by rcases h with ⟨_, hp, _⟩; cases hp⟩
  | cons p ps ih =>
    have hsp : p.Sound h := hs p (List.Mem.head ps)
    have hsps : TableSound h ps := fun q hq => hs q (List.Mem.tail p hq)
    rcases ih hsps with ⟨ihs, ihn⟩
    unfold lookupTable
    cases happ : applyBitPiece p x with
    | some y =>
      refine ⟨fun pc' y' heq => ?_, fun h => nomatch h⟩
      cases heq
      have hres := applyBitPiece_sound p h x y hsp happ
      exact ⟨List.Mem.head ps, hsp, hres.1, happ, hres.2⟩
    | none =>
      refine ⟨fun pc' y' heq => ?_, fun hnone ⟨q, hq, hcov⟩ => ?_⟩
      · rcases ihs pc' y' heq with ⟨hm, h1, h2, h3, h4⟩
        exact ⟨List.Mem.tail p hm, h1, h2, h3, h4⟩
      · cases hq with
        | head =>
          have hsome := (applyBitPiece_isSome_iff_covers p x).mpr hcov
          rw [happ] at hsome; cases hsome
        | tail _ hq' =>
          exact ihn hnone ⟨q, hq', hcov⟩

def extractCoalescePartner : List BitPiece → BitPiece → Option (BitPiece × List BitPiece)
  | [], _ => none
  | ex :: rest, cur =>
    match tryCoalescePair cur ex with
    | some m => some (m, rest)
    | none =>
      match extractCoalescePartner rest cur with
      | some (m, rest') => some (m, ex :: rest')
      | none => none

theorem extractCoalescePartner_spec (tbl : List BitPiece) (cur : BitPiece) :
    ∀ m rem, extractCoalescePartner tbl cur = some (m, rem) →
      rem.length + 1 = tbl.length ∧
      (∃ ex ∈ tbl, tryCoalescePair cur ex = some m ∧
        (∀ q ∈ rem, q ∈ tbl) ∧
        (∀ q ∈ tbl, q = ex ∨ q ∈ rem)) := by
  induction tbl with
  | nil => intro _ _ h; cases h
  | cons ex rest ih =>
    intro m rem h
    unfold extractCoalescePartner at h
    cases hc : tryCoalescePair cur ex with
    | some m0 =>
      rw [hc] at h; cases h
      exact ⟨rfl, ⟨ex, List.Mem.head rest, hc,
        fun q hq => List.Mem.tail ex hq,
        fun q hq => by cases hq with | head => exact Or.inl rfl | tail _ h' => exact Or.inr h'⟩⟩
    | none =>
      rw [hc] at h
      cases he : extractCoalescePartner rest cur with
      | none => rw [he] at h; cases h
      | some pair =>
        rcases pair with ⟨m', rest'⟩
        rw [he] at h; cases h
        rcases ih m rest' he with ⟨hlen, ex0, hex0, htry, hsub, hcov⟩
        refine ⟨by simp [hlen], ⟨ex0, List.Mem.tail ex hex0, htry, ?_, ?_⟩⟩
        · intro q hq
          cases hq with
          | head => exact List.Mem.head rest
          | tail _ hq' => exact List.Mem.tail ex (hsub q hq')
        · intro q hq
          cases hq with
          | head => exact Or.inr (List.Mem.head rest')
          | tail _ hq' =>
            rcases hcov q hq' with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.Mem.tail ex hmem)

def insertCoalesceLoop : Nat → List BitPiece → BitPiece → List BitPiece × Nat
  | 0, tbl, cur => (cur :: tbl, 0)
  | fuel + 1, tbl, cur =>
    match extractCoalescePartner tbl cur with
    | some (m, rem) =>
      let (outTbl, moreMerges) := insertCoalesceLoop fuel rem m
      (outTbl, moreMerges + 1)
    | none => (cur :: tbl, 0)

def insertGateTable (useCoalesce : Bool) (tbl : List BitPiece) (pc : BitPiece) :
    List BitPiece × Nat :=
  if useCoalesce then insertCoalesceLoop tbl.length tbl pc
  else (pc :: tbl, 0)

theorem insertCoalesceLoop_spec (fuel : Nat) :
    ∀ (tbl : List BitPiece) (cur : BitPiece),
      let res := insertCoalesceLoop fuel tbl cur
      res.1.length + res.2 = tbl.length + 1 ∧
      1 ≤ res.1.length ∧
      res.1.length ≤ tbl.length + 1 ∧
      (∀ h : DyadHomeo, TableSound h tbl → cur.Sound h → TableSound h res.1) ∧
      (∀ x, tableCovers res.1 x ↔ tableCovers tbl x ∨ cur.Covers x) ∧
      (∃ p ∈ res.1, pieceSubsumesBool p cur = true) ∧
      (∀ q ∈ tbl, ∃ p ∈ res.1, pieceSubsumesBool p q = true) := by
  induction fuel with
  | zero =>
    intro tbl cur
    dsimp only [insertCoalesceLoop]
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro h hst hsc p hp
      cases hp with | head => exact hsc | tail _ hp' => exact hst p hp'
    · intro x; constructor
      · rintro ⟨p, hp, hcov⟩
        cases hp with | head => exact Or.inr hcov | tail _ hp' => exact Or.inl ⟨p, hp', hcov⟩
      · rintro (⟨p, hp, hcov⟩ | hcov)
        · exact ⟨p, List.Mem.tail cur hp, hcov⟩
        · exact ⟨cur, List.Mem.head tbl, hcov⟩
    · exact ⟨cur, List.Mem.head tbl, pieceSubsumesBool_refl cur⟩
    · intro q hq; exact ⟨q, List.Mem.tail cur hq, pieceSubsumesBool_refl q⟩
  | succ f ih =>
    intro tbl cur
    dsimp only [insertCoalesceLoop]
    cases he : extractCoalescePartner tbl cur with
    | none =>
      dsimp only
      refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro h hst hsc p hp
        cases hp with | head => exact hsc | tail _ hp' => exact hst p hp'
      · intro x; constructor
        · rintro ⟨p, hp, hcov⟩
          cases hp with | head => exact Or.inr hcov | tail _ hp' => exact Or.inl ⟨p, hp', hcov⟩
        · rintro (⟨p, hp, hcov⟩ | hcov)
          · exact ⟨p, List.Mem.tail cur hp, hcov⟩
          · exact ⟨cur, List.Mem.head tbl, hcov⟩
      · exact ⟨cur, List.Mem.head tbl, pieceSubsumesBool_refl cur⟩
      · intro q hq; exact ⟨q, List.Mem.tail cur hq, pieceSubsumesBool_refl q⟩
    | some pair =>
      rcases pair with ⟨m, rem⟩
      dsimp only
      rcases extractCoalescePartner_spec tbl cur m rem he with ⟨hlen, ex, hex, htry, hsub, hcov_tbl⟩
      rcases tryCoalescePair_spec cur ex m htry with ⟨hmcov, ⟨hsub_cur, hsub_ex⟩, hmsound⟩
      have hrec := ih rem m
      rcases cl : insertCoalesceLoop f rem m with ⟨outTbl, more⟩
      rw [cl] at hrec; dsimp only at hrec ⊢
      rcases hrec with ⟨hcons, hne, hle, hsound, hcov, hex_m, hall_rem⟩
      refine ⟨by omega, hne, by omega, ?_, ?_, ?_, ?_⟩
      · intro h hst hsc
        exact hsound h (fun q hq => hst q (hsub q hq)) (hmsound h hsc (hst ex hex))
      · intro x
        rw [hcov x, hmcov x]
        constructor
        · rintro (⟨p, hp, hc⟩ | hcur | hex_c)
          · exact Or.inl ⟨p, hsub p hp, hc⟩
          · exact Or.inr hcur
          · exact Or.inl ⟨ex, hex, hex_c⟩
        · rintro (⟨p, hp, hc⟩ | hcur)
          · rcases hcov_tbl p hp with rfl | hrem
            · exact Or.inr (Or.inr hc)
            · exact Or.inl ⟨p, hrem, hc⟩
          · exact Or.inr (Or.inl hcur)
      · rcases hex_m with ⟨p, hp, hpm⟩
        exact ⟨p, hp, pieceSubsumesBool_trans hpm hsub_cur⟩
      · intro q hq
        rcases hcov_tbl q hq with rfl | hrem
        · rcases hex_m with ⟨p, hp, hpm⟩
          exact ⟨p, hp, pieceSubsumesBool_trans hpm hsub_ex⟩
        · exact hall_rem q hrem

theorem insertGateTable_spec (useCoalesce : Bool) (tbl : List BitPiece) (pc : BitPiece) :
    let res := insertGateTable useCoalesce tbl pc
    res.1.length + res.2 = tbl.length + 1 ∧
    1 ≤ res.1.length ∧
    res.1.length ≤ tbl.length + 1 ∧
    (useCoalesce = false → res.2 = 0 ∧ res.1 = pc :: tbl ∧ res.1.length = tbl.length + 1) ∧
    (∀ h : DyadHomeo, TableSound h tbl → pc.Sound h → TableSound h res.1) ∧
    (∀ x, tableCovers res.1 x ↔ tableCovers tbl x ∨ pc.Covers x) ∧
    (∃ p ∈ res.1, pieceSubsumesBool p pc = true) ∧
    (∀ q ∈ tbl, ∃ p ∈ res.1, pieceSubsumesBool p q = true) := by
  cases useCoalesce with
  | false =>
    unfold insertGateTable; dsimp only
    refine ⟨by simp, by simp, by simp, fun _ => ⟨rfl, rfl, by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro h hst hsp p hp
      cases hp with | head => exact hsp | tail _ hp' => exact hst p hp'
    · intro x; constructor
      · rintro ⟨p, hp, hcov⟩
        cases hp with | head => exact Or.inr hcov | tail _ hp' => exact Or.inl ⟨p, hp', hcov⟩
      · rintro (⟨p, hp, hcov⟩ | hcov)
        · exact ⟨p, List.Mem.tail pc hp, hcov⟩
        · exact ⟨pc, List.Mem.head tbl, hcov⟩
    · exact ⟨pc, List.Mem.head tbl, pieceSubsumesBool_refl pc⟩
    · intro q hq; exact ⟨q, List.Mem.tail pc hq, pieceSubsumesBool_refl q⟩
  | true =>
    unfold insertGateTable; dsimp only
    have h := insertCoalesceLoop_spec tbl.length tbl pc
    exact ⟨h.1, h.2.1, h.2.2.1, fun hf => False.elim (Bool.noConfusion hf),
           h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

-- =============================================================================
-- SECTION 2: Executable Online `CompDAG` Synthesizer with Explicit `useCoalesce`,
--            Per-Gate `(T_g, J_g, M_g)`, & Top-Level (`Q_top`) vs Recursive (`Q_rec`)
-- =============================================================================

inductive OnlineGate where
  | id
  | genx
  | genX
  | subdivId (k : Nat)
  | lift (u : Nat)
  | cat (u v : Nat)
  deriving DecidableEq, Repr

abbrev OnlineDAG := List OnlineGate

def OnlineDAGWF (dag : OnlineDAG) : Prop :=
  ∀ g, g < dag.length →
    match dag.getD g .id with
    | .id | .genx | .genX | .subdivId _ => True
    | .lift u => u < g
    | .cat u v => u < g ∧ v < g

def evalDAGSemFuel : Nat → OnlineDAG → Nat → DyadHomeo
  | 0, _, _ => DyadHomeo.id
  | f + 1, dag, g =>
    match dag.getD g .id with
    | .id => DyadHomeo.id
    | .genx => DyadHomeo.genx
    | .genX => DyadHomeo.genX
    | .subdivId _ => DyadHomeo.id
    | .lift u => DyadHomeo.lift (evalDAGSemFuel f dag u)
    | .cat u v => DyadHomeo.comp (evalDAGSemFuel f dag u) (evalDAGSemFuel f dag v)

def evalDAGSem (dag : OnlineDAG) (g : Nat) : DyadHomeo :=
  evalDAGSemFuel (g + 1) dag g

theorem evalDAGSemFuel_ge (dag : OnlineDAG) (hwf : OnlineDAGWF dag) :
    ∀ (f1 f2 g : Nat), g < dag.length → g < f1 → g < f2 →
      ∀ x, Dyad.Eqv ((evalDAGSemFuel f1 dag g).fwd x) ((evalDAGSemFuel f2 dag g).fwd x) := by
  intro f1
  induction f1 with
  | zero => intro _ g _ h1; exact False.elim (by omega)
  | succ k1 ih =>
    intro f2 g hg h1 h2 x
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ k2 =>
      unfold evalDAGSemFuel
      have hwg := hwf g hg
      cases hget : dag.getD g .id with
      | id | genx | genX | subdivId _ => exact Dyad.eqv_refl _
      | lift u =>
        rw [hget] at hwg
        have hu : u < dag.length := Nat.lt_trans hwg hg
        unfold DyadHomeo.lift; dsimp only
        by_cases hle : Dyad.Le x Dyad.one
        · rw [if_pos (decide_eq_true hle), if_pos (decide_eq_true hle)]; exact Dyad.eqv_refl _
        · rw [if_neg (by rw [decide_eq_false hle]; decide), if_neg (by rw [decide_eq_false hle]; decide)]
          exact Dyad.addNat_congr 1 (ih k2 u hu (by omega) (by omega) _)
      | cat u v =>
        rw [hget] at hwg
        have hu : u < dag.length := Nat.lt_trans hwg.1 hg
        have hv : v < dag.length := Nat.lt_trans hwg.2 hg
        unfold DyadHomeo.comp; dsimp only
        have hrecU := ih k2 u hu (by omega) (by omega) x
        have hrecV := ih k2 v hv (by omega) (by omega) ((evalDAGSemFuel k1 dag u).fwd x)
        exact Dyad.eqv_trans hrecV ((evalDAGSemFuel k2 dag v).congr hrecU)

theorem evalDAGSem_lift (dag : OnlineDAG) (hwf : OnlineDAGWF dag) {g u : Nat}
    (hg : g < dag.length) (hget : dag.getD g .id = .lift u) :
    ∀ x, Dyad.Eqv ((evalDAGSem dag g).fwd x) ((DyadHomeo.lift (evalDAGSem dag u)).fwd x) := by
  intro x
  have hwg := hwf g hg; rw [hget] at hwg
  unfold evalDAGSem evalDAGSemFuel; rw [hget]
  unfold DyadHomeo.lift; dsimp only
  by_cases hle : Dyad.Le x Dyad.one
  · rw [if_pos (decide_eq_true hle), if_pos (decide_eq_true hle)]; exact Dyad.eqv_refl _
  · rw [if_neg (by rw [decide_eq_false hle]; decide), if_neg (by rw [decide_eq_false hle]; decide)]
    exact Dyad.addNat_congr 1 (evalDAGSemFuel_ge dag hwf g (u + 1) u (Nat.lt_trans hwg hg) hwg (Nat.lt_succ_self u) _)

theorem evalDAGSem_cat (dag : OnlineDAG) (hwf : OnlineDAGWF dag) {g u v : Nat}
    (hg : g < dag.length) (hget : dag.getD g .id = .cat u v) :
    ∀ x, Dyad.Eqv ((evalDAGSem dag g).fwd x) ((DyadHomeo.comp (evalDAGSem dag u) (evalDAGSem dag v)).fwd x) := by
  intro x
  have hwg := hwf g hg; rw [hget] at hwg
  unfold evalDAGSem evalDAGSemFuel; rw [hget]
  unfold DyadHomeo.comp; dsimp only
  have hu := evalDAGSemFuel_ge dag hwf g (u + 1) u (Nat.lt_trans hwg.1 hg) hwg.1 (Nat.lt_succ_self u) x
  have hv := evalDAGSemFuel_ge dag hwf g (v + 1) v (Nat.lt_trans hwg.2 hg) hwg.2 (Nat.lt_succ_self v)
    ((evalDAGSemFuel g dag u).fwd x)
  exact Dyad.eqv_trans hv ((evalDAGSemFuel (v + 1) dag v).congr hu)

theorem piece_sound_congr {pc : BitPiece} {h1 h2 : DyadHomeo}
    (heq : ∀ x, Dyad.Eqv (h1.fwd x) (h2.fwd x)) (hs : pc.Sound h1) : pc.Sound h2 := by
  cases pc with
  | cell s1 p1 s2 p2 =>
    intro tail; exact Dyad.eqv_trans (Dyad.eqv_symm (heq _)) (hs tail)
  | ray r sh =>
    intro s bs hge; rcases hs s bs hge with ⟨hnn, hfx⟩
    exact ⟨hnn, Dyad.eqv_trans (Dyad.eqv_symm (heq _)) hfx⟩

/-- Per-gate online cache recording `(T_g, M_g, J_g)` explicitly. -/
structure GateCache where
  entries : List BitPiece
  misses  : Nat
  merges  : Nat
  deriving DecidableEq, Repr

def emptyGateCache : GateCache := ⟨[], 0, 0⟩

structure OnlineState where
  dag         : OnlineDAG
  useCoalesce : Bool
  caches      : List GateCache
  topQueries  : Nat
  recQueries  : Nat
  totalCalls  : Nat
  totalHits   : Nat
  totalMisses : Nat
  totalMerges : Nat
  deriving DecidableEq, Repr

def emptyOnlineState (dag : OnlineDAG) (useCoalesce : Bool) : OnlineState :=
  { dag := dag
    useCoalesce := useCoalesce
    caches := List.replicate dag.length emptyGateCache
    topQueries := 0
    recQueries := 0
    totalCalls := 0
    totalHits := 0
    totalMisses := 0
    totalMerges := 0 }

/-! ### Part 2.1: Per-Gate & Global Aggregation Metrics (`|T_g|`, `J_g`, `M_g`) -/

def gateWidth (st : OnlineState) (g : Nat) : Nat :=
  (st.caches.getD g emptyGateCache).entries.length

def gateMisses (st : OnlineState) (g : Nat) : Nat :=
  (st.caches.getD g emptyGateCache).misses

def gateMerges (st : OnlineState) (g : Nat) : Nat :=
  (st.caches.getD g emptyGateCache).merges

def sumGateEntries : List GateCache → Nat
  | [] => 0
  | gc :: rest => gc.entries.length + sumGateEntries rest

def sumGateMisses : List GateCache → Nat
  | [] => 0
  | gc :: rest => gc.misses + sumGateMisses rest

def sumGateMerges : List GateCache → Nat
  | [] => 0
  | gc :: rest => gc.merges + sumGateMerges rest

def maxTableWidth : List GateCache → Nat
  | [] => 0
  | gc :: rest => max gc.entries.length (maxTableWidth rest)

def maxGateMisses : List GateCache → Nat
  | [] => 0
  | gc :: rest => max gc.misses (maxGateMisses rest)

def maxGateMerges : List GateCache → Nat
  | [] => 0
  | gc :: rest => max gc.merges (maxGateMerges rest)

theorem list_getD_set_self (d : GateCache) (xs : List GateCache) (i : Nat) (v : GateCache)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  induction xs generalizing i with
  | nil => exact False.elim (by simp at hi)
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.set, List.getD, List.getElem?_cons_succ]
      exact ih j (by simp at hi; omega)

theorem list_getD_set_ne (d : GateCache) (xs : List GateCache) (i j : Nat) (v : GateCache)
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  induction xs generalizing i j with
  | nil => rfl
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ k => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [List.set, List.getD, List.getElem?_cons_succ]
        exact ih i' k (by omega)

theorem sumGateEntries_replicate_empty (n : Nat) :
    sumGateEntries (List.replicate n emptyGateCache) = 0 := by
  induction n with | zero => rfl | succ k ih => simp only [List.replicate, sumGateEntries, ih]; rfl

theorem sumGateMisses_replicate_empty (n : Nat) :
    sumGateMisses (List.replicate n emptyGateCache) = 0 := by
  induction n with | zero => rfl | succ k ih => simp only [List.replicate, sumGateMisses, ih]; rfl

theorem sumGateMerges_replicate_empty (n : Nat) :
    sumGateMerges (List.replicate n emptyGateCache) = 0 := by
  induction n with | zero => rfl | succ k ih => simp only [List.replicate, sumGateMerges, ih]; rfl

theorem sumGateMisses_set (xs : List GateCache) (i : Nat) (v : GateCache) (hi : i < xs.length) :
    sumGateMisses (xs.set i v) + (xs.getD i emptyGateCache).misses = sumGateMisses xs + v.misses := by
  induction xs generalizing i with
  | nil => exact False.elim (by simp at hi)
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.set, sumGateMisses, List.getD]; omega
    | succ j =>
      simp only [List.set, sumGateMisses, List.getD, List.getElem?_cons_succ]
      have h := ih j (by simp at hi; omega)
      simp only [List.getD] at h
      omega

theorem sumGateMerges_set (xs : List GateCache) (i : Nat) (v : GateCache) (hi : i < xs.length) :
    sumGateMerges (xs.set i v) + (xs.getD i emptyGateCache).merges = sumGateMerges xs + v.merges := by
  induction xs generalizing i with
  | nil => exact False.elim (by simp at hi)
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.set, sumGateMerges, List.getD]; omega
    | succ j =>
      simp only [List.set, sumGateMerges, List.getD, List.getElem?_cons_succ]
      have h := ih j (by simp at hi; omega)
      simp only [List.getD] at h
      omega

theorem sumGateEntries_le_length_mul_max (xs : List GateCache) :
    sumGateEntries xs ≤ xs.length * maxTableWidth xs := by
  induction xs with
  | nil => simp [sumGateEntries, maxTableWidth]
  | cons hd tl ih =>
    simp only [sumGateEntries, maxTableWidth, List.length_cons]
    have h1 : hd.entries.length ≤ max hd.entries.length (maxTableWidth tl) := Nat.le_max_left _ _
    have h2 : tl.length * maxTableWidth tl ≤ tl.length * max hd.entries.length (maxTableWidth tl) :=
      Nat.mul_le_mul_left tl.length (Nat.le_max_right _ _)
    rw [Nat.succ_mul]; omega

theorem sumGateMisses_le_length_mul_max (xs : List GateCache) :
    sumGateMisses xs ≤ xs.length * maxGateMisses xs := by
  induction xs with
  | nil => simp [sumGateMisses, maxGateMisses]
  | cons hd tl ih =>
    simp only [sumGateMisses, maxGateMisses, List.length_cons]
    have h1 : hd.misses ≤ max hd.misses (maxGateMisses tl) := Nat.le_max_left _ _
    have h2 : tl.length * maxGateMisses tl ≤ tl.length * max hd.misses (maxGateMisses tl) :=
      Nat.mul_le_mul_left tl.length (Nat.le_max_right _ _)
    rw [Nat.succ_mul]; omega

theorem sumGateMisses_eq_entries_add_merges (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).misses =
      (xs.getD g emptyGateCache).entries.length + (xs.getD g emptyGateCache).merges) :
    sumGateMisses xs = sumGateEntries xs + sumGateMerges xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).misses =
        (tl.getD g emptyGateCache).entries.length + (tl.getD g emptyGateCache).merges := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    have hr := ih htl
    simp only [sumGateMisses, sumGateEntries, sumGateMerges]; omega

theorem maxGateMisses_eq_maxTableWidth_of_zero_merges (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).misses = (xs.getD g emptyGateCache).entries.length) :
    maxGateMisses xs = maxTableWidth xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).misses = (tl.getD g emptyGateCache).entries.length := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    simp only [maxGateMisses, maxTableWidth, h0, ih htl]

theorem maxGateMerges_eq_zero_of_all_zero (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).merges = 0) :
    maxGateMerges xs = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).merges = 0 := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    simp only [maxGateMerges, h0, ih htl]; rfl

theorem maxTableWidth_le_maxGateMisses (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).misses =
      (xs.getD g emptyGateCache).entries.length + (xs.getD g emptyGateCache).merges) :
    maxTableWidth xs ≤ maxGateMisses xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).misses =
        (tl.getD g emptyGateCache).entries.length + (tl.getD g emptyGateCache).merges := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    have hr := ih htl
    simp only [maxTableWidth, maxGateMisses]
    exact Nat.max_le.mpr ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _),
                          Nat.le_trans hr (Nat.le_max_right _ _)⟩

theorem maxGateMerges_le_maxGateMisses (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).misses =
      (xs.getD g emptyGateCache).entries.length + (xs.getD g emptyGateCache).merges) :
    maxGateMerges xs ≤ maxGateMisses xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).misses =
        (tl.getD g emptyGateCache).entries.length + (tl.getD g emptyGateCache).merges := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    have hr := ih htl
    simp only [maxGateMerges, maxGateMisses]
    exact Nat.max_le.mpr ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _),
                          Nat.le_trans hr (Nat.le_max_right _ _)⟩

theorem maxGateMisses_le_maxTableWidth_add_maxGateMerges (xs : List GateCache)
    (h : ∀ g < xs.length, (xs.getD g emptyGateCache).misses =
      (xs.getD g emptyGateCache).entries.length + (xs.getD g emptyGateCache).merges) :
    maxGateMisses xs ≤ maxTableWidth xs + maxGateMerges xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have htl : ∀ g < tl.length, (tl.getD g emptyGateCache).misses =
        (tl.getD g emptyGateCache).entries.length + (tl.getD g emptyGateCache).merges := by
      intro g hg; simpa [List.getD] using h (g + 1) (by simp; omega)
    have hr := ih htl
    simp only [maxGateMisses, maxTableWidth, maxGateMerges]
    apply Nat.max_le.mpr
    constructor
    · have ha : hd.entries.length ≤ max hd.entries.length (maxTableWidth tl) := Nat.le_max_left _ _
      have hb : hd.merges ≤ max hd.merges (maxGateMerges tl) := Nat.le_max_left _ _
      omega
    · have ha : maxTableWidth tl ≤ max hd.entries.length (maxTableWidth tl) := Nat.le_max_right _ _
      have hb : maxGateMerges tl ≤ max hd.merges (maxGateMerges tl) := Nat.le_max_right _ _
      omega

/-! ### Part 2.2: Executable Online Synthesizer (`evalOnlineGate` & `runOnlineQueries`) -/

def bumpQueryCounters (st : OnlineState) (isTop : Bool) : OnlineState :=
  { st with
    topQueries := if isTop then st.topQueries + 1 else st.topQueries
    recQueries := if isTop then st.recQueries else st.recQueries + 1
    totalCalls := st.totalCalls + 1 }

def evalOnlineGateFuel : Nat → OnlineState → Nat → BitPoint → Bool → OnlineState × BitPiece × BitPoint
  | 0, st, _, x, isTop =>
    (bumpQueryCounters st isTop, .ray 0 0, x)
  | f + 1, st, g, x, isTop =>
    let stC := bumpQueryCounters st isTop
    let gc := stC.caches.getD g emptyGateCache
    match lookupTable gc.entries x with
    | some (pcHit, yHit) =>
      ({ stC with totalHits := stC.totalHits + 1 }, pcHit, yHit)
    | none =>
      let (stE, pcNew) : OnlineState × BitPiece :=
        match stC.dag.getD g .id with
        | .id => (stC, .ray 0 0)
        | .genx => (stC, evalLeafGenx x)
        | .genX => (stC, evalLeafGenX x)
        | .subdivId k => (stC, evalLeafSubdivId k x)
        | .lift u =>
          if x.slot == 0 then
            (stC, .cell 0 [] 0 [])
          else
            let (stU, pcU, _) := evalOnlineGateFuel f stC u ⟨x.slot - 1, x.frac⟩ false
            (stU, liftBitPiece pcU)
        | .cat u v =>
          let (stU, pcU, yU) := evalOnlineGateFuel f stC u x false
          let (stV, pcV, _) := evalOnlineGateFuel f stU v yU false
          (stV, compBitPiece pcU pcV x)
      let yNew := (applyBitPiece pcNew x).getD x
      let gcE := stE.caches.getD g emptyGateCache
      let (newEntries, dMerges) := insertGateTable stE.useCoalesce gcE.entries pcNew
      let gcNew : GateCache := ⟨newEntries, gcE.misses + 1, gcE.merges + dMerges⟩
      let stOut : OnlineState :=
        { stE with
          caches := stE.caches.set g gcNew
          totalMisses := stE.totalMisses + 1
          totalMerges := stE.totalMerges + dMerges }
      (stOut, pcNew, yNew)

def evalOnlineGate (st : OnlineState) (g : Nat) (x : BitPoint) (isTop : Bool := true) :
    OnlineState × BitPiece × BitPoint :=
  evalOnlineGateFuel (g + 1) st g x isTop

def runOnlineQueries : OnlineState → List (Nat × BitPoint) → OnlineState × List BitPoint
  | st, [] => (st, [])
  | st, (g, x) :: rest =>
    let (st1, _, y) := evalOnlineGate st g x true
    let (st2, ys) := runOnlineQueries st1 rest
    (st2, y :: ys)

theorem runOnlineQueries_append (st : OnlineState) (q1 q2 : List (Nat × BitPoint)) :
    (runOnlineQueries st (q1 ++ q2)).1 = (runOnlineQueries (runOnlineQueries st q1).1 q2).1 := by
  induction q1 generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, x⟩
    simp only [List.cons_append, runOnlineQueries]
    exact ih (evalOnlineGate st g x true).1

/-- Step-level inductive invariant maintained at EVERY state of `evalOnlineGateFuel`. -/
structure OnlineInv (st : OnlineState) : Prop where
  dagWF        : OnlineDAGWF st.dag
  cachesLen    : st.caches.length = st.dag.length
  perGateDecomp : ∀ g < st.caches.length,
    (st.caches.getD g emptyGateCache).misses =
      (st.caches.getD g emptyGateCache).entries.length + (st.caches.getD g emptyGateCache).merges
  offZeroMerges : st.useCoalesce = false →
    ∀ g < st.caches.length, (st.caches.getD g emptyGateCache).merges = 0
  sumMissesEq  : st.totalMisses = sumGateMisses st.caches
  sumMergesEq  : st.totalMerges = sumGateMerges st.caches
  callsSplit   : st.totalCalls = st.topQueries + st.recQueries
  callsHitMiss : st.totalCalls = st.totalHits + st.totalMisses
  tableSound   : ∀ g < st.caches.length,
    TableSound (evalDAGSem st.dag g) (st.caches.getD g emptyGateCache).entries

theorem emptyOnlineState_inv (dag : OnlineDAG) (useCoalesce : Bool) (hwf : OnlineDAGWF dag) :
    OnlineInv (emptyOnlineState dag useCoalesce) := by
  refine ⟨hwf, by simp [emptyOnlineState], ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro g hg
    simp only [emptyOnlineState, List.length_replicate] at hg ⊢
    rw [list_getD_eq_getElem _ _ (by simp [hg]), List.getElem_replicate]; rfl
  · intro _ g hg
    simp only [emptyOnlineState, List.length_replicate] at hg ⊢
    rw [list_getD_eq_getElem _ _ (by simp [hg]), List.getElem_replicate]; rfl
  · simp [emptyOnlineState, sumGateMisses_replicate_empty]
  · simp [emptyOnlineState, sumGateMerges_replicate_empty]
  · intro g hg p hp
    simp only [emptyOnlineState, List.length_replicate] at hg hp
    rw [list_getD_eq_getElem _ _ (by simp [hg]), List.getElem_replicate] at hp
    cases hp

/-- Shifting `totalHits` by a constant `dh` commutes strictly with `evalOnlineGateFuel`. -/
theorem evalOnlineGateFuel_shift_hits :
    ∀ (m : Nat) (s : OnlineState) (g0 : Nat) (x0 : BitPoint) (it0 : Bool) (dh : Nat),
      let r1 := evalOnlineGateFuel m { s with totalHits := s.totalHits + dh } g0 x0 it0
      let r0 := evalOnlineGateFuel m s g0 x0 it0
      r1.1 = { r0.1 with totalHits := r0.1.totalHits + dh } ∧ r1.2 = r0.2
  | 0, s, _, x0, it0, dh => by
    dsimp only [evalOnlineGateFuel, bumpQueryCounters]; exact ⟨rfl, rfl⟩
  | k + 1, s, g0, x0, it0, dh => by
    dsimp only [evalOnlineGateFuel]
    have hbc : bumpQueryCounters { s with totalHits := s.totalHits + dh } it0 =
               { bumpQueryCounters s it0 with totalHits := (bumpQueryCounters s it0).totalHits + dh } := rfl
    rw [hbc]
    generalize bumpQueryCounters s it0 = sc
    cases hlk : lookupTable (sc.caches.getD g0 emptyGateCache).entries x0 with
    | some pr =>
      dsimp only
      refine ⟨?_, rfl⟩
      congr 1; omega
    | none =>
      dsimp only
      cases hg0 : sc.dag.getD g0 .id with
      | id | genx | genX | subdivId _ =>
        dsimp only; exact ⟨rfl, rfl⟩
      | lift u =>
        dsimp only
        by_cases hx0 : (x0.slot == 0) = true
        · rw [if_pos hx0, if_pos hx0]; dsimp only; exact ⟨rfl, rfl⟩
        · rw [if_neg hx0, if_neg hx0]; dsimp only
          have hu := evalOnlineGateFuel_shift_hits k sc u ⟨x0.slot - 1, x0.frac⟩ false dh
          rcases c0 : evalOnlineGateFuel k sc u ⟨x0.slot - 1, x0.frac⟩ false with ⟨sU, pU, yU⟩
          rcases c1 : evalOnlineGateFuel k { sc with totalHits := sc.totalHits + dh } u ⟨x0.slot - 1, x0.frac⟩ false with ⟨sU1, pU1, yU1⟩
          rw [c0, c1] at hu; dsimp only at hu ⊢
          rcases hu with ⟨hsU, hpU⟩; cases hpU; rw [hsU]; exact ⟨rfl, rfl⟩
      | cat u v =>
        dsimp only
        have hu := evalOnlineGateFuel_shift_hits k sc u x0 false dh
        rcases cu0 : evalOnlineGateFuel k sc u x0 false with ⟨sU, pU, yU⟩
        rcases cu1 : evalOnlineGateFuel k { sc with totalHits := sc.totalHits + dh } u x0 false with ⟨sU1, pU1, yU1⟩
        rw [cu0, cu1] at hu; dsimp only at hu ⊢
        rcases hu with ⟨hsU, hpU⟩; cases hpU
        have hv := evalOnlineGateFuel_shift_hits k sU v yU false dh
        rw [hsU]
        rcases cv0 : evalOnlineGateFuel k sU v yU false with ⟨sV, pV, yV⟩
        rcases cv1 : evalOnlineGateFuel k { sU with totalHits := sU.totalHits + dh } v yU false with ⟨sV1, pV1, yV1⟩
        rw [cv0, cv1] at hv; dsimp only at hv ⊢
        rcases hv with ⟨hsV, hpV⟩; cases hpV
        rw [hsV]; exact ⟨rfl, rfl⟩

/-- Main structural-induction soundness, exact per-gate `M_g = |T_g| + J_g` conservation,
    `useCoalesce = false → J_g = 0`, and call-tree amortization theorem for `evalOnlineGateFuel`. -/
theorem evalOnlineGateFuel_spec (fuel : Nat) :
    ∀ (st : OnlineState) (g : Nat) (x : BitPoint) (isTop : Bool),
      OnlineInv st → g < st.dag.length → g < fuel →
      let res := evalOnlineGateFuel fuel st g x isTop
      OnlineInv res.1 ∧
      res.1.dag = st.dag ∧
      res.1.useCoalesce = st.useCoalesce ∧
      res.1.topQueries = (if isTop then st.topQueries + 1 else st.topQueries) ∧
      res.2.1.Sound (evalDAGSem st.dag g) ∧
      res.2.1.Covers x ∧
      applyBitPiece res.2.1 x = some res.2.2 ∧
      Dyad.Eqv (evalBitPoint res.2.2) ((evalDAGSem st.dag g).fwd (evalBitPoint x)) ∧
      st.recQueries ≤ res.1.recQueries ∧
      st.totalMisses ≤ res.1.totalMisses ∧
      res.1.recQueries - st.recQueries ≤
        (if isTop then 0 else 1) + 2 * (res.1.totalMisses - st.totalMisses) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; exact False.elim (by omega)
  | succ f ih =>
    intro st g x isTop hinv hg hgf
    dsimp only [evalOnlineGateFuel]
    have hglt : g < st.caches.length := by rw [hinv.cachesLen]; exact hg
    generalize hstC_def : bumpQueryCounters st isTop = stC
    have hstC_dag : stC.dag = st.dag := by rw [← hstC_def]; rfl
    have hstC_coal : stC.useCoalesce = st.useCoalesce := by rw [← hstC_def]; rfl
    have hstC_caches : stC.caches = st.caches := by rw [← hstC_def]; rfl
    have hstC_top : stC.topQueries = (if isTop then st.topQueries + 1 else st.topQueries) := by
      rw [← hstC_def]; rfl
    have hstC_rec : stC.recQueries = (if isTop then st.recQueries else st.recQueries + 1) := by
      rw [← hstC_def]; rfl
    have hstC_calls_inc : stC.totalCalls = st.totalCalls + 1 := by rw [← hstC_def]; rfl
    have hstC_hits : stC.totalHits = st.totalHits := by rw [← hstC_def]; rfl
    have hstC_misses : stC.totalMisses = st.totalMisses := by rw [← hstC_def]; rfl
    have hstC_merges : stC.totalMerges = st.totalMerges := by rw [← hstC_def]; rfl
    have hgc_sound : TableSound (evalDAGSem st.dag g) (stC.caches.getD g emptyGateCache).entries := by
      rw [hstC_caches]; exact hinv.tableSound g hglt
    rcases lookupTable_spec (evalDAGSem st.dag g) (stC.caches.getD g emptyGateCache).entries x hgc_sound with
      ⟨hlSome, _⟩
    cases hlu : lookupTable (stC.caches.getD g emptyGateCache).entries x with
    | some pair =>
      rcases pair with ⟨pcHit, yHit⟩
      rcases hlSome pcHit yHit hlu with ⟨_, hps, hpcov, happ, hyev⟩
      dsimp only
      have hinvHit : OnlineInv { stC with totalHits := stC.totalHits + 1 } := by
        refine ⟨by rw [hstC_dag]; exact hinv.dagWF,
                by rw [hstC_caches, hstC_dag]; exact hinv.cachesLen,
                by rw [hstC_caches]; exact hinv.perGateDecomp,
                by rw [hstC_coal, hstC_caches]; exact hinv.offZeroMerges,
                by rw [hstC_misses, hstC_caches]; exact hinv.sumMissesEq,
                by rw [hstC_merges, hstC_caches]; exact hinv.sumMergesEq,
                ?_, ?_,
                by intro i hi; rw [hstC_dag, hstC_caches]; exact hinv.tableSound i (by rw [← hstC_caches]; exact hi)⟩
        · dsimp only; have := hinv.callsSplit; rw [hstC_calls_inc, hstC_top, hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · dsimp only; have := hinv.callsHitMiss; rw [hstC_calls_inc, hstC_hits, hstC_misses]; omega
      refine ⟨hinvHit, hstC_dag, hstC_coal, hstC_top, hps, hpcov, happ, hyev, ?_, by rw [hstC_misses]; exact Nat.le_refl _, ?_⟩
      · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | none =>
      dsimp only
      have hstC_calls : stC.totalCalls = stC.topQueries + stC.recQueries := by
        have := hinv.callsSplit; rw [hstC_calls_inc, hstC_top, hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hstC_hm : stC.totalCalls = stC.totalHits + stC.totalMisses + 1 := by
        have := hinv.callsHitMiss; rw [hstC_calls_inc, hstC_hits, hstC_misses]; omega
      have hinvC_pad : OnlineInv { stC with totalHits := stC.totalHits + 1 } :=
        ⟨by rw [hstC_dag]; exact hinv.dagWF,
         by rw [hstC_caches, hstC_dag]; exact hinv.cachesLen,
         by rw [hstC_caches]; exact hinv.perGateDecomp,
         by rw [hstC_coal, hstC_caches]; exact hinv.offZeroMerges,
         by rw [hstC_misses, hstC_caches]; exact hinv.sumMissesEq,
         by rw [hstC_merges, hstC_caches]; exact hinv.sumMergesEq,
         hstC_calls, by dsimp only; omega,
         by intro i hi; rw [hstC_dag, hstC_caches]; exact hinv.tableSound i (by rw [← hstC_caches]; exact hi)⟩
      -- Helper to close after `(stE, pcNew)` is produced
      have hFinish : ∀ (stE : OnlineState) (pcNew : BitPiece),
          OnlineInv { stE with totalHits := stE.totalHits + 1 } →
          stE.dag = st.dag →
          stE.useCoalesce = st.useCoalesce →
          stE.topQueries = (if isTop then st.topQueries + 1 else st.topQueries) →
          pcNew.Sound (evalDAGSem st.dag g) →
          pcNew.Covers x →
          st.recQueries ≤ stE.recQueries →
          st.totalMisses ≤ stE.totalMisses →
          stE.recQueries - st.recQueries ≤ (if isTop then 0 else 1) + 2 + 2 * (stE.totalMisses - st.totalMisses) →
          let yNew := (applyBitPiece pcNew x).getD x
          let gcE := stE.caches.getD g emptyGateCache
          let (newEntries, dMerges) := insertGateTable stE.useCoalesce gcE.entries pcNew
          let gcNew : GateCache := ⟨newEntries, gcE.misses + 1, gcE.merges + dMerges⟩
          let stOut : OnlineState :=
            { stE with
              caches := stE.caches.set g gcNew
              totalMisses := stE.totalMisses + 1
              totalMerges := stE.totalMerges + dMerges }
          OnlineInv stOut ∧
          stOut.dag = st.dag ∧
          stOut.useCoalesce = st.useCoalesce ∧
          stOut.topQueries = (if isTop then st.topQueries + 1 else st.topQueries) ∧
          pcNew.Sound (evalDAGSem st.dag g) ∧
          pcNew.Covers x ∧
          applyBitPiece pcNew x = some yNew ∧
          Dyad.Eqv (evalBitPoint yNew) ((evalDAGSem st.dag g).fwd (evalBitPoint x)) ∧
          st.recQueries ≤ stOut.recQueries ∧
          st.totalMisses ≤ stOut.totalMisses ∧
          stOut.recQueries - st.recQueries ≤
            (if isTop then 0 else 1) + 2 * (stOut.totalMisses - st.totalMisses) := by
        intro stE pcNew hinvE hdagE hcoalE htopE hpcS hpcC hrecLe hmissLe hrecBd
        dsimp only
        have hgltE : g < stE.caches.length := by rw [hinvE.cachesLen, hdagE]; exact hg
        have hins := insertGateTable_spec stE.useCoalesce (stE.caches.getD g emptyGateCache).entries pcNew
        rcases cins : insertGateTable stE.useCoalesce (stE.caches.getD g emptyGateCache).entries pcNew with ⟨newEntries, dMerges⟩
        rw [cins] at hins; dsimp only at hins ⊢
        rcases hins with ⟨hconsI, _, _, hoffI, hsoundI, _, _, _⟩
        have hinvOut : OnlineInv
            { stE with
              caches := stE.caches.set g ⟨newEntries, (stE.caches.getD g emptyGateCache).misses + 1,
                (stE.caches.getD g emptyGateCache).merges + dMerges⟩
              totalMisses := stE.totalMisses + 1
              totalMerges := stE.totalMerges + dMerges } := by
          refine ⟨hinvE.dagWF, by simp [hinvE.cachesLen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi; simp only [List.length_set] at hi
            by_cases hig : i = g
            · subst hig; rw [list_getD_set_self _ _ _ _ hgltE]
              have h0 := hinvE.perGateDecomp i hgltE; dsimp only at h0 ⊢; omega
            · rw [list_getD_set_ne _ _ _ _ _ hig]; exact hinvE.perGateDecomp i hi
          · intro hcf i hi; simp only [List.length_set] at hi
            by_cases hig : i = g
            · subst hig; rw [list_getD_set_self _ _ _ _ hgltE]
              have h0 := hinvE.offZeroMerges hcf i hgltE
              have hdm := (hoffI hcf).1
              dsimp only at h0 ⊢; omega
            · rw [list_getD_set_ne _ _ _ _ _ hig]; exact hinvE.offZeroMerges hcf i hi
          · have hsm := sumGateMisses_set stE.caches g
              ⟨newEntries, (stE.caches.getD g emptyGateCache).misses + 1,
                (stE.caches.getD g emptyGateCache).merges + dMerges⟩ hgltE
            have he := hinvE.sumMissesEq; dsimp only at hsm he ⊢; omega
          · have hsm := sumGateMerges_set stE.caches g
              ⟨newEntries, (stE.caches.getD g emptyGateCache).misses + 1,
                (stE.caches.getD g emptyGateCache).merges + dMerges⟩ hgltE
            have he := hinvE.sumMergesEq; dsimp only at hsm he ⊢; omega
          · exact hinvE.callsSplit
          · have hhm := hinvE.callsHitMiss; dsimp only at hhm ⊢; omega
          · intro i hi; simp only [List.length_set] at hi
            by_cases hig : i = g
            · subst hig; rw [list_getD_set_self _ _ _ _ hgltE]
              have ht0 := hinvE.tableSound i hgltE
              have hpcSE : pcNew.Sound (evalDAGSem stE.dag i) := by rw [hdagE]; exact hpcS
              exact hsoundI (evalDAGSem stE.dag i) ht0 hpcSE
            · rw [list_getD_set_ne _ _ _ _ _ hig]; exact hinvE.tableSound i hi
        have happ : applyBitPiece pcNew x = some ((applyBitPiece pcNew x).getD x) :=
          applyBitPiece_getD_eq_some hpcC
        have hyev := (applyBitPiece_sound pcNew (evalDAGSem st.dag g) x _ hpcS happ).2
        refine ⟨hinvOut, hdagE, hcoalE, htopE, hpcS, hpcC, happ, hyev, hrecLe, by omega, by omega⟩
      have hwg := hinv.dagWF g hg
      cases hget : stC.dag.getD g .id with
      | id =>
        dsimp only
        have hget0 : st.dag.getD g .id = .id := by rw [← hstC_dag]; exact hget
        have hsem : evalDAGSem st.dag g = DyadHomeo.id := by unfold evalDAGSem evalDAGSemFuel; rw [hget0]
        apply hFinish stC (.ray 0 0) hinvC_pad hstC_dag hstC_coal hstC_top
        · rw [hsem]; intro s _ _
          refine ⟨by omega, ?_⟩
          have htn : ((s : Int) + 0).toNat = s := by omega
          rw [htn]; exact Dyad.eqv_refl _
        · unfold BitPiece.Covers BitPiece.coversBool; dsimp only; rw [decide_eq_true (Nat.zero_le _), decide_eq_true (by omega : 0 ≤ (x.slot : Int) + 0)]; rfl
        · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [hstC_misses]; exact Nat.le_refl _
        · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | genx =>
        dsimp only
        have hget0 : st.dag.getD g .id = .genx := by rw [← hstC_dag]; exact hget
        have hsem : evalDAGSem st.dag g = DyadHomeo.genx := by unfold evalDAGSem evalDAGSemFuel; rw [hget0]
        have hlf := evalLeafGenx_spec x
        apply hFinish stC (evalLeafGenx x) hinvC_pad hstC_dag hstC_coal hstC_top (by rw [hsem]; exact hlf.1) hlf.2
        · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [hstC_misses]; exact Nat.le_refl _
        · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | genX =>
        dsimp only
        have hget0 : st.dag.getD g .id = .genX := by rw [← hstC_dag]; exact hget
        have hsem : evalDAGSem st.dag g = DyadHomeo.genX := by unfold evalDAGSem evalDAGSemFuel; rw [hget0]
        have hlf := evalLeafGenX_spec x
        apply hFinish stC (evalLeafGenX x) hinvC_pad hstC_dag hstC_coal hstC_top (by rw [hsem]; exact hlf.1) hlf.2
        · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [hstC_misses]; exact Nat.le_refl _
        · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | subdivId k =>
        dsimp only
        have hget0 : st.dag.getD g .id = .subdivId k := by rw [← hstC_dag]; exact hget
        have hsem : evalDAGSem st.dag g = DyadHomeo.id := by unfold evalDAGSem evalDAGSemFuel; rw [hget0]
        have hlf := evalLeafSubdivId_spec k x
        apply hFinish stC (evalLeafSubdivId k x) hinvC_pad hstC_dag hstC_coal hstC_top (by rw [hsem]; exact hlf.1) hlf.2
        · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [hstC_misses]; exact Nat.le_refl _
        · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | lift u =>
        have hget0 : st.dag.getD g .id = .lift u := by rw [← hstC_dag]; exact hget
        rw [hget0] at hwg
        dsimp only
        by_cases hx0 : (x.slot == 0) = true
        · rw [if_pos hx0]; dsimp only
          have hxs : x.slot = 0 := beq_iff_eq.mp hx0
          have hS : (BitPiece.cell 0 [] 0 []).Sound (evalDAGSem st.dag g) := by
            apply piece_sound_congr (fun z => Dyad.eqv_symm (evalDAGSem_lift st.dag hinv.dagWF hg hget0 z))
            intro tail; exact DyadHomeo.lift_slot0 _ tail
          have hC : (BitPiece.cell 0 [] 0 []).Covers x := by
            unfold BitPiece.Covers BitPiece.coversBool; dsimp only; rw [hxs]; rfl
          apply hFinish stC (.cell 0 [] 0 []) hinvC_pad hstC_dag hstC_coal hstC_top hS hC
          · rw [hstC_rec]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          · rw [hstC_misses]; exact Nat.le_refl _
          · rw [hstC_rec, hstC_misses]; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [if_neg hx0]; dsimp only
          have hxne : x.slot ≠ 0 := fun h => hx0 (beq_iff_eq.mpr h)
          have hu_spec := ih { stC with totalHits := stC.totalHits + 1 } u ⟨x.slot - 1, x.frac⟩ false
            hinvC_pad (by dsimp only; rw [hstC_dag]; exact Nat.lt_trans hwg hg) (by omega)
          have hsh := evalOnlineGateFuel_shift_hits f stC u ⟨x.slot - 1, x.frac⟩ false 1
          rcases cu : evalOnlineGateFuel f stC u ⟨x.slot - 1, x.frac⟩ false with ⟨stU, pcU, yU⟩
          rw [cu] at hsh; dsimp only at hsh ⊢
          rcases c1 : evalOnlineGateFuel f { stC with totalHits := stC.totalHits + 1 } u ⟨x.slot - 1, x.frac⟩ false with ⟨stU1, pcU1, yU1⟩
          rw [c1] at hsh hu_spec; dsimp only at hsh hu_spec
          rcases hsh with ⟨hsU, hpU⟩; cases hpU; rw [hsU] at hu_spec
          rcases hu_spec with ⟨hinvU, hdagU, hcoalU, htopU, hpcUS, hpcUC, _, _, hrecU, hmissU, hrecBdU⟩
          dsimp only at hdagU hcoalU htopU hpcUS hrecU hmissU hrecBdU
          rw [hstC_dag] at hdagU hpcUS
          have hS : (liftBitPiece pcU).Sound (evalDAGSem st.dag g) :=
            piece_sound_congr (fun z => Dyad.eqv_symm (evalDAGSem_lift st.dag hinv.dagWF hg hget0 z))
              (liftBitPiece_sound hpcUS)
          have hC : (liftBitPiece pcU).Covers x := by
            have hx_eq : x = ⟨(x.slot - 1) + 1, x.frac⟩ := by
              cases x with | mk s fr => dsimp only at hxne ⊢; congr 1; omega
            rw [hx_eq]; exact liftBitPiece_covers hpcUC
          apply hFinish stU (liftBitPiece pcU) hinvU hdagU (hcoalU.trans hstC_coal) (htopU.trans hstC_top) hS hC
          · rw [hstC_rec] at hrecU; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrecU <;> omega
          · rw [hstC_misses] at hmissU; exact hmissU
          · rw [hstC_rec] at hrecBdU hrecU; rw [hstC_misses] at hrecBdU hmissU
            cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrecBdU hrecU ⊢ <;> omega
      | cat u v =>
        have hget0 : st.dag.getD g .id = .cat u v := by rw [← hstC_dag]; exact hget
        rw [hget0] at hwg
        dsimp only
        have hu_spec := ih { stC with totalHits := stC.totalHits + 1 } u x false
          hinvC_pad (by dsimp only; rw [hstC_dag]; exact Nat.lt_trans hwg.1 hg) (by omega)
        have hshU := evalOnlineGateFuel_shift_hits f stC u x false 1
        rcases cu : evalOnlineGateFuel f stC u x false with ⟨stU, pcU, yU⟩
        rw [cu] at hshU; dsimp only at hshU ⊢
        rcases cu1 : evalOnlineGateFuel f { stC with totalHits := stC.totalHits + 1 } u x false with ⟨stU1, pcU1, yU1⟩
        rw [cu1] at hshU hu_spec; dsimp only at hshU hu_spec
        rcases hshU with ⟨hsU, hpU⟩; cases hpU; rw [hsU] at hu_spec
        rcases hu_spec with ⟨hinvU, hdagU, hcoalU, htopU, hpcUS, _, happU, _, hrecU, hmissU, hrecBdU⟩
        dsimp only at hdagU hcoalU htopU hpcUS hrecU hmissU hrecBdU
        have hdagU0 : stU.dag = st.dag := hdagU.trans hstC_dag
        rw [hstC_dag] at hpcUS
        have hv_spec := ih { stU with totalHits := stU.totalHits + 1 } v yU false
          hinvU (by dsimp only; rw [hdagU0]; exact Nat.lt_trans hwg.2 hg) (by omega)
        have hshV := evalOnlineGateFuel_shift_hits f stU v yU false 1
        rcases cv : evalOnlineGateFuel f stU v yU false with ⟨stV, pcV, yV⟩
        rw [cv] at hshV; dsimp only at hshV ⊢
        rcases cv1 : evalOnlineGateFuel f { stU with totalHits := stU.totalHits + 1 } v yU false with ⟨stV1, pcV1, yV1⟩
        rw [cv1] at hshV hv_spec; dsimp only at hshV hv_spec
        rcases hshV with ⟨hsV, hpV⟩; cases hpV; rw [hsV] at hv_spec
        rcases hv_spec with ⟨hinvV, hdagV, hcoalV, htopV, hpcVS, _, happV, _, hrecV, hmissV, hrecBdV⟩
        dsimp only at hdagV hcoalV htopV hpcVS hrecV hmissV hrecBdV
        have hpcVS' : pcV.Sound (evalDAGSem st.dag v) := by rw [← hdagU0]; exact hpcVS
        have hcmp := compBitPiece_spec pcU pcV (evalDAGSem st.dag u) (evalDAGSem st.dag v) x yU yV hpcUS hpcVS' happU happV
        have hS : (compBitPiece pcU pcV x).Sound (evalDAGSem st.dag g) :=
          piece_sound_congr (fun z => Dyad.eqv_symm (evalDAGSem_cat st.dag hinv.dagWF hg hget0 z)) hcmp.1
        apply hFinish stV (compBitPiece pcU pcV x) hinvV (hdagV.trans hdagU0)
          ((hcoalV.trans hcoalU).trans hstC_coal) ((htopV.trans htopU).trans hstC_top) hS hcmp.2
        · rw [hstC_rec] at hrecU; cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrecU <;> omega
        · rw [hstC_misses] at hmissU; omega
        · rw [hstC_rec] at hrecBdU hrecU; rw [hstC_misses] at hrecBdU hmissU
          cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrecBdU hrecBdV hrecU hrecV ⊢ <;> omega

theorem runOnlineQueries_spec (dag : OnlineDAG) (useCoalesce : Bool)
    (hwf : OnlineDAGWF dag) (qs : List (Nat × BitPoint))
    (hqs : ∀ q ∈ qs, q.1 < dag.length) :
    let res := runOnlineQueries (emptyOnlineState dag useCoalesce) qs
    OnlineInv res.1 ∧
    res.1.dag = dag ∧
    res.1.useCoalesce = useCoalesce ∧
    res.1.topQueries = qs.length ∧
    res.1.recQueries ≤ 2 * res.1.totalMisses ∧
    res.1.totalCalls ≤ qs.length + 2 * res.1.totalMisses ∧
    res.2.length = qs.length := by
  have hgen : ∀ (st : OnlineState) (qs' : List (Nat × BitPoint)),
      OnlineInv st → st.dag = dag → st.useCoalesce = useCoalesce →
      st.recQueries ≤ 2 * st.totalMisses →
      (∀ q ∈ qs', q.1 < dag.length) →
      let res := runOnlineQueries st qs'
      OnlineInv res.1 ∧
      res.1.dag = dag ∧
      res.1.useCoalesce = useCoalesce ∧
      res.1.topQueries = st.topQueries + qs'.length ∧
      res.1.recQueries ≤ 2 * res.1.totalMisses ∧
      res.2.length = qs'.length := by
    intro st qs'
    induction qs' generalizing st with
    | nil =>
      intro hinv hdag hcoal hrec _
      dsimp only [runOnlineQueries]
      exact ⟨hinv, hdag, hcoal, by simp, hrec, rfl⟩
    | cons hd tl ih =>
      intro hinv hdag hcoal hrec hmem
      rcases hd with ⟨g, x⟩
      have hg : g < st.dag.length := by rw [hdag]; exact hmem (g, x) (List.Mem.head tl)
      have hev := evalOnlineGateFuel_spec (g + 1) st g x true hinv hg (Nat.lt_succ_self g)
      dsimp only [runOnlineQueries, evalOnlineGate]
      rcases c1 : evalOnlineGateFuel (g + 1) st g x true with ⟨st1, pc1, y1⟩
      rw [c1] at hev; dsimp only at hev ⊢
      rcases hev with ⟨hinv1, hdag1, hcoal1, htop1, _, _, _, _, hrecLe1, hmissLe1, hrecBd1⟩
      simp only [↓reduceIte] at htop1 hrecBd1
      have hrec1 : st1.recQueries ≤ 2 * st1.totalMisses := by omega
      have htl := ih st1 hinv1 (hdag1.trans hdag) (hcoal1.trans hcoal) hrec1
        (fun q hq => hmem q (List.Mem.tail _ hq))
      rcases c2 : runOnlineQueries st1 tl with ⟨st2, ys⟩
      rw [c2] at htl; dsimp only at htl ⊢
      refine ⟨htl.1, htl.2.1, htl.2.2.1, ?_, htl.2.2.2.2.1, by simp [htl.2.2.2.2.2]⟩
      have ht2 := htl.2.2.2.1; simp only [List.length_cons]; omega
  have h0 := hgen (emptyOnlineState dag useCoalesce) qs
    (emptyOnlineState_inv dag useCoalesce hwf) rfl rfl (Nat.le_refl 0) hqs
  dsimp only at h0 ⊢
  rcases h0 with ⟨hinvF, hdagF, hcoalF, htopF, hrecF, hlenF⟩
  have htop0 : (emptyOnlineState dag useCoalesce).topQueries = 0 := rfl
  rw [htop0, Nat.zero_add] at htopF
  have hcs := hinvF.callsSplit
  exact ⟨hinvF, hdagF, hcoalF, htopF, hrecF, by omega, hlenF⟩

-- =============================================================================
-- SECTION 3: THEOREM 1 — Coalescing-OFF Exact `M_g = |T_g^final|` Equality &
--            Direct Plug-In to Sprint `66C` Tri-Linear / Cubic-Polylog / Deg-4
-- =============================================================================

/-- **THEOREM 1 (`theorem_coalesce_off_exact_miss_eq_final_width`)**:
    When `useCoalesce = false`, across ANY well-formed `OnlineDAG` and ANY query trace `qs`:
    1. Per-gate zero merges: `∀ g < dag.length, gateMerges stFinal g = 0` (`J_g = 0` identically);
    2. Per-gate exact equality: `∀ g < dag.length, gateMisses stFinal g = gateWidth stFinal g`
       (`M_g = |T_g^final|` identically);
    3. Global zero merges: `stFinal.totalMerges = 0 ∧ maxGateMerges stFinal.caches = 0`;
    4. Exact width-miss equality: `maxGateMisses stFinal.caches = maxTableWidth stFinal.caches`
       (COMPLETELY ELIMINATING the `J_g` gap of PR #9 §4!);
    5. Exact total-miss & call-tree bounds strictly in terms of `maxTableWidth`:
       `stFinal.totalMisses = sumGateEntries stFinal.caches ≤ dag.length * maxTableWidth stFinal.caches`,
       `stFinal.recQueries ≤ 2 * (dag.length * maxTableWidth stFinal.caches)`, and
       `stFinal.totalCalls ≤ qs.length + 2 * (dag.length * maxTableWidth stFinal.caches)`. -/
theorem theorem_coalesce_off_exact_miss_eq_final_width
    (dag : OnlineDAG) (hwf : OnlineDAGWF dag)
    (qs : List (Nat × BitPoint)) (hqs : ∀ q ∈ qs, q.1 < dag.length) :
    let stFinal := (runOnlineQueries (emptyOnlineState dag false) qs).1
    (∀ g < dag.length, gateMerges stFinal g = 0) ∧
    (∀ g < dag.length, gateMisses stFinal g = gateWidth stFinal g) ∧
    stFinal.totalMerges = 0 ∧
    maxGateMerges stFinal.caches = 0 ∧
    maxGateMisses stFinal.caches = maxTableWidth stFinal.caches ∧
    stFinal.totalMisses = sumGateEntries stFinal.caches ∧
    stFinal.totalMisses ≤ dag.length * maxTableWidth stFinal.caches ∧
    stFinal.recQueries ≤ 2 * (dag.length * maxTableWidth stFinal.caches) ∧
    stFinal.totalCalls ≤ qs.length + 2 * (dag.length * maxTableWidth stFinal.caches) := by
  have hsp := runOnlineQueries_spec dag false hwf qs hqs
  let stFinal := (runOnlineQueries (emptyOnlineState dag false) qs).1
  change OnlineInv stFinal ∧ stFinal.dag = dag ∧ stFinal.useCoalesce = false ∧
    stFinal.topQueries = qs.length ∧ stFinal.recQueries ≤ 2 * stFinal.totalMisses ∧
    stFinal.totalCalls ≤ qs.length + 2 * stFinal.totalMisses ∧ _ at hsp
  rcases hsp with ⟨hinv, hdag, hcoal, htop, hrec, hcalls, _⟩
  have hcl : stFinal.caches.length = dag.length := by rw [hinv.cachesLen, hdag]
  have hJ0 : ∀ g < dag.length, gateMerges stFinal g = 0 := fun g hg =>
    hinv.offZeroMerges hcoal g (by omega)
  have hMEq : ∀ g < dag.length, gateMisses stFinal g = gateWidth stFinal g := fun g hg => by
    have hd := hinv.perGateDecomp g (by omega)
    have hj := hJ0 g hg
    unfold gateMisses gateWidth; unfold gateMerges at hj; omega
  have hMaxJ0 : maxGateMerges stFinal.caches = 0 :=
    maxGateMerges_eq_zero_of_all_zero stFinal.caches (fun g hg => hJ0 g (by omega))
  have hSumJ0 : sumGateMerges stFinal.caches = 0 := by
    have aux : ∀ xs : List GateCache, (∀ g < xs.length, (xs.getD g emptyGateCache).merges = 0) →
        sumGateMerges xs = 0 := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro hz
        have h0 := hz 0 (by simp)
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
        have htl := ih (fun g hg => by simpa [List.getD] using hz (g + 1) (by simp; omega))
        simp [sumGateMerges, h0, htl]
    exact aux stFinal.caches (fun g hg => hJ0 g (by omega))
  have hTotJ0 : stFinal.totalMerges = 0 := by rw [hinv.sumMergesEq, hSumJ0]
  have hMaxEq : maxGateMisses stFinal.caches = maxTableWidth stFinal.caches :=
    maxGateMisses_eq_maxTableWidth_of_zero_merges stFinal.caches (fun g hg => hMEq g (by omega))
  have hTotEq : stFinal.totalMisses = sumGateEntries stFinal.caches := by
    have hs := sumGateMisses_eq_entries_add_merges stFinal.caches hinv.perGateDecomp
    rw [hinv.sumMissesEq, hs, hSumJ0, Nat.add_zero]
  have hLeSW : stFinal.totalMisses ≤ dag.length * maxTableWidth stFinal.caches := by
    rw [hTotEq, ← hcl]; exact sumGateEntries_le_length_mul_max stFinal.caches
  have hRecBd : stFinal.recQueries ≤ 2 * (dag.length * maxTableWidth stFinal.caches) :=
    Nat.le_trans hrec (Nat.mul_le_mul_left 2 hLeSW)
  have hCallsBd : stFinal.totalCalls ≤ qs.length + 2 * (dag.length * maxTableWidth stFinal.caches) :=
    Nat.le_trans hcalls (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLeSW) qs.length)
  exact ⟨hJ0, hMEq, hTotJ0, hMaxJ0, hMaxEq, hTotEq, hLeSW, hRecBd, hCallsBd⟩

/-- Direct plug-in corollary for Sprint `66C`'s tri-linear Conjecture-A and unconditional
    cubic-polylog / Degree-`4` envelopes: because `maxGateMisses = maxTableWidth` when
    `useCoalesce = false`, EVERY monotone RAM envelope `F(maxGateMisses)` collapses
    identically to `F(maxTableWidth)` with ZERO `J_g` gap. -/
theorem theorem_coalesce_off_plug_into_ram_envelopes
    (dag : OnlineDAG) (hwf : OnlineDAGWF dag)
    (qs : List (Nat × BitPoint)) (hqs : ∀ q ∈ qs, q.1 < dag.length)
    (F : Nat → Nat) :
    let stFinal := (runOnlineQueries (emptyOnlineState dag false) qs).1
    F (maxGateMisses stFinal.caches) = F (maxTableWidth stFinal.caches) ∧
    (∀ n u H C : Nat,
      C * (n + u + 1) * (maxGateMisses stFinal.caches + 1) * (H + 1) =
      C * (n + u + 1) * (maxTableWidth stFinal.caches + 1) * (H + 1)) ∧
    (∀ n u C : Nat,
      C * (n + u + maxGateMisses stFinal.caches + 1) ^ 4 =
      C * (n + u + maxTableWidth stFinal.caches + 1) ^ 4) := by
  have h1 := (theorem_coalesce_off_exact_miss_eq_final_width dag hwf qs hqs).2.2.2.2.1
  dsimp only at h1 ⊢
  rw [h1]
  exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

-- =============================================================================
-- SECTION 4: THEOREM 2 — Coalescing-ON `M_g = |T_g^final| + J_g` Decomposition,
--            Monotone Dyadic Merge Ceiling (`J_g ≤ P_g - |T_g^final| < P_g`),
--            Isolated-Gate Equivalence, & General-`k` `|T_g| = 1, J_g = 2^k - 1`
--            Fill-and-Merge Counterexample
-- =============================================================================

/-! ### Part 4A: Exact Per-Gate & Global `M_g = |T_g^final| + J_g` Decomposition (PR #9 §4) -/

theorem theorem_coalesce_on_exact_mg_decomposition
    (dag : OnlineDAG) (hwf : OnlineDAGWF dag) (useCoalesce : Bool)
    (qs : List (Nat × BitPoint)) (hqs : ∀ q ∈ qs, q.1 < dag.length) :
    let stFinal := (runOnlineQueries (emptyOnlineState dag useCoalesce) qs).1
    (∀ g < dag.length, gateMisses stFinal g = gateWidth stFinal g + gateMerges stFinal g) ∧
    (∀ g < dag.length, max (gateWidth stFinal g) (gateMerges stFinal g) ≤ gateMisses stFinal g) ∧
    max (maxTableWidth stFinal.caches) (maxGateMerges stFinal.caches) ≤ maxGateMisses stFinal.caches ∧
    maxGateMisses stFinal.caches ≤ maxTableWidth stFinal.caches + maxGateMerges stFinal.caches ∧
    stFinal.totalMisses = sumGateEntries stFinal.caches + stFinal.totalMerges ∧
    stFinal.totalMisses ≤ dag.length * maxTableWidth stFinal.caches + stFinal.totalMerges ∧
    stFinal.totalMisses ≤ dag.length * (maxTableWidth stFinal.caches + maxGateMerges stFinal.caches) := by
  have hsp := runOnlineQueries_spec dag useCoalesce hwf qs hqs
  let stFinal := (runOnlineQueries (emptyOnlineState dag useCoalesce) qs).1
  change OnlineInv stFinal ∧ stFinal.dag = dag ∧ stFinal.useCoalesce = useCoalesce ∧ _ at hsp
  rcases hsp with ⟨hinv, hdag, _, _, _, _, _⟩
  have hcl : stFinal.caches.length = dag.length := by rw [hinv.cachesLen, hdag]
  have hper : ∀ g < dag.length, gateMisses stFinal g = gateWidth stFinal g + gateMerges stFinal g :=
    fun g hg => hinv.perGateDecomp g (by omega)
  have hmaxPer : ∀ g < dag.length, max (gateWidth stFinal g) (gateMerges stFinal g) ≤ gateMisses stFinal g := by
    intro g hg; have heq := hper g hg; exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hLB : max (maxTableWidth stFinal.caches) (maxGateMerges stFinal.caches) ≤ maxGateMisses stFinal.caches :=
    Nat.max_le.mpr ⟨maxTableWidth_le_maxGateMisses stFinal.caches hinv.perGateDecomp,
                    maxGateMerges_le_maxGateMisses stFinal.caches hinv.perGateDecomp⟩
  have hUB : maxGateMisses stFinal.caches ≤ maxTableWidth stFinal.caches + maxGateMerges stFinal.caches :=
    maxGateMisses_le_maxTableWidth_add_maxGateMerges stFinal.caches hinv.perGateDecomp
  have hSum : stFinal.totalMisses = sumGateEntries stFinal.caches + stFinal.totalMerges := by
    rw [hinv.sumMissesEq, hinv.sumMergesEq]
    exact sumGateMisses_eq_entries_add_merges stFinal.caches hinv.perGateDecomp
  have hLe1 : stFinal.totalMisses ≤ dag.length * maxTableWidth stFinal.caches + stFinal.totalMerges := by
    have he := sumGateEntries_le_length_mul_max stFinal.caches
    rw [hcl] at he; omega
  have hLe2 : stFinal.totalMisses ≤ dag.length * (maxTableWidth stFinal.caches + maxGateMerges stFinal.caches) := by
    have hm := sumGateMisses_le_length_mul_max stFinal.caches
    rw [hcl, ← hinv.sumMissesEq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_left dag.length hUB)
  exact ⟨hper, hmaxPer, hLB, hUB, hSum, hLe1, hLe2⟩

/-! ### Part 4B: Monotone Dyadic Coalescing Merge Ceiling in Terms of Uncoalesced Pool `P_g`
               & Isolated-Gate Domain-Preserving Equivalence -/

/-- Computable `Bool` check whether table `tbl` contains a piece subsuming `u`. -/
def tableSubsumesBool (tbl : List BitPiece) (u : BitPiece) : Bool :=
  tbl.any (fun p => pieceSubsumesBool p u)

/-- Computable count of pieces `u ∈ U` NOT yet subsumed by `tbl`. -/
def uncoveredPoolCount (tbl : List BitPiece) : List BitPiece → Nat
  | [] => 0
  | u :: rest => (if tableSubsumesBool tbl u then 0 else 1) + uncoveredPoolCount tbl rest

theorem tableSubsumesBool_mono_insert (useCoalesce : Bool) (tbl : List BitPiece) (pc u : BitPiece)
    (h : tableSubsumesBool tbl u = true) :
    tableSubsumesBool (insertGateTable useCoalesce tbl pc).1 u = true := by
  unfold tableSubsumesBool at h ⊢
  rcases List.any_eq_true.mp h with ⟨q, hq, hqu⟩
  rcases (insertGateTable_spec useCoalesce tbl pc).2.2.2.2.2.2.2 q hq with ⟨p, hp, hpq⟩
  exact List.any_eq_true.mpr ⟨p, hp, pieceSubsumesBool_trans hpq hqu⟩

theorem tableSubsumesBool_insert_of_subsumes (useCoalesce : Bool) (tbl : List BitPiece) (pc u : BitPiece)
    (h : pieceSubsumesBool pc u = true) :
    tableSubsumesBool (insertGateTable useCoalesce tbl pc).1 u = true := by
  unfold tableSubsumesBool
  rcases (insertGateTable_spec useCoalesce tbl pc).2.2.2.2.2.2.1 with ⟨p, hp, hppc⟩
  exact List.any_eq_true.mpr ⟨p, hp, pieceSubsumesBool_trans hppc h⟩

theorem uncoveredPoolCount_le_length (tbl U : List BitPiece) :
    uncoveredPoolCount tbl U ≤ U.length := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons u rest ih =>
    simp only [uncoveredPoolCount, List.length_cons]
    cases tableSubsumesBool tbl u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem uncoveredPoolCount_insert_le (useCoalesce : Bool) (tbl : List BitPiece) (pc : BitPiece)
    (U : List BitPiece) :
    uncoveredPoolCount (insertGateTable useCoalesce tbl pc).1 U ≤ uncoveredPoolCount tbl U := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons u rest ih =>
    simp only [uncoveredPoolCount]
    cases hu : tableSubsumesBool tbl u with
    | true =>
      rw [tableSubsumesBool_mono_insert useCoalesce tbl pc u hu]; simp only [↓reduceIte]; omega
    | false =>
      cases tableSubsumesBool (insertGateTable useCoalesce tbl pc).1 u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem uncoveredPoolCount_insert_strict_drop (useCoalesce : Bool) (tbl : List BitPiece)
    (pc : BitPiece) (U : List BitPiece) (u0 : BitPiece)
    (hu0 : u0 ∈ U) (huncov : tableSubsumesBool tbl u0 = false)
    (hsub : pieceSubsumesBool pc u0 = true) :
    uncoveredPoolCount (insertGateTable useCoalesce tbl pc).1 U + 1 ≤ uncoveredPoolCount tbl U := by
  induction U with
  | nil => cases hu0
  | cons u rest ih =>
    simp only [uncoveredPoolCount]
    cases hu0 with
    | head =>
      rw [huncov, tableSubsumesBool_insert_of_subsumes useCoalesce tbl pc u0 hsub]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hle := uncoveredPoolCount_insert_le useCoalesce tbl pc rest
      omega
    | tail _ hmem =>
      have hdrop := ih hmem
      cases hu : tableSubsumesBool tbl u with
      | true =>
        rw [tableSubsumesBool_mono_insert useCoalesce tbl pc u hu]; simp only [↓reduceIte]; omega
      | false =>
        cases tableSubsumesBool (insertGateTable useCoalesce tbl pc).1 u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Isolated single-gate online cache execution driven by a fixed piece-oracle `synth : BitPoint → BitPiece`
    (models any leaf gate or isolated gate receiving a point sequence `xs`). -/
def runIsolatedGate (useCoalesce : Bool) (synth : BitPoint → BitPiece) :
    GateCache → List BitPoint → GateCache
  | gc, [] => gc
  | gc, x :: xs =>
    match lookupTable gc.entries x with
    | some _ => runIsolatedGate useCoalesce synth gc xs
    | none =>
      let pc := synth x
      let (newEntries, dm) := insertGateTable useCoalesce gc.entries pc
      runIsolatedGate useCoalesce synth ⟨newEntries, gc.misses + 1, gc.merges + dm⟩ xs

theorem lookupTable_none_not_covers (tbl : List BitPiece) (x : BitPoint) :
    lookupTable tbl x = none → ¬ tableCovers tbl x := by
  induction tbl with
  | nil => intro _ ⟨_, hp, _⟩; cases hp
  | cons p ps ih =>
    intro h ⟨q, hq, hcov⟩
    unfold lookupTable at h
    cases ha : applyBitPiece p x with
    | some _ => rw [ha] at h; cases h
    | none =>
      rw [ha] at h
      cases hq with
      | head =>
        have hs := (applyBitPiece_isSome_iff_covers p x).mpr hcov
        rw [ha] at hs; cases hs
      | tail _ hq' => exact ih h ⟨q, hq', hcov⟩

theorem lookupTable_isSome_iff_covers (tbl : List BitPiece) (x : BitPoint) :
    (lookupTable tbl x).isSome = true ↔ tableCovers tbl x := by
  induction tbl with
  | nil => simp [lookupTable, tableCovers]
  | cons p ps ih =>
    unfold lookupTable
    cases ha : applyBitPiece p x with
    | some _ =>
      simp only [Option.isSome, true_iff]
      exact ⟨p, List.Mem.head ps, (applyBitPiece_isSome_iff_covers p x).mp (by rw [ha]; rfl)⟩
    | none =>
      rw [ih]; constructor
      · rintro ⟨q, hq, hc⟩; exact ⟨q, List.Mem.tail p hq, hc⟩
      · rintro ⟨q, hq, hc⟩
        cases hq with
        | head =>
          have hs := (applyBitPiece_isSome_iff_covers p x).mpr hc
          rw [ha] at hs; cases hs
        | tail _ hq' => exact ⟨q, hq', hc⟩

theorem tableSubsumesBool_false_of_not_covers {tbl : List BitPiece} {u : BitPiece} {x : BitPoint}
    (hncov : ¬ tableCovers tbl x) (hucov : u.Covers x) :
    tableSubsumesBool tbl u = false := by
  cases h : tableSubsumesBool tbl u with
  | false => rfl
  | true =>
    unfold tableSubsumesBool at h
    rcases List.any_eq_true.mp h with ⟨p, hp, hpu⟩
    exact False.elim (hncov ⟨p, hp, pieceSubsumesBool_covers hpu x hucov⟩)

/-- **THEOREM (Exact Monotone Dyadic Coalescing Merge Ceiling `J_g ≤ P_g - |T_g^final| < P_g`)**:
    Suppose `U` is ANY finite pool of `P_g := U.length` uncoalesced dyadic pieces at gate `g`
    such that every queried point `x` lies in some `u ∈ U` subsumed by `synth x` (e.g., `synth x ∈ U`).
    Then under ANY coalescing mode (`useCoalesce = true` or `false`):
    1. `M_g = |T_g^final| + J_g` (exact conservation);
    2. `M_g ≤ P_g` (at most one miss per uncoalesced piece in `U`);
    3. **`J_g ≤ P_g - |T_g^final|`**;
    4. Whenever `1 ≤ M_g`, `1 ≤ |T_g^final|` AND **`J_g + 1 ≤ P_g`** (`J_g < P_g` STRICTLY — proving `J_g`
       can NEVER reach or exceed the uncoalesced piece count `P_g`). -/
theorem theorem_monotone_coalesce_merge_ceiling_le_Pg
    (useCoalesce : Bool) (synth : BitPoint → BitPiece) (U : List BitPiece)
    (hPool : ∀ x, ∃ u ∈ U, u.Covers x ∧ pieceSubsumesBool (synth x) u = true)
    (xs : List BitPoint) :
    let gc := runIsolatedGate useCoalesce synth emptyGateCache xs
    gc.misses = gc.entries.length + gc.merges ∧
    gc.misses ≤ U.length ∧
    gc.merges + gc.entries.length ≤ U.length ∧
    (1 ≤ gc.misses → 1 ≤ gc.entries.length ∧ gc.merges + 1 ≤ U.length) := by
  have hgen : ∀ (gc0 : GateCache) (pts : List BitPoint),
      gc0.misses = gc0.entries.length + gc0.merges →
      (1 ≤ gc0.misses → 1 ≤ gc0.entries.length) →
      gc0.misses + uncoveredPoolCount gc0.entries U ≤ U.length →
      let gc := runIsolatedGate useCoalesce synth gc0 pts
      gc.misses = gc.entries.length + gc.merges ∧
      (1 ≤ gc.misses → 1 ≤ gc.entries.length) ∧
      gc.misses + uncoveredPoolCount gc.entries U ≤ U.length := by
    intro gc0 pts
    induction pts generalizing gc0 with
    | nil =>
      intro hcons hne hpot; exact ⟨hcons, hne, hpot⟩
    | cons x rest ih =>
      intro hcons hne hpot
      unfold runIsolatedGate
      cases hlu : lookupTable gc0.entries x with
      | some _ => exact ih gc0 hcons hne hpot
      | none =>
        dsimp only
        have hncov : ¬ tableCovers gc0.entries x := lookupTable_none_not_covers gc0.entries x hlu
        rcases hPool x with ⟨u0, hu0, hucov, hsub⟩
        have huncov : tableSubsumesBool gc0.entries u0 = false :=
          tableSubsumesBool_false_of_not_covers hncov hucov
        have hdrop := uncoveredPoolCount_insert_strict_drop useCoalesce gc0.entries (synth x) U u0 hu0 huncov hsub
        have hins := insertGateTable_spec useCoalesce gc0.entries (synth x)
        rcases cins : insertGateTable useCoalesce gc0.entries (synth x) with ⟨newEntries, dm⟩
        rw [cins] at hdrop hins; dsimp only at hdrop hins ⊢
        apply ih ⟨newEntries, gc0.misses + 1, gc0.merges + dm⟩
        · dsimp only; omega
        · intro _; exact hins.2.1
        · dsimp only; omega
  have h0 := hgen emptyGateCache xs rfl (fun h => False.elim (by cases h))
    (by simp [emptyGateCache]; exact uncoveredPoolCount_le_length [] U)
  dsimp only at h0 ⊢
  refine ⟨h0.1, by omega, by omega, fun hpos => ?_⟩
  have hne := h0.2.1 hpos
  exact ⟨hne, by omega⟩

/-- **THEOREM (Isolated-Gate Domain Equivalence Between `useCoalesce = true` and `false`)**:
    Because sister-cell, ray-extend, ray-union, and subsumption coalescing are strictly
    domain-preserving (`tableCovers out x ↔ tableCovers tbl x ∨ pc.Covers x`), on any isolated
    gate receiving a fixed query stream `xs` and piece synthesizer `synth`:
    1. Both modes cover the EXACT SAME points at every step (`tableCovers gcOn x ↔ tableCovers gcOff x`);
    2. Both modes incur the EXACT SAME miss count (`M_g(ON) = M_g(OFF)`);
    3. `J_g(OFF) = 0`, `|T_g^final(OFF)| = M_g(OFF) = M_g(ON)`, and
       **`J_g(ON) + |T_g^final(ON)| = |T_g^final(OFF)|`**! -/
theorem theorem_isolated_gate_coalesce_same_misses
    (synth : BitPoint → BitPiece) (xs : List BitPoint) :
    let gcOn  := runIsolatedGate true synth emptyGateCache xs
    let gcOff := runIsolatedGate false synth emptyGateCache xs
    (∀ x, tableCovers gcOn.entries x ↔ tableCovers gcOff.entries x) ∧
    gcOn.misses = gcOff.misses ∧
    gcOff.merges = 0 ∧
    gcOff.entries.length = gcOff.misses ∧
    gcOn.entries.length + gcOn.merges = gcOff.entries.length := by
  have hgen : ∀ (gcOn0 gcOff0 : GateCache) (pts : List BitPoint),
      (∀ x, tableCovers gcOn0.entries x ↔ tableCovers gcOff0.entries x) →
      gcOn0.misses = gcOff0.misses →
      gcOff0.merges = 0 →
      gcOff0.entries.length = gcOff0.misses →
      gcOn0.entries.length + gcOn0.merges = gcOn0.misses →
      let gcOn  := runIsolatedGate true synth gcOn0 pts
      let gcOff := runIsolatedGate false synth gcOff0 pts
      (∀ x, tableCovers gcOn.entries x ↔ tableCovers gcOff.entries x) ∧
      gcOn.misses = gcOff.misses ∧
      gcOff.merges = 0 ∧
      gcOff.entries.length = gcOff.misses ∧
      gcOn.entries.length + gcOn.merges = gcOn.misses := by
    intro gcOn0 gcOff0 pts
    induction pts generalizing gcOn0 gcOff0 with
    | nil =>
      intro hdom hm hj hoff hon; exact ⟨hdom, hm, hj, hoff, hon⟩
    | cons x rest ih =>
      intro hdom hm hj hoff hon
      unfold runIsolatedGate
      cases hluOn : lookupTable gcOn0.entries x with
      | some pOn =>
        have hcovOn : tableCovers gcOn0.entries x :=
          (lookupTable_isSome_iff_covers gcOn0.entries x).mp (by rw [hluOn]; rfl)
        have hcovOff : tableCovers gcOff0.entries x := (hdom x).mp hcovOn
        have hsomeOff := (lookupTable_isSome_iff_covers gcOff0.entries x).mpr hcovOff
        cases hluOff : lookupTable gcOff0.entries x with
        | none => rw [hluOff] at hsomeOff; cases hsomeOff
        | some pOff => exact ih gcOn0 gcOff0 hdom hm hj hoff hon
      | none =>
        have hncovOn : ¬ tableCovers gcOn0.entries x := lookupTable_none_not_covers gcOn0.entries x hluOn
        have hncovOff : ¬ tableCovers gcOff0.entries x := fun hc => hncovOn ((hdom x).mpr hc)
        cases hluOff : lookupTable gcOff0.entries x with
        | some pOff =>
          have hcOff := (lookupTable_isSome_iff_covers gcOff0.entries x).mp (by rw [hluOff]; rfl)
          exact False.elim (hncovOff hcOff)
        | none =>
          dsimp only
          have hOn := insertGateTable_spec true gcOn0.entries (synth x)
          have hOff := insertGateTable_spec false gcOff0.entries (synth x)
          rcases cOn : insertGateTable true gcOn0.entries (synth x) with ⟨eOn, dmOn⟩
          rcases cOff : insertGateTable false gcOff0.entries (synth x) with ⟨eOff, dmOff⟩
          rw [cOn] at hOn; rw [cOff] at hOff; dsimp only at hOn hOff ⊢
          have hoff0 := hOff.2.2.2.1 rfl
          apply ih ⟨eOn, gcOn0.misses + 1, gcOn0.merges + dmOn⟩ ⟨eOff, gcOff0.misses + 1, gcOff0.merges + dmOff⟩
          · intro z; rw [hOn.2.2.2.2.2.1 z, hOff.2.2.2.2.2.1 z, hdom z]
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
  have h0 := hgen emptyGateCache emptyGateCache xs (fun _ => Iff.rfl) rfl rfl rfl rfl
  dsimp only at h0 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, by omega⟩

/-- **Corollary (Maximal Affine Pieces × Depth-`d` Binary Tree Merge Ceiling)**:
    If gate `g`'s uncoalesced piece pool `U` splits `K` maximal affine pieces to relative dyadic
    depth `≤ d` (`U.length ≤ K * 2 ^ d`), then `M_g ≤ K * 2 ^ d`, `J_g ≤ K * 2 ^ d - |T_g^final|`,
    and whenever `1 ≤ M_g`, `J_g + 1 ≤ K * 2 ^ d` (sharp at `K = 1, d = k` where `J_g = 2^k - 1`). -/
theorem theorem_affine_depth_merge_ceiling
    (useCoalesce : Bool) (synth : BitPoint → BitPiece) (U : List BitPiece) (K d : Nat)
    (hLen : U.length ≤ K * 2 ^ d)
    (hPool : ∀ x, ∃ u ∈ U, u.Covers x ∧ pieceSubsumesBool (synth x) u = true)
    (xs : List BitPoint) :
    let gc := runIsolatedGate useCoalesce synth emptyGateCache xs
    gc.misses ≤ K * 2 ^ d ∧
    gc.merges + gc.entries.length ≤ K * 2 ^ d ∧
    (1 ≤ gc.misses → gc.merges + 1 ≤ K * 2 ^ d) := by
  have h := theorem_monotone_coalesce_merge_ceiling_le_Pg useCoalesce synth U hPool xs
  dsimp only at h ⊢
  exact ⟨Nat.le_trans h.2.1 hLen, Nat.le_trans h.2.2.1 hLen,
         fun hp => Nat.le_trans (h.2.2.2 hp).2 hLen⟩

/-! ### Part 4C: General-`k` Explicit Dyadic Fill-and-Merge Counterexample
               (`|T_0^final| = 1`, `J_0 = 2^k - 1`, `M_0 = 2^k` ON vs `|T_0^final| = M_0 = 2^k`, `J_0 = 0` OFF) -/

/-- Generates all `2^d` length-`(|pref| + d)` bitstrings extending `pref` in lexicographic order. -/
def prefBits (pref : List Bool) : Nat → List (List Bool)
  | 0 => [pref]
  | d + 1 => prefBits (pref ++ [false]) d ++ prefBits (pref ++ [true]) d

theorem prefBits_length (pref : List Bool) (d : Nat) :
    (prefBits pref d).length = 2 ^ d := by
  induction d generalizing pref with
  | zero => rfl
  | succ k ih =>
    simp only [prefBits, List.length_append, ih, Nat.pow_succ, Nat.mul_two]

def subtreeQueries (pref : List Bool) (d : Nat) : List (Nat × BitPoint) :=
  (prefBits pref d).map (fun p => (0, ⟨0, p ++ [false]⟩))

def dyadicFillQueries (k : Nat) : List (Nat × BitPoint) :=
  subtreeQueries [] k

theorem subtreeQueries_length (pref : List Bool) (d : Nat) :
    (subtreeQueries pref d).length = 2 ^ d := by
  unfold subtreeQueries; rw [List.length_map, prefBits_length]

theorem dyadicFillQueries_length (k : Nat) : (dyadicFillQueries k).length = 2 ^ k :=
  subtreeQueries_length [] k

theorem subtreeQueries_succ (pref : List Bool) (d : Nat) :
    subtreeQueries pref (d + 1) =
    subtreeQueries (pref ++ [false]) d ++ subtreeQueries (pref ++ [true]) d := by
  unfold subtreeQueries; simp only [prefBits, List.map_append]

theorem dyadicFillQueries_in_bounds (k : Nat) :
    ∀ q ∈ dyadicFillQueries k, q.1 < ([OnlineGate.subdivId k] : OnlineDAG).length := by
  intro q hq
  unfold dyadicFillQueries subtreeQueries at hq
  rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
  simp

/-- Bitstring prefix-disjointness (`r` and `p` diverge at some index `< min |r| |p|`). -/
def BitDisjoint (r p : List Bool) : Prop :=
  isPrefixBool r p = false ∧ isPrefixBool p r = false

theorem bitDisjoint_exists_diff : ∀ (r p : List Bool),
    BitDisjoint r p →
    ∃ i, i < r.length ∧ i < p.length ∧ r.getD i true ≠ p.getD i true
  | [], p, ⟨h1, _⟩ => by cases h1
  | _ :: _, [], ⟨_, h2⟩ => by cases h2
  | a :: ra, b :: pb, ⟨h1, h2⟩ => by
    unfold isPrefixBool at h1 h2
    by_cases hab : (a == b) = true
    · have heq : a = b := beq_iff_eq.mp hab; subst heq
      rw [bool_beq_self, Bool.true_and] at h1 h2
      rcases bitDisjoint_exists_diff ra pb ⟨h1, h2⟩ with ⟨j, hjr, hjp, hne⟩
      exact ⟨j + 1, by simp; omega, by simp; omega, by simpa [List.getD] using hne⟩
    · have hne : a ≠ b := fun h => hab (beq_iff_eq.mpr h)
      exact ⟨0, by simp, by simp, by simpa [List.getD] using hne⟩

theorem bitDisjoint_of_exists_diff {r p : List Bool}
    (hex : ∃ i, i < r.length ∧ i < p.length ∧ r.getD i true ≠ p.getD i true) :
    BitDisjoint r p := by
  rcases hex with ⟨i, hir, hip, hne⟩
  constructor
  · cases h : isPrefixBool r p with
    | false => rfl
    | true =>
      rcases (isPrefixBool_true_iff r p).mp h with ⟨suf, rfl⟩
      have he1 : r.getD i true = r[i] := list_getD_eq_getElem r true hir
      have he2 : (r ++ suf).getD i true = (r ++ suf)[i]'(by simp; omega) :=
        list_getD_eq_getElem (r ++ suf) true (by simp; omega)
      rw [List.getElem_append_left hir] at he2
      exact False.elim (hne (he1.trans he2.symm))
  · cases h : isPrefixBool p r with
    | false => rfl
    | true =>
      rcases (isPrefixBool_true_iff p r).mp h with ⟨suf, rfl⟩
      have he1 : p.getD i true = p[i] := list_getD_eq_getElem p true hip
      have he2 : (p ++ suf).getD i true = (p ++ suf)[i]'(by simp; omega) :=
        list_getD_eq_getElem (p ++ suf) true (by simp; omega)
      rw [List.getElem_append_left hip] at he2
      exact False.elim (hne (he2.trans he1.symm))

theorem bitDisjoint_extend_right {r p : List Bool} (hd : BitDisjoint r p) (b : Bool) :
    BitDisjoint r (p ++ [b]) := by
  rcases bitDisjoint_exists_diff r p hd with ⟨i, hir, hip, hne⟩
  apply bitDisjoint_of_exists_diff
  refine ⟨i, hir, by simp; omega, ?_⟩
  have he : (p ++ [b]).getD i true = p.getD i true := by
    rw [list_getD_eq_getElem (p ++ [b]) true (by simp; omega),
        List.getElem_append_left hip, ← list_getD_eq_getElem p true hip]
  rw [he]; exact hne

theorem bitDisjoint_sisters (p : List Bool) :
    BitDisjoint (p ++ [false]) (p ++ [true]) := by
  apply bitDisjoint_of_exists_diff
  refine ⟨p.length, by simp, by simp, ?_⟩
  rw [list_getD_eq_getElem (p ++ [false]) true (by simp),
      List.getElem_append_right (Nat.le_refl _),
      list_getD_eq_getElem (p ++ [true]) true (by simp),
      List.getElem_append_right (Nat.le_refl _)]
  simp

def IdCellsDisjointFrom (tbl : List BitPiece) (pref : List Bool) : Prop :=
  ∀ pc ∈ tbl, ∃ r, pc = .cell 0 r 0 r ∧ BitDisjoint r pref

theorem idCellsDisjointFrom_extend {tbl : List BitPiece} {pref : List Bool}
    (h : IdCellsDisjointFrom tbl pref) (b : Bool) :
    IdCellsDisjointFrom tbl (pref ++ [b]) := by
  intro pc hpc
  rcases h pc hpc with ⟨r, rfl, hd⟩
  exact ⟨r, rfl, bitDisjoint_extend_right hd b⟩

theorem lookupTable_none_of_disjoint (tbl : List BitPiece) (pref : List Bool)
    (h : IdCellsDisjointFrom tbl pref) :
    lookupTable tbl ⟨0, pref ++ [false]⟩ = none := by
  induction tbl with
  | nil => rfl
  | cons pc rest ih =>
    rcases h pc (List.Mem.head rest) with ⟨r, rfl, hd⟩
    rcases bitDisjoint_exists_diff r pref hd with ⟨i, hir, hip, hne⟩
    have hnone : stripBitPrefix r (pref ++ [false]) = none := by
      cases hs : stripBitPrefix r (pref ++ [false]) with
      | none => rfl
      | some t =>
        have hinf := (stripBitPrefix_some_iff_infBit r (pref ++ [false])).mp (by rw [hs]; rfl) i hir
        unfold infBit at hinf
        have he : (pref ++ [false]).getD i true = pref.getD i true := by
          rw [list_getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hip,
              ← list_getD_eq_getElem _ _ hip]
        rw [he] at hinf
        exact False.elim (hne hinf.symm)
    unfold lookupTable applyBitPiece; dsimp only
    rw [hnone]; exact ih (fun q hq => h q (List.Mem.tail _ hq))

theorem extractCoalescePartner_none_of_disjoint (tbl : List BitPiece) (pref : List Bool) (b : Bool)
    (h : IdCellsDisjointFrom tbl pref) :
    extractCoalescePartner tbl (.cell 0 (pref ++ [b]) 0 (pref ++ [b])) = none := by
  induction tbl with
  | nil => rfl
  | cons ex rest ih =>
    rcases h ex (List.Mem.head rest) with ⟨r, rfl, hd⟩
    have hd_ext := bitDisjoint_extend_right hd b
    have hsub1 : pieceSubsumesBool (.cell 0 (pref ++ [b]) 0 (pref ++ [b])) (.cell 0 r 0 r) = false := by
      unfold pieceSubsumesBool; dsimp only; rw [hd_ext.2]; simp only [Bool.and_false, Bool.false_and]
    have hsub2 : pieceSubsumesBool (.cell 0 r 0 r) (.cell 0 (pref ++ [b]) 0 (pref ++ [b])) = false := by
      unfold pieceSubsumesBool; dsimp only; rw [hd_ext.1]; simp only [Bool.and_false, Bool.false_and]
    have hsis : tryCoalesceSister (.cell 0 (pref ++ [b]) 0 (pref ++ [b])) (.cell 0 r 0 r) = none := by
      unfold tryCoalesceSister; dsimp only
      rw [nat_beq_self, Bool.true_and, if_pos rfl, splitLast?_append_singleton]
      cases hr : splitLast? r with
      | none => rfl
      | some pr =>
        rcases pr with ⟨par, lb⟩
        have hr_eq := splitLast?_some_eq r par lb hr
        dsimp only
        by_cases hp : (pref == par) = true
        · have heq : pref = par := beq_iff_eq.mp hp; subst heq
          have hpre : isPrefixBool pref r = true := (isPrefixBool_true_iff pref r).mpr ⟨[lb], hr_eq⟩
          have hd2 := hd.2; rw [hpre] at hd2; cases hd2
        · have hpf : (pref == par) = false := by
            cases h' : (pref == par) with | false => rfl | true => exact False.elim (hp h')
          rw [hpf]; rfl
    have htry : tryCoalescePair (.cell 0 (pref ++ [b]) 0 (pref ++ [b])) (.cell 0 r 0 r) = none := by
      unfold tryCoalescePair; rw [hsub1, hsub2]; dsimp only; exact hsis
    unfold extractCoalescePartner
    rw [htry, ih (fun q hq => h q (List.Mem.tail _ hq))]

theorem tryCoalescePair_sisters_id (pref : List Bool) :
    tryCoalescePair (.cell 0 (pref ++ [true]) 0 (pref ++ [true]))
                    (.cell 0 (pref ++ [false]) 0 (pref ++ [false])) =
    some (.cell 0 pref 0 pref) := by
  have hd := bitDisjoint_sisters pref
  have hsub1 : pieceSubsumesBool (.cell 0 (pref ++ [true]) 0 (pref ++ [true]))
                                 (.cell 0 (pref ++ [false]) 0 (pref ++ [false])) = false := by
    unfold pieceSubsumesBool; dsimp only; rw [hd.2]; simp only [Bool.and_false, Bool.false_and]
  have hsub2 : pieceSubsumesBool (.cell 0 (pref ++ [false]) 0 (pref ++ [false]))
                                 (.cell 0 (pref ++ [true]) 0 (pref ++ [true])) = false := by
    unfold pieceSubsumesBool; dsimp only; rw [hd.1]; simp only [Bool.and_false, Bool.false_and]
  unfold tryCoalescePair; rw [hsub1, hsub2]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold tryCoalesceSister; dsimp only
  rw [nat_beq_self, Bool.true_and, if_pos rfl,
      splitLast?_append_singleton, splitLast?_append_singleton]
  dsimp only
  rw [listBool_beq_self]; rfl

/-- **Core General-`k` Induction Lemma (`runSubtree_coalesce_on_exact`)**:
    On `OnlineDAG := [.subdivId k]`, starting from any single-gate state whose cache `tbl`
    consists of identity cells disjoint from `pref` (`|pref| + d = k`), running all `2^d`
    subtree queries under `pref` with `useCoalesce = true` has the **EXACT SAME EFFECT**
    as inserting the single parent cell `cell 0 pref 0 pref` into `tbl`, plus `2^d - 1`
    internal merges (`ΔM = 2^d`, `ΔJ = (2^d - 1) + dm_top`)! -/
theorem runSubtree_coalesce_on_exact (k : Nat) :
    ∀ (d : Nat) (pref : List Bool) (tbl : List BitPiece) (m j tq rq tc th tm tj : Nat),
      pref.length + d = k →
      IdCellsDisjointFrom tbl pref →
      let st0 : OnlineState :=
        { dag := [.subdivId k], useCoalesce := true, caches := [⟨tbl, m, j⟩],
          topQueries := tq, recQueries := rq, totalCalls := tc,
          totalHits := th, totalMisses := tm, totalMerges := tj }
      let (outTbl, dmTop) := insertCoalesceLoop tbl.length tbl (.cell 0 pref 0 pref)
      (runOnlineQueries st0 (subtreeQueries pref d)).1 =
        { dag := [.subdivId k], useCoalesce := true,
          caches := [⟨outTbl, m + 2 ^ d, j + (2 ^ d - 1) + dmTop⟩],
          topQueries := tq + 2 ^ d, recQueries := rq, totalCalls := tc + 2 ^ d,
          totalHits := th, totalMisses := tm + 2 ^ d, totalMerges := tj + (2 ^ d - 1) + dmTop } := by
  intro d
  induction d with
  | zero =>
    intro pref tbl m j tq rq tc th tm tj hlen hdisj
    have hpk : pref.length = k := by omega
    simp only [subtreeQueries, prefBits, List.map_cons, List.map_nil, runOnlineQueries,
               evalOnlineGate, evalOnlineGateFuel, bumpQueryCounters, ↓reduceIte]
    have hlu := lookupTable_none_of_disjoint tbl pref hdisj
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hlu]
    simp only [evalLeafSubdivId, nat_beq_self, ↓reduceIte, insertGateTable, List.set]
    rw [← hpk, padBits_append]
    rcases cl : insertCoalesceLoop tbl.length tbl (.cell 0 pref 0 pref) with ⟨outTbl, dmTop⟩
    dsimp only
    simp only [Nat.pow_zero, Nat.sub_self, Nat.add_zero]
  | succ d' ih =>
    intro pref tbl m j tq rq tc th tm tj hlen hdisj
    dsimp only
    rw [subtreeQueries_succ, runOnlineQueries_append]
    have hdisjL := idCellsDisjointFrom_extend hdisj false
    have hL := ih (pref ++ [false]) tbl m j tq rq tc th tm tj (by simp; omega) hdisjL
    have hnoP := extractCoalescePartner_none_of_disjoint tbl pref false hdisj
    have hLoopL : insertCoalesceLoop tbl.length tbl (.cell 0 (pref ++ [false]) 0 (pref ++ [false])) =
                  (.cell 0 (pref ++ [false]) 0 (pref ++ [false]) :: tbl, 0) := by
      cases htl : tbl.length with
      | zero => rfl
      | succ l => unfold insertCoalesceLoop; rw [hnoP]
    rw [hLoopL] at hL; dsimp only at hL
    rw [hL]
    let tbl1 : List BitPiece := .cell 0 (pref ++ [false]) 0 (pref ++ [false]) :: tbl
    have hdisjR : IdCellsDisjointFrom tbl1 (pref ++ [true]) := by
      intro pc hpc
      dsimp only [tbl1] at hpc
      cases hpc with
      | head => exact ⟨pref ++ [false], rfl, bitDisjoint_sisters pref⟩
      | tail _ hmem => exact idCellsDisjointFrom_extend hdisj true pc hmem
    have hR := ih (pref ++ [true]) tbl1 (m + 2 ^ d') (j + (2 ^ d' - 1) + 0)
      (tq + 2 ^ d') rq (tc + 2 ^ d') th (tm + 2 ^ d') (tj + (2 ^ d' - 1) + 0)
      (by simp; omega) hdisjR
    have hLoopR : insertCoalesceLoop tbl1.length tbl1 (.cell 0 (pref ++ [true]) 0 (pref ++ [true])) =
        let (outTbl, dmTop) := insertCoalesceLoop tbl.length tbl (.cell 0 pref 0 pref)
        (outTbl, dmTop + 1) := by
      dsimp only [tbl1, List.length_cons]
      have hex : extractCoalescePartner (.cell 0 (pref ++ [false]) 0 (pref ++ [false]) :: tbl)
                                        (.cell 0 (pref ++ [true]) 0 (pref ++ [true])) =
                 some (.cell 0 pref 0 pref, tbl) := by
        unfold extractCoalescePartner; rw [tryCoalescePair_sisters_id pref]
      show (match extractCoalescePartner (.cell 0 (pref ++ [false]) 0 (pref ++ [false]) :: tbl)
                                         (.cell 0 (pref ++ [true]) 0 (pref ++ [true])) with
            | some (m, rem) => let (o, dm) := insertCoalesceLoop tbl.length rem m; (o, dm + 1)
            | none => (.cell 0 (pref ++ [true]) 0 (pref ++ [true]) ::
                       .cell 0 (pref ++ [false]) 0 (pref ++ [false]) :: tbl, 0)) = _
      rw [hex]
    rw [hLoopR] at hR
    rcases cl : insertCoalesceLoop tbl.length tbl (.cell 0 pref 0 pref) with ⟨outTbl, dmTop⟩
    rw [cl] at hR; dsimp only at hR ⊢
    rw [hR]
    have hpow : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by decide)
    congr 1
    · congr 1; congr 1 <;> omega
    · omega
    · omega
    · omega
    · omega

theorem bitDisjoint_extend_left {r p : List Bool} (hd : BitDisjoint r p) (b : Bool) :
    BitDisjoint (r ++ [b]) p := by
  rcases bitDisjoint_exists_diff r p hd with ⟨i, hir, hip, hne⟩
  apply bitDisjoint_of_exists_diff
  refine ⟨i, by simp; omega, hip, ?_⟩
  have he : (r ++ [b]).getD i true = r.getD i true := by
    rw [list_getD_eq_getElem (r ++ [b]) true (by simp; omega),
        List.getElem_append_left hir, ← list_getD_eq_getElem r true hir]
  rw [he]; exact hne

/-- Exact `useCoalesce = false` behavior on `dyadicFillQueries k`:
    every single one of the `2^k` leaves misses (`M = 2^k`), ZERO merges occur (`J = 0`),
    and final table width equals `|T_0^final| = 2^k = M_0` identically! -/
theorem runSubtree_coalesce_off_exact (k : Nat) :
    ∀ (d : Nat) (pref : List Bool) (tbl : List BitPiece) (m tq rq tc th tm : Nat),
      pref.length + d = k →
      IdCellsDisjointFrom tbl pref →
      let st0 : OnlineState :=
        { dag := [.subdivId k], useCoalesce := false, caches := [⟨tbl, m, 0⟩],
          topQueries := tq, recQueries := rq, totalCalls := tc,
          totalHits := th, totalMisses := tm, totalMerges := 0 }
      ∃ outTbl : List BitPiece,
        (runOnlineQueries st0 (subtreeQueries pref d)).1 =
          { dag := [.subdivId k], useCoalesce := false,
            caches := [⟨outTbl, m + 2 ^ d, 0⟩],
            topQueries := tq + 2 ^ d, recQueries := rq, totalCalls := tc + 2 ^ d,
            totalHits := th, totalMisses := tm + 2 ^ d, totalMerges := 0 } ∧
        outTbl.length = tbl.length + 2 ^ d ∧
        (∀ q, BitDisjoint pref q → IdCellsDisjointFrom tbl q → IdCellsDisjointFrom outTbl q) := by
  intro d
  induction d with
  | zero =>
    intro pref tbl m tq rq tc th tm hlen hdisj
    have hpk : pref.length = k := by omega
    refine ⟨.cell 0 pref 0 pref :: tbl, ?_, by simp, ?_⟩
    · simp only [subtreeQueries, prefBits, List.map_cons, List.map_nil, runOnlineQueries,
                 evalOnlineGate, evalOnlineGateFuel, bumpQueryCounters, ↓reduceIte]
      have hlu := lookupTable_none_of_disjoint tbl pref hdisj
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [hlu]
      dsimp only [evalLeafSubdivId, nat_beq_self, ↓reduceIte, insertGateTable, List.set]
      rw [← hpk, padBits_append]; rfl
    · intro q hpq htblq pc hpc
      cases hpc with
      | head => exact ⟨pref, rfl, hpq⟩
      | tail _ hmem => exact htblq pc hmem
  | succ d' ih =>
    intro pref tbl m tq rq tc th tm hlen hdisj
    dsimp only
    rw [subtreeQueries_succ, runOnlineQueries_append]
    have hdisjL := idCellsDisjointFrom_extend hdisj false
    rcases ih (pref ++ [false]) tbl m tq rq tc th tm (by simp; omega) hdisjL with
      ⟨outL, heqL, hlenL, hpresL⟩
    rw [heqL]
    have hdisjR : IdCellsDisjointFrom outL (pref ++ [true]) :=
      hpresL (pref ++ [true]) (bitDisjoint_sisters pref) (idCellsDisjointFrom_extend hdisj true)
    rcases ih (pref ++ [true]) outL (m + 2 ^ d') (tq + 2 ^ d') rq (tc + 2 ^ d') th (tm + 2 ^ d')
      (by simp; omega) hdisjR with ⟨outR, heqR, hlenR, hpresR⟩
    rw [heqR]
    have hpow : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    refine ⟨outR, ?_, by omega, ?_⟩
    · congr 1
      · congr 1; congr 1; omega
      · omega
      · omega
      · omega
    · intro q hpq htblq
      have hL_q : IdCellsDisjointFrom outL q :=
        hpresL q (bitDisjoint_extend_left hpq false) htblq
      exact hpresR q (bitDisjoint_extend_left hpq true) hL_q

/-- **THEOREM (General-`k` Dyadic Fill-and-Merge Separation: `|T| = 1` vs `J = 2^k - 1`, `M = 2^k`)**:
    For EVERY `k : Nat`, executing `dyadicFillQueries k` (`2^k` depth-`k` dyadic subcells of `(0, 1]`
    in lexicographic order) on the 1-gate `OnlineDAG := [.subdivId k]` yields:
    - With `useCoalesce = true`:
      `|T_0^final| = 1` (single collapsed piece `[cell 0 [] 0 []]`), **`J_0 = 2^k - 1`**, **`M_0 = 2^k`**,
      `maxTableWidth = 1`, `maxGateMerges = 2^k - 1`, `maxGateMisses = 2^k`!
    - With `useCoalesce = false`:
      `|T_0^final| = 2^k`, **`J_0 = 0`**, **`M_0 = 2^k`**,
      `maxGateMisses = maxTableWidth = 2^k`! -/
theorem theorem_dyadic_fill_and_merge_counterexample_all_k (k : Nat) :
    let stOn  := (runOnlineQueries (emptyOnlineState [.subdivId k] true)  (dyadicFillQueries k)).1
    let stOff := (runOnlineQueries (emptyOnlineState [.subdivId k] false) (dyadicFillQueries k)).1
    OnlineDAGWF [.subdivId k] ∧
    (stOn.caches.getD 0 emptyGateCache).entries = [.cell 0 [] 0 []] ∧
    gateWidth stOn 0 = 1 ∧
    gateMerges stOn 0 = 2 ^ k - 1 ∧
    gateMisses stOn 0 = 2 ^ k ∧
    maxTableWidth stOn.caches = 1 ∧
    maxGateMerges stOn.caches = 2 ^ k - 1 ∧
    maxGateMisses stOn.caches = 2 ^ k ∧
    gateWidth stOff 0 = 2 ^ k ∧
    gateMerges stOff 0 = 0 ∧
    gateMisses stOff 0 = 2 ^ k ∧
    maxTableWidth stOff.caches = 2 ^ k ∧
    maxGateMerges stOff.caches = 0 ∧
    maxGateMisses stOff.caches = 2 ^ k := by
  have hwf : OnlineDAGWF [.subdivId k] := by
    intro g hg
    have hg0 : g = 0 := by simp at hg; omega
    subst hg0; trivial
  have hOn := runSubtree_coalesce_on_exact k k [] [] 0 0 0 0 0 0 0 0 (by simp)
    (fun _ h => False.elim (by cases h))
  have hOff := runSubtree_coalesce_off_exact k k [] [] 0 0 0 0 0 0 (by simp)
    (fun _ h => False.elim (by cases h))
  rcases hOff with ⟨outOff, heqOff, hlenOff, _⟩
  dsimp only [emptyOnlineState, emptyGateCache, dyadicFillQueries, List.length_singleton, List.replicate,
              insertCoalesceLoop, List.length_nil] at hOn heqOff ⊢
  rw [hOn, heqOff]
  simp only [List.length_nil, Nat.zero_add] at hlenOff
  have hmax0 : ∀ n : Nat, max n 0 = n := fun n => Nat.max_eq_left (Nat.zero_le n)
  simp only [gateWidth, gateMerges, gateMisses, maxTableWidth, maxGateMerges, maxGateMisses,
             List.getD, List.getElem?_cons_zero, Option.getD_some, List.length_singleton,
             Nat.zero_add, Nat.add_zero, hmax0]
  exact ⟨hwf, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hlenOff, trivial, trivial, hlenOff, trivial, trivial⟩

/-- **Honest Non-Bound Corollary (`theorem_final_width_cannot_bound_mg_when_coalesce_on`)**:
    For EVERY multiplicative constant `C : Nat`, there exists a well-formed `OnlineDAG` and
    query trace `qs` such that under `useCoalesce = true`, `maxTableWidth = 1` YET
    `C * maxTableWidth < maxGateMisses` AND `C * maxTableWidth ≤ maxGateMerges`!
    Formally establishes why `max_g |T_g^final|` ALONE cannot bound `max_g M_g` when
    coalescing is ON, whereas `useCoalesce = false` makes `max_g M_g = max_g |T_g^final|` exact. -/
theorem theorem_final_width_cannot_bound_mg_when_coalesce_on (C : Nat) :
    ∃ (dag : OnlineDAG) (qs : List (Nat × BitPoint)),
      OnlineDAGWF dag ∧
      (∀ q ∈ qs, q.1 < dag.length) ∧
      let stOn  := (runOnlineQueries (emptyOnlineState dag true)  qs).1
      let stOff := (runOnlineQueries (emptyOnlineState dag false) qs).1
      maxTableWidth stOn.caches = 1 ∧
      C * maxTableWidth stOn.caches < maxGateMisses stOn.caches ∧
      C * maxTableWidth stOn.caches ≤ maxGateMerges stOn.caches ∧
      maxGateMisses stOff.caches = maxTableWidth stOff.caches ∧
      maxGateMerges stOff.caches = 0 := by
  refine ⟨[.subdivId (C + 1)], dyadicFillQueries (C + 1), ?_, dyadicFillQueries_in_bounds (C + 1), ?_⟩
  · intro g hg; have hg0 : g = 0 := by simp at hg; omega
    subst hg0; trivial
  · have h := theorem_dyadic_fill_and_merge_counterexample_all_k (C + 1)
    dsimp only at h ⊢
    have hpow : C + 1 < 2 ^ (C + 1) := Nat.lt_two_pow_self
    refine ⟨h.2.2.2.2.2.1, ?_, ?_, ?_, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, Nat.mul_one]; omega
    · rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, Nat.mul_one]; omega
    · rw [h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- **General-`N` Single-Step Ray-Extend Separation (`theorem_ray_extend_counterexample_all_N`)**:
    Even WITHOUT cascading sister-cell merges, extending a ray `ray N 0` leftward one integer
    slot at a time (`N-1, N-2, ..., 0`) via `cell s [] s []` achieves `|T^final| = 1`,
    `J = N`, `M = N + 1` under `useCoalesce = true` vs `|T^final| = N + 1`, `J = 0`, `M = N + 1`
    under `useCoalesce = false`! -/
def rayExtendSynth (N : Nat) (x : BitPoint) : BitPiece :=
  if N ≤ x.slot then .ray N 0 else .cell x.slot [] x.slot []

def rayExtendPoints : Nat → List BitPoint
  | 0 => []
  | n + 1 => ⟨n, []⟩ :: rayExtendPoints n

theorem runIsolatedGate_rayExtend_on (N : Nat) :
    ∀ (m : Nat) (k j : Nat),
      m ≤ N →
      let gc0 : GateCache := ⟨[.ray m 0], k, j⟩
      runIsolatedGate true (rayExtendSynth N) gc0 (rayExtendPoints m) =
        ⟨[.ray 0 0], k + m, j + m⟩ := by
  intro m
  induction m with
  | zero => intro k j _; rfl
  | succ m' ih =>
    intro k j hle
    simp only [rayExtendPoints, runIsolatedGate]
    have hlu : lookupTable [.ray (m' + 1) 0] ⟨m', []⟩ = none := by
      unfold lookupTable applyBitPiece; dsimp only
      rw [decide_eq_false (by omega : ¬ (m' + 1 ≤ m'))]; rfl
    rw [hlu]
    have hsyn : rayExtendSynth N ⟨m', []⟩ = .cell m' [] m' [] := by
      unfold rayExtendSynth; dsimp only; rw [if_neg (by omega)]
    rw [hsyn]
    have htry : tryCoalescePair (.cell m' [] m' []) (.ray (m' + 1) 0) = some (.ray m' 0) := by
      have hns1 : pieceSubsumesBool (.cell m' [] m' []) (.ray (m' + 1) 0) = false := rfl
      have hns2 : pieceSubsumesBool (.ray (m' + 1) 0) (.cell m' [] m' []) = false := by
        unfold pieceSubsumesBool; dsimp only; rw [decide_eq_false (by omega : ¬ (m' + 1 ≤ m'))]; rfl
      unfold tryCoalescePair; rw [hns1, hns2]; simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty, Bool.true_and]
      have htn : ((m' : Int) + 0).toNat = m' := by omega
      rw [nat_beq_self, decide_eq_true (by omega : 0 ≤ (m' : Int) + 0), htn, nat_beq_self]
      rfl
    have hins : insertGateTable true [.ray (m' + 1) 0] (.cell m' [] m' []) = ([.ray m' 0], 1) := by
      have hex : extractCoalescePartner [.ray (m' + 1) 0] (.cell m' [] m' []) = some (.ray m' 0, []) := by
        unfold extractCoalescePartner; rw [htry]
      show (match extractCoalescePartner [.ray (m' + 1) 0] (.cell m' [] m' []) with
            | some (m, rem) => let (o, dm) := insertCoalesceLoop 0 rem m; (o, dm + 1)
            | none => (.cell m' [] m' [] :: [.ray (m' + 1) 0], 0)) = ([.ray m' 0], 1)
      rw [hex]; rfl
    rw [hins]
    dsimp only
    have hr := ih (k + 1) (j + 1) (by omega)
    dsimp only at hr
    rw [hr]
    congr 1 <;> omega

theorem theorem_ray_extend_counterexample_all_N (N : Nat) :
    let pts := ⟨N, []⟩ :: rayExtendPoints N
    let gcOn  := runIsolatedGate true  (rayExtendSynth N) emptyGateCache pts
    let gcOff := runIsolatedGate false (rayExtendSynth N) emptyGateCache pts
    gcOn.entries = [.ray 0 0] ∧
    gcOn.entries.length = 1 ∧
    gcOn.merges = N ∧
    gcOn.misses = N + 1 ∧
    gcOff.entries.length = N + 1 ∧
    gcOff.merges = 0 ∧
    gcOff.misses = N + 1 := by
  have hStep0 : runIsolatedGate true (rayExtendSynth N) emptyGateCache (⟨N, []⟩ :: rayExtendPoints N) =
      runIsolatedGate true (rayExtendSynth N) ⟨[.ray N 0], 1, 0⟩ (rayExtendPoints N) := by
    have hsyn : rayExtendSynth N ⟨N, []⟩ = .ray N 0 := by
      unfold rayExtendSynth; dsimp only; rw [if_pos (Nat.le_refl N)]
    show (match lookupTable emptyGateCache.entries ⟨N, []⟩ with
          | some _ => runIsolatedGate true (rayExtendSynth N) emptyGateCache (rayExtendPoints N)
          | none =>
            let pc := rayExtendSynth N ⟨N, []⟩
            let (ne, dm) := insertGateTable true emptyGateCache.entries pc
            runIsolatedGate true (rayExtendSynth N) ⟨ne, emptyGateCache.misses + 1, emptyGateCache.merges + dm⟩ (rayExtendPoints N)) = _
    rw [hsyn]; rfl
  have hOn := runIsolatedGate_rayExtend_on N N 1 0 (Nat.le_refl N)
  have hIso := theorem_isolated_gate_coalesce_same_misses (rayExtendSynth N) (⟨N, []⟩ :: rayExtendPoints N)
  dsimp only at hOn hIso ⊢
  rw [hStep0, hOn] at hIso ⊢
  dsimp only at hIso ⊢
  rcases hIso with ⟨_, hmEq, hjOff, hlenOff, _⟩
  refine ⟨rfl, rfl, by omega, by omega, by omega, hjOff, by omega⟩

/-! ### Part 4D: Unified THEOREM 2 (`theorem_coalesce_on_exact_mg_decomposition_and_merge_ceiling`) -/

/-- **THEOREM 2 (`theorem_coalesce_on_exact_mg_decomposition_and_merge_ceiling`)**:
    Unifies PR #9 §4's exact coalescing-ON analysis in four machine-checked parts:
    1. **Exact Per-Gate & Global `M_g = |T_g^final| + J_g` Decomposition**:
       confirms `M_g = |T_g^final| + J_g`, `max(|T_g^final|, J_g) ≤ M_g`,
       `max(maxTableWidth, maxGateMerges) ≤ maxGateMisses ≤ maxTableWidth + maxGateMerges`,
       and `totalMisses = sumGateEntries + totalMerges`;
    2. **Exact Monotone Dyadic Coalescing Merge Ceiling (`J_g ≤ P_g - |T_g^final| < P_g`)**:
       proves that under monotone dyadic coalescing over any `P_g`-piece uncoalesced pool `U`,
       `J_g` can NEVER exceed (or even equal, for `M_g ≥ 1`) `P_g`, AND on any isolated gate
       `M_g(ON) = M_g(OFF)` with `J_g(ON) + |T_g^final(ON)| = |T_g^final(OFF)|`;
    3. **General-`k` Dyadic Fill-and-Merge Separation (`|T| = 1`, `J = 2^k - 1`, `M = 2^k`)** &
       **Unbounded Gap Corollary**: proves for EVERY `k`, `|T_0^final| = 1` yet `J_0 = 2^k - 1`,
       `M_0 = 2^k` (and for every `C`, `C * maxTableWidth < maxGateMisses`);
    4. **General-`N` Single-Step Ray-Extend Separation (`|T| = 1`, `J = N`, `M = N + 1`)**. -/
theorem theorem_coalesce_on_exact_mg_decomposition_and_merge_ceiling :
    -- (1) Exact PR #9 §4 per-gate & global decomposition on ANY DAG and query trace
    (∀ (dag : OnlineDAG) (_ : OnlineDAGWF dag) (qs : List (Nat × BitPoint)) (_ : ∀ q ∈ qs, q.1 < dag.length),
      let st := (runOnlineQueries (emptyOnlineState dag true) qs).1
      (∀ g < dag.length, gateMisses st g = gateWidth st g + gateMerges st g) ∧
      (∀ g < dag.length, max (gateWidth st g) (gateMerges st g) ≤ gateMisses st g) ∧
      max (maxTableWidth st.caches) (maxGateMerges st.caches) ≤ maxGateMisses st.caches ∧
      maxGateMisses st.caches ≤ maxTableWidth st.caches + maxGateMerges st.caches ∧
      st.totalMisses = sumGateEntries st.caches + st.totalMerges) ∧
    -- (2) Monotone dyadic merge ceiling `J_g ≤ P_g - |T_g^final| < P_g` & isolated-gate invariance
    (∀ (synth : BitPoint → BitPiece) (U : List BitPiece)
       (_ : ∀ x, ∃ u ∈ U, u.Covers x ∧ pieceSubsumesBool (synth x) u = true)
       (xs : List BitPoint),
      let gcOn  := runIsolatedGate true  synth emptyGateCache xs
      let gcOff := runIsolatedGate false synth emptyGateCache xs
      gcOn.misses = gcOn.entries.length + gcOn.merges ∧
      gcOn.merges + gcOn.entries.length ≤ U.length ∧
      (1 ≤ gcOn.misses → gcOn.merges + 1 ≤ U.length) ∧
      gcOn.misses = gcOff.misses ∧
      gcOn.entries.length + gcOn.merges = gcOff.entries.length) ∧
    -- (3) General-`k` `|T| = 1` vs `J = 2^k - 1`, `M = 2^k` counterexample & unbounded-gap corollary
    ((∀ k : Nat,
      let stOn  := (runOnlineQueries (emptyOnlineState [.subdivId k] true)  (dyadicFillQueries k)).1
      let stOff := (runOnlineQueries (emptyOnlineState [.subdivId k] false) (dyadicFillQueries k)).1
      gateWidth stOn 0 = 1 ∧ gateMerges stOn 0 = 2 ^ k - 1 ∧ gateMisses stOn 0 = 2 ^ k ∧
      gateWidth stOff 0 = 2 ^ k ∧ gateMerges stOff 0 = 0 ∧ gateMisses stOff 0 = 2 ^ k) ∧
     (∀ C : Nat, ∃ (dag : OnlineDAG) (qs : List (Nat × BitPoint)),
      OnlineDAGWF dag ∧ (∀ q ∈ qs, q.1 < dag.length) ∧
      let stOn := (runOnlineQueries (emptyOnlineState dag true) qs).1
      maxTableWidth stOn.caches = 1 ∧ C * maxTableWidth stOn.caches < maxGateMisses stOn.caches)) ∧
    -- (4) General-`N` single-step ray-extend counterexample (`|T| = 1, J = N, M = N + 1`)
    (∀ N : Nat,
      let pts := ⟨N, []⟩ :: rayExtendPoints N
      let gcOn  := runIsolatedGate true  (rayExtendSynth N) emptyGateCache pts
      let gcOff := runIsolatedGate false (rayExtendSynth N) emptyGateCache pts
      gcOn.entries.length = 1 ∧ gcOn.merges = N ∧ gcOn.misses = N + 1 ∧
      gcOff.entries.length = N + 1 ∧ gcOff.merges = 0 ∧ gcOff.misses = N + 1) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro dag hwf qs hqs
    have h := theorem_coalesce_on_exact_mg_decomposition dag hwf true qs hqs
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro synth U hPool xs
    have hc := theorem_monotone_coalesce_merge_ceiling_le_Pg true synth U hPool xs
    have hi := theorem_isolated_gate_coalesce_same_misses synth xs
    exact ⟨hc.1, hc.2.2.1, fun hp => (hc.2.2.2 hp).2, hi.2.1, hi.2.2.2.2⟩
  · intro k
    have h := theorem_dyadic_fill_and_merge_counterexample_all_k k
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro C
    rcases theorem_final_width_cannot_bound_mg_when_coalesce_on C with ⟨dag, qs, hwf, hqs, h1, h2, _, _, _⟩
    exact ⟨dag, qs, hwf, hqs, h1, h2⟩
  · intro N
    have h := theorem_ray_extend_counterexample_all_N N
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

-- =============================================================================
-- SECTION 5: THEOREM 3 — Pure-Kernel Zero-Postulate Witnesses & Grand Capstone
-- =============================================================================

/-- Multi-gate Thompson `F` `OnlineDAG` (`x_0`, `X_0`, `lift(x_0)`, `cat`) for pure-kernel audit. -/
def thompsonAuditDAG : OnlineDAG :=
  [ .genx,        -- 0: x_0
    .genX,        -- 1: X_0
    .lift 0,      -- 2: lift(x_0)
    .cat 1 2,     -- 3: X_0 ; lift(x_0)
    .cat 3 0 ]    -- 4: X_0 ; lift(x_0) ; x_0

def thompsonAuditQueries : List (Nat × BitPoint) :=
  [ (4, ⟨0, [false, false]⟩),
    (4, ⟨0, [false, true, false]⟩),
    (4, ⟨0, [true, false]⟩),
    (4, ⟨0, [true, true, false]⟩),
    (4, ⟨1, [false]⟩),
    (4, ⟨2, []⟩),
    (4, ⟨3, [false]⟩) ]

/-- 2-gate compositional miss-saving DAG: `g_0 = subdivId 1`, `g_1 = lift g_0`. -/
def compositionalSaveDAG : OnlineDAG :=
  [ .subdivId 1,  -- 0: depth-1 subdivided id on (0, 1]
    .lift 0 ]     -- 1: lift(g_0) on (1, 2]

def compositionalSaveQueries : List (Nat × BitPoint) :=
  [ (0, ⟨0, [false, false]⟩),
    (0, ⟨0, [true, false]⟩),
    (1, ⟨1, [false, false]⟩),
    (1, ⟨1, [true, false]⟩) ]

/-- **Pure-Kernel `∅`-Postulate Witness 1**: `dyadicFillQueries 3` with `useCoalesce = true`
    achieves `|T_0^final| = 1`, `J_0 = 7`, `M_0 = 8`, `Q_top = 8`, `Q_rec = 0`! -/
theorem witness_dyadic_fill_k3_coalesce_on :
    let st := (runOnlineQueries (emptyOnlineState [.subdivId 3] true) (dyadicFillQueries 3)).1
    gateWidth st 0 = 1 ∧
    gateMerges st 0 = 7 ∧
    gateMisses st 0 = 8 ∧
    maxTableWidth st.caches = 1 ∧
    maxGateMerges st.caches = 7 ∧
    maxGateMisses st.caches = 8 ∧
    st.topQueries = 8 ∧
    st.recQueries = 0 ∧
    (st.caches.getD 0 emptyGateCache).entries = [.cell 0 [] 0 []] := by
  decide +kernel

/-- **Pure-Kernel `∅`-Postulate Witness 2**: `dyadicFillQueries 3` with `useCoalesce = false`
    achieves `|T_0^final| = 8`, `J_0 = 0`, `M_0 = 8`, `maxGateMisses = maxTableWidth = 8`! -/
theorem witness_dyadic_fill_k3_coalesce_off :
    let st := (runOnlineQueries (emptyOnlineState [.subdivId 3] false) (dyadicFillQueries 3)).1
    gateWidth st 0 = 8 ∧
    gateMerges st 0 = 0 ∧
    gateMisses st 0 = 8 ∧
    maxTableWidth st.caches = 8 ∧
    maxGateMerges st.caches = 0 ∧
    maxGateMisses st.caches = 8 ∧
    maxGateMisses st.caches = maxTableWidth st.caches ∧
    st.topQueries = 8 ∧
    st.recQueries = 0 := by
  decide +kernel

/-- **Pure-Kernel `∅`-Postulate Witness 3**: `dyadicFillQueries 4` (`k = 4`, `2^4 = 16` leaves)
    ON (`|T| = 1, J = 15, M = 16`) vs OFF (`|T| = 16, J = 0, M = 16`)! -/
theorem witness_dyadic_fill_k4_coalesce_on_vs_off :
    let stOn  := (runOnlineQueries (emptyOnlineState [.subdivId 4] true)  (dyadicFillQueries 4)).1
    let stOff := (runOnlineQueries (emptyOnlineState [.subdivId 4] false) (dyadicFillQueries 4)).1
    gateWidth stOn 0 = 1 ∧ gateMerges stOn 0 = 15 ∧ gateMisses stOn 0 = 16 ∧
    gateWidth stOff 0 = 16 ∧ gateMerges stOff 0 = 0 ∧ gateMisses stOff 0 = 16 := by
  decide +kernel

/-- **Pure-Kernel `∅`-Postulate Witness 4**: Multi-gate Thompson `F` DAG (`thompsonAuditDAG`)
    under matched `useCoalesce = true` vs `false`: identical outputs, exact `Q_top`/`Q_rec`,
    exact `M_g = |T_g| + J_g` when ON, and exact `J_g = 0, M_g = |T_g|` when OFF! -/
theorem witness_thompson_dag_coalesce_off_vs_on :
    let rOn  := runOnlineQueries (emptyOnlineState thompsonAuditDAG true)  thompsonAuditQueries
    let rOff := runOnlineQueries (emptyOnlineState thompsonAuditDAG false) thompsonAuditQueries
    rOn.2 = rOff.2 ∧
    rOn.1.topQueries = 7 ∧ rOff.1.topQueries = 7 ∧
    rOn.1.totalMisses = sumGateEntries rOn.1.caches + rOn.1.totalMerges ∧
    rOff.1.totalMerges = 0 ∧
    maxGateMerges rOff.1.caches = 0 ∧
    maxGateMisses rOff.1.caches = maxTableWidth rOff.1.caches ∧
    rOff.1.totalMisses = sumGateEntries rOff.1.caches := by
  decide +kernel

/-- **Pure-Kernel `∅`-Postulate Witness 5**: Exact compositional miss-saving witness on
    `compositionalSaveDAG = [.subdivId 1, .lift 0]`: coalescing child gate `0` from 2 half-cells
    into 1 full cell saves 1 miss at parent gate `1` (`M_1(ON) = 1 < 2 = M_1(OFF)`,
    `sum_M(ON) = 3 < 4 = sum_M(OFF)`) while preserving identical outputs! -/
theorem witness_dag_compositional_miss_saving :
    let rOn  := runOnlineQueries (emptyOnlineState compositionalSaveDAG true)  compositionalSaveQueries
    let rOff := runOnlineQueries (emptyOnlineState compositionalSaveDAG false) compositionalSaveQueries
    rOn.2 = rOff.2 ∧
    gateWidth rOn.1 0 = 1 ∧ gateMerges rOn.1 0 = 1 ∧ gateMisses rOn.1 0 = 2 ∧
    gateWidth rOn.1 1 = 1 ∧ gateMerges rOn.1 1 = 0 ∧ gateMisses rOn.1 1 = 1 ∧
    gateWidth rOff.1 0 = 2 ∧ gateMerges rOff.1 0 = 0 ∧ gateMisses rOff.1 0 = 2 ∧
    gateWidth rOff.1 1 = 2 ∧ gateMerges rOff.1 1 = 0 ∧ gateMisses rOff.1 1 = 2 ∧
    rOn.1.totalMisses = 3 ∧ rOff.1.totalMisses = 4 ∧
    rOn.1.recQueries = 1 ∧ rOff.1.recQueries = 2 := by
  decide +kernel

/-- **TRACK 67B4 GRAND MASTER CAPSTONE (`track67b4_coalesce_free_miss_equality_master`)**:
    Unites all three pillars of PR #9 §4's machine-checked formalization:
    1. **Theorem 1 (`useCoalesce = false`)**: `J_g = 0`, `M_g = |T_g^final|` identically,
       `maxGateMisses = maxTableWidth`, `totalMisses = sumGateEntries ≤ S * maxTableWidth`;
    2. **Theorem 2 (`useCoalesce = true`)**: exact `M_g = |T_g^final| + J_g` decomposition,
       monotone dyadic ceiling `J_g ≤ P_g - |T_g^final| < P_g`, isolated-gate equivalence,
       general-`k` `|T| = 1, J = 2^k - 1, M = 2^k` dyadic fill-and-merge separation,
       unbounded-gap non-bound corollary, and general-`N` `|T| = 1, J = N, M = N + 1` ray-extend separation;
    3. **Theorem 3 (Pure-Kernel `∅`-Postulate Witnesses)**: all 5 executable `by decide +kernel` witnesses
       certifying `k = 3` (`|T|=1, J=7, M=8` vs `|T|=8, J=0, M=8`), `k = 4` (`1, 15, 16` vs `16, 0, 16`),
       multi-gate Thompson `F` parity, and compositional child-to-parent miss saving. -/
theorem track67b4_coalesce_free_miss_equality_master :
    -- Theorem 1: Coalescing-OFF exact `M_g = |T_g^final|` equality
    (∀ (dag : OnlineDAG) (_ : OnlineDAGWF dag) (qs : List (Nat × BitPoint)) (_ : ∀ q ∈ qs, q.1 < dag.length),
      let stOff := (runOnlineQueries (emptyOnlineState dag false) qs).1
      (∀ g < dag.length, gateMerges stOff g = 0 ∧ gateMisses stOff g = gateWidth stOff g) ∧
      maxGateMisses stOff.caches = maxTableWidth stOff.caches ∧
      stOff.totalMisses = sumGateEntries stOff.caches ∧
      stOff.totalMisses ≤ dag.length * maxTableWidth stOff.caches) ∧
    -- Theorem 2: Coalescing-ON exact `M_g = |T_g^final| + J_g` + merge ceiling + general-`k` counterexample
    ((∀ (dag : OnlineDAG) (_ : OnlineDAGWF dag) (qs : List (Nat × BitPoint)) (_ : ∀ q ∈ qs, q.1 < dag.length),
      let stOn := (runOnlineQueries (emptyOnlineState dag true) qs).1
      (∀ g < dag.length, gateMisses stOn g = gateWidth stOn g + gateMerges stOn g) ∧
      max (maxTableWidth stOn.caches) (maxGateMerges stOn.caches) ≤ maxGateMisses stOn.caches ∧
      maxGateMisses stOn.caches ≤ maxTableWidth stOn.caches + maxGateMerges stOn.caches) ∧
     (∀ (synth : BitPoint → BitPiece) (U : List BitPiece)
        (_ : ∀ x, ∃ u ∈ U, u.Covers x ∧ pieceSubsumesBool (synth x) u = true)
        (xs : List BitPoint),
      let gc := runIsolatedGate true synth emptyGateCache xs
      gc.merges + gc.entries.length ≤ U.length ∧ (1 ≤ gc.misses → gc.merges + 1 ≤ U.length)) ∧
     (∀ k : Nat,
      let stOn := (runOnlineQueries (emptyOnlineState [.subdivId k] true) (dyadicFillQueries k)).1
      gateWidth stOn 0 = 1 ∧ gateMerges stOn 0 = 2 ^ k - 1 ∧ gateMisses stOn 0 = 2 ^ k)) ∧
    -- Theorem 3: Pure-kernel `∅`-postulate `k = 3` (`|T|=1, J=7, M=8` vs `|T|=8, J=0, M=8`) & compositional saving
    ((let stOn3  := (runOnlineQueries (emptyOnlineState [.subdivId 3] true)  (dyadicFillQueries 3)).1
      let stOff3 := (runOnlineQueries (emptyOnlineState [.subdivId 3] false) (dyadicFillQueries 3)).1
      gateWidth stOn3 0 = 1 ∧ gateMerges stOn3 0 = 7 ∧ gateMisses stOn3 0 = 8 ∧
      gateWidth stOff3 0 = 8 ∧ gateMerges stOff3 0 = 0 ∧ gateMisses stOff3 0 = 8) ∧
     (let rOn  := runOnlineQueries (emptyOnlineState compositionalSaveDAG true)  compositionalSaveQueries
      let rOff := runOnlineQueries (emptyOnlineState compositionalSaveDAG false) compositionalSaveQueries
      rOn.2 = rOff.2 ∧ rOn.1.totalMisses = 3 ∧ rOff.1.totalMisses = 4)) := by
  have hT2 := theorem_coalesce_on_exact_mg_decomposition_and_merge_ceiling
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro dag hwf qs hqs
    have h1 := theorem_coalesce_off_exact_miss_eq_final_width dag hwf qs hqs
    exact ⟨fun g hg => ⟨h1.1 g hg, h1.2.1 g hg⟩, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  · intro dag hwf qs hqs
    have h := hT2.1 dag hwf qs hqs
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · intro synth U hPool xs
    have h := hT2.2.1 synth U hPool xs
    exact ⟨h.2.1, h.2.2.1⟩
  · intro k
    have h := hT2.2.2.1.1 k
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have w1 := witness_dyadic_fill_k3_coalesce_on
    have w2 := witness_dyadic_fill_k3_coalesce_off
    exact ⟨w1.1, w1.2.1, w1.2.2.1, w2.1, w2.2.1, w2.2.2.1⟩
  · have w5 := witness_dag_compositional_miss_saving
    exact ⟨w5.1, w5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end S8S10.CoalesceFreeMissEquality
