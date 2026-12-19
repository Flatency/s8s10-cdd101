/- Dyadic exponent calculation for Tower.md, independent of graph scheduling.
   j is the exponent of 2^(-j). Conjugation by the bridge consumes one unit
   on input and returns one on output. v stores the action on exponents
   where the induction asserts a value. -/
namespace ShortTower

structure Recurrence where
  v : Nat → Nat → Nat
  first : ∀ j, 1 ≤ j → v 0 j = j+1
  tip : v 0 0 = 0
  step : ∀ k j, v (k+1) (j+1) = v k (v k j) + 1

theorem fixed (s : Recurrence) (k : Nat) : s.v k k = k := by
  induction k with
  | zero => exact s.tip
  | succ k ih => rw [s.step,ih,ih]

theorem deep (s : Recurrence) (k j : Nat) (hj : k+1 ≤ j) :
    s.v k j = j + 2^k := by
  induction k generalizing j with
  | zero => simpa using s.first j hj
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h : k+1 ≤ j := by omega
      have u : k+1 ≤ j+2^k := Nat.le_trans h (Nat.le_add_right _ _)
      rw [s.step, ih j h, ih (j+2^k) u, Nat.pow_succ]
      omega

theorem last (s : Recurrence) (m : Nat) :
    s.v m (m+1) + 2 = 2^m+m+3 ∧ s.v m m + 2 = m+2 := by
  rw [deep s m (m+1) (by omega), fixed]
  omega

theorem lower (m u : Nat) (hu : u = 8*m+17) :
    2^((u-17)/8) ≤ 2^m+m+3 := by
  rw [show (u-17)/8 = m by omega]
  omega
end ShortTower

#print axioms ShortTower.last
#print axioms ShortTower.lower
