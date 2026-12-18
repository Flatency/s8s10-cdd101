/- A lower bound on exact-key, primitive-by-primitive point evaluation.
   head k and ret k count dyadic exponents at E_(k+1). -/
namespace RawVisits

structure Growth where
  head : Nat → Nat
  ret : Nat → Nat
  inc : ∀ k, 2 * head k + 6 ≤ head (k+1)
  first : ret 1 = 6
  tail : ∀ k, 3 * head (k+1) + 9 ≤ ret (k+2)

theorem growth (g : Growth) (k : Nat) : 6 * 2^k ≤ g.head k + 6 := by
  induction k with
  | zero => simp
  | succ k h =>
    have := g.inc k
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem return_growth (g : Growth) (k : Nat) :
    2^(k+1) ≤ g.ret (k+1) + 1 := by
  cases k with
  | zero => rw [g.first]; decide
  | succ k =>
    have a := growth g (k+1)
    have b := g.tail k
    have c := Nat.pow_pos (n:=k+1) (by decide : 0 < 2)
    change 2^(k+2) ≤ g.ret (k+2)+1
    rw [Nat.pow_succ 2 (k+1)]
    omega

/-- Height is the smallest h with x ≥ 2^(-h). Strict increases require
    a forward, unlifted X. seen j records the input band of such a call. -/
inductive Walk (seen : Nat → Prop) : Nat → Nat → Prop
  | nil (a) : Walk seen a a
  | next {a b c} (step : b ≤ a ∨ (b = a+1 ∧ seen a))
      (tail : Walk seen b c) : Walk seen a c

theorem covers {seen : Nat → Prop} {a c : Nat} (path : Walk seen a c)
    (j : Nat) (lo : a ≤ j) (hi : j < c) : seen j := by
  induction path with
  | nil => omega
  | @next a b c step tail ih =>
    by_cases h : b ≤ j
    · exact ih h hi
    rcases step with e | ⟨e,s⟩
    · omega
    · rwa [show j=a by omega]

theorem many_keys {Key : Type} (band : Key → Nat) (visited : Key → Prop)
    (g : Growth) (k : Nat)
    (path : Walk (fun j => ∃ v, visited v ∧ band v = j) 0 (g.ret (k+1)+1)) :
    ∀ i : Fin (2^(k+1)), ∃ v, visited v ∧ band v = i.val := by
  intro i
  exact covers path i.val (Nat.zero_le _) (Nat.lt_of_lt_of_le i.isLt (return_growth g k))

end RawVisits
