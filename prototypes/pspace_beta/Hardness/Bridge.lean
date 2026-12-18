import Std

/- Core half-line calculation. All products in the accompanying note
   apply the left factor first. This file uses ordinary function application. -/
namespace InverseGate
abbrev W := Rat → Rat
def X (p : Rat) := if p ≤ 2 then p/2 else p-1
def Y (p : Rat) := if p ≤ 1 then 2*p else p+1
def lift (f : W) (p : Rat) := if p ≤ 1 then p else 1 + f (p-1)
def H (d : W) (p : Rat) := d (X p)
def U (d back : W) (p : Rat) :=
  X (X (X (lift (fun t => Y (Y (H d t))) (Y (back p)))))

theorem low (d back : W)
    (undo : ∀ x, 0 ≤ x → back (H d x) = x)
    (q : Rat) (lo : 0 ≤ q) (hi : 4*q ≤ 1) :
    U d back (d q) = q/2 := by
  have r : X (2*q) = q := by
    simp only [X, if_pos (show 2*q ≤ 2 by grind)]
    grind
  have h := undo (2*q) (by grind)
  rw [H, r] at h
  have a : Y (2*q) = 4*q := by
    simp only [Y, if_pos (show 2*q ≤ 1 by grind)]
    grind
  have b : X (4*q) = 2*q := by
    simp only [X, if_pos (show 4*q ≤ 2 by grind)]
    grind
  unfold U
  rw [h, a, lift, if_pos hi, b, r, X, if_pos (by grind)]

theorem high (d back : W)
    (undo : ∀ x, 0 ≤ x → back (H d x) = x)
    (fix : ∀ x, 1 ≤ x → d x = x)
    (p : Rat) (hp : 1 ≤ p) :
    U d back p = p := by
  have a : X (p+1) = p := by
    unfold X
    split
    · rw [show p = 1 by grind]
      grind
    · grind
  have b : H d (p+1) = p := by rw [H,a,fix p hp]
  have h := undo (p+1) (by grind)
  rw [b] at h
  have i : Y (p+1) = p+2 := by unfold Y; split <;> grind
  have j : Y p = p+1 := by unfold Y; split <;> grind
  unfold U
  rw [h,i,lift,if_neg (by grind),show p+2-1=p+1 by grind,b,j,i]
  have c : X (1+(p+2)) = p+2 := by rw [X, if_neg (by grind)]; grind
  have d' : X (p+2) = p+1 := by rw [X, if_neg (by grind)]; grind
  rw [c,d',a]

/-- The two U gates compensate on their common interval. -/
theorem compensate (d back e : W)
    (undo : ∀ x, 0 ≤ x → back (H d x) = x)
    (expand : ∀ q : Rat, 0 ≤ q → 16*q ≤ 1 → e (q/2) = q)
    (q : Rat) (lo : 0 ≤ q) (hi : 16*q ≤ 1) :
    e (U d back (d q)) = q := by
  rw [low d back undo q lo (by grind),expand q lo hi]
end InverseGate
#print axioms InverseGate.low
#print axioms InverseGate.high
#print axioms InverseGate.compensate
