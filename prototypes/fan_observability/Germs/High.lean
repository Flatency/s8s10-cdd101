import Std

/- The arithmetic checks are over Rat. The last section is independent
   of the ordered coordinate space, and assumes interval connectedness. -/
namespace High
abbrev W := Rat → Rat
def Y (t : Rat) := if t ≤ 1 then 2*t else t+1
def lift (w : W) (t : Rat) := if t ≤ 1 then t else 1+w (t-1)
def altInv (v : W) (t : Rat) := lift v (Y t)
def nativeInv (w v : W) (t : Rat) :=
  if w 1 ≤ 1 then Y (v t) else altInv v t

theorem yHigh (y : Rat) (h : 1 ≤ y) : Y y = y+1 := by
  unfold Y
  split <;> grind

theorem altHigh (v : W) (y : Rat) (h : 1 ≤ y) :
    altInv v y = 1+v y := by
  rw [altInv,yHigh y h,lift,if_neg (by grind),show y+1-1=y by grind]

theorem nativeHigh (w v : W) (mono : ∀ a b, a ≤ b → v a ≤ v b)
    (undo : v (w 1) = 1) (y : Rat) (h : 1 ≤ y) :
    nativeInv w v y = 1+v y := by
  unfold nativeInv
  split
  · next h1 =>
      have hh := mono (w 1) y (by grind)
      rw [yHigh (v y) (by grind)]
      grind
  · exact altHigh v y h

theorem splice (N w v : W) (mn : ∀ a b, a ≤ b → N a ≤ N b)
    (mw : ∀ a b, a ≤ b → w a ≤ w b) (undo : ∀ a, w (v a) = a)
    (pos : 0 < v 1) (ray : ∀ y, 1 ≤ y → N y = 1+v y)
    (y : Rat) :
    (1 < y → 1 < N y ∧ w (N y-1) = y) ∧
    (y ≤ 1 → 1 < N y → w (N y-1) ≤ 1) := by
  constructor
  · intro high
    have e := mn 1 y (by grind)
    rw [ray 1 (by grind)] at e
    constructor
    · grind
    · rw [ray y (by grind),show 1+v y-1=v y by grind,undo]
  · intro low _
    have e := mn y 1 low
    rw [ray 1 (by grind)] at e
    have bound := mw (N y-1) (v 1) (by grind)
    rw [undo 1] at bound
    exact bound

section Local
variable {R : Type}
def Around (op : (R → Prop) → Prop) (r : R) (P : R → Prop) :=
  ∃ U, op U ∧ U r ∧ ∀ s, U s → P s
def Connected (op : (R → Prop) → Prop) :=
  ∀ P, (∀ x, P x → Around op x P) →
    (∀ x, ¬ P x → Around op x (fun y => ¬ P y)) → ∀ x y, P x → P y

/-- Strict comparisons are locally stable by continuity. At equality use
    the marked-edge transport on germs. No path uniformity is required. -/
theorem sameTest (op : (R → Prop) → Prop) (conn : Connected op)
    (answer : R → Ordering)
    (strict : ∀ r, answer r ≠ .eq → Around op r (fun s => answer s = answer r))
    (germs : ∀ r, answer r = .eq → Around op r (fun s => answer s = .eq))
    (a b : R) : answer a = answer b := by
  have locally (r : R) : Around op r (fun s => answer s = answer r) := by
    by_cases e : answer r = .eq
    · rw [e]
      exact germs r e
    · exact strict r e
  symm
  apply conn (fun x => answer x = answer a) _ _ a b rfl
  · intro x h
    obtain ⟨U,f,m,k⟩ := locally x
    exact ⟨U,f,m,fun s u => (k s u).trans h⟩
  · intro x h
    obtain ⟨U,f,m,k⟩ := locally x
    exact ⟨U,f,m,fun s u j => h ((k s u).symm.trans j)⟩
end Local
#print axioms altHigh
#print axioms nativeHigh
#print axioms splice
#print axioms sameTest
end High
