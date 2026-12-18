import Std

/- Selected abstract steps in Proof.md and Order.md. There is no axiom
   connecting these definitions to the graph compiler or the reducer. -/
namespace Projection
inductive Piece where
  | input (a m : Nat)
  | aux (b m : Nat)
  | pair (a m b : Nat)
  | kept (x y : Nat) (bound : x ≤ y)

def before : Piece → Nat
  | .input a m => a+m
  | .aux b _ => b
  | .pair a m b => a+m+b
  | .kept x _ _ => x

def after : Piece → Nat
  | .input a m => a+(1+m)
  | .aux b m => b+2*(1+m)
  | .pair a m b => a+(1+m)+b
  | .kept _ y _ => y

theorem pathBound (xs : List Piece) :
    (xs.map before).sum ≤ (xs.map after).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    cases x <;> simp only [before,after] <;> omega

/- An unrolled causal tree with one distinguished β event.
   Multiplicity is allowed. Each leaf occurrence of that first step
   vanishes when rebasing a pruned trace after its execution. -/
inductive Deps where
  | zero
  | first
  | splice (x y : Deps)
  | arc (principal : Deps)

def weight (rebased : Bool) : Deps → Nat
  | .zero => 0
  | .first => if rebased then 0 else 1
  | .splice x y => weight rebased x + weight rebased y
  | .arc w => 1 + weight rebased w

def occurs : Deps → Prop
  | .zero => False
  | .first => True
  | .splice x y => occurs x ∨ occurs y
  | .arc w => occurs w

theorem strictRebase (x : Deps) :
    weight true x ≤ weight false x ∧
      (occurs x → weight true x < weight false x) := by
  induction x with
  | zero | first => simp [weight, occurs]
  | splice x y hx hy =>
    simp only [weight, occurs]
    rcases hx with ⟨a,b⟩
    rcases hy with ⟨c,d⟩
    constructor
    · omega
    · intro h
      cases h with
      | inl h => have := b h; omega
      | inr h => have := d h; omega
  | arc x hx =>
    simp only [weight, occurs]
    exact ⟨Nat.add_le_add_left hx.1 _,fun h => Nat.add_lt_add_left (hx.2 h) _⟩

section Direction
variable {K : Type} {e f : K → K → Prop} {kernel : K → Prop}
inductive Path (e : K → K → Prop) : K → K → Prop
  | edge {a b} : e a b → Path e a b
  | more {a b c} : Path e a b → e b c → Path e a c

theorem projectPath (target : ∀ {x y}, e x y → kernel y)
    (project : ∀ {x y}, kernel x → e x y → f x y)
    {x y} (p : Path e x y) : kernel y ∧ (kernel x → Path f x y) := by
  induction p with
  | edge h => exact ⟨target h,fun k => .edge (project k h)⟩
  | more _ h ih => exact ⟨target h,fun k => .more (ih.2 k) (project ih.1 h)⟩

theorem projectCycle (target : ∀ {x y}, e x y → kernel y)
    (project : ∀ {x y}, kernel x → e x y → f x y)
    {x} (p : Path e x x) : Path f x x := by
  have q := projectPath (kernel := kernel) (e := e) (f := f) (@target) (@project) p
  exact q.2 q.1

theorem direction (acyclic : ∀ x, ¬ Path e x x) {p n}
    (known : Path e p n) (cases : p = n ∨ e p n ∨ e n p) : e p n := by
  rcases cases with h | h | h
  · subst n
    exact (acyclic p known).elim
  · exact h
  · exact (acyclic p (.more known h)).elim
end Direction

#print axioms pathBound
#print axioms strictRebase
#print axioms projectCycle
#print axioms direction
end Projection
