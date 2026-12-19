/- A slot-indexed left self-distributive alternative to the raw keys.
   This file proves algebraic facts, not correctness on all reachable nets. -/
namespace Directed
inductive Raw where
 | atom (i : Nat)
 | act (higher lower : Raw) (slot : Bool)
 deriving DecidableEq

def count : Raw → Nat
 | .atom _ => 1
 | .act a b _ => count a + count b + 1

theorem free_separates (h l t : Raw) (i j : Bool) :
    Raw.act h (.act l t i) j ≠ .act (.act h l j) (.act h t j) i := by
  intro he
  have eq := congrArg count he
  simp only [count] at eq
  omega

structure Group (G : Type) where
  op : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit : ∀ a, op one a = a
  other : ∀ a, op a one = a
  cancel : ∀ a, op (inv a) a = one
  reverse : ∀ a b, inv (op a b) = op (inv b) (inv a)

variable {G : Type} (r : Group G) (letter : Nat → Bool → G)
abbrev Key (G : Type) := Nat × G
def action (h l : Key G) (s : Bool) : Key G :=
  (l.1, r.op h.2 (r.op (letter h.1 s) (r.op (r.inv h.2) l.2)))

theorem self_distrib (h l t : Key G) (i j : Bool) :
    action r letter h (action r letter l t i) j =
    action r letter (action r letter h l j) (action r letter h t j) i := by
  let p := r.op h.2 (r.op (letter h.1 j) (r.inv h.2))
  have key (x : Key G) : action r letter h x j = (x.1, r.op p x.2) := by
    simp only [p, action, r.assoc]
  rw [key, key l, key t]
  have eq : r.op (r.inv p) (r.op p t.2) = t.2 := by
    rw [← r.assoc, r.cancel, r.unit]
  simp only [action, r.reverse, r.assoc, eq]

theorem necessary (op : Key G → Key G → Bool → Key G)
    (ctx : Key G → Key G) (injective : ∀ x y, ctx x = ctx y → x = y)
    (h l t : Key G)
    (matched : ctx (op h (op l t true) false) =
        ctx (op (op h l false) (op h t false) true)) :
    op h (op l t true) false = op (op h l false) (op h t false) true :=
  injective _ _ matched
end Directed
#print axioms Directed.free_separates
#print axioms Directed.self_distrib
