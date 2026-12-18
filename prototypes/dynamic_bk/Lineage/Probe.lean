/- A delayed comparison in the D = λx.xx gadget.
   The carrier is the open positive half-line. "low" means strictly below 1.
   No topology or computability assumptions on the order isomorphism W. -/
namespace Lineage
variable {A : Type} [LT A]

structure Wire (A : Type) [LT A] where
  f : A → A
  r : A → A
  rf : ∀ x, r (f x) = x
  fr : ∀ x, f (r x) = x
  ord : ∀ x y, f x < f y ↔ x < y

structure Probe (A : Type) [LT A] (w : Wire A) where
  one : A
  j : A → A
  x0 : A → A
  t : A → A
  split : ∀ u, (∀ v, j v ≠ u) ∨ ∃ v, u = j v
  below : ∀ u, (∀ v, j v ≠ u) → ∀ v, u < j v
  inc : ∀ x y, j x < j y ↔ x < y
  inj : ∀ {x y}, j x = j y → x = y
  high : ∀ v, x0 (j v) = v ↔ ¬ v < one
  bridge : ∀ v, t (j v) = x0 (j (w.r v))

variable {w : Wire A} (d : Probe A w)

def mark := d.j (w.f d.one)
def returned (u : A) := d.j (w.f (d.t u))

theorem return_iff (u : A) : returned d u = u ↔ ¬ u < mark d := by
  cases d.split u with
  | inl h =>
    exact iff_of_false (h _) (fun g => g (d.below u h _))
  | inr h =>
    obtain ⟨v, rfl⟩ := h
    unfold returned mark
    rw [d.bridge, d.inc]
    have hx : v < w.f d.one ↔ w.r v < d.one := by
      rw [← w.ord (w.r v) d.one, w.fr]
    have hj : ∀ a b, d.j a = d.j b ↔ a = b :=
      fun _ _ => ⟨d.inj, congrArg d.j⟩
    have hw : ∀ a, w.f a = v ↔ a = w.r v := by
      intro a
      constructor
      · intro e
        rw [← e, w.rf]
      · intro e
        rw [e, w.fr]
    rw [hx, hj, hw, d.high]

theorem read_order (z : Wire A) (q : A) (tri : ∀ a b : A, ¬ a < b ↔ a = b ∨ b < a)
    (comm : z.f (mark d) ≠ q) :
    returned d (z.r q) = z.r q ↔ z.f (mark d) < q := by
  have hz : z.r q < mark d ↔ q < z.f (mark d) := by
    rw [← z.ord, z.fr]
  rw [return_iff, hz, tri, or_iff_right (Ne.symm comm)]
end Lineage

#print axioms Lineage.return_iff
#print axioms Lineage.read_order
