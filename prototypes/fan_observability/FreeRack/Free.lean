/- The graph of old components has partial outdegree one.
   Apply the same lemma on pairs of a component and a fiber value. -/
namespace FreeTerminal

variable {V : Type} {e : V → V → Prop}
def Functional (e : V → V → Prop) := ∀ ⦃u v w⦄, e u v → e u w → v = w
def Sink (e : V → V → Prop) (u : V) := ∀ v, ¬ e u v

inductive Toward (e : V → V → Prop) (s : V) : V → Prop
  | here : Toward e s s
  | step {u v} : e u v → Toward e s v → Toward e s u

inductive Walk (e : V → V → Prop) (s : V) : V → Prop
  | here : Walk e s s
  | forward {u v} : Walk e s u → e u v → Walk e s v
  | backward {u v} : Walk e s u → e v u → Walk e s v

theorem pointsToSink (func : Functional e) {s t : V}
    (sink : Sink e s) (walk : Walk e s t) : Toward e s t := by
  induction walk with
  | here => exact .here
  | backward _ h ih => exact .step h ih
  | forward _ h ih =>
    cases ih with
    | here => exact (sink _ h).elim
    | step h' rest =>
      rw [func h h']
      exact rest

theorem uniqueSink (func : Functional e) {s t : V}
    (first : Sink e s) (last : Sink e t) (walk : Walk e s t) : s = t := by
  cases pointsToSink func first walk with
  | here => rfl
  | step edge _ => exact (last _ edge).elim

/- Distinct old components may carry different fibers. An added edge
   acts on their coordinates. Its reverse is a backwards walk step. -/
variable {E : V → Type} (T : ∀ u v, e u v → E u → E v)

inductive Lift : (Sigma E) → (Sigma E) → Prop
  | send {u v : V} (h : e u v) (x : E u) : Lift ⟨u, x⟩ ⟨v, T u v h x⟩

theorem liftFunctional (func : Functional e) : Functional (Lift T) := by
  intro a b c h k
  cases h with
  | send f x =>
    cases k with
    | send g =>
      cases func f g
      rfl

theorem liftSink {s : V} (x : E s) (sink : Sink e s) :
    Sink (Lift T) ⟨s,x⟩ := by
  intro _ step
  cases step with
  | send h => exact sink _ h

theorem flatAtSink (func : Functional e) {s : V} (sink : Sink e s)
    {x y : E s} (walk : Walk (Lift T) ⟨s,x⟩ ⟨s,y⟩) : x = y := by
  have h := uniqueSink (liftFunctional T func) (liftSink T x sink)
    (liftSink T y sink) walk
  cases h
  rfl

#print axioms FreeTerminal.uniqueSink
#print axioms FreeTerminal.flatAtSink
end FreeTerminal
