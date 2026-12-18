/- Semantics of a sparse order index. Each recorded pair is a fact, no
   meaning is inferred from the absence of a pair. No Mathlib required. -/
namespace BKIndex

variable {A : Type} [LT A]

structure Chart (A : Type) [LT A] where
  atI : Int → A
  lt : ∀ i j, atI i < atI j ↔ i < j
  below : ∀ x y z : A, x < y → y < z → x < z
  up : A → A
  high : ∀ i : Int, 0 ≤ i → up (atI i) = atI (i+2)
  half : up (atI (-2)) = atI 1

abbrev Table := Int → Int → Prop
def Known (p : Chart A) (f : A → A) (t : Table) : Prop :=
  ∀ ⦃i j⦄, t i j → f (p.atI i) = p.atI j
def Increasing (f : A → A) := ∀ x y, x < y → f x < f y
def Cat (t u : Table) : Table := fun i k => ∃ j, t i j ∧ u j k
def Inv (t : Table) : Table := fun i j => t j i
def Embed (i j : Int) : Prop := (0 ≤ i ∧ j = i+2) ∨ (i = -2 ∧ j = 1)
def Raise (t : Table) : Table := fun i j =>
  (i ≤ 0 ∧ i = j) ∨ (∃ a b, t a b ∧ Embed a i ∧ Embed b j)

variable {p : Chart A} {f g : A → A} {t u : Table} {i j : Int}

theorem weaken (h : Known p f t) (sub : ∀ i j, u i j → t i j) :
    Known p f u := fun _ _ e => h (sub _ _ e)
theorem cat (h : Known p f t) (k : Known p g u) :
    Known p (g ∘ f) (Cat t u) := by
  rintro i l ⟨j,a,b⟩
  exact (congrArg g (h a)).trans (k b)
theorem inv (h : Known p f t) (gf : ∀ x, g (f x) = x) :
    Known p g (Inv t) := by
  intro i j a
  exact (congrArg g (h a).symm).trans (gf _)

theorem embed (p : Chart A) (e : Embed i j) : p.up (p.atI i) = p.atI j := by
  rcases e with ⟨a,rfl⟩ | ⟨rfl,rfl⟩
  · exact p.high i a
  · exact p.half

theorem lift (h : Known p f t)
    (lo : ∀ i, i ≤ 0 → g (p.atI i) = p.atI i)
    (hi : ∀ x, g (p.up x) = p.up (f x)) : Known p g (Raise t) := by
  rintro i j (⟨a,rfl⟩ | ⟨x,y,e,b,c⟩)
  · exact lo _ a
  · rw [← embed p b,hi,h e,embed p c]

theorem before (h : Known p f t) (hf : Increasing f) (a : t i j)
    (hi : 0 < i) (hj : j ≤ 0) : f (p.atI 0) < p.atI 0 := by
  have e := hf _ _ ((p.lt 0 i).mpr hi)
  rw [h a] at e
  by_cases z : j = 0
  · exact z ▸ e
  · exact p.below _ _ _ e ((p.lt _ _).mpr (by omega))

theorem afterBase (h : Known p f t) (hf : Increasing f) (a : t i j)
    (hi : i < 0) (hj : 0 ≤ j) : p.atI 0 < f (p.atI 0) := by
  have e := hf _ _ ((p.lt i 0).mpr hi)
  rw [h a] at e
  by_cases z : j = 0
  · exact z ▸ e
  · exact p.below _ _ _ ((p.lt _ _).mpr (by omega)) e

theorem aligned {a b w binv : A → A}
    (h : Known p (binv ∘ w ∘ a) t) (e : t 0 0) (bb : ∀ x, b (binv x) = x) :
    w (a (p.atI 0)) = b (p.atI 0) :=
  (bb _).symm.trans (congrArg b (h e))

/-- A state-only machine that can recover every row bit from the cut
    implements an injection from the full table space to its states. -/
theorem separating {State : Type} {n : Nat}
    (save : (Fin n → Fin n → Bool) → State)
    (read : State → Fin n → Fin n → Bool)
    (ok : ∀ a i j, read (save a) i j = a i j)
    {a b} (eq : save a = save b) : a = b := by
  funext i j
  rw [← ok a i j,eq,ok]
end BKIndex

#print axioms BKIndex.cat
#print axioms BKIndex.lift
#print axioms BKIndex.before
#print axioms BKIndex.afterBase
#print axioms BKIndex.aligned
#print axioms BKIndex.separating
