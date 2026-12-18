/- Address algebra for the residual eta chain. No finiteness or complexity
   postulates. The only beta laws used in the composition proof are the
   one-sided laws in Spine.World. Wires compose in execution order. -/
namespace Spine
variable {X : Type} [LE X]
structure Wire (X : Type) [LE X] where
  f : X → X
  r : X → X
  rf : ∀ x, r (f x) = x
  fr : ∀ x, f (r x) = x
  ord : ∀ x y, x ≤ y ↔ f x ≤ f y

def one : Wire X := ⟨id,id,fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
def seqW (a b : Wire X) : Wire X :=
  ⟨b.f ∘ a.f, a.r ∘ b.r, by intro x; simp [a.rf,b.rf], by intro x; simp [a.fr,b.fr],
    fun x y => (a.ord x y).trans (b.ord _ _)⟩
def back (a : Wire X) : Wire X :=
  ⟨a.r,a.f,a.fr,a.rf,fun x y => by simpa only [a.fr] using (a.ord (a.r x) (a.r y)).symm⟩
infixl:65 " ▷ " => seqW

structure World (X : Type) [LE X] where
  hi : X → Prop
  j : X → X
  ji : ∀ {x y}, j x = j y → x = y
  jhi : ∀ x, hi (j x)
  beta : Wire X → Wire X
  safe : ∀ z x, hi x → hi ((beta z).r x)
  slide : ∀ z x, hi x → (beta z).f (j x) = z.f x

variable (M : World X)
def High (a : Wire X) := ∀ x, M.hi x → M.hi (a.f x)
def label (w f : Wire X) (x : X) := M.j (f.r (w.f x))

structure Square (w d f v : Wire X) : Prop where
  ready : ∀ x, M.hi x → M.hi (f.r (w.f x))
  square : ∀ x, M.hi x → v.f (label M w f x) = d.f x

inductive Chain (X : Type) [LE X]
  | tip (w : Wire X)
  | cell (w d f : Wire X) (tail : Chain X)
def head : Chain X → Wire X
  | .tip w | .cell w _ _ _ => w

def Good : Chain X → Prop
  | .tip w => High M w
  | .cell w d f t => High M w ∧ Square M w d f (head t) ∧ Good t

theorem good_head (t : Chain X) (h : Good M t) : High M (head t) := by
  cases t with
  | tip w => exact h
  | cell w d f t => exact h.1

def joinW (z u v : Wire X) := v ▷ back (M.beta z) ▷ u

/-- Unweighted topological cases for a beta-composition. The interior
    subproblem changes orientation on *every* step. -/
inductive Join : Chain X → Chain X → Wire X → Chain X → Prop
  | tips (u v z : Wire X) :
      Join (.tip u) (.tip v) z (.tip (joinW M z u v))
  | left (u d f v z : Wire X) (t : Chain X) :
      Join (.cell u d f t) (.tip v) z (.cell (joinW M z u v) (joinW M z d v) f t)
  | right (u v d f z : Wire X) (t : Chain X) :
      Join (.tip u) (.cell v d f t) z (.cell (joinW M z u v) d (joinW M z u f) t)
  | both (u du fu v dv fv z : Wire X) (tu tv c : Chain X)
      (sub : Join tv tu (joinW M z du fv) c) :
      Join (.cell u du fu tu) (.cell v dv fv tv) z
        (.cell (joinW M z u v) dv fu c)

variable {M}
theorem root {a b c : Chain X} {z : Wire X} (h : Join M a b z c) :
    head c = joinW M z (head a) (head b) := by cases h <;> rfl

theorem high_join {u v : Wire X} (z : Wire X) (hu : High M u) (hv : High M v) :
    High M (joinW M z u v) := fun x hx => hu _ (M.safe z _ (hv x hx))

theorem compose {a b c : Chain X} {z : Wire X} (h : Join M a b z c)
    (ha : Good M a) (hb : Good M b) : Good M c := by
  induction h with
  | tips u v z => exact high_join z ha hb
  | left u d f v z t =>
    obtain ⟨hu,s,ht⟩ := ha
    have hv : High M v := hb
    exact ⟨high_join z hu hv,⟨fun x hx => s.ready _ (M.safe z _ (hv x hx)),
        fun x hx => s.square _ (M.safe z _ (hv x hx))⟩,ht⟩
  | right u v d f z t =>
    obtain ⟨hv,s,ht⟩ := hb
    refine ⟨high_join z ha hv,⟨?_,?_⟩,ht⟩
    · intro x hx
      simp only [joinW,seqW,back,Function.comp_apply,u.rf,(M.beta z).fr]
      exact s.ready _ hx
    · intro x hx
      simp only [label,joinW,seqW,back,Function.comp_apply,u.rf,(M.beta z).fr]
      exact s.square _ hx
  | both u du fu v dv fv z tu tv c sub ih =>
    obtain ⟨hu,su,htu⟩ := ha
    obtain ⟨hv,sv,htv⟩ := hb
    refine ⟨high_join z hu hv,⟨fun x hx => su.ready _ (M.safe z _ (hv x hx)),?_⟩,ih htv htu⟩
    intro x hx
    let y := (M.beta z).r (v.f x)
    have hy : M.hi y := M.safe z _ (hv x hx)
    rw [root sub]
    change (head tv).f ((M.beta (joinW M z du fv)).r
      ((head tu).f (label M u fu y))) = dv.f x
    rw [su.square _ hy]
    have slide := M.slide (joinW M z du fv) _ (sv.ready _ hx)
    simp only [joinW,seqW,back,Function.comp_apply,fv.fr] at slide
    change (M.beta (joinW M z du fv)).f (label M v fv x) = du.f y at slide
    rw [← slide,Wire.rf,sv.square x hx]

theorem square_label {w d f v : Wire X} (s : Square M w d f v)
    (x : X) (hx : M.hi x) : v.r (d.f x) = label M w f x := by
  rw [← s.square x hx,Wire.rf]

theorem different {w f : Wire X} {x y : X} (h : x ≠ y) :
    label M w f x ≠ label M w f y := by
  intro e
  have a := congrArg f.f (M.ji e)
  rw [Wire.fr,Wire.fr] at a
  have b := congrArg w.r a
  rw [Wire.rf,Wire.rf] at b
  exact h b

theorem two_steps {w d f v g : Wire X} (s : Square M w d f v)
    (x : X) (hx : M.hi x) :
    M.j (g.r (d.f x)) = label M v g (label M w f x) := by
  change _ = M.j (g.r (v.f (label M w f x)))
  rw [s.square x hx]

structure Neutral (M : World X) (a b : Wire X) (c : Chain X) : Prop where
  good : Good M c
  reach : High M (back b)
  eq : ∀ x, M.hi x → (head c).f (M.j (b.r x)) = a.f x

theorem apply_arg {a b z : Wire X} {c : Chain X} (h : Neutral M a b c) :
    Neutral M (back (M.beta z) ▷ a) (b ▷ M.beta z) c := by
  exact ⟨h.good,fun _ hx => h.reach _ (M.safe z _ hx),fun _ hx => h.eq _ (M.safe z _ hx)⟩

theorem peel {w d f : Wire X} {t : Chain X}
    (h : Good M (.cell w d f t)) : Neutral M d (f ▷ back w) t :=
  ⟨h.2.2,h.2.1.ready,h.2.1.square⟩

theorem insert_at {p q a b : Wire X} {u v t : Chain X} (hp : High M p)
    (h : Neutral M a b u) (g : Join M u v (b ▷ q) t)
    {x y : X} (hx : M.hi x) (hy : (head v).f y = q.f (p.f x)) :
    (head t).f y = a.f (p.f x) := by
  have ht : M.hi (b.r (p.f x)) := h.reach _ (hp _ hx)
  have e := M.slide (b ▷ q) _ ht
  change _ = q.f (b.f (b.r (p.f x))) at e
  rw [Wire.fr] at e
  rw [root g]
  change (head u).f ((M.beta (b ▷ q)).r ((head v).f y)) = _
  rw [hy,← e,Wire.rf,h.eq _ (hp _ hx)]

theorem insert_head {p q a b d : Wire X} {u v t : Chain X} (hp : High M p)
    (h : Neutral M a b u) (old : Neutral M (p ▷ q) d v)
    (g : Join M u v (b ▷ q) t) : Neutral M (p ▷ a) d t :=
  ⟨compose g h.good old.good,old.reach,
    fun x hx => insert_at hp h g hx (old.eq x hx)⟩

theorem insert_inner {p q a b w f : Wire X} {u v t : Chain X} (hp : High M p)
    (h : Neutral M a b u) (old : Good M (.cell w (p ▷ q) f v))
    (g : Join M u v (b ▷ q) t) : Good M (.cell w (p ▷ a) f t) :=
  ⟨old.1,⟨old.2.1.ready,fun x hx => insert_at hp h g hx (old.2.1.square x hx)⟩,
    compose g h.good old.2.2⟩

/-- A copied closed eta chain aligned at all result wires. -/
def aligned (M : World X) : Chain X → X → X → Prop
  | .tip w, x,y => w.f x = y
  | .cell w d f t, x,y => w.f x = y ∧ aligned M t (M.j (f.r y)) (d.f x)

theorem sweep {t : Chain X} (h : Good M t) (x : X) (hx : M.hi x) :
    aligned M t x ((head t).f x) := by
  induction t generalizing x with
  | tip w => exact rfl
  | cell w d f t ih =>
    refine ⟨rfl,?_⟩
    rw [← h.2.1.square x hx]
    exact ih h.2.2 _ (M.jhi _)

theorem copy {a b : Wire X} {t : Chain X} (h : Neutral M a b t) (x : X) :
    aligned M t (M.j (b.r (M.j x))) (a.f (M.j x)) := by
  rw [← h.eq _ (M.jhi _)]
  exact sweep h.good _ (M.jhi _)

/-- Count the number of layers. -/
def height : Chain X → Nat
  | .tip _ => 1
  | .cell _ _ _ t => 1 + height t

theorem join_height {u v c : Chain X} {z : Wire X} (h : Join M u v z c) :
    height c = max (height u) (height v) := by
  induction h <;> simp_all only [height] <;> omega
