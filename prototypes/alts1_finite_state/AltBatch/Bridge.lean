import Eta

namespace Spine
variable {X : Type} [LE X] (M : World X)

/-- Y is the reverse deletion acting as J on the upper part of the address space. -/
theorem y_upper (x : X) (hx : M.hi x) : (M.beta one).r x = M.j x := by
  have h : (M.beta one).f (M.j x) = x := M.slide one x hx
  exact (congrArg (M.beta one).r h.symm).trans ((M.beta one).rf _)

/-- The L₂-Q wire before contraction. The concrete rope is
    rev(cat(cat(x,beta(C)),rev(F₁))). -/
def entry (c f : Wire X) :=
  back ((M.beta one ▷ M.beta c) ▷ back f)

theorem initial (o : X) (ho : M.hi o) (c f : Wire X) :
    (entry M c f).r (M.j o) = f.r ((M.beta c).f o) := by
  have h : (M.beta one).f (M.j o) = o := M.slide one o ho
  change f.r ((M.beta c).f ((M.beta one).f (M.j o))) = _
  rw [h]

theorem inverse_label {x : X} {w d f v : Wire X} (sq : Square M w d f v) (hx : M.hi x) :
    v.r (d.f x) = label M w f x := by
  rw [← sq.square x hx,Wire.rf]

theorem first_bridge {p : X} {w d f v : Wire X} (c : Wire X)
    (hw : High M w) (sq : Square M w d f v) (hp : M.hi p) :
    (M.beta (entry M c f)).f (v.r (d.f p)) =
      M.j ((M.beta c ▷ back w).r p) := by
  rw [inverse_label M sq hp]
  unfold label
  rw [M.slide _ _ (sq.ready p hp)]
  change (M.beta one).r ((M.beta c).r (f.f (f.r (w.f p)))) = M.j ((M.beta c).r (w.f p))
  rw [f.fr]
  exact y_upper M _ (M.safe c _ (hw _ hp))

theorem return_bridge {p : X} {w d f v : Wire X} (c : Wire X)
    (hw : High M w) (sq : Square M w d f v) (hp : M.hi p) :
    (M.beta (entry M c f)).r (M.j ((M.beta c ▷ back w).r p)) = v.r (d.f p) := by
  rw [← first_bridge M c hw sq hp,Wire.rf]

theorem first_split {p o : X} {w d f v : Wire X} (c : Wire X)
    (hc : ¬ M.hi ((M.beta c).f o)) (ho : M.hi o)
    (hw : High M w) (sq : Square M w d f v) (hp : M.hi p) :
    v.r (d.f p) ≠ M.j ((entry M c f).r (M.j o)) := by
  rw [inverse_label M sq hp,initial M o ho c f]
  intro h
  have eq : f.r (w.f p) = f.r ((M.beta c).f o) := M.ji h
  have h' := congrArg f.f eq
  rw [f.fr,f.fr] at h'
  exact hc (h' ▸ hw _ hp)

/-- Optional extra hypothesis for the late beta wires. -/
def highF : Chain X → Prop
  | .tip _ => True
  | .cell _ _ f t => High M f ∧ highF t

variable {M}
theorem highF_join {a b c : Chain X} {z : Wire X} (h : Join M a b z c)
    (ha : Good M a) (hb : Good M b) (fa : highF M a) (fb : highF M b) :
    highF M c := by
  induction h with
  | tips => exact True.intro
  | left => exact fa
  | right u v d f z t => exact ⟨high_join z ha fb.1,fb.2⟩
  | both u du fu v dv fv z tu tv c _ ih =>
    exact ⟨fa.1,ih hb.2.2 ha.2.2 fb.2 fa.2⟩

/- On [1,∞), an increasing w with w(1)≥1 has w(Jx)>1 for x≥1.
   'raised' is local to the relevant wire. World abstracts hi and
   does not specify that hi is the interval above a given o. -/
section LateBeta
variable {o : X} (ho : M.hi o)
include ho

theorem entry_late {f : Wire X} (c : Wire X) (hf : High M f)
    (raised : ∀ x, M.hi x → M.j x ≠ o) :
    (entry M c f).f o ≠ o := by
  change (M.beta one).r ((M.beta c).r (f.f o)) ≠ o
  have hs := M.safe c _ (hf o ho)
  rw [y_upper M _ hs]
  exact raised _ hs

/-- Covers Z₃ with g = T⁻¹ and Zⱼ, j ≥ 4 with g = id. -/
theorem step_late {f g w d v : Wire X} (b : Wire X)
    (hf : High M f) (hg : High M g) (sq : Square M w d f v)
    (raised : ∀ x, M.hi x → v.f (M.j x) ≠ o) :
    (f ▷ back (M.beta b) ▷ g ▷ d).f o ≠ o := by
  let x := g.f ((M.beta b).r (f.f o))
  have hx : M.hi x := hg _ (M.safe b _ (hf o ho))
  change d.f x ≠ o
  rw [← sq.square x hx]
  exact raised _ (sq.ready x hx)
end LateBeta
end Spine
