import Eta
/- Beta bits on the dyadic ray below the basepoint. No assumption about an
   arbitrary wire having a single slope over the whole unit interval. -/
namespace Spine
variable {X : Type} [LE X] {M : World X}

structure Ray (M : World X) where
  pt : Nat → X
  order : ∀ i j, pt i ≤ pt j ↔ j ≤ i
  yes : ∀ (z : Wire X), z.f (pt 0) ≤ pt 0 →
    ∀ i, (M.beta z).f (pt i) = z.f (pt (i+1))
  no : ∀ (z : Wire X), ¬z.f (pt 0) ≤ pt 0 →
    ∀ i, (M.beta z).f (pt i) = pt (i+1)

namespace Ray
variable (R : Ray M)
def Down (w : Wire X) (s : Nat) := ∀ i, w.f (R.pt i) = R.pt (i+s)
def Up (w : Wire X) (s : Nat) := R.Down (back w) s
def Neg (w : Wire X) := ∃ s, R.Up w s
def Fresh (z : Wire X) := ∃ s, 1 ≤ s ∧ R.Down (M.beta z) s
def TrueBit (z : Wire X) := z.f (R.pt 0) ≤ R.pt 0
def Bound (w d : Wire X) := ∃ p q, R.Up w p ∧ R.Up d q ∧ q ≤ p+1

def Balanced : Chain X → Prop
  | .tip w => R.Neg w
  | .cell w d f t => R.Bound w d ∧ R.Neg f ∧ Balanced t

variable {R} {w d u v z f : Wire X} {p q : Nat}

theorem down_cat (a : R.Down u p) (b : R.Down v q) : R.Down (u ▷ v) (p+q) := by
  intro i
  change v.f (u.f (R.pt i)) = _
  rw [a,b,Nat.add_assoc]

theorem up_cat (a : R.Up u p) (b : R.Up v q) : R.Up (u ▷ v) (p+q) := by
  rw [Nat.add_comm]
  exact down_cat b a

theorem mixed (a : R.Down u p) (b : R.Up v q) : R.TrueBit (u ▷ v) ↔ q ≤ p := by
  change v.f (u.f (R.pt 0)) ≤ R.pt 0 ↔ _
  have h := (back v).ord (v.f (u.f (R.pt 0))) (R.pt 0)
  rw [h]
  change v.r (v.f (u.f (R.pt 0))) ≤ v.r (R.pt 0) ↔ _
  rw [v.rf,a]
  have e : v.r (R.pt 0) = R.pt (0+q) := b 0
  rw [e,R.order,Nat.zero_add,Nat.zero_add]

theorem mixed_bridge (a : R.Down u p) (b : R.Up v q) :
    R.Down (M.beta (u ▷ v)) (1+(p-q)) := by
  by_cases h : q ≤ p
  · intro i
    rw [R.yes _ ((mixed a b).mpr h)]
    change v.f (u.f (R.pt (i+1))) = _
    rw [a]
    have eq : v.r (R.pt (i+(1+(p-q)))) = R.pt (i+1+p) := by
      change (back v).f _ = _
      rw [b,show i+(1+(p-q))+q=i+1+p by omega]
    rw [← eq,v.fr]
  · rw [show 1+(p-q)=1 by omega]
    exact R.no _ (fun e => h ((mixed a b).mp e))

theorem pure_up (a : R.Up z p) (h : 0 < p) : ¬ R.TrueBit z := by
  have e : R.Down one 0 := fun _ => rfl
  have m := mixed e a
  exact fun eq => (Nat.not_le_of_gt h) (m.mp eq)

theorem fresh_join (b : R.Fresh z) (a : R.Up v p) (c : R.Up u q) :
    ∃ s, p+q < s ∧ R.Up (joinW M z u v) s := by
  obtain ⟨k,hk,h⟩ := b
  have l : R.Up (back (M.beta z)) k := h
  exact ⟨p+k+q,by omega,up_cat (up_cat a l) c⟩

theorem nested (b : R.Fresh z) (a : R.Neg v) (c : R.Neg u) :
    ¬R.TrueBit (joinW M z u v) ∧ R.Fresh (joinW M z u v) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := c
  obtain ⟨s,hs,e⟩ := fresh_join b hp hq
  have late := pure_up e (by omega)
  exact ⟨late,1,by decide,R.no _ late⟩

theorem balanced_head {c : Chain X} (bc : R.Balanced c) : R.Neg (head c) := by
  cases c with
  | tip => exact bc
  | cell =>
    obtain ⟨p,_,a,_,_⟩ := bc.1
    exact ⟨p,a⟩

theorem extend_bound (b : R.Fresh z) (h : R.Bound v d) (a : R.Neg u) :
    R.Bound (joinW M z u v) d := by
  obtain ⟨p,q,hp,hq,le⟩ := h
  obtain ⟨k,hk⟩ := a
  obtain ⟨s,hs,e⟩ := fresh_join b hp hk
  exact ⟨s,q,e,hq,by omega⟩

theorem balanced_join {a b c : Chain X} (h : Join M a b z c)
    (ba : R.Balanced a) (bb : R.Balanced b) (bz : R.Fresh z) : R.Balanced c := by
  induction h with
  | tips u v z =>
    obtain ⟨p,hp⟩ := ba
    obtain ⟨q,hq⟩ := bb
    obtain ⟨s,_,hs⟩ := fresh_join bz hq hp
    exact ⟨s,hs⟩
  | left u d f v z t =>
    obtain ⟨⟨p,q,hp,hq,h⟩,hf,ht⟩ := ba
    obtain ⟨s,hs⟩ := bb
    obtain ⟨k,_,hk⟩ := bz
    have l : R.Up (back (M.beta z)) k := hk
    exact ⟨⟨_,_,up_cat (up_cat hs l) hp,up_cat (up_cat hs l) hq,by omega⟩,hf,ht⟩
  | right u v d f z t =>
    obtain ⟨h,⟨q,hq⟩,ht⟩ := bb
    have bd := extend_bound bz h (balanced_head ba)
    obtain ⟨p,hp⟩ := ba
    obtain ⟨s,_,hs⟩ := fresh_join bz hq hp
    exact ⟨bd,⟨s,hs⟩,ht⟩
  | both u du fu v dv fv z tu tv c sub ih =>
    obtain ⟨⟨p,q,hp,hq,_⟩,hf,ht⟩ := ba
    obtain ⟨h,hv,ht'⟩ := bb
    have hsub := (nested bz hv ⟨q,hq⟩).2
    exact ⟨extend_bound bz h ⟨p,hp⟩,hf,ih ht' ht hsub⟩

theorem tip_test (a : R.Down (M.beta z) 1) (b : R.Bound w d) :
    R.TrueBit (M.beta z ▷ back w ▷ d) := by
  obtain ⟨p,q,hp,hq,le⟩ := b
  exact (mixed (down_cat a hp) hq).mpr (by omega)
end Ray
end Spine
