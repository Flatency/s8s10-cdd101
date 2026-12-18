/- Labeled random descent for local rewrites, on states taken modulo
   renaming of fresh identifiers and equality of the wire functions. -/
namespace Labeled
variable {S E : Type} {step : S → E → S → Prop} {ok : E → Prop}
variable {x y z u : S} {e : E} {n : Nat}

def Commuting (step : S → E → S → Prop) : Prop :=
  ∀ {x a b y z}, step x a y → step x b z →
    (a = b ∧ y = z) ∨ ∃ t, step y b t ∧ step z a t

def Normal (step : S → E → S → Prop) (z : S) :=
  ∀ {a y}, ¬ step z a y

inductive Run (step : S → E → S → Prop) (ok : E → Prop) : Nat → S → S → Prop
  | nil (x) : Run step ok 0 x x
  | cons {n x y z a} (s : step x a y) (good : ok a) (tail : Run step ok n y z) :
      Run step ok (n+1) x z

theorem commute_front (dd : Commuting step) (h : Run step ok n x z)
    (nf : Normal step z) (fire : step x e y) :
    ok e ∧ 0 < n ∧ Run step ok (n-1) y z := by
  induction h generalizing e y with
  | nil => exact (nf fire).elim
  | @cons k x w z a s good tail ih =>
    rcases dd s fire with ⟨rfl,rfl⟩ | ⟨t,st,yt⟩
    · exact ⟨good,Nat.succ_pos _,tail⟩
    obtain ⟨he,hk,h⟩ := ih nf st
    refine ⟨he,Nat.succ_pos _,?_⟩
    have aux := Run.cons yt good h
    rw [Nat.sub_add_cancel hk] at aux
    exact aux

theorem every_prefix (dd : Commuting step) (h : Run step ok n x z)
    (nf : Normal step z) {k} (any : Run step (fun _ => True) k x u) :
    k ≤ n ∧ Run step ok k x u ∧ Run step ok (n-k) u z := by
  induction any generalizing n with
  | nil => exact ⟨Nat.zero_le _,.nil _,h⟩
  | @cons k x y u a s _ tail ih =>
    obtain ⟨ha,hn,res⟩ := commute_front dd h nf s
    obtain ⟨hle,hs,hr⟩ := ih res
    rw [show n-1-k = n-(k+1) by omega] at hr
    exact ⟨by omega,.cons s ha hs,hr⟩

/-- Pointwise statement for the actual next redex at the end of a chosen prefix. -/
theorem every_next (dd : Commuting step) (h : Run step ok n x z)
    (nf : Normal step z) {k} (any : Run step (fun _ => True) k x u)
    (fire : step u e y) : ok e :=
  (commute_front dd (every_prefix dd h nf any).2.2 nf fire).1

theorem all_complete (dd : Commuting step) (h : Run step ok n x z)
    (nf : Normal step z) {k} (any : Run step (fun _ => True) k x u)
    (end' : Normal step u) : k = n ∧ u = z := by
  obtain ⟨hle,_,hr⟩ := every_prefix dd h nf any
  generalize he : n-k = t at hr
  cases hr with
  | nil => exact ⟨by omega,rfl⟩
  | cons s _ _ => exact (end' s).elim
end Labeled
