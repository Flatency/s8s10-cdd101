/- A conditional pointwise proof for the eta ladder. No assumptions about origins. -/
namespace AltLadder

variable {A : Type}

structure Chamber (A : Type) where
  good : A → Prop
  J : A → A
  X : A → A
  Y : A → A
  lift : (A → A) → A → A
  lift_J : ∀ f x, lift f (J x) = J (f x)
  lifted : ∀ f x, good x → good (lift f x)
  close : ∀ x, good x → X (J (Y x)) = J x

/-- Cbar is C inverse. This is the actual five-operation wire, applied right to left. -/
def bridge (a : Chamber A) (F Cbar : A → A) (x : A) :=
  a.X (a.lift a.Y (a.lift (a.lift Cbar) (a.lift a.Y (a.lift F x))))

theorem firstAnn (a : Chamber A) (F Cbar : A → A) (z u : A)
    (hz : F z = u) (hu : a.good (a.Y u)) :
    bridge a F Cbar (a.J z) = a.J (a.lift Cbar (a.Y u)) := by
  simp only [bridge,a.lift_J,hz]
  exact a.close _ (a.lifted Cbar _ hu)

theorem returnArm (a : Chamber A) (F Cbar back : A → A) (z u : A)
    (hz : F z = u) (hu : a.good (a.Y u))
    (hi : ∀ x, back (bridge a F Cbar x) = x) :
    back (a.J (a.lift Cbar (a.Y u))) = a.J z := by
  rw [← firstAnn a F Cbar z u hz hu,hi]

/-- j=2 is the first paired level. R encodes the local fan transport J F_j⁻¹ W_j. -/
structure Ladder (A : Type) where
  m : Nat
  point : A → Prop
  D : Nat → A → A
  W : Nat → A → A
  R : Nat → A → A
  winj : ∀ j, 2 ≤ j → j ≤ m → ∀ x y, W j x = W j y → x = y
  dinj : ∀ j, 2 ≤ j → j < m → ∀ x y, D j x = D j y → x = y
  eta : ∀ j, 2 ≤ j → j < m → ∀ x, point x → W (j+1) (R j x) = D j x
  closed : ∀ j, 2 ≤ j → j < m → ∀ x, point x → point (R j x)
  seed : Bool → A
  start : ∀ t, point (seed t)
  split : seed false ≠ seed true

namespace Ladder
variable (a : Ladder A)

/-- H t k is the unweighted label at level 2+k. -/
def H (t : Bool) : Nat → A
  | 0 => a.seed t
  | k+1 => a.R (2+k) (H t k)

def V (t : Bool) (k : Nat) := a.W (2+k) (a.H t k)

theorem valid (t : Bool) (k : Nat) (hk : 2+k ≤ a.m) : a.point (a.H t k) := by
  induction k with
  | zero => exact a.start _
  | succ k ih =>
    exact a.closed (2+k) (by omega) (by omega) _ (ih (by omega))

theorem transport (t : Bool) (k : Nat) (hk : 2+k < a.m) :
    a.V t (k+1) = a.D (2+k) (a.H t k) :=
  a.eta _ (by omega) hk _ (a.valid _ _ (by omega))

theorem apart (k : Nat) (hk : 2+k ≤ a.m) :
    a.H false k ≠ a.H true k := by
  induction k with
  | zero => exact a.split
  | succ k ih =>
    intro same
    have h := congrArg (a.W (2+(k+1))) same
    change a.V false (k+1) = a.V true (k+1) at h
    rw [a.transport _ _ (by omega),a.transport _ _ (by omega)] at h
    exact ih (by omega) (a.dinj (2+k) (by omega) (by omega) _ _ h)

theorem decideH (k : Nat) (hk : 2+k ≤ a.m) (s t : Bool) :
    a.H s k = a.H t k ↔ s=t := by
  cases s <;> cases t <;> simp [a.apart k hk,Ne.symm (a.apart k hk)]

theorem decideV (k : Nat) (hk : 2+k ≤ a.m) (s t : Bool) :
    a.V s k = a.V t k ↔ s=t := by
  constructor
  · intro h
    exact (a.decideH k hk s t).mp (a.winj _ (by omega) hk _ _ h)
  · rintro rfl; rfl

end Ladder

/- Independent nontrivial witnesses for the two local sets of hypotheses.
   These are consistency checks, not an encoding of the actual wire model. -/
def natChamber : Chamber Nat where
  good x := 1 ≤ x
  J := Nat.succ
  X := Nat.pred
  Y := Nat.succ
  lift f
    | 0 => 0
    | n+1 => (f n).succ
  lift_J _ _ := rfl
  lifted := by
    intro f x h
    cases x with
    | zero => omega
    | succ x => exact Nat.succ_pos _
  close _ _ := rfl

def natLadder (depth : Nat) : Ladder Nat where
  m := depth
  point x := 1 ≤ x
  D _ := Nat.succ
  W _ := id
  R _ := Nat.succ
  winj _ _ _ _ _ h := h
  dinj _ _ _ _ _ h := Nat.succ.inj h
  eta _ _ _ _ _ := rfl
  closed _ _ _ _ _ := Nat.succ_pos _
  seed b := if b then 2 else 1
  start := by intro b; cases b <;> decide
  split := by decide
end AltLadder
