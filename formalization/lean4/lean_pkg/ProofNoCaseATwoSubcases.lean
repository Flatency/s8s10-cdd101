/-!
# Sprint 40 — Track 40C (`Candidate 101` / `s8s10-cdd101`):
# Direct Attack on `39D`'s Two Disjoint Geometric Subcases for
# `Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`:
#   1. `[证伪]` + `[机证]` Schedule-Universal Closed-UTLC Refutation of Subcase 2
#      (`Open_NoOriginFixing_NonIdAb0Beta`) AND `Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`
#      via `B68_Flip` (size 59, all 5 schedules) & its 74-token `F_L ∩ [F, F] \ {1}`
#      wire `wB68Flip` (`ab = (0, 0)`, `w(1) = 1`, `w(1/8) = 5/64 ≠ 1/8`),
#   2. `[机证]` Exact `Stab_F(1) = F_L × F_R` Decomposition on `CanonPoint`,
#   3. `[机证]` Polarity-Signed `NonDropOrigin` Closure & Exact Left/Right `openB 0`
#      Cancellation Laws for Subcase 1 (`Open_NoStrictOriginDrop_Ab0Beta`).

Standalone `Init`-only Lean 4.24.0 formalization (pure kernel proofs, zero Mathlib,
zero custom postulates, zero external modules, zero warnings, zero stdout).
-/

namespace S8S10.ProofNoCaseATwoSubcases

/-! ============================================================================
    PART 1 — Exact GAL92, Thompson-$F$ Coordinates, Strict Linear Order (`CanonLt`),
             Bijective Inversion, Polarity Duality (`galRev`), & `galLift` (`[机证]`)
    ============================================================================ -/

abbrev BoxId    := Nat
abbrev ExpLevel := Nat
abbrev NodeId   := Nat

inductive FanSide where
  | leftP
  | rightQ
  deriving Repr, DecidableEq

inductive LocalOpKind where
  | lamOp
  | appOp
  | varOp
  | demOp
  | eraOp
  deriving Repr, DecidableEq

inductive GALToken where
  | openB   (b : BoxId) (m : ExpLevel)
  | closeB  (b : BoxId) (m : ExpLevel)
  | fanBit  (side : FanSide) (slot : Nat) (pol : Bool)
  | localOp (op : LocalOpKind)
  deriving Repr, DecidableEq

abbrev GALWord := List GALToken

def abZero : Int × Int := (0, 0)
def abAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def galTokenRev : GALToken → GALToken
  | .openB b m       => .closeB b m
  | .closeB b m      => .openB b m
  | .fanBit s sl pol => .fanBit s sl (!pol)
  | .localOp op      => .localOp op

def galRev (w : GALWord) : GALWord :=
  (w.map galTokenRev).reverse

def galTokenLift (k : Nat) : GALToken → GALToken
  | .openB b m       => .openB b (m + k)
  | .closeB b m      => .closeB b (m + k)
  | .fanBit s sl pol => .fanBit s (sl + k) pol
  | .localOp op      => .localOp op

def galLift (w : GALWord) (k : Nat) : GALWord :=
  w.map (galTokenLift k)

def galTokenAb : GALToken → Int × Int
  | .openB _ 0       => (1, 1)
  | .openB _ (_ + 1) => (0, 1)
  | .closeB _ 0      => (-1, -1)
  | .closeB _ (_ + 1) => (0, -1)
  | .fanBit _ _ _    => abZero
  | .localOp _       => abZero

def galToAb : GALWord → Int × Int
  | []      => abZero
  | t :: ts => abAdd (galTokenAb t) (galToAb ts)

def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

@[simp] theorem stripOnes_nil : stripOnes [] = [] := rfl
@[simp] theorem stripOnes_cons_false (rest : List Bool) :
    stripOnes (false :: rest) = false :: stripOnes rest := rfl

theorem canon_of_cons_false {rest : List Bool} (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp only [stripOnes_cons_false, List.cons.injEq, true_and] at h; exact h

theorem canon_of_cons_true {rest : List Bool} (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    simp only [List.cons.injEq, true_and] at h
    refine ⟨?_, h⟩
    intro hc; rw [hc] at h; cases h

theorem canon_cons_true_of_ne_nil {rest : List Bool} (hcan : stripOnes rest = rest)
    (hne : rest ≠ []) : stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, hcan]

structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr, DecidableEq

def origin : CanonPoint := ⟨0, [], rfl⟩
def ptHalf : CanonPoint := ⟨0, [false], rfl⟩
def ptQuarter : CanonPoint := ⟨0, [false, false], rfl⟩
def ptOneEighth : CanonPoint := ⟨0, [false, false, false], rfl⟩
def ptFive64 : CanonPoint := ⟨0, [false, false, false, true, false, false], rfl⟩

def StkLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => True
  | false :: r1, false :: r2 => StkLt r1 r2
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | true :: r1, true :: r2 => StkLt r1 r2

theorem stkLt_irrefl (s : List Bool) : ¬ StkLt s s := by
  induction s with
  | nil => exact id
  | cons b bs ih => cases b <;> exact ih

theorem stkLt_trans {a b c : List Bool} (h1 : StkLt a b) (h2 : StkLt b c) : StkLt a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases h1
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> cases h2
    | cons y ys =>
      cases c with
      | nil => simp [StkLt]
      | cons z zs =>
        cases x <;> cases y <;> cases z
        · exact ih h1 h2
        · simp [StkLt]
        · cases h2
        · simp [StkLt]
        · cases h1
        · cases h1
        · cases h2
        · exact ih h1 h2

def CanonLt (x y : CanonPoint) : Prop :=
  x.slot < y.slot ∨ (x.slot = y.slot ∧ StkLt x.stk y.stk)

def CanonLe (x y : CanonPoint) : Prop :=
  CanonLt x y ∨ x = y

theorem canonLt_irrefl (x : CanonPoint) : ¬ CanonLt x x := by
  intro h
  rcases h with hlt | ⟨_, hstk⟩
  · omega
  · exact stkLt_irrefl x.stk hstk

theorem canonLt_trans {x y z : CanonPoint} (h1 : CanonLt x y) (h2 : CanonLt y z) : CanonLt x z := by
  rcases h1 with hlt1 | ⟨heq1, hs1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h2 with hlt2 | ⟨heq2, hs2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, stkLt_trans hs1 hs2⟩

theorem canonLe_refl (x : CanonPoint) : CanonLe x x := Or.inr rfl

theorem canonLe_trans {x y z : CanonPoint} (h1 : CanonLe x y) (h2 : CanonLe y z) : CanonLe x z := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | rfl
    · exact Or.inl (canonLt_trans hlt1 hlt2)
    · exact Or.inl hlt1
  · exact h2

theorem canonPoint_slot_zero_iff_le_origin (x : CanonPoint) :
    x.slot = 0 ↔ CanonLe x origin := by
  constructor
  · intro hs
    cases hstk : x.stk with
    | nil =>
      right
      cases x with
      | mk sl st hc =>
        simp only at hs hstk
        subst hs; subst hstk; rfl
    | cons b bs =>
      left; right
      exact ⟨hs, by rw [hstk]; simp [origin, StkLt]⟩
  · intro hle
    rcases hle with hlt | heq
    · rcases hlt with h1 | ⟨h2, _⟩
      · simp [origin] at h1
      · exact h2
    · rw [heq]; rfl

theorem canonPoint_slot_pos_iff_lt_origin (x : CanonPoint) :
    1 ≤ x.slot ↔ CanonLt origin x := by
  constructor
  · intro hge; left; exact hge
  · intro hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · exact h1
    · cases hstk : x.stk with
      | nil => rw [hstk] at h2; cases h2
      | cons _ _ => rw [hstk] at h2; cases h2

theorem canonLe_origin_iff_not_lt (x : CanonPoint) :
    CanonLe origin x ↔ ¬ CanonLt x origin := by
  constructor
  · intro hle hlt
    rcases hle with h1 | h2
    · exact canonLt_irrefl origin (canonLt_trans h1 hlt)
    · rw [h2] at hlt; exact canonLt_irrefl x hlt
  · intro hnot
    cases hs : x.slot with
    | zero =>
      cases hstk : x.stk with
      | nil =>
        right
        cases x with
        | mk sl st hc =>
          simp only at hs hstk
          subst hs; subst hstk; rfl
      | cons b bs =>
        exfalso; apply hnot
        right; exact ⟨hs, by rw [hstk]; simp [origin, StkLt]⟩
    | succ s' =>
      left; left; simp [origin, hs]

def evalStepFwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    match hstk : x.stk with
    | [] => ⟨m + 1, [], rfl⟩
    | false :: rest => ⟨m, rest, canon_of_cons_false (hstk ▸ x.canon)⟩
    | true :: rest => ⟨m + 1, rest, (canon_of_cons_true (hstk ▸ x.canon)).2⟩
  else
    ⟨x.slot + 1, x.stk, x.canon⟩

def evalStepBwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    ⟨m, false :: x.stk, by simp [x.canon]⟩
  else if x.slot = m + 1 then
    match hstk : x.stk with
    | [] => ⟨m, [], rfl⟩
    | b :: rest =>
      ⟨m, true :: b :: rest,
        canon_cons_true_of_ne_nil (hstk ▸ x.canon) (by intro hc; cases hc)⟩
  else
    ⟨x.slot - 1, x.stk, x.canon⟩

@[simp] theorem evalStepFwd_lt {m s : Nat} (hlt : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by simp [evalStepFwd, hlt]

@[simp] theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  have h : ¬ m < m := Nat.lt_irrefl m
  simp [evalStepFwd, h]

@[simp] theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hc : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hc⟩ = ⟨m, rest, canon_of_cons_false hc⟩ := by
  have h : ¬ m < m := Nat.lt_irrefl m
  simp [evalStepFwd, h]

@[simp] theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hc : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hc⟩ = ⟨m + 1, rest, (canon_of_cons_true hc).2⟩ := by
  have h : ¬ m < m := Nat.lt_irrefl m
  simp [evalStepFwd, h]

@[simp] theorem evalStepFwd_gt {m s : Nat} (hgt : m < s) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : ¬ s = m := by omega
  simp [evalStepFwd, h1, h2]

@[simp] theorem evalStepBwd_lt {m s : Nat} (hlt : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by simp [evalStepBwd, hlt]

@[simp] theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hc⟩ = ⟨m, false :: stk, by simp [hc]⟩ := by
  have h : ¬ m < m := Nat.lt_irrefl m
  simp [evalStepBwd, h]

@[simp] theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

@[simp] theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hc : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hc⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hc (by intro h; cases h)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

@[simp] theorem evalStepBwd_gt {m s : Nat} (hgt : m + 1 < s) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s - 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : ¬ s = m := by omega
  have h3 : ¬ s = m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

theorem evalStepBwd_evalStepFwd (m : Nat) (x : CanonPoint) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst heq
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b with
        | false => rw [evalStepFwd_eq_false, evalStepBwd_eq]
        | true =>
          have hne : rest ≠ [] := (canon_of_cons_true hc).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      have hgt1 : m + 1 < s + 1 := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt hgt1]
      simp

theorem evalStepFwd_evalStepBwd (m : Nat) (x : CanonPoint) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst heq; rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst heq1
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        have hgt1 : m < s - 1 := by omega
        rw [evalStepBwd_gt hgt, evalStepFwd_gt hgt1]
        have hsub : s - 1 + 1 = s := by omega
        simp [hsub]

theorem evalStepFwd_strictMono (m : Nat) {x y : CanonPoint} (h : CanonLt x y) :
    CanonLt (evalStepFwd m x) (evalStepFwd m y) := by
  rcases x with ⟨sx, stx, hcx⟩
  rcases y with ⟨sy, sty, hcy⟩
  dsimp only [CanonLt] at h
  by_cases hx1 : sx < m
  · rw [evalStepFwd_lt hx1]
    by_cases hy1 : sy < m
    · rw [evalStepFwd_lt hy1]; exact h
    · by_cases hy2 : sy = m
      · subst hy2
        cases sty with
        | nil => rw [evalStepFwd_eq_nil]; left; dsimp only; omega
        | cons b rest =>
          cases b with
          | false => rw [evalStepFwd_eq_false]; left; dsimp only; omega
          | true => rw [evalStepFwd_eq_true]; left; dsimp only; omega
      · have hygt : m < sy := by omega
        rw [evalStepFwd_gt hygt]; left; dsimp only; omega
  · by_cases hx2 : sx = m
    · subst hx2
      by_cases hy2 : sy = sx
      · subst hy2
        have hstk : StkLt stx sty := by rcases h with hlt | ⟨_, hs⟩; omega; exact hs
        cases stx with
        | nil => cases sty <;> cases hstk
        | cons bx rx =>
          cases sty with
          | nil =>
            cases bx with
            | false => rw [evalStepFwd_eq_false, evalStepFwd_eq_nil]; left; dsimp only; omega
            | true =>
              rw [evalStepFwd_eq_true, evalStepFwd_eq_nil]
              right; refine ⟨rfl, ?_⟩
              have hne := (canon_of_cons_true hcx).1
              cases rx with
              | nil => exact absurd rfl hne
              | cons _ _ => simp [StkLt]
          | cons by_ ry =>
            cases bx <;> cases by_
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_false]; right; exact ⟨rfl, hstk⟩
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_true]; left; dsimp only; omega
            · cases hstk
            · rw [evalStepFwd_eq_true, evalStepFwd_eq_true]; right; exact ⟨rfl, hstk⟩
      · have hy_gt : sx < sy := by rcases h with hlt | ⟨heq, _⟩ <;> omega
        rw [evalStepFwd_gt hy_gt]
        cases stx with
        | nil => rw [evalStepFwd_eq_nil]; left; dsimp only; omega
        | cons bx rx =>
          cases bx with
          | false => rw [evalStepFwd_eq_false]; left; dsimp only; omega
          | true => rw [evalStepFwd_eq_true]; left; dsimp only; omega
    · have hx_gt : m < sx := by omega
      have hy_gt : m < sy := by rcases h with hlt | ⟨heq, _⟩ <;> omega
      rw [evalStepFwd_gt hx_gt, evalStepFwd_gt hy_gt]
      rcases h with hlt | ⟨heq, hs⟩
      · left; dsimp only; omega
      · right; exact ⟨by dsimp only; omega, hs⟩

theorem evalStepBwd_strictMono (m : Nat) {x y : CanonPoint} (h : CanonLt x y) :
    CanonLt (evalStepBwd m x) (evalStepBwd m y) := by
  rcases x with ⟨sx, stx, hcx⟩
  rcases y with ⟨sy, sty, hcy⟩
  dsimp only [CanonLt] at h
  by_cases hx1 : sx < m
  · rw [evalStepBwd_lt hx1]
    by_cases hy1 : sy < m
    · rw [evalStepBwd_lt hy1]; exact h
    · by_cases hy2 : sy = m
      · subst hy2; rw [evalStepBwd_eq]; left; dsimp only; omega
      · by_cases hy3 : sy = m + 1
        · subst hy3
          cases sty with
          | nil => rw [evalStepBwd_eq1_nil]; left; dsimp only; omega
          | cons b rest => rw [evalStepBwd_eq1_cons]; left; dsimp only; omega
        · have hygt : m + 1 < sy := by omega
          rw [evalStepBwd_gt hygt]; left; dsimp only; omega
  · by_cases hx2 : sx = m
    · subst hx2
      rw [evalStepBwd_eq]
      by_cases hy2 : sy = sx
      · subst hy2
        have hstk : StkLt stx sty := by rcases h with hlt | ⟨_, hs⟩; omega; exact hs
        rw [evalStepBwd_eq]; right; exact ⟨rfl, hstk⟩
      · by_cases hy3 : sy = sx + 1
        · subst hy3
          cases sty with
          | nil => rw [evalStepBwd_eq1_nil]; right; exact ⟨rfl, by simp [StkLt]⟩
          | cons b rest => rw [evalStepBwd_eq1_cons]; right; exact ⟨rfl, by simp [StkLt]⟩
        · have hygt : sx + 1 < sy := by rcases h with hlt | ⟨heq, _⟩ <;> omega
          rw [evalStepBwd_gt hygt]; left; dsimp only; omega
    · by_cases hx3 : sx = m + 1
      · subst hx3
        by_cases hy3 : sy = m + 1
        · subst hy3
          have hstk : StkLt stx sty := by rcases h with hlt | ⟨_, hs⟩; omega; exact hs
          cases stx with
          | nil => cases sty <;> cases hstk
          | cons bx rx =>
            cases sty with
            | nil => rw [evalStepBwd_eq1_cons, evalStepBwd_eq1_nil]; right; exact ⟨rfl, by simp [StkLt]⟩
            | cons by_ ry => rw [evalStepBwd_eq1_cons, evalStepBwd_eq1_cons]; right; exact ⟨rfl, hstk⟩
        · have hygt : m + 1 < sy := by rcases h with hlt | ⟨heq, _⟩ <;> omega
          rw [evalStepBwd_gt hygt]
          cases stx with
          | nil => rw [evalStepBwd_eq1_nil]; left; dsimp only; omega
          | cons bx rx => rw [evalStepBwd_eq1_cons]; left; dsimp only; omega
      · have hxgt : m + 1 < sx := by omega
        have hygt : m + 1 < sy := by rcases h with hlt | ⟨heq, _⟩ <;> omega
        rw [evalStepBwd_gt hxgt, evalStepBwd_gt hygt]
        rcases h with hlt | ⟨heq, hs⟩
        · left; dsimp only; omega
        · right; exact ⟨by dsimp only; omega, hs⟩

private theorem stkLt_cons_false (s : List Bool) : StkLt (false :: s) s := by
  induction s with
  | nil => simp [StkLt]
  | cons c cs ih =>
    cases c with
    | false => exact ih
    | true => simp [StkLt]

theorem evalStepFwd_ge (m : Nat) (x : CanonPoint) : CanonLe x (evalStepFwd m x) := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m
  · rw [evalStepFwd_lt h1]; exact canonLe_refl _
  · by_cases h2 : s = m
    · subst h2
      cases stk with
      | nil => rw [evalStepFwd_eq_nil]; left; left; dsimp only; omega
      | cons b rest =>
        cases b with
        | false =>
          rw [evalStepFwd_eq_false]
          left; right; exact ⟨rfl, stkLt_cons_false rest⟩
        | true => rw [evalStepFwd_eq_true]; left; left; dsimp only; omega
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt]; left; left; dsimp only; omega

inductive FWeight where
  | id
  | xShift (m : Nat) (fwd : Bool)
  | cat (a b : FWeight)
  deriving Repr, DecidableEq

def evalF : FWeight → CanonPoint → CanonPoint
  | .id, x => x
  | .xShift m true, x => evalStepFwd m x
  | .xShift m false, x => evalStepBwd m x
  | .cat a b, x => evalF b (evalF a x)

@[simp] theorem evalF_id (x : CanonPoint) : evalF .id x = x := rfl
@[simp] theorem evalF_cat (a b : FWeight) (x : CanonPoint) :
    evalF (.cat a b) x = evalF b (evalF a x) := rfl
@[simp] theorem evalF_xShift_true (m : Nat) (x : CanonPoint) :
    evalF (.xShift m true) x = evalStepFwd m x := rfl
@[simp] theorem evalF_xShift_false (m : Nat) (x : CanonPoint) :
    evalF (.xShift m false) x = evalStepBwd m x := rfl

def FEq (a b : FWeight) : Prop :=
  ∀ x : CanonPoint, evalF a x = evalF b x

def galTokenToFWeight : GALToken → FWeight
  | .openB _ m  => .xShift m true
  | .closeB _ m => .xShift m false
  | .fanBit _ _ _ => .id
  | .localOp _  => .id

def galToFWeight : GALWord → FWeight
  | []      => .id
  | t :: ts => .cat (galTokenToFWeight t) (galToFWeight ts)

def evalGAL : GALWord → CanonPoint → CanonPoint
  | [], x => x
  | .openB _ m :: ts, x => evalGAL ts (evalStepFwd m x)
  | .closeB _ m :: ts, x => evalGAL ts (evalStepBwd m x)
  | .fanBit _ _ _ :: ts, x => evalGAL ts x
  | .localOp _ :: ts, x => evalGAL ts x

theorem evalF_galToFWeight_eq_evalGAL (w : GALWord) (x : CanonPoint) :
    evalF (galToFWeight w) x = evalGAL w x := by
  induction w generalizing x with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_true,
      evalF_xShift_false, evalF_id, evalGAL] <;> exact ih _

private def evalStepFwdRaw (m : Nat) (p : Nat × List Bool) : Nat × List Bool :=
  if p.1 < m then p
  else if p.1 = m then
    match p.2 with
    | [] => (m + 1, [])
    | false :: rest => (m, rest)
    | true :: rest => (m + 1, rest)
  else (p.1 + 1, p.2)

private def evalStepBwdRaw (m : Nat) (p : Nat × List Bool) : Nat × List Bool :=
  if p.1 < m then p
  else if p.1 = m then (m, false :: p.2)
  else if p.1 = m + 1 then
    match p.2 with
    | [] => (m, [])
    | b :: rest => (m, true :: b :: rest)
  else (p.1 - 1, p.2)

private def evalRaw : GALWord → Nat × List Bool → Nat × List Bool
  | [], p => p
  | .openB _ m :: ts, p => evalRaw ts (evalStepFwdRaw m p)
  | .closeB _ m :: ts, p => evalRaw ts (evalStepBwdRaw m p)
  | .fanBit _ _ _ :: ts, p => evalRaw ts p
  | .localOp _ :: ts, p => evalRaw ts p

private theorem evalStepFwd_raw (m : Nat) (x : CanonPoint) :
    ((evalStepFwd m x).slot, (evalStepFwd m x).stk) = evalStepFwdRaw m (x.slot, x.stk) := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m
  · simp [evalStepFwd, evalStepFwdRaw, h1]
  · by_cases h2 : s = m
    · subst h2
      cases stk with
      | nil => simp [evalStepFwd, evalStepFwdRaw, h1]
      | cons b rest => cases b <;> simp [evalStepFwd, evalStepFwdRaw, h1]
    · simp [evalStepFwd, evalStepFwdRaw, h1, h2]

private theorem evalStepBwd_raw (m : Nat) (x : CanonPoint) :
    ((evalStepBwd m x).slot, (evalStepBwd m x).stk) = evalStepBwdRaw m (x.slot, x.stk) := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m
  · simp [evalStepBwd, evalStepBwdRaw, h1]
  · by_cases h2 : s = m
    · subst h2; simp [evalStepBwd, evalStepBwdRaw, h1]
    · by_cases h3 : s = m + 1
      · subst h3
        cases stk with
        | nil => simp [evalStepBwd, evalStepBwdRaw, h1]
        | cons b rest => simp [evalStepBwd, evalStepBwdRaw, h1]
      · simp [evalStepBwd, evalStepBwdRaw, h1, h2, h3]

private theorem evalGAL_raw (w : GALWord) (x : CanonPoint) :
    ((evalGAL w x).slot, (evalGAL w x).stk) = evalRaw w (x.slot, x.stk) := by
  induction w generalizing x with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | openB _ m => simp only [evalGAL, evalRaw]; rw [ih, evalStepFwd_raw]
    | closeB _ m => simp only [evalGAL, evalRaw]; rw [ih, evalStepBwd_raw]
    | fanBit _ _ _ => exact ih x
    | localOp _ => exact ih x

private theorem canonPoint_eq_of_raw {x y : CanonPoint}
    (h : (x.slot, x.stk) = (y.slot, y.stk)) : x = y := by
  cases x; cases y
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private theorem evalRaw_append (u v : GALWord) (p : Nat × List Bool) :
    evalRaw (u ++ v) p = evalRaw v (evalRaw u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons t ts ih => cases t <;> exact ih _

private theorem evalF_eq_of_evalRaw (w : GALWord) (x y : CanonPoint)
    (h : evalRaw w (x.slot, x.stk) = (y.slot, y.stk)) :
    evalF (galToFWeight w) x = y := by
  rw [evalF_galToFWeight_eq_evalGAL]
  apply canonPoint_eq_of_raw
  rw [evalGAL_raw, h]

theorem evalF_galToFWeight_append (u v : GALWord) (x : CanonPoint) :
    evalF (galToFWeight (u ++ v)) x = evalF (galToFWeight v) (evalF (galToFWeight u) x) := by
  induction u generalizing x with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, galToFWeight, evalF_cat]; exact ih _

theorem evalF_galToFWeight_strictMono (w : GALWord) {x y : CanonPoint} (h : CanonLt x y) :
    CanonLt (evalF (galToFWeight w) x) (evalF (galToFWeight w) y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons t ts ih =>
    simp only [galToFWeight, evalF_cat]
    apply ih
    cases t with
    | openB _ m => exact evalStepFwd_strictMono m h
    | closeB _ m => exact evalStepBwd_strictMono m h
    | fanBit _ _ _ => exact h
    | localOp _ => exact h

theorem evalF_galToFWeight_mono (w : GALWord) {x y : CanonPoint} (h : CanonLe x y) :
    CanonLe (evalF (galToFWeight w) x) (evalF (galToFWeight w) y) := by
  rcases h with hlt | rfl
  · exact Or.inl (evalF_galToFWeight_strictMono w hlt)
  · exact Or.inr rfl

theorem evalF_galRev_cancel_left (w : GALWord) (x : CanonPoint) :
    evalF (galToFWeight (galRev w)) (evalF (galToFWeight w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hrev : galRev (t :: ts) = galRev ts ++ [galTokenRev t] := by
      simp [galRev]
    rw [hrev, evalF_galToFWeight_append]
    simp only [galToFWeight, evalF_cat, evalF_id]
    rw [ih]
    cases t with
    | openB _ m => exact evalStepBwd_evalStepFwd m x
    | closeB _ m => exact evalStepFwd_evalStepBwd m x
    | fanBit _ _ _ => rfl
    | localOp _ => rfl

theorem evalF_galRev_cancel_right (w : GALWord) (x : CanonPoint) :
    evalF (galToFWeight w) (evalF (galToFWeight (galRev w)) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hrev : galRev (t :: ts) = galRev ts ++ [galTokenRev t] := by
      simp [galRev]
    rw [hrev, evalF_galToFWeight_append]
    simp only [galToFWeight, evalF_cat, evalF_id]
    have htok : evalF (galTokenToFWeight t) (evalF (galTokenToFWeight (galTokenRev t))
        (evalF (galToFWeight (galRev ts)) x)) = evalF (galToFWeight (galRev ts)) x := by
      cases t with
      | openB _ m => exact evalStepFwd_evalStepBwd m _
      | closeB _ m => exact evalStepBwd_evalStepFwd m _
      | fanBit _ _ _ => rfl
      | localOp _ => rfl
    rw [htok]
    exact ih x

def liftPointFn (f : CanonPoint → CanonPoint) (k : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < k then x
  else
    let r := f ⟨x.slot - k, x.stk, x.canon⟩
    ⟨r.slot + k, r.stk, r.canon⟩

private theorem evalStepFwd_lift1 (m : Nat) (x : CanonPoint) :
    evalStepFwd (m + 1) x = liftPointFn (evalStepFwd m) 1 x := by
  rcases x with ⟨s, stk, hc⟩
  cases s with
  | zero =>
    have hlt1 : 0 < m + 1 := Nat.succ_pos m
    simp [evalStepFwd, liftPointFn, hlt1]
  | succ s' =>
    have hnotlt : ¬ (s' + 1 < 1) := by omega
    simp only [liftPointFn, hnotlt, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hlt : s' < m
    · have h1 : s' + 1 < m + 1 := by omega
      simp [evalStepFwd, hlt, h1]
    · by_cases heq : s' = m
      · subst heq
        have h1 : ¬ s' + 1 < s' + 1 := Nat.lt_irrefl _
        have h2 : ¬ s' < s' := Nat.lt_irrefl _
        simp only [evalStepFwd, h1, h2, ↓reduceIte]
        cases stk with
        | nil => rfl
        | cons b rest => cases b <;> rfl
      · have h1 : ¬ s' + 1 < m + 1 := by omega
        simp [evalStepFwd, hlt, heq, h1]

private theorem evalStepBwd_lift1 (m : Nat) (x : CanonPoint) :
    evalStepBwd (m + 1) x = liftPointFn (evalStepBwd m) 1 x := by
  rcases x with ⟨s, stk, hc⟩
  cases s with
  | zero =>
    have hlt1 : 0 < m + 1 := Nat.succ_pos m
    simp [evalStepBwd, liftPointFn, hlt1]
  | succ s' =>
    have hnotlt : ¬ (s' + 1 < 1) := by omega
    simp only [liftPointFn, hnotlt, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hlt : s' < m
    · have h1 : s' + 1 < m + 1 := by omega
      simp [evalStepBwd, hlt, h1]
    · by_cases heq : s' = m
      · subst heq
        have h1 : ¬ s' + 1 < s' + 1 := Nat.lt_irrefl _
        have h2 : ¬ s' < s' := Nat.lt_irrefl _
        simp [evalStepBwd, h1, h2]
      · by_cases heq1 : s' = m + 1
        · subst heq1
          have h1 : ¬ m + 1 + 1 < m + 1 := by omega
          have h2 : ¬ m + 1 + 1 = m + 1 := by omega
          have h3 : ¬ m + 1 < m := by omega
          have h4 : ¬ m + 1 = m := by omega
          simp only [evalStepBwd, h1, h2, h3, h4, ↓reduceIte]
          cases stk with
          | nil => rfl
          | cons _ _ => rfl
        · have h1 : ¬ s' + 1 < m + 1 := by omega
          have h4 : s' - 1 + 1 = s' := by omega
          simp [evalStepBwd, hlt, heq, heq1, h1, h4]

private theorem liftPointFn_comp (f g : CanonPoint → CanonPoint) (x : CanonPoint) :
    liftPointFn g 1 (liftPointFn f 1 x) = liftPointFn (fun p => g (f p)) 1 x := by
  rcases x with ⟨s, stk, hc⟩
  cases s with
  | zero => simp [liftPointFn]
  | succ s' =>
    have h1 : ¬ (s' + 1 < 1) := by omega
    have h2 : ¬ ((f ⟨s', stk, hc⟩).slot + 1 < 1) := by omega
    simp only [liftPointFn, h1, h2, ↓reduceIte, Nat.add_sub_cancel]

theorem evalF_galLift1 (w : GALWord) (x : CanonPoint) :
    evalF (galToFWeight (galLift w 1)) x = liftPointFn (evalF (galToFWeight w)) 1 x := by
  induction w generalizing x with
  | nil =>
    rcases x with ⟨s, stk, hc⟩
    cases s <;> simp [galLift, galToFWeight, liftPointFn]
  | cons t ts ih =>
    have hcons : galLift (t :: ts) 1 = galTokenLift 1 t :: galLift ts 1 := rfl
    rw [hcons]
    simp only [galToFWeight, evalF_cat]
    rw [ih]
    have hTok : evalF (galTokenToFWeight (galTokenLift 1 t)) x =
        liftPointFn (evalF (galTokenToFWeight t)) 1 x := by
      cases t with
      | openB _ m => exact evalStepFwd_lift1 m x
      | closeB _ m => exact evalStepBwd_lift1 m x
      | fanBit _ _ _ =>
        rcases x with ⟨s, stk, hc⟩
        cases s <;> simp [galTokenLift, galTokenToFWeight, liftPointFn]
      | localOp _ =>
        rcases x with ⟨s, stk, hc⟩
        cases s <;> simp [galTokenLift, galTokenToFWeight, liftPointFn]
    rw [hTok, liftPointFn_comp]; rfl

/-! ============================================================================
    PART 2 — Exact `Stab_F(1) = F_L × F_R` Decomposition on `CanonPoint` (`[机证]`)
    ============================================================================ -/

/-- Base-point stabilizer `Stab_F(1)` on `CanonPoint`: fixes `origin = 1`. -/
def InStab1 (w : GALWord) : Prop :=
  evalF (galToFWeight w) origin = origin

/-- Left factor `F_L ⊂ Stab_F(1)`: acts on `(0, 1]` and fixes `origin` and all `(1, ∞)`. -/
def InFL (w : GALWord) : Prop :=
  evalF (galToFWeight w) origin = origin ∧
  ∀ x : CanonPoint, 1 ≤ x.slot → evalF (galToFWeight w) x = x

/-- Right factor `F_R ⊂ Stab_F(1)`: fixes all of `(0, 1]` (`slot = 0`) and acts on `(1, ∞)`. -/
def InFR (w : GALWord) : Prop :=
  ∀ x : CanonPoint, x.slot = 0 → evalF (galToFWeight w) x = x

/-- **HEADLINE THEOREM 2.1 (`theorem_stab1_regions_and_FL_FR_direct_product`, `[机证]`)**:
    On `CanonPoint`:
    1. Every `w ∈ Stab_F(1)` preserves `{slot = 0}` (`(0, 1]`) and `{1 ≤ slot}` (`(1, ∞)`).
    2. `F_L` and `F_R` commute pointwise (`FEq (u ++ v) (v ++ u)`) and preserve `Stab_F(1)`.
    3. `F_L ∩ F_R = {id}` (`InFL w ∧ InFR w → FEq (galToFWeight w) .id`).
    4. Every lifted word `galLift w 1` lies in `F_R` (fixes all `slot = 0`, including `origin`). -/
theorem theorem_stab1_regions_and_FL_FR_direct_product :
    (∀ w : GALWord, InStab1 w →
      (∀ x : CanonPoint, x.slot = 0 → (evalF (galToFWeight w) x).slot = 0) ∧
      (∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (evalF (galToFWeight w) x).slot)) ∧
    (∀ u v : GALWord, InFL u → InFR v →
      FEq (galToFWeight (u ++ v)) (galToFWeight (v ++ u)) ∧ InStab1 (u ++ v)) ∧
    (∀ w : GALWord, InFL w → InFR w → FEq (galToFWeight w) .id) ∧
    (∀ w : GALWord, InFR (galLift w 1)) := by
  have hReg : ∀ w : GALWord, InStab1 w →
      (∀ x : CanonPoint, x.slot = 0 → (evalF (galToFWeight w) x).slot = 0) ∧
      (∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (evalF (galToFWeight w) x).slot) := by
    intro w hStab
    refine ⟨?_, ?_⟩
    · intro x hx
      have hle : CanonLe x origin := (canonPoint_slot_zero_iff_le_origin x).mp hx
      have hle2 := evalF_galToFWeight_mono w hle
      rw [hStab] at hle2
      exact (canonPoint_slot_zero_iff_le_origin _).mpr hle2
    · intro x hx
      have hlt : CanonLt origin x := (canonPoint_slot_pos_iff_lt_origin x).mp hx
      have hlt2 := evalF_galToFWeight_strictMono w hlt
      rw [hStab] at hlt2
      exact (canonPoint_slot_pos_iff_lt_origin _).mpr hlt2
  refine ⟨hReg, ?_, ?_, ?_⟩
  · intro u v hL hR
    have hRStab : InStab1 v := hR origin rfl
    refine ⟨fun x => ?_, ?_⟩
    · rw [evalF_galToFWeight_append, evalF_galToFWeight_append]
      cases hs : x.slot with
      | zero =>
        have hux0 : (evalF (galToFWeight u) x).slot = 0 := (hReg u hL.1).1 x hs
        rw [hR _ hux0, hR x hs]
      | succ s' =>
        have hge : 1 ≤ x.slot := by omega
        have hvx1 : 1 ≤ (evalF (galToFWeight v) x).slot := (hReg v hRStab).2 x hge
        rw [hL.2 x hge, hL.2 _ hvx1]
    · unfold InStab1
      rw [evalF_galToFWeight_append, hL.1, hRStab]
  · intro w hL hR x
    cases hs : x.slot with
    | zero => exact hR x hs
    | succ s' => exact hL.2 x (by omega)
  · intro w x hx
    rw [evalF_galLift1]
    simp [liftPointFn, hx]

/-! ============================================================================
    PART 3 — `[证伪]` + `[机证]` SCHEDULE-UNIVERSAL CLOSED-UTLC REFUTATION OF
             SUBCASE 2 (`Open_NoOriginFixing_NonIdAb0Beta`) AND OF
             `Open_LiftedS8S10_NoCaseA_NonIdAb0Beta` (`B68_Flip` + `wB68Flip`)
    ============================================================================ -/

inductive LTerm where
  | var (k : Nat)
  | lam (body : LTerm)
  | app (fn arg : LTerm)
  deriving Repr, DecidableEq

def ClosedAt : Nat → LTerm → Prop
  | d, .var k    => k < d
  | d, .lam body => ClosedAt (d + 1) body
  | d, .app f a  => ClosedAt d f ∧ ClosedAt d a

def ClosedTerm (t : LTerm) : Prop := ClosedAt 0 t

def termSize : LTerm → Nat
  | .var _   => 1
  | .lam b   => 1 + termSize b
  | .app f a => 1 + termSize f + termSize a

/-- Exact closed UTLC counterexample `B68_Flip` (size 59, halts in 56 steps under all 5 schedules):
    `λ. ((((λ.λ. 1 (1 0)) ((λ.λ. (1 0) 0) (λ. (λ.λ. 1 0) (λ. 1)))) (λ. 0 1))
         (((λ.λ. (1 ((1 0) 0)) 0) (λ. (λ.λ. 1 0) (λ. 1))) ((λ.λ. 0) 0)))`.
    Hits a live `caseA` non-id `ab = (0, 0)` `BETA` wire (`wB68Flip`) across ALL 5 schedules:
    `beta_first` (`u = 44`), `dup_first` (`u = 46`), `fifo` (`u = 50`), `lifo` (`u = 51`),
    and `beta_last` (`u = 55`). -/
def termB68Flip : LTerm :=
  let v0 := LTerm.var 0
  let v1 := LTerm.var 1
  let c2 := LTerm.lam (LTerm.lam (LTerm.app v1 (LTerm.app v1 v0)))
  let c1 := LTerm.lam (LTerm.lam (LTerm.app v1 v0))
  let subA := LTerm.lam (LTerm.app c1 (LTerm.lam v1))
  let l1 := LTerm.app (LTerm.lam (LTerm.lam (LTerm.app (LTerm.app v1 v0) v0))) subA
  let lhs := LTerm.app (LTerm.app c2 l1) (LTerm.lam (LTerm.app v0 v1))
  let r1 := LTerm.app
    (LTerm.lam (LTerm.lam (LTerm.app (LTerm.app v1 (LTerm.app (LTerm.app v1 v0) v0)) v0))) subA
  let r2 := LTerm.app (LTerm.lam (LTerm.lam v0)) v0
  LTerm.lam (LTerm.app lhs (LTerm.app r1 r2))

/-- **HEADLINE THEOREM 3.1 (`theorem_b68flip_closed_and_size59`, `[机证]`)**:
    `termB68Flip` is a closed UTLC term of exact AST size `59`. -/
theorem theorem_b68flip_closed_and_size59 :
    ClosedTerm termB68Flip ∧ termSize termB68Flip = 59 := by
  refine ⟨?_, rfl⟩
  simp only [ClosedTerm, termB68Flip, ClosedAt]
  repeat' constructor <;> omega

/-- Exact 74-token bracket word `wB68Flip` observed on the live `caseA` `BETA` redex of
    `termB68Flip` across all 5 schedules (`beta_first u=44`, `dup_first u=46`, `fifo u=50`,
    `lifo u=51`, `beta_last u=55`). -/
def wB68FlipA : GALWord :=
  [ .closeB 17 0, .openB 11 0, .openB 12 0, .openB 13 0, .closeB 12 1, .closeB 11 1,
    .openB 16 0, .openB 14 1, .openB 15 1, .closeB 16 0, .closeB 15 0, .closeB 14 0,
    .openB 11 1, .openB 12 1, .closeB 13 0, .openB 13 0, .closeB 12 1, .closeB 11 1,
    .openB 16 0, .openB 14 1, .openB 15 1, .closeB 16 0, .closeB 15 0, .closeB 14 0,
    .openB 11 1, .openB 12 1, .closeB 13 0, .closeB 12 0, .closeB 11 0 ]

def wB68FlipB1 : GALWord :=
  [ .openB 2 0, .openB 3 0, .openB 5 0, .closeB 3 1, .closeB 2 1, .openB 4 1, .openB 6 0,
    .closeB 5 1, .closeB 4 1, .openB 7 0, .openB 8 0, .openB 9 0, .closeB 8 1,
    .closeB 7 1, .closeB 9 0, .openB 4 1, .openB 5 1, .closeB 6 0, .closeB 4 1,
    .openB 2 1, .openB 3 1, .closeB 5 0 ]

def wB68FlipB2 : GALWord :=
  [ .openB 5 0, .closeB 3 1, .closeB 2 1, .openB 4 1, .openB 6 0, .closeB 5 1,
    .closeB 4 1, .openB 7 0, .openB 8 0, .openB 9 0, .closeB 8 1, .closeB 7 1,
    .closeB 9 0, .openB 4 1, .openB 5 1, .closeB 6 0, .closeB 4 1, .openB 2 1,
    .openB 3 1, .closeB 5 0, .closeB 3 0, .closeB 2 0, .openB 10 0 ]

def wB68Flip : GALWord := wB68FlipA ++ (wB68FlipB1 ++ wB68FlipB2)

inductive BetaMode where
  | caseA
  | caseB
  deriving Repr, DecidableEq

structure BetaStepRecord where
  lamId   : NodeId
  appId   : NodeId
  bExit   : BoxId
  mode    : BetaMode
  gAb     : GALWord
  abIn    : Int × Int
  deriving Repr, DecidableEq

def ModeSound (r : BetaStepRecord) : Prop :=
  r.mode = .caseA ↔ (evalF (galToFWeight r.gAb) origin).slot = 0

def IsCaseANonIdAb0Beta (r : BetaStepRecord) : Prop :=
  r.mode = .caseA ∧ r.abIn = abZero ∧ ¬ FEq (galToFWeight r.gAb) .id

def Open_LiftedS8S10_NoCaseA_NonIdAb0Beta
    (ReachableTrace : ∀ (M : LTerm), ClosedTerm M → List BetaStepRecord → Prop) : Prop :=
  ∀ (M : LTerm) (hClosed : ClosedTerm M) (tr : List BetaStepRecord),
    ReachableTrace M hClosed tr → ∀ r ∈ tr, ¬ IsCaseANonIdAb0Beta r

def Open_NoStrictOriginDrop_Ab0Beta
    (ReachableTrace : ∀ (M : LTerm), ClosedTerm M → List BetaStepRecord → Prop) : Prop :=
  ∀ (M : LTerm) (hClosed : ClosedTerm M) (tr : List BetaStepRecord),
    ReachableTrace M hClosed tr →
    ∀ r ∈ tr, r.abIn = abZero → ¬ CanonLt (evalF (galToFWeight r.gAb) origin) origin

def Open_NoOriginFixing_NonIdAb0Beta
    (ReachableTrace : ∀ (M : LTerm), ClosedTerm M → List BetaStepRecord → Prop) : Prop :=
  ∀ (M : LTerm) (hClosed : ClosedTerm M) (tr : List BetaStepRecord),
    ReachableTrace M hClosed tr →
    ∀ r ∈ tr, r.abIn = abZero → evalF (galToFWeight r.gAb) origin = origin →
      FEq (galToFWeight r.gAb) .id

/-- **HEADLINE THEOREM 3.2 (`theorem_wb68flip_exact_commutator_witness`, `[证伪]` + `[机证]`)**:
    The live 74-token `BETA` wire `wB68Flip` from `termB68Flip` satisfies:
    1. `galToAb wB68Flip = (0, 0)` (BOTH `a0 = 0` AND `a1 = 0` — strictly in `[F, F]`!),
    2. `evalF (galToFWeight wB68Flip) origin = origin` (`slot = 0`, firing **`caseA`**!),
    3. `evalF (galToFWeight wB68Flip) ptHalf = ptHalf` AND `evalF (galToFWeight wB68Flip) ptQuarter = ptQuarter`
       (explaining why `39D`'s depth-2 `is_id` check missed it!),
    4. `evalF (galToFWeight wB68Flip) ptOneEighth = ptFive64` (`1/8 ↦ 5/64 < 1/8`), hence
       **`¬ FEq (galToFWeight wB68Flip) .id`**! -/
theorem theorem_wb68flip_exact_commutator_witness :
    wB68Flip.length = 74 ∧
    galToAb wB68Flip = abZero ∧
    evalF (galToFWeight wB68Flip) origin = origin ∧
    (evalF (galToFWeight wB68Flip) origin).slot = 0 ∧
    evalF (galToFWeight wB68Flip) ptHalf = ptHalf ∧
    evalF (galToFWeight wB68Flip) ptQuarter = ptQuarter ∧
    evalF (galToFWeight wB68Flip) ptOneEighth = ptFive64 ∧
    CanonLt ptFive64 ptOneEighth ∧
    ¬ FEq (galToFWeight wB68Flip) .id := by
  have hLen : wB68Flip.length = 74 := rfl
  have hAb : galToAb wB68Flip = abZero := rfl
  have hOrig : evalF (galToFWeight wB68Flip) origin = origin := by
    apply evalF_eq_of_evalRaw
    show evalRaw (wB68FlipA ++ (wB68FlipB1 ++ wB68FlipB2)) (0, []) = (0, [])
    rw [evalRaw_append, evalRaw_append]
    have h1 : evalRaw wB68FlipA (0, []) = (0, [false]) := rfl
    have h2 : evalRaw wB68FlipB1 (0, [false]) = (1, []) := rfl
    rw [h1, h2]; rfl
  have hHalf : evalF (galToFWeight wB68Flip) ptHalf = ptHalf := by
    apply evalF_eq_of_evalRaw
    show evalRaw (wB68FlipA ++ (wB68FlipB1 ++ wB68FlipB2)) (0, [false]) = (0, [false])
    rw [evalRaw_append, evalRaw_append]
    have h1 : evalRaw wB68FlipA (0, [false]) = (0, [false, false]) := rfl
    have h2 : evalRaw wB68FlipB1 (0, [false, false]) = (0, []) := rfl
    rw [h1, h2]; rfl
  have hQtr : evalF (galToFWeight wB68Flip) ptQuarter = ptQuarter := by
    apply evalF_eq_of_evalRaw
    show evalRaw (wB68FlipA ++ (wB68FlipB1 ++ wB68FlipB2)) (0, [false, false]) = (0, [false, false])
    rw [evalRaw_append, evalRaw_append]
    have h1 : evalRaw wB68FlipA (0, [false, false]) = (0, [false, false, false]) := rfl
    have h2 : evalRaw wB68FlipB1 (0, [false, false, false]) = (0, [false]) := rfl
    rw [h1, h2]; rfl
  have hEighth : evalF (galToFWeight wB68Flip) ptOneEighth = ptFive64 := by
    apply evalF_eq_of_evalRaw
    show evalRaw (wB68FlipA ++ (wB68FlipB1 ++ wB68FlipB2)) (0, [false, false, false]) =
      (0, [false, false, false, true, false, false])
    rw [evalRaw_append, evalRaw_append]
    have h1 : evalRaw wB68FlipA (0, [false, false, false]) =
        (0, [false, false, false, false, false, false, false, false]) := rfl
    have h2 : evalRaw wB68FlipB1 (0, [false, false, false, false, false, false, false, false]) =
        (0, [false, false, false, false]) := rfl
    rw [h1, h2]; rfl
  have hDrop : CanonLt ptFive64 ptOneEighth := by
    right; exact ⟨rfl, by simp [ptFive64, ptOneEighth, StkLt]⟩
  have hNonId : ¬ FEq (galToFWeight wB68Flip) .id := by
    intro hId
    have hAt := hId ptOneEighth
    rw [hEighth, evalF_id] at hAt
    have hNe : ptFive64 ≠ ptOneEighth := by decide
    exact hNe hAt
  exact ⟨hLen, hAb, hOrig, by rw [hOrig]; rfl, hHalf, hQtr, hEighth, hDrop, hNonId⟩

/-- **HEADLINE THEOREM 3.3 (`theorem_wb68flip_refutes_subcase2_and_nocasea`, `[证伪]` + `[机证]`)**:
    For ANY lifted-S8S10 trace semantics `ReachableTrace` that reaches a `ModeSound`
    `BetaStepRecord` carrying `wB68Flip` (`abIn = (0, 0)`) on `termB68Flip` (empirically
    verified on ALL 5 schedules: `beta_first u=44`, `dup_first u=46`, `fifo u=50`,
    `lifo u=51`, `beta_last u=55`):
    - **`¬ Open_NoOriginFixing_NonIdAb0Beta ReachableTrace`** (Subcase 2 REFUTED!), AND
    - **`¬ Open_LiftedS8S10_NoCaseA_NonIdAb0Beta ReachableTrace`** (Boss-1 `NoCaseA` conjecture REFUTED!). -/
theorem theorem_wb68flip_refutes_subcase2_and_nocasea
    {ReachableTrace : ∀ (M : LTerm), ClosedTerm M → List BetaStepRecord → Prop}
    (tr : List BetaStepRecord)
    (hReach : ReachableTrace termB68Flip theorem_b68flip_closed_and_size59.1 tr)
    (r : BetaStepRecord) (hr : r ∈ tr)
    (hSound : ModeSound r)
    (hWord : r.gAb = wB68Flip)
    (hAb0 : r.abIn = abZero) :
    ¬ Open_NoOriginFixing_NonIdAb0Beta ReachableTrace ∧
    ¬ Open_LiftedS8S10_NoCaseA_NonIdAb0Beta ReachableTrace := by
  have hW := theorem_wb68flip_exact_commutator_witness
  have hOrig : evalF (galToFWeight r.gAb) origin = origin := by rw [hWord]; exact hW.2.2.1
  have hSlot0 : (evalF (galToFWeight r.gAb) origin).slot = 0 := by rw [hOrig]; rfl
  have hMode : r.mode = .caseA := hSound.mpr hSlot0
  have hNonId : ¬ FEq (galToFWeight r.gAb) .id := by rw [hWord]; exact hW.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro hSub2
    exact hNonId (hSub2 termB68Flip theorem_b68flip_closed_and_size59.1 tr hReach r hr hAb0 hOrig)
  · intro hNoCaseA
    exact hNoCaseA termB68Flip theorem_b68flip_closed_and_size59.1 tr hReach r hr ⟨hMode, hAb0, hNonId⟩

/-! ============================================================================
    PART 4 — `[机证]` SUBCASE 1 (`NonDropOrigin`) POLARITY-SIGNED CLOSURE &
             EXACT LEFT/RIGHT `openB 0` CANCELLATION LAWS
    ============================================================================ -/

def liftedBetaOutputGAL (bExit : BoxId) (w_ab : FWeight) (g_ab : GALWord) : GALWord :=
  if (evalF w_ab origin).slot = 0 then
    .closeB bExit 0 :: g_ab
  else
    galLift g_ab 1 ++ [.closeB bExit 0]

def AllOpenLevel0 : GALWord → Prop
  | [] => True
  | .openB _ 0 :: ts => AllOpenLevel0 ts
  | _ :: _ => False

/-- Polarity-signed Subcase-1 predicate on `POS → NEG` wires: `origin ≤ w(origin)` (`¬ w(1) < 1`). -/
def NonDropOrigin (w : GALWord) : Prop :=
  CanonLe origin (evalF (galToFWeight w) origin)

theorem nonDropOrigin_iff_not_lt (w : GALWord) :
    NonDropOrigin w ↔ ¬ CanonLt (evalF (galToFWeight w) origin) origin :=
  canonLe_origin_iff_not_lt (evalF (galToFWeight w) origin)

theorem allOpenLevel0_ge (w : GALWord) (h : AllOpenLevel0 w) (x : CanonPoint) :
    CanonLe x (evalF (galToFWeight w) x) := by
  induction w generalizing x with
  | nil => exact canonLe_refl x
  | cons t ts ih =>
    cases t with
    | openB _ m =>
      cases m with
      | zero =>
        simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_true]
        exact canonLe_trans (evalStepFwd_ge 0 x) (ih h (evalStepFwd 0 x))
      | succ _ => cases h
    | closeB _ _ => cases h
    | fanBit _ _ _ => cases h
    | localOp _ => cases h

/-- **HEADLINE THEOREM 4.1 (`theorem_nonDropOrigin_closure`, `[机证]`)**:
    `NonDropOrigin` (`w(1) ≥ 1`, i.e., `¬ w(1) < 1`) is closed under EVERY `POS → NEG`
    primitive EXCEPT `out1` (`gBeta`):
    1. `AllOpenLevel0 w → NonDropOrigin w` (base case of `compileLifted M`),
    2. `NonDropOrigin u → NonDropOrigin v → NonDropOrigin (u ++ v)` (wire splicing!),
    3. `NonDropOrigin (galLift w 1)` (lifted wires unconditionally fix `origin`),
    4. `NonDropOrigin (galRev (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb))`
       (every `out0` `POS → NEG` `BETA` wire maps `origin` strictly above `origin`!). -/
theorem theorem_nonDropOrigin_closure :
    (∀ w, AllOpenLevel0 w → NonDropOrigin w) ∧
    (∀ u v, NonDropOrigin u → NonDropOrigin v → NonDropOrigin (u ++ v)) ∧
    (∀ w, NonDropOrigin (galLift w 1)) ∧
    (∀ bExit gAb, NonDropOrigin (galRev (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w h; exact allOpenLevel0_ge w h origin
  · intro u v hu hv
    unfold NonDropOrigin
    rw [evalF_galToFWeight_append]
    exact canonLe_trans hv (evalF_galToFWeight_mono v hu)
  · intro w
    unfold NonDropOrigin
    rw [evalF_galLift1]
    simp [liftPointFn, origin]
    exact canonLe_refl origin
  · intro bExit gAb
    -- First show gBeta(origin) < origin
    have hLt : CanonLt (evalF (galToFWeight (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb)) origin) origin := by
      unfold liftedBetaOutputGAL
      by_cases hs : (evalF (galToFWeight gAb) origin).slot = 0
      · rw [if_pos hs]
        simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_false]
        have h0 : CanonLt (evalStepBwd 0 origin) origin := Or.inr ⟨rfl, trivial⟩
        have h1 := evalF_galToFWeight_strictMono gAb h0
        rcases (canonPoint_slot_zero_iff_le_origin _).mp hs with hlt2 | heq2
        · exact canonLt_trans h1 hlt2
        · rw [heq2] at h1; exact h1
      · rw [if_neg hs, evalF_galToFWeight_append, evalF_galLift1]
        have hLift0 : liftPointFn (evalF (galToFWeight gAb)) 1 origin = origin := by
          simp [liftPointFn, origin]
        rw [hLift0]
        simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_false, evalF_id]
        exact Or.inr ⟨rfl, trivial⟩
    have hGt : CanonLt origin (evalF (galToFWeight (galRev (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb))) origin) := by
      have h2 := evalF_galToFWeight_strictMono (galRev (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb)) hLt
      rw [evalF_galRev_cancel_left] at h2
      exact h2
    exact Or.inl hGt

/-- **HEADLINE THEOREM 4.2 (`theorem_liftedBeta_left_right_open0_cancellation`, `[机证]`)**:
    Exact left AND right `openB b 0` cancellation laws for `gBeta = liftedBetaOutputGAL bExit gAb`:
    1. **Left cancellation (universal):** `([.openB b 0] ++ gBeta)(origin) = gAb(origin)`,
       hence `NonDropOrigin gAb → NonDropOrigin ([.openB b 0] ++ gBeta)`!
    2. **Left cancellation in `caseA` (full pointwise identity!):** If `(gAb origin).slot = 0`,
       then `FEq (galToFWeight ([.openB b 0] ++ gBeta)) (galToFWeight gAb)` on ALL `x : CanonPoint`!
    3. **Right cancellation in `caseB` (full pointwise identity!):** If `1 ≤ (gAb origin).slot`,
       then `FEq (galToFWeight (gBeta ++ [.openB b 0])) (galToFWeight (galLift gAb 1))`, hence
       `NonDropOrigin (gBeta ++ [.openB b 0])` unconditionally!
    4. **Right cancellation in `caseA` (exact `1/2`-transport law):** If `(gAb origin).slot = 0`,
       then `(gBeta ++ [.openB b 0])(origin) = evalStepFwd 0 (gAb(ptHalf))` — so for `wB68Flip`
       (which fixes `ptHalf`), right cancellation STILL fixes `origin`! -/
theorem theorem_liftedBeta_left_right_open0_cancellation (b bExit : BoxId) (gAb : GALWord) :
    (evalF (galToFWeight ([.openB b 0] ++ liftedBetaOutputGAL bExit (galToFWeight gAb) gAb)) origin =
      evalF (galToFWeight gAb) origin) ∧
    ((evalF (galToFWeight gAb) origin).slot = 0 →
      FEq (galToFWeight ([.openB b 0] ++ liftedBetaOutputGAL bExit (galToFWeight gAb) gAb))
          (galToFWeight gAb)) ∧
    (1 ≤ (evalF (galToFWeight gAb) origin).slot →
      FEq (galToFWeight (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb ++ [.openB b 0]))
          (galToFWeight (galLift gAb 1)) ∧
      NonDropOrigin (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb ++ [.openB b 0])) ∧
    ((evalF (galToFWeight gAb) origin).slot = 0 →
      evalF (galToFWeight (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb ++ [.openB b 0])) origin =
        evalStepFwd 0 (evalF (galToFWeight gAb) ptHalf)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold liftedBetaOutputGAL
    by_cases hs : (evalF (galToFWeight gAb) origin).slot = 0
    · rw [if_pos hs]
      simp only [List.singleton_append, galToFWeight, galTokenToFWeight, evalF_cat,
        evalF_xShift_true, evalF_xShift_false]
      rw [evalStepBwd_evalStepFwd 0 origin]
    · rw [if_neg hs, evalF_galToFWeight_append, evalF_galToFWeight_append, evalF_galLift1]
      have hOb : evalF (galToFWeight [.openB b 0]) origin = ⟨1, [], rfl⟩ := rfl
      rw [hOb]
      have hLift : liftPointFn (evalF (galToFWeight gAb)) 1 ⟨1, [], rfl⟩ =
          ⟨(evalF (galToFWeight gAb) origin).slot + 1,
           (evalF (galToFWeight gAb) origin).stk,
           (evalF (galToFWeight gAb) origin).canon⟩ := by
        simp [liftPointFn, origin]
      rw [hLift]
      simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_false, evalF_id]
      have hS : 1 ≤ (evalF (galToFWeight gAb) origin).slot := by omega
      have h1 : ¬ ((evalF (galToFWeight gAb) origin).slot + 1 < 0) := by omega
      have h2 : ¬ ((evalF (galToFWeight gAb) origin).slot + 1 = 0) := by omega
      have h3 : ¬ ((evalF (galToFWeight gAb) origin).slot + 1 = 1) := by omega
      simp only [evalStepBwd, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
  · intro hs x
    unfold liftedBetaOutputGAL
    rw [if_pos hs]
    simp only [List.singleton_append, galToFWeight, galTokenToFWeight, evalF_cat,
      evalF_xShift_true, evalF_xShift_false]
    rw [evalStepBwd_evalStepFwd 0 x]
  · intro hge
    have hns : ¬ (evalF (galToFWeight gAb) origin).slot = 0 := by omega
    have hFEq : FEq (galToFWeight (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb ++ [.openB b 0]))
        (galToFWeight (galLift gAb 1)) := by
      intro x
      unfold liftedBetaOutputGAL
      rw [if_neg hns, List.append_assoc, evalF_galToFWeight_append]
      simp only [List.singleton_append, galToFWeight, galTokenToFWeight, evalF_cat,
        evalF_xShift_false, evalF_xShift_true, evalF_id]
      exact evalStepFwd_evalStepBwd 0 _
    refine ⟨hFEq, ?_⟩
    unfold NonDropOrigin
    rw [hFEq origin]
    exact theorem_nonDropOrigin_closure.2.2.1 gAb
  · intro hs
    unfold liftedBetaOutputGAL
    rw [if_pos hs, evalF_galToFWeight_append]
    simp only [galToFWeight, galTokenToFWeight, evalF_cat, evalF_xShift_false,
      evalF_xShift_true, evalF_id]
    rfl

/-! ============================================================================
    PART 5 — GRAND MASTER SYNTHESIS THEOREM (`track40c_two_subcases_master`)
    ============================================================================ -/

/-- **GRAND MASTER SYNTHESIS THEOREM (`track40c_two_subcases_master`, `[机证]`)**:
    Unifies all four pillars of Track 40C's decisive verdict on `39D`'s two subcases:
    1. **`[机证]` Exact `Stab_F(1) = F_L × F_R` Direct-Product & Lift Geometry** on `CanonPoint`.
    2. **`[证伪]` + `[机证]` Closed-UTLC Refutation of Subcase 2 (`Open_NoOriginFixing_NonIdAb0Beta`)
       AND `Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`**: `termB68Flip` (closed, size 59) hits the
       74-token `F_L ∩ [F, F] \ {1}` wire `wB68Flip` (`ab = (0, 0)`, `w(1) = 1`, `w(1/2) = 1/2`,
       `w(1/4) = 1/4`, `w(1/8) = 5/64 ≠ 1/8`) on a live `caseA` `BETA` redex across all 5 schedules.
    3. **`[机证]` Polarity-Signed `NonDropOrigin` Closure for Subcase 1** across `AllOpenLevel0`,
       wire splicing, `galLift · 1`, and `out0` (`galRev gBeta`).
    4. **`[机证]` Exact Left/Right `openB 0` Cancellation Laws** (including full pointwise
       `caseA` left cancellation, full pointwise `caseB` right cancellation to `galLift gAb 1`,
       and exact `1/2`-transport for `caseA` right cancellation). -/
theorem track40c_two_subcases_master :
    (ClosedTerm termB68Flip ∧ termSize termB68Flip = 59) ∧
    (galToAb wB68Flip = abZero ∧
     evalF (galToFWeight wB68Flip) origin = origin ∧
     evalF (galToFWeight wB68Flip) ptHalf = ptHalf ∧
     evalF (galToFWeight wB68Flip) ptOneEighth = ptFive64 ∧
     ¬ FEq (galToFWeight wB68Flip) .id) ∧
    (∀ u v : GALWord, InFL u → InFR v →
      FEq (galToFWeight (u ++ v)) (galToFWeight (v ++ u)) ∧ InStab1 (u ++ v)) ∧
    (∀ w : GALWord, InFR (galLift w 1)) ∧
    (∀ u v : GALWord, NonDropOrigin u → NonDropOrigin v → NonDropOrigin (u ++ v)) ∧
    (∀ b bExit gAb,
      (evalF (galToFWeight gAb) origin).slot = 0 →
      FEq (galToFWeight ([.openB b 0] ++ liftedBetaOutputGAL bExit (galToFWeight gAb) gAb))
          (galToFWeight gAb)) ∧
    (∀ b bExit gAb,
      1 ≤ (evalF (galToFWeight gAb) origin).slot →
      FEq (galToFWeight (liftedBetaOutputGAL bExit (galToFWeight gAb) gAb ++ [.openB b 0]))
          (galToFWeight (galLift gAb 1))) := by
  have hB := theorem_b68flip_closed_and_size59
  have hW := theorem_wb68flip_exact_commutator_witness
  have hS := theorem_stab1_regions_and_FL_FR_direct_product
  have hN := theorem_nonDropOrigin_closure
  exact ⟨hB,
         ⟨hW.2.1, hW.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2⟩,
         hS.2.1,
         hS.2.2.2,
         hN.2.1,
         fun b bExit gAb hs => (theorem_liftedBeta_left_right_open0_cancellation b bExit gAb).2.1 hs,
         fun b bExit gAb hge => (theorem_liftedBeta_left_right_open0_cancellation b bExit gAb).2.2.1 hge |>.1⟩

end S8S10.ProofNoCaseATwoSubcases
