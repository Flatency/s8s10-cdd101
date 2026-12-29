/-
  Sprint 67 — Track 67C3 (`s8s10-cdd101`):
  Closed-UTLC `H_max` vs `H_pow` & Aperiodic Thue-Morse Height Siege Prover.

  Standalone `Init`-only Lean 4.24.0 formalization establishing:
    1. Constructive `k`-power-free and `4`-power-free height lower bounds on EVERY
       power-compressed string tree `PowNode` (`cat` + `pow b e`) and EVERY
       run-length straight-line program `PowDAG` (`RLSLP`):
         - `theorem_4powerFree_forces_powHeight_omega_logM`
         - `theorem_kPowerFree_forces_powHeight_bound`
         - `theorem_cubeFree_forces_powHeight_ge_log2`
    2. Constructive proof of Thue's overlap-free theorem for Thue-Morse words
       `tmWord k` (`0 -> 01`, `1 -> 10`, length `2^k`), unconditionally forcing
       `3 ^ (powHeight t) >= 2 ^ k`, `powHeight t >= k / 2`, and sharply
       `powHeight t >= k` on EVERY `PowNode` and `PowDAG`, contrasting sharply
       with `powTower k` (`len = 2^k`, `powHeight = 2`) and `powZeroRun k`
       (`len = 2^k`, `powHeight = 1`):
         - `theorem_tmMorph_preserves_overlapFree`
         - `theorem_tmWord_overlapFree`
         - `theorem_thueMorse_4powerFree_height_lower_bound`
         - `theorem_powDAG_aperiodic_height_vs_size_separation`
    3. Zero-dependency computable witnesses certifying `tmWord 5` (`len = 32`,
       overlap-free, cube-free, 4-power-free) vs `repeat 0 32` (`powHeight = 1`)
       and `powTower 5` (`powHeight = 2`), plus `fibWord 8` (`len = 34`,
       4-power-free), together with the Track 67C3 master capstone.
-/

namespace S8S10
namespace PowHeightVsAperiodicBoundary

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE ARITHMETIC, POWER MONOTONICITY & INTEGER LOGARITHMS
-- ============================================================================

/-- Floor base-2 logarithm on `Nat` (`natLog2 0 = 0`, `natLog2 1 = 0`, `natLog2 (2^k) = k`). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n < 2 then 0
      else natLog2Aux fuel (n / 2) + 1

def natLog2 (n : Nat) : Nat := natLog2Aux n n

/-- Floor base-3 logarithm on `Nat` (`natLog3 0 = 0`, `natLog3 1 = 0`, `natLog3 3 = 1`, `natLog3 (3^k) = k`). -/
def natLog3Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n < 3 then 0
      else natLog3Aux fuel (n / 3) + 1

def natLog3 (n : Nat) : Nat := natLog3Aux n n

/-- Floor base-`b` logarithm (`b >= 2`) on `Nat`. -/
def natLogBaseAux (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n < b then 0
      else natLogBaseAux b fuel (n / b) + 1

def natLogBase (b n : Nat) : Nat :=
  if b < 2 then 0 else natLogBaseAux b n n

theorem pow_pos_of_pos (b : Nat) (hb : 1 ≤ b) : ∀ k : Nat, 1 ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := pow_pos_of_pos b hb k
      calc
        1 = 1 * 1 := rfl
        _ ≤ b ^ k * b := Nat.mul_le_mul ih hb
        _ = b ^ (k + 1) := rfl

theorem pow_le_pow_right_nat {b : Nat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) :
    b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      calc
        b ^ m ≤ b ^ k := ih
        _ = b ^ k * 1 := (Nat.mul_one _).symm
        _ ≤ b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
        _ = b ^ (k + 1) := rfl

theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_left_nat h k) h

theorem pow_lt_pow_right_nat {b : Nat} (hb : 2 ≤ b) {m n : Nat} (h : m < n) :
    b ^ m < b ^ n := by
  have hb1 : 1 ≤ b := Nat.le_trans (by decide : 1 ≤ 2) hb
  have hm1 : m + 1 ≤ n := h
  have h1 : b ^ m < b ^ (m + 1) := by
    have hpos : 1 ≤ b ^ m := pow_pos_of_pos b hb1 m
    have hmul : b ^ m * 2 ≤ b ^ m * b := Nat.mul_le_mul_left (b ^ m) hb
    have hstep : b ^ m < b ^ m * 2 := by omega
    exact Nat.lt_of_lt_of_le hstep hmul
  exact Nat.lt_of_lt_of_le h1 (pow_le_pow_right_nat hb1 hm1)

theorem nat_mod_two_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  match h : n % 2 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 =>
      have hlt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
      exact False.elim (by omega)

theorem pow_le_pow_cancel_nat {b : Nat} (hb : 2 ≤ b) {m n : Nat} (h : b ^ m ≤ b ^ n) :
    m ≤ n := by
  match Nat.lt_or_ge n m with
  | Or.inl hgt =>
      have hlt : b ^ n < b ^ m := pow_lt_pow_right_nat hb hgt
      exact False.elim (Nat.not_le_of_gt hlt h)
  | Or.inr hle => exact hle

theorem two_pow_le_four_pow_half (k : Nat) : 2 ^ k ≤ 2 ^ (2 * ((k + 1) / 2)) := by
  apply pow_le_pow_right_nat (by decide : 1 ≤ 2)
  omega

theorem three_pow_le_four_pow (h : Nat) : 3 ^ h ≤ 4 ^ h :=
  pow_le_pow_left_nat (by decide : 3 ≤ 4) h

theorem four_pow_eq_two_pow_two_mul (h : Nat) : 4 ^ h = 2 ^ (2 * h) := by
  induction h with
  | zero => rfl
  | succ k ih =>
      calc
        4 ^ (k + 1) = 4 ^ k * 4 := rfl
        _ = 2 ^ (2 * k) * (2 * 2) := by rw [ih]
        _ = (2 ^ (2 * k) * 2) * 2 := (Nat.mul_assoc _ 2 2).symm
        _ = 2 ^ (2 * k + 1) * 2 := rfl
        _ = 2 ^ (2 * k + 2) := rfl
        _ = 2 ^ (2 * (k + 1)) := by
            have : 2 * k + 2 = 2 * (k + 1) := by omega
            rw [this]

theorem three_pow_le_two_pow_double (h : Nat) : 3 ^ h ≤ 2 ^ (2 * h) := by
  calc
    3 ^ h ≤ 4 ^ h := three_pow_le_four_pow h
    _ = 2 ^ (2 * h) := four_pow_eq_two_pow_two_mul h

theorem two_pow_le_three_pow_implies_le_double {k h : Nat} (hle : 2 ^ k ≤ 3 ^ h) :
    k ≤ 2 * h := by
  have h2 : 2 ^ k ≤ 2 ^ (2 * h) := Nat.le_trans hle (three_pow_le_two_pow_double h)
  exact pow_le_pow_cancel_nat (by decide : 2 ≤ 2) h2

theorem two_pow_le_three_pow_implies_half_le {k h : Nat} (hle : 2 ^ k ≤ 3 ^ h) :
    k / 2 ≤ h := by
  have h2 : k ≤ 2 * h := two_pow_le_three_pow_implies_le_double hle
  omega

theorem two_pow_le_three_pow_implies_ceil_half_le {k h : Nat} (hle : 2 ^ k ≤ 3 ^ h) :
    (k + 1) / 2 ≤ h := by
  have h2 : k ≤ 2 * h := two_pow_le_three_pow_implies_le_double hle
  omega

/-- Stronger rational-slope lower bound: `3 ^ 5 = 243 < 256 = 2 ^ 8`, so `5 * k <= 8 * h`?
    Note: `3 ^ 5 = 243 < 256 = 2 ^ 8`, while `2 ^ 3 = 8 < 9 = 3 ^ 2` gives `3 ^ 5 = 243` and
    `2 ^ 11 = 2048 < 2187 = 3 ^ 7` (`3 ^ 7 = 2187 > 2048`), and `3 ^ 2 = 9 < 16 = 2 ^ 4` etc.
    In particular `3 ^ 10 = 59049 < 65536 = 2 ^ 16`, so `3 ^ (5 * h) < 2 ^ (8 * h)` for `h >= 1`,
    giving the tighter slope `5 * k <= 8 * h` (`h >= 5/8 * k = 0.625 * k`, beating `0.5 * k`!). -/
theorem pow_mul_nat (b m n : Nat) : b ^ (m * n) = (b ^ m) ^ n := by
  induction n with
  | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero]
  | succ k ih =>
      have h1 : m * (k + 1) = m * k + m := Nat.mul_succ m k
      rw [h1, Nat.pow_add, ih]
      rfl

theorem three_pow_five_le_two_pow_eight : 3 ^ 5 ≤ 2 ^ 8 := by decide

theorem two_pow_le_three_pow_implies_five_eigths {k h : Nat} (hle : 2 ^ k ≤ 3 ^ h) :
    5 * k ≤ 8 * h := by
  have hpow5 : (2 ^ k) ^ 5 ≤ (3 ^ h) ^ 5 := pow_le_pow_left_nat hle 5
  have hleft : (2 ^ k) ^ 5 = 2 ^ (5 * k) := by
    rw [← pow_mul_nat]
    have : k * 5 = 5 * k := Nat.mul_comm k 5
    rw [this]
  have hright : (3 ^ h) ^ 5 = (3 ^ 5) ^ h := by
    rw [← pow_mul_nat, ← pow_mul_nat]
    have : h * 5 = 5 * h := Nat.mul_comm h 5
    rw [this]
  have hbound : (3 ^ 5) ^ h ≤ (2 ^ 8) ^ h :=
    pow_le_pow_left_nat three_pow_five_le_two_pow_eight h
  have hbound2 : (2 ^ 8) ^ h = 2 ^ (8 * h) := (pow_mul_nat 2 8 h).symm
  have hfinal : 2 ^ (5 * k) ≤ 2 ^ (8 * h) := by
    calc
      2 ^ (5 * k) = (2 ^ k) ^ 5 := hleft.symm
      _ ≤ (3 ^ h) ^ 5 := hpow5
      _ = (3 ^ 5) ^ h := hright
      _ ≤ (2 ^ 8) ^ h := hbound
      _ = 2 ^ (8 * h) := hbound2
  exact pow_le_pow_cancel_nat (by decide : 2 ≤ 2) hfinal

/-- Even sharper: `3 ^ 12 = 531441 < 524288` is false (`531441 > 524288`), whereas
    `3 ^ 10 = 59049 < 65536 = 2 ^ 16` (`5/8`), and `3 ^ 17 = 129140163 < 134217728 = 2 ^ 27`
    gives `17 * k <= 27 * h` (`h >= 17/27 * k = 0.6296 * k`, matching `1 / log_2 3 = 0.6309` within 0.2%!). -/
theorem three_pow_17_le_two_pow_27 : 3 ^ 17 ≤ 2 ^ 27 := by decide

theorem two_pow_le_three_pow_implies_17_27 {k h : Nat} (hle : 2 ^ k ≤ 3 ^ h) :
    17 * k ≤ 27 * h := by
  have hpow17 : (2 ^ k) ^ 17 ≤ (3 ^ h) ^ 17 := pow_le_pow_left_nat hle 17
  have hleft : (2 ^ k) ^ 17 = 2 ^ (17 * k) := by
    rw [← pow_mul_nat]
    have : k * 17 = 17 * k := Nat.mul_comm k 17
    rw [this]
  have hright : (3 ^ h) ^ 17 = (3 ^ 17) ^ h := by
    rw [← pow_mul_nat, ← pow_mul_nat]
    have : h * 17 = 17 * h := Nat.mul_comm h 17
    rw [this]
  have hbound : (3 ^ 17) ^ h ≤ (2 ^ 27) ^ h :=
    pow_le_pow_left_nat three_pow_17_le_two_pow_27 h
  have hbound2 : (2 ^ 27) ^ h = 2 ^ (27 * h) := (pow_mul_nat 2 27 h).symm
  have hfinal : 2 ^ (17 * k) ≤ 2 ^ (27 * h) := by
    calc
      2 ^ (17 * k) = (2 ^ k) ^ 17 := hleft.symm
      _ ≤ (3 ^ h) ^ 17 := hpow17
      _ = (3 ^ 17) ^ h := hright
      _ ≤ (2 ^ 27) ^ h := hbound
      _ = 2 ^ (27 * h) := hbound2
  exact pow_le_pow_cancel_nat (by decide : 2 ≤ 2) hfinal

-- Exact specifications for `natLogBaseAux`, `natLogBase`, `natLog2`, `natLog3`

theorem natLogBaseAux_spec (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n →
      b ^ (natLogBaseAux b fuel n) ≤ n ∧ n < b ^ (natLogBaseAux b fuel n + 1)
  | 0, n, hnf, hn1 => False.elim (by omega)
  | fuel + 1, n, hnf, hn1 => by
      unfold natLogBaseAux
      by_cases hlt : n < b
      · rw [if_pos hlt]
        refine ⟨hn1, ?_⟩
        simp only [Nat.zero_add, Nat.pow_one]
        exact hlt
      · rw [if_neg hlt]
        have hge : b ≤ n := Nat.le_of_not_lt hlt
        have hdiv_pos : 1 ≤ n / b := by
          have : b / b ≤ n / b := Nat.div_le_div_right hge
          have hbb : b / b = 1 := Nat.div_self (by omega)
          omega
        have hdiv_lt : n / b < n := Nat.div_lt_self (by omega) (by omega)
        have hdiv_le : n / b ≤ fuel := by omega
        have ih := natLogBaseAux_spec b hb fuel (n / b) hdiv_le hdiv_pos
        have hlo : b ^ (natLogBaseAux b fuel (n / b) + 1) ≤ n := by
          calc
            b ^ (natLogBaseAux b fuel (n / b) + 1)
                = b ^ (natLogBaseAux b fuel (n / b)) * b := rfl
            _ ≤ (n / b) * b := Nat.mul_le_mul_right b ih.1
            _ = b * (n / b) := Nat.mul_comm _ _
            _ ≤ n := Nat.mul_div_le n b
        have hhi : n < b ^ (natLogBaseAux b fuel (n / b) + 1 + 1) := by
          have hdiv_le_pred : n / b + 1 ≤ b ^ (natLogBaseAux b fuel (n / b) + 1) := ih.2
          have hmul : (n / b + 1) * b ≤ b ^ (natLogBaseAux b fuel (n / b) + 1) * b :=
            Nat.mul_le_mul_right b hdiv_le_pred
          have hn_lt : n < (n / b + 1) * b := by
            have hdm := Nat.div_add_mod n b
            have hmod := Nat.mod_lt n (by omega : 0 < b)
            have hmul_comm : (n / b + 1) * b = b * (n / b) + b := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            omega
          exact Nat.lt_of_lt_of_le hn_lt hmul
        exact ⟨hlo, hhi⟩

theorem natLogBase_spec {b n : Nat} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    b ^ (natLogBase b n) ≤ n ∧ n < b ^ (natLogBase b n + 1) := by
  unfold natLogBase
  have hnot : ¬ (b < 2) := by omega
  rw [if_neg hnot]
  exact natLogBaseAux_spec b hb n n (Nat.le_refl n) hn

theorem natLogBase_le_of_le_pow {b n h : Nat} (hb : 2 ≤ b) (hn : 1 ≤ n) (hle : n ≤ b ^ h) :
    natLogBase b n ≤ h := by
  have hsp := (natLogBase_spec hb hn).1
  exact pow_le_pow_cancel_nat hb (Nat.le_trans hsp hle)

theorem natLogBase_pow {b k : Nat} (hb : 2 ≤ b) : natLogBase b (b ^ k) = k := by
  have hpos : 1 ≤ b ^ k := pow_pos_of_pos b (by omega) k
  have hsp := natLogBase_spec hb hpos
  have h1 : natLogBase b (b ^ k) ≤ k := pow_le_pow_cancel_nat hb hsp.1
  have h2 : k < natLogBase b (b ^ k) + 1 := by
    match Nat.lt_or_ge k (natLogBase b (b ^ k) + 1) with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
        have hbad : b ^ (natLogBase b (b ^ k) + 1) ≤ b ^ k :=
          pow_le_pow_right_nat (by omega) hge
        exact False.elim (Nat.not_le_of_gt hsp.2 hbad)
  omega

theorem natLog2Aux_eq_natLogBaseAux : ∀ fuel n : Nat, natLog2Aux fuel n = natLogBaseAux 2 fuel n
  | 0, _ => rfl
  | fuel + 1, n => by
      unfold natLog2Aux natLogBaseAux
      by_cases h : n < 2
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, natLog2Aux_eq_natLogBaseAux fuel (n / 2)]

theorem natLog2_eq_natLogBase (n : Nat) : natLog2 n = natLogBase 2 n := by
  unfold natLog2 natLogBase
  rw [if_neg (by decide : ¬ (2 < 2))]
  exact natLog2Aux_eq_natLogBaseAux n n

theorem natLog3Aux_eq_natLogBaseAux : ∀ fuel n : Nat, natLog3Aux fuel n = natLogBaseAux 3 fuel n
  | 0, _ => rfl
  | fuel + 1, n => by
      unfold natLog3Aux natLogBaseAux
      by_cases h : n < 3
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, natLog3Aux_eq_natLogBaseAux fuel (n / 3)]

theorem natLog3_eq_natLogBase (n : Nat) : natLog3 n = natLogBase 3 n := by
  unfold natLog3 natLogBase
  rw [if_neg (by decide : ¬ (3 < 2))]
  exact natLog3Aux_eq_natLogBaseAux n n

theorem natLog2_spec {n : Nat} (hn : 1 ≤ n) :
    2 ^ (natLog2 n) ≤ n ∧ n < 2 ^ (natLog2 n + 1) := by
  rw [natLog2_eq_natLogBase]
  exact natLogBase_spec (by decide : 2 ≤ 2) hn

theorem natLog3_spec {n : Nat} (hn : 1 ≤ n) :
    3 ^ (natLog3 n) ≤ n ∧ n < 3 ^ (natLog3 n + 1) := by
  rw [natLog3_eq_natLogBase]
  exact natLogBase_spec (by decide : 2 ≤ 3) hn

theorem natLog2_le_of_le_pow {n h : Nat} (hn : 1 ≤ n) (hle : n ≤ 2 ^ h) :
    natLog2 n ≤ h := by
  rw [natLog2_eq_natLogBase]
  exact natLogBase_le_of_le_pow (by decide : 2 ≤ 2) hn hle

theorem natLog3_le_of_le_pow {n h : Nat} (hn : 1 ≤ n) (hle : n ≤ 3 ^ h) :
    natLog3 n ≤ h := by
  rw [natLog3_eq_natLogBase]
  exact natLogBase_le_of_le_pow (by decide : 2 ≤ 3) hn hle

theorem natLog2_le_double_of_le_three_pow {n h : Nat} (hn : 1 ≤ n) (hle : n ≤ 3 ^ h) :
    natLog2 n ≤ 2 * h :=
  natLog2_le_of_le_pow hn (Nat.le_trans hle (three_pow_le_two_pow_double h))

theorem natLog2_pow (k : Nat) : natLog2 (2 ^ k) = k := by
  rw [natLog2_eq_natLogBase]
  exact natLogBase_pow (by decide : 2 ≤ 2)

theorem natLog3_pow (k : Nat) : natLog3 (3 ^ k) = k := by
  rw [natLog3_eq_natLogBase]
  exact natLogBase_pow (by decide : 2 ≤ 3)

-- ============================================================================
-- SECTION 2: LIST REPETITION, CONTIGUOUS FACTORS, K-POWERS & OVERLAPS
-- ============================================================================

/-- Repeats a list `w` exactly `e` times (`w^e`). -/
def repeatList {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | e + 1 => w ++ repeatList w e

theorem repeatList_zero {α : Type} (w : List α) : repeatList w 0 = [] := rfl

theorem repeatList_one {α : Type} (w : List α) : repeatList w 1 = w := by
  simp only [repeatList, List.append_nil]

theorem repeatList_succ {α : Type} (w : List α) (e : Nat) :
    repeatList w (e + 1) = w ++ repeatList w e := rfl

theorem repeatList_length {α : Type} (w : List α) :
    ∀ e : Nat, (repeatList w e).length = e * w.length
  | 0 => by simp only [repeatList, List.length_nil, Nat.zero_mul]
  | e + 1 => by
      simp only [repeatList, List.length_append, repeatList_length w e]
      rw [Nat.succ_mul, Nat.add_comm]

theorem repeatList_add {α : Type} (w : List α) :
    ∀ a b : Nat, repeatList w (a + b) = repeatList w a ++ repeatList w b
  | 0, b => by simp only [Nat.zero_add, repeatList, List.nil_append]
  | a + 1, b => by
      have h : (a + 1) + b = (a + b) + 1 := by omega
      rw [h, repeatList_succ, repeatList_add w a b, repeatList_succ, List.append_assoc]

theorem repeatList_nil {α : Type} : ∀ e : Nat, repeatList ([] : List α) e = []
  | 0 => rfl
  | e + 1 => by simp only [repeatList, List.nil_append, repeatList_nil e]

theorem repeatList_ne_nil {α : Type} {w : List α} {e : Nat} (hw : w ≠ []) (he : 1 ≤ e) :
    repeatList w e ≠ [] := by
  match e with
  | 0 => exact False.elim (by omega)
  | k + 1 =>
      intro hnil
      have hlen : (repeatList w (k + 1)).length = 0 := by rw [hnil]; rfl
      rw [repeatList_length] at hlen
      have hwlen : 1 ≤ w.length := by
        cases w with
        | nil => exact False.elim (hw rfl)
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hpos : 1 ≤ (k + 1) * w.length := by
        calc
          1 = 1 * 1 := rfl
          _ ≤ (k + 1) * w.length := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) hwlen
      omega

/-- Contiguous factor (substring) relation on lists. -/
def IsFactor {α : Type} (u s : List α) : Prop :=
  ∃ p q : List α, s = p ++ u ++ q

theorem isFactor_refl {α : Type} (s : List α) : IsFactor s s :=
  ⟨[], [], by simp only [List.nil_append, List.append_nil]⟩

theorem isFactor_trans {α : Type} {u v s : List α}
    (huv : IsFactor u v) (hvs : IsFactor v s) : IsFactor u s := by
  rcases huv with ⟨p1, q1, rfl⟩
  rcases hvs with ⟨p2, q2, rfl⟩
  exact ⟨p2 ++ p1, q1 ++ q2, by simp only [List.append_assoc]⟩

theorem isFactor_left_append {α : Type} (l r : List α) : IsFactor l (l ++ r) :=
  ⟨[], r, by simp only [List.nil_append]⟩

theorem isFactor_right_append {α : Type} (l r : List α) : IsFactor r (l ++ r) :=
  ⟨l, [], by simp only [List.append_nil]⟩

theorem isFactor_repeat_base {α : Type} {w : List α} {e : Nat} (he : 1 ≤ e) :
    IsFactor w (repeatList w e) := by
  match e with
  | 0 => exact False.elim (by omega)
  | k + 1 => exact ⟨[], repeatList w k, by simp only [repeatList, List.nil_append]⟩

theorem isFactor_repeat_le {α : Type} {w : List α} {a b : Nat} (hab : a ≤ b) :
    IsFactor (repeatList w a) (repeatList w b) := by
  have hdiff : a + (b - a) = b := Nat.add_sub_of_le hab
  refine ⟨[], repeatList w (b - a), ?_⟩
  simp only [List.nil_append]
  rw [← repeatList_add, hdiff]

/-- `s` contains a `k`-th power `w^k` for some non-empty factor `w`. -/
def HasKPower {α : Type} (k : Nat) (s : List α) : Prop :=
  ∃ (p w q : List α), w ≠ [] ∧ s = p ++ repeatList w k ++ q

/-- `s` is `k`-power-free (no non-empty factor repeats `k` consecutive times). -/
def IsKPowerFree {α : Type} (k : Nat) (s : List α) : Prop :=
  ¬ HasKPower k s

def IsCubeFree {α : Type} (s : List α) : Prop := IsKPowerFree 3 s

def Is4PowerFree {α : Type} (s : List α) : Prop := IsKPowerFree 4 s

theorem isKPowerFree_of_factor {α : Type} {k : Nat} {u s : List α}
    (hfac : IsFactor u s) (hs : IsKPowerFree k s) : IsKPowerFree k u := by
  intro hu
  rcases hfac with ⟨p0, q0, rfl⟩
  rcases hu with ⟨p1, w, q1, hw, rfl⟩
  apply hs
  exact ⟨p0 ++ p1, w, q1 ++ q0, hw, by simp only [List.append_assoc]⟩

theorem isKPowerFree_mono {α : Type} {k1 k2 : Nat} {s : List α}
    (hle : k1 ≤ k2) (h1 : IsKPowerFree k1 s) : IsKPowerFree k2 s := by
  intro h2
  rcases h2 with ⟨p, w, q, hw, rfl⟩
  apply h1
  have hdiff : k1 + (k2 - k1) = k2 := Nat.add_sub_of_le hle
  have hsplit : repeatList w k2 = repeatList w k1 ++ repeatList w (k2 - k1) := by
    rw [← repeatList_add, hdiff]
  refine ⟨p, w, repeatList w (k2 - k1) ++ q, hw, ?_⟩
  rw [hsplit]
  simp only [List.append_assoc]

theorem is4PowerFree_of_cubeFree {α : Type} {s : List α} (hc : IsCubeFree s) :
    Is4PowerFree s :=
  isKPowerFree_mono (by decide : 3 ≤ 4) hc

theorem kPowerFree_repeat_exponent_lt {α : Type} {k e : Nat} {w s : List α}
    (hs : IsKPowerFree k s) (hw : w ≠ []) (hfac : IsFactor (repeatList w e) s) :
    e < k := by
  match Nat.lt_or_ge e k with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      have hfacK : IsFactor (repeatList w k) s :=
        isFactor_trans (isFactor_repeat_le hge) hfac
      rcases hfacK with ⟨p, q, hpq⟩
      exact False.elim (hs ⟨p, w, q, hw, hpq⟩)

/-- Structural definition of an overlap: a factor `a x a x a = (a :: x) ++ (a :: x) ++ [a]`. -/
def HasOverlap {α : Type} (s : List α) : Prop :=
  ∃ (p x q : List α) (a : α), s = p ++ (a :: x) ++ (a :: x) ++ [a] ++ q

/-- `s` is overlap-free (no factor of the form `a x a x a`). -/
def IsOverlapFree {α : Type} (s : List α) : Prop :=
  ¬ HasOverlap s

/-- Indexed characterization of an overlap: there exist start index `j` and period `m >= 1`
    with `j + 2 * m < s.length` such that `s[j + k] = s[j + m + k]` for every `k <= m`. -/
def HasOverlapIdx {α : Type} (s : List α) : Prop :=
  ∃ (j m : Nat), 1 ≤ m ∧ j + 2 * m < s.length ∧
    ∀ (k : Nat), k ≤ m →
      (h1 : j + k < s.length) → (h2 : j + m + k < s.length) →
        s[j + k] = s[j + m + k]

theorem isCubeFree_of_overlapFree {α : Type} {s : List α} (ho : IsOverlapFree s) :
    IsCubeFree s := by
  intro hc
  rcases hc with ⟨p, w, q, hw, rfl⟩
  cases w with
  | nil => exact hw rfl
  | cons a x =>
      apply ho
      refine ⟨p, x, x ++ q, a, ?_⟩
      simp only [repeatList, List.nil_append, List.append_nil, List.cons_append, List.append_assoc]

theorem is4PowerFree_of_overlapFree {α : Type} {s : List α} (ho : IsOverlapFree s) :
    Is4PowerFree s :=
  is4PowerFree_of_cubeFree (isCubeFree_of_overlapFree ho)

theorem isOverlapFree_of_factor {α : Type} {u s : List α}
    (hfac : IsFactor u s) (hs : IsOverlapFree s) : IsOverlapFree u := by
  intro hu
  rcases hfac with ⟨p0, q0, rfl⟩
  rcases hu with ⟨p1, x, q1, a, rfl⟩
  apply hs
  exact ⟨p0 ++ p1, x, q1 ++ q0, a, by simp only [List.append_assoc]⟩

-- Constructive equivalence `HasOverlap s <-> HasOverlapIdx s`

theorem list_getElem_append_mid {α : Type} (p u q : List α) (k : Nat) (hk : k < u.length)
    (h : p.length + k < (p ++ u ++ q).length) :
    (p ++ u ++ q)[p.length + k] = u[k] := by
  have h1 : p.length + k < (p ++ u).length := by
    simp only [List.length_append]
    omega
  rw [List.getElem_append_left h1]
  have h2 : ¬ (p.length + k < p.length) := by omega
  rw [List.getElem_append_right (Nat.le_of_not_lt h2)]
  have hsub : p.length + k - p.length = k := Nat.add_sub_cancel_left p.length k
  simp only [hsub]

theorem hasOverlapIdx_of_hasOverlap {α : Type} {s : List α} (h : HasOverlap s) :
    HasOverlapIdx s := by
  rcases h with ⟨p, x, q, a, rfl⟩
  let u : List α := a :: x
  let j : Nat := p.length
  let m : Nat := u.length
  refine ⟨j, m, ?_, ?_, ?_⟩
  · show 1 ≤ (a :: x).length
    simp only [List.length_cons]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, j, m, u]
    omega
  · intro k hkm h1 h2
    have hEq1 : p ++ u ++ u ++ [a] ++ q = p ++ u ++ (u ++ [a] ++ q) := by
      simp only [List.append_assoc]
    have hEq2 : p ++ u ++ u ++ [a] ++ q = (p ++ u) ++ u ++ ([a] ++ q) := by
      simp only [List.append_assoc]
    by_cases hlt : k < m
    · have hl : (p ++ u ++ (u ++ [a] ++ q))[p.length + k]'(by simp only [List.length_append]; simp only [List.length_append] at h1; omega) = u[k]'hlt :=
        list_getElem_append_mid p u (u ++ [a] ++ q) k hlt _
      have hr : ((p ++ u) ++ u ++ ([a] ++ q))[(p ++ u).length + k]'(by simp only [List.length_append]; simp only [List.length_append] at h2; omega) = u[k]'hlt :=
        list_getElem_append_mid (p ++ u) u ([a] ++ q) k hlt _
      have hidx2 : j + m + k = (p ++ u).length + k := by
        simp only [List.length_append, j, m]
      have hL : (p ++ u ++ u ++ [a] ++ q)[j + k]'h1 = u[k]'hlt := by
        calc
          (p ++ u ++ u ++ [a] ++ q)[j + k]'h1
              = (p ++ u ++ (u ++ [a] ++ q))[p.length + k]'(by simp only [List.length_append]; simp only [List.length_append] at h1; omega) := by
                congr 1
          _ = u[k]'hlt := hl
      have hR : (p ++ u ++ u ++ [a] ++ q)[j + m + k]'h2 = u[k]'hlt := by
        calc
          (p ++ u ++ u ++ [a] ++ q)[j + m + k]'h2
              = ((p ++ u) ++ u ++ ([a] ++ q))[(p ++ u).length + k]'(by simp only [List.length_append]; simp only [List.length_append] at h2; omega) := by
                congr 1
          _ = u[k]'hlt := hr
      exact Eq.trans hL hR.symm
    · have hkeq : k = m := by omega
      have hL : (p ++ u ++ u ++ [a] ++ q)[j + k]'h1 = a := by
        have hidx : j + k = (p ++ u).length + 0 := by
          simp only [List.length_append, j]
          omega
        have hmpos : 0 < u.length := by simp only [List.length_cons, u]; omega
        have hl := list_getElem_append_mid (p ++ u) u ([a] ++ q) 0 hmpos
          (by simp only [List.length_append, List.length_cons, List.length_nil, u]; omega)
        calc
          (p ++ u ++ u ++ [a] ++ q)[j + k]'h1
              = ((p ++ u) ++ u ++ ([a] ++ q))[(p ++ u).length + 0]'(by simp only [List.length_append, List.length_cons, List.length_nil, u]; omega) := by
                congr 1
          _ = u[0]'hmpos := hl
          _ = a := rfl
      have hR : (p ++ u ++ u ++ [a] ++ q)[j + m + k]'h2 = a := by
        have hidx : j + m + k = (p ++ u ++ u).length + 0 := by
          simp only [List.length_append, j, m]
          omega
        have h1pos : 0 < ([a] : List α).length := Nat.zero_lt_succ 0
        have hr := list_getElem_append_mid (p ++ u ++ u) [a] q 0 h1pos
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        calc
          (p ++ u ++ u ++ [a] ++ q)[j + m + k]'h2
              = ((p ++ u ++ u) ++ [a] ++ q)[(p ++ u ++ u).length + 0]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) := by
                congr 1
          _ = ([a] : List α)[0]'h1pos := hr
          _ = a := rfl
      exact Eq.trans hL hR.symm

theorem list_take_drop_split {α : Type} (s : List α) (a b : Nat) (hab : a ≤ b) :
    s = s.take a ++ (s.drop a).take (b - a) ++ s.drop b := by
  have h1 : s = s.take a ++ s.drop a := (List.take_append_drop a s).symm
  have h2 : s.drop a = (s.drop a).take (b - a) ++ (s.drop a).drop (b - a) :=
    (List.take_append_drop (b - a) (s.drop a)).symm
  have h3 : (s.drop a).drop (b - a) = s.drop b := by
    rw [List.drop_drop]
    have : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [this]
  rw [h3] at h2
  calc
    s = s.take a ++ s.drop a := h1
    _ = s.take a ++ ((s.drop a).take (b - a) ++ s.drop b) := by rw [← h2]
    _ = s.take a ++ (s.drop a).take (b - a) ++ s.drop b := (List.append_assoc _ _ _).symm

theorem list_slice_eq_of_getElem {α : Type} (s : List α) (i1 i2 len : Nat)
    (h1 : i1 + len ≤ s.length) (h2 : i2 + len ≤ s.length)
    (heq : ∀ k : Nat, (hk : k < len) →
      s[i1 + k]'(by omega) = s[i2 + k]'(by omega)) :
    (s.drop i1).take len = (s.drop i2).take len := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro k hk1 hk2
    have hkl : k < len := by
      simp only [List.length_take, List.length_drop] at hk1
      omega
    simp only [List.getElem_take, List.getElem_drop]
    exact heq k hkl

theorem hasOverlap_of_hasOverlapIdx {α : Type} {s : List α} (h : HasOverlapIdx s) :
    HasOverlap s := by
  rcases h with ⟨j, m, hm, hlen, hmatch⟩
  let p : List α := s.take j
  let u1 : List α := (s.drop j).take m
  let u2 : List α := (s.drop (j + m)).take m
  let c : List α := (s.drop (j + 2 * m)).take 1
  let q : List α := s.drop (j + 2 * m + 1)
  have hu1_len : u1.length = m := by
    simp only [List.length_take, List.length_drop, u1]
    omega
  have hu_eq : u1 = u2 :=
    list_slice_eq_of_getElem s j (j + m) m (by omega) (by omega) (fun k hk =>
      hmatch k (Nat.le_of_lt hk) (by omega) (by omega))
  have ha_idx : j < s.length := by omega
  let a : α := s[j]'ha_idx
  have hu1_cons : ∃ x : List α, u1 = a :: x := by
    cases hu : u1 with
    | nil =>
        have : u1.length = 0 := by rw [hu]; rfl
        exact False.elim (by omega)
    | cons hd tl =>
        have hhd : hd = a := by
          have h0 : 0 < u1.length := by omega
          have hget : u1[0]'h0 = hd := by simp only [hu, List.getElem_cons_zero]
          have hget2 : u1[0]'h0 = s[j]'ha_idx := by
            simp only [u1, List.getElem_take, List.getElem_drop, Nat.add_zero]
          exact Eq.trans hget.symm hget2
        exact ⟨tl, by rw [hhd]⟩
  rcases hu1_cons with ⟨x, hux⟩
  have hc_eq : c = [a] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_singleton, c]
      omega
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp only [List.length_singleton] at hk2; omega
      subst hk0
      simp only [c, List.getElem_take, List.getElem_drop, List.getElem_singleton, Nat.add_zero]
      have hkm := hmatch m (Nat.le_refl m) (by omega) (by omega)
      have hk0m := hmatch 0 (Nat.zero_le m) (by omega) (by omega)
      have hidx : j + 2 * m = j + m + m := by omega
      have hstep1 : s[j + 2 * m]'(by omega) = s[j + m + m]'(by omega) := by congr 1
      have hstep2 : s[j + m]'(by omega) = s[j]'ha_idx := by
        have h0eq : j + 0 = j := Nat.add_zero j
        have hmeq : j + m + 0 = j + m := Nat.add_zero (j + m)
        calc
          s[j + m]'(by omega) = s[j + m + 0]'(by omega) := by congr 1
          _ = s[j + 0]'(by omega) := hk0m.symm
          _ = s[j]'ha_idx := by congr 1
      exact Eq.trans hstep1 (Eq.trans hkm.symm hstep2)
  have hdecomp : s = p ++ u1 ++ u2 ++ c ++ q := by
    have s1 := list_take_drop_split s j (j + m) (by omega)
    have s2 := list_take_drop_split (s.drop (j + m)) 0 m (Nat.zero_le m)
    have hd2 : (s.drop (j + m)).drop m = s.drop (j + 2 * m) := by
      rw [List.drop_drop]
      have : j + m + m = j + 2 * m := by omega
      rw [this]
    have s3 := list_take_drop_split (s.drop (j + 2 * m)) 0 1 (Nat.zero_le 1)
    have hd3 : (s.drop (j + 2 * m)).drop 1 = s.drop (j + 2 * m + 1) := by
      rw [List.drop_drop]
    have hsub1 : j + m - j = m := Nat.add_sub_cancel_left j m
    rw [hsub1] at s1
    simp only [List.take_zero, List.drop_zero, List.nil_append, Nat.sub_zero] at s2 s3
    rw [hd2] at s2
    rw [hd3] at s3
    calc
      s = p ++ u1 ++ s.drop (j + m) := s1
      _ = p ++ u1 ++ (u2 ++ s.drop (j + 2 * m)) := by rw [← s2]
      _ = p ++ u1 ++ (u2 ++ (c ++ q)) := by rw [← s3]
      _ = p ++ u1 ++ u2 ++ c ++ q := by simp only [List.append_assoc]
  refine ⟨p, x, q, a, ?_⟩
  rw [← hu_eq, hux, hc_eq] at hdecomp
  exact hdecomp

theorem hasOverlap_iff_hasOverlapIdx {α : Type} (s : List α) :
    HasOverlap s ↔ HasOverlapIdx s :=
  ⟨hasOverlapIdx_of_hasOverlap, hasOverlap_of_hasOverlapIdx⟩

-- ============================================================================
-- SECTION 3: `PowNode` (`PowDetLC`) SEMANTICS & 4-POWER-FREE HEIGHT LOWER BOUND
-- ============================================================================

/-- Power-compressed string expression tree (`PowDetLC`):
    `sym a` emits `[a]` (height 0),
    `cat l r` concatenates `eval l ++ eval r` (height `max(hl, hr) + 1`),
    `pow b e` repeats `(eval b)^e` (height `h(b) + 1`, collapsing ANY `A^e` to `+1`!). -/
inductive PowNode (α : Type) where
  | sym : α → PowNode α
  | cat : PowNode α → PowNode α → PowNode α
  | pow : PowNode α → Nat → PowNode α
deriving DecidableEq, Repr

/-- Exact denotational semantics of `PowNode`. -/
def evalPow {α : Type} : PowNode α → List α
  | .sym a => [a]
  | .cat l r => evalPow l ++ evalPow r
  | .pow b e => repeatList (evalPow b) e

/-- Height of a `PowNode` (`sym` = 0, `cat` = `max + 1`, `pow` = `+1` independent of `e`!). -/
def powHeight {α : Type} : PowNode α → Nat
  | .sym _ => 0
  | .cat l r => Nat.max (powHeight l) (powHeight r) + 1
  | .pow b _ => powHeight b + 1

/-- Node count of a `PowNode`. -/
def powSize {α : Type} : PowNode α → Nat
  | .sym _ => 1
  | .cat l r => powSize l + powSize r + 1
  | .pow b _ => powSize b + 1

/-- Fast length computation matching `(evalPow t).length` in `O(powSize t)` arithmetic ops. -/
def powLen {α : Type} : PowNode α → Nat
  | .sym _ => 1
  | .cat l r => powLen l + powLen r
  | .pow b e => e * powLen b

theorem powLen_eq_evalPow_length {α : Type} :
    ∀ t : PowNode α, powLen t = (evalPow t).length
  | .sym _ => rfl
  | .cat l r => by
      simp only [powLen, evalPow, List.length_append, powLen_eq_evalPow_length l,
        powLen_eq_evalPow_length r]
  | .pow b e => by
      simp only [powLen, evalPow, repeatList_length, powLen_eq_evalPow_length b]

/-- Non-degenerate `PowNode`: every `.pow b e` has positive exponent `e >= 1`. -/
def ValidPowNode {α : Type} : PowNode α → Prop
  | .sym _ => True
  | .cat l r => ValidPowNode l ∧ ValidPowNode r
  | .pow b e => 1 ≤ e ∧ ValidPowNode b

/-- Every `.pow b e` subnode inside `t` satisfies `e <= bound`. -/
def AllPowExponentsLe {α : Type} : PowNode α → Nat → Prop
  | .sym _, _ => True
  | .cat l r, bound => AllPowExponentsLe l bound ∧ AllPowExponentsLe r bound
  | .pow b e, bound => e ≤ bound ∧ AllPowExponentsLe b bound

/-- Structural subnode relation on `PowNode`. -/
inductive IsSubNode {α : Type} : PowNode α → PowNode α → Prop where
  | refl (t : PowNode α) : IsSubNode t t
  | catL {u l r : PowNode α} : IsSubNode u l → IsSubNode u (.cat l r)
  | catR {u l r : PowNode α} : IsSubNode u r → IsSubNode u (.cat l r)
  | powB {u b : PowNode α} {e : Nat} : IsSubNode u b → IsSubNode u (.pow b e)

theorem evalPow_ne_nil_of_valid {α : Type} :
    ∀ {t : PowNode α}, ValidPowNode t → evalPow t ≠ []
  | .sym _, _ => List.cons_ne_nil _ _
  | .cat l r, ⟨hl, _⟩ => by
      intro hnil
      have hl0 : evalPow l = [] := (List.append_eq_nil_iff.mp hnil).1
      exact evalPow_ne_nil_of_valid hl hl0
  | .pow b e, ⟨he, hb⟩ =>
      repeatList_ne_nil (evalPow_ne_nil_of_valid hb) he

theorem evalPow_isFactor_of_valid_subnode {α : Type} {u t : PowNode α}
    (hv : ValidPowNode t) (hsub : IsSubNode u t) : IsFactor (evalPow u) (evalPow t) := by
  induction hsub with
  | refl => exact isFactor_refl _
  | catL _ ih => exact isFactor_trans (ih hv.1) (isFactor_left_append _ _)
  | catR _ ih => exact isFactor_trans (ih hv.2) (isFactor_right_append _ _)
  | powB _ ih => exact isFactor_trans (ih hv.2) (isFactor_repeat_base hv.1)

/-- For ANY valid `PowNode t` evaluating to a `k`-power-free string (`k >= 2`),
    EVERY `pow b e` subnode inside `t` MUST satisfy `e <= k - 1`! -/
theorem powNode_all_exponents_le_of_kPowerFree {α : Type} {k : Nat} (hk : 2 ≤ k) :
    ∀ (t : PowNode α), ValidPowNode t → IsKPowerFree k (evalPow t) →
      AllPowExponentsLe t (k - 1)
  | .sym _, _, _ => trivial
  | .cat l r, ⟨hl, hr⟩, hfree => by
      have hfl : IsKPowerFree k (evalPow l) :=
        isKPowerFree_of_factor (isFactor_left_append (evalPow l) (evalPow r)) hfree
      have hfr : IsKPowerFree k (evalPow r) :=
        isKPowerFree_of_factor (isFactor_right_append (evalPow l) (evalPow r)) hfree
      exact ⟨powNode_all_exponents_le_of_kPowerFree hk l hl hfl,
             powNode_all_exponents_le_of_kPowerFree hk r hr hfr⟩
  | .pow b e, ⟨he, hb⟩, hfree => by
      have hb_ne : evalPow b ≠ [] := evalPow_ne_nil_of_valid hb
      have he_lt : e < k :=
        kPowerFree_repeat_exponent_lt hfree hb_ne (isFactor_refl (evalPow (.pow b e)))
      have hfb : IsKPowerFree k (evalPow b) :=
        isKPowerFree_of_factor (isFactor_repeat_base he) hfree
      exact ⟨by omega, powNode_all_exponents_le_of_kPowerFree hk b hb hfb⟩

/-- Unconditional length ceiling for EVERY `PowNode t` (even without `ValidPowNode`!)
    evaluating to a `k`-power-free string (`k >= 3`):
    `(evalPow t).length <= (k - 1) ^ (powHeight t)`! -/
theorem powNode_length_le_pow_of_kPowerFree {α : Type} {k : Nat} (hk : 3 ≤ k) :
    ∀ (t : PowNode α), IsKPowerFree k (evalPow t) →
      (evalPow t).length ≤ (k - 1) ^ (powHeight t)
  | .sym _, _ => by
      simp only [evalPow, List.length_singleton, powHeight, Nat.pow_zero]
      exact Nat.le_refl 1
  | .cat l r, hfree => by
      have hfl : IsKPowerFree k (evalPow l) :=
        isKPowerFree_of_factor (isFactor_left_append (evalPow l) (evalPow r)) hfree
      have hfr : IsKPowerFree k (evalPow r) :=
        isKPowerFree_of_factor (isFactor_right_append (evalPow l) (evalPow r)) hfree
      have ihl := powNode_length_le_pow_of_kPowerFree hk l hfl
      have ihr := powNode_length_le_pow_of_kPowerFree hk r hfr
      have hb1 : 1 ≤ k - 1 := by omega
      have hb2 : 2 ≤ k - 1 := by omega
      let M := Nat.max (powHeight l) (powHeight r)
      have hlM : (evalPow l).length ≤ (k - 1) ^ M :=
        Nat.le_trans ihl (pow_le_pow_right_nat hb1 (Nat.le_max_left _ _))
      have hrM : (evalPow r).length ≤ (k - 1) ^ M :=
        Nat.le_trans ihr (pow_le_pow_right_nat hb1 (Nat.le_max_right _ _))
      have hsum : (evalPow l).length + (evalPow r).length ≤ 2 * (k - 1) ^ M := by omega
      have hmul : 2 * (k - 1) ^ M ≤ (k - 1) * (k - 1) ^ M :=
        Nat.mul_le_mul_right ((k - 1) ^ M) hb2
      have hpow : (k - 1) * (k - 1) ^ M = (k - 1) ^ (M + 1) := by
        rw [Nat.mul_comm]
        rfl
      simp only [evalPow, List.length_append, powHeight]
      exact Nat.le_trans hsum (Nat.le_trans hmul (by rw [hpow]; exact Nat.le_refl _))
  | .pow b e, hfree => by
      simp only [evalPow, repeatList_length, powHeight]
      cases hb_eq : evalPow b with
      | nil =>
          simp only [List.length_nil, Nat.mul_zero]
          exact Nat.zero_le _
      | cons a rest =>
          have hb_ne : evalPow b ≠ [] := by rw [hb_eq]; exact List.cons_ne_nil a rest
          cases e with
          | zero =>
              simp only [Nat.zero_mul]
              exact Nat.zero_le _
          | succ e' =>
              have he1 : 1 ≤ e' + 1 := Nat.succ_le_succ (Nat.zero_le _)
              have he_lt : e' + 1 < k :=
                kPowerFree_repeat_exponent_lt hfree hb_ne (isFactor_refl (evalPow (.pow b (e' + 1))))
              have he_le : e' + 1 ≤ k - 1 := by omega
              have hfb : IsKPowerFree k (evalPow b) :=
                isKPowerFree_of_factor (isFactor_repeat_base he1) hfree
              have ihb := powNode_length_le_pow_of_kPowerFree hk b hfb
              rw [hb_eq] at ihb
              calc
                (e' + 1) * (a :: rest).length
                    ≤ (k - 1) * (k - 1) ^ (powHeight b) := Nat.mul_le_mul he_le ihb
                _ = (k - 1) ^ (powHeight b) * (k - 1) := Nat.mul_comm _ _
                _ = (k - 1) ^ (powHeight b + 1) := rfl

/-- General `k`-power-free (`k >= 3`) lower bound theorem for ANY `PowNode`:
    covers 4-power-free (`k = 4`, base 3), cube-free (`k = 3`, base 2), and
    empirical closed-UTLC bounded-power families (e.g. `SharedFib_Core` `k = 9`, `SqAlt` `k = 14`). -/
theorem theorem_kPowerFree_forces_powHeight_bound {α : Type} {k : Nat} (hk : 3 ≤ k)
    (s : List α) (hs_ne : s ≠ []) (hs_free : IsKPowerFree k s)
    (t : PowNode α) (heval : evalPow t = s) :
    (ValidPowNode t → AllPowExponentsLe t (k - 1)) ∧
    s.length ≤ (k - 1) ^ (powHeight t) ∧
    natLogBase (k - 1) s.length ≤ powHeight t := by
  have hfree_t : IsKPowerFree k (evalPow t) := by rw [heval]; exact hs_free
  have hlen : s.length ≤ (k - 1) ^ (powHeight t) := by
    rw [← heval]
    exact powNode_length_le_pow_of_kPowerFree hk t hfree_t
  have hs_pos : 1 ≤ s.length := by
    cases s with
    | nil => exact False.elim (hs_ne rfl)
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlog : natLogBase (k - 1) s.length ≤ powHeight t :=
    natLogBase_le_of_le_pow (by omega : 2 ≤ k - 1) hs_pos hlen
  exact ⟨fun hv => powNode_all_exponents_le_of_kPowerFree (by omega) t hv hfree_t, hlen, hlog⟩

/-- **HEADLINE THEOREM 1 (`theorem_4powerFree_forces_powHeight_omega_logM`)**:
    For ANY non-empty string `s : List α` that is **4-power-free** (`Is4PowerFree s`),
    EVERY `PowNode t` evaluating to `s` satisfies:
      (1) If `ValidPowNode t`, every `pow b e` node inside `t` has `e <= 3`;
      (2) `s.length <= 3 ^ (powHeight t)`;
      (3) `natLog3 s.length <= powHeight t`;
      (4) `natLog2 s.length <= 2 * powHeight t` (hence `powHeight t >= natLog2 s.length / 2 = Omega(log |s|)`). -/
theorem theorem_4powerFree_forces_powHeight_omega_logM {α : Type}
    (s : List α) (hs_ne : s ≠ []) (hs_free : Is4PowerFree s)
    (t : PowNode α) (heval : evalPow t = s) :
    (ValidPowNode t → AllPowExponentsLe t 3) ∧
    s.length ≤ 3 ^ (powHeight t) ∧
    natLog3 s.length ≤ powHeight t ∧
    natLog2 s.length ≤ 2 * powHeight t := by
  have hgen := theorem_kPowerFree_forces_powHeight_bound (by decide : 3 ≤ 4) s hs_ne hs_free t heval
  have hlen : s.length ≤ 3 ^ (powHeight t) := hgen.2.1
  have hs_pos : 1 ≤ s.length := by
    cases s with
    | nil => exact False.elim (hs_ne rfl)
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlog3 : natLog3 s.length ≤ powHeight t := by
    rw [natLog3_eq_natLogBase]
    exact hgen.2.2
  have hlog2 : natLog2 s.length ≤ 2 * powHeight t :=
    natLog2_le_double_of_le_three_pow hs_pos hlen
  exact ⟨hgen.1, hlen, hlog3, hlog2⟩

/-- Sharp cube-free specialization (`k = 3`, base `2`):
    EVERY `PowNode` evaluating to a non-empty cube-free string `s` satisfies
    `s.length <= 2 ^ (powHeight t)` and `natLog2 s.length <= powHeight t`! -/
theorem theorem_cubeFree_forces_powHeight_ge_log2 {α : Type}
    (s : List α) (hs_ne : s ≠ []) (hs_free : IsCubeFree s)
    (t : PowNode α) (heval : evalPow t = s) :
    (ValidPowNode t → AllPowExponentsLe t 2) ∧
    s.length ≤ 2 ^ (powHeight t) ∧
    natLog2 s.length ≤ powHeight t := by
  have hgen := theorem_kPowerFree_forces_powHeight_bound (by decide : 3 ≤ 3) s hs_ne hs_free t heval
  refine ⟨hgen.1, hgen.2.1, ?_⟩
  rw [natLog2_eq_natLogBase]
  exact hgen.2.2

-- ============================================================================
-- SECTION 4: `PowDAG` (`RLSLP`) DAG EMBEDDING & CONSTANT-HEIGHT `powTower`
-- ============================================================================

/-- A Run-Length Straight-Line Program / Power DAG (`PowDAG α`) gate.
    Gate `i` references strictly earlier gates `j < i` for acyclicity. -/
inductive PowDAGGate (α : Type) where
  | sym : α → PowDAGGate α
  | cat : Nat → Nat → PowDAGGate α
  | pow : Nat → Nat → PowDAGGate α
deriving DecidableEq, Repr

/-- Acyclic `PowDAG` represented as a list of gates indexed `0 .. d.length - 1`. -/
abbrev PowDAG (α : Type) := List (PowDAGGate α)

/-- Well-formedness: every referenced gate index is strictly smaller than the current gate ID. -/
def PowDAGWellFormed {α : Type} (d : PowDAG α) : Prop :=
  ∀ (i : Nat) (hi : i < d.length),
    match d[i]'hi with
    | .sym _ => True
    | .cat l r => l < i ∧ r < i
    | .pow b _ => b < i

/-- Non-degenerate `PowDAG`: well-formed AND every `.pow b e` gate has `e >= 1`. -/
def ValidPowDAG {α : Type} (d : PowDAG α) : Prop :=
  PowDAGWellFormed d ∧
  ∀ (i : Nat) (hi : i < d.length),
    match d[i]'hi with
    | .sym _ => True
    | .cat _ _ => True
    | .pow _ e => 1 ≤ e

/-- Fuel-indexed unfolding of gate `g` in `PowDAG d` into a `PowNode α` (100% total & constructive!). -/
def unfoldDAGFuel {α : Type} (d : PowDAG α) (defaultSym : α) : Nat → Nat → PowNode α
  | 0, _ => .sym defaultSym
  | fuel + 1, g =>
      if h : g < d.length then
        match d[g]'h with
        | .sym a => .sym a
        | .cat l r => .cat (unfoldDAGFuel d defaultSym fuel l) (unfoldDAGFuel d defaultSym fuel r)
        | .pow b e => .pow (unfoldDAGFuel d defaultSym fuel b) e
      else .sym defaultSym

def unfoldDAG {α : Type} (d : PowDAG α) (defaultSym : α) (g : Nat) : PowNode α :=
  unfoldDAGFuel d defaultSym (g + 1) g

/-- Fuel-indexed exact evaluation and height of a `PowDAG` gate. -/
def evalDAGFuel {α : Type} (d : PowDAG α) (defaultSym : α) : Nat → Nat → List α
  | 0, _ => [defaultSym]
  | fuel + 1, g =>
      if h : g < d.length then
        match d[g]'h with
        | .sym a => [a]
        | .cat l r => evalDAGFuel d defaultSym fuel l ++ evalDAGFuel d defaultSym fuel r
        | .pow b e => repeatList (evalDAGFuel d defaultSym fuel b) e
      else [defaultSym]

def evalDAG {α : Type} (d : PowDAG α) (defaultSym : α) (g : Nat) : List α :=
  evalDAGFuel d defaultSym (g + 1) g

def dagHeightFuel {α : Type} (d : PowDAG α) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, g =>
      if h : g < d.length then
        match d[g]'h with
        | .sym _ => 0
        | .cat l r => Nat.max (dagHeightFuel d fuel l) (dagHeightFuel d fuel r) + 1
        | .pow b _ => dagHeightFuel d fuel b + 1
      else 0

def dagHeight {α : Type} (d : PowDAG α) (g : Nat) : Nat :=
  dagHeightFuel d (g + 1) g

theorem evalPow_unfoldDAGFuel {α : Type} (d : PowDAG α) (defSym : α) :
    ∀ (fuel g : Nat), evalPow (unfoldDAGFuel d defSym fuel g) = evalDAGFuel d defSym fuel g
  | 0, _ => rfl
  | fuel + 1, g => by
      unfold unfoldDAGFuel evalDAGFuel
      by_cases h : g < d.length
      · rw [dif_pos h, dif_pos h]
        cases d[g]'h with
        | sym a => rfl
        | cat l r =>
            simp only [evalPow, evalPow_unfoldDAGFuel d defSym fuel l,
              evalPow_unfoldDAGFuel d defSym fuel r]
        | pow b e =>
            simp only [evalPow, evalPow_unfoldDAGFuel d defSym fuel b]
      · rw [dif_neg h, dif_neg h]; rfl

theorem powHeight_unfoldDAGFuel {α : Type} (d : PowDAG α) (defSym : α) :
    ∀ (fuel g : Nat), powHeight (unfoldDAGFuel d defSym fuel g) = dagHeightFuel d fuel g
  | 0, _ => rfl
  | fuel + 1, g => by
      unfold unfoldDAGFuel dagHeightFuel
      by_cases h : g < d.length
      · rw [dif_pos h, dif_pos h]
        cases d[g]'h with
        | sym _ => rfl
        | cat l r =>
            simp only [powHeight, powHeight_unfoldDAGFuel d defSym fuel l,
              powHeight_unfoldDAGFuel d defSym fuel r]
        | pow b _ =>
            simp only [powHeight, powHeight_unfoldDAGFuel d defSym fuel b]
      · rw [dif_neg h, dif_neg h]; rfl

theorem unfoldDAGFuel_fuel_irrel {α : Type} (d : PowDAG α) (defSym : α)
    (hwf : PowDAGWellFormed d) :
    ∀ (f1 f2 g : Nat), g < f1 → g < f2 → g < d.length →
      unfoldDAGFuel d defSym f1 g = unfoldDAGFuel d defSym f2 g
  | 0, _, _, hf1, _, _ => False.elim (by omega)
  | _, 0, _, _, hf2, _ => False.elim (by omega)
  | f1 + 1, f2 + 1, g, hf1, hf2, hgd => by
      unfold unfoldDAGFuel
      rw [dif_pos hgd, dif_pos hgd]
      have hgate := hwf g hgd
      cases hdg : d[g]'hgd with
      | sym a => rfl
      | cat l r =>
          rw [hdg] at hgate
          dsimp only at hgate ⊢
          have hl := unfoldDAGFuel_fuel_irrel d defSym hwf f1 f2 l
            (by omega) (by omega) (by omega)
          have hr := unfoldDAGFuel_fuel_irrel d defSym hwf f1 f2 r
            (by omega) (by omega) (by omega)
          rw [hl, hr]
      | pow b e =>
          rw [hdg] at hgate
          dsimp only at hgate ⊢
          have hb := unfoldDAGFuel_fuel_irrel d defSym hwf f1 f2 b
            (by omega) (by omega) (by omega)
          rw [hb]

theorem evalDAGFuel_fuel_irrel {α : Type} (d : PowDAG α) (defSym : α)
    (hwf : PowDAGWellFormed d) {f1 f2 g : Nat} (hf1 : g < f1) (hf2 : g < f2) (hgd : g < d.length) :
    evalDAGFuel d defSym f1 g = evalDAGFuel d defSym f2 g := by
  rw [← evalPow_unfoldDAGFuel, ← evalPow_unfoldDAGFuel]
  rw [unfoldDAGFuel_fuel_irrel d defSym hwf f1 f2 g hf1 hf2 hgd]

theorem evalDAG_eq_evalPow_unfold {α : Type} (d : PowDAG α) (defSym : α) (g : Nat) :
    evalPow (unfoldDAG d defSym g) = evalDAG d defSym g :=
  evalPow_unfoldDAGFuel d defSym (g + 1) g

theorem dagHeight_eq_powHeight_unfold {α : Type} (d : PowDAG α) (defSym : α) (g : Nat) :
    powHeight (unfoldDAG d defSym g) = dagHeight d g :=
  powHeight_unfoldDAGFuel d defSym (g + 1) g

/-- Unconditional height lower bound for EVERY `PowDAG` (`RLSLP`) evaluating to a
    4-power-free string `s`, REGARDLESS of how small the DAG size `d.length` is! -/
theorem theorem_powDAG_4powerFree_height_lower_bound {α : Type}
    (d : PowDAG α) (defSym : α) (g : Nat)
    (s : List α) (hs_ne : s ≠ []) (hs_free : Is4PowerFree s)
    (heval : evalDAG d defSym g = s) :
    s.length ≤ 3 ^ (dagHeight d g) ∧
    natLog3 s.length ≤ dagHeight d g ∧
    natLog2 s.length ≤ 2 * dagHeight d g := by
  have hev : evalPow (unfoldDAG d defSym g) = s :=
    Eq.trans (evalDAG_eq_evalPow_unfold d defSym g) heval
  have hmain := theorem_4powerFree_forces_powHeight_omega_logM s hs_ne hs_free
    (unfoldDAG d defSym g) hev
  rw [dagHeight_eq_powHeight_unfold d defSym g] at hmain
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

theorem theorem_powDAG_cubeFree_height_lower_bound {α : Type}
    (d : PowDAG α) (defSym : α) (g : Nat)
    (s : List α) (hs_ne : s ≠ []) (hs_free : IsCubeFree s)
    (heval : evalDAG d defSym g = s) :
    s.length ≤ 2 ^ (dagHeight d g) ∧
    natLog2 s.length ≤ dagHeight d g := by
  have hev : evalPow (unfoldDAG d defSym g) = s :=
    Eq.trans (evalDAG_eq_evalPow_unfold d defSym g) heval
  have hmain := theorem_cubeFree_forces_powHeight_ge_log2 s hs_ne hs_free
    (unfoldDAG d defSym g) hev
  rw [dagHeight_eq_powHeight_unfold d defSym g] at hmain
  exact ⟨hmain.2.1, hmain.2.2⟩

-- Constant-height exponential-length constructions (`powRepeatZero`, `powZeroRun`, `powTower`)

/-- `repeat 0 n` as a height-1 `PowNode`: `pow (sym false) n`. -/
def powRepeatZero (n : Nat) : PowNode Bool := .pow (.sym false) n

theorem evalPow_powRepeatZero (n : Nat) :
    evalPow (powRepeatZero n) = repeatList [false] n := rfl

theorem length_evalPow_powRepeatZero (n : Nat) :
    (evalPow (powRepeatZero n)).length = n := by
  simp only [evalPow_powRepeatZero, repeatList_length, List.length_singleton, Nat.mul_one]

theorem powHeight_powRepeatZero (n : Nat) :
    powHeight (powRepeatZero n) = 1 := rfl

theorem valid_powRepeatZero {n : Nat} (hn : 1 ≤ n) :
    ValidPowNode (powRepeatZero n) := ⟨hn, trivial⟩

/-- `0 ^ (2^k)` as a height-1 `PowNode` of length `2^k`. -/
def powZeroRun (k : Nat) : PowNode Bool := powRepeatZero (2 ^ k)

theorem length_evalPow_powZeroRun (k : Nat) :
    (evalPow (powZeroRun k)).length = 2 ^ k := length_evalPow_powRepeatZero (2 ^ k)

theorem powHeight_powZeroRun (k : Nat) :
    powHeight (powZeroRun k) = 1 := rfl

theorem valid_powZeroRun (k : Nat) : ValidPowNode (powZeroRun k) :=
  valid_powRepeatZero (pow_pos_of_pos 2 (by decide : 1 ≤ 2) k)

/-- `powTower k`: non-trivial binary alternating tower `(01)^(2^(k-1))` (and `0^1^1` at `k = 0`)
    with EXACT length `2^k` and CONSTANT `powHeight = 2` for EVERY `k : Nat`! -/
def powTower : Nat → PowNode Bool
  | 0 => .pow (.pow (.sym false) 1) 1
  | k + 1 => .pow (.cat (.sym false) (.sym true)) (2 ^ k)

theorem powHeight_powTower : ∀ k : Nat, powHeight (powTower k) = 2
  | 0 => rfl
  | _ + 1 => rfl

theorem valid_powTower : ∀ k : Nat, ValidPowNode (powTower k)
  | 0 => ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩
  | k + 1 => ⟨pow_pos_of_pos 2 (by decide : 1 ≤ 2) k, trivial, trivial⟩

theorem length_evalPow_powTower : ∀ k : Nat, (evalPow (powTower k)).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [powTower, evalPow, repeatList_length, List.length_append, List.length_singleton]
      rfl

-- ============================================================================
-- SECTION 5: THUE-MORSE WORDS & CONSTRUCTIVE PROOF OF THUE'S OVERLAP-FREE THEOREM
-- ============================================================================

/-- Single-bit Thue-Morse substitution: `0 -> [0, 1]`, `1 -> [1, 0]`. -/
def tmStep (b : Bool) : List Bool := [b, !b]

/-- Thue-Morse morphism `mu : List Bool -> List Bool`. -/
def tmMorph : List Bool → List Bool
  | [] => []
  | b :: bs => tmStep b ++ tmMorph bs

/-- `k`-th Thue-Morse word (`tmWord 0 = [false]`, `tmWord (k + 1) = tmMorph (tmWord k)`). -/
def tmWord : Nat → List Bool
  | 0 => [false]
  | k + 1 => tmMorph (tmWord k)

/-- Bitwise complement of a word (gives the dual Thue-Morse word `tmWordComp k`). -/
def flipBits (w : List Bool) : List Bool := w.map (!·)

def tmWordComp (k : Nat) : List Bool := flipBits (tmWord k)

theorem tmMorph_nil : tmMorph [] = [] := rfl

theorem tmMorph_cons (b : Bool) (bs : List Bool) :
    tmMorph (b :: bs) = b :: (!b) :: tmMorph bs := rfl

theorem tmMorph_append (u v : List Bool) :
    tmMorph (u ++ v) = tmMorph u ++ tmMorph v := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.cons_append, tmMorph_cons, ih]

theorem tmMorph_flipBits (w : List Bool) :
    tmMorph (flipBits w) = flipBits (tmMorph w) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [flipBits, List.map_cons, tmMorph_cons]
      have hnn : (!(!b)) = b := Bool.not_not b
      rw [hnn]
      exact congrArg (fun rest => (!b) :: b :: rest) ih

theorem tmMorph_length (w : List Bool) : (tmMorph w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [tmMorph_cons, List.length_cons, ih]
      omega

theorem tmWord_length : ∀ k : Nat, (tmWord k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [tmWord, tmMorph_length, tmWord_length k]
      rw [Nat.mul_comm]
      rfl

theorem tmWord_ne_nil (k : Nat) : tmWord k ≠ [] := by
  intro hnil
  have hlen : (tmWord k).length = 0 := by rw [hnil]; rfl
  rw [tmWord_length] at hlen
  have hpos : 1 ≤ 2 ^ k := pow_pos_of_pos 2 (by decide : 1 ≤ 2) k
  omega

theorem tmWord_succ_eq_append : ∀ k : Nat, tmWord (k + 1) = tmWord k ++ tmWordComp k
  | 0 => rfl
  | k + 1 => by
      calc
        tmWord (k + 2) = tmMorph (tmWord (k + 1)) := rfl
        _ = tmMorph (tmWord k ++ tmWordComp k) := by rw [tmWord_succ_eq_append k]
        _ = tmMorph (tmWord k) ++ tmMorph (tmWordComp k) := tmMorph_append _ _
        _ = tmWord (k + 1) ++ flipBits (tmMorph (tmWord k)) := by
            simp only [tmWordComp, tmMorph_flipBits]; rfl
        _ = tmWord (k + 1) ++ tmWordComp (k + 1) := rfl

theorem flipBits_flipBits : ∀ xs : List Bool, flipBits (flipBits xs) = xs
  | [] => rfl
  | b :: bs => by
      simp only [flipBits, List.map_cons, Bool.not_not]
      exact congrArg (b :: ·) (flipBits_flipBits bs)

theorem tmWordComp_succ_eq_append (k : Nat) :
    tmWordComp (k + 1) = tmWordComp k ++ tmWord k := by
  unfold tmWordComp
  rw [tmWord_succ_eq_append k]
  unfold flipBits
  rw [List.map_append]
  have hinv : flipBits (flipBits (tmWord k)) = tmWord k := flipBits_flipBits (tmWord k)
  unfold tmWordComp flipBits at hinv ⊢
  rw [hinv]

-- Exact constructive indexing lemmas for `tmMorph w`

theorem tmMorph_getElem_even (w : List Bool) :
    ∀ (i : Nat) (hi : i < w.length) (h2i : 2 * i < (tmMorph w).length),
      (tmMorph w)[2 * i]'h2i = w[i]'hi := by
  induction w with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons b bs ih =>
      intro i hi h2i
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j < bs.length := by simp only [List.length_cons] at hi; omega
          have h2j : 2 * j < (tmMorph bs).length := by rw [tmMorph_length]; omega
          have hidx : 2 * (j + 1) = (2 * j) + 2 := by omega
          calc
            (tmMorph (b :: bs))[2 * (j + 1)]'h2i
                = (b :: (!b) :: tmMorph bs)[(2 * j) + 2]'(by rw [← hidx]; exact h2i) := by congr 1
            _ = (tmMorph bs)[2 * j]'h2j := rfl
            _ = bs[j]'hj := ih j hj h2j
            _ = (b :: bs)[j + 1]'hi := rfl

theorem tmMorph_getElem_odd (w : List Bool) :
    ∀ (i : Nat) (hi : i < w.length) (h2i : 2 * i + 1 < (tmMorph w).length),
      (tmMorph w)[2 * i + 1]'h2i = !(w[i]'hi) := by
  induction w with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons b bs ih =>
      intro i hi h2i
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j < bs.length := by simp only [List.length_cons] at hi; omega
          have h2j : 2 * j + 1 < (tmMorph bs).length := by rw [tmMorph_length]; omega
          have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          calc
            (tmMorph (b :: bs))[2 * (j + 1) + 1]'h2i
                = (b :: (!b) :: tmMorph bs)[(2 * j + 1) + 2]'(by rw [← hidx]; exact h2i) := by congr 1
            _ = (tmMorph bs)[2 * j + 1]'h2j := rfl
            _ = !(bs[j]'hj) := ih j hj h2j
            _ = !((b :: bs)[j + 1]'hi) := rfl

theorem tmMorph_even_pair (w : List Bool) (p : Nat) (heven : p % 2 = 0)
    (hp : p < (tmMorph w).length) (hp1 : p + 1 < (tmMorph w).length) :
    (tmMorph w)[p + 1]'hp1 = !((tmMorph w)[p]'hp) := by
  have hlen : (tmMorph w).length = 2 * w.length := tmMorph_length w
  let i := p / 2
  have hp_eq : p = 2 * i := by omega
  have hi : i < w.length := by omega
  have hL : (tmMorph w)[p + 1]'hp1 = !(w[i]'hi) := by
    calc
      (tmMorph w)[p + 1]'hp1 = (tmMorph w)[2 * i + 1]'(by omega) := by congr 1; omega
      _ = !(w[i]'hi) := tmMorph_getElem_odd w i hi (by omega)
  have hR : (tmMorph w)[p]'hp = w[i]'hi := by
    calc
      (tmMorph w)[p]'hp = (tmMorph w)[2 * i]'(by omega) := by congr 1
      _ = w[i]'hi := tmMorph_getElem_even w i hi (by omega)
  rw [hL, hR]

theorem bool_not_inj {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.noConfusion h)

theorem bool_ne_not (b : Bool) : (!b) ≠ b := by
  cases b <;> intro h <;> exact Bool.noConfusion h

/-- **KEY LEMMA A (Unconditional Odd-Length Overlap Exclusion)**:
    For ANY `w : List Bool` (with NO hypothesis on `w`!), `tmMorph w` can NEVER have
    an odd-length overlap! Because `m` is odd, for every `k < m` either `j + k` is even
    or `j + k + m` is even, forcing `M[j + k + 1] = !(M[j + k])` across all `k < m`,
    so `M[j + m] = !(M[j])`, contradicting `M[j + m] = M[j]`! -/
theorem tmMorph_no_odd_overlap (w : List Bool) (j m : Nat) (hodd : m % 2 = 1)
    (hlen : j + 2 * m < (tmMorph w).length)
    (hmatch : ∀ (k : Nat), k ≤ m →
      (h1 : j + k < (tmMorph w).length) → (h2 : j + m + k < (tmMorph w).length) →
        (tmMorph w)[j + k]'h1 = (tmMorph w)[j + m + k]'h2) :
    False := by
  have halt_step : ∀ (k : Nat), k < m →
      (h1 : j + k < (tmMorph w).length) → (h2 : j + k + 1 < (tmMorph w).length) →
        (tmMorph w)[j + k + 1]'h2 = !((tmMorph w)[j + k]'h1) := by
    intro k hkm h1 h2
    have hmod : (j + k) % 2 = 0 ∨ (j + k) % 2 = 1 := nat_mod_two_cases (j + k)
    cases hmod with
    | inl hev =>
        exact tmMorph_even_pair w (j + k) hev h1 h2
    | inr hodd_jk =>
        have hev_shift : (j + m + k) % 2 = 0 := by omega
        have h3 : j + m + k < (tmMorph w).length := by omega
        have h4 : j + m + k + 1 < (tmMorph w).length := by omega
        have hpair : (tmMorph w)[j + m + k + 1]'h4 = !((tmMorph w)[j + m + k]'h3) :=
          tmMorph_even_pair w (j + m + k) hev_shift h3 h4
        have hm0 : (tmMorph w)[j + k]'h1 = (tmMorph w)[j + m + k]'h3 :=
          hmatch k (Nat.le_of_lt hkm) h1 h3
        have hm1 : (tmMorph w)[j + k + 1]'h2 = (tmMorph w)[j + m + (k + 1)]'(by omega) :=
          hmatch (k + 1) hkm h2 (by omega)
        calc
          (tmMorph w)[j + k + 1]'h2
              = (tmMorph w)[j + m + (k + 1)]'(by omega) := hm1
          _ = (tmMorph w)[j + m + k + 1]'h4 := by congr 1
          _ = !((tmMorph w)[j + m + k]'h3) := hpair
          _ = !((tmMorph w)[j + k]'h1) := by rw [hm0]
  have hj0 : j < (tmMorph w).length := by omega
  have halt_ind : ∀ (t : Nat), t ≤ m → (ht : j + t < (tmMorph w).length) →
      (t % 2 = 0 → (tmMorph w)[j + t]'ht = (tmMorph w)[j]'hj0) ∧
      (t % 2 = 1 → (tmMorph w)[j + t]'ht = !((tmMorph w)[j]'hj0)) := by
    intro t
    induction t with
    | zero =>
        intro _ ht
        refine ⟨fun _ => by congr 1, fun h1 => False.elim (by omega)⟩
    | succ t' ih =>
        intro ht_le ht
        have hprev : j + t' < (tmMorph w).length := by omega
        have hih := ih (by omega) hprev
        have hst := halt_step t' (by omega) hprev (by omega)
        have hassoc : (tmMorph w)[j + (t' + 1)]'ht = (tmMorph w)[j + t' + 1]'(by omega) := by
          congr 1
        refine ⟨?_, ?_⟩
        · intro h0
          have hprev1 : t' % 2 = 1 := by omega
          rw [hassoc, hst, hih.2 hprev1, Bool.not_not]
        · intro h1
          have hprev0 : t' % 2 = 0 := by omega
          rw [hassoc, hst, hih.1 hprev0]
  have hjm : j + m < (tmMorph w).length := by omega
  have hfrom_alt : (tmMorph w)[j + m]'hjm = !((tmMorph w)[j]'hj0) :=
    (halt_ind m (Nat.le_refl m) hjm).2 hodd
  have hfrom_ov : (tmMorph w)[j]'hj0 = (tmMorph w)[j + m]'hjm := by
    have h0 := hmatch 0 (Nat.zero_le m) (by omega) (by omega)
    calc
      (tmMorph w)[j]'hj0 = (tmMorph w)[j + 0]'(by omega) := by congr 1
      _ = (tmMorph w)[j + m + 0]'(by omega) := h0
      _ = (tmMorph w)[j + m]'hjm := by congr 1
  exact bool_ne_not ((tmMorph w)[j]'hj0) (Eq.trans hfrom_alt.symm hfrom_ov.symm)

/-- **KEY LEMMA B (Even-Length Overlap Pullback)**:
    Any even-length overlap (`m = 2 * r`, `r >= 1`) in `tmMorph w` pulls back directly
    (whether `j` is even OR odd!) to an overlap of length `r` at index `j / 2` in `w`! -/
theorem tmMorph_even_overlap_pullback (w : List Bool) (j m : Nat) (hm : 1 ≤ m)
    (heven_m : m % 2 = 0) (hlen : j + 2 * m < (tmMorph w).length)
    (hmatch : ∀ (k : Nat), k ≤ m →
      (h1 : j + k < (tmMorph w).length) → (h2 : j + m + k < (tmMorph w).length) →
        (tmMorph w)[j + k]'h1 = (tmMorph w)[j + m + k]'h2) :
    HasOverlapIdx w := by
  have hlenM : (tmMorph w).length = 2 * w.length := tmMorph_length w
  let s := j / 2
  let r := m / 2
  have hm_eq : m = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hs_bound : s + 2 * r < w.length := by omega
  refine ⟨s, r, hr1, hs_bound, ?_⟩
  intro t ht h1 h2
  have h2t_le : 2 * t ≤ m := by omega
  have hmodj : j % 2 = 0 ∨ j % 2 = 1 := nat_mod_two_cases j
  cases hmodj with
  | inl hevj =>
      have hj_eq : j = 2 * s := by omega
      have ha1 : j + 2 * t < (tmMorph w).length := by omega
      have ha2 : j + m + 2 * t < (tmMorph w).length := by omega
      have hm_at := hmatch (2 * t) h2t_le ha1 ha2
      have hL : w[s + t]'h1 = (tmMorph w)[j + 2 * t]'ha1 := by
        calc
          w[s + t]'h1 = (tmMorph w)[2 * (s + t)]'(by omega) :=
            (tmMorph_getElem_even w (s + t) h1 (by omega)).symm
          _ = (tmMorph w)[j + 2 * t]'ha1 := by congr 1; omega
      have hR : (tmMorph w)[j + m + 2 * t]'ha2 = w[s + r + t]'h2 := by
        calc
          (tmMorph w)[j + m + 2 * t]'ha2
              = (tmMorph w)[2 * (s + r + t)]'(by omega) := by congr 1; omega
          _ = w[s + r + t]'h2 := tmMorph_getElem_even w (s + r + t) h2 (by omega)
      exact Eq.trans hL (Eq.trans hm_at hR)
  | inr hoddj =>
      have hj_eq : j = 2 * s + 1 := by omega
      have ha1 : j + 2 * t < (tmMorph w).length := by omega
      have ha2 : j + m + 2 * t < (tmMorph w).length := by omega
      have hm_at := hmatch (2 * t) h2t_le ha1 ha2
      have hL : (!(w[s + t]'h1)) = (tmMorph w)[j + 2 * t]'ha1 := by
        calc
          (!(w[s + t]'h1)) = (tmMorph w)[2 * (s + t) + 1]'(by omega) :=
            (tmMorph_getElem_odd w (s + t) h1 (by omega)).symm
          _ = (tmMorph w)[j + 2 * t]'ha1 := by congr 1; omega
      have hR : (tmMorph w)[j + m + 2 * t]'ha2 = (!(w[s + r + t]'h2)) := by
        calc
          (tmMorph w)[j + m + 2 * t]'ha2
              = (tmMorph w)[2 * (s + r + t) + 1]'(by omega) := by congr 1; omega
          _ = (!(w[s + r + t]'h2)) := tmMorph_getElem_odd w (s + r + t) h2 (by omega)
      exact bool_not_inj (Eq.trans hL (Eq.trans hm_at hR))

/-- **THUE'S MORPHISM PRESERVATION THEOREM (`theorem_tmMorph_preserves_overlapFree`)**:
    `tmMorph` preserves overlap-freeness unconditionally (100% constructive!). -/
theorem theorem_tmMorph_preserves_overlapFree {w : List Bool} (hw : IsOverlapFree w) :
    IsOverlapFree (tmMorph w) := by
  intro hov
  rcases hasOverlapIdx_of_hasOverlap hov with ⟨j, m, hm, hlen, hmatch⟩
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := nat_mod_two_cases m
  cases hmod with
  | inl heven =>
      have hw_idx : HasOverlapIdx w :=
        tmMorph_even_overlap_pullback w j m hm heven hlen hmatch
      exact hw (hasOverlap_of_hasOverlapIdx hw_idx)
  | inr hodd =>
      exact tmMorph_no_odd_overlap w j m hodd hlen hmatch

/-- Base case: `tmWord 0 = [false]` is overlap-free. -/
theorem tmWord_zero_overlapFree : IsOverlapFree (tmWord 0) := by
  intro hov
  rcases hasOverlapIdx_of_hasOverlap hov with ⟨j, m, hm, hlen, _⟩
  simp only [tmWord, List.length_singleton] at hlen
  omega

/-- **THUE'S THEOREM (`theorem_tmWord_overlapFree`)**:
    Every Thue-Morse word `tmWord k` (`k : Nat`) is overlap-free! -/
theorem theorem_tmWord_overlapFree : ∀ k : Nat, IsOverlapFree (tmWord k)
  | 0 => tmWord_zero_overlapFree
  | k + 1 => theorem_tmMorph_preserves_overlapFree (theorem_tmWord_overlapFree k)

theorem theorem_tmWord_cubeFree (k : Nat) : IsCubeFree (tmWord k) :=
  isCubeFree_of_overlapFree (theorem_tmWord_overlapFree k)

theorem theorem_tmWord_4powerFree (k : Nat) : Is4PowerFree (tmWord k) :=
  is4PowerFree_of_overlapFree (theorem_tmWord_overlapFree k)

/-- **HEADLINE THEOREM 2 (`theorem_thueMorse_4powerFree_height_lower_bound`)**:
    For EVERY `k : Nat`, `tmWord k` has length `2 ^ k`, is overlap-free (hence cube-free
    and 4-power-free!), and unconditionally forces on EVERY `PowNode t` evaluating to `tmWord k`:
      - `3 ^ (powHeight t) >= 2 ^ k`,
      - `k / 2 <= powHeight t` (and sharply `17 * k <= 27 * powHeight t`, AND via cube-free
        even `2 ^ k <= 2 ^ (powHeight t)` hence `k <= powHeight t`!),
      - if `ValidPowNode t`, `AllPowExponentsLe t 3` (and even `AllPowExponentsLe t 2`),
    contrasting sharply with `powTower k` (`len = 2 ^ k`, `powHeight = 2`) and
    `powZeroRun k` (`len = 2 ^ k`, `powHeight = 1`)! -/
theorem theorem_thueMorse_4powerFree_height_lower_bound (k : Nat) :
    (tmWord k).length = 2 ^ k ∧
    IsOverlapFree (tmWord k) ∧
    IsCubeFree (tmWord k) ∧
    Is4PowerFree (tmWord k) ∧
    (∀ t : PowNode Bool, evalPow t = tmWord k →
      (ValidPowNode t → AllPowExponentsLe t 3) ∧
      2 ^ k ≤ 3 ^ (powHeight t) ∧
      k / 2 ≤ powHeight t ∧
      17 * k ≤ 27 * powHeight t ∧
      k ≤ powHeight t) ∧
    ((evalPow (powTower k)).length = 2 ^ k ∧ powHeight (powTower k) = 2 ∧ ValidPowNode (powTower k)) ∧
    ((evalPow (powZeroRun k)).length = 2 ^ k ∧ powHeight (powZeroRun k) = 1 ∧ ValidPowNode (powZeroRun k)) := by
  have hlen := tmWord_length k
  have hov := theorem_tmWord_overlapFree k
  have hcub := isCubeFree_of_overlapFree hov
  have h4 := is4PowerFree_of_cubeFree hcub
  refine ⟨hlen, hov, hcub, h4, ?_, ?_, ?_⟩
  · intro t heval
    have h4b := theorem_4powerFree_forces_powHeight_omega_logM (tmWord k) (tmWord_ne_nil k) h4 t heval
    have hcb := theorem_cubeFree_forces_powHeight_ge_log2 (tmWord k) (tmWord_ne_nil k) hcub t heval
    have h3pow : 2 ^ k ≤ 3 ^ (powHeight t) := by rw [← hlen]; exact h4b.2.1
    have h2pow : 2 ^ k ≤ 2 ^ (powHeight t) := by rw [← hlen]; exact hcb.2.1
    exact ⟨h4b.1,
           h3pow,
           two_pow_le_three_pow_implies_half_le h3pow,
           two_pow_le_three_pow_implies_17_27 h3pow,
           pow_le_pow_cancel_nat (by decide : 2 ≤ 2) h2pow⟩
  · exact ⟨length_evalPow_powTower k, powHeight_powTower k, valid_powTower k⟩
  · exact ⟨length_evalPow_powZeroRun k, powHeight_powZeroRun k, valid_powZeroRun k⟩

-- ============================================================================
-- SECTION 6: SMALL `PowDAG` (`O(k)` SIZE) VS FORCED `Omega(k)` HEIGHT SEPARATION
-- ============================================================================

/-- Explicit `O(k)`-gate `PowDAG` (`|D| = 2 * k + 2`) generating BOTH `tmWord k` (at gate `2 * k`)
    and `tmWordComp k` (at gate `2 * k + 1`):
      gate 0 = sym false (`tmWord 0`), gate 1 = sym true (`tmWordComp 0`),
      gate `2*(i+1)` = cat `(2*i)` `(2*i + 1)`,
      gate `2*(i+1) + 1` = cat `(2*i + 1)` `(2*i)`! -/
def tmPowDAG : Nat → PowDAG Bool
  | 0 => [.sym false, .sym true]
  | k + 1 => tmPowDAG k ++ [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)]

theorem tmPowDAG_length : ∀ k : Nat, (tmPowDAG k).length = 2 * k + 2
  | 0 => rfl
  | k + 1 => by
      simp only [tmPowDAG, List.length_append, tmPowDAG_length k, List.length_cons, List.length_nil]
      omega

theorem tmPowDAG_prefix_getElem (k : Nat) (g : Nat) (hg : g < (tmPowDAG k).length) :
    (tmPowDAG (k + 1))[g]'(by simp only [tmPowDAG_length] at hg ⊢; omega) =
      (tmPowDAG k)[g]'hg := by
  show (tmPowDAG k ++ [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)])[g]'_ = (tmPowDAG k)[g]'hg
  exact List.getElem_append_left hg

theorem tmPowDAG_wellFormed : ∀ k : Nat, PowDAGWellFormed (tmPowDAG k)
  | 0 => by
      intro i hi
      cases i with
      | zero => trivial
      | succ j =>
          cases j with
          | zero => trivial
          | succ _ =>
              simp only [tmPowDAG, List.length_cons, List.length_nil] at hi
              exact False.elim (by omega)
  | k + 1 => by
      intro i hi
      have hlen_k : (tmPowDAG k).length = 2 * k + 2 := tmPowDAG_length k
      by_cases hlt : i < (tmPowDAG k).length
      · have hget := tmPowDAG_prefix_getElem k i hlt
        rw [hget]
        exact tmPowDAG_wellFormed k i hlt
      · have hlen_s : (tmPowDAG (k + 1)).length = 2 * (k + 1) + 2 := tmPowDAG_length (k + 1)
        by_cases heq : i = 2 * k + 2
        · subst heq
          have hget : (tmPowDAG (k + 1))[2 * k + 2]'hi = .cat (2 * k) (2 * k + 1) := by
            unfold tmPowDAG
            have hge : (tmPowDAG k).length ≤ 2 * k + 2 := by omega
            rw [List.getElem_append_right hge]
            have hsub : 2 * k + 2 - (tmPowDAG k).length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
          rw [hget]
          exact ⟨by omega, by omega⟩
        · have heq2 : i = 2 * k + 3 := by omega
          subst heq2
          have hget : (tmPowDAG (k + 1))[2 * k + 3]'hi = .cat (2 * k + 1) (2 * k) := by
            unfold tmPowDAG
            have hge : (tmPowDAG k).length ≤ 2 * k + 3 := by omega
            rw [List.getElem_append_right hge]
            have hsub : 2 * k + 3 - (tmPowDAG k).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hget]
          exact ⟨by omega, by omega⟩

theorem evalDAGFuel_append_prefix {α : Type} (d ext : PowDAG α) (defSym : α)
    (hwf : PowDAGWellFormed d) :
    ∀ (fuel g : Nat), g < d.length →
      evalDAGFuel (d ++ ext) defSym fuel g = evalDAGFuel d defSym fuel g
  | 0, _, _ => rfl
  | fuel + 1, g, hgd => by
      unfold evalDAGFuel
      have hge : g < (d ++ ext).length := by simp only [List.length_append]; omega
      rw [dif_pos hge, dif_pos hgd]
      rw [List.getElem_append_left hgd]
      have hgate := hwf g hgd
      cases hd : d[g]'hgd with
      | sym _ => rfl
      | cat l r =>
          rw [hd] at hgate
          dsimp only at hgate ⊢
          rw [evalDAGFuel_append_prefix d ext defSym hwf fuel l (by omega),
              evalDAGFuel_append_prefix d ext defSym hwf fuel r (by omega)]
      | pow b e =>
          rw [hd] at hgate
          dsimp only at hgate ⊢
          rw [evalDAGFuel_append_prefix d ext defSym hwf fuel b (by omega)]

theorem dagHeightFuel_append_prefix {α : Type} (d ext : PowDAG α)
    (hwf : PowDAGWellFormed d) :
    ∀ (fuel g : Nat), g < d.length →
      dagHeightFuel (d ++ ext) fuel g = dagHeightFuel d fuel g
  | 0, _, _ => rfl
  | fuel + 1, g, hgd => by
      unfold dagHeightFuel
      have hge : g < (d ++ ext).length := by simp only [List.length_append]; omega
      rw [dif_pos hge, dif_pos hgd]
      rw [List.getElem_append_left hgd]
      have hgate := hwf g hgd
      cases hd : d[g]'hgd with
      | sym _ => rfl
      | cat l r =>
          rw [hd] at hgate
          dsimp only at hgate ⊢
          rw [dagHeightFuel_append_prefix d ext hwf fuel l (by omega),
              dagHeightFuel_append_prefix d ext hwf fuel r (by omega)]
      | pow b _ =>
          rw [hd] at hgate
          dsimp only at hgate ⊢
          rw [dagHeightFuel_append_prefix d ext hwf fuel b (by omega)]

theorem dagHeightFuel_fuel_irrel {α : Type} (d : PowDAG α) (hwf : PowDAGWellFormed d) :
    ∀ (f1 f2 g : Nat), g < f1 → g < f2 → g < d.length →
      dagHeightFuel d f1 g = dagHeightFuel d f2 g
  | 0, _, _, hf1, _, _ => False.elim (by omega)
  | _, 0, _, _, hf2, _ => False.elim (by omega)
  | f1 + 1, f2 + 1, g, hf1, hf2, hgd => by
      unfold dagHeightFuel
      rw [dif_pos hgd, dif_pos hgd]
      have hgate := hwf g hgd
      cases hdg : d[g]'hgd with
      | sym _ => rfl
      | cat l r =>
          rw [hdg] at hgate
          dsimp only at hgate ⊢
          rw [dagHeightFuel_fuel_irrel d hwf f1 f2 l (by omega) (by omega) (by omega),
              dagHeightFuel_fuel_irrel d hwf f1 f2 r (by omega) (by omega) (by omega)]
      | pow b _ =>
          rw [hdg] at hgate
          dsimp only at hgate ⊢
          rw [dagHeightFuel_fuel_irrel d hwf f1 f2 b (by omega) (by omega) (by omega)]

theorem tmPowDAG_eval_exact : ∀ k : Nat,
    evalDAG (tmPowDAG k) false (2 * k) = tmWord k ∧
    evalDAG (tmPowDAG k) false (2 * k + 1) = tmWordComp k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      have ih := tmPowDAG_eval_exact k
      have hwf_k := tmPowDAG_wellFormed k
      have hlen_k := tmPowDAG_length k
      have hlen_s := tmPowDAG_length (k + 1)
      have heval_even : evalDAG (tmPowDAG (k + 1)) false (2 * (k + 1)) = tmWord (k + 1) := by
        unfold evalDAG evalDAGFuel
        have hlt : 2 * (k + 1) < (tmPowDAG (k + 1)).length := by omega
        rw [dif_pos hlt]
        have hget : (tmPowDAG (k + 1))[2 * (k + 1)]'hlt = .cat (2 * k) (2 * k + 1) := by
          unfold tmPowDAG
          have hge : (tmPowDAG k).length ≤ 2 * (k + 1) := by omega
          rw [List.getElem_append_right hge]
          have hsub : 2 * (k + 1) - (tmPowDAG k).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        rw [hget]
        have hpref1 := evalDAGFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] false hwf_k
          (2 * (k + 1)) (2 * k) (by omega)
        have hpref2 := evalDAGFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] false hwf_k
          (2 * (k + 1)) (2 * k + 1) (by omega)
        have hirr1 := evalDAGFuel_fuel_irrel (tmPowDAG k) false hwf_k
          (f1 := 2 * (k + 1)) (f2 := 2 * k + 1) (g := 2 * k) (by omega) (by omega) (by omega)
        have hirr2 := evalDAGFuel_fuel_irrel (tmPowDAG k) false hwf_k
          (f1 := 2 * (k + 1)) (f2 := 2 * k + 2) (g := 2 * k + 1) (by omega) (by omega) (by omega)
        show evalDAGFuel (tmPowDAG (k + 1)) false (2 * (k + 1)) (2 * k) ++
             evalDAGFuel (tmPowDAG (k + 1)) false (2 * (k + 1)) (2 * k + 1) = tmWord (k + 1)
        unfold tmPowDAG
        rw [hpref1, hpref2, hirr1, hirr2]
        rw [tmWord_succ_eq_append k]
        change evalDAG (tmPowDAG k) false (2 * k) ++ evalDAG (tmPowDAG k) false (2 * k + 1) =
          tmWord k ++ tmWordComp k
        rw [ih.1, ih.2]
      have heval_odd : evalDAG (tmPowDAG (k + 1)) false (2 * (k + 1) + 1) = tmWordComp (k + 1) := by
        unfold evalDAG evalDAGFuel
        have hlt : 2 * (k + 1) + 1 < (tmPowDAG (k + 1)).length := by omega
        rw [dif_pos hlt]
        have hget : (tmPowDAG (k + 1))[2 * (k + 1) + 1]'hlt = .cat (2 * k + 1) (2 * k) := by
          unfold tmPowDAG
          have hge : (tmPowDAG k).length ≤ 2 * (k + 1) + 1 := by omega
          rw [List.getElem_append_right hge]
          have hsub : 2 * (k + 1) + 1 - (tmPowDAG k).length = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hget]
        have hpref1 := evalDAGFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] false hwf_k
          (2 * (k + 1) + 1) (2 * k + 1) (by omega)
        have hpref2 := evalDAGFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] false hwf_k
          (2 * (k + 1) + 1) (2 * k) (by omega)
        have hirr1 := evalDAGFuel_fuel_irrel (tmPowDAG k) false hwf_k
          (f1 := 2 * (k + 1) + 1) (f2 := 2 * k + 2) (g := 2 * k + 1) (by omega) (by omega) (by omega)
        have hirr2 := evalDAGFuel_fuel_irrel (tmPowDAG k) false hwf_k
          (f1 := 2 * (k + 1) + 1) (f2 := 2 * k + 1) (g := 2 * k) (by omega) (by omega) (by omega)
        show evalDAGFuel (tmPowDAG (k + 1)) false (2 * (k + 1) + 1) (2 * k + 1) ++
             evalDAGFuel (tmPowDAG (k + 1)) false (2 * (k + 1) + 1) (2 * k) = tmWordComp (k + 1)
        unfold tmPowDAG
        rw [hpref1, hpref2, hirr1, hirr2]
        rw [tmWordComp_succ_eq_append k]
        change evalDAG (tmPowDAG k) false (2 * k + 1) ++ evalDAG (tmPowDAG k) false (2 * k) =
          tmWordComp k ++ tmWord k
        rw [ih.2, ih.1]
      exact ⟨heval_even, heval_odd⟩

theorem tmPowDAG_height_exact : ∀ k : Nat,
    dagHeight (tmPowDAG k) (2 * k) = k ∧
    dagHeight (tmPowDAG k) (2 * k + 1) = k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      have ih := tmPowDAG_height_exact k
      have hwf_k := tmPowDAG_wellFormed k
      have hlen_k := tmPowDAG_length k
      have hlen_s := tmPowDAG_length (k + 1)
      have hh_even : dagHeight (tmPowDAG (k + 1)) (2 * (k + 1)) = k + 1 := by
        unfold dagHeight dagHeightFuel
        have hlt : 2 * (k + 1) < (tmPowDAG (k + 1)).length := by omega
        rw [dif_pos hlt]
        have hget : (tmPowDAG (k + 1))[2 * (k + 1)]'hlt = .cat (2 * k) (2 * k + 1) := by
          unfold tmPowDAG
          have hge : (tmPowDAG k).length ≤ 2 * (k + 1) := by omega
          rw [List.getElem_append_right hge]
          have hsub : 2 * (k + 1) - (tmPowDAG k).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        rw [hget]
        have hp1 := dagHeightFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] hwf_k
          (2 * (k + 1)) (2 * k) (by omega)
        have hp2 := dagHeightFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] hwf_k
          (2 * (k + 1)) (2 * k + 1) (by omega)
        have hi1 := dagHeightFuel_fuel_irrel (tmPowDAG k) hwf_k
          (2 * (k + 1)) (2 * k + 1) (2 * k) (by omega) (by omega) (by omega)
        have hi2 := dagHeightFuel_fuel_irrel (tmPowDAG k) hwf_k
          (2 * (k + 1)) (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega)
        show Nat.max (dagHeightFuel (tmPowDAG (k + 1)) (2 * (k + 1)) (2 * k))
                     (dagHeightFuel (tmPowDAG (k + 1)) (2 * (k + 1)) (2 * k + 1)) + 1 = k + 1
        unfold tmPowDAG
        rw [hp1, hp2, hi1, hi2]
        change Nat.max (dagHeight (tmPowDAG k) (2 * k)) (dagHeight (tmPowDAG k) (2 * k + 1)) + 1 = k + 1
        rw [ih.1, ih.2]
        simp only [Nat.max_def, Nat.le_refl, ↓reduceIte]
      have hh_odd : dagHeight (tmPowDAG (k + 1)) (2 * (k + 1) + 1) = k + 1 := by
        unfold dagHeight dagHeightFuel
        have hlt : 2 * (k + 1) + 1 < (tmPowDAG (k + 1)).length := by omega
        rw [dif_pos hlt]
        have hget : (tmPowDAG (k + 1))[2 * (k + 1) + 1]'hlt = .cat (2 * k + 1) (2 * k) := by
          unfold tmPowDAG
          have hge : (tmPowDAG k).length ≤ 2 * (k + 1) + 1 := by omega
          rw [List.getElem_append_right hge]
          have hsub : 2 * (k + 1) + 1 - (tmPowDAG k).length = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hget]
        have hp1 := dagHeightFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] hwf_k
          (2 * (k + 1) + 1) (2 * k + 1) (by omega)
        have hp2 := dagHeightFuel_append_prefix (tmPowDAG k)
          [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)] hwf_k
          (2 * (k + 1) + 1) (2 * k) (by omega)
        have hi1 := dagHeightFuel_fuel_irrel (tmPowDAG k) hwf_k
          (2 * (k + 1) + 1) (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega)
        have hi2 := dagHeightFuel_fuel_irrel (tmPowDAG k) hwf_k
          (2 * (k + 1) + 1) (2 * k + 1) (2 * k) (by omega) (by omega) (by omega)
        show Nat.max (dagHeightFuel (tmPowDAG (k + 1)) (2 * (k + 1) + 1) (2 * k + 1))
                     (dagHeightFuel (tmPowDAG (k + 1)) (2 * (k + 1) + 1) (2 * k)) + 1 = k + 1
        unfold tmPowDAG
        rw [hp1, hp2, hi1, hi2]
        change Nat.max (dagHeight (tmPowDAG k) (2 * k + 1)) (dagHeight (tmPowDAG k) (2 * k)) + 1 = k + 1
        rw [ih.2, ih.1]
        simp only [Nat.max_def, Nat.le_refl, ↓reduceIte]
      exact ⟨hh_even, hh_odd⟩

/-- **DAG SIZE VS FORCED HEIGHT SEPARATION (`theorem_powDAG_aperiodic_height_vs_size_separation`)**:
    There exists an explicit `PowDAG` (`RLSLP`) `tmPowDAG k` of LINEAR size `|D| = 2 * k + 2`
    generating `tmWord k` (length `2 ^ k`), whose optimal `PowDAG` height is EXACTLY `k`
    (with EVERY `PowDAG` evaluating to `tmWord k` forced to have `dagHeight >= k`, and `>= k / 2`
    from 4-power-freeness alone!) — proving `H_pow` is strictly `Theta(|D|) = omega(log |D|)`
    and CANNOT collapse to `O(log |D|)`! -/
theorem theorem_powDAG_aperiodic_height_vs_size_separation (k : Nat) :
    (tmPowDAG k).length = 2 * k + 2 ∧
    PowDAGWellFormed (tmPowDAG k) ∧
    evalDAG (tmPowDAG k) false (2 * k) = tmWord k ∧
    dagHeight (tmPowDAG k) (2 * k) = k ∧
    (∀ (d : PowDAG Bool) (g : Nat), evalDAG d false g = tmWord k →
      2 ^ k ≤ 3 ^ (dagHeight d g) ∧
      k / 2 ≤ dagHeight d g ∧
      k ≤ dagHeight d g) := by
  refine ⟨tmPowDAG_length k, tmPowDAG_wellFormed k, (tmPowDAG_eval_exact k).1,
          (tmPowDAG_height_exact k).1, ?_⟩
  intro d g heval
  have h4 := theorem_powDAG_4powerFree_height_lower_bound d false g
    (tmWord k) (tmWord_ne_nil k) (theorem_tmWord_4powerFree k) heval
  have hc := theorem_powDAG_cubeFree_height_lower_bound d false g
    (tmWord k) (tmWord_ne_nil k) (theorem_tmWord_cubeFree k) heval
  rw [tmWord_length] at h4 hc
  exact ⟨h4.1, two_pow_le_three_pow_implies_half_le h4.1,
         pow_le_pow_cancel_nat (by decide : 2 ≤ 2) hc.1⟩

-- ============================================================================
-- SECTION 7: FIBONACCI WORDS (`fibWord k`) & EXECUTABLE BOOLEAN CHECKERS
-- ============================================================================

/-- Fibonacci words `fibWord 0 = [false]`, `fibWord 1 = [false, true]`,
    `fibWord (k + 2) = fibWord (k + 1) ++ fibWord k` (Sturmian 4-power-free words!). -/
def fibWord : Nat → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | k + 2 => fibWord (k + 1) ++ fibWord k

def fibNat : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => fibNat (k + 1) + fibNat k

theorem fibWord_length : ∀ k : Nat, (fibWord k).length = fibNat k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [fibWord, fibNat, List.length_append, fibWord_length (k + 1), fibWord_length k]

/-- Computable exact `Bool` checker for overlap at fixed `(j, m)` in `s`. -/
def checkMatchRange (s : List Bool) (j m : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
      match s[j + rem]?, s[j + m + rem]? with
      | some a, some b => (a == b) && checkMatchRange s j m rem
      | _, _ => false

def hasOverlapAtLen (s : List Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | count + 1 =>
      checkMatchRange s count m (m + 1) || hasOverlapAtLen s m count

def hasOverlapBoolAux (s : List Bool) : Nat → Bool
  | 0 => false
  | m + 1 =>
      let m' := m + 1
      let limit := if s.length > 2 * m' then s.length - 2 * m' else 0
      hasOverlapAtLen s m' limit || hasOverlapBoolAux s m

/-- Exact computable overlap-free checker (`true` iff `s` has no factor `a x a x a`). -/
def isOverlapFreeBool (s : List Bool) : Bool :=
  !(hasOverlapBoolAux s (s.length / 2))

/-- Exact computable `k`-power checker (`k >= 1`): returns `true` iff `s` has a `k`-th power `w^k`. -/
def checkKPowerAt (s : List Bool) (j m k : Nat) : Bool :=
  if k ≤ 1 then true
  else checkMatchRange s j m ((k - 1) * m)

def hasKPowerAtLen (s : List Bool) (m k : Nat) : Nat → Bool
  | 0 => false
  | count + 1 =>
      checkKPowerAt s count m k || hasKPowerAtLen s m k count

def hasKPowerBoolAux (s : List Bool) (k : Nat) : Nat → Bool
  | 0 => false
  | m + 1 =>
      let m' := m + 1
      let limit := if s.length + 1 > k * m' then s.length + 1 - k * m' else 0
      hasKPowerAtLen s m' k limit || hasKPowerBoolAux s k m

def isKPowerFreeBool (k : Nat) (s : List Bool) : Bool :=
  if k == 0 then false
  else !(hasKPowerBoolAux s k (s.length / k))

def isCubeFreeBool (s : List Bool) : Bool := isKPowerFreeBool 3 s

def is4PowerFreeBool (s : List Bool) : Bool := isKPowerFreeBool 4 s

-- Soundness bridges connecting the executable `Bool` checkers back to `Prop`!

theorem checkMatchRange_eq_true_of_getElem (s : List Bool) (j m : Nat) :
    ∀ (len : Nat) (hbound : j + m + len ≤ s.length),
      (∀ t : Nat, (ht : t < len) → s[j + t]'(by omega) = s[j + m + t]'(by omega)) →
      checkMatchRange s j m len = true
  | 0, _, _ => rfl
  | len + 1, hbound, hget => by
      unfold checkMatchRange
      have h1 : j + len < s.length := by omega
      have h2 : j + m + len < s.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
      dsimp only
      have heq : s[j + len]'h1 = s[j + m + len]'h2 := hget len (Nat.lt_succ_self len)
      rw [heq, beq_self_eq_true, Bool.true_and]
      exact checkMatchRange_eq_true_of_getElem s j m len (by omega)
        (fun t ht => hget t (Nat.lt_trans ht (Nat.lt_succ_self len)))

theorem hasOverlapAtLen_eq_true_of_lt (s : List Bool) (m j : Nat) :
    ∀ (count : Nat), j < count → checkMatchRange s j m (m + 1) = true →
      hasOverlapAtLen s m count = true
  | 0, hlt, _ => False.elim (Nat.not_lt_zero j hlt)
  | count + 1, hlt, hchk => by
      unfold hasOverlapAtLen
      by_cases heq : j = count
      · subst heq
        rw [hchk, Bool.true_or]
      · have hlt' : j < count := by omega
        rw [hasOverlapAtLen_eq_true_of_lt s m j count hlt' hchk, Bool.or_true]

theorem hasOverlapBoolAux_eq_true_of_le (s : List Bool) (j m : Nat) (hm : 1 ≤ m)
    (hlen : j + 2 * m < s.length) (hchk : checkMatchRange s j m (m + 1) = true) :
    ∀ (bound : Nat), m ≤ bound → hasOverlapBoolAux s bound = true
  | 0, hmb => False.elim (by omega)
  | bound + 1, hmb => by
      unfold hasOverlapBoolAux
      by_cases heq : m = bound + 1
      · subst heq
        have hgt : s.length > 2 * (bound + 1) := by omega
        have hif : (if s.length > 2 * (bound + 1) then s.length - 2 * (bound + 1) else 0) =
            s.length - 2 * (bound + 1) := if_pos hgt
        dsimp only
        rw [hif]
        have hjlt : j < s.length - 2 * (bound + 1) := by omega
        rw [hasOverlapAtLen_eq_true_of_lt s (bound + 1) j (s.length - 2 * (bound + 1)) hjlt hchk,
            Bool.true_or]
      · have hle' : m ≤ bound := by omega
        rw [hasOverlapBoolAux_eq_true_of_le s j m hm hlen hchk bound hle', Bool.or_true]

/-- Soundness of `isOverlapFreeBool`: if the computable checker returns `true`, then `IsOverlapFree s`! -/
theorem isOverlapFreeBool_sound {s : List Bool} (h : isOverlapFreeBool s = true) :
    IsOverlapFree s := by
  intro hov
  rcases hasOverlapIdx_of_hasOverlap hov with ⟨j, m, hm, hlen, hmatch⟩
  have hchk : checkMatchRange s j m (m + 1) = true :=
    checkMatchRange_eq_true_of_getElem s j m (m + 1) (by omega)
      (fun t ht => hmatch t (by omega) (by omega) (by omega))
  have hm_le : m ≤ s.length / 2 := by omega
  have haux : hasOverlapBoolAux s (s.length / 2) = true :=
    hasOverlapBoolAux_eq_true_of_le s j m hm hlen hchk (s.length / 2) hm_le
  unfold isOverlapFreeBool at h
  rw [haux] at h
  exact Bool.noConfusion h

theorem repeatList_getElem_period {α : Type} (w : List α) (hw : 1 ≤ w.length) :
    ∀ (k t : Nat) (h1 : t < (repeatList w k).length) (h2 : w.length + t < (repeatList w k).length),
      (repeatList w k)[t]'h1 = (repeatList w k)[w.length + t]'h2
  | 0, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | 1, t, _, h2 => by
      rw [repeatList_length] at h2
      exact False.elim (by omega)
  | k + 2, t, h1, h2 => by
      by_cases ht : t < w.length
      · have hL : (repeatList w (k + 2))[t]'h1 = w[t]'ht := by
          simp only [repeatList]
          exact List.getElem_append_left ht
        have hR : (repeatList w (k + 2))[w.length + t]'h2 = w[t]'ht := by
          have hstep : (w ++ (w ++ repeatList w k))[w.length + t]'h2 =
              (w ++ repeatList w k)[t]'(by simp only [List.length_append]; omega) := by
            rw [List.getElem_append_right (Nat.le_add_right w.length t)]
            have hsub : w.length + t - w.length = t := Nat.add_sub_cancel_left w.length t
            simp only [hsub]
          have hstep2 : (w ++ repeatList w k)[t]'(by simp only [List.length_append]; omega) = w[t]'ht :=
            List.getElem_append_left ht
          exact Eq.trans hstep hstep2
        exact Eq.trans hL hR.symm
      · have htge : w.length ≤ t := Nat.le_of_not_lt ht
        have hL : (repeatList w (k + 2))[t]'h1 =
            (repeatList w (k + 1))[t - w.length]'(by
              rw [repeatList_length] at h1 ⊢
              have : (k + 2) * w.length = w.length + (k + 1) * w.length := by
                rw [Nat.succ_mul, Nat.add_comm]
              omega) := by
          simp only [repeatList]
          exact List.getElem_append_right htge
        have hR : (repeatList w (k + 2))[w.length + t]'h2 =
            (repeatList w (k + 1))[w.length + (t - w.length)]'(by
              rw [repeatList_length] at h2 ⊢
              have : (k + 2) * w.length = w.length + (k + 1) * w.length := by
                rw [Nat.succ_mul, Nat.add_comm]
              omega) := by
          have hge2 : w.length ≤ w.length + t := Nat.le_add_right _ _
          have hsub2 : w.length + t - w.length = w.length + (t - w.length) := by omega
          simp only [repeatList]
          rw [List.getElem_append_right hge2]
          congr 1
        have hrec := repeatList_getElem_period w hw (k + 1) (t - w.length)
          (by rw [repeatList_length] at h1 ⊢
              have : (k + 2) * w.length = w.length + (k + 1) * w.length := by
                rw [Nat.succ_mul, Nat.add_comm]
              omega)
          (by rw [repeatList_length] at h2 ⊢
              have : (k + 2) * w.length = w.length + (k + 1) * w.length := by
                rw [Nat.succ_mul, Nat.add_comm]
              omega)
        exact Eq.trans hL (Eq.trans hrec hR.symm)

theorem hasKPowerAtLen_eq_true_of_lt (s : List Bool) (m k j : Nat) :
    ∀ (count : Nat), j < count → checkKPowerAt s j m k = true →
      hasKPowerAtLen s m k count = true
  | 0, hlt, _ => False.elim (Nat.not_lt_zero j hlt)
  | count + 1, hlt, hchk => by
      unfold hasKPowerAtLen
      by_cases heq : j = count
      · subst heq
        rw [hchk, Bool.true_or]
      · have hlt' : j < count := by omega
        rw [hasKPowerAtLen_eq_true_of_lt s m k j count hlt' hchk, Bool.or_true]

theorem hasKPowerBoolAux_eq_true_of_le (s : List Bool) (j m k : Nat) (hm : 1 ≤ m)
    (hlen : j + k * m ≤ s.length) (hchk : checkKPowerAt s j m k = true) :
    ∀ (bound : Nat), m ≤ bound → hasKPowerBoolAux s k bound = true
  | 0, hmb => False.elim (by omega)
  | bound + 1, hmb => by
      unfold hasKPowerBoolAux
      by_cases heq : m = bound + 1
      · subst heq
        have hgt : s.length + 1 > k * (bound + 1) := by omega
        have hif : (if s.length + 1 > k * (bound + 1) then s.length + 1 - k * (bound + 1) else 0) =
            s.length + 1 - k * (bound + 1) := if_pos hgt
        dsimp only
        rw [hif]
        have hjlt : j < s.length + 1 - k * (bound + 1) := by omega
        rw [hasKPowerAtLen_eq_true_of_lt s (bound + 1) k j (s.length + 1 - k * (bound + 1)) hjlt hchk,
            Bool.true_or]
      · have hle' : m ≤ bound := by omega
        rw [hasKPowerBoolAux_eq_true_of_le s j m k hm hlen hchk bound hle', Bool.or_true]

/-- Soundness of `isKPowerFreeBool`: if `isKPowerFreeBool k s = true` (with `k >= 2`),
    then `IsKPowerFree k s`! -/
theorem isKPowerFreeBool_sound {k : Nat} (hk : 2 ≤ k) {s : List Bool}
    (h : isKPowerFreeBool k s = true) :
    IsKPowerFree k s := by
  intro hkp
  rcases hkp with ⟨p, w, q, hw, rfl⟩
  let j := p.length
  let m := w.length
  have hm_def : m = w.length := rfl
  have hj_def : j = p.length := rfl
  have hm : 1 ≤ m := by
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlen : j + k * m ≤ (p ++ repeatList w k ++ q).length := by
    simp only [List.length_append, repeatList_length, j, m]
    omega
  have hkm_eq : m + (k - 1) * m = k * m := by
    have hk1 : 1 + (k - 1) = k := by omega
    calc
      m + (k - 1) * m = 1 * m + (k - 1) * m := by rw [Nat.one_mul]
      _ = (1 + (k - 1)) * m := (Nat.add_mul 1 (k - 1) m).symm
      _ = k * m := by rw [hk1]
  have hchk : checkKPowerAt (p ++ repeatList w k ++ q) j m k = true := by
    unfold checkKPowerAt
    have hnot : ¬ (k ≤ 1) := by omega
    rw [if_neg hnot]
    have hbd : j + m + (k - 1) * m ≤ (p ++ repeatList w k ++ q).length := by
      rw [Nat.add_assoc, hkm_eq]
      exact hlen
    exact checkMatchRange_eq_true_of_getElem (p ++ repeatList w k ++ q) j m ((k - 1) * m) hbd (fun t ht => by
      have hrep_len : (repeatList w k).length = k * m := by
        rw [repeatList_length, ← hm_def]
      have ht1 : t < (repeatList w k).length := by omega
      have ht2 : m + t < (repeatList w k).length := by omega
      have hL := list_getElem_append_mid p (repeatList w k) q t ht1 (by omega)
      have hR := list_getElem_append_mid p (repeatList w k) q (m + t) ht2 (by omega)
      have hper := repeatList_getElem_period w hm k t ht1 ht2
      calc
        (p ++ repeatList w k ++ q)[j + t]'(by omega) = (repeatList w k)[t]'ht1 := hL
        _ = (repeatList w k)[m + t]'ht2 := hper
        _ = (p ++ repeatList w k ++ q)[p.length + (m + t)]'(by omega) := hR.symm
        _ = (p ++ repeatList w k ++ q)[j + m + t]'(by omega) := by congr 1; omega)
  have hm_le : m ≤ (p ++ repeatList w k ++ q).length / k := by
    have hmul : m * k ≤ (p ++ repeatList w k ++ q).length := by
      rw [Nat.mul_comm]
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hmul
  have haux := hasKPowerBoolAux_eq_true_of_le (p ++ repeatList w k ++ q) j m k hm hlen hchk
    ((p ++ repeatList w k ++ q).length / k) hm_le
  unfold isKPowerFreeBool at h
  have hk0 : (k == 0) = false := by
    cases k with
    | zero => exact False.elim (by omega)
    | succ _ => rfl
  rw [hk0] at h
  simp only [Bool.false_eq_true, ↓reduceIte, haux] at h
  exact Bool.noConfusion h

theorem is4PowerFreeBool_sound {s : List Bool} (h : is4PowerFreeBool s = true) :
    Is4PowerFree s :=
  isKPowerFreeBool_sound (by decide : 2 ≤ 4) h

-- ============================================================================
-- SECTION 8: ZERO-DEPENDENCY (`rfl`) CONCRETE WITNESSES & MASTER CAPSTONE
-- ============================================================================

/-- Pure definitional (`rfl`) witness: `tmWord 5` has length `32`. -/
theorem witness_tmWord5_len : (tmWord 5).length = 32 := rfl

/-- Pure definitional (`rfl`) witness: `tmWord 5` passes exact `isOverlapFreeBool` (`= true`). -/
theorem witness_tmWord5_overlapFreeBool : isOverlapFreeBool (tmWord 5) = true := rfl

/-- Pure definitional (`rfl`) witness: `tmWord 5` passes exact `isCubeFreeBool` (`= true`). -/
theorem witness_tmWord5_cubeFreeBool : isCubeFreeBool (tmWord 5) = true := rfl

/-- Pure definitional (`rfl`) witness: `tmWord 5` passes exact `is4PowerFreeBool` (`= true`). -/
theorem witness_tmWord5_4powerFreeBool : is4PowerFreeBool (tmWord 5) = true := rfl

/-- Pure definitional (`rfl`) witness: `repeat 0 32` is evaluated by `powRepeatZero 32`
    with exact length `32` and `powHeight = 1`! -/
theorem witness_repeat0_32_eval :
    evalPow (powRepeatZero 32) = repeatList [false] 32 := rfl

theorem witness_repeat0_32_len :
    (evalPow (powRepeatZero 32)).length = 32 := rfl

theorem witness_repeat0_32_height :
    powHeight (powRepeatZero 32) = 1 := rfl

/-- Pure definitional (`rfl`) witness: `powTower 5` has length `32` and `powHeight = 2`! -/
theorem witness_powTower5_len :
    (evalPow (powTower 5)).length = 32 := rfl

theorem witness_powTower5_height :
    powHeight (powTower 5) = 2 := rfl

/-- Pure definitional (`rfl`) witness: `fibWord 7` has length `34` and is 4-power-free! -/
theorem witness_fibWord7_len : (fibWord 7).length = 34 := rfl

theorem witness_fibWord7_4powerFreeBool : is4PowerFreeBool (fibWord 7) = true := rfl

/-- Combined zero-dependency (`∅`) concrete witness bundle certifying `tmWord 5`
    (`len = 32`, overlap-free, cube-free, 4-power-free) vs `repeat 0 32` (`len = 32`, `powHeight = 1`)
    and `powTower 5` (`len = 32`, `powHeight = 2`), plus `fibWord 7` (`len = 34`, 4-power-free)! -/
theorem witness_tmWord5_vs_repeat0_32_zero_dep :
    (tmWord 5).length = 32 ∧
    isOverlapFreeBool (tmWord 5) = true ∧
    isCubeFreeBool (tmWord 5) = true ∧
    is4PowerFreeBool (tmWord 5) = true ∧
    evalPow (powRepeatZero 32) = repeatList [false] 32 ∧
    (evalPow (powRepeatZero 32)).length = 32 ∧
    powHeight (powRepeatZero 32) = 1 ∧
    (evalPow (powTower 5)).length = 32 ∧
    powHeight (powTower 5) = 2 ∧
    (fibWord 7).length = 34 ∧
    is4PowerFreeBool (fibWord 7) = true :=
  ⟨witness_tmWord5_len,
   witness_tmWord5_overlapFreeBool,
   witness_tmWord5_cubeFreeBool,
   witness_tmWord5_4powerFreeBool,
   witness_repeat0_32_eval,
   witness_repeat0_32_len,
   witness_repeat0_32_height,
   witness_powTower5_len,
   witness_powTower5_height,
   witness_fibWord7_len,
   witness_fibWord7_4powerFreeBool⟩

/-- Concrete quantitative separation on `tmWord 5` (`len = 32`) vs `repeat 0 32` (`powHeight = 1`):
    EVERY `PowNode` evaluating to `tmWord 5` MUST have `powHeight t >= 4` (from 4-power-free:
    `3 ^ 3 = 27 < 32 <= 3 ^ (powHeight t)`) AND `powHeight t >= 5` (from cube-free: `2 ^ 5 = 32`),
    and EVERY `PowNode` evaluating to `fibWord 7` (`len = 34`) MUST have `powHeight t >= 4`
    (`3 ^ 3 = 27 < 34 <= 3 ^ (powHeight t)`), whereas `powRepeatZero 32` achieves `powHeight = 1`
    and `powTower 5` achieves `powHeight = 2`! -/
theorem theorem_concrete_witnesses_tm5_fib7_vs_repeat0_32 :
    (tmWord 5).length = 32 ∧
    IsOverlapFree (tmWord 5) ∧
    Is4PowerFree (tmWord 5) ∧
    (∀ t : PowNode Bool, evalPow t = tmWord 5 → 4 ≤ powHeight t ∧ 5 ≤ powHeight t) ∧
    (evalPow (powRepeatZero 32) = repeatList [false] 32 ∧
     (evalPow (powRepeatZero 32)).length = 32 ∧
     powHeight (powRepeatZero 32) = 1) ∧
    ((fibWord 7).length = 34 ∧
     Is4PowerFree (fibWord 7) ∧
     ∀ t : PowNode Bool, evalPow t = fibWord 7 → 4 ≤ powHeight t) := by
  have htm5_ov : IsOverlapFree (tmWord 5) := isOverlapFreeBool_sound witness_tmWord5_overlapFreeBool
  have htm5_4 : Is4PowerFree (tmWord 5) := is4PowerFree_of_overlapFree htm5_ov
  have htm5_c : IsCubeFree (tmWord 5) := isCubeFree_of_overlapFree htm5_ov
  have hfib7_4 : Is4PowerFree (fibWord 7) := is4PowerFreeBool_sound witness_fibWord7_4powerFreeBool
  refine ⟨rfl, htm5_ov, htm5_4, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, hfib7_4, ?_⟩⟩
  · intro t heval
    have h4b := theorem_4powerFree_forces_powHeight_omega_logM (tmWord 5) (tmWord_ne_nil 5) htm5_4 t heval
    have hcb := theorem_cubeFree_forces_powHeight_ge_log2 (tmWord 5) (tmWord_ne_nil 5) htm5_c t heval
    have h32_3 : 32 ≤ 3 ^ (powHeight t) := h4b.2.1
    have h32_2 : 32 ≤ 2 ^ (powHeight t) := hcb.2.1
    have hge4 : 4 ≤ powHeight t := by
      match Nat.lt_or_ge (powHeight t) 4 with
      | Or.inr h => exact h
      | Or.inl hlt =>
          have hle3 : powHeight t ≤ 3 := by omega
          have hpow : 3 ^ (powHeight t) ≤ 3 ^ 3 :=
            pow_le_pow_right_nat (by decide : 1 ≤ 3) hle3
          have h27 : 3 ^ 3 = 27 := rfl
          omega
    have hge5 : 5 ≤ powHeight t := by
      have h25 : 2 ^ 5 = 32 := rfl
      rw [← h25] at h32_2
      exact pow_le_pow_cancel_nat (by decide : 2 ≤ 2) h32_2
    exact ⟨hge4, hge5⟩
  · intro t heval
    have hfib_ne : fibWord 7 ≠ [] := by intro h; exact List.noConfusion h
    have h4b := theorem_4powerFree_forces_powHeight_omega_logM (fibWord 7) hfib_ne hfib7_4 t heval
    have h34_3 : 34 ≤ 3 ^ (powHeight t) := h4b.2.1
    match Nat.lt_or_ge (powHeight t) 4 with
    | Or.inr h => exact h
    | Or.inl hlt =>
        have hle3 : powHeight t ≤ 3 := by omega
        have hpow : 3 ^ (powHeight t) ≤ 3 ^ 3 :=
          pow_le_pow_right_nat (by decide : 1 ≤ 3) hle3
        have h27 : 3 ^ 3 = 27 := rfl
        omega

-- ============================================================================
-- SECTION 9: POWER NORMALIZATION, `DetLCTree` CONVERSION & ASYMPTOTIC `omega(log |D|)`
-- ============================================================================

/-- Power-collapsing normalization pass on `PowNode α`:
    - strips unary `.pow b 1 -> b`,
    - merges nested powers `.pow (.pow b e1) e2 -> .pow b (e1 * e2)`,
    - merges adjacent identical powers `.cat (.pow b1 e1) (.pow b2 e2) -> .pow b1 (e1 + e2)`
      when `b1 = b2` (for `[DecidableEq α]`). -/
def normalizePow {α : Type} [DecidableEq α] : PowNode α → PowNode α
  | .sym a => .sym a
  | .cat l r =>
      let l' := normalizePow l
      let r' := normalizePow r
      match l', r' with
      | .pow b1 e1, .pow b2 e2 =>
          if b1 = b2 then .pow b1 (e1 + e2) else .cat (.pow b1 e1) (.pow b2 e2)
      | _, _ => .cat l' r'
  | .pow b e =>
      let b' := normalizePow b
      if e = 1 then b'
      else match b' with
      | .pow inner e1 => .pow inner (e1 * e)
      | _ => .pow b' e

theorem repeatList_mul {α : Type} (w : List α) (e1 : Nat) :
    ∀ e2 : Nat, repeatList (repeatList w e1) e2 = repeatList w (e1 * e2)
  | 0 => by simp only [repeatList, Nat.mul_zero]
  | e2 + 1 => by
      have hmul : e1 + e1 * e2 = e1 * (e2 + 1) := by
        rw [Nat.mul_succ, Nat.add_comm]
      rw [repeatList_succ, repeatList_mul w e1 e2, ← repeatList_add, hmul]

theorem evalPow_normalizePow {α : Type} [DecidableEq α] :
    ∀ t : PowNode α, evalPow (normalizePow t) = evalPow t
  | .sym _ => rfl
  | .cat l r => by
      unfold normalizePow
      have ihl := evalPow_normalizePow l
      have ihr := evalPow_normalizePow r
      dsimp only
      cases hl' : normalizePow l with
      | sym a =>
          rw [hl'] at ihl
          simp only [evalPow] at ihl ⊢
          rw [ihl, ihr]
      | cat x y =>
          rw [hl'] at ihl
          simp only [evalPow] at ihl ⊢
          rw [ihl, ihr]
      | pow b1 e1 =>
          rw [hl'] at ihl
          cases hr' : normalizePow r with
          | sym a =>
              rw [hr'] at ihr
              simp only [evalPow] at ihl ihr ⊢
              rw [ihl, ihr]
          | cat x y =>
              rw [hr'] at ihr
              simp only [evalPow] at ihl ihr ⊢
              rw [ihl, ihr]
          | pow b2 e2 =>
              rw [hr'] at ihr
              dsimp only
              by_cases hbeq : b1 = b2
              · rw [if_pos hbeq]
                subst hbeq
                simp only [evalPow, repeatList_add] at ihl ihr ⊢
                rw [ihl, ihr]
              · rw [if_neg hbeq]
                simp only [evalPow] at ihl ihr ⊢
                rw [ihl, ihr]
  | .pow b e => by
      unfold normalizePow
      have ihb := evalPow_normalizePow b
      dsimp only
      by_cases he1 : e = 1
      · rw [if_pos he1, he1]
        simp only [evalPow, repeatList_one]
        exact ihb
      · rw [if_neg he1]
        cases hb' : normalizePow b with
        | sym a =>
            rw [hb'] at ihb
            simp only [evalPow] at ihb ⊢
            rw [ihb]
        | cat x y =>
            rw [hb'] at ihb
            simp only [evalPow] at ihb ⊢
            rw [ihb]
        | pow inner e1 =>
            rw [hb'] at ihb
            dsimp only
            simp only [evalPow] at ihb ⊢
            rw [← repeatList_mul, ihb]

theorem nat_max_le_max {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    Nat.max a b ≤ Nat.max c d := by
  simp only [Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]
    by_cases hcd : c ≤ d
    · rw [if_pos hcd]; exact h2
    · rw [if_neg hcd]; omega
  · rw [if_neg hab]
    by_cases hcd : c ≤ d
    · rw [if_pos hcd]; omega
    · rw [if_neg hcd]; exact h1

theorem powHeight_normalizePow_le {α : Type} [DecidableEq α] :
    ∀ t : PowNode α, powHeight (normalizePow t) ≤ powHeight t
  | .sym _ => Nat.le_refl 0
  | .cat l r => by
      unfold normalizePow
      have ihl := powHeight_normalizePow_le l
      have ihr := powHeight_normalizePow_le r
      dsimp only
      cases hl' : normalizePow l with
      | sym a =>
          rw [hl'] at ihl
          exact Nat.succ_le_succ (nat_max_le_max ihl ihr)
      | cat x y =>
          rw [hl'] at ihl
          exact Nat.succ_le_succ (nat_max_le_max ihl ihr)
      | pow b1 e1 =>
          rw [hl'] at ihl
          cases hr' : normalizePow r with
          | sym a =>
              rw [hr'] at ihr
              exact Nat.succ_le_succ (nat_max_le_max ihl ihr)
          | cat x y =>
              rw [hr'] at ihr
              exact Nat.succ_le_succ (nat_max_le_max ihl ihr)
          | pow b2 e2 =>
              rw [hr'] at ihr
              dsimp only
              by_cases hbeq : b1 = b2
              · rw [if_pos hbeq]
                simp only [powHeight] at ihl ihr ⊢
                have hle : powHeight b1 ≤ powHeight l := by omega
                have hmx : powHeight b1 ≤ Nat.max (powHeight l) (powHeight r) :=
                  Nat.le_trans hle (Nat.le_max_left _ _)
                omega
              · rw [if_neg hbeq]
                exact Nat.succ_le_succ (nat_max_le_max ihl ihr)
  | .pow b e => by
      unfold normalizePow
      have ihb := powHeight_normalizePow_le b
      dsimp only
      by_cases he1 : e = 1
      · rw [if_pos he1]
        simp only [powHeight]
        omega
      · rw [if_neg he1]
        cases hb' : normalizePow b with
        | sym a =>
            rw [hb'] at ihb
            simp only [powHeight] at ihb ⊢
            omega
        | cat x y =>
            rw [hb'] at ihb
            simp only [powHeight] at ihb ⊢
            omega
        | pow inner e1 =>
            rw [hb'] at ihb
            dsimp only
            simp only [powHeight] at ihb ⊢
            omega

/-- Even AFTER arbitrarily deep power-collapsing normalization (`normalizePow`),
    every `PowNode` evaluating to a 4-power-free string `s` STILL satisfies
    `s.length <= 3 ^ (powHeight (normalizePow t))` and `natLog3 s.length <= powHeight (normalizePow t)`! -/
theorem theorem_4powerFree_invariant_under_normalizePow {α : Type} [DecidableEq α]
    (s : List α) (hs_ne : s ≠ []) (hs_free : Is4PowerFree s)
    (t : PowNode α) (heval : evalPow t = s) :
    evalPow (normalizePow t) = s ∧
    powHeight (normalizePow t) ≤ powHeight t ∧
    s.length ≤ 3 ^ (powHeight (normalizePow t)) ∧
    natLog3 s.length ≤ powHeight (normalizePow t) := by
  have hev' : evalPow (normalizePow t) = s := Eq.trans (evalPow_normalizePow t) heval
  have h4 := theorem_4powerFree_forces_powHeight_omega_logM s hs_ne hs_free (normalizePow t) hev'
  exact ⟨hev', powHeight_normalizePow_le t, h4.2.1, h4.2.2.1⟩

/-- Constructive asymptotic separation inequality:
    `C * (4 * C + 5) < 2 ^ (4 * C + 3)` for EVERY `C : Nat`. -/
theorem const_mul_linear_lt_pow2 : ∀ C : Nat, C * (4 * C + 5) < 2 ^ (4 * C + 3)
  | 0 => by decide
  | 1 => by decide
  | C + 2 => by
      have ih := const_mul_linear_lt_pow2 (C + 1)
      have hexp : 2 ^ (4 * (C + 2) + 3) = 16 * 2 ^ (4 * (C + 1) + 3) := by
        have hadd : 4 * (C + 2) + 3 = (4 * (C + 1) + 3) + 4 := by omega
        rw [hadd, Nat.pow_add, Nat.mul_comm]
      have hquad : (C + 2) * (4 * (C + 2) + 5) ≤ 16 * ((C + 1) * (4 * (C + 1) + 5)) := by
        have h1 : C + 2 ≤ 2 * (C + 1) := by omega
        have h2 : 4 * (C + 2) + 5 ≤ 8 * (4 * (C + 1) + 5) := by omega
        calc
          (C + 2) * (4 * (C + 2) + 5)
              ≤ (2 * (C + 1)) * (8 * (4 * (C + 1) + 5)) := Nat.mul_le_mul h1 h2
          _ = 16 * ((C + 1) * (4 * (C + 1) + 5)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (C + 1) 8 _, ← Nat.mul_assoc 2 8 _,
                  ← Nat.mul_assoc 16 (C + 1) _]
      have hstep : 16 * ((C + 1) * (4 * (C + 1) + 5)) < 16 * 2 ^ (4 * (C + 1) + 3) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 16)
      rw [hexp]
      exact Nat.lt_of_le_of_lt hquad hstep

/-- **ASYMPTOTIC `H_pow = omega(log |D|)` SEPARATION THEOREM (`theorem_tmPowDAG_height_beats_any_const_mul_log_size`)**:
    For EVERY constant `C : Nat`, there exists an explicit constructive scale `k := 2 ^ (4 * C + 4)`
    such that `tmPowDAG k` has size `|D| = 2 * k + 2`, evaluates to `tmWord k`, AND EVERY `PowDAG d`
    evaluating to `tmWord k` satisfies BOTH:
      `C * natLog2 ((tmPowDAG k).length) < k / 2 <= dagHeight d g`!
    This proves unconditionally (with ZERO non-constructive principles) that `H_pow` on 4-power-free
    aperiodic words CANNOT be bounded by `O(log |D|)`! -/
theorem theorem_tmPowDAG_height_beats_any_const_mul_log_size (C : Nat) :
    ∃ k : Nat,
      C * natLog2 ((tmPowDAG k).length) < k / 2 ∧
      (∀ (d : PowDAG Bool) (g : Nat), evalDAG d false g = tmWord k →
        C * natLog2 ((tmPowDAG k).length) < dagHeight d g) := by
  let m := 4 * C + 4
  let k := 2 ^ m
  refine ⟨k, ?_, ?_⟩
  · have hlen : (tmPowDAG k).length = 2 * k + 2 := tmPowDAG_length k
    have hpow_ge : 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := pow_le_pow_right_nat (by decide : 1 ≤ 2) (by omega)
      exact this
    have hle_pow : 2 * k + 2 ≤ 2 ^ (m + 2) := by
      have h1 : 2 * k = 2 ^ (m + 1) := by
        show 2 * 2 ^ m = 2 ^ (m + 1)
        rw [Nat.mul_comm]; rfl
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
        show 2 ^ (m + 1) * 2 = 2 ^ (m + 1) + 2 ^ (m + 1)
        omega
      omega
    have hlog_le : natLog2 ((tmPowDAG k).length) ≤ m + 2 := by
      rw [hlen]
      exact natLog2_le_of_le_pow (by omega) hle_pow
    have hlog_le_tight : natLog2 ((tmPowDAG k).length) ≤ 4 * C + 5 := by
      -- Even better: `2 * k + 2 < 2 ^ (m + 2)` since `2 < 2 ^ (m + 1)`, so `natLog2 <= m + 1 = 4*C + 5`!
      rw [hlen]
      have hpos : 1 ≤ 2 * k + 2 := by omega
      have hsp := (natLog2_spec hpos).1
      have hstrict : 2 * k + 2 < 2 ^ (m + 2) := by
        have h1 : 2 * k = 2 ^ (m + 1) := by
          show 2 * 2 ^ m = 2 ^ (m + 1)
          rw [Nat.mul_comm]; rfl
        have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
          show 2 ^ (m + 1) * 2 = 2 ^ (m + 1) + 2 ^ (m + 1)
          omega
        have h4 : 4 ≤ 2 ^ (m + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (m + 1) := pow_le_pow_right_nat (by decide : 1 ≤ 2) (by omega)
          exact this
        omega
      have hlt_pow : 2 ^ natLog2 (2 * k + 2) < 2 ^ (m + 2) := Nat.lt_of_le_of_lt hsp hstrict
      have hlt_exp : natLog2 (2 * k + 2) < m + 2 := by
        match Nat.lt_or_ge (natLog2 (2 * k + 2)) (m + 2) with
        | Or.inl h => exact h
        | Or.inr hge =>
            have hbad := pow_le_pow_right_nat (by decide : 1 ≤ 2) hge
            exact False.elim (Nat.not_le_of_gt hlt_pow hbad)
      omega
    have hkhalf : k / 2 = 2 ^ (4 * C + 3) := by
      have hk_eq : k = 2 ^ (4 * C + 3) * 2 := by
        show 2 ^ (4 * C + 4) = 2 ^ (4 * C + 3) * 2
        rfl
      rw [hk_eq]
      exact Nat.mul_div_cancel (2 ^ (4 * C + 3)) (by decide : 0 < 2)
    have hmul_le : C * natLog2 ((tmPowDAG k).length) ≤ C * (4 * C + 5) :=
      Nat.mul_le_mul_left C hlog_le_tight
    rw [hkhalf]
    exact Nat.lt_of_le_of_lt hmul_le (const_mul_linear_lt_pow2 C)
  · intro d g heval
    have hsep := (theorem_powDAG_aperiodic_height_vs_size_separation k).2.2.2.2 d g heval
    have hlen : (tmPowDAG k).length = 2 * k + 2 := tmPowDAG_length k
    have hpos : 1 ≤ 2 * k + 2 := by omega
    have hsp := (natLog2_spec hpos).1
    have hstrict : 2 * k + 2 < 2 ^ (m + 2) := by
      have h1 : 2 * k = 2 ^ (m + 1) := by
        show 2 * 2 ^ m = 2 ^ (m + 1)
        rw [Nat.mul_comm]; rfl
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
        show 2 ^ (m + 1) * 2 = 2 ^ (m + 1) + 2 ^ (m + 1)
        omega
      have h4 : 4 ≤ 2 ^ (m + 1) := by
        have : 2 ^ 2 ≤ 2 ^ (m + 1) := pow_le_pow_right_nat (by decide : 1 ≤ 2) (by omega)
        exact this
      omega
    have hlt_pow : 2 ^ natLog2 (2 * k + 2) < 2 ^ (m + 2) := Nat.lt_of_le_of_lt hsp hstrict
    have hlt_exp : natLog2 (2 * k + 2) < m + 2 := by
      match Nat.lt_or_ge (natLog2 (2 * k + 2)) (m + 2) with
      | Or.inl h => exact h
      | Or.inr hge =>
          have hbad := pow_le_pow_right_nat (by decide : 1 ≤ 2) hge
          exact False.elim (Nat.not_le_of_gt hlt_pow hbad)
    have hlog_le_tight : natLog2 ((tmPowDAG k).length) ≤ 4 * C + 5 := by
      rw [hlen]; omega
    have hkhalf : k / 2 = 2 ^ (4 * C + 3) := by
      have hk_eq : k = 2 ^ (4 * C + 3) * 2 := rfl
      rw [hk_eq]
      exact Nat.mul_div_cancel (2 ^ (4 * C + 3)) (by decide : 0 < 2)
    have hlt_half : C * natLog2 ((tmPowDAG k).length) < k / 2 := by
      rw [hkhalf]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hlog_le_tight) (const_mul_linear_lt_pow2 C)
    exact Nat.lt_of_lt_of_le hlt_half hsep.2.1

-- ============================================================================
-- SECTION 10: TRACK 67C3 MASTER CAPSTONE
-- ============================================================================

/-- **TRACK 67C3 MASTER CAPSTONE (`track67c3_pow_height_vs_aperiodic_boundary_master`)**:
    Unites all six constructive pillars of the `PowDetLC` / `RLSLP` vs Aperiodic Boundary:
      1. General `4`-power-free (and general `k`-power-free) `PowNode` exponent ceiling
         & `Omega(log M)` height lower bound (`theorem_4powerFree_forces_powHeight_omega_logM`);
      2. Constructive Thue-Morse overlap-free theorem & unconditional `3^{H_pow} >= 2^k` /
         `H_pow >= k / 2` / `H_pow >= k` lower bound contrasting sharply with constant-height
         `powTower k` (`H_pow = 2`) and `powZeroRun k` (`H_pow = 1`)
         (`theorem_thueMorse_4powerFree_height_lower_bound`);
      3. Linear-size `PowDAG` (`RLSLP`, `|D| = 2*k + 2`) vs forced `Theta(|D|) = omega(log |D|)`
         height separation (`theorem_powDAG_aperiodic_height_vs_size_separation`);
      4. Power-normalization invariance (`theorem_4powerFree_invariant_under_normalizePow`);
      5. Asymptotic `H_pow > C * log_2(|D|)` separation for every `C : Nat`
         (`theorem_tmPowDAG_height_beats_any_const_mul_log_size`);
      6. Concrete zero-dependency witnesses (`tmWord 5` vs `repeat 0 32` & `powTower 5`, plus `fibWord 7`). -/
theorem track67c3_pow_height_vs_aperiodic_boundary_master :
    (∀ (α : Type) (s : List α) (_hs_ne : s ≠ []) (_hs_free : Is4PowerFree s)
       (t : PowNode α) (_heval : evalPow t = s),
       (ValidPowNode t → AllPowExponentsLe t 3) ∧
       s.length ≤ 3 ^ (powHeight t) ∧
       natLog3 s.length ≤ powHeight t ∧
       natLog2 s.length ≤ 2 * powHeight t) ∧
    (∀ (α : Type) (k : Nat) (_hk : 3 ≤ k) (s : List α) (_hs_ne : s ≠ [])
       (_hs_free : IsKPowerFree k s) (t : PowNode α) (_heval : evalPow t = s),
       (ValidPowNode t → AllPowExponentsLe t (k - 1)) ∧
       s.length ≤ (k - 1) ^ (powHeight t) ∧
       natLogBase (k - 1) s.length ≤ powHeight t) ∧
    (∀ k : Nat,
       (tmWord k).length = 2 ^ k ∧
       IsOverlapFree (tmWord k) ∧
       Is4PowerFree (tmWord k) ∧
       (∀ t : PowNode Bool, evalPow t = tmWord k →
         2 ^ k ≤ 3 ^ (powHeight t) ∧ k / 2 ≤ powHeight t ∧ k ≤ powHeight t) ∧
       ((evalPow (powTower k)).length = 2 ^ k ∧ powHeight (powTower k) = 2) ∧
       ((evalPow (powZeroRun k)).length = 2 ^ k ∧ powHeight (powZeroRun k) = 1)) ∧
    (∀ k : Nat,
       (tmPowDAG k).length = 2 * k + 2 ∧
       evalDAG (tmPowDAG k) false (2 * k) = tmWord k ∧
       dagHeight (tmPowDAG k) (2 * k) = k ∧
       (∀ (d : PowDAG Bool) (g : Nat), evalDAG d false g = tmWord k →
         2 ^ k ≤ 3 ^ (dagHeight d g) ∧ k / 2 ≤ dagHeight d g ∧ k ≤ dagHeight d g)) ∧
    (∀ C : Nat, ∃ k : Nat,
       C * natLog2 ((tmPowDAG k).length) < k / 2 ∧
       ∀ (d : PowDAG Bool) (g : Nat), evalDAG d false g = tmWord k →
         C * natLog2 ((tmPowDAG k).length) < dagHeight d g) ∧
    ((tmWord 5).length = 32 ∧
     isOverlapFreeBool (tmWord 5) = true ∧
     IsOverlapFree (tmWord 5) ∧
     (∀ t : PowNode Bool, evalPow t = tmWord 5 → 4 ≤ powHeight t ∧ 5 ≤ powHeight t) ∧
     evalPow (powRepeatZero 32) = repeatList [false] 32 ∧
     powHeight (powRepeatZero 32) = 1 ∧
     (fibWord 7).length = 34 ∧
     Is4PowerFree (fibWord 7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α s hne h4 t hev
    exact theorem_4powerFree_forces_powHeight_omega_logM s hne h4 t hev
  · intro α k hk s hne hkp t hev
    exact theorem_kPowerFree_forces_powHeight_bound hk s hne hkp t hev
  · intro k
    have h := theorem_thueMorse_4powerFree_height_lower_bound k
    refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ⟨h.2.2.2.2.2.1.1, h.2.2.2.2.2.1.2.1⟩,
            ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩⟩
    intro t hev
    have ht := h.2.2.2.2.1 t hev
    exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.2⟩
  · intro k
    have h := theorem_powDAG_aperiodic_height_vs_size_separation k
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro C
    exact theorem_tmPowDAG_height_beats_any_const_mul_log_size C
  · have hc := theorem_concrete_witnesses_tm5_fib7_vs_repeat0_32
    exact ⟨hc.1, witness_tmWord5_overlapFreeBool, hc.2.1, hc.2.2.2.1,
           hc.2.2.2.2.1.1, hc.2.2.2.2.1.2.2, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

end PowHeightVsAperiodicBoundary
end S8S10
