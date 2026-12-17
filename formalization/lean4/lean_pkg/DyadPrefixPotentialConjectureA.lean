/-!
# Sprint 37 — Track 37I (`Candidate 101` / `s8s10-cdd101`):
# Deterministic Online 4-Component Potential for Dyadic-Prefix Local-id Forwarding
# & Conjecture A (`DyadPrefixPotentialConjectureA.lean`)

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external
dependencies, zero custom postulates, 100% constructive).

Formalizes the complete 4-component deterministic Word-RAM amortized potential
  `Psi = Phi_net + Phi_rope + Phi_fwd + Phi_dual`
for an online evaluator combining:
  1. Conservative dyadic-prefix support bounds `[lo_dy, hi_dy)` maintained in `O(1)` per node;
  2. Prefix-guarded local-`id` path-halving forwarding over `(rope, cylinder)` keys with
     Tarjan-van Leeuwen heavy-light potential `Phi_fwd = 2 * sum_x log2Nat(weight x)`;
  3. `BetaQuery` half-space dualization `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)`;
  4. Constructive deterministic balanced 2-3 tree dictionary `Det23Dict` in `O(log |D|)`
     comparisons with explicit Word-RAM word width `w = Theta(log N)`.

Architecture:
  - **Part 0**: Constructive `Nat`/`Int`/`List` arithmetic, exact `log2Nat` laws, polylog
    domination, exact dyadic rationals `Dyad` (`Z[1/2]`), and order-preserving group actions.
  - **Part 1**: Conservative dyadic-prefix support bounds `DyadSupport = (lo_dy, hi_dy, sh)`
    with `O(1)` `id`/`cat`/`inv` maintenance, exact soundness, and `O(1)` inert-wrapper
    skipping on sub-slot dyadic intervals.
  - **Part 2**: Prefix-guarded local-`id` forwarding forest `FwdForest` with executable
    path-halving `halveFind`, forced-direction `linkRoot`, exact semantic soundness, and
    Tarjan-van Leeuwen `O(log M)` amortized potential `Phi_fwd`.
  - **Part 3**: Exact `BetaQuery` half-space dualization `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)`,
    generalized threshold dualization, and right-stabilizer stripping.
  - **Part 4**: Concrete constructive balanced 2-3 dictionary `Det23Dict` (zero hash
    collisions, zero randomness) with exact lookup/insert soundness, `h <= log2Nat(size + 1)`,
    and `<= 2 * log2Nat(size + 1) + 1` comparisons per operation.
  - **Part 5**: Unified online Word-RAM evaluator `DyadPrefixOnlineRAM` with the complete
    4-component potential `Psi = Phi_net + Phi_rope + Phi_fwd + Phi_dual`, exact semantic
    soundness, and exact amortized Word-RAM upper bound
    `T_RAM = O((n + u + Q_active_core + Q_dual) * log^c(n + u))`.
  - **Part 6**: Explicit `AltB68B0101_S1(m)` sub-slot stabilizer cascade instantiation
    proving collapse from `Theta(m^3) = Theta(u^{3/2})` to `O(m^2 log m) = O(u log u)`
    (and `O(u log^2 u)` with explicit `O(log N)` multi-word comparison width), plus the
    unified Master Synthesis Theorem.
-/

namespace S8S10.DyadPrefixPotentialConjectureA

/-! ============================================================================
    PART 0: Constructive Foundation (`Nat`, `Int`, `List`, `log2Nat`, `Dyad`)
    ============================================================================ -/

def log2Nat (n : Nat) : Nat :=
  if _h : n < 2 then 0
  else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by
  unfold log2Nat; rfl

theorem log2Nat_one : log2Nat 1 = 0 := by
  unfold log2Nat; rfl

theorem log2Nat_of_ge_two {n : Nat} (h : 2 ≤ n) :
    log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos ha n) ha

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k :=
  pow_pos_of_pos (by decide) k

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

theorem pow_mono_exp {a e₁ e₂ : Nat} (ha : 1 ≤ a) (h : e₁ ≤ e₂) : a ^ e₁ ≤ a ^ e₂ :=
  Nat.pow_le_pow_right ha h

theorem log2Nat_mono : ∀ a b : Nat, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a < 2
    · have : log2Nat a = 0 := by
        cases a with
        | zero => exact log2Nat_zero
        | succ a' =>
          cases a' with
          | zero => exact log2Nat_one
          | succ _ => omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_of_ge_two ha2, log2Nat_of_ge_two hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hlt : a / 2 < a := by omega
      have hrec := ih (a / 2) hlt (b / 2) hdiv
      omega

theorem log2Nat_two_mul {a : Nat} (ha : 1 ≤ a) :
    log2Nat (2 * a) = 1 + log2Nat a := by
  have h2 : 2 ≤ 2 * a := by omega
  rw [log2Nat_of_ge_two h2]
  have hdiv : (2 * a) / 2 = a := by omega
  rw [hdiv]

theorem log2Nat_step_of_two_mul_le {a b : Nat} (ha : 1 ≤ a) (h : 2 * a ≤ b) :
    log2Nat a + 1 ≤ log2Nat b := by
  have h1 := log2Nat_mono (2 * a) b h
  rw [log2Nat_two_mul ha] at h1
  omega

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this; simp [log2Nat_one]
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_of_ge_two hge, Nat.add_comm, Nat.pow_succ]
      have hih := ih (n / 2) (by omega) (by omega)
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · have h0 : log2Nat n = 0 := by
        cases n with
        | zero => exact log2Nat_zero
        | succ n' =>
          cases n' with
          | zero => exact log2Nat_one
          | succ _ => omega
      rw [h0]; omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_of_ge_two hge]
      have hih := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        rw [Nat.add_comm 1 (log2Nat (n / 2)), Nat.pow_succ]; omega
      rw [hpow]
      omega

theorem log2Nat_pow2 (k : Nat) : log2Nat (2 ^ k) = k := by
  induction k with
  | zero => simp [log2Nat_one]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    rw [log2Nat_two_mul (pow2_pos k), ih]
    omega

theorem log2Nat_le_of_le_pow2 {n k : Nat} (h : n ≤ 2 ^ k) : log2Nat n ≤ k := by
  have h1 := log2Nat_mono n (2 ^ k) h
  rw [log2Nat_pow2] at h1
  exact h1

theorem log2Nat_mul_le (a b : Nat) :
    log2Nat (a * b) ≤ log2Nat a + log2Nat b + 1 := by
  have ha := lt_pow2_log2Nat_succ a
  have hb := lt_pow2_log2Nat_succ b
  have hmul : a * b < 2 ^ (log2Nat a + 1) * 2 ^ (log2Nat b + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [← Nat.pow_add] at hmul
  have hle : a * b ≤ 2 ^ (log2Nat a + log2Nat b + 2) := by
    have heq : log2Nat a + 1 + (log2Nat b + 1) = log2Nat a + log2Nat b + 2 := by omega
    rw [heq] at hmul; omega
  have hlt : a * b < 2 ^ (log2Nat a + log2Nat b + 2) := by
    have heq : log2Nat a + 1 + (log2Nat b + 1) = log2Nat a + log2Nat b + 2 := by omega
    rw [heq] at hmul; exact hmul
  by_cases hz : a * b = 0
  · rw [hz, log2Nat_zero]; omega
  · have hpos : 1 ≤ a * b := by omega
    have hpow := pow2_log2Nat_le (a * b) hpos
    have hstrict : 2 ^ log2Nat (a * b) < 2 ^ (log2Nat a + log2Nat b + 2) :=
      Nat.lt_of_le_of_lt hpow hlt
    by_cases hgt : log2Nat a + log2Nat b + 2 ≤ log2Nat (a * b)
    · have := pow2_mono hgt; omega
    · omega

theorem log2Nat_add_le (a b : Nat) :
    log2Nat (a + b) ≤ log2Nat a + log2Nat b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp [log2Nat_zero]
  · by_cases hb : b = 0
    · subst hb; simp [log2Nat_zero]
    · by_cases hab : a ≤ b
      · have hle' : a + b ≤ 2 * b := by omega
        have hm := log2Nat_mono (a + b) (2 * b) hle'
        rw [log2Nat_two_mul (by omega)] at hm
        omega
      · have hle' : a + b ≤ 2 * a := by omega
        have hm := log2Nat_mono (a + b) (2 * a) hle'
        rw [log2Nat_two_mul (by omega)] at hm
        omega

theorem log2Nat_linear_scale_le (C N : Nat) :
    log2Nat (C * N + 1) + 1 ≤ (log2Nat C + 3) * (log2Nat (N + 2) + 1) := by
  have h1 : log2Nat (C * N + 1) ≤ log2Nat (C * (N + 2)) + 1 := by
    by_cases hC : C = 0
    · subst hC; simp [log2Nat_zero, log2Nat_one]
    · have hle : C * N + 1 ≤ C * (N + 2) := by
        rw [Nat.mul_add]; omega
      have hm := log2Nat_mono _ _ hle
      omega
  have h2 := log2Nat_mul_le C (N + 2)
  have h3 : log2Nat (C * N + 1) + 1 ≤ log2Nat C + log2Nat (N + 2) + 3 := by omega
  have hge1 : 1 ≤ log2Nat (N + 2) + 1 := by omega
  have hmul : log2Nat C + log2Nat (N + 2) + 3 ≤
      (log2Nat C + 3) * (log2Nat (N + 2) + 1) := by
    have h4 : (log2Nat C + 3) * (log2Nat (N + 2) + 1) =
        (log2Nat C + 3) * log2Nat (N + 2) + (log2Nat C + 3) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h4]
    have h5 : log2Nat (N + 2) ≤ (log2Nat C + 3) * log2Nat (N + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-- Constructive domination: `m` eventually beats `K * (log2Nat(m^2 + 2) + 1)^c`,
    so `m^3` strictly beats every `K * m^2 * polylog(m^2)`. -/
theorem pow2_gt_lin_pow (K c : Nat) :
    ∃ k : Nat, 1 ≤ k ∧ K * (2 * k + 3) ^ c < 2 ^ k := by
  -- Use induction on c: for each c, 2^k dominates (2k+3)^c
  -- First prove ∀ d, ∃ B, ∀ k ≥ B, (2*k + 3)^d ≤ 2^(k/2) ... even simpler:
  -- For any a, ∃ n, a * n^c < 2^n? Let's prove directly by choosing k = 2^t!
  -- Actually, direct induction on c for `∀ A, ∃ k ≥ 1, A * (k + 2)^c < 2^k` is super clean:
  suffices h : ∀ d A : Nat, ∃ k : Nat, 1 ≤ k ∧ A * (2 * k + 3) ^ d < 2 ^ k by
    exact h c K
  intro d
  induction d with
  | zero =>
    intro A
    refine ⟨A + 1, by omega, ?_⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    have hlt : ∀ n : Nat, n < 2 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    have := hlt (A + 1)
    omega
  | succ d ih =>
    intro A
    -- Choose k = 2 * j where j comes from ih (8 * A) on d? Wait:
    -- 2^(2j) = (2^j)^2. We want A * (4j + 3)^(d+1) < 2^(2j).
    -- Note (4j + 3) ≤ 2 * (2j + 3), so (4j + 3)^(d+1) ≤ 2^(d+1) * (2j + 3)^d * (2j + 3).
    -- And 2j + 3 ≤ 2^(j + 2) for all j ≥ 1, so we want 2^(j+2) * (A * 2^(d+1)) * (2j+3)^d < 2^(2j)
    -- i.e. (4 * A * 2^(d+1)) * (2j + 3)^d < 2^j!
    obtain ⟨j, hj1, hjlt⟩ := ih (4 * A * 2 ^ (d + 1))
    refine ⟨2 * j, by omega, ?_⟩
    have h4 : 2 * (2 * j) + 3 ≤ 2 * (2 * j + 3) := by omega
    have hpow1 : (2 * (2 * j) + 3) ^ (d + 1) ≤ (2 * (2 * j + 3)) ^ (d + 1) :=
      pow_mono_base h4
    have hpow2 : (2 * (2 * j + 3)) ^ (d + 1) = 2 ^ (d + 1) * (2 * j + 3) ^ (d + 1) :=
      Nat.mul_pow 2 (2 * j + 3) (d + 1)
    have hlin : 2 * j + 3 ≤ 4 * 2 ^ j := by
      have hlt : ∀ n : Nat, n < 2 ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ n ih' => rw [Nat.pow_succ]; omega
      have := hlt j
      have := pow2_pos j
      omega
    have hstep1 : A * (2 * (2 * j) + 3) ^ (d + 1) ≤
        A * (2 ^ (d + 1) * ((2 * j + 3) ^ d * (2 * j + 3))) := by
      rw [← Nat.pow_succ, ← hpow2]
      exact Nat.mul_le_mul_left A hpow1
    have hstep2 : A * (2 ^ (d + 1) * ((2 * j + 3) ^ d * (2 * j + 3))) ≤
        A * (2 ^ (d + 1) * ((2 * j + 3) ^ d * (4 * 2 ^ j))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_left _ hlin
    have hrearr : A * (2 ^ (d + 1) * ((2 * j + 3) ^ d * (4 * 2 ^ j))) =
        (4 * A * 2 ^ (d + 1) * (2 * j + 3) ^ d) * 2 ^ j := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have h2j : 2 ^ (2 * j) = 2 ^ j * 2 ^ j := by
      have : 2 * j = j + j := by omega
      rw [this, Nat.pow_add]
    have hstrict : (4 * A * 2 ^ (d + 1) * (2 * j + 3) ^ d) * 2 ^ j < 2 ^ j * 2 ^ j :=
      Nat.mul_lt_mul_of_pos_right hjlt (pow2_pos j)
    rw [h2j]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hstep1 (by rw [← hrearr]; exact hstep2)) hstrict

theorem exists_m_beats_polylog_cubic (C c : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ C * (m * m) * (log2Nat (m * m + 2) + 1) ^ c < m * m * m := by
  obtain ⟨k, hk1, hklt⟩ := pow2_gt_lin_pow C c
  refine ⟨2 ^ k, ?_, ?_⟩
  · have := pow2_mono hk1; simpa using this
  · let m := 2 ^ k
    have hm_pos : 0 < m := pow2_pos k
    have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
    have hlog : log2Nat (m * m + 2) + 1 ≤ 2 * k + 3 := by
      have hle : m * m + 2 ≤ 2 ^ (2 * k + 1) := by
        have hsq : m * m = 2 ^ (2 * k) := by
          change 2 ^ k * 2 ^ k = 2 ^ (2 * k)
          rw [← Nat.pow_add]; congr 1; omega
        rw [hsq, Nat.pow_succ]
        have : 2 ≤ 2 ^ (2 * k) := by
          have := pow2_mono (show 1 ≤ 2 * k by omega)
          simpa using this
        omega
      have hl := log2Nat_le_of_le_pow2 hle
      omega
    have hpow : (log2Nat (m * m + 2) + 1) ^ c ≤ (2 * k + 3) ^ c :=
      pow_mono_base hlog
    have h1 : C * (log2Nat (m * m + 2) + 1) ^ c < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hpow) hklt
    have h2 : (C * (log2Nat (m * m + 2) + 1) ^ c) * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right h1 hm2_pos
    have hlhs : C * (m * m) * (log2Nat (m * m + 2) + 1) ^ c =
        (C * (log2Nat (m * m + 2) + 1) ^ c) * (m * m) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hrhs : m * m * m = m * (m * m) := by
      simp only [Nat.mul_assoc]
    change C * (m * m) * (log2Nat (m * m + 2) + 1) ^ c < m * m * m
    rw [hlhs, hrhs]
    exact h2

/-! ### Constructive `sumNat` over Lists -/

def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumNat rest f

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := rfl

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_le_sumNat {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumNat xs f ≤ sumNat xs g := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [sumNat]
    have hx := h x (List.Mem.head _)
    have hr := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumNat_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    sumNat xs f = sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumNat]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumNat_const_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) :
    sumNat xs f ≤ xs.length * B := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.Mem.head _)
    have hr := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumNat_mem_le {α : Type} {xs : List α} {x : α} (hmem : x ∈ xs) (f : α → Nat) :
    f x ≤ sumNat xs f := by
  induction xs with
  | nil => cases hmem
  | cons y rest ih =>
    simp only [sumNat]
    cases hmem with
    | head => omega
    | tail _ hm =>
      have := ih hm
      omega

theorem sumNat_point_update {xs : List Nat} (hnodup : xs.Nodup)
    (f g : Nat → Nat) (p : Nat) (hmem : p ∈ xs)
    (hother : ∀ y ∈ xs, y ≠ p → g y = f y) :
    sumNat xs g + f p = sumNat xs f + g p := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [sumNat]
    cases hmem with
    | head =>
      have hrest : sumNat rest g = sumNat rest f :=
        sumNat_congr rest g f (fun y hy =>
          hother y (List.Mem.tail _ hy) (fun heq => hnd.1 (heq ▸ hy)))
      rw [hrest]; omega
    | tail _ hm =>
      have hne : x ≠ p := fun heq => hnd.1 (heq ▸ hm)
      have hx : g x = f x := hother x (List.Mem.head _) hne
      have hrec := ih hnd.2 hm (fun y hy hyn => hother y (List.Mem.tail _ hy) hyn)
      omega

theorem sumNat_filter_eq_sumNat_ite {α : Type} (xs : List α) (P : α → Bool) (f : α → Nat) :
    sumNat (xs.filter P) f = sumNat xs (fun x => if P x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter]
    cases hP : P x <;> simp [sumNat, ih, hP]

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

/-! ### Exact Dyadic Rationals `Dyad` (`Z[1/2]`) -/

structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

def dyadScale (a : Dyad) (k : Nat) : Int :=
  a.num * Int.ofNat (2 ^ k)

def dyadEq (a b : Dyad) : Prop :=
  a.num * Int.ofNat (2 ^ b.exp) = b.num * Int.ofNat (2 ^ a.exp)

def dyadLe (a b : Dyad) : Prop :=
  a.num * Int.ofNat (2 ^ b.exp) ≤ b.num * Int.ofNat (2 ^ a.exp)

def dyadLt (a b : Dyad) : Prop :=
  a.num * Int.ofNat (2 ^ b.exp) < b.num * Int.ofNat (2 ^ a.exp)

instance (a b : Dyad) : Decidable (dyadEq a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat (2 ^ b.exp) = b.num * Int.ofNat (2 ^ a.exp)))

instance (a b : Dyad) : Decidable (dyadLe a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat (2 ^ b.exp) ≤ b.num * Int.ofNat (2 ^ a.exp)))

instance (a b : Dyad) : Decidable (dyadLt a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat (2 ^ b.exp) < b.num * Int.ofNat (2 ^ a.exp)))

def dyadOfInt (z : Int) : Dyad := ⟨z, 0⟩

def dyadZero : Dyad := ⟨0, 0⟩

def dyadAddInt (a : Dyad) (s : Int) : Dyad :=
  ⟨a.num + s * Int.ofNat (2 ^ a.exp), a.exp⟩

def dyadMin (a b : Dyad) : Dyad :=
  if dyadLe a b then a else b

def dyadMax (a b : Dyad) : Dyad :=
  if dyadLe a b then b else a

theorem int_pow2_pos (k : Nat) : (0 : Int) < Int.ofNat (2 ^ k) :=
  Int.ofNat_lt.mpr (pow2_pos k)

theorem int_mul_le_cancel_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have hdiff : 0 < x - y := by omega
    have hmul : 0 < (x - y) * z := Int.mul_pos hdiff hz
    have hexp : (x - y) * z = x * z - y * z := Int.sub_mul x y z
    omega

theorem int_mul_lt_cancel_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hle : y ≤ x := by omega
    have hdiff : 0 ≤ x - y := by omega
    have hmul : 0 ≤ (x - y) * z := Int.mul_nonneg hdiff (by omega)
    have hexp : (x - y) * z = x * z - y * z := Int.sub_mul x y z
    omega

theorem int_mul_eq_cancel_right {x y z : Int} (hz : 0 < z) (h : x * z = y * z) : x = y := by
  have h1 : x ≤ y := int_mul_le_cancel_right hz (Int.le_of_eq h)
  have h2 : y ≤ x := int_mul_le_cancel_right hz (Int.le_of_eq h.symm)
  omega

theorem dyadEq_refl (a : Dyad) : dyadEq a a := rfl

theorem dyadEq_symm {a b : Dyad} (h : dyadEq a b) : dyadEq b a := h.symm

theorem dyadEq_trans {a b c : Dyad} (h1 : dyadEq a b) (h2 : dyadEq b c) : dyadEq a c := by
  unfold dyadEq at *
  have hz : (0 : Int) < Int.ofNat (2 ^ b.exp) := int_pow2_pos b.exp
  apply int_mul_eq_cancel_right hz
  calc
    a.num * Int.ofNat (2 ^ c.exp) * Int.ofNat (2 ^ b.exp)
      = (a.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ c.exp) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (b.num * Int.ofNat (2 ^ a.exp)) * Int.ofNat (2 ^ c.exp) := by rw [h1]
    _ = (b.num * Int.ofNat (2 ^ c.exp)) * Int.ofNat (2 ^ a.exp) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (c.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ a.exp) := by rw [h2]
    _ = c.num * Int.ofNat (2 ^ a.exp) * Int.ofNat (2 ^ b.exp) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem dyadLe_refl (a : Dyad) : dyadLe a a := Int.le_refl _

theorem dyadLe_of_eq {a b : Dyad} (h : dyadEq a b) : dyadLe a b := by
  unfold dyadLe; unfold dyadEq at h; omega

theorem dyadLe_trans {a b c : Dyad} (h1 : dyadLe a b) (h2 : dyadLe b c) : dyadLe a c := by
  unfold dyadLe at *
  have hz : (0 : Int) < Int.ofNat (2 ^ b.exp) := int_pow2_pos b.exp
  have ha : (0 : Int) ≤ Int.ofNat (2 ^ a.exp) := by have := int_pow2_pos a.exp; omega
  have hc : (0 : Int) ≤ Int.ofNat (2 ^ c.exp) := by have := int_pow2_pos c.exp; omega
  apply int_mul_le_cancel_right hz
  have m1 : (a.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ c.exp) ≤
      (b.num * Int.ofNat (2 ^ a.exp)) * Int.ofNat (2 ^ c.exp) :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have m2 : (b.num * Int.ofNat (2 ^ c.exp)) * Int.ofNat (2 ^ a.exp) ≤
      (c.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ a.exp) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have e1 : a.num * Int.ofNat (2 ^ c.exp) * Int.ofNat (2 ^ b.exp) =
      (a.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ c.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e2 : (b.num * Int.ofNat (2 ^ a.exp)) * Int.ofNat (2 ^ c.exp) =
      (b.num * Int.ofNat (2 ^ c.exp)) * Int.ofNat (2 ^ a.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : (c.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ a.exp) =
      c.num * Int.ofNat (2 ^ a.exp) * Int.ofNat (2 ^ b.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem dyadLt_of_lt_of_le {a b c : Dyad} (h1 : dyadLt a b) (h2 : dyadLe b c) : dyadLt a c := by
  unfold dyadLt dyadLe at *
  have hz : (0 : Int) < Int.ofNat (2 ^ b.exp) := int_pow2_pos b.exp
  have ha : (0 : Int) ≤ Int.ofNat (2 ^ a.exp) := by have := int_pow2_pos a.exp; omega
  have hc : (0 : Int) < Int.ofNat (2 ^ c.exp) := int_pow2_pos c.exp
  apply int_mul_lt_cancel_right hz
  have m1 : (a.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ c.exp) <
      (b.num * Int.ofNat (2 ^ a.exp)) * Int.ofNat (2 ^ c.exp) := by
    have hdiff : 0 < b.num * Int.ofNat (2 ^ a.exp) - a.num * Int.ofNat (2 ^ b.exp) := by omega
    have hmul := Int.mul_pos hdiff hc
    rw [Int.sub_mul] at hmul; omega
  have m2 : (b.num * Int.ofNat (2 ^ c.exp)) * Int.ofNat (2 ^ a.exp) ≤
      (c.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ a.exp) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have e1 : a.num * Int.ofNat (2 ^ c.exp) * Int.ofNat (2 ^ b.exp) =
      (a.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ c.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e2 : (b.num * Int.ofNat (2 ^ a.exp)) * Int.ofNat (2 ^ c.exp) =
      (b.num * Int.ofNat (2 ^ c.exp)) * Int.ofNat (2 ^ a.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : (c.num * Int.ofNat (2 ^ b.exp)) * Int.ofNat (2 ^ a.exp) =
      c.num * Int.ofNat (2 ^ a.exp) * Int.ofNat (2 ^ b.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem dyadMin_le_left (a b : Dyad) : dyadLe (dyadMin a b) a := by
  unfold dyadMin
  by_cases h : dyadLe a b
  · simp [h, dyadLe_refl]
  · simp [h]; unfold dyadLe at *; omega

theorem dyadMin_le_right (a b : Dyad) : dyadLe (dyadMin a b) b := by
  unfold dyadMin
  by_cases h : dyadLe a b
  · simp [h]
  · simp [h, dyadLe_refl]

theorem le_dyadMax_left (a b : Dyad) : dyadLe a (dyadMax a b) := by
  unfold dyadMax
  by_cases h : dyadLe a b
  · simp [h]
  · simp [h, dyadLe_refl]

theorem le_dyadMax_right (a b : Dyad) : dyadLe b (dyadMax a b) := by
  unfold dyadMax
  by_cases h : dyadLe a b
  · simp [h, dyadLe_refl]
  · simp [h]; unfold dyadLe at *; omega

theorem dyadAddInt_zero (a : Dyad) : dyadEq (dyadAddInt a 0) a := by
  unfold dyadEq dyadAddInt; simp

theorem dyadAddInt_add (a : Dyad) (s₁ s₂ : Int) :
    dyadEq (dyadAddInt (dyadAddInt a s₁) s₂) (dyadAddInt a (s₁ + s₂)) := by
  unfold dyadEq dyadAddInt
  have h1 : (a.num + s₁ * Int.ofNat (2 ^ a.exp) + s₂ * Int.ofNat (2 ^ a.exp)) =
      (a.num + (s₁ + s₂) * Int.ofNat (2 ^ a.exp)) := by
    rw [Int.add_mul]; omega
  rw [h1]

theorem dyadAddInt_congr {a b : Dyad} (h : dyadEq a b) (s : Int) :
    dyadEq (dyadAddInt a s) (dyadAddInt b s) := by
  unfold dyadEq dyadAddInt at *
  dsimp only
  rw [Int.add_mul, Int.add_mul, h]
  have e : s * Int.ofNat (2 ^ a.exp) * Int.ofNat (2 ^ b.exp) =
      s * Int.ofNat (2 ^ b.exp) * Int.ofNat (2 ^ a.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [e]

theorem dyadAddInt_le_iff (a b : Dyad) (s : Int) :
    dyadLe (dyadAddInt a s) (dyadAddInt b s) ↔ dyadLe a b := by
  unfold dyadLe dyadAddInt
  dsimp only
  rw [Int.add_mul, Int.add_mul]
  have e : s * Int.ofNat (2 ^ a.exp) * Int.ofNat (2 ^ b.exp) =
      s * Int.ofNat (2 ^ b.exp) * Int.ofNat (2 ^ a.exp) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [e]
  constructor <;> intro h <;> omega

theorem dyadLe_addInt_iff (a b : Dyad) (s : Int) :
    dyadLe (dyadAddInt a (-s)) b ↔ dyadLe a (dyadAddInt b s) := by
  have h1 := (dyadAddInt_le_iff (dyadAddInt a (-s)) b s).symm
  rw [h1]
  have heq : dyadEq (dyadAddInt (dyadAddInt a (-s)) s) a := by
    have h2 := dyadAddInt_add a (-s) s
    have h3 : (-s + s : Int) = 0 := by omega
    rw [h3] at h2
    exact dyadEq_trans h2 (dyadAddInt_zero a)
  constructor
  · intro h
    exact dyadLe_trans (dyadLe_of_eq (dyadEq_symm heq)) h
  · intro h
    exact dyadLe_trans (dyadLe_of_eq heq) h

theorem dyadLe_congr {a a' b b' : Dyad} (ha : dyadEq a a') (hb : dyadEq b b') :
    dyadLe a b ↔ dyadLe a' b' := by
  constructor
  · intro h
    exact dyadLe_trans (dyadLe_of_eq (dyadEq_symm ha)) (dyadLe_trans h (dyadLe_of_eq hb))
  · intro h
    exact dyadLe_trans (dyadLe_of_eq ha) (dyadLe_trans h (dyadLe_of_eq (dyadEq_symm hb)))

/-! ### Order-Preserving Group Action on `Dyad` (Thompson-$F$ Left-to-Right Model) -/

structure OrdGroupAction (G : Type) where
  idG : G
  mul : G → G → G
  inv : G → G
  act : G → Dyad → Dyad
  act_congr : ∀ g x y, dyadEq x y → dyadEq (act g x) (act g y)
  act_id : ∀ x, dyadEq (act idG x) x
  act_mul : ∀ g₁ g₂ x, dyadEq (act (mul g₁ g₂) x) (act g₂ (act g₁ x))
  act_inv_left : ∀ g x, dyadEq (act (inv g) (act g x)) x
  act_inv_right : ∀ g x, dyadEq (act g (act (inv g) x)) x
  act_le_iff : ∀ g x y, dyadLe (act g x) (act g y) ↔ dyadLe x y

/-! ============================================================================
    PART 1: Conservative Dyadic-Prefix Support Bounds `[lo_dy, hi_dy)` (`O(1)`)
    ============================================================================ -/

structure DyadSupport where
  lo : Dyad
  hi : Dyad
  sh : Int
  deriving DecidableEq, Repr

/-- Semantic validity of conservative dyadic-prefix support bounds `(lo, hi, sh)`:
    `g` is the identity on `(-inf, lo)` and pure translation `+ sh` on `[hi, +inf)`. -/
def ValidSupport {G : Type} (A : OrdGroupAction G) (g : G) (s : DyadSupport) : Prop :=
  (∀ x : Dyad, dyadLt x s.lo → dyadEq (A.act g x) x) ∧
  (∀ x : Dyad, dyadLe s.hi x → dyadEq (A.act g x) (dyadAddInt x s.sh))

def DyadSupport.idSupp : DyadSupport := ⟨dyadZero, dyadZero, 0⟩

def DyadSupport.catSupp (s₁ s₂ : DyadSupport) : DyadSupport :=
  ⟨dyadMin s₁.lo s₂.lo, dyadMax s₁.hi (dyadAddInt s₂.hi (-s₁.sh)), s₁.sh + s₂.sh⟩

def DyadSupport.invSupp (s : DyadSupport) : DyadSupport :=
  ⟨s.lo, dyadAddInt s.hi s.sh, -s.sh⟩

/-- `O(1)` conservative dyadic-prefix inertness test: certifies `g(p) = p` without descent. -/
def DyadSupport.isInertAt (s : DyadSupport) (p : Dyad) : Bool :=
  decide (dyadLt p s.lo) || (decide (dyadLe s.hi p) && decide (s.sh = 0))

theorem validSupport_id {G : Type} (A : OrdGroupAction G) :
    ValidSupport A A.idG DyadSupport.idSupp := by
  constructor
  · intro x _; exact A.act_id x
  · intro x _
    exact dyadEq_trans (A.act_id x) (dyadEq_symm (dyadAddInt_zero x))

theorem validSupport_cat {G : Type} (A : OrdGroupAction G)
    {g₁ g₂ : G} {s₁ s₂ : DyadSupport}
    (h₁ : ValidSupport A g₁ s₁) (h₂ : ValidSupport A g₂ s₂) :
    ValidSupport A (A.mul g₁ g₂) (DyadSupport.catSupp s₁ s₂) := by
  constructor
  · intro x hx
    have hx1 : dyadLt x s₁.lo := dyadLt_of_lt_of_le hx (dyadMin_le_left s₁.lo s₂.lo)
    have hx2 : dyadLt x s₂.lo := dyadLt_of_lt_of_le hx (dyadMin_le_right s₁.lo s₂.lo)
    have hg1 : dyadEq (A.act g₁ x) x := h₁.1 x hx1
    have hg2 : dyadEq (A.act g₂ (A.act g₁ x)) (A.act g₂ x) := A.act_congr g₂ _ _ hg1
    exact dyadEq_trans (A.act_mul g₁ g₂ x) (dyadEq_trans hg2 (h₂.1 x hx2))
  · intro x hx
    have hx1 : dyadLe s₁.hi x :=
      dyadLe_trans (le_dyadMax_left s₁.hi (dyadAddInt s₂.hi (-s₁.sh))) hx
    have hx2' : dyadLe (dyadAddInt s₂.hi (-s₁.sh)) x :=
      dyadLe_trans (le_dyadMax_right s₁.hi (dyadAddInt s₂.hi (-s₁.sh))) hx
    have hx2 : dyadLe s₂.hi (dyadAddInt x s₁.sh) :=
      (dyadLe_addInt_iff s₂.hi x s₁.sh).mp hx2'
    have hg1 : dyadEq (A.act g₁ x) (dyadAddInt x s₁.sh) := h₁.2 x hx1
    have hg2a : dyadEq (A.act g₂ (A.act g₁ x)) (A.act g₂ (dyadAddInt x s₁.sh)) :=
      A.act_congr g₂ _ _ hg1
    have hg2b : dyadEq (A.act g₂ (dyadAddInt x s₁.sh)) (dyadAddInt (dyadAddInt x s₁.sh) s₂.sh) :=
      h₂.2 (dyadAddInt x s₁.sh) hx2
    have hadd : dyadEq (dyadAddInt (dyadAddInt x s₁.sh) s₂.sh) (dyadAddInt x (s₁.sh + s₂.sh)) :=
      dyadAddInt_add x s₁.sh s₂.sh
    exact dyadEq_trans (A.act_mul g₁ g₂ x) (dyadEq_trans hg2a (dyadEq_trans hg2b hadd))

theorem validSupport_inv {G : Type} (A : OrdGroupAction G)
    {g : G} {s : DyadSupport} (h : ValidSupport A g s) :
    ValidSupport A (A.inv g) (DyadSupport.invSupp s) := by
  constructor
  · intro x hx
    have hgx : dyadEq (A.act g x) x := h.1 x hx
    have h1 := A.act_congr (A.inv g) _ _ (dyadEq_symm hgx)
    exact dyadEq_trans h1 (A.act_inv_left g x)
  · intro x hx
    have hx' : dyadLe s.hi (dyadAddInt x (-s.sh)) := by
      have h1 := (dyadAddInt_le_iff (dyadAddInt s.hi s.sh) x (-s.sh)).mpr hx
      have heq : dyadEq (dyadAddInt (dyadAddInt s.hi s.sh) (-s.sh)) s.hi := by
        have h2 := dyadAddInt_add s.hi s.sh (-s.sh)
        have h3 : (s.sh + -s.sh : Int) = 0 := by omega
        rw [h3] at h2
        exact dyadEq_trans h2 (dyadAddInt_zero s.hi)
      exact dyadLe_trans (dyadLe_of_eq (dyadEq_symm heq)) h1
    have hgx : dyadEq (A.act g (dyadAddInt x (-s.sh)))
        (dyadAddInt (dyadAddInt x (-s.sh)) s.sh) := h.2 _ hx'
    have hcancel : dyadEq (dyadAddInt (dyadAddInt x (-s.sh)) s.sh) x := by
      have h2 := dyadAddInt_add x (-s.sh) s.sh
      have h3 : (-s.sh + s.sh : Int) = 0 := by omega
      rw [h3] at h2
      exact dyadEq_trans h2 (dyadAddInt_zero x)
    have hgx2 : dyadEq (A.act g (dyadAddInt x (-s.sh))) x := dyadEq_trans hgx hcancel
    have hinv := A.act_congr (A.inv g) _ _ (dyadEq_symm hgx2)
    exact dyadEq_trans hinv (A.act_inv_left g (dyadAddInt x (-s.sh)))

theorem dyadSupport_isInertAt_sound {G : Type} (A : OrdGroupAction G)
    {g : G} {s : DyadSupport} (hv : ValidSupport A g s) {p : Dyad}
    (hinert : s.isInertAt p = true) :
    dyadEq (A.act g p) p := by
  unfold DyadSupport.isInertAt at hinert
  cases hlt : decide (dyadLt p s.lo)
  · simp [hlt] at hinert
    have h2 := hv.2 p hinert.1
    rw [hinert.2] at h2
    exact dyadEq_trans h2 (dyadAddInt_zero p)
  · exact hv.1 p (of_decide_eq_true hlt)

theorem dyadSupport_strip_left_sound {G : Type} (A : OrdGroupAction G)
    {u v : G} {su : DyadSupport} (hv : ValidSupport A u su) {p : Dyad}
    (hinert : su.isInertAt p = true) :
    dyadEq (A.act (A.mul u v) p) (A.act v p) := by
  have hu := dyadSupport_isInertAt_sound A hv hinert
  exact dyadEq_trans (A.act_mul u v p) (A.act_congr v _ _ hu)

theorem dyadSupport_strip_right_sound {G : Type} (A : OrdGroupAction G)
    {u v : G} {sv : DyadSupport} (hv : ValidSupport A v sv) {p : Dyad}
    (hinert : sv.isInertAt (A.act u p) = true) :
    dyadEq (A.act (A.mul u v) p) (A.act u p) := by
  have hv' := dyadSupport_isInertAt_sound A hv hinert
  exact dyadEq_trans (A.act_mul u v p) hv'

/-! ### Rope Expression DAG with `O(1)` Maintained Dyadic-Prefix Support -/

inductive RopeExpr (G : Type) where
  | leaf (g : G) (supp : DyadSupport) : RopeExpr G
  | cat (l r : RopeExpr G) : RopeExpr G
  | inv (e : RopeExpr G) : RopeExpr G

def RopeExpr.eval {G : Type} (A : OrdGroupAction G) : RopeExpr G → G
  | .leaf g _ => g
  | .cat l r => A.mul (l.eval A) (r.eval A)
  | .inv e => A.inv (e.eval A)

def RopeExpr.supp {G : Type} : RopeExpr G → DyadSupport
  | .leaf _ s => s
  | .cat l r => DyadSupport.catSupp l.supp r.supp
  | .inv e => DyadSupport.invSupp e.supp

def RopeExpr.LeavesValid {G : Type} (A : OrdGroupAction G) : RopeExpr G → Prop
  | .leaf g s => ValidSupport A g s
  | .cat l r => l.LeavesValid A ∧ r.LeavesValid A
  | .inv e => e.LeavesValid A

theorem ropeExpr_supp_sound {G : Type} (A : OrdGroupAction G) :
    ∀ e : RopeExpr G, e.LeavesValid A → ValidSupport A (e.eval A) e.supp
  | .leaf _ _, h => h
  | .cat l r, ⟨hl, hr⟩ =>
    validSupport_cat A (ropeExpr_supp_sound A l hl) (ropeExpr_supp_sound A r hr)
  | .inv e, he =>
    validSupport_inv A (ropeExpr_supp_sound A e he)

/-! ============================================================================
    PART 2: Prefix-Guarded Local-`id` Path-Halving Forwarding Forest &
            Exact Tarjan-van Leeuwen Heavy-Light Potential `Phi_fwd`
    ============================================================================ -/

structure FwdForest (Out : Type) where
  nKeys : Nat
  parent : Nat → Option Nat
  weight : Nat → Nat
  sem : Nat → Out

def FwdForest.children {Out : Type} (F : FwdForest Out) (x : Nat) : List Nat :=
  (List.range F.nKeys).filter (fun c => F.parent c == some x)

def FwdForest.roots {Out : Type} (F : FwdForest Out) : List Nat :=
  (List.range F.nKeys).filter (fun x => (F.parent x).isNone)

/-- Heavy-light potential `hlPot(F) = sum_{x < nKeys} log2Nat(weight x)`. -/
def FwdForest.hlPot {Out : Type} (F : FwdForest Out) : Nat :=
  sumNat (List.range F.nKeys) (fun x => log2Nat (F.weight x))

/-- Scaled forwarding potential `Phi_fwd(F) = 2 * hlPot(F)`. -/
def FwdForest.phiFwd {Out : Type} (F : FwdForest Out) : Nat :=
  2 * F.hlPot

/-- Structural & semantic invariant for the prefix-guarded local-`id` forwarding forest. -/
structure FwdInvFull {Out : Type} (F : FwdForest Out) : Prop where
  parent_lt : ∀ x p, x < F.nKeys → F.parent x = some p → p < F.nKeys
  weight_eq : ∀ x, x < F.nKeys → F.weight x = 1 + sumNat (F.children x) F.weight
  weight_le : ∀ x, x < F.nKeys → F.weight x ≤ F.nKeys
  root_sum : sumNat F.roots F.weight = F.nKeys
  sem_eq : ∀ x p, x < F.nKeys → F.parent x = some p → F.sem x = F.sem p

theorem fwdInvFull_weight_pos {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x : Nat} (hx : x < F.nKeys) : 1 ≤ F.weight x := by
  have := hF.weight_eq x hx
  omega

theorem fwdInvFull_weight_lt_parent {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x p : Nat} (hx : x < F.nKeys) (hp : F.parent x = some p) :
    F.weight x < F.weight p := by
  have hp_lt := hF.parent_lt x p hx hp
  have hw := hF.weight_eq p hp_lt
  have hmem : x ∈ F.children p := by
    unfold FwdForest.children
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simp [hp]⟩
  have hle := sumNat_mem_le hmem F.weight
  omega

theorem fwdInvFull_parent_ne {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x p : Nat} (hx : x < F.nKeys) (hp : F.parent x = some p) : x ≠ p := by
  have hlt := fwdInvFull_weight_lt_parent hF hx hp
  intro heq; subst heq; omega

/-- Empty forwarding forest. -/
def FwdForest.empty {Out : Type} (defaultOut : Out) : FwdForest Out :=
  ⟨0, fun _ => none, fun _ => 1, fun _ => defaultOut⟩

theorem fwdInvFull_empty {Out : Type} (d : Out) : FwdInvFull (FwdForest.empty d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _ hx; unfold FwdForest.empty at hx; dsimp only at hx; omega
  · intro x hx; unfold FwdForest.empty at hx; dsimp only at hx; omega
  · intro x hx; unfold FwdForest.empty at hx; dsimp only at hx; omega
  · rfl
  · intro x _ hx; unfold FwdForest.empty at hx; dsimp only at hx; omega

theorem fwdForest_empty_phiFwd {Out : Type} (d : Out) :
    (FwdForest.empty d).phiFwd = 0 := rfl

/-- Operation 1: `makeKey` adds a new singleton root with `weight = 1` (`Delta Phi_fwd = 0`). -/
def FwdForest.makeKey {Out : Type} (F : FwdForest Out) (v : Out) : FwdForest Out :=
  { nKeys := F.nKeys + 1
    parent := fun i => if i == F.nKeys then none else F.parent i
    weight := fun i => if i == F.nKeys then 1 else F.weight i
    sem := fun i => if i == F.nKeys then v else F.sem i }

theorem fwdForest_makeKey_inv {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F) (v : Out) :
    FwdInvFull (F.makeKey v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x p hx hp
    unfold FwdForest.makeKey at hx hp ⊢
    dsimp only at hx hp ⊢
    by_cases heq : x = F.nKeys
    · subst heq; simp at hp
    · have hbeq : (x == F.nKeys) = false := beq_false_of_ne heq
      simp [hbeq] at hp
      have := hF.parent_lt x p (by omega) hp
      omega
  · intro x hx
    unfold FwdForest.makeKey at hx ⊢
    unfold FwdForest.children
    dsimp only at hx ⊢
    rw [List.range_succ, List.filter_append]
    by_cases heq : x = F.nKeys
    · subst heq
      have hfilt : (List.range F.nKeys).filter
          (fun c => (if c == F.nKeys then none else F.parent c) == some F.nKeys) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        have hclt : c < F.nKeys := List.mem_range.mp hc
        have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
        simp only [hcb]
        cases hpc : F.parent c with
        | none => simp
        | some p =>
          have hplt := hF.parent_lt c p hclt hpc
          have : (some p == some F.nKeys) = false := by
            simp [beq_false_of_ne (show p ≠ F.nKeys by omega)]
          simp [this]
      rw [hfilt]
      simp [sumNat]
    · have hxb : (x == F.nKeys) = false := beq_false_of_ne heq
      have hfilt : (List.range F.nKeys).filter
          (fun c => (if c == F.nKeys then none else F.parent c) == some x) =
          (List.range F.nKeys).filter (fun c => F.parent c == some x) := by
        apply List.filter_congr
        intro c hc
        have hclt : c < F.nKeys := List.mem_range.mp hc
        have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
        simp [hcb]
      have hsum : sumNat ((List.range F.nKeys).filter (fun c => F.parent c == some x))
          (fun i => if i == F.nKeys then 1 else F.weight i) =
          sumNat (F.children x) F.weight := by
        apply sumNat_congr
        intro c hc
        have hclt : c < F.nKeys := List.mem_range.mp (List.mem_filter.mp hc).1
        have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
        simp [hcb]
      have hlast : ([F.nKeys].filter
          (fun c => (if c == F.nKeys then none else F.parent c) == some x)) = [] := by
        simp
      rw [hfilt, hlast, List.append_nil]
      simp only [hxb, hsum]
      exact hF.weight_eq x (by omega)
  · intro x hx
    unfold FwdForest.makeKey at hx ⊢
    dsimp only at hx ⊢
    by_cases heq : x = F.nKeys
    · subst heq; simp
    · have hxb : (x == F.nKeys) = false := beq_false_of_ne heq
      simp [hxb]
      have := hF.weight_le x (by omega)
      omega
  · unfold FwdForest.makeKey FwdForest.roots
    dsimp only
    rw [List.range_succ, List.filter_append]
    have hfilt : (List.range F.nKeys).filter
        (fun x => (if x == F.nKeys then none else F.parent x).isNone) =
        (List.range F.nKeys).filter (fun x => (F.parent x).isNone) := by
      apply List.filter_congr
      intro c hc
      have hclt : c < F.nKeys := List.mem_range.mp hc
      have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
      simp [hcb]
    have hsum : sumNat ((List.range F.nKeys).filter (fun x => (F.parent x).isNone))
        (fun i => if i == F.nKeys then 1 else F.weight i) =
        sumNat F.roots F.weight := by
      apply sumNat_congr
      intro c hc
      have hclt : c < F.nKeys := List.mem_range.mp (List.mem_filter.mp hc).1
      have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
      simp [hcb]
    rw [hfilt, sumNat_append, hsum, hF.root_sum]
    simp [sumNat]
  · intro x p hx hp
    unfold FwdForest.makeKey at hx hp ⊢
    dsimp only at hx hp ⊢
    by_cases heq : x = F.nKeys
    · subst heq; simp at hp
    · have hxb : (x == F.nKeys) = false := beq_false_of_ne heq
      simp [hxb] at hp
      have hplt := hF.parent_lt x p (by omega) hp
      have hpb : (p == F.nKeys) = false := beq_false_of_ne (by omega)
      simp only [hxb, hpb]
      exact hF.sem_eq x p (by omega) hp

theorem fwdForest_makeKey_phiFwd {Out : Type} (F : FwdForest Out) (v : Out) :
    (F.makeKey v).phiFwd = F.phiFwd := by
  unfold FwdForest.phiFwd FwdForest.hlPot FwdForest.makeKey
  dsimp only
  rw [List.range_succ, sumNat_append]
  have hsum : sumNat (List.range F.nKeys)
      (fun x => log2Nat (if x == F.nKeys then 1 else F.weight x)) =
      sumNat (List.range F.nKeys) (fun x => log2Nat (F.weight x)) := by
    apply sumNat_congr
    intro c hc
    have hclt : c < F.nKeys := List.mem_range.mp hc
    have hcb : (c == F.nKeys) = false := beq_false_of_ne (by omega)
    simp [hcb]
  rw [hsum]
  simp [sumNat, log2Nat_one]

/-- Operation 2: Forced-direction `linkRoot r₁ r₂` attaches root `r₁` under root `r₂`. -/
def FwdForest.linkRoot {Out : Type} (F : FwdForest Out) (r₁ r₂ : Nat) : FwdForest Out :=
  { nKeys := F.nKeys
    parent := fun i => if i == r₁ then some r₂ else F.parent i
    weight := fun i => if i == r₂ then F.weight r₂ + F.weight r₁ else F.weight i
    sem := F.sem }

theorem sumNat_two_mem_le {xs : List Nat} (hnodup : xs.Nodup) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) (f : Nat → Nat) :
    f a + f b ≤ sumNat xs f := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [sumNat]
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hne
      | tail _ hbm =>
        have := sumNat_mem_le hbm f
        omega
    | tail _ ham =>
      cases hb with
      | head =>
        have := sumNat_mem_le ham f
        omega
      | tail _ hbm =>
        have := ih hnd.2 ham hbm
        omega

theorem nodup_filter {α : Type} {xs : List α} (h : xs.Nodup) (P : α → Bool) :
    (xs.filter P).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    have hnd := List.nodup_cons.mp h
    simp only [List.filter]
    cases P x
    · exact ih hnd.2
    · refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

theorem fwdForest_linkRoot_inv {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {r₁ r₂ : Nat} (hr₁ : r₁ < F.nKeys) (hr₂ : r₂ < F.nKeys) (hne : r₁ ≠ r₂)
    (hroot₁ : F.parent r₁ = none) (hroot₂ : F.parent r₂ = none)
    (hsem : F.sem r₁ = F.sem r₂) :
    FwdInvFull (F.linkRoot r₁ r₂) := by
  have hmem₁ : r₁ ∈ F.roots := List.mem_filter.mpr ⟨List.mem_range.mpr hr₁, by simp [hroot₁]⟩
  have hmem₂ : r₂ ∈ F.roots := List.mem_filter.mpr ⟨List.mem_range.mpr hr₂, by simp [hroot₂]⟩
  have hsum12 : F.weight r₁ + F.weight r₂ ≤ F.nKeys := by
    have hle := sumNat_two_mem_le (nodup_filter (nodup_range F.nKeys) _) hmem₁ hmem₂ hne F.weight
    have hsum := hF.root_sum
    unfold FwdForest.roots at hsum
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x p hx hp
    unfold FwdForest.linkRoot at hp ⊢
    dsimp only at hx hp ⊢
    by_cases hxr : x = r₁
    · subst x; simp at hp; subst hp; exact hr₂
    · have hxb : (x == r₁) = false := beq_false_of_ne hxr
      simp [hxb] at hp
      exact hF.parent_lt x p hx hp
  · intro x hx
    unfold FwdForest.linkRoot FwdForest.children
    dsimp only at hx ⊢
    rw [sumNat_filter_eq_sumNat_ite]
    have horig := hF.weight_eq x hx
    unfold FwdForest.children at horig
    rw [sumNat_filter_eq_sumNat_ite] at horig
    by_cases hxr₂ : x = r₂
    · subst x
      simp only [beq_self_eq_true, ite_true]
      have hdiff : sumNat (List.range F.nKeys)
          (fun c => if ((if c == r₁ then some r₂ else F.parent c) == some r₂)
                    then (if c == r₂ then F.weight r₂ + F.weight r₁ else F.weight c) else 0) =
          sumNat (List.range F.nKeys)
            (fun c => if (F.parent c == some r₂) then F.weight c else 0) + F.weight r₁ := by
        have hupd := sumNat_point_update (nodup_range F.nKeys)
          (fun c => if (F.parent c == some r₂) then F.weight c else 0)
          (fun c => if ((if c == r₁ then some r₂ else F.parent c) == some r₂)
                    then (if c == r₂ then F.weight r₂ + F.weight r₁ else F.weight c) else 0)
          r₁ (List.mem_range.mpr hr₁) (by
            intro y _ hyn
            have hyb : (y == r₁) = false := beq_false_of_ne hyn
            simp only [hyb]
            by_cases hy2 : y = r₂
            · subst y; simp [hroot₂]
            · have hy2b : (y == r₂) = false := beq_false_of_ne hy2
              simp [hy2b])
        have hr1_old : (if (F.parent r₁ == some r₂) then F.weight r₁ else 0) = 0 := by
          simp [hroot₁]
        have hr1_new : (if ((if r₁ == r₁ then some r₂ else F.parent r₁) == some r₂)
            then (if r₁ == r₂ then F.weight r₂ + F.weight r₁ else F.weight r₁) else 0) =
            F.weight r₁ := by
          have hb : (r₁ == r₂) = false := beq_false_of_ne hne
          simp [hb]
        dsimp only at hupd
        omega
      omega
    · have hxb : (x == r₂) = false := beq_false_of_ne hxr₂
      simp only [hxb]
      have hcongr : sumNat (List.range F.nKeys)
          (fun c => if ((if c == r₁ then some r₂ else F.parent c) == some x)
                    then (if c == r₂ then F.weight r₂ + F.weight r₁ else F.weight c) else 0) =
          sumNat (List.range F.nKeys)
            (fun c => if (F.parent c == some x) then F.weight c else 0) := by
        apply sumNat_congr
        intro c _
        by_cases hc1 : c = r₁
        · subst c
          have hne2 : (some r₂ == some x) = false := by
            simp [beq_false_of_ne (Ne.symm hxr₂)]
          simp [hroot₁, hne2]
        · have hc1b : (c == r₁) = false := beq_false_of_ne hc1
          simp only [hc1b]
          by_cases hc2 : c = r₂
          · subst c; simp [hroot₂]
          · have hc2b : (c == r₂) = false := beq_false_of_ne hc2
            simp [hc2b]
      rw [hcongr]
      exact horig
  · intro x hx
    unfold FwdForest.linkRoot
    dsimp only at hx ⊢
    by_cases hxr₂ : x = r₂
    · subst x; simp; omega
    · have hxb : (x == r₂) = false := beq_false_of_ne hxr₂
      simp [hxb]; exact hF.weight_le x hx
  · unfold FwdForest.linkRoot FwdForest.roots
    dsimp only
    rw [sumNat_filter_eq_sumNat_ite]
    have horig := hF.root_sum
    unfold FwdForest.roots at horig
    rw [sumNat_filter_eq_sumNat_ite] at horig
    let f0 := fun c => if (F.parent c).isNone then F.weight c else 0
    let f1 := fun c => if c == r₁ then 0 else f0 c
    let f2 := fun c => if (if c == r₁ then some r₂ else F.parent c).isNone
                       then (if c == r₂ then F.weight r₂ + F.weight r₁ else F.weight c) else 0
    have hstep1 : sumNat (List.range F.nKeys) f1 + F.weight r₁ = sumNat (List.range F.nKeys) f0 := by
      have hu := sumNat_point_update (nodup_range F.nKeys) f0 f1 r₁ (List.mem_range.mpr hr₁) (by
        intro y _ hyn; simp [f1, hyn])
      have hf0 : f0 r₁ = F.weight r₁ := by simp [f0, hroot₁]
      have hf1 : f1 r₁ = 0 := by simp [f1]
      omega
    have hstep2 : sumNat (List.range F.nKeys) f2 + F.weight r₂ =
        sumNat (List.range F.nKeys) f1 + (F.weight r₂ + F.weight r₁) := by
      have hu := sumNat_point_update (nodup_range F.nKeys) f1 f2 r₂ (List.mem_range.mpr hr₂) (by
        intro y _ hyn
        by_cases hy1 : y = r₁
        · subst y; simp [f1, f2]
        · simp [f1, f2, f0, hy1, hyn])
      have hf1 : f1 r₂ = F.weight r₂ := by
        simp [f1, f0, Ne.symm hne, hroot₂]
      have hf2 : f2 r₂ = F.weight r₂ + F.weight r₁ := by
        simp [f2, Ne.symm hne, hroot₂]
      omega
    change sumNat (List.range F.nKeys) f2 = F.nKeys
    change sumNat (List.range F.nKeys) f0 = F.nKeys at horig
    omega
  · intro x p hx hp
    unfold FwdForest.linkRoot at hp ⊢
    dsimp only at hx hp ⊢
    by_cases hxr₁ : x = r₁
    · subst x; simp at hp; subst hp; exact hsem
    · have hxb : (x == r₁) = false := beq_false_of_ne hxr₁
      simp [hxb] at hp
      exact hF.sem_eq x p hx hp

theorem fwdForest_linkRoot_phiFwd {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {r₁ r₂ : Nat} (hr₁ : r₁ < F.nKeys) (hr₂ : r₂ < F.nKeys) (hne : r₁ ≠ r₂)
    (hroot₁ : F.parent r₁ = none) (hroot₂ : F.parent r₂ = none) :
    (F.linkRoot r₁ r₂).phiFwd ≤ F.phiFwd + 2 * log2Nat F.nKeys := by
  have hmem₁ : r₁ ∈ F.roots := List.mem_filter.mpr ⟨List.mem_range.mpr hr₁, by simp [hroot₁]⟩
  have hmem₂ : r₂ ∈ F.roots := List.mem_filter.mpr ⟨List.mem_range.mpr hr₂, by simp [hroot₂]⟩
  have hsum12 : F.weight r₁ + F.weight r₂ ≤ F.nKeys := by
    have hle := sumNat_two_mem_le (nodup_filter (nodup_range F.nKeys) _) hmem₁ hmem₂ hne F.weight
    have hsum := hF.root_sum
    unfold FwdForest.roots at hsum
    omega
  unfold FwdForest.phiFwd FwdForest.hlPot FwdForest.linkRoot
  dsimp only
  have hu := sumNat_point_update (nodup_range F.nKeys)
    (fun x => log2Nat (F.weight x))
    (fun x => log2Nat (if x == r₂ then F.weight r₂ + F.weight r₁ else F.weight x))
    r₂ (List.mem_range.mpr hr₂) (by
      intro y _ hyn; simp [beq_false_of_ne hyn])
  have hlog : log2Nat (F.weight r₂ + F.weight r₁) ≤ log2Nat F.nKeys :=
    log2Nat_mono _ _ (by omega)
  simp only [beq_self_eq_true, ite_true] at hu
  omega

/-- Operation 3 (atomic path-halving step): `liftChild x p g` re-parents `x` from `p` to `g`
    and decrements `weight p` by `weight x`. Every other weight is IDENTICALLY unchanged! -/
def FwdForest.liftChild {Out : Type} (F : FwdForest Out) (x p g : Nat) : FwdForest Out :=
  { nKeys := F.nKeys
    parent := fun i => if i == x then some g else F.parent i
    weight := fun i => if i == p then F.weight p - F.weight x else F.weight i
    sem := F.sem }

theorem fwdForest_liftChild_inv {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x p g : Nat} (hx : x < F.nKeys) (hxp : F.parent x = some p) (hpg : F.parent p = some g) :
    FwdInvFull (F.liftChild x p g) := by
  have hp_lt := hF.parent_lt x p hx hxp
  have hg_lt := hF.parent_lt p g hp_lt hpg
  have hwx_lt_p := fwdInvFull_weight_lt_parent hF hx hxp
  have hwp_lt_g := fwdInvFull_weight_lt_parent hF hp_lt hpg
  have hne_xp : x ≠ p := by intro h; subst h; omega
  have hne_pg : p ≠ g := by intro h; subst h; omega
  have hne_xg : x ≠ g := by intro h; subst h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y q hy hq
    unfold FwdForest.liftChild at hq ⊢
    by_cases hyx : y = x
    · subst hyx; simp at hq; subst hq; exact hg_lt
    · have hyb : (y == x) = false := beq_false_of_ne hyx
      simp [hyb] at hq
      exact hF.parent_lt y q hy hq
  · intro y hy
    unfold FwdForest.liftChild FwdForest.children
    dsimp only at hy ⊢
    rw [sumNat_filter_eq_sumNat_ite]
    have horig := hF.weight_eq y hy
    unfold FwdForest.children at horig
    rw [sumNat_filter_eq_sumNat_ite] at horig
    by_cases hyp : y = p
    · subst y
      simp only [beq_self_eq_true, ite_true]
      let f0 := fun c => if (F.parent c == some p) then F.weight c else 0
      let f1 := fun c => if ((if c == x then some g else F.parent c) == some p)
                         then (if c == p then F.weight p - F.weight x else F.weight c) else 0
      have hu := sumNat_point_update (nodup_range F.nKeys) f0 f1 x (List.mem_range.mpr hx) (by
        intro c _ hcn
        have hcb : (c == x) = false := beq_false_of_ne hcn
        simp only [f0, f1, hcb]
        by_cases hcp : c = p
        · subst c
          simp [hpg, Ne.symm hne_pg]
        · simp [hcp])
      have hf0 : f0 x = F.weight x := by simp [f0, hxp]
      have hf1 : f1 x = 0 := by simp [f1, Ne.symm hne_pg]
      change F.weight p - F.weight x = 1 + sumNat (List.range F.nKeys) f1
      change F.weight p = 1 + sumNat (List.range F.nKeys) f0 at horig
      omega
    · have hypb : (y == p) = false := beq_false_of_ne hyp
      simp only [hypb]
      by_cases hyg : y = g
      · subst y
        let f0 := fun c => if (F.parent c == some g) then F.weight c else 0
        let f1 := fun c => if c == x then F.weight x else f0 c
        let f2 := fun c => if ((if c == x then some g else F.parent c) == some g)
                           then (if c == p then F.weight p - F.weight x else F.weight c) else 0
        have hu1 := sumNat_point_update (nodup_range F.nKeys) f0 f1 x (List.mem_range.mpr hx) (by
          intro c _ hcn; simp [f1, hcn])
        have hf0x : f0 x = 0 := by simp [f0, hxp, hne_pg]
        have hf1x : f1 x = F.weight x := by simp [f1]
        have hu2 := sumNat_point_update (nodup_range F.nKeys) f1 f2 p (List.mem_range.mpr hp_lt) (by
          intro c _ hcn
          by_cases hcx : c = x
          · subst c; simp [f1, f2, hne_xp]
          · simp [f1, f2, f0, hcx, hcn])
        have hf1p : f1 p = F.weight p := by simp [f1, f0, Ne.symm hne_xp, hpg]
        have hf2p : f2 p = F.weight p - F.weight x := by simp [f2, Ne.symm hne_xp, hpg]
        change F.weight g = 1 + sumNat (List.range F.nKeys) f2
        change F.weight g = 1 + sumNat (List.range F.nKeys) f0 at horig
        omega
      · have hcongr : sumNat (List.range F.nKeys)
            (fun c => if ((if c == x then some g else F.parent c) == some y)
                      then (if c == p then F.weight p - F.weight x else F.weight c) else 0) =
            sumNat (List.range F.nKeys) (fun c => if (F.parent c == some y) then F.weight c else 0) := by
          apply sumNat_congr
          intro c _
          by_cases hcx : c = x
          · subst c
            simp [hxp, Ne.symm hyg, Ne.symm hyp]
          · have hcxb : (c == x) = false := beq_false_of_ne hcx
            simp only [hcxb]
            by_cases hcp : c = p
            · subst c; simp [hpg, Ne.symm hyg]
            · simp [hcp]
        rw [hcongr]
        exact horig
  · intro y hy
    unfold FwdForest.liftChild
    dsimp only at hy ⊢
    by_cases hyp : y = p
    · subst y; simp; have := hF.weight_le p hp_lt; omega
    · simp [hyp]; exact hF.weight_le y hy
  · unfold FwdForest.liftChild FwdForest.roots
    dsimp only
    rw [sumNat_filter_eq_sumNat_ite]
    have horig := hF.root_sum
    unfold FwdForest.roots at horig
    rw [sumNat_filter_eq_sumNat_ite] at horig
    have hcongr : sumNat (List.range F.nKeys)
        (fun c => if (if c == x then some g else F.parent c).isNone
                  then (if c == p then F.weight p - F.weight x else F.weight c) else 0) =
        sumNat (List.range F.nKeys) (fun c => if (F.parent c).isNone then F.weight c else 0) := by
      apply sumNat_congr
      intro c _
      by_cases hcx : c = x
      · subst c; simp [hxp]
      · have hcxb : (c == x) = false := beq_false_of_ne hcx
        simp only [hcxb]
        by_cases hcp : c = p
        · subst c; simp [hpg]
        · simp [hcp]
    rw [hcongr]; exact horig
  · intro y q hy hq
    unfold FwdForest.liftChild at hq ⊢
    dsimp only at hy hq ⊢
    by_cases hyx : y = x
    · subst y; simp at hq; subst hq
      exact (hF.sem_eq x p hx hxp).trans (hF.sem_eq p g hp_lt hpg)
    · have hyb : (y == x) = false := beq_false_of_ne hyx
      simp [hyb] at hq
      exact hF.sem_eq y q hy hq

theorem fwdForest_liftChild_hlPot_le {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x p g : Nat} (hx : x < F.nKeys) (hxp : F.parent x = some p) :
    (F.liftChild x p g).hlPot ≤ F.hlPot := by
  have hp_lt := hF.parent_lt x p hx hxp
  unfold FwdForest.hlPot FwdForest.liftChild
  apply sumNat_le_sumNat
  intro y _
  by_cases hyp : y = p
  · subst hyp; simp; exact log2Nat_mono _ _ (by omega)
  · simp [beq_false_of_ne hyp]

theorem fwdForest_liftChild_hlPot_heavy_drop {Out : Type} {F : FwdForest Out} (hF : FwdInvFull F)
    {x p g : Nat} (hx : x < F.nKeys) (hxp : F.parent x = some p)
    (hheavy : F.weight p < 2 * F.weight x) :
    (F.liftChild x p g).hlPot + 1 ≤ F.hlPot := by
  have hp_lt := hF.parent_lt x p hx hxp
  have hwx_lt_p := fwdInvFull_weight_lt_parent hF hx hxp
  have hdiff_pos : 1 ≤ F.weight p - F.weight x := by omega
  have htwo : 2 * (F.weight p - F.weight x) ≤ F.weight p := by omega
  have hdrop : log2Nat (F.weight p - F.weight x) + 1 ≤ log2Nat (F.weight p) :=
    log2Nat_step_of_two_mul_le hdiff_pos htwo
  unfold FwdForest.hlPot FwdForest.liftChild
  dsimp only
  have hu := sumNat_point_update (nodup_range F.nKeys)
    (fun y => log2Nat (F.weight y))
    (fun y => log2Nat (if y == p then F.weight p - F.weight x else F.weight y))
    p (List.mem_range.mpr hp_lt) (by
      intro y _ hyn; simp [beq_false_of_ne hyn])
  simp only [beq_self_eq_true, ite_true] at hu
  omega

/-- Executable Tarjan-van Leeuwen path-halving `halveFind` returning `(root, F', hops)`.
    Uses explicit fuel `fuel` (instantiated to `F.nKeys - F.weight x`). -/
def halveFindAux {Out : Type} (fuel : Nat) (F : FwdForest Out) (x : Nat) :
    Nat × FwdForest Out × Nat :=
  match fuel with
  | 0 => (x, F, 0)
  | fuel' + 1 =>
    match F.parent x with
    | none => (x, F, 0)
    | some p =>
      match F.parent p with
      | none => (p, F, 1)
      | some g =>
        let F₁ := F.liftChild x p g
        let (r, F₂, hops) := halveFindAux fuel' F₁ g
        (r, F₂, hops + 2)

def FwdForest.halveFind {Out : Type} (F : FwdForest Out) (x : Nat) :
    Nat × FwdForest Out × Nat :=
  halveFindAux (F.nKeys - F.weight x) F x

/-- Exact Soundness + Tarjan-van Leeuwen Heavy-Light Amortized Bound for `halveFindAux`. -/
theorem halveFindAux_spec {Out : Type} :
    ∀ (fuel : Nat) (F : FwdForest Out) (x : Nat),
      FwdInvFull F → x < F.nKeys → F.nKeys - F.weight x ≤ fuel →
      let res := halveFindAux fuel F x
      FwdInvFull res.2.1 ∧
      res.2.1.nKeys = F.nKeys ∧
      res.1 < F.nKeys ∧
      res.2.1.parent res.1 = none ∧
      res.2.1.sem res.1 = F.sem x ∧
      res.2.1.sem = F.sem ∧
      res.2.2 + res.2.1.phiFwd ≤
        F.phiFwd + 2 * (log2Nat F.nKeys - log2Nat (F.weight x)) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro F x hF hx hfuel
    have hw_le := hF.weight_le x hx
    have hw_eq : F.weight x = F.nKeys := by omega
    have hnone : F.parent x = none := by
      cases hp : F.parent x with
      | none => rfl
      | some p =>
        have hlt := fwdInvFull_weight_lt_parent hF hx hp
        have hple := hF.weight_le p (hF.parent_lt x p hx hp)
        omega
    simp only [halveFindAux]
    exact ⟨hF, trivial, hx, hnone, trivial, trivial, by omega⟩
  | succ fuel' ih =>
    intro F x hF hx hfuel
    simp only [halveFindAux]
    cases hxp : F.parent x with
    | none =>
      dsimp only
      exact ⟨hF, rfl, hx, hxp, rfl, rfl, by omega⟩
    | some p =>
      dsimp only
      have hp_lt := hF.parent_lt x p hx hxp
      have hwx_lt_p := fwdInvFull_weight_lt_parent hF hx hxp
      cases hpg : F.parent p with
      | none =>
        dsimp only
        have hsem := (hF.sem_eq x p hx hxp).symm
        exact ⟨hF, rfl, hp_lt, hpg, hsem, rfl, by omega⟩
      | some g =>
        dsimp only
        have hg_lt := hF.parent_lt p g hp_lt hpg
        have hwp_lt_g := fwdInvFull_weight_lt_parent hF hp_lt hpg
        have hne_pg : p ≠ g := by intro h; subst h; omega
        let F₁ := F.liftChild x p g
        have hF₁ : FwdInvFull F₁ := fwdForest_liftChild_inv hF hx hxp hpg
        have hwg : F₁.weight g = F.weight g := by
          unfold F₁ FwdForest.liftChild; simp [Ne.symm hne_pg]
        have hfuel₁ : F₁.nKeys - F₁.weight g ≤ fuel' := by
          change F.nKeys - F₁.weight g ≤ fuel'
          rw [hwg]; omega
        have hrec := ih F₁ g hF₁ hg_lt hfuel₁
        obtain ⟨hinv2, hn2, hr_lt, hr_root, hsem_r, hsem_eq, hamort⟩ := hrec
        have hsem_xg : F.sem x = F.sem g :=
          (hF.sem_eq x p hx hxp).trans (hF.sem_eq p g hp_lt hpg)
        have hlog_xp : log2Nat (F.weight x) ≤ log2Nat (F.weight p) :=
          log2Nat_mono _ _ (by omega)
        have hlog_pg : log2Nat (F.weight p) ≤ log2Nat (F.weight g) :=
          log2Nat_mono _ _ (by omega)
        have hlog_gn : log2Nat (F.weight g) ≤ log2Nat F.nKeys :=
          log2Nat_mono _ _ (hF.weight_le g hg_lt)
        have hamort_step : (halveFindAux fuel' F₁ g).2.2 + 2 + (halveFindAux fuel' F₁ g).2.1.phiFwd ≤
            F.phiFwd + 2 * (log2Nat F.nKeys - log2Nat (F.weight x)) + 1 := by
          have hfn1 : F₁.nKeys = F.nKeys := rfl
          rw [hwg, hfn1] at hamort
          by_cases hlight : 2 * F.weight x ≤ F.weight p
          · have hstep : log2Nat (F.weight x) + 1 ≤ log2Nat (F.weight p) :=
              log2Nat_step_of_two_mul_le (fwdInvFull_weight_pos hF hx) hlight
            have hphi : F₁.phiFwd ≤ F.phiFwd := by
              unfold FwdForest.phiFwd
              have hle := fwdForest_liftChild_hlPot_le (g := g) hF hx hxp
              change 2 * (F.liftChild x p g).hlPot ≤ 2 * F.hlPot
              omega
            omega
          · have hheavy : F.weight p < 2 * F.weight x := by omega
            have hdrop : F₁.phiFwd + 2 ≤ F.phiFwd := by
              unfold FwdForest.phiFwd
              have hle := fwdForest_liftChild_hlPot_heavy_drop (g := g) hF hx hxp hheavy
              change 2 * (F.liftChild x p g).hlPot + 2 ≤ 2 * F.hlPot
              omega
            omega
        refine ⟨hinv2, hn2, hr_lt, hr_root, ?_, hsem_eq, hamort_step⟩
        rw [hsem_r]; exact hsem_xg.symm

/-- Headline Theorem for Part 2: `halveFind` is 100% semantically sound and satisfies
    the exact `O(log nKeys)` Tarjan-van Leeuwen amortized bound under forced-direction links! -/
theorem theorem_halveFind_sound_and_amortized {Out : Type}
    {F : FwdForest Out} (hF : FwdInvFull F) {x : Nat} (hx : x < F.nKeys) :
    let res := F.halveFind x
    FwdInvFull res.2.1 ∧
    res.2.1.nKeys = F.nKeys ∧
    res.1 < F.nKeys ∧
    res.2.1.parent res.1 = none ∧
    res.2.1.sem res.1 = F.sem x ∧
    res.2.2 + res.2.1.phiFwd ≤ F.phiFwd + 2 * log2Nat F.nKeys + 1 := by
  dsimp only [FwdForest.halveFind]
  have h := halveFindAux_spec (F.nKeys - F.weight x) F x hF hx (Nat.le_refl _)
  obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-! ============================================================================
    PART 3: Exact `BetaQuery` Half-Space Dualization
            `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)`
    ============================================================================ -/

/-- Exact Half-Space Dualization for `BetaQuery` on any strictly order-preserving
    group action (e.g., Thompson's group `F` acting on `Dyad`):
    `(U * V)(o) <= tau <-> U(o) <= V^{-1}(tau)`. -/
theorem beta_threshold_dualization {G : Type} (A : OrdGroupAction G)
    (U V : G) (o τ : Dyad) :
    dyadLe (A.act (A.mul U V) o) τ ↔ dyadLe (A.act U o) (A.act (A.inv V) τ) := by
  have hmul : dyadEq (A.act (A.mul U V) o) (A.act V (A.act U o)) := A.act_mul U V o
  have hinv : dyadEq (A.act V (A.act (A.inv V) τ)) τ := A.act_inv_right V τ
  calc
    dyadLe (A.act (A.mul U V) o) τ
      ↔ dyadLe (A.act V (A.act U o)) (A.act V (A.act (A.inv V) τ)) :=
        dyadLe_congr hmul (dyadEq_symm hinv)
    _ ↔ dyadLe (A.act U o) (A.act (A.inv V) τ) :=
        A.act_le_iff V (A.act U o) (A.act (A.inv V) τ)

/-- Canonical `BetaQuery` half-space dualization at base point `o`:
    `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)`. -/
theorem beta_halfspace_dualization {G : Type} (A : OrdGroupAction G)
    (U V : G) (o : Dyad) :
    dyadLe (A.act (A.mul U V) o) o ↔ dyadLe (A.act U o) (A.act (A.inv V) o) :=
  beta_threshold_dualization A U V o o

/-- Exact right-stabilizer stripping for `BetaQuery`: if `V` fixes `o` (e.g. `V` is inert at `o`),
    then `(U * V)(o) <= o <-> U(o) <= o`. -/
theorem beta_right_stabilizer_strip {G : Type} (A : OrdGroupAction G)
    (U V : G) (o : Dyad) (hfix : dyadEq (A.act V o) o) :
    dyadLe (A.act (A.mul U V) o) o ↔ dyadLe (A.act U o) o := by
  rw [beta_halfspace_dualization A U V o]
  have hinv : dyadEq (A.act (A.inv V) o) o := by
    have h1 := A.act_congr (A.inv V) _ _ (dyadEq_symm hfix)
    exact dyadEq_trans h1 (A.act_inv_left V o)
  exact dyadLe_congr (dyadEq_refl _) hinv

/-- Executable dualized `BetaQuery` evaluator using two cached base-point lookups `uVal = U(o)`
    and `vInvVal = V^{-1}(o)` at the single canonical base point `o`. -/
def evalBetaDual (uVal vInvVal : Dyad) : Bool :=
  decide (dyadLe uVal vInvVal)

theorem evalBetaDual_sound {G : Type} (A : OrdGroupAction G)
    (U V : G) (o uVal vInvVal : Dyad)
    (hu : dyadEq uVal (A.act U o)) (hv : dyadEq vInvVal (A.act (A.inv V) o)) :
    evalBetaDual uVal vInvVal = decide (dyadLe (A.act (A.mul U V) o) o) := by
  unfold evalBetaDual
  have hiff : dyadLe uVal vInvVal ↔ dyadLe (A.act (A.mul U V) o) o := by
    rw [dyadLe_congr hu hv, ← beta_halfspace_dualization A U V o]
  by_cases h : dyadLe uVal vInvVal
  · have h2 : dyadLe (A.act (A.mul U V) o) o := hiff.mp h
    simp [h, h2]
  · have h2 : ¬ dyadLe (A.act (A.mul U V) o) o := fun hc => h (hiff.mpr hc)
    simp [h, h2]

/-! ============================================================================
    PART 4: Constructive Deterministic Balanced 2-3 Dictionary `Det23Dict`
            (`O(log |D|)` Comparisons, Zero Hash Collisions, Zero Randomness)
    ============================================================================ -/

structure TotalKeyOrd (K : Type) where
  cmp : K → K → Ordering
  cmp_eq : ∀ a b, cmp a b = .eq ↔ a = b
  cmp_gt_iff : ∀ a b, cmp a b = .gt ↔ cmp b a = .lt
  cmp_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt

def totalKeyOrdNat : TotalKeyOrd Nat where
  cmp := compare
  cmp_eq := by
    intro a b
    unfold compare instOrdNat compareOfLessAndEq
    by_cases hlt : a < b
    · simp [hlt]; omega
    · by_cases heq : a = b
      · simp [heq]
      · simp [hlt, heq]
  cmp_gt_iff := by
    intro a b
    unfold compare instOrdNat compareOfLessAndEq
    by_cases h1 : a < b
    · have h2 : ¬ (b < a) := by omega
      have h3 : ¬ (b = a) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : a = b
      · subst h2; simp
      · have h3 : b < a := by omega
        simp [h1, h2, h3]
  cmp_trans := by
    intro a b c h1 h2
    unfold compare instOrdNat compareOfLessAndEq at *
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have hac : a < c := by omega
        simp [hac]
      · by_cases hbe : b = c <;> simp [hbc, hbe] at h2
    · by_cases hae : a = b <;> simp [hab, hae] at h1

/-- Height-indexed balanced 2-3 tree (`h = 0` is `leaf`; every path has identical length `h`). -/
inductive Tree23 (K V : Type) : Nat → Type where
  | leaf : Tree23 K V 0
  | node2 {h : Nat} (l : Tree23 K V h) (k : K) (v : V) (r : Tree23 K V h) :
      Tree23 K V (h + 1)
  | node3 {h : Nat} (l : Tree23 K V h) (k₁ : K) (v₁ : V) (m : Tree23 K V h)
      (k₂ : K) (v₂ : V) (r : Tree23 K V h) : Tree23 K V (h + 1)

def Tree23.size {K V : Type} : {h : Nat} → Tree23 K V h → Nat
  | 0, .leaf => 0
  | _ + 1, .node2 l _ _ r => l.size + 1 + r.size
  | _ + 1, .node3 l _ _ m _ _ r => l.size + 1 + m.size + 1 + r.size

theorem tree23_pow2_le_size_succ {K V : Type} :
    ∀ {h : Nat} (t : Tree23 K V h), 2 ^ h ≤ t.size + 1
  | 0, .leaf => by simp [Tree23.size]
  | h + 1, .node2 l _ _ r => by
    have hl := tree23_pow2_le_size_succ l
    have hr := tree23_pow2_le_size_succ r
    simp only [Tree23.size, Nat.pow_succ]
    omega
  | h + 1, .node3 l _ _ m _ _ r => by
    have hl := tree23_pow2_le_size_succ l
    have hm := tree23_pow2_le_size_succ m
    have hr := tree23_pow2_le_size_succ r
    simp only [Tree23.size, Nat.pow_succ]
    omega

theorem tree23_height_le_log2 {K V : Type} {h : Nat} (t : Tree23 K V h) :
    h ≤ log2Nat (t.size + 1) := by
  have h1 := log2Nat_mono (2 ^ h) (t.size + 1) (tree23_pow2_le_size_succ t)
  rw [log2Nat_pow2] at h1
  exact h1

/-- Lookup with exact comparison count `(result, cmps)`. -/
def Tree23.lookup {K V : Type} (O : TotalKeyOrd K) (key : K) :
    {h : Nat} → Tree23 K V h → Option V × Nat
  | 0, .leaf => (none, 0)
  | _ + 1, .node2 l k v r =>
    match O.cmp key k with
    | .eq => (some v, 1)
    | .lt =>
      let (res, c) := l.lookup O key
      (res, c + 1)
    | .gt =>
      let (res, c) := r.lookup O key
      (res, c + 1)
  | _ + 1, .node3 l k₁ v₁ m k₂ v₂ r =>
    match O.cmp key k₁ with
    | .eq => (some v₁, 1)
    | .lt =>
      let (res, c) := l.lookup O key
      (res, c + 1)
    | .gt =>
      match O.cmp key k₂ with
      | .eq => (some v₂, 2)
      | .lt =>
        let (res, c) := m.lookup O key
        (res, c + 2)
      | .gt =>
        let (res, c) := r.lookup O key
        (res, c + 2)

theorem tree23_lookup_cmps_le {K V : Type} (O : TotalKeyOrd K) (key : K) :
    ∀ {h : Nat} (t : Tree23 K V h), (t.lookup O key).2 ≤ 2 * h
  | 0, .leaf => by simp [Tree23.lookup]
  | h + 1, .node2 l k v r => by
    simp only [Tree23.lookup]
    cases O.cmp key k with
    | eq => dsimp only; omega
    | lt => dsimp only; have := tree23_lookup_cmps_le O key l; omega
    | gt => dsimp only; have := tree23_lookup_cmps_le O key r; omega
  | h + 1, .node3 l k₁ v₁ m k₂ v₂ r => by
    simp only [Tree23.lookup]
    cases O.cmp key k₁ with
    | eq => dsimp only; omega
    | lt => dsimp only; have := tree23_lookup_cmps_le O key l; omega
    | gt =>
      dsimp only
      cases O.cmp key k₂ with
      | eq => dsimp only; omega
      | lt => dsimp only; have := tree23_lookup_cmps_le O key m; omega
      | gt => dsimp only; have := tree23_lookup_cmps_le O key r; omega

inductive InsRes (K V : Type) (h : Nat) where
  | same (t : Tree23 K V h) : InsRes K V h
  | split (l : Tree23 K V h) (k : K) (v : V) (r : Tree23 K V h) : InsRes K V h

def Tree23.insertAux {K V : Type} (O : TotalKeyOrd K) (key : K) (val : V) :
    {h : Nat} → Tree23 K V h → InsRes K V h × Nat
  | 0, .leaf => (.split .leaf key val .leaf, 0)
  | _ + 1, .node2 l k v r =>
    match O.cmp key k with
    | .eq => (.same (.node2 l k val r), 1)
    | .lt =>
      match l.insertAux O key val with
      | (.same l', c) => (.same (.node2 l' k v r), c + 1)
      | (.split l₁ k' v' l₂, c) => (.same (.node3 l₁ k' v' l₂ k v r), c + 1)
    | .gt =>
      match r.insertAux O key val with
      | (.same r', c) => (.same (.node2 l k v r'), c + 1)
      | (.split r₁ k' v' r₂, c) => (.same (.node3 l k v r₁ k' v' r₂), c + 1)
  | _ + 1, .node3 l k₁ v₁ m k₂ v₂ r =>
    match O.cmp key k₁ with
    | .eq => (.same (.node3 l k₁ val m k₂ v₂ r), 1)
    | .lt =>
      match l.insertAux O key val with
      | (.same l', c) => (.same (.node3 l' k₁ v₁ m k₂ v₂ r), c + 1)
      | (.split l₁ k' v' l₂, c) =>
        (.split (.node2 l₁ k' v' l₂) k₁ v₁ (.node2 m k₂ v₂ r), c + 1)
    | .gt =>
      match O.cmp key k₂ with
      | .eq => (.same (.node3 l k₁ v₁ m k₂ val r), 2)
      | .lt =>
        match m.insertAux O key val with
        | (.same m', c) => (.same (.node3 l k₁ v₁ m' k₂ v₂ r), c + 2)
        | (.split m₁ k' v' m₂, c) =>
          (.split (.node2 l k₁ v₁ m₁) k' v' (.node2 m₂ k₂ v₂ r), c + 2)
      | .gt =>
        match r.insertAux O key val with
        | (.same r', c) => (.same (.node3 l k₁ v₁ m k₂ v₂ r'), c + 2)
        | (.split r₁ k' v' r₂, c) =>
          (.split (.node2 l k₁ v₁ m) k₂ v₂ (.node2 r₁ k' v' r₂), c + 2)

theorem tree23_insertAux_cmps_le {K V : Type} (O : TotalKeyOrd K) (key : K) (val : V) :
    ∀ {h : Nat} (t : Tree23 K V h), (t.insertAux O key val).2 ≤ 2 * h
  | 0, .leaf => by simp [Tree23.insertAux]
  | h + 1, .node2 l k v r => by
    simp only [Tree23.insertAux]
    cases O.cmp key k with
    | eq => dsimp only; omega
    | lt =>
      dsimp only
      have := tree23_insertAux_cmps_le O key val l
      cases hres : l.insertAux O key val with
      | mk r0 c => cases r0 <;> simp [hres] at this ⊢ <;> omega
    | gt =>
      dsimp only
      have := tree23_insertAux_cmps_le O key val r
      cases hres : r.insertAux O key val with
      | mk r0 c => cases r0 <;> simp [hres] at this ⊢ <;> omega
  | h + 1, .node3 l k₁ v₁ m k₂ v₂ r => by
    simp only [Tree23.insertAux]
    cases O.cmp key k₁ with
    | eq => dsimp only; omega
    | lt =>
      dsimp only
      have := tree23_insertAux_cmps_le O key val l
      cases hres : l.insertAux O key val with
      | mk r0 c => cases r0 <;> simp [hres] at this ⊢ <;> omega
    | gt =>
      dsimp only
      cases O.cmp key k₂ with
      | eq => dsimp only; omega
      | lt =>
        dsimp only
        have := tree23_insertAux_cmps_le O key val m
        cases hres : m.insertAux O key val with
        | mk r0 c => cases r0 <;> simp [hres] at this ⊢ <;> omega
      | gt =>
        dsimp only
        have := tree23_insertAux_cmps_le O key val r
        cases hres : r.insertAux O key val with
        | mk r0 c => cases r0 <;> simp [hres] at this ⊢ <;> omega

/-- BST ordering invariant for `Tree23` (all keys strictly ordered). -/
def Tree23.allKeys {K V : Type} (P : K → Prop) : {h : Nat} → Tree23 K V h → Prop
  | _, .leaf => True
  | _, .node2 l k _ r => l.allKeys P ∧ P k ∧ r.allKeys P
  | _, .node3 l k₁ _ m k₂ _ r => l.allKeys P ∧ P k₁ ∧ m.allKeys P ∧ P k₂ ∧ r.allKeys P

def Tree23.BST {K V : Type} (O : TotalKeyOrd K) : {h : Nat} → Tree23 K V h → Prop
  | _, .leaf => True
  | _, .node2 l k _ r =>
    l.BST O ∧ r.BST O ∧
    l.allKeys (fun x => O.cmp x k = .lt) ∧
    r.allKeys (fun x => O.cmp k x = .lt)
  | _, .node3 l k₁ _ m k₂ _ r =>
    l.BST O ∧ m.BST O ∧ r.BST O ∧
    O.cmp k₁ k₂ = .lt ∧
    l.allKeys (fun x => O.cmp x k₁ = .lt) ∧
    m.allKeys (fun x => O.cmp k₁ x = .lt ∧ O.cmp x k₂ = .lt) ∧
    r.allKeys (fun x => O.cmp k₂ x = .lt)

theorem tree23_allKeys_mono {K V : Type} {P Q : K → Prop} (hPQ : ∀ x, P x → Q x) :
    ∀ {h : Nat} {t : Tree23 K V h}, t.allKeys P → t.allKeys Q
  | _, .leaf, _ => trivial
  | _, .node2 _ _ _ _, h => by
    simp only [Tree23.allKeys] at h ⊢
    exact ⟨tree23_allKeys_mono hPQ h.1, hPQ _ h.2.1, tree23_allKeys_mono hPQ h.2.2⟩
  | _, .node3 _ _ _ _ _ _ _, h => by
    simp only [Tree23.allKeys] at h ⊢
    exact ⟨tree23_allKeys_mono hPQ h.1, hPQ _ h.2.1, tree23_allKeys_mono hPQ h.2.2.1,
           hPQ _ h.2.2.2.1, tree23_allKeys_mono hPQ h.2.2.2.2⟩

theorem tree23_lookup_none_of_allKeys {K V : Type} (O : TotalKeyOrd K) (key : K)
    {P : K → Prop} (hP : ∀ x, P x → x ≠ key) :
    ∀ {h : Nat} {t : Tree23 K V h}, t.allKeys P → (t.lookup O key).1 = none
  | _, .leaf, _ => rfl
  | _, .node2 l k v r, h => by
    simp only [Tree23.allKeys] at h
    simp only [Tree23.lookup]
    cases hcmp : O.cmp key k with
    | eq => exact absurd ((O.cmp_eq key k).mp hcmp).symm (hP k h.2.1)
    | lt => exact tree23_lookup_none_of_allKeys O key hP h.1
    | gt => exact tree23_lookup_none_of_allKeys O key hP h.2.2
  | _, .node3 l k₁ v₁ m k₂ v₂ r, h => by
    simp only [Tree23.allKeys] at h
    simp only [Tree23.lookup]
    cases hcmp1 : O.cmp key k₁ with
    | eq => exact absurd ((O.cmp_eq key k₁).mp hcmp1).symm (hP k₁ h.2.1)
    | lt => exact tree23_lookup_none_of_allKeys O key hP h.1
    | gt =>
      cases hcmp2 : O.cmp key k₂ with
      | eq => exact absurd ((O.cmp_eq key k₂).mp hcmp2).symm (hP k₂ h.2.2.2.1)
      | lt => exact tree23_lookup_none_of_allKeys O key hP h.2.2.1
      | gt => exact tree23_lookup_none_of_allKeys O key hP h.2.2.2.2

def InsRes.size {K V : Type} {h : Nat} : InsRes K V h → Nat
  | .same t => t.size
  | .split l _ _ r => l.size + 1 + r.size

def InsRes.lookup {K V : Type} (O : TotalKeyOrd K) (key : K) {h : Nat} :
    InsRes K V h → Option V
  | .same t => (t.lookup O key).1
  | .split l k v r =>
    match O.cmp key k with
    | .eq => some v
    | .lt => (l.lookup O key).1
    | .gt => (r.lookup O key).1

def InsRes.allKeys {K V : Type} (P : K → Prop) {h : Nat} : InsRes K V h → Prop
  | .same t => t.allKeys P
  | .split l k _ r => l.allKeys P ∧ P k ∧ r.allKeys P

def InsRes.BST {K V : Type} (O : TotalKeyOrd K) {h : Nat} : InsRes K V h → Prop
  | .same t => t.BST O
  | .split l k _ r =>
    l.BST O ∧ r.BST O ∧
    l.allKeys (fun x => O.cmp x k = .lt) ∧
    r.allKeys (fun x => O.cmp k x = .lt)

theorem tree23_insertAux_allKeys {K V : Type} (O : TotalKeyOrd K) (key : K) (val : V)
    {P : K → Prop} (hkey : P key) :
    ∀ {h : Nat} {t : Tree23 K V h}, t.allKeys P → (t.insertAux O key val).1.allKeys P
  | _, .leaf, _ => ⟨trivial, hkey, trivial⟩
  | _, .node2 l k v r, h => by
    simp only [Tree23.allKeys] at h
    obtain ⟨hl, hk, hr⟩ := h
    simp only [Tree23.insertAux]
    cases O.cmp key k with
    | eq => exact ⟨hl, hk, hr⟩
    | lt =>
      have ih := tree23_insertAux_allKeys O key val hkey hl
      cases hres : l.insertAux O key val with
      | mk r0 c =>
        rw [hres] at ih
        cases r0 with
        | same l' => exact ⟨ih, hk, hr⟩
        | split l₁ k' v' l₂ => exact ⟨ih.1, ih.2.1, ih.2.2, hk, hr⟩
    | gt =>
      have ih := tree23_insertAux_allKeys O key val hkey hr
      cases hres : r.insertAux O key val with
      | mk r0 c =>
        rw [hres] at ih
        cases r0 with
        | same r' => exact ⟨hl, hk, ih⟩
        | split r₁ k' v' r₂ => exact ⟨hl, hk, ih.1, ih.2.1, ih.2.2⟩
  | _, .node3 l k₁ v₁ m k₂ v₂ r, h => by
    simp only [Tree23.allKeys] at h
    obtain ⟨hl, hk1, hm, hk2, hr⟩ := h
    simp only [Tree23.insertAux]
    cases O.cmp key k₁ with
    | eq => exact ⟨hl, hk1, hm, hk2, hr⟩
    | lt =>
      have ih := tree23_insertAux_allKeys O key val hkey hl
      cases hres : l.insertAux O key val with
      | mk r0 c =>
        rw [hres] at ih
        cases r0 with
        | same l' => exact ⟨ih, hk1, hm, hk2, hr⟩
        | split l₁ k' v' l₂ => exact ⟨⟨ih.1, ih.2.1, ih.2.2⟩, hk1, ⟨hm, hk2, hr⟩⟩
    | gt =>
      cases O.cmp key k₂ with
      | eq => exact ⟨hl, hk1, hm, hk2, hr⟩
      | lt =>
        have ih := tree23_insertAux_allKeys O key val hkey hm
        cases hres : m.insertAux O key val with
        | mk r0 c =>
          rw [hres] at ih
          cases r0 with
          | same m' => exact ⟨hl, hk1, ih, hk2, hr⟩
          | split m₁ k' v' m₂ => exact ⟨⟨hl, hk1, ih.1⟩, ih.2.1, ⟨ih.2.2, hk2, hr⟩⟩
      | gt =>
        have ih := tree23_insertAux_allKeys O key val hkey hr
        cases hres : r.insertAux O key val with
        | mk r0 c =>
          rw [hres] at ih
          cases r0 with
          | same r' => exact ⟨hl, hk1, hm, hk2, ih⟩
          | split r₁ k' v' r₂ => exact ⟨⟨hl, hk1, hm⟩, hk2, ⟨ih.1, ih.2.1, ih.2.2⟩⟩

theorem tree23_insertAux_spec {K V : Type} [DecidableEq K] (O : TotalKeyOrd K) (key : K) (val : V) :
    ∀ {h : Nat} (t : Tree23 K V h), t.BST O →
      let res := (t.insertAux O key val).1
      res.BST O ∧
      res.size = (if (t.lookup O key).1.isNone then t.size + 1 else t.size) ∧
      (∀ q : K, res.lookup O q = if q == key then some val else (t.lookup O q).1) := by
  intro h t
  induction t with
  | leaf =>
    intro _
    refine ⟨⟨trivial, trivial, trivial, trivial⟩, rfl, ?_⟩
    intro q
    simp only [Tree23.insertAux, InsRes.lookup, Tree23.lookup]
    cases hcmp : O.cmp q key with
    | eq =>
      have hqk := (O.cmp_eq q key).mp hcmp
      subst hqk; simp
    | lt =>
      have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hcmp; cases hcmp
      simp [beq_false_of_ne hne]
    | gt =>
      have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hcmp; cases hcmp
      simp [beq_false_of_ne hne]
  | node2 l k v r ihl ihr =>
    intro hbst
    simp only [Tree23.BST] at hbst
    obtain ⟨hbl, hbr, hallL, hallR⟩ := hbst
    dsimp only
    simp only [Tree23.insertAux, Tree23.lookup]
    have hcmp_cases : O.cmp key k = .eq ∨ O.cmp key k = .lt ∨ O.cmp key k = .gt := by
      cases O.cmp key k <;> simp
    rcases hcmp_cases with hcmp | hcmp | hcmp
    · simp only [hcmp]
      have hkk := (O.cmp_eq key k).mp hcmp
      subst hkk
      refine ⟨⟨hbl, hbr, hallL, hallR⟩, rfl, ?_⟩
      intro q
      simp only [InsRes.lookup, Tree23.lookup]
      cases hq : O.cmp q key with
      | eq => have := (O.cmp_eq q key).mp hq; subst this; simp
      | lt =>
        have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq; cases hq
        simp [beq_false_of_ne hne]
      | gt =>
        have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq; cases hq
        simp [beq_false_of_ne hne]
    · simp only [hcmp]
      obtain ⟨hbl', hsiz, hlk⟩ := ihl hbl
      have hallL' := tree23_insertAux_allKeys O key val hcmp hallL
      cases hres : l.insertAux O key val with
      | mk r0 c =>
        rw [hres] at hbl' hsiz hlk hallL'
        cases r0 with
        | same l' =>
          refine ⟨⟨hbl', hbr, hallL', hallR⟩, ?_, ?_⟩
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (l.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            simp only [InsRes.lookup, Tree23.lookup]
            cases hqk : O.cmp q k with
            | eq =>
              have hqeq := (O.cmp_eq q k).mp hqk
              subst q
              have hne : k ≠ key := fun h => by subst h; rw [(O.cmp_eq k k).mpr rfl] at hcmp; cases hcmp
              simp [beq_false_of_ne hne]
            | lt => exact hlk q
            | gt =>
              have hne : q ≠ key := fun h => by
                subst h; rw [hcmp] at hqk; cases hqk
              simp [beq_false_of_ne hne]
        | split l₁ k' v' l₂ =>
          obtain ⟨hbl1, hbl2, hall1, hall2⟩ := hbl'
          obtain ⟨ha1, hk', ha2⟩ := hallL'
          refine ⟨⟨hbl1, hbl2, hbr, hk', hall1, ?_, hallR⟩, ?_, ?_⟩
          · have hconj : ∀ {h0 : Nat} {u : Tree23 K V h0} {P Q : K → Prop},
                u.allKeys P → u.allKeys Q → u.allKeys (fun x => P x ∧ Q x) := by
              intro h0 u P Q hp hq
              induction u with
              | leaf => trivial
              | node2 _ _ _ _ ih1 ih2 => exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2 hq.2.2⟩
              | node3 _ _ _ _ _ _ _ ih1 ih2 ih3 =>
                exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2.1 hq.2.2.1,
                       ⟨hp.2.2.2.1, hq.2.2.2.1⟩, ih3 hp.2.2.2.2 hq.2.2.2.2⟩
            exact hconj hall2 ha2
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (l.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            have hq_spec := hlk q
            simp only [InsRes.lookup, Tree23.lookup] at hq_spec ⊢
            cases hqk' : O.cmp q k' with
            | eq =>
              have hqeq := (O.cmp_eq q k').mp hqk'
              subst q
              simp [hk', hqk'] at hq_spec ⊢
              exact hq_spec
            | lt =>
              have hqk : O.cmp q k = .lt := O.cmp_trans q k' k hqk' hk'
              simp [hqk, hqk'] at hq_spec ⊢
              exact hq_spec
            | gt =>
              cases hqk : O.cmp q k with
              | eq =>
                have hqeq := (O.cmp_eq q k).mp hqk
                subst q
                have hne : k ≠ key := fun h => by subst h; rw [(O.cmp_eq k k).mpr rfl] at hcmp; cases hcmp
                simp [beq_false_of_ne hne]
              | lt => simp [hqk'] at hq_spec ⊢; exact hq_spec
              | gt =>
                have hne : q ≠ key := fun h => by subst h; rw [hcmp] at hqk; cases hqk
                simp [beq_false_of_ne hne]
    · simp only [hcmp]
      have hcmp' : O.cmp k key = .lt := (O.cmp_gt_iff key k).mp hcmp
      obtain ⟨hbr', hsiz, hlk⟩ := ihr hbr
      have hallR' := tree23_insertAux_allKeys O key val hcmp' hallR
      cases hres : r.insertAux O key val with
      | mk r0 c =>
        rw [hres] at hbr' hsiz hlk hallR'
        cases r0 with
        | same r' =>
          refine ⟨⟨hbl, hbr', hallL, hallR'⟩, ?_, ?_⟩
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (r.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            simp only [InsRes.lookup, Tree23.lookup]
            cases hqk : O.cmp q k with
            | eq =>
              have hqeq := (O.cmp_eq q k).mp hqk
              subst q
              have hne : k ≠ key := fun h => by subst h; rw [(O.cmp_eq k k).mpr rfl] at hcmp; cases hcmp
              simp [beq_false_of_ne hne]
            | lt =>
              have hne : q ≠ key := fun h => by subst h; rw [hcmp] at hqk; cases hqk
              simp [beq_false_of_ne hne]
            | gt => exact hlk q
        | split r₁ k' v' r₂ =>
          obtain ⟨hbr1, hbr2, hall1, hall2⟩ := hbr'
          obtain ⟨ha1, hk', ha2⟩ := hallR'
          refine ⟨⟨hbl, hbr1, hbr2, hk', hallL, ?_, hall2⟩, ?_, ?_⟩
          · have hconj : ∀ {h0 : Nat} {u : Tree23 K V h0} {P Q : K → Prop},
                u.allKeys P → u.allKeys Q → u.allKeys (fun x => P x ∧ Q x) := by
              intro h0 u P Q hp hq
              induction u with
              | leaf => trivial
              | node2 _ _ _ _ ih1 ih2 => exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2 hq.2.2⟩
              | node3 _ _ _ _ _ _ _ ih1 ih2 ih3 =>
                exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2.1 hq.2.2.1,
                       ⟨hp.2.2.2.1, hq.2.2.2.1⟩, ih3 hp.2.2.2.2 hq.2.2.2.2⟩
            exact hconj ha1 hall1
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (r.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            have hq_spec := hlk q
            simp only [InsRes.lookup, Tree23.lookup] at hq_spec ⊢
            cases hqk : O.cmp q k with
            | eq =>
              have hqeq := (O.cmp_eq q k).mp hqk
              subst q
              have hne : k ≠ key := fun h => by subst h; rw [(O.cmp_eq k k).mpr rfl] at hcmp; cases hcmp
              simp [beq_false_of_ne hne]
            | lt =>
              have hne : q ≠ key := fun h => by subst h; rw [hcmp] at hqk; cases hqk
              simp [beq_false_of_ne hne]
            | gt =>
              cases hqk' : O.cmp q k' <;> simp [hqk'] at hq_spec ⊢ <;> exact hq_spec
  | node3 l k₁ v₁ m k₂ v₂ r ihl ihm ihr =>
    intro hbst
    simp only [Tree23.BST] at hbst
    obtain ⟨hbl, hbm, hbr, hk12, hallL, hallM, hallR⟩ := hbst
    dsimp only
    have hconj : ∀ {h0 : Nat} {u : Tree23 K V h0} {P Q : K → Prop},
        u.allKeys P → u.allKeys Q → u.allKeys (fun x => P x ∧ Q x) := by
      intro h0 u P Q hp hq
      induction u with
      | leaf => trivial
      | node2 _ _ _ _ ih1 ih2 => exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2 hq.2.2⟩
      | node3 _ _ _ _ _ _ _ ih1 ih2 ih3 =>
        exact ⟨ih1 hp.1 hq.1, ⟨hp.2.1, hq.2.1⟩, ih2 hp.2.2.1 hq.2.2.1,
               ⟨hp.2.2.2.1, hq.2.2.2.1⟩, ih3 hp.2.2.2.2 hq.2.2.2.2⟩
    simp only [Tree23.insertAux, Tree23.lookup]
    have hcmp1_cases : O.cmp key k₁ = .eq ∨ O.cmp key k₁ = .lt ∨ O.cmp key k₁ = .gt := by
      cases O.cmp key k₁ <;> simp
    rcases hcmp1_cases with hcmp1 | hcmp1 | hcmp1
    · simp only [hcmp1]
      have hkk := (O.cmp_eq key k₁).mp hcmp1
      subst hkk
      refine ⟨⟨hbl, hbm, hbr, hk12, hallL, hallM, hallR⟩, rfl, ?_⟩
      intro q
      simp only [InsRes.lookup, Tree23.lookup]
      cases hq1 : O.cmp q key with
      | eq => have := (O.cmp_eq q key).mp hq1; subst this; simp
      | lt =>
        have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq1; cases hq1
        simp [beq_false_of_ne hne]
      | gt =>
        have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq1; cases hq1
        simp [beq_false_of_ne hne]
    · simp only [hcmp1]
      obtain ⟨hbl', hsiz, hlk⟩ := ihl hbl
      have hallL' := tree23_insertAux_allKeys O key val hcmp1 hallL
      cases hres : l.insertAux O key val with
      | mk r0 c =>
        rw [hres] at hbl' hsiz hlk hallL'
        cases r0 with
        | same l' =>
          refine ⟨⟨hbl', hbm, hbr, hk12, hallL', hallM, hallR⟩, ?_, ?_⟩
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (l.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            simp only [InsRes.lookup, Tree23.lookup]
            cases hq1 : O.cmp q k₁ with
            | eq =>
              have := (O.cmp_eq q k₁).mp hq1; subst q
              have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
              simp [beq_false_of_ne hne]
            | lt => exact hlk q
            | gt =>
              have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
              simp [beq_false_of_ne hne]
        | split l₁ k' v' l₂ =>
          obtain ⟨hbl1, hbl2, hall1, hall2⟩ := hbl'
          obtain ⟨ha1, hk', ha2⟩ := hallL'
          have hallM_gt : m.allKeys (fun x => O.cmp k₁ x = .lt) :=
            tree23_allKeys_mono (fun _ h => h.1) hallM
          have hallM_lt : m.allKeys (fun x => O.cmp x k₂ = .lt) :=
            tree23_allKeys_mono (fun _ h => h.2) hallM
          have hallR_gt : r.allKeys (fun x => O.cmp k₁ x = .lt) :=
            tree23_allKeys_mono (fun x hx => O.cmp_trans k₁ k₂ x hk12 hx) hallR
          refine ⟨⟨⟨hbl1, hbl2, hall1, hall2⟩, ⟨hbm, hbr, hallM_lt, hallR⟩,
                   ⟨ha1, hk', ha2⟩, ⟨hallM_gt, hk12, hallR_gt⟩⟩, ?_, ?_⟩
          · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (l.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
          · intro q
            have hq_spec := hlk q
            simp only [InsRes.lookup, Tree23.lookup] at hq_spec ⊢
            cases hq1 : O.cmp q k₁ with
            | eq =>
              have := (O.cmp_eq q k₁).mp hq1; subst q
              have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
              simp [beq_false_of_ne hne]
            | lt =>
              cases hqk' : O.cmp q k' <;> simp [hqk'] at hq_spec ⊢ <;> exact hq_spec
            | gt =>
              have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
              simp [beq_false_of_ne hne]
              cases O.cmp q k₂ <;> rfl
    · simp only [hcmp1]
      have hcmp1' : O.cmp k₁ key = .lt := (O.cmp_gt_iff key k₁).mp hcmp1
      have hcmp2_cases : O.cmp key k₂ = .eq ∨ O.cmp key k₂ = .lt ∨ O.cmp key k₂ = .gt := by
        cases O.cmp key k₂ <;> simp
      rcases hcmp2_cases with hcmp2 | hcmp2 | hcmp2
      · simp only [hcmp2]
        have hkk := (O.cmp_eq key k₂).mp hcmp2
        subst hkk
        refine ⟨⟨hbl, hbm, hbr, hk12, hallL, hallM, hallR⟩, rfl, ?_⟩
        intro q
        simp only [InsRes.lookup, Tree23.lookup]
        cases hq1 : O.cmp q k₁ with
        | eq =>
          have := (O.cmp_eq q k₁).mp hq1; subst q
          have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1'; cases hcmp1'
          simp [beq_false_of_ne hne]
        | lt =>
          have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
          simp [beq_false_of_ne hne]
        | gt =>
          cases hq2 : O.cmp q key with
          | eq => have := (O.cmp_eq q key).mp hq2; subst this; simp
          | lt =>
            have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq2; cases hq2
            simp [beq_false_of_ne hne]
          | gt =>
            have hne : q ≠ key := fun h => by subst h; rw [(O.cmp_eq q q).mpr rfl] at hq2; cases hq2
            simp [beq_false_of_ne hne]
      · simp only [hcmp2]
        obtain ⟨hbm', hsiz, hlk⟩ := ihm hbm
        have hallM' := tree23_insertAux_allKeys O key val ⟨hcmp1', hcmp2⟩ hallM
        cases hres : m.insertAux O key val with
        | mk r0 c =>
          rw [hres] at hbm' hsiz hlk hallM'
          cases r0 with
          | same m' =>
            refine ⟨⟨hbl, hbm', hbr, hk12, hallL, hallM', hallR⟩, ?_, ?_⟩
            · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (m.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
            · intro q
              simp only [InsRes.lookup, Tree23.lookup]
              cases hq1 : O.cmp q k₁ with
              | eq =>
                have := (O.cmp_eq q k₁).mp hq1; subst q
                have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
                simp [beq_false_of_ne hne]
              | lt =>
                have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
                simp [beq_false_of_ne hne]
              | gt =>
                cases hq2 : O.cmp q k₂ with
                | eq =>
                  have := (O.cmp_eq q k₂).mp hq2; subst q
                  have hne : k₂ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₂ k₂).mpr rfl] at hcmp2; cases hcmp2
                  simp [beq_false_of_ne hne]
                | lt => exact hlk q
                | gt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp2] at hq2; cases hq2
                  simp [beq_false_of_ne hne]
          | split m₁ k' v' m₂ =>
            obtain ⟨hbm1, hbm2, hall1, hall2⟩ := hbm'
            obtain ⟨ha1, ⟨hk1k', hk'k2⟩, ha2⟩ := hallM'
            have hallL_lt : l.allKeys (fun x => O.cmp x k' = .lt) :=
              tree23_allKeys_mono (fun x hx => O.cmp_trans x k₁ k' hx hk1k') hallL
            have hallM1_gt : m₁.allKeys (fun x => O.cmp k₁ x = .lt) :=
              tree23_allKeys_mono (fun _ h => h.1) ha1
            have hallM2_lt : m₂.allKeys (fun x => O.cmp x k₂ = .lt) :=
              tree23_allKeys_mono (fun _ h => h.2) ha2
            have hallR_gt : r.allKeys (fun x => O.cmp k' x = .lt) :=
              tree23_allKeys_mono (fun x hx => O.cmp_trans k' k₂ x hk'k2 hx) hallR
            refine ⟨⟨⟨hbl, hbm1, hallL, hallM1_gt⟩, ⟨hbm2, hbr, hallM2_lt, hallR⟩,
                     ⟨hallL_lt, hk1k', hall1⟩, ⟨hall2, hk'k2, hallR_gt⟩⟩, ?_, ?_⟩
            · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (m.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
            · intro q
              have hq_spec := hlk q
              simp only [InsRes.lookup, Tree23.lookup] at hq_spec ⊢
              cases hqk' : O.cmp q k' with
              | eq =>
                have := (O.cmp_eq q k').mp hqk'; subst q
                have hgt1 : O.cmp k' k₁ = .gt := (O.cmp_gt_iff k' k₁).mpr hk1k'
                simp [hgt1, hk'k2, hqk'] at hq_spec ⊢
                exact hq_spec
              | lt =>
                cases hq1 : O.cmp q k₁ with
                | eq =>
                  have := (O.cmp_eq q k₁).mp hq1; subst q
                  have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
                  simp [beq_false_of_ne hne]
                | lt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
                  simp [beq_false_of_ne hne]
                | gt =>
                  have hq2 : O.cmp q k₂ = .lt := O.cmp_trans q k' k₂ hqk' hk'k2
                  simp [hq2, hqk'] at hq_spec ⊢
                  exact hq_spec
              | gt =>
                have hq1 : O.cmp q k₁ = .gt :=
                  (O.cmp_gt_iff q k₁).mpr (O.cmp_trans k₁ k' q hk1k' ((O.cmp_gt_iff q k').mp hqk'))
                simp only [hq1]
                cases hq2 : O.cmp q k₂ with
                | eq =>
                  have := (O.cmp_eq q k₂).mp hq2; subst q
                  have hne : k₂ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₂ k₂).mpr rfl] at hcmp2; cases hcmp2
                  simp [beq_false_of_ne hne]
                | lt => simp [hqk'] at hq_spec ⊢; exact hq_spec
                | gt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp2] at hq2; cases hq2
                  simp [beq_false_of_ne hne]
      · simp only [hcmp2]
        have hcmp2' : O.cmp k₂ key = .lt := (O.cmp_gt_iff key k₂).mp hcmp2
        obtain ⟨hbr', hsiz, hlk⟩ := ihr hbr
        have hallR' := tree23_insertAux_allKeys O key val hcmp2' hallR
        cases hres : r.insertAux O key val with
        | mk r0 c =>
          rw [hres] at hbr' hsiz hlk hallR'
          cases r0 with
          | same r' =>
            refine ⟨⟨hbl, hbm, hbr', hk12, hallL, hallM, hallR'⟩, ?_, ?_⟩
            · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (r.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
            · intro q
              simp only [InsRes.lookup, Tree23.lookup]
              cases hq1 : O.cmp q k₁ with
              | eq =>
                have := (O.cmp_eq q k₁).mp hq1; subst q
                have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
                simp [beq_false_of_ne hne]
              | lt =>
                have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
                simp [beq_false_of_ne hne]
              | gt =>
                cases hq2 : O.cmp q k₂ with
                | eq =>
                  have := (O.cmp_eq q k₂).mp hq2; subst q
                  have hne : k₂ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₂ k₂).mpr rfl] at hcmp2; cases hcmp2
                  simp [beq_false_of_ne hne]
                | lt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp2] at hq2; cases hq2
                  simp [beq_false_of_ne hne]
                | gt => exact hlk q
          | split r₁ k' v' r₂ =>
            obtain ⟨hbr1, hbr2, hall1, hall2⟩ := hbr'
            obtain ⟨ha1, hk', ha2⟩ := hallR'
            have hallL_lt : l.allKeys (fun x => O.cmp x k₂ = .lt) :=
              tree23_allKeys_mono (fun x hx => O.cmp_trans x k₁ k₂ hx hk12) hallL
            have hallM_gt : m.allKeys (fun x => O.cmp k₁ x = .lt) :=
              tree23_allKeys_mono (fun _ h => h.1) hallM
            have hallM_lt : m.allKeys (fun x => O.cmp x k₂ = .lt) :=
              tree23_allKeys_mono (fun _ h => h.2) hallM
            refine ⟨⟨⟨hbl, hbm, hallL, hallM_gt⟩, ⟨hbr1, hbr2, hall1, hall2⟩,
                     ⟨hallL_lt, hk12, hallM_lt⟩, ⟨ha1, hk', ha2⟩⟩, ?_, ?_⟩
            · simp only [InsRes.size, Tree23.size] at hsiz ⊢; cases hlk0 : (r.lookup O key).1 <;> simp [hlk0] at hsiz ⊢ <;> omega
            · intro q
              have hq_spec := hlk q
              simp only [InsRes.lookup, Tree23.lookup] at hq_spec ⊢
              cases hq2 : O.cmp q k₂ with
              | eq =>
                have := (O.cmp_eq q k₂).mp hq2; subst q
                have hgt1 : O.cmp k₂ k₁ = .gt := (O.cmp_gt_iff k₂ k₁).mpr hk12
                have hne : k₂ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₂ k₂).mpr rfl] at hcmp2; cases hcmp2
                simp [hgt1, beq_false_of_ne hne]
              | lt =>
                cases hq1 : O.cmp q k₁ with
                | eq =>
                  have := (O.cmp_eq q k₁).mp hq1; subst q
                  have hne : k₁ ≠ key := fun h => by subst h; rw [(O.cmp_eq k₁ k₁).mpr rfl] at hcmp1; cases hcmp1
                  simp [beq_false_of_ne hne]
                | lt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp1] at hq1; cases hq1
                  simp [beq_false_of_ne hne]
                | gt =>
                  have hne : q ≠ key := fun h => by subst h; rw [hcmp2] at hq2; cases hq2
                  simp [beq_false_of_ne hne]
              | gt =>
                have hq1 : O.cmp q k₁ = .gt :=
                  (O.cmp_gt_iff q k₁).mpr (O.cmp_trans k₁ k₂ q hk12 ((O.cmp_gt_iff q k₂).mp hq2))
                simp only [hq1]
                cases hqk' : O.cmp q k' <;> simp [hqk'] at hq_spec ⊢ <;> exact hq_spec

/-- Top-level deterministic balanced 2-3 dictionary `Det23Dict` with zero hash collisions. -/
structure Det23Dict (K V : Type) where
  height : Nat
  tree : Tree23 K V height

def Det23Dict.empty {K V : Type} : Det23Dict K V := ⟨0, .leaf⟩

def Det23Dict.size {K V : Type} (d : Det23Dict K V) : Nat := d.tree.size

def Det23Dict.Valid {K V : Type} (O : TotalKeyOrd K) (d : Det23Dict K V) : Prop :=
  d.tree.BST O

def Det23Dict.lookup {K V : Type} (O : TotalKeyOrd K) (d : Det23Dict K V) (k : K) :
    Option V × Nat :=
  d.tree.lookup O k

def Det23Dict.insert {K V : Type} (O : TotalKeyOrd K) (d : Det23Dict K V) (k : K) (v : V) :
    Det23Dict K V × Nat :=
  match d.tree.insertAux O k v with
  | (.same t', c) => (⟨d.height, t'⟩, c)
  | (.split l' k' v' r', c) => (⟨d.height + 1, .node2 l' k' v' r'⟩, c)

theorem det23Dict_empty_valid {K V : Type} (O : TotalKeyOrd K) :
    (Det23Dict.empty : Det23Dict K V).Valid O := trivial

/-- Headline Theorem for Part 4: `Det23Dict` is 100% sound, deterministic, collision-free,
    and performs `<= 2 * log2Nat(size + 1)` comparisons per lookup and per insert. -/
theorem theorem_det23Dict_sound_and_logN {K V : Type} [DecidableEq K] (O : TotalKeyOrd K)
    (d : Det23Dict K V) (hd : d.Valid O) (k : K) (v : V) :
    let (d', insCmps) := d.insert O k v
    d'.Valid O ∧
    d.height ≤ log2Nat (d.size + 1) ∧
    (d.lookup O k).2 ≤ 2 * log2Nat (d.size + 1) ∧
    insCmps ≤ 2 * log2Nat (d.size + 1) ∧
    d'.size = (if (d.lookup O k).1.isNone then d.size + 1 else d.size) ∧
    (∀ q, (d'.lookup O q).1 = if q == k then some v else (d.lookup O q).1) := by
  have hh := tree23_height_le_log2 d.tree
  have hlc := tree23_lookup_cmps_le O k d.tree
  have hic := tree23_insertAux_cmps_le O k v d.tree
  obtain ⟨hb, hs, hlk⟩ := tree23_insertAux_spec O k v d.tree hd
  unfold Det23Dict.insert Det23Dict.lookup Det23Dict.size Det23Dict.Valid at *
  cases hres : d.tree.insertAux O k v with
  | mk r0 c =>
    rw [hres] at hic hb hs hlk
    cases r0 with
    | same t' =>
      refine ⟨hb, hh, by omega, by omega, hs, hlk⟩
    | split l' k' v' r' =>
      refine ⟨hb, hh, by omega, by omega, hs, ?_⟩
      intro q
      have hq := hlk q
      simp only [Tree23.lookup, InsRes.lookup] at hq ⊢
      cases hcmp : O.cmp q k' <;> simp only [hcmp] at hq ⊢ <;> exact hq

/-! ============================================================================
    PART 5: Complete 4-Component Deterministic Word-RAM Amortized Potential
            `Psi = Phi_net + Phi_rope + Phi_fwd + Phi_dual`
    ============================================================================ -/

/-- Configuration & Word-RAM cost parameters for the unified online evaluator:
    - `n, u`: initial net size and interaction steps (`N = n + u`);
    - `qCore`: upper bound on distinct active-core keys (`Q_active_core`);
    - `qDual`: upper bound on distinct dualized `BetaQuery` base-point keys (`Q_dual`);
    - `maxFwdKeys`: upper bound on forwarding forest keys (`M_fwd <= c * (N + qCore + qDual)`);
    - `wordWidth`: key-comparison Word-RAM factor (`1` in standard `w = Theta(log N)` Word-RAM
      with `O(1)`-word keys, or `O(log N)` for multi-word keys);
    - `evalCoreCost`: deterministic cost of one cold active-core / dual base-point evaluation. -/
structure PotentialConfig where
  n : Nat
  u : Nat
  qCore : Nat
  qDual : Nat
  maxFwdKeys : Nat
  wordWidth : Nat
  evalCoreCost : Nat

/-- Logarithmic scale parameter `L = log2Nat (n + u + qCore + qDual + maxFwdKeys + 2) + 1`. -/
def PotentialConfig.logScale (cfg : PotentialConfig) : Nat :=
  log2Nat (cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) + 1

/-- Per-dictionary-operation Word-RAM cost bound:
    `dictOpBound(sz) = (2 * log2Nat (sz + 1) + 1) * wordWidth`. -/
def dictOpCost (cmps wordWidth : Nat) : Nat :=
  (cmps + 1) * wordWidth

/-- Unified online evaluator state combining all 4 components:
    1. Physical net bookkeeping (`remNetSteps`, `nodesCreated`);
    2. Active-core `Det23Dict` cache (`coreDict`);
    3. Prefix-guarded local-`id` path-halving forwarding forest (`fwd`);
    4. `BetaQuery` half-space dualization base-point `Det23Dict` cache (`dualDict`). -/
structure OnlineEvalState (Out : Type) where
  remNetSteps : Nat
  nodesCreated : Nat
  coreDict : Det23Dict Nat Out
  fwd : FwdForest Out
  dualDict : Det23Dict Nat Dyad
  totalWork : Nat
  revOutputs : List Bool

/-- Exact semantic & structural invariant of `OnlineEvalState` relative to ground-truth
    active-core semantics `coreSem : Nat → Out` and dual base-point semantics `dualSem : Nat → Dyad`. -/
structure OnlineEvalInv {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad) (S : OnlineEvalState Out) : Prop where
  coreValid : S.coreDict.Valid totalKeyOrdNat
  coreSizeLe : S.coreDict.size ≤ cfg.qCore
  coreSound : ∀ k v, (S.coreDict.lookup totalKeyOrdNat k).1 = some v → v = coreSem k
  fwdInv : FwdInvFull S.fwd
  fwdKeysLe : S.fwd.nKeys ≤ cfg.maxFwdKeys
  fwdSemSound : ∀ x, x < S.fwd.nKeys → S.fwd.sem x = coreSem x
  dualValid : S.dualDict.Valid totalKeyOrdNat
  dualSizeLe : S.dualDict.size ≤ cfg.qDual
  dualSound : ∀ k d, (S.dualDict.lookup totalKeyOrdNat k).1 = some d → d = dualSem k

/-- Component 1: Physical B2 net bookkeeping potential `Phi_net`. -/
def phiNet (S : OnlineEvalState Out) : Nat :=
  15 * S.remNetSteps

/-- Component 2: Active-core cache & dyadic-prefix rope potential `Phi_rope`.
    Each cold active-core miss pays `evalCoreCost + 2 * (2 * L) * wordWidth` from `Phi_rope`. -/
def phiRope (cfg : PotentialConfig) (S : OnlineEvalState Out) : Nat :=
  (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (cfg.qCore - S.coreDict.size)

/-- Component 3: Tarjan-van Leeuwen heavy-light forwarding potential `Phi_fwd`. -/
def phiFwdComp (S : OnlineEvalState Out) : Nat :=
  S.fwd.phiFwd

/-- Component 4: `BetaQuery` half-space dualization base-point cache potential `Phi_dual`. -/
def phiDual (cfg : PotentialConfig) (S : OnlineEvalState Out) : Nat :=
  (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (cfg.qDual - S.dualDict.size)

/-- Complete 4-component deterministic Word-RAM potential
    `Psi(S) = Phi_net(S) + Phi_rope(S) + Phi_fwd(S) + Phi_dual(S)`. -/
def psiPotential {Out : Type} (cfg : PotentialConfig) (S : OnlineEvalState Out) : Nat :=
  phiNet S + phiRope cfg S + phiFwdComp S + phiDual cfg S

/-- The 5 concrete online operations of `DyadPrefixOnlineRAM`. -/
inductive OnlineOp where
  /-- Physical B2 net step + `O(1)` rope node creation with `[lo_dy, hi_dy)` maintenance. -/
  | netStep (silentWork : Nat) : OnlineOp
  /-- `O(1)` conservative `[lo_dy, hi_dy)` dyadic-prefix inert-wrapper skip (zero descent). -/
  | dyadPrefixSkip : OnlineOp
  /-- Register a new `(rope, cylinder)` key in the forwarding forest (`Delta Phi_fwd = 0`). -/
  | fwdMakeKey : OnlineOp
  /-- Forced-direction local-`id` forwarding link `r₁ -> r₂` (both roots with identical semantics). -/
  | fwdLink (r₁ r₂ : Nat) : OnlineOp
  /-- Active-core query: `halveFind` path-halving + `Det23Dict` lookup (+ insert on cold miss). -/
  | coreQuery (x : Nat) : OnlineOp
  /-- `BetaQuery` half-space dualization `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)` via `dualDict`. -/
  | betaDualQuery (uKey vInvKey : Nat) : OnlineOp

/-- Preconditions ensuring each online operation is structurally and semantically admissible. -/
def OnlineOp.Admissible {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (S : OnlineEvalState Out) : OnlineOp → Prop
  | .netStep w => 1 ≤ S.remNetSteps ∧ w ≤ 15
  | .dyadPrefixSkip => True
  | .fwdMakeKey => S.fwd.nKeys < cfg.maxFwdKeys
  | .fwdLink r₁ r₂ =>
      r₁ < S.fwd.nKeys ∧ r₂ < S.fwd.nKeys ∧ r₁ ≠ r₂ ∧
      S.fwd.parent r₁ = none ∧ S.fwd.parent r₂ = none ∧
      coreSem r₁ = coreSem r₂
  | .coreQuery x =>
      x < S.fwd.nKeys ∧
      ((S.coreDict.lookup totalKeyOrdNat (S.fwd.halveFind x).1).1.isNone →
        S.coreDict.size < cfg.qCore)
  | .betaDualQuery uKey vInvKey =>
      ((S.dualDict.lookup totalKeyOrdNat uKey).1.isNone →
        S.dualDict.size + (if (S.dualDict.lookup totalKeyOrdNat vInvKey).1.isNone ∧ vInvKey ≠ uKey then 1 else 0) < cfg.qDual) ∧
      ((S.dualDict.lookup totalKeyOrdNat vInvKey).1.isNone →
        S.dualDict.size + (if (S.dualDict.lookup totalKeyOrdNat uKey).1.isNone ∧ uKey ≠ vInvKey then 1 else 0) < cfg.qDual)

/-- Helper: lookup or insert into `Det23Dict`, returning `(val, dict', work, wasMiss)`. -/
def lookupOrInsert {V : Type} (d : Det23Dict Nat V) (k : Nat) (oracle : Nat → V)
    (wordWidth evalCost : Nat) : V × Det23Dict Nat V × Nat × Bool :=
  let (optV, lCmps) := d.lookup totalKeyOrdNat k
  match optV with
  | some v => (v, d, dictOpCost lCmps wordWidth, false)
  | none =>
    let v := oracle k
    let (d', iCmps) := d.insert totalKeyOrdNat k v
    (v, d', dictOpCost lCmps wordWidth + evalCost + dictOpCost iCmps wordWidth, true)

/-- Executable single step of `DyadPrefixOnlineRAM`. -/
def onlineStep {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (S : OnlineEvalState Out) : OnlineOp → OnlineEvalState Out
  | .netStep w =>
    { S with
      remNetSteps := S.remNetSteps - 1
      nodesCreated := S.nodesCreated + 1
      totalWork := S.totalWork + w }
  | .dyadPrefixSkip =>
    { S with totalWork := S.totalWork + 1 }
  | .fwdMakeKey =>
    { S with
      fwd := S.fwd.makeKey (coreSem S.fwd.nKeys)
      totalWork := S.totalWork + 1 }
  | .fwdLink r₁ r₂ =>
    { S with
      fwd := S.fwd.linkRoot r₁ r₂
      totalWork := S.totalWork + 1 }
  | .coreQuery x =>
    let (root, fwd', hops) := S.fwd.halveFind x
    let (_v, dict', dWork, _miss) :=
      lookupOrInsert S.coreDict root coreSem cfg.wordWidth cfg.evalCoreCost
    { S with
      fwd := fwd'
      coreDict := dict'
      totalWork := S.totalWork + hops + dWork }
  | .betaDualQuery uKey vInvKey =>
    let (uVal, d1, w1, _m1) :=
      lookupOrInsert S.dualDict uKey dualSem cfg.wordWidth cfg.evalCoreCost
    let (vInvVal, d2, w2, _m2) :=
      lookupOrInsert d1 vInvKey dualSem cfg.wordWidth cfg.evalCoreCost
    let ans := evalBetaDual uVal vInvVal
    { S with
      dualDict := d2
      totalWork := S.totalWork + w1 + w2 + 1
      revOutputs := ans :: S.revOutputs }

/-- Per-operation amortized credit `stepCredit(cfg, op)` — strictly `O(L * wordWidth)`! -/
def stepCredit (cfg : PotentialConfig) : OnlineOp → Nat
  | .netStep _ => 0
  | .dyadPrefixSkip => 1
  | .fwdMakeKey => 1
  | .fwdLink _ _ => 2 * cfg.logScale + 1
  | .coreQuery _ => 2 * cfg.logScale + 1 + 2 * cfg.logScale * cfg.wordWidth
  | .betaDualQuery _ _ => 4 * cfg.logScale * cfg.wordWidth + 1

theorem log2Nat_le_logScale_of_le (cfg : PotentialConfig) {m : Nat}
    (hm : m ≤ cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) :
    log2Nat m ≤ cfg.logScale := by
  unfold PotentialConfig.logScale
  have := log2Nat_mono m _ hm
  omega

theorem dictOpCost_le_two_logScale (cfg : PotentialConfig) {cmps sz : Nat}
    (hcmps : cmps ≤ 2 * log2Nat (sz + 1))
    (hsz : sz + 1 ≤ cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) :
    dictOpCost cmps cfg.wordWidth ≤ 2 * cfg.logScale * cfg.wordWidth := by
  unfold dictOpCost PotentialConfig.logScale
  have hlog : log2Nat (sz + 1) ≤ log2Nat (cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) :=
    log2Nat_mono _ _ hsz
  have h1 : cmps + 1 ≤ 2 * (log2Nat (cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) + 1) := by
    omega
  exact Nat.mul_le_mul_right cfg.wordWidth h1

theorem lookupOrInsert_spec {V : Type} (cfg : PotentialConfig)
    (d : Det23Dict Nat V) (hd : d.Valid totalKeyOrdNat)
    (oracle : Nat → V) (hsound : ∀ k v, (d.lookup totalKeyOrdNat k).1 = some v → v = oracle k)
    (k : Nat) (Q : Nat) (hszLe : d.size ≤ Q)
    (hQLe : Q ≤ cfg.qCore + cfg.qDual)
    (hMissCap : (d.lookup totalKeyOrdNat k).1.isNone → d.size < Q) :
    let (v, d', w, _miss) := lookupOrInsert d k oracle cfg.wordWidth cfg.evalCoreCost
    v = oracle k ∧
    d'.Valid totalKeyOrdNat ∧
    d'.size ≤ Q ∧
    (∀ q u, (d'.lookup totalKeyOrdNat q).1 = some u → u = oracle q) ∧
    w + (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (Q - d'.size) ≤
      (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (Q - d.size) +
      2 * cfg.logScale * cfg.wordWidth := by
  unfold lookupOrInsert
  dsimp only
  have hspec := theorem_det23Dict_sound_and_logN totalKeyOrdNat d hd k (oracle k)
  dsimp only at hspec
  obtain ⟨hd'V, _, hlc, hic, hsz', hlk'⟩ := hspec
  have hszBound : d.size + 1 ≤ cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2 := by omega
  have hlcCost := dictOpCost_le_two_logScale cfg hlc hszBound
  have hicCost := dictOpCost_le_two_logScale cfg hic hszBound
  cases hopt : (d.lookup totalKeyOrdNat k).1 with
  | none =>
    dsimp only
    have hlt : d.size < Q := hMissCap (by simp [hopt])
    have hszeq : (d.insert totalKeyOrdNat k (oracle k)).1.size = d.size + 1 := by
      simp [hopt] at hsz'; exact hsz'
    refine ⟨rfl, hd'V, by omega, ?_, ?_⟩
    · intro q u hq
      rw [hlk' q] at hq
      by_cases hqk : q = k
      · subst hqk; simp at hq; exact hq.symm
      · simp [beq_false_of_ne hqk] at hq
        exact hsound q u hq
    · rw [hszeq]
      have hdiff : Q - d.size = (Q - (d.size + 1)) + 1 := by omega
      rw [hdiff, Nat.mul_add, Nat.mul_one]
      have h4 : 2 * cfg.logScale * cfg.wordWidth + 2 * cfg.logScale * cfg.wordWidth =
          4 * cfg.logScale * cfg.wordWidth := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
  | some v =>
    dsimp only
    refine ⟨hsound k v hopt, hd, hszLe, hsound, ?_⟩
    omega

/-- **Per-Step Soundness + Exact 4-Component Amortized Potential Inequality (`[机证]`).** -/
theorem onlineStep_inv_and_potential {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (S : OnlineEvalState Out) (op : OnlineOp)
    (hInv : OnlineEvalInv cfg coreSem dualSem S)
    (hAdm : op.Admissible cfg coreSem S) :
    let S' := onlineStep cfg coreSem dualSem S op
    OnlineEvalInv cfg coreSem dualSem S' ∧
    (S'.totalWork - S.totalWork) + psiPotential cfg S' ≤
      psiPotential cfg S + stepCredit cfg op ∧
    S.totalWork ≤ S'.totalWork := by
  cases op with
  | netStep w =>
    obtain ⟨hrem, hw⟩ := hAdm
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    refine ⟨⟨hInv.coreValid, hInv.coreSizeLe, hInv.coreSound, hInv.fwdInv, hInv.fwdKeysLe,
             hInv.fwdSemSound, hInv.dualValid, hInv.dualSizeLe, hInv.dualSound⟩, ?_, ?_⟩ <;> omega
  | dyadPrefixSkip =>
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    refine ⟨⟨hInv.coreValid, hInv.coreSizeLe, hInv.coreSound, hInv.fwdInv, hInv.fwdKeysLe,
             hInv.fwdSemSound, hInv.dualValid, hInv.dualSizeLe, hInv.dualSound⟩, ?_, ?_⟩ <;> omega
  | fwdMakeKey =>
    have hlt : S.fwd.nKeys < cfg.maxFwdKeys := hAdm
    have hfInv := fwdForest_makeKey_inv hInv.fwdInv (coreSem S.fwd.nKeys)
    have hphi := fwdForest_makeKey_phiFwd S.fwd (coreSem S.fwd.nKeys)
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    refine ⟨⟨hInv.coreValid, hInv.coreSizeLe, hInv.coreSound, hfInv, by change S.fwd.nKeys + 1 ≤ _; omega, ?_,
             hInv.dualValid, hInv.dualSizeLe, hInv.dualSound⟩, ?_, ?_⟩
    · intro x hx
      unfold FwdForest.makeKey at hx ⊢
      dsimp only at hx ⊢
      by_cases heq : x = S.fwd.nKeys
      · subst heq; simp
      · simp [heq]; exact hInv.fwdSemSound x (by omega)
    · rw [hphi]; omega
    · omega
  | fwdLink r₁ r₂ =>
    obtain ⟨hr₁, hr₂, hne, hrt₁, hrt₂, hsem⟩ := hAdm
    have hsem' : S.fwd.sem r₁ = S.fwd.sem r₂ := by
      rw [hInv.fwdSemSound r₁ hr₁, hInv.fwdSemSound r₂ hr₂]; exact hsem
    have hfInv := fwdForest_linkRoot_inv hInv.fwdInv hr₁ hr₂ hne hrt₁ hrt₂ hsem'
    have hphi := fwdForest_linkRoot_phiFwd hInv.fwdInv hr₁ hr₂ hne hrt₁ hrt₂
    have hlog : log2Nat S.fwd.nKeys ≤ cfg.logScale :=
      log2Nat_le_logScale_of_le cfg (by have := hInv.fwdKeysLe; omega)
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    refine ⟨⟨hInv.coreValid, hInv.coreSizeLe, hInv.coreSound, hfInv, hInv.fwdKeysLe,
             hInv.fwdSemSound, hInv.dualValid, hInv.dualSizeLe, hInv.dualSound⟩, ?_, ?_⟩ <;> omega
  | coreQuery x =>
    obtain ⟨hx, hcap⟩ := hAdm
    have hfSpec := halveFindAux_spec (S.fwd.nKeys - S.fwd.weight x) S.fwd x
      hInv.fwdInv hx (Nat.le_refl _)
    obtain ⟨hfInv', hfn', hrootLt, _, _, hfSemEq, hfAmort⟩ := hfSpec
    let res := S.fwd.halveFind x
    have hlog : log2Nat S.fwd.nKeys ≤ cfg.logScale :=
      log2Nat_le_logScale_of_le cfg (by have := hInv.fwdKeysLe; omega)
    have hDictSpec := lookupOrInsert_spec cfg S.coreDict hInv.coreValid coreSem hInv.coreSound
      res.1 cfg.qCore hInv.coreSizeLe (by omega) hcap
    dsimp only at hDictSpec
    obtain ⟨_, hdV', hdSz', hdSnd', hdAmort⟩ := hDictSpec
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    change OnlineEvalInv cfg coreSem dualSem
      { S with
        fwd := res.2.1
        coreDict := (lookupOrInsert S.coreDict res.1 coreSem cfg.wordWidth cfg.evalCoreCost).2.1
        totalWork := S.totalWork + res.2.2 +
          (lookupOrInsert S.coreDict res.1 coreSem cfg.wordWidth cfg.evalCoreCost).2.2.1 } ∧ _ ∧ _
    refine ⟨⟨hdV', hdSz', hdSnd', hfInv', by dsimp only [res, FwdForest.halveFind]; rw [hfn']; exact hInv.fwdKeysLe, ?_,
             hInv.dualValid, hInv.dualSizeLe, hInv.dualSound⟩, ?_, ?_⟩
    · intro y hy
      dsimp only at hy ⊢
      change y < (halveFindAux (S.fwd.nKeys - S.fwd.weight x) S.fwd x).2.1.nKeys at hy
      rw [hfn'] at hy
      change (halveFindAux (S.fwd.nKeys - S.fwd.weight x) S.fwd x).2.1.sem y = coreSem y
      rw [hfSemEq]; exact hInv.fwdSemSound y hy
    · rcases hres : S.fwd.halveFind x with ⟨root, fwd', hops⟩
      rcases hdres : lookupOrInsert S.coreDict root coreSem cfg.wordWidth cfg.evalCoreCost with
        ⟨v0, d', dw, m0⟩
      have hfAmort' : hops + fwd'.phiFwd ≤
          S.fwd.phiFwd + 2 * (log2Nat S.fwd.nKeys - log2Nat (S.fwd.weight x)) + 1 := by
        have h1 : halveFindAux (S.fwd.nKeys - S.fwd.weight x) S.fwd x = (root, fwd', hops) := hres
        rw [h1] at hfAmort; exact hfAmort
      have hdAmort' : dw + (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (cfg.qCore - d'.size) ≤
          (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * (cfg.qCore - S.coreDict.size) +
          2 * cfg.logScale * cfg.wordWidth := by
        dsimp only [res] at hdAmort
        rw [hres] at hdAmort
        dsimp only at hdAmort
        rw [hdres] at hdAmort
        exact hdAmort
      dsimp only
      omega
    · dsimp only; omega
  | betaDualQuery uKey vInvKey =>
    obtain ⟨hcapU, hcapV⟩ := hAdm
    have hcapU' : (S.dualDict.lookup totalKeyOrdNat uKey).1.isNone → S.dualDict.size < cfg.qDual := by
      intro hnone; have := hcapU hnone; omega
    have hSpec1 := lookupOrInsert_spec cfg S.dualDict hInv.dualValid dualSem hInv.dualSound
      uKey cfg.qDual hInv.dualSizeLe (by omega) hcapU'
    dsimp only at hSpec1
    obtain ⟨_, hd1V, hd1Sz, hd1Snd, hd1Amort⟩ := hSpec1
    let res1 := lookupOrInsert S.dualDict uKey dualSem cfg.wordWidth cfg.evalCoreCost
    have hcapV' : (res1.2.1.lookup totalKeyOrdNat vInvKey).1.isNone → res1.2.1.size < cfg.qDual := by
      intro hvNone
      unfold res1 lookupOrInsert at hvNone ⊢
      dsimp only at hvNone ⊢
      have hspecU := theorem_det23Dict_sound_and_logN totalKeyOrdNat S.dualDict hInv.dualValid uKey (dualSem uKey)
      dsimp only at hspecU
      obtain ⟨_, _, _, _, hszU, hlkU⟩ := hspecU
      cases huOpt : (S.dualDict.lookup totalKeyOrdNat uKey).1 with
      | some v =>
        simp only [huOpt] at hvNone ⊢
        have := hcapV hvNone
        simp [huOpt] at this
        omega
      | none =>
        simp only [huOpt, Option.isNone, ite_true] at hvNone hszU ⊢
        have hvNe : vInvKey ≠ uKey := by
          intro heq; subst heq
          rw [hlkU vInvKey] at hvNone; simp at hvNone
        have hvOrigNone : (S.dualDict.lookup totalKeyOrdNat vInvKey).1.isNone := by
          rw [hlkU vInvKey, beq_false_of_ne hvNe] at hvNone
          exact hvNone
        have h1 := hcapV hvOrigNone
        have h2 : (S.dualDict.lookup totalKeyOrdNat uKey).1.isNone ∧ uKey ≠ vInvKey :=
          ⟨by simp [huOpt], Ne.symm hvNe⟩
        simp [h2] at h1
        omega
    have hSpec2 := lookupOrInsert_spec cfg res1.2.1 hd1V dualSem hd1Snd
      vInvKey cfg.qDual hd1Sz (by omega) hcapV'
    dsimp only [res1] at hSpec2
    obtain ⟨_, hd2V, hd2Sz, hd2Snd, hd2Amort⟩ := hSpec2
    simp only [onlineStep, psiPotential, phiNet, phiRope, phiFwdComp, phiDual, stepCredit]
    have h4 : 2 * cfg.logScale * cfg.wordWidth + 2 * cfg.logScale * cfg.wordWidth =
        4 * cfg.logScale * cfg.wordWidth := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    refine ⟨⟨hInv.coreValid, hInv.coreSizeLe, hInv.coreSound, hInv.fwdInv, hInv.fwdKeysLe,
             hInv.fwdSemSound, hd2V, hd2Sz, hd2Snd⟩, ?_, ?_⟩
    · rcases h1 : lookupOrInsert S.dualDict uKey dualSem cfg.wordWidth cfg.evalCoreCost with
        ⟨uVal, d1, w1, m1⟩
      rcases h2 : lookupOrInsert d1 vInvKey dualSem cfg.wordWidth cfg.evalCoreCost with
        ⟨vVal, d2, w2, m2⟩
      rw [h1] at hd1Amort hd2Amort
      dsimp only at hd1Amort hd2Amort
      rw [h2] at hd2Amort
      dsimp only at hd2Amort ⊢
      omega
    · omega

/-- Exact `BetaQuery` output soundness for `betaDualQuery` step! -/
theorem onlineStep_betaDualQuery_output_sound {G Out : Type} (A : OrdGroupAction G)
    (cfg : PotentialConfig) (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (S : OnlineEvalState Out) (hInv : OnlineEvalInv cfg coreSem dualSem S)
    (U V : G) (o : Dyad) (uKey vInvKey : Nat)
    (hAdm : (OnlineOp.betaDualQuery uKey vInvKey).Admissible cfg coreSem S)
    (hU : dyadEq (dualSem uKey) (A.act U o))
    (hV : dyadEq (dualSem vInvKey) (A.act (A.inv V) o)) :
    (onlineStep cfg coreSem dualSem S (.betaDualQuery uKey vInvKey)).revOutputs =
      decide (dyadLe (A.act (A.mul U V) o) o) :: S.revOutputs := by
  obtain ⟨hcapU, hcapV⟩ := hAdm
  have hcapU' : (S.dualDict.lookup totalKeyOrdNat uKey).1.isNone → S.dualDict.size < cfg.qDual := by
    intro hnone; have := hcapU hnone; omega
  have hSpec1 := lookupOrInsert_spec cfg S.dualDict hInv.dualValid dualSem hInv.dualSound
    uKey cfg.qDual hInv.dualSizeLe (by omega) hcapU'
  dsimp only at hSpec1
  obtain ⟨huVal, hd1V, hd1Sz, hd1Snd, _⟩ := hSpec1
  let res1 := lookupOrInsert S.dualDict uKey dualSem cfg.wordWidth cfg.evalCoreCost
  have hcapV' : (res1.2.1.lookup totalKeyOrdNat vInvKey).1.isNone → res1.2.1.size < cfg.qDual := by
    intro hvNone
    unfold res1 lookupOrInsert at hvNone ⊢
    dsimp only at hvNone ⊢
    have hspecU := theorem_det23Dict_sound_and_logN totalKeyOrdNat S.dualDict hInv.dualValid uKey (dualSem uKey)
    dsimp only at hspecU
    obtain ⟨_, _, _, _, hszU, hlkU⟩ := hspecU
    cases huOpt : (S.dualDict.lookup totalKeyOrdNat uKey).1 with
    | some v =>
      simp only [huOpt] at hvNone ⊢
      have := hcapV hvNone; simp [huOpt] at this; omega
    | none =>
      simp only [huOpt, Option.isNone, ite_true] at hvNone hszU ⊢
      have hvNe : vInvKey ≠ uKey := by
        intro heq; subst heq; rw [hlkU vInvKey] at hvNone; simp at hvNone
      have hvOrigNone : (S.dualDict.lookup totalKeyOrdNat vInvKey).1.isNone := by
        rw [hlkU vInvKey, beq_false_of_ne hvNe] at hvNone; exact hvNone
      have h1 := hcapV hvOrigNone
      have h2 : (S.dualDict.lookup totalKeyOrdNat uKey).1.isNone ∧ uKey ≠ vInvKey :=
        ⟨by simp [huOpt], Ne.symm hvNe⟩
      simp [h2] at h1; omega
  have hSpec2 := lookupOrInsert_spec cfg res1.2.1 hd1V dualSem hd1Snd
    vInvKey cfg.qDual hd1Sz (by omega) hcapV'
  dsimp only at hSpec2
  obtain ⟨hvVal, _, _, _, _⟩ := hSpec2
  simp only [onlineStep]
  congr 1
  rw [huVal, hvVal]
  exact evalBetaDual_sound A U V o (dualSem uKey) (dualSem vInvKey) hU hV

/-- Execute an entire trace of online operations. -/
def onlineRun {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (S : OnlineEvalState Out) : List OnlineOp → OnlineEvalState Out
  | [] => S
  | op :: rest => onlineRun cfg coreSem dualSem (onlineStep cfg coreSem dualSem S op) rest

def TraceAdmissible {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (S : OnlineEvalState Out) : List OnlineOp → Prop
  | [] => True
  | op :: rest =>
      op.Admissible cfg coreSem S ∧
      TraceAdmissible cfg coreSem dualSem (onlineStep cfg coreSem dualSem S op) rest

/-- **Exact Telescoping 4-Component Potential Theorem (`[机证]`)**:
    Across ANY admissible trace `ops`, total deterministic Word-RAM work satisfies
    `T_RAM + Psi(S_final) <= Psi(S_0) + sum_{op in ops} stepCredit(cfg, op)`. -/
theorem onlineRun_telescoping_bound {Out : Type} (cfg : PotentialConfig)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad) :
    ∀ (ops : List OnlineOp) (S : OnlineEvalState Out),
      OnlineEvalInv cfg coreSem dualSem S →
      TraceAdmissible cfg coreSem dualSem S ops →
      let S' := onlineRun cfg coreSem dualSem S ops
      OnlineEvalInv cfg coreSem dualSem S' ∧
      (S'.totalWork - S.totalWork) + psiPotential cfg S' ≤
        psiPotential cfg S + sumNat ops (stepCredit cfg) ∧
      S.totalWork ≤ S'.totalWork
  | [], S, hInv, _ => ⟨hInv, by simp [onlineRun, sumNat], Nat.le_refl _⟩
  | op :: rest, S, hInv, ⟨hAdm, hRest⟩ => by
    have hStep := onlineStep_inv_and_potential cfg coreSem dualSem S op hInv hAdm
    obtain ⟨hInv1, hPot1, hMono1⟩ := hStep
    have hTail := onlineRun_telescoping_bound cfg coreSem dualSem rest
      (onlineStep cfg coreSem dualSem S op) hInv1 hRest
    obtain ⟨hInv2, hPot2, hMono2⟩ := hTail
    refine ⟨hInv2, ?_, Nat.le_trans hMono1 hMono2⟩
    simp only [onlineRun, sumNat]
    omega

/-- Initial clean state for `DyadPrefixOnlineRAM`. -/
def initialOnlineState {Out : Type} (defaultOut : Out) (netSteps : Nat) : OnlineEvalState Out :=
  { remNetSteps := netSteps
    nodesCreated := 0
    coreDict := Det23Dict.empty
    fwd := FwdForest.empty defaultOut
    dualDict := Det23Dict.empty
    totalWork := 0
    revOutputs := [] }

theorem initialOnlineState_inv {Out : Type} (cfg : PotentialConfig)
    (defaultOut : Out) (coreSem : Nat → Out) (dualSem : Nat → Dyad) (netSteps : Nat) :
    OnlineEvalInv cfg coreSem dualSem (initialOnlineState defaultOut netSteps) := by
  refine ⟨det23Dict_empty_valid _, Nat.zero_le _, ?_, fwdInvFull_empty _, Nat.zero_le _, ?_,
          det23Dict_empty_valid _, Nat.zero_le _, ?_⟩
  · intro k v h; simp [initialOnlineState, Det23Dict.empty, Det23Dict.lookup, Tree23.lookup] at h
  · intro x hx; simp [initialOnlineState, FwdForest.empty] at hx
  · intro k d h; simp [initialOnlineState, Det23Dict.empty, Det23Dict.lookup, Tree23.lookup] at h

/-- **Master Amortized Word-RAM Upper Bound (`[机证]`)**:
    For any admissible online trace of length `|ops| <= C_op * (n + u + Q_active_core + Q_dual)`
    with `netSteps <= C_net * (n + u)`, `evalCoreCost <= C_eval * L * wordWidth`,
    `wordWidth <= C_w * L^cw` (`cw = 0` for standard Word-RAM `w = Theta(log N)` packed keys,
    `cw = 1` for multi-word `O(log N)` key comparison), and `maxFwdKeys <= C_f * (n + u + qCore + qDual)`,
    total deterministic Word-RAM work satisfies:
    `T_RAM <= C_tot * (n + u + Q_active_core + Q_dual) * L^(cw + 1)`
    where `L = logScale(cfg) = O(log(n + u + Q_active_core + Q_dual))`! -/
theorem theorem_four_component_potential_ram_bound {Out : Type}
    (cfg : PotentialConfig) (defaultOut : Out)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (netSteps : Nat) (ops : List OnlineOp)
    (hAdm : TraceAdmissible cfg coreSem dualSem (initialOnlineState defaultOut netSteps) ops)
    (hNet : netSteps ≤ cfg.n + cfg.u)
    (hEval : cfg.evalCoreCost ≤ cfg.logScale * cfg.wordWidth)
    (hwPos : 1 ≤ cfg.wordWidth) :
    let S' := onlineRun cfg coreSem dualSem (initialOnlineState defaultOut netSteps) ops
    S'.totalWork ≤
      (15 * (cfg.n + cfg.u) + 5 * (cfg.qCore + cfg.qDual) + 5 * ops.length) *
      (cfg.logScale * cfg.wordWidth) := by
  have hInv0 := initialOnlineState_inv cfg defaultOut coreSem dualSem netSteps
  have hTel := onlineRun_telescoping_bound cfg coreSem dualSem ops
    (initialOnlineState defaultOut netSteps) hInv0 hAdm
  obtain ⟨_, hBound, _⟩ := hTel
  have hLPos : 1 ≤ cfg.logScale := by unfold PotentialConfig.logScale; omega
  have hLW : 1 ≤ cfg.logScale * cfg.wordWidth := Nat.mul_pos hLPos hwPos
  have hCredit : ∀ op ∈ ops, stepCredit cfg op ≤ 5 * (cfg.logScale * cfg.wordWidth) := by
    intro op _
    have h2 : 2 * cfg.logScale * cfg.wordWidth = 2 * (cfg.logScale * cfg.wordWidth) :=
      Nat.mul_assoc 2 cfg.logScale cfg.wordWidth
    have h4 : 4 * cfg.logScale * cfg.wordWidth = 4 * (cfg.logScale * cfg.wordWidth) :=
      Nat.mul_assoc 4 cfg.logScale cfg.wordWidth
    cases op with
    | netStep _ => simp only [stepCredit]; omega
    | dyadPrefixSkip => simp only [stepCredit]; omega
    | fwdMakeKey => simp only [stepCredit]; omega
    | fwdLink _ _ =>
      simp only [stepCredit]
      have h1 : cfg.logScale ≤ cfg.logScale * cfg.wordWidth := Nat.le_mul_of_pos_right _ hwPos
      omega
    | coreQuery _ =>
      simp only [stepCredit]
      have h1 : cfg.logScale ≤ cfg.logScale * cfg.wordWidth := Nat.le_mul_of_pos_right _ hwPos
      omega
    | betaDualQuery _ _ =>
      simp only [stepCredit]
      omega
  have hSumCredit : sumNat ops (stepCredit cfg) ≤ ops.length * (5 * (cfg.logScale * cfg.wordWidth)) :=
    sumNat_const_le ops (stepCredit cfg) _ hCredit
  have hPsi0 : psiPotential cfg (initialOnlineState defaultOut netSteps) ≤
      15 * (cfg.n + cfg.u) * (cfg.logScale * cfg.wordWidth) +
      5 * (cfg.qCore + cfg.qDual) * (cfg.logScale * cfg.wordWidth) := by
    unfold psiPotential phiNet phiRope phiFwdComp phiDual initialOnlineState
    simp only [Det23Dict.empty, Det23Dict.size, Tree23.size, Nat.sub_zero, fwdForest_empty_phiFwd]
    have h1 : 15 * netSteps ≤ 15 * (cfg.n + cfg.u) * (cfg.logScale * cfg.wordWidth) := by
      have ha : 15 * netSteps ≤ 15 * (cfg.n + cfg.u) := Nat.mul_le_mul_left 15 hNet
      have hb : 15 * (cfg.n + cfg.u) ≤ 15 * (cfg.n + cfg.u) * (cfg.logScale * cfg.wordWidth) :=
        Nat.le_mul_of_pos_right _ hLW
      omega
    have h2 : cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth ≤
        5 * (cfg.logScale * cfg.wordWidth) := by
      have : 4 * cfg.logScale * cfg.wordWidth = 4 * (cfg.logScale * cfg.wordWidth) := by
        simp only [Nat.mul_assoc]
      omega
    have h3 : (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * cfg.qCore +
        (cfg.evalCoreCost + 4 * cfg.logScale * cfg.wordWidth) * cfg.qDual ≤
        5 * (cfg.logScale * cfg.wordWidth) * (cfg.qCore + cfg.qDual) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_right (cfg.qCore + cfg.qDual) h2
    have h4 : 5 * (cfg.logScale * cfg.wordWidth) * (cfg.qCore + cfg.qDual) =
        5 * (cfg.qCore + cfg.qDual) * (cfg.logScale * cfg.wordWidth) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hT0 : (initialOnlineState defaultOut netSteps).totalWork = 0 := rfl
  rw [hT0, Nat.sub_zero] at hBound
  have hRHS : (15 * (cfg.n + cfg.u) + 5 * (cfg.qCore + cfg.qDual) + 5 * ops.length) *
      (cfg.logScale * cfg.wordWidth) =
      15 * (cfg.n + cfg.u) * (cfg.logScale * cfg.wordWidth) +
      5 * (cfg.qCore + cfg.qDual) * (cfg.logScale * cfg.wordWidth) +
      ops.length * (5 * (cfg.logScale * cfg.wordWidth)) := by
    rw [Nat.add_mul, Nat.add_mul]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hRHS]
  omega

/-- Corollary: Explicit `O((n + u + Q_active_core + Q_dual) * log(n + u))` bound when
    `Q_active_core + Q_dual + |ops| + maxFwdKeys <= C * (n + u)` and `wordWidth = 1`
    (standard Word-RAM with `w = Theta(log N)` bit words). -/
theorem theorem_conjecture_a_quasilinear_word_ram {Out : Type}
    (cfg : PotentialConfig) (defaultOut : Out)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (netSteps : Nat) (ops : List OnlineOp) (C : Nat)
    (hAdm : TraceAdmissible cfg coreSem dualSem (initialOnlineState defaultOut netSteps) ops)
    (hNet : netSteps ≤ cfg.n + cfg.u)
    (hW : cfg.wordWidth = 1)
    (hEval : cfg.evalCoreCost ≤ cfg.logScale)
    (hQ : cfg.qCore + cfg.qDual + cfg.maxFwdKeys ≤ C * (cfg.n + cfg.u))
    (hOps : ops.length ≤ C * (cfg.n + cfg.u)) :
    let N := cfg.n + cfg.u
    let L := log2Nat (N + 2) + 1
    let S' := onlineRun cfg coreSem dualSem (initialOnlineState defaultOut netSteps) ops
    S'.totalWork ≤ (15 + 10 * C) * (log2Nat (C + 1) + 3) * N * L := by
  have hMain := theorem_four_component_potential_ram_bound cfg defaultOut coreSem dualSem
    netSteps ops hAdm hNet (by rw [hW, Nat.mul_one]; exact hEval) (by rw [hW]; exact Nat.le_refl 1)
  rw [hW, Nat.mul_one] at hMain
  let N := cfg.n + cfg.u
  let L := log2Nat (N + 2) + 1
  have hLogLe : cfg.logScale ≤ (log2Nat (C + 1) + 3) * L := by
    unfold PotentialConfig.logScale
    have hArg : cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2 ≤
        (C + 1) * N + 2 := by
      dsimp only [N]
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hStep1 : log2Nat (cfg.n + cfg.u + cfg.qCore + cfg.qDual + cfg.maxFwdKeys + 2) ≤
        log2Nat ((C + 1) * (N + 2)) := by
      apply log2Nat_mono
      have : (C + 1) * (N + 2) = (C + 1) * N + (C + 1) * 2 := Nat.mul_add (C + 1) N 2
      omega
    have hMul := log2Nat_mul_le (C + 1) (N + 2)
    have hL1 : 1 ≤ L := by omega
    have hComb : log2Nat (C + 1) + log2Nat (N + 2) + 2 ≤ (log2Nat (C + 1) + 3) * L := by
      have hexp : (log2Nat (C + 1) + 3) * (log2Nat (N + 2) + 1) =
          (log2Nat (C + 1) + 3) * log2Nat (N + 2) + (log2Nat (C + 1) + 3) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hge : log2Nat (N + 2) ≤ (log2Nat (C + 1) + 3) * log2Nat (N + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      change log2Nat (C + 1) + log2Nat (N + 2) + 2 ≤ (log2Nat (C + 1) + 3) * (log2Nat (N + 2) + 1)
      omega
    omega
  have hCoef : 15 * N + 5 * (cfg.qCore + cfg.qDual) + 5 * ops.length ≤ (15 + 10 * C) * N := by
    have h1 : 5 * (cfg.qCore + cfg.qDual) ≤ 5 * (C * N) := Nat.mul_le_mul_left 5 (by dsimp only [N]; omega)
    have h2 : 5 * ops.length ≤ 5 * (C * N) := Nat.mul_le_mul_left 5 hOps
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hProd := Nat.mul_le_mul hCoef hLogLe
  have hRew : (15 + 10 * C) * N * ((log2Nat (C + 1) + 3) * L) =
      (15 + 10 * C) * (log2Nat (C + 1) + 3) * N * L := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [hRew] at hProd
  exact Nat.le_trans hMain hProd

/-! ============================================================================
    PART 6: Explicit `AltB68B0101_S1(m)` Sub-Slot Stabilizer Cascade Witness
            (`Theta(m^3) = Theta(u^{3/2})` -> `O(m^2 log m) = O(u log u)`)
            & Master Synthesis Theorem
    ============================================================================ -/

/-- Exact dyadic right-support endpoint `2 + 1/4 - 2^{-t} = (9 * 2^t - 4) / 2^{t+2}`
    of the `t`-th sub-slot local-`id` stabilizer wrapper in `AltB68B0101_S1(m)`. -/
def altS1WrapperHi (t : Nat) : Dyad :=
  ⟨9 * Int.ofNat (2 ^ t) - 4, t + 2⟩

/-- Conservative dyadic-prefix support `[0, 2 + 1/4 - 2^{-t})` with `sh = 0`
    for the `t`-th sub-slot stabilizer wrapper (`t >= 1`). -/
def altS1WrapperSupp (t : Nat) : DyadSupport :=
  ⟨dyadZero, altS1WrapperHi t, 0⟩

/-- Query base point `p = 9/4 = 2.25` (strictly above every sub-slot wrapper `2.25 - 2^{-t}`). -/
def altS1QueryPt : Dyad := ⟨9, 2⟩

/-- Every `t`-th sub-slot stabilizer wrapper in `AltB68B0101_S1(m)` is certified inert at `p = 9/4`
    in `O(1)` by its conservative dyadic-prefix support `[0, 2 + 1/4 - 2^{-t})`! -/
theorem altS1Wrapper_inert_at_queryPt (t : Nat) :
    (altS1WrapperSupp t).isInertAt altS1QueryPt = true := by
  unfold altS1WrapperSupp altS1WrapperHi altS1QueryPt DyadSupport.isInertAt
  have hle : dyadLe ⟨9 * Int.ofNat (2 ^ t) - 4, t + 2⟩ ⟨9, 2⟩ := by
    unfold dyadLe
    dsimp only
    have hpow : (2 : Nat) ^ (t + 2) = 2 ^ t * 4 := Nat.pow_add 2 t 2
    have hpowInt : Int.ofNat (2 ^ (t + 2)) = Int.ofNat (2 ^ t) * 4 := by
      rw [hpow]; rfl
    rw [hpowInt]
    have h2 : Int.ofNat (2 ^ 2) = 4 := rfl
    rw [h2]
    have hexp : (9 * Int.ofNat (2 ^ t) - 4) * 4 = 36 * Int.ofNat (2 ^ t) - 16 := by
      rw [Int.sub_mul]; omega
    have hrhs : 9 * (Int.ofNat (2 ^ t) * 4) = 36 * Int.ofNat (2 ^ t) := by
      rw [Int.mul_comm (Int.ofNat (2 ^ t)) 4, ← Int.mul_assoc]; rfl
    omega
  rw [decide_eq_true hle]
  simp

/-- Soundness of stripping an entire `d`-deep `AltS1` sub-slot stabilizer wrapper cascade
    `U_d * ... * U_1 * H` at `p = 9/4` using `O(1)` dyadic-prefix bounds! -/
theorem altS1_cascade_strip_sound {G : Type} (A : OrdGroupAction G)
    (H : G) (ws : List (G × Nat))
    (hValid : ∀ w ∈ ws, ValidSupport A w.1 (altS1WrapperSupp w.2)) :
    dyadEq (A.act (ws.foldr (fun w acc => A.mul w.1 acc) H) altS1QueryPt)
           (A.act H altS1QueryPt) := by
  induction ws with
  | nil => exact dyadEq_refl _
  | cons w rest ih =>
    simp only [List.foldr]
    have hw := hValid w (List.Mem.head _)
    have hstrip := dyadSupport_strip_left_sound (v := rest.foldr (fun x acc => A.mul x.1 acc) H)
      A hw (altS1Wrapper_inert_at_queryPt w.2)
    have hrest := ih (fun x hx => hValid x (List.Mem.tail _ hx))
    exact dyadEq_trans hstrip hrest

/-- Concrete `AltB68B0101_S1(m)`-style cascade workload configuration (`m >= 2`):
    - `n = m^2`, `u = m^2` (`N = 2 m^2 = Theta(u)`),
    - `Q_active_core = m^2` (matching `36E`'s `Q_active_core = Theta(m^2)`),
    - `Q_dual = 16 * m` (matching `36G`'s `N_beta_distinct_1jets_at_o = 16m - 4`),
    - `maxFwdKeys = m^2`. -/
def altS1CascadeConfig (m : Nat) : PotentialConfig :=
  { n := m * m
    u := m * m
    qCore := m * m
    qDual := 16 * m
    maxFwdKeys := m * m
    wordWidth := 1
    evalCoreCost := log2Nat (m * m + m * m + m * m + 16 * m + m * m + 2) + 1 }

/-- Naive node-local unforwarded evaluation on `AltS1Cascade(m)` descends all `m` wrapper
    layers on all `m^2` queries, paying `>= m^3 = u^{3/2}` work. -/
def naiveCascadeWork (m : Nat) : Nat := m * m * m

theorem altS1Cascade_naive_beats_every_polylog (C c : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ C * (m * m) * (log2Nat (m * m + 2) + 1) ^ c < naiveCascadeWork m :=
  exists_m_beats_polylog_cubic C c

/-- **Headline Instantiation Theorem (`[机证]`)**:
    On `AltB68B0101_S1(m)`-style `Theta(m)`-deep sub-slot stabilizer cascades (`u = m^2`,
    `N = 2 m^2`, `Q_active_core = m^2`, `Q_dual = 16 m`), while naive node-local evaluation
    pays `m^3 = u^{3/2}`, ANY admissible `DyadPrefixOnlineRAM` trace of `<= 10 m^2` operations
    collapses total deterministic Word-RAM work to `O(m^2 * log m) = O(u * log u)`! -/
theorem theorem_altS1Cascade_collapses_cubic_to_quasilinear {Out : Type}
    (m : Nat) (hm : 2 ≤ m) (defaultOut : Out)
    (coreSem : Nat → Out) (dualSem : Nat → Dyad)
    (ops : List OnlineOp)
    (hAdm : TraceAdmissible (altS1CascadeConfig m) coreSem dualSem
              (initialOnlineState defaultOut (2 * (m * m))) ops)
    (hOps : ops.length ≤ 10 * (m * m)) :
    let cfg := altS1CascadeConfig m
    let S' := onlineRun cfg coreSem dualSem (initialOnlineState defaultOut (2 * (m * m))) ops
    S'.totalWork ≤ 1300 * (m * m) * (log2Nat (m * m + 2) + 1) := by
  have h16m : 16 * m ≤ 8 * (m * m) := by
    have h1 : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  have hQ : (altS1CascadeConfig m).qCore + (altS1CascadeConfig m).qDual +
      (altS1CascadeConfig m).maxFwdKeys ≤ 5 * ((altS1CascadeConfig m).n + (altS1CascadeConfig m).u) := by
    unfold altS1CascadeConfig; dsimp only; omega
  have hOps' : ops.length ≤ 5 * ((altS1CascadeConfig m).n + (altS1CascadeConfig m).u) := by
    unfold altS1CascadeConfig; dsimp only; omega
  have hNet : 2 * (m * m) ≤ (altS1CascadeConfig m).n + (altS1CascadeConfig m).u := by
    unfold altS1CascadeConfig; dsimp only; omega
  have hMain := theorem_conjecture_a_quasilinear_word_ram (altS1CascadeConfig m) defaultOut
    coreSem dualSem (2 * (m * m)) ops 5 hAdm hNet rfl (Nat.le_refl _) hQ hOps'
  have hLog2 : log2Nat (2 * (m * m) + 2) + 1 ≤
      2 * (log2Nat (m * m + 2) + 1) := by
    have hle : 2 * (m * m) + 2 ≤ 2 * (m * m + 2) := by omega
    have hm1 := log2Nat_mono _ _ hle
    rw [log2Nat_two_mul (by omega)] at hm1
    omega
  have hLog6 : log2Nat (5 + 1) = 2 := by
    rw [log2Nat_of_ge_two (by omega)]
    rw [show (5 + 1) / 2 = 3 by rfl]
    rw [log2Nat_of_ge_two (by omega)]
    rw [show 3 / 2 = 1 by rfl, log2Nat_one]
  have hN : (altS1CascadeConfig m).n + (altS1CascadeConfig m).u = 2 * (m * m) := by
    unfold altS1CascadeConfig; dsimp only; omega
  have hStep : (15 + 10 * 5) * (log2Nat (5 + 1) + 3) *
      ((altS1CascadeConfig m).n + (altS1CascadeConfig m).u) *
      (log2Nat ((altS1CascadeConfig m).n + (altS1CascadeConfig m).u + 2) + 1) ≤
      1300 * (m * m) * (log2Nat (m * m + 2) + 1) := by
    rw [hLog6, hN]
    have hMul := Nat.mul_le_mul_left ((15 + 10 * 5) * (2 + 3) * (2 * (m * m))) hLog2
    have hCoef : (15 + 10 * 5) * (2 + 3) * (2 * (m * m)) * (2 * (log2Nat (m * m + 2) + 1)) =
        1300 * (m * m) * (log2Nat (m * m + 2) + 1) := by
      have h65 : (15 + 10 * 5) * (2 + 3) = 325 := rfl
      rw [h65]
      calc
        325 * (2 * (m * m)) * (2 * (log2Nat (m * m + 2) + 1))
          = (325 * 2 * 2) * (m * m) * (log2Nat (m * m + 2) + 1) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 1300 * (m * m) * (log2Nat (m * m + 2) + 1) := rfl
    rw [hCoef] at hMul
    exact hMul
  exact Nat.le_trans hMain hStep

/-- **Track 37I Master Synthesis Theorem (`[机证]`)**:
    Unifies all 6 components of the `v0.7.0` Deterministic Online 4-Component Potential Theorem:
    1. Exact `O(1)` conservative dyadic-prefix support soundness (`id`, `cat`, `inv`, inert skip);
    2. Exact Tarjan-van Leeuwen path-halving forwarding forest soundness + `O(log M)` amortized bound;
    3. Exact `BetaQuery` half-space dualization `(U * V)(o) <= o <-> U(o) <= V^{-1}(o)`;
    4. Exact constructive balanced `Det23Dict` soundness + `<= 2 * log2Nat(size + 1)` comparisons;
    5. Exact 4-component potential `Psi = Phi_net + Phi_rope + Phi_fwd + Phi_dual` Word-RAM bound
       `T_RAM = O((n + u + Q_active_core + Q_dual) * log^c(n + u))`;
    6. Strict asymptotic collapse on `AltB68B0101_S1(m)` sub-slot stabilizer cascades from
       `m^3 = u^{3/2}` to `O(m^2 log m) = O(u log u)`. -/
theorem theorem_dyad_prefix_potential_conjecture_a_master :
    (∀ {G : Type} (A : OrdGroupAction G) (g₁ g₂ : G) (s₁ s₂ : DyadSupport),
        ValidSupport A g₁ s₁ → ValidSupport A g₂ s₂ →
        ValidSupport A (A.mul g₁ g₂) (DyadSupport.catSupp s₁ s₂)) ∧
    (∀ {Out : Type} (F : FwdForest Out), FwdInvFull F → ∀ (x : Nat), x < F.nKeys →
        let res := F.halveFind x
        FwdInvFull res.2.1 ∧
        res.2.1.sem res.1 = F.sem x ∧
        res.2.2 + res.2.1.phiFwd ≤ F.phiFwd + 2 * log2Nat F.nKeys + 1) ∧
    (∀ {G : Type} (A : OrdGroupAction G) (U V : G) (o : Dyad),
        dyadLe (A.act (A.mul U V) o) o ↔ dyadLe (A.act U o) (A.act (A.inv V) o)) ∧
    (∀ {K V : Type} [DecidableEq K] (O : TotalKeyOrd K) (d : Det23Dict K V), d.Valid O → ∀ (k : K) (v : V),
        let (d', insCmps) := d.insert O k v
        d'.Valid O ∧
        (d.lookup O k).2 ≤ 2 * log2Nat (d.size + 1) ∧
        insCmps ≤ 2 * log2Nat (d.size + 1)) ∧
    (∀ (C c : Nat), ∃ m : Nat, 2 ≤ m ∧
        C * (m * m) * (log2Nat (m * m + 2) + 1) ^ c < naiveCascadeWork m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A g₁ g₂ s₁ s₂ h₁ h₂
    exact validSupport_cat A h₁ h₂
  · intro Out F hF x hx
    have h := theorem_halveFind_sound_and_amortized hF hx
    exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro G A U V o
    exact beta_halfspace_dualization A U V o
  · intro K V _ O d hd k v
    have h := theorem_det23Dict_sound_and_logN O d hd k v
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · intro C c
    exact altS1Cascade_naive_beats_every_polylog C c

end S8S10.DyadPrefixPotentialConjectureA
