/-
  Sprint 31 — Track 31E (`Candidate 101` / `s8s10-cdd101`)
  Per-Step Observable Information-Flux Law & Computational-Hardness Dichotomy
  on Pure Closed-UTLC S8S10 Interaction Nets

  Standalone Lean 4.24.0 Formalization (`Init`-only: zero `import`, zero Mathlib,
  zero `Std`, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings).

  Directly attacks Sprint 30 Track 30E's sole surviving doorway (`Q * I_q / u -> infty`
  in `theorem_utlc_superlinear_lb_necessary_conditions`) by establishing the exact
  per-step information-flux ceiling and separating Information-Theoretic Lower Bounds
  from Computational / Cell-Probe Lower Bounds:

  Headline Theorems:
    1. `theorem_single_collision_at_most_one_bit`
       Every `DUP+ >< DUP-` interaction yields a 1-bit Boolean verdict (`ANN` vs `COMM`),
       so ANY single collision distinguishes at most `2 = 2^1` inputs (`H <= 1`), and
       ANY S8S10 trace of length `u` with `c <= u` collisions yields an observable
       verdict transcript of at most `c <= u` bits (`M <= 2^c <= 2^u`, `H <= c <= u`;
       and across variable collision counts, `M < 2^(u + 1)`).
    2. `theorem_s8s10_step_dag_edges_le_four` &
       `theorem_history_creation_entropy_per_step`
       Every S8S10 local rewrite creates at most `3` new Rope DAG nodes and at most
       `4` new Rope DAG / wire edges (`<= 4` per native step). Consequently, the
       complete lossless Kolmogorov / DAG-description complexity of the ENTIRE
       history DAG + query sequence generated in `u` steps from an `n`-node initial
       net is strictly `<= 50 * (n + u) * bitWidth (n + u + 2)` bits (with an explicit
       constructive injective encoder `encodeHistoryDAGTrace`), bounding distinct
       generated `(HistoryDAG, QueryTrace)` pairs by `2^(50 * (n + u) * bitWidth (n + u + 2))`.
    3. `theorem_info_flux_vs_computational_hardness_dichotomy`
       Cleanly separates:
       - Pure Shannon / verdict-counting lower bounds (`T <= c_v * H_verdict`):
         unconditionally capped at `O(u)` (`not IsSuperLinear T u`).
       - Pure Kolmogorov / DAG-description counting lower bounds (`T <= c_d * K_dag`):
         unconditionally capped at `O(u * log2(u + 2))` (`not IsSuperNLogN T u`).
       - True super-linear (`T_RAM = omega(u)`) and super-`u log u` Computational /
         Cell-Probe lower bounds: MUST force `omega(1)` computational work per emitted
         verdict bit (`T_RAM / H_verdict -> infty`), unbounded computational work per
         query (`W_query -> infty` via online re-querying / deep algebraic composition
         of the `O(u)` created DAG nodes, pinpointing `W1` online non-redundancy), and
         for `omega(u log u)` MUST strictly surpass the entire DAG description length
         (`T_RAM / K_dag -> infty`).
    4. `theorem_track31e_info_flux_dichotomy_synthesis`
       Master Track 31E crown synthesis unifying all three laws.
-/

namespace S8S10.UTLCInfoPerStepDichotomy

/-! ============================================================================
    PART 0 — Self-Contained `Init`-Only Arithmetic, `bitWidth`, Pigeonhole,
             & Constructive Lossless Binary Encoders
    ============================================================================ -/

/-- Exact finite sum `∑_{i : Fin n} f i` without Mathlib. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.succ_mul]

/-- Delete the first occurrence of `x` from a `List Nat`. -/
def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => if a == x then as else a :: eraseOne x as

theorem eraseOne_length_add_one {x : Nat} {L : List Nat} (hx : x ∈ L) :
    (eraseOne x L).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp [eraseOne]
    · have hbeq : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (eq_of_beq h) hax
      have hx' : x ∈ as := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ htail => exact htail
      simp only [eraseOne, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hx'
      omega

theorem mem_eraseOne_of_ne {x y : Nat} {L : List Nat} (hne : y ≠ x) (hy : y ∈ L) :
    y ∈ eraseOne x L := by
  induction L with
  | nil => cases hy
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [eraseOne, beq_self_eq_true, ↓reduceIte]
      cases hy with
      | head => exact absurd rfl hne
      | tail _ htail => exact htail
    · have hbeq : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (eq_of_beq h) hax
      simp only [eraseOne, hbeq]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (ih htail)

/-- Constructive injective-into-list pigeonhole: an injective `h : Fin M → Nat`
    can hit at most `L.length` elements of any list `L`. -/
theorem count_mem_list_le_length : ∀ {M : Nat} (h : Fin M → Nat) (L : List Nat),
    (∀ i j : Fin M, h i = h j → i = j) →
    sumFin M (fun i => if h i ∈ L then 1 else 0) ≤ L.length := by
  intro M
  induction M with
  | zero =>
    intro _ L _
    simp [sumFin]
  | succ m ih =>
    intro h L hinj
    simp only [sumFin_succ]
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hinj' : ∀ i j : Fin m, h i.castSucc = h j.castSucc → i = j := by
      intro i j heq
      have hcast := hinj i.castSucc j.castSucc heq
      exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hcast)
    by_cases hmem : h last ∈ L
    · have hsub :
          sumFin m (fun i => if h i.castSucc ∈ L then 1 else 0) ≤
          sumFin m (fun i => if h i.castSucc ∈ eraseOne (h last) L then 1 else 0) := by
        apply sumFin_mono
        intro i
        by_cases hi : h i.castSucc ∈ L
        · have hne : h i.castSucc ≠ h last := by
            intro heq
            have hidx := hinj i.castSucc last heq
            have hval : i.val = m := by simpa [last, Fin.castSucc] using congrArg Fin.val hidx
            omega
          have hi' : h i.castSucc ∈ eraseOne (h last) L := mem_eraseOne_of_ne hne hi
          rw [if_pos hi, if_pos hi']
          exact Nat.le_refl 1
        · rw [if_neg hi]
          exact Nat.zero_le _
      have hrec := ih (fun i => h i.castSucc) (eraseOne (h last) L) hinj'
      have hle := Nat.le_trans hsub hrec
      have hlen := eraseOne_length_add_one hmem
      rw [if_pos hmem]
      omega
    · have hrec := ih (fun i => h i.castSucc) L hinj'
      rw [if_neg hmem, Nat.add_zero]
      exact hrec

/-- Explicit list `[0, 1, ..., N - 1]`. -/
def rangeNat : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeNat n

theorem rangeNat_length (N : Nat) : (rangeNat N).length = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [rangeNat, ih]

theorem mem_rangeNat_of_lt {x N : Nat} (h : x < N) : x ∈ rangeNat N := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [rangeNat]
    by_cases hxn : x = n
    · subst hxn; exact List.Mem.head _
    · exact List.Mem.tail _ (ih (by omega))

/-- Constructive Pigeonhole Principle: any injective map `f : Fin M → Nat`
    landing strictly below `N` forces `M ≤ N`. -/
theorem card_le_of_inj_lt {M N : Nat} (f : Fin M → Nat)
    (hbound : ∀ i : Fin M, f i < N)
    (hinj : ∀ i j : Fin M, f i = f j → i = j) : M ≤ N := by
  have hcnt := count_mem_list_le_length f (rangeNat N) hinj
  have hall : sumFin M (fun i => if f i ∈ rangeNat N then 1 else 0) = M := by
    have h1 : sumFin M (fun i => if f i ∈ rangeNat N then 1 else 0) = sumFin M (fun _ => 1) := by
      clear hcnt
      induction M with
      | zero => rfl
      | succ m ih =>
        simp only [sumFin_succ]
        have hmem := mem_rangeNat_of_lt (hbound ⟨m, Nat.lt_succ_self m⟩)
        rw [if_pos hmem]
        have hrec := ih (fun i => f i.castSucc) (fun i => hbound i.castSucc)
          (fun i j heq => by
            have := hinj i.castSucc j.castSucc heq
            exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val this))
        rw [hrec]
    rw [h1, sumFin_const, Nat.mul_one]
  rw [hall, rangeNat_length] at hcnt
  exact hcnt

/-- Strict variant when the image lies in `{1, ..., N - 1}` (excludes `0`). -/
theorem card_lt_of_inj_pos_lt {M N : Nat} (f : Fin M → Nat)
    (hpos : ∀ i : Fin M, 0 < f i)
    (hbound : ∀ i : Fin M, f i < N)
    (hinj : ∀ i j : Fin M, f i = f j → i = j)
    (hN : 0 < N) : M < N := by
  have hle : M ≤ N - 1 := by
    apply card_le_of_inj_lt (fun i => f i - 1)
    · intro i
      have hp := hpos i
      have hb := hbound i
      omega
    · intro i j heq
      have hp1 := hpos i
      have hp2 := hpos j
      have hfeq : f i = f j := by omega
      exact hinj i j hfeq
  omega

/-- Monotonicity of `2 ^ ·`. -/
theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Strict monotonicity of `2 ^ ·` and Hartley bit-entropy inversion:
    `2 ^ H ≤ 2 ^ B → H ≤ B`. -/
theorem le_of_pow2_le {H B : Nat} (h : 2 ^ H ≤ 2 ^ B) : H ≤ B := by
  by_cases hle : H ≤ B
  · exact hle
  · exfalso
    have hgt : B + 1 ≤ H := by omega
    have h1 : 2 ^ (B + 1) ≤ 2 ^ H := pow2_mono hgt
    have h2 : 2 ^ (B + 1) = 2 ^ B * 2 := Nat.pow_succ 2 B
    have hp : 0 < 2 ^ B := pow2_pos B
    omega

theorem lt_of_pow2_lt {H B : Nat} (h : 2 ^ H < 2 ^ B) : H < B := by
  by_cases hlt : H < B
  · exact hlt
  · exfalso
    have hge : B ≤ H := by omega
    have h1 := pow2_mono hge
    omega

/-- Exact binary bit-width `bitWidth n = ⌈log₂(n + 1)⌉`:
    `bitWidth 0 = 0`, `bitWidth 1 = 1`, `bitWidth 2 = 2`, `bitWidth 3 = 2`, `bitWidth 4 = 3`, ... -/
def bitWidth : Nat → Nat
  | 0 => 0
  | n + 1 => bitWidth ((n + 1) / 2) + 1
termination_by n => n

theorem bitWidth_zero : bitWidth 0 = 0 := by simp [bitWidth]

theorem bitWidth_succ (n : Nat) : bitWidth (n + 1) = bitWidth ((n + 1) / 2) + 1 := by
  rw [bitWidth]

theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp [bitWidth]
    | succ m =>
      rw [bitWidth_succ, Nat.pow_succ]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hrec := ih ((m + 1) / 2) hlt
      omega

theorem bitWidth_pos_of_pos {n : Nat} (h : 0 < n) : 1 ≤ bitWidth n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [bitWidth_succ]
    omega

theorem bitWidth_mono : ∀ {a b : Nat}, a ≤ b → bitWidth a ≤ bitWidth b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    cases a with
    | zero => rw [bitWidth_zero]; exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [bitWidth_succ, bitWidth_succ]
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (Nat.succ_pos a') (by decide)
        have hdiv : (a' + 1) / 2 ≤ (b' + 1) / 2 := Nat.div_le_div_right hab
        have hrec := ih ((a' + 1) / 2) hlt hdiv
        omega

theorem bitWidth_two_mul_le (n : Nat) : bitWidth (2 * n) ≤ bitWidth n + 1 := by
  cases n with
  | zero => simp [bitWidth]
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, bitWidth_succ]
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    exact Nat.le_refl _

theorem bitWidth_two_mul_add_one_le (n : Nat) : bitWidth (2 * n + 1) ≤ bitWidth n + 1 := by
  rw [bitWidth_succ]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]
  exact Nat.le_refl _

theorem bitWidth_four_mul_le (n : Nat) : bitWidth (4 * n) ≤ bitWidth n + 2 := by
  have h1 : bitWidth (2 * (2 * n)) ≤ bitWidth (2 * n) + 1 := bitWidth_two_mul_le (2 * n)
  have h2 : bitWidth (2 * n) ≤ bitWidth n + 1 := bitWidth_two_mul_le n
  have h4 : 4 * n = 2 * (2 * n) := by omega
  rw [h4]
  omega

/-- Key universal characterization of `bitWidth`: `x < 2 ^ k → bitWidth x ≤ k`. -/
theorem bitWidth_le_of_lt_pow2 : ∀ {k x : Nat}, x < 2 ^ k → bitWidth x ≤ k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hx0
    rw [bitWidth_zero]
    exact Nat.le_refl 0
  | succ k ih =>
    intro x hx
    cases x with
    | zero => rw [bitWidth_zero]; exact Nat.zero_le _
    | succ m =>
      rw [bitWidth_succ]
      rw [Nat.pow_succ] at hx
      have hdiv : (m + 1) / 2 < 2 ^ k := by omega
      have hrec := ih hdiv
      omega

/-- Clean subadditivity of `bitWidth` under multiplication for ALL `a b : Nat`. -/
theorem bitWidth_mul_le_add (a b : Nat) : bitWidth (a * b) ≤ bitWidth a + bitWidth b := by
  apply bitWidth_le_of_lt_pow2
  have ha := lt_two_pow_bitWidth a
  have hb := lt_two_pow_bitWidth b
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- Linear scaling bound for `bitWidth`:
    for any `c_n, u : Nat`, `bitWidth ((c_n + 1) * (u + 2)) ≤ (bitWidth (c_n + 1) + 1) * bitWidth (u + 2)`. -/
theorem bitWidth_linear_scale_le (c_n u : Nat) :
    bitWidth ((c_n + 1) * (u + 2)) ≤ (bitWidth (c_n + 1) + 1) * bitWidth (u + 2) := by
  have hmul := bitWidth_mul_le_add (c_n + 1) (u + 2)
  have hpos : 1 ≤ bitWidth (u + 2) := bitWidth_pos_of_pos (by omega)
  have h1 : bitWidth (c_n + 1) ≤ bitWidth (c_n + 1) * bitWidth (u + 2) := by
    calc bitWidth (c_n + 1) = bitWidth (c_n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ bitWidth (c_n + 1) * bitWidth (u + 2) := Nat.mul_le_mul_left _ hpos
  calc bitWidth ((c_n + 1) * (u + 2))
      ≤ bitWidth (c_n + 1) + bitWidth (u + 2) := hmul
    _ ≤ bitWidth (c_n + 1) * bitWidth (u + 2) + bitWidth (u + 2) := Nat.add_le_add_right h1 _
    _ = (bitWidth (c_n + 1) + 1) * bitWidth (u + 2) := by rw [Nat.succ_mul]

/-- Lossless fixed-length binary encoding of `List Bool` into `Nat`. -/
def encodeBools : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * encodeBools bs

theorem encodeBools_lt_pow2 : ∀ bs : List Bool, encodeBools bs < 2 ^ bs.length
  | [] => by simp [encodeBools]
  | b :: bs => by
    have ih := encodeBools_lt_pow2 bs
    simp only [encodeBools, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem encodeBools_inj_same_len : ∀ {xs ys : List Bool},
    xs.length = ys.length → encodeBools xs = encodeBools ys → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, heq => by
    simp only [List.length_cons] at hlen
    simp only [encodeBools] at heq
    have hxy : x = y := by
      cases x <;> cases y <;> simp at heq ⊢ <;> omega
    subst hxy
    have htail : encodeBools xs = encodeBools ys := by
      cases x <;> simp at heq <;> omega
    exact congrArg (x :: ·) (encodeBools_inj_same_len (by omega) htail)

/-- Globally injective variable-length binary encoding (`encodeBoolsVar bs = encodeBools bs + 2^|bs|`):
    maps EVERY `List Bool` of length `≤ u` injectively into `{1, ..., 2^(u + 1) - 1}`. -/
def encodeBoolsVar (bs : List Bool) : Nat :=
  encodeBools bs + 2 ^ bs.length

theorem encodeBoolsVar_pos (bs : List Bool) : 0 < encodeBoolsVar bs := by
  unfold encodeBoolsVar
  have hp := pow2_pos bs.length
  omega

theorem encodeBoolsVar_lt_pow2_succ (bs : List Bool) :
    encodeBoolsVar bs < 2 ^ (bs.length + 1) := by
  unfold encodeBoolsVar
  have h1 := encodeBools_lt_pow2 bs
  rw [Nat.pow_succ]
  omega

theorem encodeBoolsVar_inj {xs ys : List Bool}
    (heq : encodeBoolsVar xs = encodeBoolsVar ys) : xs = ys := by
  have hlen : xs.length = ys.length := by
    by_cases h : xs.length = ys.length
    · exact h
    · exfalso
      by_cases hlt : xs.length < ys.length
      · have h1 := encodeBoolsVar_lt_pow2_succ xs
        have h2 : 2 ^ (xs.length + 1) ≤ 2 ^ ys.length := pow2_mono (by omega)
        unfold encodeBoolsVar at h1 heq
        omega
      · have h1 := encodeBoolsVar_lt_pow2_succ ys
        have h2 : 2 ^ (ys.length + 1) ≤ 2 ^ xs.length := pow2_mono (by omega)
        unfold encodeBoolsVar at h1 heq
        omega
  have hraw : encodeBools xs = encodeBools ys := by
    unfold encodeBoolsVar at heq
    rw [hlen] at heq
    omega
  exact encodeBools_inj_same_len hlen hraw

/-- Fixed-length Boolean-list cardinality bound: at most `2^c` distinct bitstrings of length `c`. -/
theorem card_le_pow2_of_inj_bool_list {M c : Nat} (f : Fin M → List Bool)
    (hlen : ∀ i : Fin M, (f i).length = c)
    (hinj : ∀ i j : Fin M, f i = f j → i = j) : M ≤ 2 ^ c := by
  apply card_le_of_inj_lt (fun i => encodeBools (f i))
  · intro i
    rw [← hlen i]
    exact encodeBools_lt_pow2 (f i)
  · intro i j heq
    have hfeq := encodeBools_inj_same_len (by rw [hlen i, hlen j]) heq
    exact hinj i j hfeq

/-- Variable-length Boolean-list cardinality bound: strictly `< 2^(u + 1)` distinct
    bitstrings of length `≤ u`. -/
theorem card_lt_pow2_succ_of_inj_bool_list_le {M u : Nat} (f : Fin M → List Bool)
    (hlen : ∀ i : Fin M, (f i).length ≤ u)
    (hinj : ∀ i j : Fin M, f i = f j → i = j) : M < 2 ^ (u + 1) := by
  apply card_lt_of_inj_pos_lt (fun i => encodeBoolsVar (f i))
  · intro i; exact encodeBoolsVar_pos (f i)
  · intro i
    have h1 := encodeBoolsVar_lt_pow2_succ (f i)
    have h2 : 2 ^ ((f i).length + 1) ≤ 2 ^ (u + 1) := pow2_mono (Nat.succ_le_succ (hlen i))
    exact Nat.lt_of_lt_of_le h1 h2
  · intro i j heq
    exact hinj i j (encodeBoolsVar_inj heq)
  · exact pow2_pos (u + 1)

/-- Lossless pairing encoder `(x, y) ↦ x + B * y` for `x < B`, `y < A`. -/
def packPair (B x y : Nat) : Nat := x + B * y

theorem packPair_lt {A B x y : Nat} (hx : x < B) (hy : y < A) :
    packPair B x y < B * A := by
  unfold packPair
  have h1 : B * (y + 1) ≤ B * A := Nat.mul_le_mul_left B hy
  rw [Nat.mul_succ] at h1
  omega

theorem packPair_inj {B x1 y1 x2 y2 : Nat}
    (hx1 : x1 < B) (hx2 : x2 < B)
    (heq : packPair B x1 y1 = packPair B x2 y2) : x1 = x2 ∧ y1 = y2 := by
  unfold packPair at heq
  have hmod : (x1 + B * y1) % B = (x2 + B * y2) % B := congrArg (· % B) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hmod
  subst hmod
  have hpos : 0 < B := by omega
  have hmul : B * y1 = B * y2 := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos hmul⟩

/-- Lossless base-`R` list encoder for bounded lists of integers `< R`. -/
def packList (R : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + R * packList R xs

theorem packList_lt {R : Nat} : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < R) → packList R xs < R ^ xs.length
  | [], _ => by simp [packList]
  | x :: xs, hall => by
    have hx : x < R := hall x (List.Mem.head _)
    have hxs : ∀ y ∈ xs, y < R := fun y hy => hall y (List.Mem.tail _ hy)
    have ih := packList_lt xs hxs
    simp only [packList, List.length_cons, Nat.pow_succ]
    have hmul : R * (packList R xs + 1) ≤ R * R ^ xs.length := Nat.mul_le_mul_left R ih
    rw [Nat.mul_succ, Nat.mul_comm R (R ^ xs.length)] at hmul
    omega

theorem packList_inj_same_len {R : Nat} : ∀ {xs ys : List Nat},
    xs.length = ys.length →
    (∀ x ∈ xs, x < R) →
    (∀ y ∈ ys, y < R) →
    packList R xs = packList R ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hbx, hby, heq => by
    simp only [List.length_cons] at hlen
    simp only [packList] at heq
    have hx : x < R := hbx x (List.Mem.head _)
    have hy : y < R := hby y (List.Mem.head _)
    have ⟨hxy, htail⟩ := packPair_inj hx hy heq
    subst hxy
    have hxs := packList_inj_same_len (by omega)
      (fun z hz => hbx z (List.Mem.tail _ hz))
      (fun z hz => hby z (List.Mem.tail _ hz)) htail
    exact congrArg (x :: ·) hxs

/-- Globally injective variable-length base-`R` list encoder (`R ≥ 2`), mapping every
    list of length `≤ L` of entries `< R` injectively into `{1, ..., 2 * R^L - 1}`. -/
def packListVar (R : Nat) (xs : List Nat) : Nat :=
  packList R xs + R ^ xs.length

theorem pow_pos_of_pos {R : Nat} (hR : 0 < R) (n : Nat) : 0 < R ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hR

theorem pow_mono_exp {R a b : Nat} (hR : 1 ≤ R) (hab : a ≤ b) : R ^ a ≤ R ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    have h1 : R ^ m * 1 ≤ R ^ m * R := Nat.mul_le_mul_left _ hR
    rw [Nat.mul_one] at h1
    exact Nat.le_trans ih h1

theorem packListVar_lt_two_mul_pow {R : Nat} {xs : List Nat}
    (hbx : ∀ x ∈ xs, x < R) :
    packListVar R xs < 2 * R ^ xs.length := by
  unfold packListVar
  have h1 := packList_lt xs hbx
  omega

theorem packListVar_inj {R : Nat} (hR : 2 ≤ R) {xs ys : List Nat}
    (hbx : ∀ x ∈ xs, x < R) (hby : ∀ y ∈ ys, y < R)
    (heq : packListVar R xs = packListVar R ys) : xs = ys := by
  have hlen : xs.length = ys.length := by
    by_cases h : xs.length = ys.length
    · exact h
    · exfalso
      by_cases hlt : xs.length < ys.length
      · have h1 := packListVar_lt_two_mul_pow hbx
        have h2 : 2 * R ^ xs.length ≤ R ^ (xs.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (R ^ xs.length) R]
          exact Nat.mul_le_mul_right _ hR
        have h3 : R ^ (xs.length + 1) ≤ R ^ ys.length := pow_mono_exp (by omega) (by omega)
        unfold packListVar at h1 heq
        omega
      · have h1 := packListVar_lt_two_mul_pow hby
        have h2 : 2 * R ^ ys.length ≤ R ^ (ys.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (R ^ ys.length) R]
          exact Nat.mul_le_mul_right _ hR
        have h3 : R ^ (ys.length + 1) ≤ R ^ xs.length := pow_mono_exp (by omega) (by omega)
        unfold packListVar at h1 heq
        omega
  have hraw : packList R xs = packList R ys := by
    unfold packListVar at heq
    rw [hlen] at heq
    omega
  exact packList_inj_same_len hlen hbx hby hraw

/-! ============================================================================
    PART 1 — Exact S8S10 10-Tag Rules & Single-Collision 1-Bit Verdict Law
             (`theorem_single_collision_at_most_one_bit`)
    ============================================================================ -/

/-- All 14 exact local interaction rule outcomes of S8S10 (`LS10FusedNet.step_pair`):
    - Erasers & demand control (`era`, `lapp_dem`, `lam_frc`, `nfrc_ann`, `lam_nfrcNeg`,
      `nfrcPos_dem`, `dupPos_dem`)
    - Beta (`beta_shift0`, `beta_lift`)
    - Fan collisions (`dup_ann`, `dup_comm`)
    - Fan commutations (`dup_app`, `dup_lam`, `dup_lapp`) -/
inductive S8S10Rule : Type
  | era
  | lapp_dem
  | lam_frc
  | nfrc_ann
  | lam_nfrcNeg
  | nfrcPos_dem
  | dupPos_dem
  | beta_shift0
  | beta_lift
  | dup_ann
  | dup_comm
  | dup_app
  | dup_lam
  | dup_lapp
  deriving DecidableEq, Repr

/-- Exact 1-bit Boolean verdict emitted by a `DUP+ >< DUP-` collision (`ANN` vs `COMM`). -/
inductive CollisionVerdict : Type
  | ann
  | comm
  deriving DecidableEq, Repr

def CollisionVerdict.toBool : CollisionVerdict → Bool
  | .ann => false
  | .comm => true

theorem CollisionVerdict.toBool_inj {v1 v2 : CollisionVerdict}
    (h : v1.toBool = v2.toBool) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [CollisionVerdict.toBool] at h ⊢

/-- Exact S8S10 dyadic point `(slot, bitstack)` entering a `DUP+ >< DUP-` collision. -/
structure DyadicPoint where
  slot : Nat
  bits : List Bool
  deriving DecidableEq

/-- Exact S8S10 `DUP+ >< DUP-` collision verdict: `ANN` iff `ja = ib`, else `COMM`. -/
def dupCollisionVerdict (ja ib : DyadicPoint) : CollisionVerdict :=
  if ja = ib then .ann else .comm

/-- Exact per-step observable verdict extractor: returns `some false` on `dup_ann`,
    `some true` on `dup_comm`, and `none` on all non-collision rules. -/
def stepVerdict : S8S10Rule → Option Bool
  | .dup_ann => some false
  | .dup_comm => some true
  | _ => none

/-- Exact `(ANN, COMM)` verdict transcript emitted by an S8S10 execution trace. -/
def verdictTranscript : List S8S10Rule → List Bool
  | [] => []
  | r :: rs =>
    match stepVerdict r with
    | some b => b :: verdictTranscript rs
    | none => verdictTranscript rs

/-- Padded 1-bit-per-step verdict vector (`true` on `dup_comm`, `false` otherwise),
    having exact length equal to the trace length `u`. -/
def paddedVerdictTranscript : List S8S10Rule → List Bool
  | [] => []
  | r :: rs => (r == .dup_comm) :: paddedVerdictTranscript rs

theorem verdictTranscript_length_le : ∀ tr : List S8S10Rule,
    (verdictTranscript tr).length ≤ tr.length
  | [] => Nat.le_refl 0
  | r :: rs => by
    have ih := verdictTranscript_length_le rs
    cases r <;> simp [verdictTranscript, stepVerdict] <;> omega

theorem paddedVerdictTranscript_length : ∀ tr : List S8S10Rule,
    (paddedVerdictTranscript tr).length = tr.length
  | [] => rfl
  | r :: rs => by
    simp [paddedVerdictTranscript, paddedVerdictTranscript_length rs]

/-- **HEADLINE THEOREM 1 (`theorem_single_collision_at_most_one_bit`)**:
    **Per-Step Observable Verdict-Transcript Ceiling on S8S10.**
    1. **Single-Collision 1-Bit Law:** Every `DUP+ >< DUP-` interaction yields a 1-bit
       Boolean verdict (`ANN` vs `COMM`), so ANY `M` inputs distinguished by a single
       collision satisfy `M ≤ 2 = 2^1`, and any integer bit-entropy `H` with `2^H ≤ M`
       satisfies `H ≤ 1`.
    2. **Trace-Length Verdict Ceiling (`H(verdict_transcript) ≤ c ≤ u`):**
       Every S8S10 trace of length `u` produces an `(ANN, COMM)` verdict transcript of
       length `c ≤ u`. For ANY `M` inputs distinguished by their `c`-collision verdict
       transcripts (`c ≤ u`), we have `M ≤ 2^c ≤ 2^u` and **`H ≤ c ≤ u`** whenever `2^H ≤ M`!
    3. **Variable-Collision-Count & Padded-Trace Bounds:**
       - Even when the number of collisions varies across inputs (`(verdictTranscript (tr i)).length ≤ u`),
         ANY `M` inputs with distinct `(ANN, COMM)` transcripts satisfy `M < 2^(u + 1)`
         (and `H ≤ u` whenever `2^H ≤ M`!).
       - For `u`-step padded step-verdict bitstrings, `M ≤ 2^u` and `H ≤ u` whenever `2^H ≤ M`. -/
theorem theorem_single_collision_at_most_one_bit :
    -- (1) Single collision: <= 2 outcomes (<= 1 bit)
    (∀ (M : Nat) (ja ib : Fin M → DyadicPoint),
      (∀ i j : Fin M, dupCollisionVerdict (ja i) (ib i) = dupCollisionVerdict (ja j) (ib j) → i = j) →
      M ≤ 2 ∧ ∀ H : Nat, 2 ^ H ≤ M → H ≤ 1) ∧
    -- (2) Fixed collision count c <= u: M <= 2^c <= 2^u and H <= c <= u
    (∀ (M u c : Nat) (tr : Fin M → List S8S10Rule),
      (∀ i : Fin M, (tr i).length ≤ u) →
      (∀ i : Fin M, (verdictTranscript (tr i)).length = c) →
      (∀ i j : Fin M, verdictTranscript (tr i) = verdictTranscript (tr j) → i = j) →
      M ≤ 2 ^ c ∧ (0 < M → c ≤ u ∧ M ≤ 2 ^ u ∧ ∀ H : Nat, 2 ^ H ≤ M → H ≤ c ∧ H ≤ u)) ∧
    -- (3) Arbitrary variable collision counts <= u: M < 2^(u + 1) and H <= u
    (∀ (M u : Nat) (tr : Fin M → List S8S10Rule),
      (∀ i : Fin M, (tr i).length ≤ u) →
      (∀ i j : Fin M, verdictTranscript (tr i) = verdictTranscript (tr j) → i = j) →
      M < 2 ^ (u + 1) ∧ ∀ H : Nat, 2 ^ H ≤ M → H ≤ u) ∧
    -- (4) Padded u-step verdict transcripts: M <= 2^u and H <= u
    (∀ (M u : Nat) (tr : Fin M → List S8S10Rule),
      (∀ i : Fin M, (tr i).length = u) →
      (∀ i j : Fin M, paddedVerdictTranscript (tr i) = paddedVerdictTranscript (tr j) → i = j) →
      M ≤ 2 ^ u ∧ ∀ H : Nat, 2 ^ H ≤ M → H ≤ u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Proof of (1): single collision maps injectively into Bool ({0, 1})
    intro M ja ib hinj
    have hle : M ≤ 2 := by
      apply card_le_of_inj_lt (fun i => if (dupCollisionVerdict (ja i) (ib i)).toBool then 1 else 0)
      · intro i
        cases (dupCollisionVerdict (ja i) (ib i)).toBool <;> decide
      · intro i j heq
        have hbool : (dupCollisionVerdict (ja i) (ib i)).toBool =
                     (dupCollisionVerdict (ja j) (ib j)).toBool := by
          cases h1 : (dupCollisionVerdict (ja i) (ib i)).toBool <;>
          cases h2 : (dupCollisionVerdict (ja j) (ib j)).toBool <;>
          simp [h1, h2] at heq ⊢
        exact hinj i j (CollisionVerdict.toBool_inj hbool)
    refine ⟨hle, fun H hH => ?_⟩
    exact le_of_pow2_le (Nat.le_trans hH (by simpa using hle))
  · -- Proof of (2): fixed collision count c <= u
    intro M u c tr htrlen hclen hinj
    have hMle : M ≤ 2 ^ c :=
      card_le_pow2_of_inj_bool_list (fun i => verdictTranscript (tr i)) hclen hinj
    refine ⟨hMle, fun hMpos => ?_⟩
    let i0 : Fin M := ⟨0, hMpos⟩
    have hcu : c ≤ u := by
      have h1 := verdictTranscript_length_le (tr i0)
      have h2 := hclen i0
      have h3 := htrlen i0
      omega
    have hMu : M ≤ 2 ^ u := Nat.le_trans hMle (pow2_mono hcu)
    refine ⟨hcu, hMu, fun H hH => ?_⟩
    have hHc : H ≤ c := le_of_pow2_le (Nat.le_trans hH hMle)
    exact ⟨hHc, Nat.le_trans hHc hcu⟩
  · -- Proof of (3): arbitrary variable collision count <= u
    intro M u tr htrlen hinj
    have hvle : ∀ i : Fin M, (verdictTranscript (tr i)).length ≤ u := fun i =>
      Nat.le_trans (verdictTranscript_length_le (tr i)) (htrlen i)
    have hMlt : M < 2 ^ (u + 1) :=
      card_lt_pow2_succ_of_inj_bool_list_le (fun i => verdictTranscript (tr i)) hvle hinj
    refine ⟨hMlt, fun H hH => ?_⟩
    have hlt : 2 ^ H < 2 ^ (u + 1) := Nat.lt_of_le_of_lt hH hMlt
    have hHlt : H < u + 1 := lt_of_pow2_lt hlt
    omega
  · -- Proof of (4): padded u-step verdict transcripts
    intro M u tr htrlen hinj
    have hplen : ∀ i : Fin M, (paddedVerdictTranscript (tr i)).length = u := fun i => by
      rw [paddedVerdictTranscript_length, htrlen i]
    have hMle : M ≤ 2 ^ u :=
      card_le_pow2_of_inj_bool_list (fun i => paddedVerdictTranscript (tr i)) hplen hinj
    refine ⟨hMle, fun H hH => ?_⟩
    exact le_of_pow2_le (Nat.le_trans hH hMle)

/-! ============================================================================
    PART 2 — Per-Step Rope DAG Creation & Kolmogorov / DAG-Description Bound
             (`theorem_s8s10_step_dag_edges_le_four`,
              `theorem_history_creation_entropy_per_step`)
    ============================================================================ -/

/-- Exact number of new semantic Rope DAG nodes allocated by each S8S10 local rewrite
    (matching `LS10FusedNet.step_pair`: `del0_fwd`, `lift`, `cat`, `rev`). -/
def newRopeNodes : S8S10Rule → Nat
  | .era         => 0
  | .lapp_dem    => 0
  | .lam_frc     => 0
  | .nfrc_ann    => 0
  | .lam_nfrcNeg => 0
  | .nfrcPos_dem => 0
  | .dupPos_dem  => 0
  | .beta_shift0 => 2
  | .beta_lift   => 3
  | .dup_ann     => 1
  | .dup_comm    => 1
  | .dup_app     => 0
  | .dup_lam     => 1
  | .dup_lapp    => 1

/-- Exact number of new semantic Rope DAG edges / internal wire-history attachments
    created by each S8S10 local rewrite (`≤ 4` across all 14 rule families!). -/
def newRopeEdges : S8S10Rule → Nat
  | .era         => 0
  | .lapp_dem    => 1
  | .lam_frc     => 1
  | .nfrc_ann    => 1
  | .lam_nfrcNeg => 1
  | .nfrcPos_dem => 1
  | .dupPos_dem  => 1
  | .beta_shift0 => 2
  | .beta_lift   => 3
  | .dup_ann     => 2
  | .dup_comm    => 4
  | .dup_app     => 4
  | .dup_lam     => 4
  | .dup_lapp    => 4

/-- Exact number of new interaction-net nodes allocated by each S8S10 local rewrite. -/
def newNetNodes : S8S10Rule → Nat
  | .era         => 2
  | .lapp_dem    => 2
  | .lam_frc     => 1
  | .nfrc_ann    => 0
  | .lam_nfrcNeg => 3
  | .nfrcPos_dem => 3
  | .dupPos_dem  => 3
  | .beta_shift0 => 0
  | .beta_lift   => 0
  | .dup_ann     => 0
  | .dup_comm    => 4
  | .dup_app     => 4
  | .dup_lam     => 4
  | .dup_lapp    => 4

/-- **Local Creation Invariant (`theorem_s8s10_step_dag_edges_le_four`)**:
    Every S8S10 native rewrite creates at most `3` new semantic Rope DAG nodes,
    at most `4` new Rope DAG edges, and at most `4` new interaction-net nodes. -/
theorem theorem_s8s10_step_dag_edges_le_four (r : S8S10Rule) :
    newRopeNodes r ≤ 3 ∧ newRopeEdges r ≤ 4 ∧ newNetNodes r ≤ 4 := by
  cases r <;> decide

/-- Total new Rope DAG edges created across a trace `tr : List S8S10Rule`. -/
def traceNewRopeEdges : List S8S10Rule → Nat
  | [] => 0
  | r :: rs => newRopeEdges r + traceNewRopeEdges rs

/-- Total new Rope DAG nodes created across a trace `tr : List S8S10Rule`. -/
def traceNewRopeNodes : List S8S10Rule → Nat
  | [] => 0
  | r :: rs => newRopeNodes r + traceNewRopeNodes rs

theorem traceNewRopeEdges_le_four_mul : ∀ tr : List S8S10Rule,
    traceNewRopeEdges tr ≤ 4 * tr.length
  | [] => Nat.le_refl 0
  | r :: rs => by
    have h1 := (theorem_s8s10_step_dag_edges_le_four r).2.1
    have ih := traceNewRopeEdges_le_four_mul rs
    simp only [traceNewRopeEdges, List.length_cons, Nat.mul_succ]
    omega

theorem traceNewRopeNodes_le_three_mul : ∀ tr : List S8S10Rule,
    traceNewRopeNodes tr ≤ 3 * tr.length
  | [] => Nat.le_refl 0
  | r :: rs => by
    have h1 := (theorem_s8s10_step_dag_edges_le_four r).1
    have ih := traceNewRopeNodes_le_three_mul rs
    simp only [traceNewRopeNodes, List.length_cons, Nat.mul_succ]
    omega

/-- Upper bound on distinct DAG/net node IDs reachable in `u` steps from an `n`-node initial term:
    `nodeCap n u = n + 3 * u + 1` (plus `1` for `ROPE_ID` / root sentinel). -/
def nodeCap (n u : Nat) : Nat := n + 3 * u + 1

/-- A single labeled directed DAG / query record referencing two node IDs `< V`
    and a 4-bit tag (`< 16`, covering all 14 S8S10 rules & Rope/Bit constructors). -/
structure DAGRecord (V : Nat) where
  tag : Fin 16
  src : Fin V
  dst : Fin V
  deriving DecidableEq

/-- Bit-budget for one `DAGRecord V`: `4 + 2 * bitWidth V` bits (`2^4 = 16`, `V < 2^(bitWidth V)`). -/
def recordRadix (V : Nat) : Nat := 16 * (2 ^ bitWidth V) * (2 ^ bitWidth V)

theorem recordRadix_eq_pow2 (V : Nat) :
    recordRadix V = 2 ^ (4 + 2 * bitWidth V) := by
  unfold recordRadix
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  rw [h16, ← Nat.pow_add, ← Nat.pow_add]
  have hexp : 4 + bitWidth V + bitWidth V = 4 + 2 * bitWidth V := by omega
  rw [hexp]

theorem recordRadix_ge_two (V : Nat) : 2 ≤ recordRadix V := by
  rw [recordRadix_eq_pow2]
  have h1 : 2 ^ 1 ≤ 2 ^ (4 + 2 * bitWidth V) := pow2_mono (by omega)
  simpa using h1

/-- Constructive lossless integer encoding of a `DAGRecord V` strictly below `recordRadix V`. -/
def encodeRecord {V : Nat} (rec : DAGRecord V) : Nat :=
  let B := 2 ^ bitWidth V
  packPair 16 rec.tag.val (packPair B rec.src.val rec.dst.val)

theorem encodeRecord_lt {V : Nat} (rec : DAGRecord V) :
    encodeRecord rec < recordRadix V := by
  unfold encodeRecord recordRadix
  have hB : V < 2 ^ bitWidth V := lt_two_pow_bitWidth V
  have hsrc : rec.src.val < 2 ^ bitWidth V := Nat.lt_trans rec.src.isLt hB
  have hdst : rec.dst.val < 2 ^ bitWidth V := Nat.lt_trans rec.dst.isLt hB
  have hinner : packPair (2 ^ bitWidth V) rec.src.val rec.dst.val < (2 ^ bitWidth V) * (2 ^ bitWidth V) :=
    packPair_lt hsrc hdst
  have houter := packPair_lt rec.tag.isLt hinner
  simpa [Nat.mul_assoc] using houter

theorem encodeRecord_inj {V : Nat} {r1 r2 : DAGRecord V}
    (heq : encodeRecord r1 = encodeRecord r2) : r1 = r2 := by
  unfold encodeRecord at heq
  have ⟨htag, hpair⟩ := packPair_inj r1.tag.isLt r2.tag.isLt heq
  have hB : V < 2 ^ bitWidth V := lt_two_pow_bitWidth V
  have hs1 : r1.src.val < 2 ^ bitWidth V := Nat.lt_trans r1.src.isLt hB
  have hs2 : r2.src.val < 2 ^ bitWidth V := Nat.lt_trans r2.src.isLt hB
  have ⟨hsrc, hdst⟩ := packPair_inj hs1 hs2 hpair
  cases r1; cases r2
  simp only at htag hsrc hdst
  congr
  · exact Fin.ext htag
  · exact Fin.ext hsrc
  · exact Fin.ext hdst

/-- Complete History DAG + Query Sequence generated by a `u`-step S8S10 execution
    starting from an `n`-node initial term:
    - `edges`: up to `2 * n + 4 * u ≤ 4 * (n + u)` labeled Rope DAG edges on `nodeCap n u` nodes
    - `queries`: up to `u` query-step records `(rule, a_node, b_node)` on `nodeCap n u` nodes
    Unified into a single lossless record stream of length `≤ 5 * (n + u)` (with a 1-record
    boundary separator or fixed-split encoding: here we encode the pair `(edges, queries)`
    losslessly by variable-length base-`R` packing of `edges` and `queries`!). -/
structure HistoryDAGTrace (n u : Nat) where
  edges   : List (DAGRecord (nodeCap n u))
  queries : List (DAGRecord (nodeCap n u))
  hEdges  : edges.length ≤ 2 * n + 4 * u
  hQueries : queries.length ≤ u
  deriving DecidableEq

/-- Explicit constructive bit-length budget for `HistoryDAGTrace n u`:
    `dagDescBits n u = 50 * (n + u) * bitWidth (n + u + 2) + 2`.
    (And for `n + u ≥ 1`, `dagDescBits n u ≤ 52 * (n + u) * bitWidth (n + u + 2)`!) -/
def dagDescBits (n u : Nat) : Nat :=
  50 * (n + u) * bitWidth (n + u + 2) + 2

/-- Tighter constant for `1 ≤ n + u`: exact `52 * (n + u) * bitWidth (n + u + 2)`. -/
def dagDescBitsPure (n u : Nat) : Nat :=
  52 * (n + u) * bitWidth (n + u + 2)

/-- Helper: `bitWidth (nodeCap n u) ≤ bitWidth (n + u + 2) + 2`. -/
theorem bitWidth_nodeCap_le (n u : Nat) :
    bitWidth (nodeCap n u) ≤ bitWidth (n + u + 2) + 2 := by
  have hle : nodeCap n u ≤ 4 * (n + u + 2) := by
    unfold nodeCap
    omega
  have h1 := bitWidth_mono hle
  have h2 := bitWidth_four_mul_le (n + u + 2)
  exact Nat.le_trans h1 h2

/-- Helper: one `DAGRecord (nodeCap n u)` fits in `≤ 10 * bitWidth (n + u + 2)` bits. -/
theorem record_bits_le_ten_mul_log (n u : Nat) :
    4 + 2 * bitWidth (nodeCap n u) ≤ 10 * bitWidth (n + u + 2) := by
  have hbw := bitWidth_nodeCap_le n u
  have hpos : 1 ≤ bitWidth (n + u + 2) := bitWidth_pos_of_pos (by omega)
  omega

/-- Explicit lossless integer encoder for `HistoryDAGTrace n u`:
    encodes `edges` via `packListVar R` (`< 2 * R^(4*(n+u))`) and `queries` via `packListVar R`
    (`< 2 * R^(n+u)`), then pairs them via `packPair (2 * R^(4*(n+u)))`. -/
def encodeHistoryDAGTrace {n u : Nat} (H : HistoryDAGTrace n u) : Nat :=
  let V := nodeCap n u
  let R := recordRadix V
  let eCode := packListVar R (H.edges.map encodeRecord)
  let qCode := packListVar R (H.queries.map encodeRecord)
  packPair (2 * R ^ (4 * (n + u))) eCode qCode

theorem encodeHistoryDAGTrace_inj {n u : Nat} {H1 H2 : HistoryDAGTrace n u}
    (heq : encodeHistoryDAGTrace H1 = encodeHistoryDAGTrace H2) : H1 = H2 := by
  unfold encodeHistoryDAGTrace at heq
  let V := nodeCap n u
  let R := recordRadix V
  have hR2 : 2 ≤ R := recordRadix_ge_two V
  have hbe1 : ∀ x ∈ H1.edges.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have hbe2 : ∀ x ∈ H2.edges.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have hbq1 : ∀ x ∈ H1.queries.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have hbq2 : ∀ x ∈ H2.queries.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have he1_lt : packListVar R (H1.edges.map encodeRecord) < 2 * R ^ (4 * (n + u)) := by
    have h1 := packListVar_lt_two_mul_pow hbe1
    rw [List.length_map] at h1
    have hlen : H1.edges.length ≤ 4 * (n + u) := by have := H1.hEdges; omega
    have hp : R ^ H1.edges.length ≤ R ^ (4 * (n + u)) := pow_mono_exp (by omega) hlen
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hp)
  have he2_lt : packListVar R (H2.edges.map encodeRecord) < 2 * R ^ (4 * (n + u)) := by
    have h1 := packListVar_lt_two_mul_pow hbe2
    rw [List.length_map] at h1
    have hlen : H2.edges.length ≤ 4 * (n + u) := by have := H2.hEdges; omega
    have hp : R ^ H2.edges.length ≤ R ^ (4 * (n + u)) := pow_mono_exp (by omega) hlen
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hp)
  have ⟨heCode, hqCode⟩ := packPair_inj he1_lt he2_lt heq
  have heMap : H1.edges.map encodeRecord = H2.edges.map encodeRecord :=
    packListVar_inj hR2 hbe1 hbe2 heCode
  have hqMap : H1.queries.map encodeRecord = H2.queries.map encodeRecord :=
    packListVar_inj hR2 hbq1 hbq2 hqCode
  have map_inj : ∀ (l1 l2 : List (DAGRecord V)),
      l1.map encodeRecord = l2.map encodeRecord → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 h
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at h
    | cons a as ih =>
      intro l2 h
      cases l2 with
      | nil => simp at h
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [encodeRecord_inj h.1, ih bs h.2]
  have hEeq := map_inj H1.edges H2.edges heMap
  have hQeq := map_inj H1.queries H2.queries hqMap
  cases H1; cases H2
  simp only at hEeq hQeq
  subst hEeq; subst hQeq
  rfl

theorem encodeHistoryDAGTrace_lt_pow2 {n u : Nat} (H : HistoryDAGTrace n u) :
    encodeHistoryDAGTrace H < 2 ^ dagDescBits n u := by
  unfold encodeHistoryDAGTrace
  let V := nodeCap n u
  let R := recordRadix V
  have hR2 : 2 ≤ R := recordRadix_ge_two V
  have hbe : ∀ x ∈ H.edges.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have hbq : ∀ x ∈ H.queries.map encodeRecord, x < R := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact encodeRecord_lt r
  have he_lt : packListVar R (H.edges.map encodeRecord) < 2 * R ^ (4 * (n + u)) := by
    have h1 := packListVar_lt_two_mul_pow hbe
    rw [List.length_map] at h1
    have hlen : H.edges.length ≤ 4 * (n + u) := by have := H.hEdges; omega
    have hp : R ^ H.edges.length ≤ R ^ (4 * (n + u)) := pow_mono_exp (by omega) hlen
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hp)
  have hq_lt : packListVar R (H.queries.map encodeRecord) < 2 * R ^ (n + u) := by
    have h1 := packListVar_lt_two_mul_pow hbq
    rw [List.length_map] at h1
    have hlen : H.queries.length ≤ n + u := by have := H.hQueries; omega
    have hp : R ^ H.queries.length ≤ R ^ (n + u) := pow_mono_exp (by omega) hlen
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hp)
  have hpair := packPair_lt he_lt hq_lt
  have hprod :
      (2 * R ^ (4 * (n + u))) * (2 * R ^ (n + u)) = 4 * R ^ (5 * (n + u)) := by
    have hpow : R ^ (4 * (n + u)) * R ^ (n + u) = R ^ (5 * (n + u)) := by
      rw [← Nat.pow_add]
      have : 4 * (n + u) + (n + u) = 5 * (n + u) := by omega
      rw [this]
    calc (2 * R ^ (4 * (n + u))) * (2 * R ^ (n + u))
        = (2 * 2) * (R ^ (4 * (n + u)) * R ^ (n + u)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (R ^ (4 * (n + u))) 2 (R ^ (n + u)), ← Nat.mul_assoc]
      _ = 4 * R ^ (5 * (n + u)) := by rw [hpow]
  have hRpow : 4 * R ^ (5 * (n + u)) = 2 ^ (2 + (4 + 2 * bitWidth V) * (5 * (n + u))) := by
    change 4 * (recordRadix V) ^ (5 * (n + u)) = _
    rw [recordRadix_eq_pow2, ← Nat.pow_mul]
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_add]
  have hexp : 2 + (4 + 2 * bitWidth V) * (5 * (n + u)) ≤ dagDescBits n u := by
    unfold dagDescBits
    have hrec : 4 + 2 * bitWidth V ≤ 10 * bitWidth (n + u + 2) := record_bits_le_ten_mul_log n u
    have hmul : (4 + 2 * bitWidth V) * (5 * (n + u)) ≤ (10 * bitWidth (n + u + 2)) * (5 * (n + u)) :=
      Nat.mul_le_mul_right (5 * (n + u)) hrec
    have heq : (10 * bitWidth (n + u + 2)) * (5 * (n + u)) = 50 * (n + u) * bitWidth (n + u + 2) := by
      calc (10 * bitWidth (n + u + 2)) * (5 * (n + u))
          = (10 * 5) * (bitWidth (n + u + 2) * (n + u)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (bitWidth (n + u + 2)) 5 (n + u), ← Nat.mul_assoc]
        _ = 50 * ((n + u) * bitWidth (n + u + 2)) := by
            rw [Nat.mul_comm (bitWidth (n + u + 2)) (n + u)]
        _ = 50 * (n + u) * bitWidth (n + u + 2) := (Nat.mul_assoc 50 (n + u) _).symm
    omega
  calc packPair (2 * R ^ (4 * (n + u))) (packListVar R (H.edges.map encodeRecord))
          (packListVar R (H.queries.map encodeRecord))
      < (2 * R ^ (4 * (n + u))) * (2 * R ^ (n + u)) := hpair
    _ = 4 * R ^ (5 * (n + u)) := hprod
    _ = 2 ^ (2 + (4 + 2 * bitWidth V) * (5 * (n + u))) := hRpow
    _ ≤ 2 ^ dagDescBits n u := pow2_mono hexp

/-- **HEADLINE THEOREM 2 (`theorem_history_creation_entropy_per_step`)**:
    **Per-Step Rope DAG Creation & Kolmogorov / DAG-Description Complexity Bound.**
    1. Every S8S10 local rewrite creates at most `4` new Rope DAG edges (`≤ 3` new Rope nodes),
       so any `u`-step trace creates `≤ 4 * u` new Rope DAG edges and `≤ 3 * u` new Rope nodes.
    2. Every `(HistoryDAG, QueryTrace)` generated in `u` steps from an `n`-node initial net
       admits a **constructive lossless binary description** (`encodeHistoryDAGTrace`) of
       at most `dagDescBits n u = 50 * (n + u) * bitWidth (n + u + 2) + 2` bits (and when
       `1 ≤ n + u`, strictly `≤ 52 * (n + u) * bitWidth (n + u + 2)` bits!).
    3. Consequently, ANY family of `M` inputs generating distinct `(HistoryDAG, QueryTrace)`
       objects in `u` steps satisfies `M ≤ 2 ^ (dagDescBits n u)`, and any integer entropy
       `H` with `2^H ≤ M` satisfies `H ≤ 50 * (n + u) * bitWidth (n + u + 2) + 2` (and
       `H ≤ 52 * (n + u) * bitWidth (n + u + 2)` whenever `1 ≤ n + u`)! -/
theorem theorem_history_creation_entropy_per_step :
    -- (1) Local per-step and cumulative trace creation bounds
    ((∀ r : S8S10Rule, newRopeNodes r ≤ 3 ∧ newRopeEdges r ≤ 4 ∧ newNetNodes r ≤ 4) ∧
     (∀ tr : List S8S10Rule, traceNewRopeNodes tr ≤ 3 * tr.length ∧ traceNewRopeEdges tr ≤ 4 * tr.length)) ∧
    -- (2) Lossless DAG + query description complexity bound & cardinality/entropy ceiling
    (∀ (n u M : Nat) (H : Fin M → HistoryDAGTrace n u),
      (∀ i j : Fin M, H i = H j → i = j) →
      M ≤ 2 ^ dagDescBits n u ∧
      (∀ bits : Nat, 2 ^ bits ≤ M → bits ≤ 50 * (n + u) * bitWidth (n + u + 2) + 2) ∧
      (1 ≤ n + u →
        M ≤ 2 ^ dagDescBitsPure n u ∧
        ∀ bits : Nat, 2 ^ bits ≤ M → bits ≤ 52 * (n + u) * bitWidth (n + u + 2))) := by
  refine ⟨⟨theorem_s8s10_step_dag_edges_le_four,
           fun tr => ⟨traceNewRopeNodes_le_three_mul tr, traceNewRopeEdges_le_four_mul tr⟩⟩, ?_⟩
  intro n u M H hinj
  have hMle : M ≤ 2 ^ dagDescBits n u := by
    apply card_le_of_inj_lt (fun i => encodeHistoryDAGTrace (H i))
    · intro i; exact encodeHistoryDAGTrace_lt_pow2 (H i)
    · intro i j heq; exact hinj i j (encodeHistoryDAGTrace_inj heq)
  refine ⟨hMle, fun bits hb => ?_, fun hpos => ?_⟩
  · exact le_of_pow2_le (Nat.le_trans hb hMle)
  · have hbw : 1 ≤ bitWidth (n + u + 2) := bitWidth_pos_of_pos (by omega)
    have hmul1 : 1 ≤ (n + u) * bitWidth (n + u + 2) := by
      calc 1 = 1 * 1 := rfl
        _ ≤ (n + u) * bitWidth (n + u + 2) := Nat.mul_le_mul hpos hbw
    have hdb : dagDescBits n u ≤ dagDescBitsPure n u := by
      unfold dagDescBits dagDescBitsPure
      have h2 : 2 ≤ 2 * ((n + u) * bitWidth (n + u + 2)) := by omega
      have h52 : 52 * (n + u) * bitWidth (n + u + 2) =
                 50 * (n + u) * bitWidth (n + u + 2) + 2 * ((n + u) * bitWidth (n + u + 2)) := by
        rw [Nat.mul_assoc 52, Nat.mul_assoc 50, ← Nat.add_mul]
      omega
    have hMpure : M ≤ 2 ^ dagDescBitsPure n u := Nat.le_trans hMle (pow2_mono hdb)
    exact ⟨hMpure, fun bits hb => le_of_pow2_le (Nat.le_trans hb hMpure)⟩

/-! ============================================================================
    PART 3 — Information-Flux vs Computational / Cell-Probe Hardness Dichotomy
             (`theorem_info_flux_vs_computational_hardness_dichotomy`,
              `theorem_track31e_info_flux_dichotomy_synthesis`)
    ============================================================================ -/

/-- Parameterized closed-UTLC workload family tracking both Information-Theoretic
    quantities (`H_verdict`, `K_dag`) and Computational / Cell-Probe quantities
    (`Q`, `W_query`, `T_RAM`). -/
structure InfoFluxWorkFamily where
  n_init    : Nat → Nat
  u         : Nat → Nat
  Q         : Nat → Nat
  H_verdict : Nat → Nat
  K_dag     : Nat → Nat
  W_query   : Nat → Nat
  T_RAM     : Nat → Nat

/-- Asymptotic super-linearity: `T = ω(u)` means `∀ C, ∃ k, C * u k < T k`. -/
def IsSuperLinear (T u : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ k : Nat, C * u k < T k

/-- Asymptotic super-`u log u`: `T = ω(u · log₂(u + 2))`. -/
def IsSuperNLogN (T u : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ k : Nat, C * (u k * bitWidth (u k + 2)) < T k

/-- Unbounded per-query computational work (`W_query → ∞`). -/
def IsUnbounded (W : Nat → Nat) : Prop :=
  ∀ B : Nat, ∃ k : Nat, B < W k

/-- Family obeys the physical S8S10 per-step information-flux laws:
    - `H_verdict k ≤ u k` (from `theorem_single_collision_at_most_one_bit`)
    - `K_dag k ≤ C_dag * (n_init k + u k) * bitWidth (n_init k + u k + 2)`
      (from `theorem_history_creation_entropy_per_step`, e.g., `C_dag = 52`)
    - Linear input size `n_init k ≤ c_n * u k` (initial net does not dominate `u`). -/
def ObeysS8S10InfoFluxLaws (F : InfoFluxWorkFamily) (c_n C_dag : Nat) : Prop :=
  ∀ k : Nat,
    F.H_verdict k ≤ F.u k ∧
    F.n_init k ≤ c_n * F.u k ∧
    F.K_dag k ≤ C_dag * (F.n_init k + F.u k) * bitWidth (F.n_init k + F.u k + 2)

/-- **HEADLINE THEOREM 3 (`theorem_info_flux_vs_computational_hardness_dichotomy`)**:
    **Information-Flux vs Computational / Cell-Probe Hardness Dichotomy on S8S10.**
    For ANY closed-UTLC workload family `F` obeying the S8S10 per-step information-flux laws
    (`ObeysS8S10InfoFluxLaws F c_n C_dag`):

    1. **Unconditional `O(u)` Pure Shannon / Verdict-Counting Ceiling:**
       If `∀ k, F.T_RAM k ≤ c_v * F.H_verdict k` (a lower bound supported purely by
       `O(1)` work per emitted verdict bit), then `∀ k, F.T_RAM k ≤ c_v * F.u k` and
       `¬ IsSuperLinear F.T_RAM F.u`.

    2. **Unconditional `O(u log u)` Pure Kolmogorov / DAG-Description Ceiling:**
       If `∀ k, F.T_RAM k ≤ c_d * F.K_dag k` (a lower bound supported purely by
       `O(1)` work per bit of the entire generated history DAG + query sequence), then
       there exists an explicit constant `K_const` such that
       `∀ k, F.T_RAM k ≤ K_const * (F.u k * bitWidth (F.u k + 2))` and
       `¬ IsSuperNLogN F.T_RAM F.u`.

    3. **Computational Hardness Necessity for `T_RAM = ω(u)` (`W1` Online Non-Redundancy):**
       If `IsSuperLinear F.T_RAM F.u`, then `F` MUST simultaneously exhibit:
       - (a) **Super-constant computational work per bit of observable verdict transcript:**
             `IsSuperLinear F.T_RAM F.H_verdict` (`∀ C, ∃ k, C * H_verdict k < T_RAM k`);
       - (b) **Unbounded computational work per query (`W_query → ∞`):**
             whenever `∀ k, F.Q k ≤ F.u k` and `∀ k, F.T_RAM k ≤ c_q * (F.Q k * F.W_query k)`,
             we MUST have `IsUnbounded F.W_query` (`∀ B, ∃ k, B < W_query k`), i.e.,
             queries MUST force `ω(1)` computational work via online re-querying or deep
             algebraic composition over the `O(u)` created DAG nodes!

    4. **Computational Hardness Necessity Beyond `O(u log u)`:**
       If `IsSuperNLogN F.T_RAM F.u`, then `IsSuperLinear F.T_RAM F.K_dag`
       (`∀ C, ∃ k, C * K_dag k < T_RAM k`): any `ω(u log u)` lower bound MUST strictly
       exceed the total Kolmogorov / DAG-description complexity of the trace! -/
theorem theorem_info_flux_vs_computational_hardness_dichotomy
    (F : InfoFluxWorkFamily) (c_n C_dag : Nat)
    (hLaws : ObeysS8S10InfoFluxLaws F c_n C_dag) :
    -- (1) Pure Shannon verdict-counting ceiling: O(u)
    (∀ c_v : Nat, (∀ k, F.T_RAM k ≤ c_v * F.H_verdict k) →
      (∀ k, F.T_RAM k ≤ c_v * F.u k) ∧ ¬ IsSuperLinear F.T_RAM F.u) ∧
    -- (2) Pure Kolmogorov / DAG-description ceiling: O(u log u)
    (∀ c_d : Nat, (∀ k, F.T_RAM k ≤ c_d * F.K_dag k) →
      (∃ K_const : Nat, ∀ k, F.T_RAM k ≤ K_const * (F.u k * bitWidth (F.u k + 2))) ∧
      ¬ IsSuperNLogN F.T_RAM F.u) ∧
    -- (3) T_RAM = ω(u) forces ω(1) work per verdict bit AND unbounded work per query
    (IsSuperLinear F.T_RAM F.u →
      IsSuperLinear F.T_RAM F.H_verdict ∧
      (∀ c_q : Nat, (∀ k, F.Q k ≤ F.u k) →
        (∀ k, F.T_RAM k ≤ c_q * (F.Q k * F.W_query k)) →
        IsUnbounded F.W_query)) ∧
    -- (4) T_RAM = ω(u log u) forces T_RAM = ω(K_dag)
    (IsSuperNLogN F.T_RAM F.u → IsSuperLinear F.T_RAM F.K_dag) := by
  -- Helper: universal `K_dag k ≤ K0 * (u k * bitWidth (u k + 2))` bound.
  let K0 : Nat := C_dag * (c_n + 1) * (bitWidth (c_n + 1) + 1)
  have hKdag_bound : ∀ k : Nat, F.K_dag k ≤ K0 * (F.u k * bitWidth (F.u k + 2)) := by
    intro k
    have ⟨_, hn, hK⟩ := hLaws k
    have hnu : F.n_init k + F.u k ≤ (c_n + 1) * F.u k := by
      rw [Nat.succ_mul]
      omega
    have hnu2 : F.n_init k + F.u k + 2 ≤ (c_n + 1) * (F.u k + 2) := by
      rw [Nat.mul_add]
      have : 2 ≤ (c_n + 1) * 2 := by omega
      omega
    have hbw : bitWidth (F.n_init k + F.u k + 2) ≤
               (bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2) :=
      Nat.le_trans (bitWidth_mono hnu2) (bitWidth_linear_scale_le c_n (F.u k))
    have h1 : C_dag * (F.n_init k + F.u k) ≤ C_dag * ((c_n + 1) * F.u k) :=
      Nat.mul_le_mul_left C_dag hnu
    have h2 :
        C_dag * (F.n_init k + F.u k) * bitWidth (F.n_init k + F.u k + 2) ≤
        (C_dag * ((c_n + 1) * F.u k)) * ((bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2)) :=
      Nat.mul_le_mul h1 hbw
    have hrearr :
        (C_dag * ((c_n + 1) * F.u k)) * ((bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2)) =
        K0 * (F.u k * bitWidth (F.u k + 2)) := by
      dsimp only [K0]
      calc (C_dag * ((c_n + 1) * F.u k)) * ((bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2))
          = ((C_dag * (c_n + 1)) * F.u k) * ((bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2)) := by
            rw [Nat.mul_assoc C_dag (c_n + 1) (F.u k)]
        _ = (C_dag * (c_n + 1)) * (F.u k * ((bitWidth (c_n + 1) + 1) * bitWidth (F.u k + 2))) := by
            rw [Nat.mul_assoc]
        _ = (C_dag * (c_n + 1)) * ((bitWidth (c_n + 1) + 1) * (F.u k * bitWidth (F.u k + 2))) := by
            rw [Nat.mul_left_comm (F.u k) (bitWidth (c_n + 1) + 1) (bitWidth (F.u k + 2))]
        _ = (C_dag * (c_n + 1) * (bitWidth (c_n + 1) + 1)) * (F.u k * bitWidth (F.u k + 2)) := by
            rw [← Nat.mul_assoc]
    rw [hrearr] at h2
    exact Nat.le_trans hK h2

  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Proof of (1): pure Shannon verdict-counting ceiling O(u)
    intro c_v hT
    have hLin : ∀ k, F.T_RAM k ≤ c_v * F.u k := fun k =>
      Nat.le_trans (hT k) (Nat.mul_le_mul_left c_v (hLaws k).1)
    refine ⟨hLin, fun hSup => ?_⟩
    obtain ⟨k, hk⟩ := hSup c_v
    have := hLin k
    omega
  · -- Proof of (2): pure Kolmogorov / DAG-description ceiling O(u log u)
    intro c_d hT
    have hBound : ∀ k, F.T_RAM k ≤ (c_d * K0) * (F.u k * bitWidth (F.u k + 2)) := fun k => by
      calc F.T_RAM k
          ≤ c_d * F.K_dag k := hT k
        _ ≤ c_d * (K0 * (F.u k * bitWidth (F.u k + 2))) := Nat.mul_le_mul_left c_d (hKdag_bound k)
        _ = (c_d * K0) * (F.u k * bitWidth (F.u k + 2)) := (Nat.mul_assoc c_d K0 _).symm
    refine ⟨⟨c_d * K0, hBound⟩, fun hSup => ?_⟩
    obtain ⟨k, hk⟩ := hSup (c_d * K0)
    have := hBound k
    omega
  · -- Proof of (3): T_RAM = ω(u) forces ω(1) work/verdict-bit AND unbounded W_query
    intro hSup
    refine ⟨?_, ?_⟩
    · intro C
      obtain ⟨k, hk⟩ := hSup C
      have hH := (hLaws k).1
      have hmul : C * F.H_verdict k ≤ C * F.u k := Nat.mul_le_mul_left C hH
      exact ⟨k, Nat.lt_of_le_of_lt hmul hk⟩
    · intro c_q hQu hTq B
      obtain ⟨k, hk⟩ := hSup (c_q * B)
      refine ⟨k, ?_⟩
      by_cases hgt : B < F.W_query k
      · exact hgt
      · exfalso
        have hWle : F.W_query k ≤ B := by omega
        have h1 : F.Q k * F.W_query k ≤ F.u k * B := Nat.mul_le_mul (hQu k) hWle
        have h2 : F.T_RAM k ≤ c_q * (F.u k * B) :=
          Nat.le_trans (hTq k) (Nat.mul_le_mul_left c_q h1)
        have h3 : c_q * (F.u k * B) = (c_q * B) * F.u k := by
          rw [Nat.mul_comm (F.u k) B, ← Nat.mul_assoc]
        omega
  · -- Proof of (4): T_RAM = ω(u log u) forces T_RAM = ω(K_dag)
    intro hSup C
    obtain ⟨k, hk⟩ := hSup (C * K0)
    refine ⟨k, ?_⟩
    have hK := hKdag_bound k
    have h1 : C * F.K_dag k ≤ (C * K0) * (F.u k * bitWidth (F.u k + 2)) := by
      calc C * F.K_dag k
          ≤ C * (K0 * (F.u k * bitWidth (F.u k + 2))) := Nat.mul_le_mul_left C hK
        _ = (C * K0) * (F.u k * bitWidth (F.u k + 2)) := (Nat.mul_assoc C K0 _).symm
    exact Nat.lt_of_le_of_lt h1 hk

/-- **CROWN SYNTHESIS (`theorem_track31e_info_flux_dichotomy_synthesis`)**:
    Master Track 31E theorem uniting all three laws for `Candidate 101` (`s8s10-cdd101`):
    1. Every `DUP+ >< DUP-` collision yields `≤ 1` bit, capping any `u`-step verdict
       transcript at `≤ u` bits (`M < 2^(u + 1)`, `2^H ≤ M → H ≤ u`).
    2. Every S8S10 local rewrite creates `≤ 4` new Rope DAG edges (`≤ 3` new Rope nodes),
       capping the complete lossless `(HistoryDAG, QueryTrace)` complexity at
       `≤ 52 * (n + u) * bitWidth (n + u + 2)` bits (for `1 ≤ n + u`).
    3. Therefore, pure Shannon counting hits an unconditional `O(u)` ceiling, pure
       Kolmogorov/DAG counting hits an unconditional `O(u log u)` ceiling, and ANY
       super-linear `W1` / RAM lower bound `T_RAM = ω(u)` MUST force `ω(1)` computational
       work per emitted verdict bit and unbounded computational work per query (`W_query → ∞`)! -/
theorem theorem_track31e_info_flux_dichotomy_synthesis
    (F : InfoFluxWorkFamily) (c_n C_dag : Nat)
    (hLaws : ObeysS8S10InfoFluxLaws F c_n C_dag) :
    -- (1) Single-collision & u-step verdict ceiling
    ((∀ (M u : Nat) (tr : Fin M → List S8S10Rule),
        (∀ i : Fin M, (tr i).length ≤ u) →
        (∀ i j : Fin M, verdictTranscript (tr i) = verdictTranscript (tr j) → i = j) →
        M < 2 ^ (u + 1) ∧ ∀ H : Nat, 2 ^ H ≤ M → H ≤ u)) ∧
    -- (2) Per-step <= 4 DAG edges & O((n+u) log(n+u+2)) history-DAG complexity
    ((∀ r : S8S10Rule, newRopeNodes r ≤ 3 ∧ newRopeEdges r ≤ 4 ∧ newNetNodes r ≤ 4) ∧
     (∀ (n u M : Nat) (H : Fin M → HistoryDAGTrace n u),
        1 ≤ n + u →
        (∀ i j : Fin M, H i = H j → i = j) →
        M ≤ 2 ^ (52 * (n + u) * bitWidth (n + u + 2)) ∧
        ∀ bits : Nat, 2 ^ bits ≤ M → bits ≤ 52 * (n + u) * bitWidth (n + u + 2))) ∧
    -- (3) Information-Flux vs Computational Hardness Dichotomy
    ((∀ c_v : Nat, (∀ k, F.T_RAM k ≤ c_v * F.H_verdict k) → ¬ IsSuperLinear F.T_RAM F.u) ∧
     (∀ c_d : Nat, (∀ k, F.T_RAM k ≤ c_d * F.K_dag k) → ¬ IsSuperNLogN F.T_RAM F.u) ∧
     (IsSuperLinear F.T_RAM F.u →
       IsSuperLinear F.T_RAM F.H_verdict ∧
       (∀ c_q : Nat, (∀ k, F.Q k ≤ F.u k) →
         (∀ k, F.T_RAM k ≤ c_q * (F.Q k * F.W_query k)) →
         IsUnbounded F.W_query)) ∧
     (IsSuperNLogN F.T_RAM F.u → IsSuperLinear F.T_RAM F.K_dag)) := by
  have h1 := theorem_single_collision_at_most_one_bit.2.2.1
  have h2 := theorem_history_creation_entropy_per_step
  have h3 := theorem_info_flux_vs_computational_hardness_dichotomy F c_n C_dag hLaws
  refine ⟨h1, ⟨h2.1.1, ?_⟩, ⟨?_, ?_, h3.2.2.1, h3.2.2.2⟩⟩
  · intro n u M H hpos hinj
    exact (h2.2 n u M H hinj).2.2 hpos
  · intro c_v hT; exact (h3.1 c_v hT).2
  · intro c_d hT; exact (h3.2.1 c_d hT).2

end S8S10.UTLCInfoPerStepDichotomy
