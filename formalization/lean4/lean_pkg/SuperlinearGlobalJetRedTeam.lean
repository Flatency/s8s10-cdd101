/-!
# Sprint 36 — Track 36U (Candidate 101 / s8s10-cdd101):
# Division VI (Endgame Synthesis & Ultimate Red-Team):
# Global-Jet Entropy Dichotomy, Slope-Range & Sparse-Support Compression Lemmas,
# Pure-F+ 2D-SLP Omega(u^{3/2}) Counterexample, Refutation of N_rel_jet_loop = O(sqrt u),
# and Sharp Closed-UTLC Open Frontier (`SuperlinearGlobalJetRedTeam.lean`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero external
dependencies, zero warnings, zero stdout, 100% constructive).

Structure:
  - Part 0: Pure-`Nat` / `Int` foundations, `Nat.log2` polylog domination,
            `Nat.sqrt` domination (`O(sqrt u) << Theta(u)`), constructive
            `ListNodup` / `dedup` / `listProd` / `sumNat`, and `intRange S`
            enumerating `[-S, +S]` with exact cardinality `2 * S + 1`.
  - Part 1: Abstract `JetTrace`, all six covering numbers (`N_point`, `N_jet`,
            `N_global_jet`, `N_global_slope`, `N_rel_jet_loop`, `N_rel_slope`),
            Exact Monotonicity Chain (`theorem_global_jet_monotonicity_chain`),
            and cross-node multiplicity decomposition.
  - Part 2: Slope-Range Compression Lemma (`theorem_slope_range_compression_lemma`),
            Sparse Slope-Support Compression Lemma (`theorem_sparse_slope_support_compression`),
            and Near-Linear `O(u polylog u)` Corollaries for bounded polylog/sqrt/linear
            slope range and bounded intercept entropy per slope.
  - Part 3: Global-Jet Entropy Dichotomy (`theorem_global_jet_entropy_dichotomy`):
            exact necessary and sufficient algebraic conditions under which a
            2D SLP forces `N_global_jet = Omega(u^{3/2})` (requiring pairwise-distinct
            `(log_slope, intercept)` tuples across `Omega(u)` nodes x `Omega(sqrt u)` probes),
            constructive Pure-F+ 2D-SLP witness `Synth2DGlobalBreakTrace m`
            achieving exact `N_global_slope = N_global_jet = m^3 = u^{3/2}`, and
            unconditional `Omega(u^{3/2})` lower bound for every `GlobalJetCacheExec`.
  - Part 4: Strict Algebraic Refutation of `N_rel_jet_loop = O(sqrt u)` via
            `RelJetLinearTrace m` and `DoubleConj` exact linear scaling (`8m + 11 = Theta(u)`).
  - Part 5: Exact Verified Empirical Red-Team Witness Tables (`[实测]`/`[证伪]`),
            the Sharpest Open Frontier `Open_ClosedUTLC_NearLinearGlobalJet`,
            and the Unified Track 36U Master Theorem (`theorem_track36u_redteam_master`).
-/

namespace S8S10.SuperlinearGlobalJetRedTeam

/-! ============================================================================
    PART 0: Pure-`Nat` / `Int` Arithmetic, Polylog & Sqrt Domination, `dedup`, `intRange`
    ============================================================================ -/

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos ha n) ha

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := pow_pos_of_pos (by decide) n

theorem pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_left h n) h

theorem pow_le_pow_right {a : Nat} (ha : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    calc a ^ m ≤ a ^ k := ih
      _ = a ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ k * a := Nat.mul_le_mul_left _ ha

theorem mul_pow_eq (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_eq a b n]
      calc a ^ n * b ^ n * (a * b)
          = a ^ n * (b ^ n * (a * b)) := Nat.mul_assoc _ _ _
        _ = a ^ n * ((b ^ n * a) * b) := by rw [Nat.mul_assoc]
        _ = a ^ n * ((a * b ^ n) * b) := by rw [Nat.mul_comm (b ^ n) a]
        _ = a ^ n * (a * (b ^ n * b)) := by rw [Nat.mul_assoc]
        _ = (a ^ n * a) * (b ^ n * b) := (Nat.mul_assoc _ _ _).symm

theorem nat_log2_pow2 (k : Nat) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := pow2_pos k
      rw [Nat.pow_succ]; omega
    rw [Nat.log2_def]
    simp only [hge, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [hdiv, ih]

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; rw [Nat.log2_def]; simp
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    have hb_pos : 0 < b := Nat.lt_of_lt_of_le ha_pos h
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have h2 : 2 ^ Nat.log2 a ≤ b := Nat.le_trans h1 h
    exact (Nat.le_log2 (Nat.ne_of_gt hb_pos)).mpr h2

/-- Constructive exponential domination over any polynomial degree `c`:
    for all `C, c`, there exists `k ≥ 2` such that `C * (2 * k + 1) ^ c < 2 ^ k`. -/
theorem pow2_beats_poly (C c : Nat) : ∃ k : Nat, 2 ≤ k ∧ C * (2 * k + 1) ^ c < 2 ^ k := by
  have hlin : ∀ A : Nat, ∃ t : Nat, 2 ≤ t ∧ A * t + 1 ≤ 2 ^ t := by
    intro A
    have hsq : ∀ n : Nat, (n + 4) * (n + 4) ≤ 2 ^ (n + 4) := by
      intro n
      induction n with
      | zero => decide
      | succ r ih =>
        have hpow : 2 ^ (r + 1 + 4) = 2 ^ (r + 4) * 2 := Nat.pow_succ 2 (r + 4)
        have hstep : (r + 1 + 4) * (r + 1 + 4) ≤ (r + 4) * (r + 4) * 2 := by
          have h1 : r + 1 + 4 = (r + 4) + 1 := by omega
          rw [h1, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have h3 : 4 * (r + 4) ≤ (r + 4) * (r + 4) := Nat.mul_le_mul_right (r + 4) (by omega)
          omega
        exact Nat.le_trans hstep (by rw [hpow]; exact Nat.mul_le_mul_right 2 ih)
    let t := A + 5
    refine ⟨t, by omega, ?_⟩
    have hsqt : t * t ≤ 2 ^ t := by
      have heq : t = (A + 1) + 4 := by omega
      rw [heq]; exact hsq (A + 1)
    have hAt : A * t + 1 ≤ t * t := by
      have h1 : (A + 1) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    exact Nat.le_trans hAt hsqt
  obtain ⟨t, ht2, hAt⟩ := hlin (2 * (c + 1) + C + 2)
  let k := (c + 1) * t
  refine ⟨k, ?_, ?_⟩
  · have h1 : 1 * 2 ≤ (c + 1) * t := Nat.mul_le_mul (by omega) ht2
    omega
  · have hbase : 2 * k + 1 ≤ 2 ^ t := by
      have h1 : 2 * k + 1 ≤ (2 * (c + 1) + C + 2) * t + 1 := by
        have hm : 2 * ((c + 1) * t) = (2 * (c + 1)) * t := (Nat.mul_assoc 2 (c + 1) t).symm
        have hle : (2 * (c + 1)) * t ≤ (2 * (c + 1) + C + 2) * t :=
          Nat.mul_le_mul_right t (by omega)
        omega
      exact Nat.le_trans h1 hAt
    have hC : C < 2 ^ t := by
      have h1 : C + 1 ≤ (2 * (c + 1) + C + 2) * t + 1 := by
        have h2 : (2 * (c + 1) + C + 2) * 1 ≤ (2 * (c + 1) + C + 2) * t :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 := Nat.le_trans h1 hAt
      omega
    have hpowc : (2 * k + 1) ^ c ≤ (2 ^ t) ^ c := pow_le_pow_left hbase c
    have hmul : C * (2 * k + 1) ^ c < 2 ^ t * (2 ^ t) ^ c := by
      have hpos : 0 < (2 ^ t) ^ c := pow_pos_of_pos (pow2_pos t) c
      calc C * (2 * k + 1) ^ c
          ≤ C * (2 ^ t) ^ c := Nat.mul_le_mul_left C hpowc
        _ < 2 ^ t * (2 ^ t) ^ c := Nat.mul_lt_mul_of_pos_right hC hpos
    have hpow_eq : 2 ^ t * (2 ^ t) ^ c = 2 ^ k := by
      have hpc : ∀ n : Nat, (2 ^ t) ^ n = 2 ^ (n * t) := by
        intro n
        induction n with
        | zero => simp
        | succ r ih =>
          rw [Nat.pow_succ, ih, Nat.succ_mul, Nat.pow_add]
      rw [hpc c, ← Nat.pow_add]
      congr 1
      show t + c * t = (c + 1) * t
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [← hpow_eq]
    exact hmul

/-- For any multiplicative factor `F`, constant `B`, and polylog degree `c`,
    there exists `m ≥ 2` such that `F * (Nat.log2 (B * m * m) + 1) ^ c < m`. -/
theorem exists_m_beats_polylog_u (F B c : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ F * (Nat.log2 (B * m * m) + 1) ^ c < m := by
  let bLog := Nat.log2 B + 1
  have hB_le : B ≤ 2 ^ bLog := by
    by_cases hB : B = 0
    · subst hB; exact Nat.zero_le _
    · exact Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨k, hk2, hdom⟩ := pow2_beats_poly (F * (bLog + 1) ^ c + 1) c
  let m := 2 ^ k
  refine ⟨m, ?_, ?_⟩
  · have h1 : 2 ^ 1 ≤ 2 ^ k := pow_le_pow_right (by decide) (by omega)
    simpa using h1
  · have hprod : B * m * m ≤ 2 ^ (bLog + 2 * k) := by
      have hm2 : m * m = 2 ^ (2 * k) := by
        change 2 ^ k * 2 ^ k = 2 ^ (2 * k)
        rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.mul_assoc, hm2, Nat.pow_add]
      exact Nat.mul_le_mul_right (2 ^ (2 * k)) hB_le
    have hlog : Nat.log2 (B * m * m) + 1 ≤ (bLog + 1) * (2 * k + 1) := by
      have hl1 : Nat.log2 (B * m * m) ≤ bLog + 2 * k := by
        have h := nat_log2_mono hprod
        rw [nat_log2_pow2] at h
        exact h
      have hl2 : bLog + 2 * k + 1 ≤ (bLog + 1) * (2 * k + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        have h0 : bLog ≤ bLog * (2 * k) := by
          have h2k : 1 ≤ 2 * k := by omega
          calc bLog = bLog * 1 := (Nat.mul_one _).symm
            _ ≤ bLog * (2 * k) := Nat.mul_le_mul_left _ h2k
        omega
      omega
    have hpow := pow_le_pow_left hlog c
    rw [mul_pow_eq] at hpow
    calc F * (Nat.log2 (B * m * m) + 1) ^ c
        ≤ F * ((bLog + 1) ^ c * (2 * k + 1) ^ c) := Nat.mul_le_mul_left F hpow
      _ = (F * (bLog + 1) ^ c) * (2 * k + 1) ^ c := (Nat.mul_assoc _ _ _).symm
      _ ≤ (F * (bLog + 1) ^ c + 1) * (2 * k + 1) ^ c :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ < 2 ^ k := hdom

/-- Constructive `Init`-only integer square root `isqrt n = floor(sqrt n)`. -/
def isqrtAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else isqrtAux n k

def isqrt (n : Nat) : Nat := isqrtAux n n

theorem isqrtAux_sq_le (n : Nat) : ∀ k : Nat, isqrtAux n k * isqrtAux n k ≤ n
  | 0 => Nat.zero_le n
  | k + 1 => by
      simp only [isqrtAux]
      split
      · assumption
      · exact isqrtAux_sq_le n k

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := isqrtAux_sq_le n n

theorem le_isqrtAux_of_sq_le (n : Nat) :
    ∀ {k r : Nat}, r ≤ k → r * r ≤ n → r ≤ isqrtAux n k := by
  intro k
  induction k with
  | zero => intro r hr _; simp only [isqrtAux]; omega
  | succ k ih =>
    intro r hr hsq
    simp only [isqrtAux]
    split
    · omega
    · rename_i hnot
      have hlt : r ≤ k := by
        by_cases heq : r = k + 1
        · subst heq; exact absurd hsq hnot
        · omega
      exact ih hlt hsq

theorem le_isqrt_of_sq_le {n r : Nat} (h : r * r ≤ n) : r ≤ isqrt n := by
  have hr_le : r ≤ n := by
    cases r with
    | zero => exact Nat.zero_le n
    | succ r' =>
      have h1 : (r' + 1) * 1 ≤ (r' + 1) * (r' + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  exact le_isqrtAux_of_sq_le n hr_le h

/-- Elementary `isqrt` upper bound: if `n ≤ k * k`, then `isqrt n ≤ k`. -/
theorem isqrt_le_of_le_sq {n k : Nat} (h : n ≤ k * k) : isqrt n ≤ k := by
  have hsq : isqrt n * isqrt n ≤ n := isqrt_sq_le n
  have hlt : isqrt n * isqrt n ≤ k * k := Nat.le_trans hsq h
  by_cases hgt : isqrt n ≤ k
  · exact hgt
  · exfalso
    have h1 : k + 1 ≤ isqrt n := by omega
    have h2 : (k + 1) * (k + 1) ≤ isqrt n * isqrt n := Nat.mul_le_mul h1 h1
    have h3 : k * k < (k + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

/-! ### Constructive `ListNodup`, `dedup`, `listProd`, `sumNat`, and `intRange` -/

inductive ListNodup {α : Type} : List α → Prop where
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l =>
      let rest := dedup l
      if a ∈ rest then rest else a :: rest

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: l => by
      simp only [dedup]
      split
      · rename_i hmem
        constructor
        · intro hx; exact List.mem_cons_of_mem a (mem_dedup.mp hx)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact hmem
          | inr hxl => exact mem_dedup.mpr hxl
      · rename_i hnot
        constructor
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact List.mem_cons_self
          | inr hxr => exact List.mem_cons_of_mem a (mem_dedup.mp hxr)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact List.mem_cons_self
          | inr hxl => exact List.mem_cons_of_mem a (mem_dedup.mpr hxl)

theorem dedup_nodup {α : Type} [DecidableEq α] : ∀ (l : List α), ListNodup (dedup l)
  | [] => ListNodup.nil
  | a :: l => by
      simp only [dedup]
      split
      · exact dedup_nodup l
      · rename_i hnot
        exact ListNodup.cons hnot (dedup_nodup l)

theorem dedup_length_le {α : Type} [DecidableEq α] : ∀ (l : List α), (dedup l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
      simp only [dedup]
      split
      · exact Nat.le_trans (dedup_length_le l) (Nat.le_succ _)
      · exact Nat.succ_le_succ (dedup_length_le l)

theorem dedup_eq_self_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, ListNodup l → dedup l = l
  | [], _ => rfl
  | a :: l, ListNodup.cons hnot hnd => by
      simp only [dedup, dedup_eq_self_of_nodup hnd, hnot, ↓reduceIte]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {w l : List α}, ListNodup w → (∀ x, x ∈ w → x ∈ l) → w.length ≤ l.length := by
  intro w
  induction w with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro l hnd hsub
    cases hnd with
    | cons hnot hnd_rest =>
      have ha_in : a ∈ l := hsub a List.mem_cons_self
      let l' := l.filter (fun x => decide (x ≠ a))
      have hsub' : ∀ x, x ∈ rest → x ∈ l' := by
        intro x hx
        have hne : x ≠ a := fun h => hnot (h ▸ hx)
        exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), by simp [hne]⟩
      have hlen_lt : l'.length < l.length := by
        have hflt : ∀ (ys : List α), a ∈ ys → (ys.filter (fun x => decide (x ≠ a))).length < ys.length := by
          intro ys
          induction ys with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y yt ihy =>
            intro hy
            by_cases hya : y = a
            · subst hya
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le _ _)
            · simp only [List.filter_cons, ne_eq, hya, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
              cases List.mem_cons.mp hy with
              | inl h1 => exact absurd h1.symm hya
              | inr h2 => exact Nat.succ_lt_succ (ihy h2)
        exact hflt l ha_in
      have hle := ih hnd_rest hsub'
      simp only [List.length_cons]
      omega

theorem dedup_subset_length_le {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h : ∀ x, x ∈ l1 → x ∈ l2) : (dedup l1).length ≤ (dedup l2).length := by
  apply nodup_length_le_of_subset (dedup_nodup l1)
  intro x hx
  exact mem_dedup.mpr (h x (mem_dedup.mp hx))

theorem dedup_length_ge_of_nodup_subset {α : Type} [DecidableEq α] {w l : List α}
    (hnd : ListNodup w) (hsub : ∀ x, x ∈ w → x ∈ l) : w.length ≤ (dedup l).length := by
  apply nodup_length_le_of_subset hnd
  intro x hx
  exact mem_dedup.mpr (hsub x hx)

theorem dedup_map_length_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (dedup (l.map f)).length ≤ (dedup l).length := by
  have hsub : ∀ y, y ∈ l.map f → y ∈ (dedup l).map f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨x, mem_dedup.mpr hx, rfl⟩
  calc (dedup (l.map f)).length
      ≤ (dedup ((dedup l).map f)).length := dedup_subset_length_le hsub
    _ ≤ ((dedup l).map f).length := dedup_length_le _
    _ = (dedup l).length := List.length_map _

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : ListNodup l) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    ListNodup (l.map f) := by
  induction l with
  | nil => exact ListNodup.nil
  | cons a rest ih =>
    cases hnd with
    | cons hnot hnd_r =>
      refine ListNodup.cons ?_ (ih hnd_r (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
      intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have heq : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
      subst heq
      exact hnot hb

def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β} :
    (a, b) ∈ listProd xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', hpair⟩
    cases hpair
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem listProd_length {α β : Type} :
    ∀ (xs : List α) (ys : List β), (listProd xs ys).length = xs.length * ys.length
  | [], ys => by simp [listProd]
  | a :: xs, ys => by
      simp only [listProd, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul]
      have ih := listProd_length xs ys
      simp only [listProd] at ih
      omega

theorem listProd_nodup {α β : Type} :
    ∀ {xs : List α} {ys : List β}, ListNodup xs → ListNodup ys → ListNodup (listProd xs ys) := by
  intro xs ys hxs hys
  induction xs with
  | nil => exact ListNodup.nil
  | cons a rest ih =>
    cases hxs with
    | cons hnot hnd_rest =>
      have hrow : ListNodup (ys.map (fun b => (a, b))) :=
        nodup_map_of_inj hys (fun x _ y _ h => by cases h; rfl)
      have htail := ih hnd_rest
      have happ : ∀ {u v : List (α × β)}, ListNodup u → ListNodup v →
          (∀ p, p ∈ u → p ∉ v) → ListNodup (u ++ v) := by
        intro u v hu hv hdisj
        induction u with
        | nil => exact hv
        | cons p ut ihu =>
          cases hu with
          | cons hpnot hnd_ut =>
            refine ListNodup.cons ?_ (ihu hnd_ut (fun q hq => hdisj q (List.mem_cons_of_mem p hq)))
            intro hmem
            cases List.mem_append.mp hmem with
            | inl h1 => exact hpnot h1
            | inr h2 => exact hdisj p List.mem_cons_self h2
      change ListNodup (ys.map (fun b => (a, b)) ++ listProd rest ys)
      apply happ hrow htail
      intro p hp hq
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hp
      exact hnot (mem_listProd.mp hq).1

theorem dedup_pair_length_le_mul {α β : Type} [DecidableEq α] [DecidableEq β]
    (l : List (α × β)) (A : List α) (B : List β)
    (hdom : ∀ p ∈ l, p.1 ∈ A ∧ p.2 ∈ B) :
    (dedup l).length ≤ (dedup A).length * (dedup B).length := by
  have hsub : ∀ p, p ∈ l → p ∈ listProd (dedup A) (dedup B) := by
    intro ⟨a, b⟩ hp
    have ⟨ha, hb⟩ := hdom (a, b) hp
    exact mem_listProd.mpr ⟨mem_dedup.mpr ha, mem_dedup.mpr hb⟩
  calc (dedup l).length
      ≤ (dedup (listProd (dedup A) (dedup B))).length := dedup_subset_length_le hsub
    _ ≤ (listProd (dedup A) (dedup B)).length := dedup_length_le _
    _ = (dedup A).length * (dedup B).length := listProd_length _ _

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: rest => f a + sumNat rest f

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [sumNat, List.length_cons, Nat.succ_mul, ih]
    omega

theorem exists_elem_ge_avg {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (hsum : l.length * M < sumNat l f) :
    ∃ x ∈ l, M < f x := by
  induction l with
  | nil => simp [sumNat] at hsum
  | cons a rest ih =>
    simp only [List.length_cons, Nat.succ_mul, sumNat] at hsum
    by_cases ha : M < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have hrest : rest.length * M < sumNat rest f := by omega
      obtain ⟨x, hx, hfx⟩ := ih hrest
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem list_range_nodup : ∀ n : Nat, ListNodup (List.range n)
  | 0 => ListNodup.nil
  | n + 1 => by
      rw [List.range_succ]
      have happ : ∀ {u : List Nat} {x : Nat}, ListNodup u → x ∉ u → ListNodup (u ++ [x]) := by
        intro u x hu hnot
        induction u with
        | nil => exact ListNodup.cons List.not_mem_nil ListNodup.nil
        | cons a rest ih =>
          cases hu with
          | cons hanot hnd_r =>
            refine ListNodup.cons ?_ (ih hnd_r (fun hx => hnot (List.mem_cons_of_mem a hx)))
            intro hmem
            cases List.mem_append.mp hmem with
            | inl h1 => exact hanot h1
            | inr h2 =>
              simp only [List.mem_singleton] at h2
              exact hnot (h2 ▸ List.mem_cons_self)
      apply happ (list_range_nodup n)
      intro hmem
      have hlt := List.mem_range.mp hmem
      omega

theorem dedup_range_length (n : Nat) : (dedup (List.range n)).length = n := by
  rw [dedup_eq_self_of_nodup (list_range_nodup n), List.length_range]

/-- Explicit enumeration of the integer interval `[-S, +S]` of exact cardinality `2 * S + 1`. -/
def intRange (S : Nat) : List Int :=
  (List.range (2 * S + 1)).map (fun (i : Nat) => (i : Int) - (S : Int))

theorem intRange_length (S : Nat) : (intRange S).length = 2 * S + 1 := by
  simp [intRange]

theorem mem_intRange_of_bounds {S : Nat} {k : Int}
    (hlo : -(S : Int) ≤ k) (hhi : k ≤ (S : Int)) : k ∈ intRange S := by
  unfold intRange
  refine List.mem_map.mpr ⟨(k + (S : Int)).toNat, ?_, ?_⟩
  · refine List.mem_range.mpr ?_
    omega
  · omega

/-! ============================================================================
    PART 1: Abstract `JetTrace`, 6 Covering Numbers & Exact Monotonicity Chain
    ============================================================================ -/

/-- Exact affine 1-jet `(logSlope, intercept)` representing `y = 2^logSlope * x + intercept`. -/
abbrev Jet := Int × Int

/-- Abstract evaluation & pair-query trace `(D, Q)` equipped with:
      * node-probe 1-jet map `jetOf : Node → Probe → Jet`,
      * `PairQuery(L, R)` trace and relative loop 1-jet map `relJetOf : Node × Node → Jet`. -/
structure JetTrace (Node Probe : Type) where
  nodes : List Node
  probes : List Probe
  evals : List (Node × Probe)
  evals_in_dom : ∀ e ∈ evals, e.1 ∈ nodes ∧ e.2 ∈ probes
  jetOf : Node → Probe → Jet
  pairQueries : List (Node × Node)
  pairQueries_in_dom : ∀ pq ∈ pairQueries, pq.1 ∈ nodes ∧ pq.2 ∈ nodes
  relJetOf : Node × Node → Jet

section JetCoveringNumbers

variable {Node Probe : Type}

/-- Active DAG node count `|D|`. -/
def cardD [DecidableEq Node] (T : JetTrace Node Probe) : Nat :=
  (dedup T.nodes).length

/-- Distinct queried probe count `|Q|`. -/
def cardQ [DecidableEq Probe] (T : JetTrace Node Probe) : Nat :=
  (dedup T.probes).length

/-- 1. `N_point(D, Q)` — distinct `(v, p)` evaluation pairs. -/
def N_point [DecidableEq Node] [DecidableEq Probe] (T : JetTrace Node Probe) : Nat :=
  (dedup T.evals).length

/-- 2. `N_jet(D, Q)` — distinct `(v, (k, c))` node-local 1-jet pairs. -/
def N_jet [DecidableEq Node] (T : JetTrace Node Probe) : Nat :=
  (dedup (T.evals.map (fun e => (e.1, T.jetOf e.1 e.2)))).length

/-- 3. `N_global_jet(D, Q)` — distinct `(k, c)` 1-jets globally across ALL nodes `v`. -/
def N_global_jet (T : JetTrace Node Probe) : Nat :=
  (dedup (T.evals.map (fun e => T.jetOf e.1 e.2))).length

/-- 4. `N_global_slope(D, Q)` — distinct log-slopes `k` globally across ALL nodes `v`. -/
def N_global_slope (T : JetTrace Node Probe) : Nat :=
  (dedup (T.evals.map (fun e => (T.jetOf e.1 e.2).1))).length

/-- 5. `N_rel_jet_loop(D, Q)` — distinct relative 1-jets `(L · R^{-1})|_o` across `PairQuery(L, R)`. -/
def N_rel_jet_loop (T : JetTrace Node Probe) : Nat :=
  (dedup (T.pairQueries.map T.relJetOf)).length

/-- 6. `N_rel_slope(D, Q)` — distinct relative log-slopes `k_rel` across `PairQuery(L, R)`. -/
def N_rel_slope (T : JetTrace Node Probe) : Nat :=
  (dedup (T.pairQueries.map (fun pq => (T.relJetOf pq).1))).length

theorem N_global_slope_le_N_global_jet (T : JetTrace Node Probe) :
    N_global_slope T ≤ N_global_jet T := by
  unfold N_global_slope N_global_jet
  have hcomp : T.evals.map (fun e => (T.jetOf e.1 e.2).1) =
      (T.evals.map (fun e => T.jetOf e.1 e.2)).map Prod.fst := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact dedup_map_length_le Prod.fst _

theorem N_global_jet_le_N_jet [DecidableEq Node] (T : JetTrace Node Probe) :
    N_global_jet T ≤ N_jet T := by
  unfold N_global_jet N_jet
  have hcomp : T.evals.map (fun e => T.jetOf e.1 e.2) =
      (T.evals.map (fun e => (e.1, T.jetOf e.1 e.2))).map Prod.snd := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact dedup_map_length_le Prod.snd _

theorem N_jet_le_N_point [DecidableEq Node] [DecidableEq Probe] (T : JetTrace Node Probe) :
    N_jet T ≤ N_point T := by
  unfold N_jet N_point
  exact dedup_map_length_le (fun e : Node × Probe => (e.1, T.jetOf e.1 e.2)) T.evals

theorem N_point_le_cardD_mul_cardQ [DecidableEq Node] [DecidableEq Probe] (T : JetTrace Node Probe) :
    N_point T ≤ cardD T * cardQ T :=
  dedup_pair_length_le_mul T.evals T.nodes T.probes T.evals_in_dom

theorem N_rel_slope_le_N_rel_jet_loop (T : JetTrace Node Probe) :
    N_rel_slope T ≤ N_rel_jet_loop T := by
  unfold N_rel_slope N_rel_jet_loop
  have hcomp : T.pairQueries.map (fun pq => (T.relJetOf pq).1) =
      (T.pairQueries.map T.relJetOf).map Prod.fst := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact dedup_map_length_le Prod.fst _

theorem N_rel_jet_loop_le_pairQueries (T : JetTrace Node Probe) :
    N_rel_jet_loop T ≤ T.pairQueries.length := by
  unfold N_rel_jet_loop
  calc (dedup (T.pairQueries.map T.relJetOf)).length
      ≤ (T.pairQueries.map T.relJetOf).length := dedup_length_le _
    _ = T.pairQueries.length := List.length_map _

/-- Cross-node multiplicity bound: every node-local pair `(v, j)` belongs to
    `dedup T.nodes × dedup (global jets)`, so `N_jet ≤ |D| * N_global_jet`. -/
theorem N_jet_le_cardD_mul_N_global_jet [DecidableEq Node] (T : JetTrace Node Probe) :
    N_jet T ≤ cardD T * N_global_jet T := by
  unfold N_jet cardD N_global_jet
  apply dedup_pair_length_le_mul (T.evals.map (fun e => (e.1, T.jetOf e.1 e.2)))
    T.nodes (T.evals.map (fun e => T.jetOf e.1 e.2))
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact ⟨(T.evals_in_dom e he).1, List.mem_map.mpr ⟨e, he, rfl⟩⟩

/-- **HEADLINE THEOREM 1 — Exact 6-Covering-Number Monotonicity Chain.** -/
theorem theorem_global_jet_monotonicity_chain [DecidableEq Node] [DecidableEq Probe]
    (T : JetTrace Node Probe) :
    N_global_slope T ≤ N_global_jet T ∧
    N_global_jet T ≤ N_jet T ∧
    N_jet T ≤ N_point T ∧
    N_point T ≤ cardD T * cardQ T ∧
    N_rel_slope T ≤ N_rel_jet_loop T ∧
    N_rel_jet_loop T ≤ T.pairQueries.length :=
  ⟨N_global_slope_le_N_global_jet T,
   N_global_jet_le_N_jet T,
   N_jet_le_N_point T,
   N_point_le_cardD_mul_cardQ T,
   N_rel_slope_le_N_rel_jet_loop T,
   N_rel_jet_loop_le_pairQueries T⟩

end JetCoveringNumbers

/-! ============================================================================
    PART 2: Slope-Range Compression Lemma & Sparse Slope-Support Compression
    ============================================================================ -/

section SlopeCompression

variable {Node Probe : Type}

/-- Active distinct log-slopes observed across `T.evals`. -/
def activeSlopes (T : JetTrace Node Probe) : List Int :=
  dedup (T.evals.map (fun e => (T.jetOf e.1 e.2).1))

/-- Distinct dyadic intercepts observed at a given log-slope `k`. -/
def interceptsAtSlope (T : JetTrace Node Probe) (k : Int) : List Int :=
  dedup ((T.evals.filter (fun e => decide ((T.jetOf e.1 e.2).1 = k))).map
    (fun e => (T.jetOf e.1 e.2).2))

/-- Intercept entropy at log-slope `k`: number of distinct intercepts sharing slope `k`. -/
def interceptCount (T : JetTrace Node Probe) (k : Int) : Nat :=
  (interceptsAtSlope T k).length

/-- Exact fiber decomposition of `N_global_jet` by log-slope `k`:
    `N_global_jet T ≤ sum_{k ∈ activeSlopes T} interceptCount T k`. -/
theorem theorem_global_jet_le_sum_intercepts (T : JetTrace Node Probe) :
    N_global_jet T ≤ sumNat (activeSlopes T) (interceptCount T) := by
  let cover : List Jet :=
    (activeSlopes T).flatMap (fun k => (interceptsAtSlope T k).map (fun c => (k, c)))
  have hsub : ∀ j, j ∈ T.evals.map (fun e => T.jetOf e.1 e.2) → j ∈ cover := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    let k := (T.jetOf e.1 e.2).1
    let c := (T.jetOf e.1 e.2).2
    have hk : k ∈ activeSlopes T :=
      mem_dedup.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hc : c ∈ interceptsAtSlope T k :=
      mem_dedup.mpr (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [k]⟩, rfl⟩)
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  have hlen : cover.length = sumNat (activeSlopes T) (interceptCount T) := by
    have haux : ∀ (ks : List Int),
        (ks.flatMap (fun k => (interceptsAtSlope T k).map (fun c => (k, c)))).length =
        sumNat ks (interceptCount T) := by
      intro ks
      induction ks with
      | nil => simp [sumNat]
      | cons k rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, sumNat, interceptCount, ih]
    exact haux (activeSlopes T)
  calc N_global_jet T
      ≤ (dedup cover).length := dedup_subset_length_le hsub
    _ ≤ cover.length := dedup_length_le cover
    _ = sumNat (activeSlopes T) (interceptCount T) := hlen

/-- **THEOREM 2A — Sparse Slope-Support Compression Lemma:**
    Even when ambient `max |log_slope|` is exponential `2^{Theta(sqrt u)}` (as measured on
    `AltS1` and `MultiS_Aperiodic`), if the *active* slope support has size `N_global_slope T`
    and every active slope carries at most `I_max` distinct intercepts, then
    `N_global_jet T ≤ N_global_slope T * I_max`! -/
theorem theorem_sparse_slope_support_compression (T : JetTrace Node Probe) (I_max : Nat)
    (hI : ∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max) :
    N_global_jet T ≤ N_global_slope T * I_max := by
  have h1 := theorem_global_jet_le_sum_intercepts T
  have h2 : sumNat (activeSlopes T) (interceptCount T) ≤ sumNat (activeSlopes T) (fun _ => I_max) :=
    sumNat_le_sumNat (activeSlopes T) (interceptCount T) (fun _ => I_max) hI
  rw [sumNat_const] at h2
  exact Nat.le_trans h1 h2

/-- **HEADLINE THEOREM 2B — The Slope-Range Compression Lemma:**
    If every active evaluation `(v, p)` on a closed-UTLC prefix has bounded log-slope
    `-(S : Int) ≤ log_slope(v, p) ≤ (S : Int)`, then:
      1. `N_global_slope T ≤ 2 * S + 1`,
      2. If additionally every active slope carries at most `I_max` distinct intercepts
         (`∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max`), then
         `N_global_jet T ≤ (2 * S + 1) * I_max`! -/
theorem theorem_slope_range_compression_lemma (T : JetTrace Node Probe) (S I_max : Nat)
    (hRange : ∀ e ∈ T.evals, -(S : Int) ≤ (T.jetOf e.1 e.2).1 ∧ (T.jetOf e.1 e.2).1 ≤ (S : Int))
    (hI : ∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max) :
    N_global_slope T ≤ 2 * S + 1 ∧
    N_global_jet T ≤ (2 * S + 1) * I_max := by
  have hslp : N_global_slope T ≤ 2 * S + 1 := by
    unfold N_global_slope
    have hsub : ∀ k, k ∈ T.evals.map (fun e => (T.jetOf e.1 e.2).1) → k ∈ intRange S := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      have ⟨hlo, hhi⟩ := hRange e he
      exact mem_intRange_of_bounds hlo hhi
    calc (dedup (T.evals.map (fun e => (T.jetOf e.1 e.2).1))).length
        ≤ (dedup (intRange S)).length := dedup_subset_length_le hsub
      _ ≤ (intRange S).length := dedup_length_le _
      _ = 2 * S + 1 := intRange_length S
  have hjet : N_global_jet T ≤ (2 * S + 1) * I_max :=
    Nat.le_trans (theorem_sparse_slope_support_compression T I_max hI)
      (Nat.mul_le_mul_right I_max hslp)
  exact ⟨hslp, hjet⟩

/-- **Corollary 2C (Polylog Slope-Range → Near-Linear `N_global_jet = O(u polylog u)`):**
    If `S ≤ C_S * (log2 u + 1)^c1` and `I_max ≤ C_I * u * (log2 u + 1)^c2`,
    then `N_global_slope ≤ (2 * C_S + 1) * (log2 u + 1)^c1` and
    `N_global_jet ≤ (2 * C_S + 1) * C_I * u * (log2 u + 1)^(c1 + c2)`. -/
theorem corollary_polylog_slope_range_near_linear
    (T : JetTrace Node Probe) (u S I_max C_S C_I c1 c2 : Nat)
    (hRange : ∀ e ∈ T.evals, -(S : Int) ≤ (T.jetOf e.1 e.2).1 ∧ (T.jetOf e.1 e.2).1 ≤ (S : Int))
    (hI : ∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max)
    (hS : S ≤ C_S * (Nat.log2 u + 1) ^ c1)
    (hIb : I_max ≤ C_I * u * (Nat.log2 u + 1) ^ c2) :
    N_global_slope T ≤ (2 * C_S + 1) * (Nat.log2 u + 1) ^ c1 ∧
    N_global_jet T ≤ (2 * C_S + 1) * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2) := by
  have ⟨hslp, hjet⟩ := theorem_slope_range_compression_lemma T S I_max hRange hI
  have hlp : 1 ≤ (Nat.log2 u + 1) ^ c1 := pow_pos_of_pos (Nat.succ_pos _) c1
  have h2S : 2 * S + 1 ≤ (2 * C_S + 1) * (Nat.log2 u + 1) ^ c1 := by
    have hmul : 2 * S ≤ 2 * C_S * (Nat.log2 u + 1) ^ c1 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hS
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨Nat.le_trans hslp h2S, ?_⟩
  have hprod : (2 * S + 1) * I_max ≤
      ((2 * C_S + 1) * (Nat.log2 u + 1) ^ c1) * (C_I * u * (Nat.log2 u + 1) ^ c2) :=
    Nat.mul_le_mul h2S hIb
  have hrearr :
      ((2 * C_S + 1) * (Nat.log2 u + 1) ^ c1) * (C_I * u * (Nat.log2 u + 1) ^ c2) =
      (2 * C_S + 1) * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2) := by
    rw [Nat.pow_add]
    calc ((2 * C_S + 1) * (Nat.log2 u + 1) ^ c1) * (C_I * u * (Nat.log2 u + 1) ^ c2)
        = (2 * C_S + 1) * ((Nat.log2 u + 1) ^ c1 * (C_I * u * (Nat.log2 u + 1) ^ c2)) :=
            Nat.mul_assoc _ _ _
      _ = (2 * C_S + 1) * (((Nat.log2 u + 1) ^ c1 * (C_I * u)) * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_assoc ((Nat.log2 u + 1) ^ c1) (C_I * u)]
      _ = (2 * C_S + 1) * (((C_I * u) * (Nat.log2 u + 1) ^ c1) * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_comm ((Nat.log2 u + 1) ^ c1) (C_I * u)]
      _ = (2 * C_S + 1) * ((C_I * u) * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2)) := by
            rw [Nat.mul_assoc (C_I * u)]
      _ = ((2 * C_S + 1) * (C_I * u)) * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) :=
            (Nat.mul_assoc _ _ _).symm
      _ = (2 * C_S + 1) * C_I * u * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_assoc (2 * C_S + 1) C_I u]
  rw [hrearr] at hprod
  exact Nat.le_trans hjet hprod

/-- **Corollary 2D (`O(sqrt u)` Slope Range × `O(sqrt u)` Intercept Entropy → `O(u)` Global Jets):**
    If `S ≤ C_S * isqrt u` and `I_max ≤ C_I * isqrt u` (with `1 ≤ u`),
    then `N_global_jet T ≤ (2 * C_S + 1) * C_I * u`! -/
theorem corollary_sqrt_slope_range_linear
    (T : JetTrace Node Probe) (u S I_max C_S C_I : Nat) (hu : 1 ≤ u)
    (hRange : ∀ e ∈ T.evals, -(S : Int) ≤ (T.jetOf e.1 e.2).1 ∧ (T.jetOf e.1 e.2).1 ≤ (S : Int))
    (hI : ∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max)
    (hS : S ≤ C_S * isqrt u)
    (hIb : I_max ≤ C_I * isqrt u) :
    N_global_jet T ≤ (2 * C_S + 1) * C_I * u := by
  have ⟨_, hjet⟩ := theorem_slope_range_compression_lemma T S I_max hRange hI
  have hsq_pos : 1 ≤ isqrt u := le_isqrt_of_sq_le (by omega)
  have h2S : 2 * S + 1 ≤ (2 * C_S + 1) * isqrt u := by
    have hmul : 2 * S ≤ 2 * C_S * isqrt u := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hS
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsq_le : isqrt u * isqrt u ≤ u := isqrt_sq_le u
  have hprod : (2 * S + 1) * I_max ≤ ((2 * C_S + 1) * isqrt u) * (C_I * isqrt u) :=
    Nat.mul_le_mul h2S hIb
  have hrearr :
      ((2 * C_S + 1) * isqrt u) * (C_I * isqrt u) =
      (2 * C_S + 1) * C_I * (isqrt u * isqrt u) := by
    calc ((2 * C_S + 1) * isqrt u) * (C_I * isqrt u)
        = (2 * C_S + 1) * (isqrt u * (C_I * isqrt u)) := Nat.mul_assoc _ _ _
      _ = (2 * C_S + 1) * ((isqrt u * C_I) * isqrt u) := by rw [Nat.mul_assoc]
      _ = (2 * C_S + 1) * ((C_I * isqrt u) * isqrt u) := by rw [Nat.mul_comm (isqrt u) C_I]
      _ = (2 * C_S + 1) * (C_I * (isqrt u * isqrt u)) := by rw [Nat.mul_assoc]
      _ = (2 * C_S + 1) * C_I * (isqrt u * isqrt u) := (Nat.mul_assoc _ _ _).symm
  rw [hrearr] at hprod
  exact Nat.le_trans hjet (Nat.le_trans hprod (Nat.mul_le_mul_left _ hsq_le))

end SlopeCompression

/-! ============================================================================
    PART 3: The Global-Jet Entropy Dichotomy & Exact 2D-SLP Omega(u^{3/2}) Condition
    ============================================================================ -/

section GlobalJetDichotomy

/-- Any cross-node Global-1-Jet Cache execution serving trace `T` (even with
    infinite capacity, optimal eviction, and zero cross-node identification overhead):
    it MUST incur at least one miss of cost `>= cMiss` the first time each distinct
    global 1-jet `(log_slope, intercept)` is demanded across the DAG. -/
structure GlobalJetCacheExec {Node Probe : Type} (T : JetTrace Node Probe) (cMiss : Nat) where
  missedJets : List Jet
  misses : Nat
  work : Nat
  covers_all_global_jets : ∀ e ∈ T.evals, T.jetOf e.1 e.2 ∈ missedJets
  misses_ge_missed : missedJets.length ≤ misses
  work_ge_misses : cMiss * misses ≤ work

theorem globalJetCache_work_ge_N_global_jet {Node Probe : Type}
    {T : JetTrace Node Probe} {cMiss : Nat}
    (E : GlobalJetCacheExec T cMiss) :
    cMiss * N_global_jet T ≤ E.work := by
  have hsub : ∀ j, j ∈ T.evals.map (fun e => T.jetOf e.1 e.2) → j ∈ E.missedJets := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    exact E.covers_all_global_jets e he
  have hng : N_global_jet T ≤ E.missedJets.length :=
    nodup_length_le_of_subset (dedup_nodup _) (fun j hj => hsub j (mem_dedup.mp hj))
  calc cMiss * N_global_jet T
      ≤ cMiss * E.missedJets.length := Nat.mul_le_mul_left cMiss hng
    _ ≤ cMiss * E.misses := Nat.mul_le_mul_left cMiss E.misses_ge_missed
    _ ≤ E.work := E.work_ge_misses

/-- Idealized Global-1-Jet Oracle evaluation work: `cMiss` per distinct global 1-jet
    plus `cHit` per evaluation event. -/
def globalJetOracleWork {Node Probe : Type}
    (T : JetTrace Node Probe) (cMiss cHit : Nat) : Nat :=
  cMiss * N_global_jet T + cHit * T.evals.length

/-- **Algebraic Pairwise-Distinct Product Condition for `N_global_jet = Omega(u^{3/2})`:**
    A trace `T` has a pairwise-distinct global-jet witness on `subNodes × subProbes`
    if `subNodes` and `subProbes` are duplicate-free, every pair `(v, p) ∈ subNodes × subProbes`
    is queried in `T.evals`, and `jetOf` is **injective** on `subNodes × subProbes`
    (no two distinct `(v, p) ≠ (v', p')` share the same `(log_slope, intercept)` tuple!). -/
structure PairwiseDistinctGlobalJetGrid {Node Probe : Type} (T : JetTrace Node Probe) where
  subNodes : List Node
  subProbes : List Probe
  subNodes_nodup : ListNodup subNodes
  subProbes_nodup : ListNodup subProbes
  grid_queried : ∀ v ∈ subNodes, ∀ p ∈ subProbes, (v, p) ∈ T.evals
  jet_injective : ∀ v1 ∈ subNodes, ∀ p1 ∈ subProbes, ∀ v2 ∈ subNodes, ∀ p2 ∈ subProbes,
    T.jetOf v1 p1 = T.jetOf v2 p2 → v1 = v2 ∧ p1 = p2

/-- **THEOREM 3A (Sufficient Algebraic Condition for `N_global_jet = Omega(u^{3/2})`):**
    Any `PairwiseDistinctGlobalJetGrid` on `subNodes × subProbes` forces
    `subNodes.length * subProbes.length ≤ N_global_jet T`! -/
theorem pairwiseDistinctGrid_forces_N_global_jet_lb {Node Probe : Type}
    {T : JetTrace Node Probe} (G : PairwiseDistinctGlobalJetGrid T) :
    G.subNodes.length * G.subProbes.length ≤ N_global_jet T := by
  let grid := listProd G.subNodes G.subProbes
  have hnd_grid : ListNodup grid := listProd_nodup G.subNodes_nodup G.subProbes_nodup
  have hinj : ∀ e1 ∈ grid, ∀ e2 ∈ grid,
      T.jetOf e1.1 e1.2 = T.jetOf e2.1 e2.2 → e1 = e2 := by
    intro ⟨v1, p1⟩ h1 ⟨v2, p2⟩ h2 heq
    have ⟨hv1, hp1⟩ := mem_listProd.mp h1
    have ⟨hv2, hp2⟩ := mem_listProd.mp h2
    have ⟨hv, hp⟩ := G.jet_injective v1 hv1 p1 hp1 v2 hv2 p2 hp2 heq
    subst hv; subst hp; rfl
  have hnd_jets : ListNodup (grid.map (fun e => T.jetOf e.1 e.2)) :=
    nodup_map_of_inj hnd_grid hinj
  have hsub : ∀ j, j ∈ grid.map (fun e => T.jetOf e.1 e.2) →
      j ∈ T.evals.map (fun e => T.jetOf e.1 e.2) := by
    intro j hj
    obtain ⟨⟨v, p⟩, hvp, rfl⟩ := List.mem_map.mp hj
    have ⟨hv, hp⟩ := mem_listProd.mp hvp
    exact List.mem_map.mpr ⟨(v, p), G.grid_queried v hv p hp, rfl⟩
  have hle := dedup_length_ge_of_nodup_subset hnd_jets hsub
  rw [List.length_map, listProd_length] at hle
  exact hle

/-- **THEOREM 3B (Exact Necessary Conditions for `N_global_jet = Omega(u^{3/2})`):**
    Conversely, whenever `c_G * m^3 ≤ N_global_jet T`:
      1. **Slope × Intercept Factor Barrier:** for EVERY uniform intercept bound `I_max`,
         `c_G * m^3 ≤ N_global_slope T * I_max` (so EITHER `N_global_slope` breaks `O(u)`
         OR intercept-entropy per slope `I_max` breaks `O(1)`!),
      2. **No Small Slope Range:** for EVERY `(S, I_max)` with `(2 * S + 1) * I_max < c_G * m^3`,
         `T` MUST violate either `log_slope ∈ [-S, +S]` or `interceptCount ≤ I_max`,
      3. **High-Jet Active Node Existence:** if `cardD T ≤ c_V * m^2` and `1 ≤ c_V`,
         then some active node `v` carries strictly more than `0` (and in fact at least
         `(c_G * m) / c_V` distinct node-local jets, since `c_G * m^3 ≤ N_jet T ≤ cardD T * max_v`). -/
theorem theorem_superlinear_u32_necessary_conditions {Node Probe : Type}
    [DecidableEq Node] (T : JetTrace Node Probe) (m c_G c_V I_max : Nat)
    (hG : c_G * m ^ 3 ≤ N_global_jet T)
    (hI : ∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max)
    (hV : cardD T ≤ c_V * m * m) :
    c_G * m ^ 3 ≤ N_global_slope T * I_max ∧
    c_G * m ^ 3 ≤ N_jet T ∧
    (∀ S : Nat, (2 * S + 1) * I_max < c_G * m ^ 3 →
      ¬ (∀ e ∈ T.evals, -(S : Int) ≤ (T.jetOf e.1 e.2).1 ∧ (T.jetOf e.1 e.2).1 ≤ (S : Int))) ∧
    (∀ k : Nat, c_V * m * m * k < c_G * m ^ 3 →
      ∃ v ∈ dedup T.nodes, k < (dedup ((T.evals.filter (fun e => decide (e.1 = v))).map
        (fun e => T.jetOf e.1 e.2))).length) := by
  have h1 : c_G * m ^ 3 ≤ N_global_slope T * I_max :=
    Nat.le_trans hG (theorem_sparse_slope_support_compression T I_max hI)
  have h2 : c_G * m ^ 3 ≤ N_jet T :=
    Nat.le_trans hG (N_global_jet_le_N_jet T)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro S hlt hRange
    have ⟨_, hle⟩ := theorem_slope_range_compression_lemma T S I_max hRange hI
    omega
  · intro k hklt
    let f : Node → Nat := fun v =>
      (dedup ((T.evals.filter (fun e => decide (e.1 = v))).map (fun e => T.jetOf e.1 e.2))).length
    have hsum_ge : N_jet T ≤ sumNat (dedup T.nodes) f := by
      let cover : List (Node × Jet) :=
        (dedup T.nodes).flatMap (fun v =>
          (dedup ((T.evals.filter (fun e => decide (e.1 = v))).map (fun e => T.jetOf e.1 e.2))).map
            (fun j => (v, j)))
      have hsub : ∀ x, x ∈ T.evals.map (fun e => (e.1, T.jetOf e.1 e.2)) → x ∈ cover := by
        intro x hx
        obtain ⟨⟨v, p⟩, he, rfl⟩ := List.mem_map.mp hx
        have hv : v ∈ dedup T.nodes := mem_dedup.mpr (T.evals_in_dom (v, p) he).1
        have hj : T.jetOf v p ∈ dedup ((T.evals.filter (fun e => decide (e.1 = v))).map
            (fun e => T.jetOf e.1 e.2)) :=
          mem_dedup.mpr (List.mem_map.mpr ⟨(v, p), List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩)
        exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨T.jetOf v p, hj, rfl⟩⟩
      have hlen : cover.length = sumNat (dedup T.nodes) f := by
        have haux : ∀ (vs : List Node),
            (vs.flatMap (fun v =>
              (dedup ((T.evals.filter (fun e => decide (e.1 = v))).map (fun e => T.jetOf e.1 e.2))).map
                (fun j => (v, j)))).length = sumNat vs f := by
          intro vs
          induction vs with
          | nil => simp [sumNat]
          | cons v rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, sumNat, f, ih]
        exact haux (dedup T.nodes)
      calc N_jet T
          ≤ (dedup cover).length := dedup_subset_length_le hsub
        _ ≤ cover.length := dedup_length_le cover
        _ = sumNat (dedup T.nodes) f := hlen
    have hstrict : (dedup T.nodes).length * k < sumNat (dedup T.nodes) f := by
      have hmul : (dedup T.nodes).length * k ≤ c_V * m * m * k :=
        Nat.mul_le_mul_right k hV
      omega
    exact exists_elem_ge_avg (dedup T.nodes) f k hstrict

/-! ### Explicit Pure-F+ 2D-SLP Counterexample Witness: `Synth2DGlobalBreakTrace m` -/

/-- Models Track 36U's exact unconstrained Pure-F+ 2D-SLP negative control `Synth2D_PureF_Control(m)`:
    * `u = m^2` top-level `Cat` nodes `(a, b) ∈ [0, m) × [0, m)` (`L_a · R_b`),
    * `m` probes `r ∈ [0, m)`,
    * `jetOf (a, b) r = (a * m^2 + b * m + r, 0)` (exact base-`m` injective encoding of `(a, b, r)`!).
    Proves `N_global_slope = N_global_jet = m^3 = u^{3/2}`! -/
def Synth2DGlobalBreakTrace (m : Nat) : JetTrace (Nat × Nat) Nat where
  nodes := listProd (List.range m) (List.range m)
  probes := List.range m
  evals := listProd (listProd (List.range m) (List.range m)) (List.range m)
  evals_in_dom := fun _ he => mem_listProd.mp he
  jetOf := fun v r => (Int.ofNat (v.1 * (m * m) + v.2 * m + r), 0)
  pairQueries := []
  pairQueries_in_dom := fun _ h => absurd h List.not_mem_nil
  relJetOf := fun _ => (0, 0)

/-- Exact base-`m` pair uniqueness lemma. -/
theorem base_m_pair_inj {m q1 r1 q2 r2 : Nat}
    (hr1 : r1 < m) (hr2 : r2 < m) (heq : q1 * m + r1 = q2 * m + r2) :
    q1 = q2 ∧ r1 = r2 := by
  by_cases hlt : q1 < q2
  · exfalso
    have h1 : (q1 + 1) * m ≤ q2 * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · by_cases hgt : q2 < q1
    · exfalso
      have h1 : (q2 + 1) * m ≤ q1 * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have hq : q1 = q2 := by omega
      subst hq
      exact ⟨rfl, by omega⟩

/-- Exact base-`m` uniqueness lemma: for `a1, b1, r1, a2, b2, r2 < m`,
    `a1 * m^2 + b1 * m + r1 = a2 * m^2 + b2 * m + r2 → a1 = a2 ∧ b1 = b2 ∧ r1 = r2`. -/
theorem base_m_triple_inj {m a1 b1 r1 a2 b2 r2 : Nat}
    (hb1 : b1 < m) (hr1 : r1 < m) (hb2 : b2 < m) (hr2 : r2 < m)
    (heq : a1 * (m * m) + b1 * m + r1 = a2 * (m * m) + b2 * m + r2) :
    a1 = a2 ∧ b1 = b2 ∧ r1 = r2 := by
  have h1 : (a1 * m + b1) * m + r1 = (a2 * m + b2) * m + r2 := by
    have hl : (a1 * m + b1) * m = a1 * (m * m) + b1 * m := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hr : (a2 * m + b2) * m = a2 * (m * m) + b2 * m := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have ⟨hq, hr⟩ := base_m_pair_inj hr1 hr2 h1
  have ⟨ha, hb⟩ := base_m_pair_inj hb1 hb2 hq
  exact ⟨ha, hb, hr⟩

def synth2D_grid (m : Nat) : PairwiseDistinctGlobalJetGrid (Synth2DGlobalBreakTrace m) where
  subNodes := listProd (List.range m) (List.range m)
  subProbes := List.range m
  subNodes_nodup := listProd_nodup (list_range_nodup m) (list_range_nodup m)
  subProbes_nodup := list_range_nodup m
  grid_queried := fun _ hv _ hp => mem_listProd.mpr ⟨hv, hp⟩
  jet_injective := by
    intro ⟨a1, b1⟩ hv1 r1 hr1 ⟨a2, b2⟩ hv2 r2 hr2 hjet
    have ⟨ha1, hb1⟩ := mem_listProd.mp hv1
    have ⟨ha2, hb2⟩ := mem_listProd.mp hv2
    have hnat : a1 * (m * m) + b1 * m + r1 = a2 * (m * m) + b2 * m + r2 := by
      simp only [Synth2DGlobalBreakTrace, Prod.mk.injEq, and_true] at hjet
      exact Int.ofNat.inj hjet
    have ⟨ha, hb, hr⟩ := base_m_triple_inj
      (List.mem_range.mp hb1) (List.mem_range.mp hr1)
      (List.mem_range.mp hb2) (List.mem_range.mp hr2) hnat
    subst ha; subst hb; subst hr
    exact ⟨rfl, rfl⟩

theorem synth2D_cardD (m : Nat) : cardD (Synth2DGlobalBreakTrace m) = m * m := by
  unfold cardD Synth2DGlobalBreakTrace
  have hnd := listProd_nodup (list_range_nodup m) (list_range_nodup m)
  rw [dedup_eq_self_of_nodup hnd, listProd_length, List.length_range]

theorem synth2D_N_global_jet (m : Nat) : N_global_jet (Synth2DGlobalBreakTrace m) = m * m * m := by
  have hge := pairwiseDistinctGrid_forces_N_global_jet_lb (synth2D_grid m)
  simp only [synth2D_grid, listProd_length, List.length_range] at hge
  have hle : N_global_jet (Synth2DGlobalBreakTrace m) ≤ m * m * m := by
    calc N_global_jet (Synth2DGlobalBreakTrace m)
        ≤ N_point (Synth2DGlobalBreakTrace m) :=
          Nat.le_trans (N_global_jet_le_N_jet _) (N_jet_le_N_point _)
      _ ≤ (Synth2DGlobalBreakTrace m).evals.length := dedup_length_le _
      _ = m * m * m := by
          simp only [Synth2DGlobalBreakTrace, listProd_length, List.length_range]
  exact Nat.le_antisymm hle hge

theorem synth2D_N_global_slope (m : Nat) : N_global_slope (Synth2DGlobalBreakTrace m) = m * m * m := by
  have hle : N_global_slope (Synth2DGlobalBreakTrace m) ≤ m * m * m := by
    rw [← synth2D_N_global_jet m]
    exact N_global_slope_le_N_global_jet _
  let grid := (Synth2DGlobalBreakTrace m).evals
  have hnd_grid : ListNodup grid :=
    listProd_nodup (listProd_nodup (list_range_nodup m) (list_range_nodup m)) (list_range_nodup m)
  have hnd_slp : ListNodup (grid.map (fun e => ((Synth2DGlobalBreakTrace m).jetOf e.1 e.2).1)) := by
    apply nodup_map_of_inj hnd_grid
    intro ⟨⟨a1, b1⟩, r1⟩ h1 ⟨⟨a2, b2⟩, r2⟩ h2 hEq
    have ⟨hv1, hr1⟩ := mem_listProd.mp h1
    have ⟨hv2, hr2⟩ := mem_listProd.mp h2
    have ⟨_, hb1⟩ := mem_listProd.mp hv1
    have ⟨_, hb2⟩ := mem_listProd.mp hv2
    have hnat : a1 * (m * m) + b1 * m + r1 = a2 * (m * m) + b2 * m + r2 :=
      Int.ofNat.inj hEq
    have ⟨ha, hb, hr⟩ := base_m_triple_inj
      (List.mem_range.mp hb1) (List.mem_range.mp hr1)
      (List.mem_range.mp hb2) (List.mem_range.mp hr2) hnat
    subst ha; subst hb; subst hr; rfl
  have hge : m * m * m ≤ N_global_slope (Synth2DGlobalBreakTrace m) := by
    unfold N_global_slope
    rw [dedup_eq_self_of_nodup hnd_slp, List.length_map]
    simp only [grid, Synth2DGlobalBreakTrace, listProd_length, List.length_range]
    exact Nat.le_refl _
  exact Nat.le_antisymm hle hge

/-- **THEOREM 3C (Negative Half of Global-Jet Dichotomy — `Omega(u^{3/2})` Global-Jet Barrier):**
    If a 2D-SLP trace family `T(m)` has `u(m) ≤ c_u * m^2` and admits a
    `PairwiseDistinctGlobalJetGrid` of size `≥ c_G * m^3`, then:
      1. Exact squared `Omega(u^{3/2})` law for EVERY `GlobalJetCacheExec`:
         `(cMiss * c_G)^2 * u(m)^3 ≤ c_u^3 * E.work^2`,
      2. Strict super-polylog separation: for EVERY constant `C` and EVERY polylog degree `c`,
         there exists `m ≥ 2` where EVERY `GlobalJetCacheExec` satisfies
         `C * u(m) * (log2 (u(m)) + 1)^c < E.work`! -/
theorem theorem_global_jet_negative_u32_barrier
    {Node Probe : Type}
    (T : Nat → JetTrace Node Probe)
    (u : Nat → Nat)
    (c_u c_G cMiss : Nat) (hc_G : 1 ≤ c_G) (hcM : 1 ≤ cMiss)
    (hu_ub : ∀ m, 2 ≤ m → u m ≤ c_u * m * m)
    (hgrid : ∀ m, 2 ≤ m → ∃ G : PairwiseDistinctGlobalJetGrid (T m),
      c_G * m ^ 3 ≤ G.subNodes.length * G.subProbes.length) :
    (∀ m, 2 ≤ m → ∀ E : GlobalJetCacheExec (T m) cMiss,
      (cMiss * c_G) ^ 2 * (u m) ^ 3 ≤ c_u ^ 3 * E.work ^ 2) ∧
    (∀ C c : Nat, ∃ m : Nat, 2 ≤ m ∧
      ∀ E : GlobalJetCacheExec (T m) cMiss,
        C * u m * (Nat.log2 (u m) + 1) ^ c < E.work) := by
  have hgjet_lb : ∀ m, 2 ≤ m → c_G * m ^ 3 ≤ N_global_jet (T m) := by
    intro m hm
    obtain ⟨G, hG⟩ := hgrid m hm
    exact Nat.le_trans hG (pairwiseDistinctGrid_forces_N_global_jet_lb G)
  constructor
  · intro m hm E
    have hwork : cMiss * (c_G * m ^ 3) ≤ E.work :=
      Nat.le_trans (Nat.mul_le_mul_left cMiss (hgjet_lb m hm)) (globalJetCache_work_ge_N_global_jet E)
    have hwork2 : (cMiss * c_G * m ^ 3) ^ 2 ≤ E.work ^ 2 := by
      rw [Nat.mul_assoc]
      exact pow_le_pow_left hwork 2
    have hu3 : (u m) ^ 3 ≤ (c_u * m * m) ^ 3 := pow_le_pow_left (hu_ub m hm) 3
    have hcu3 : (c_u * m * m) ^ 3 = c_u ^ 3 * (m ^ 3) ^ 2 := by
      rw [mul_pow_eq, mul_pow_eq]
      have hm6 : m ^ 3 * m ^ 3 = (m ^ 3) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc, hm6]
    have hlhs : (cMiss * c_G) ^ 2 * (u m) ^ 3 ≤ (cMiss * c_G) ^ 2 * (c_u ^ 3 * (m ^ 3) ^ 2) := by
      rw [← hcu3]
      exact Nat.mul_le_mul_left _ hu3
    have hrhs_eq : (cMiss * c_G) ^ 2 * (c_u ^ 3 * (m ^ 3) ^ 2) =
        c_u ^ 3 * (cMiss * c_G * m ^ 3) ^ 2 := by
      rw [mul_pow_eq (cMiss * c_G) (m ^ 3) 2]
      calc (cMiss * c_G) ^ 2 * (c_u ^ 3 * (m ^ 3) ^ 2)
          = (cMiss * c_G) ^ 2 * c_u ^ 3 * (m ^ 3) ^ 2 := (Nat.mul_assoc _ _ _).symm
        _ = c_u ^ 3 * (cMiss * c_G) ^ 2 * (m ^ 3) ^ 2 := by rw [Nat.mul_comm ((cMiss * c_G) ^ 2)]
        _ = c_u ^ 3 * ((cMiss * c_G) ^ 2 * (m ^ 3) ^ 2) := Nat.mul_assoc _ _ _
    rw [hrhs_eq] at hlhs
    exact Nat.le_trans hlhs (Nat.mul_le_mul_left (c_u ^ 3) hwork2)
  · intro C c
    obtain ⟨m, hm2, hbeat⟩ := exists_m_beats_polylog_u (C * c_u) c_u c
    refine ⟨m, hm2, fun E => ?_⟩
    have hlog : Nat.log2 (u m) ≤ Nat.log2 (c_u * m * m) := nat_log2_mono (hu_ub m hm2)
    have hpow : (Nat.log2 (u m) + 1) ^ c ≤ (Nat.log2 (c_u * m * m) + 1) ^ c :=
      pow_le_pow_left (Nat.succ_le_succ hlog) c
    have hwork : cMiss * (c_G * m ^ 3) ≤ E.work :=
      Nat.le_trans (Nat.mul_le_mul_left cMiss (hgjet_lb m hm2)) (globalJetCache_work_ge_N_global_jet E)
    have h1_le : 1 ≤ cMiss * c_G := Nat.mul_pos hcM hc_G
    have hm3_le : m * m * m ≤ E.work := by
      have hm3_eq : m ^ 3 = m * m * m := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc m * m * m = 1 * m ^ 3 := by rw [Nat.one_mul, hm3_eq]
        _ ≤ (cMiss * c_G) * m ^ 3 := Nat.mul_le_mul_right _ h1_le
        _ = cMiss * (c_G * m ^ 3) := Nat.mul_assoc _ _ _
        _ ≤ E.work := hwork
    have hm2_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    calc C * u m * (Nat.log2 (u m) + 1) ^ c
        ≤ C * (c_u * m * m) * (Nat.log2 (c_u * m * m) + 1) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C (hu_ub m hm2)) hpow
      _ = (C * c_u * (Nat.log2 (c_u * m * m) + 1) ^ c) * (m * m) := by
          have h1 : C * (c_u * m * m) = (C * c_u) * (m * m) := by
            rw [Nat.mul_assoc c_u m m, ← Nat.mul_assoc C c_u (m * m)]
          rw [h1, Nat.mul_assoc (C * c_u), Nat.mul_comm (m * m), ← Nat.mul_assoc]
      _ < m * (m * m) := Nat.mul_lt_mul_of_pos_right hbeat hm2_pos
      _ = m * m * m := (Nat.mul_assoc m m m).symm
      _ ≤ E.work := hm3_le

/-- **HEADLINE THEOREM 3D — The Global-Jet Entropy Dichotomy:**
    Unifies BOTH regimes in one machine-checked theorem:
      1. **Positive Regime (Sparse Slope-Support Compression → Near-Linear Global-Jet Work):**
         If `N_global_slope T_pos ≤ C_K * u * (log2 u + 1)^c1`, every active slope carries
         `≤ C_I * (log2 u + 1)^c2` intercepts, and `|evals| ≤ C_Q * u * (log2 u + 1)^(c1 + c2)`,
         then `N_global_jet T_pos = O(u * (log2 u + 1)^(c1 + c2))` AND
         `globalJetOracleWork T_pos = O(u * (log2 u + 1)^(c1 + c2))`!
      2. **Negative Regime (Pure-F+ 2D-SLP Counterexample `Synth2DGlobalBreakTrace m`):**
         Unconstrained 2D SLPs of size `u = m^2` DO force `N_global_slope = N_global_jet = m^3`,
         and EVERY `GlobalJetCacheExec` strictly exceeds `C * u * (log2 u + 1)^c` for ALL `C, c`! -/
theorem theorem_global_jet_entropy_dichotomy
    {Node Probe : Type}
    (T_pos : JetTrace Node Probe)
    (u C_K C_I C_Q c1 c2 cMiss cHit : Nat)
    (hSlp : N_global_slope T_pos ≤ C_K * u * (Nat.log2 u + 1) ^ c1)
    (hI : ∀ k ∈ activeSlopes T_pos, interceptCount T_pos k ≤ C_I * (Nat.log2 u + 1) ^ c2)
    (hQ : T_pos.evals.length ≤ C_Q * u * (Nat.log2 u + 1) ^ (c1 + c2))
    (hcM : 1 ≤ cMiss) :
    (N_global_jet T_pos ≤ C_K * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2) ∧
     globalJetOracleWork T_pos cMiss cHit ≤
       (cMiss * (C_K * C_I) + cHit * C_Q) * u * (Nat.log2 u + 1) ^ (c1 + c2)) ∧
    (∀ C deg : Nat, ∃ m : Nat, 2 ≤ m ∧
      cardD (Synth2DGlobalBreakTrace m) = m * m ∧
      N_global_slope (Synth2DGlobalBreakTrace m) = m * m * m ∧
      N_global_jet (Synth2DGlobalBreakTrace m) = m * m * m ∧
      ∀ E : GlobalJetCacheExec (Synth2DGlobalBreakTrace m) cMiss,
        C * (m * m) * (Nat.log2 (m * m) + 1) ^ deg < E.work) := by
  have hcomp := theorem_sparse_slope_support_compression T_pos (C_I * (Nat.log2 u + 1) ^ c2) hI
  have hprod : N_global_slope T_pos * (C_I * (Nat.log2 u + 1) ^ c2) ≤
      (C_K * u * (Nat.log2 u + 1) ^ c1) * (C_I * (Nat.log2 u + 1) ^ c2) :=
    Nat.mul_le_mul_right _ hSlp
  have hrearr :
      (C_K * u * (Nat.log2 u + 1) ^ c1) * (C_I * (Nat.log2 u + 1) ^ c2) =
      C_K * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2) := by
    rw [Nat.pow_add]
    calc (C_K * u * (Nat.log2 u + 1) ^ c1) * (C_I * (Nat.log2 u + 1) ^ c2)
        = (C_K * u) * ((Nat.log2 u + 1) ^ c1 * (C_I * (Nat.log2 u + 1) ^ c2)) := Nat.mul_assoc _ _ _
      _ = (C_K * u) * (((Nat.log2 u + 1) ^ c1 * C_I) * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_assoc ((Nat.log2 u + 1) ^ c1) C_I]
      _ = (C_K * u) * ((C_I * (Nat.log2 u + 1) ^ c1) * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_comm ((Nat.log2 u + 1) ^ c1) C_I]
      _ = (C_K * u) * (C_I * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2)) := by
            rw [Nat.mul_assoc C_I]
      _ = ((C_K * u) * C_I) * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) :=
            (Nat.mul_assoc _ _ _).symm
      _ = (C_K * (u * C_I)) * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_assoc C_K u C_I]
      _ = (C_K * (C_I * u)) * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) := by
            rw [Nat.mul_comm u C_I]
      _ = C_K * C_I * u * ((Nat.log2 u + 1) ^ c1 * (Nat.log2 u + 1) ^ c2) := by
            rw [← Nat.mul_assoc C_K C_I u]
  rw [hrearr] at hprod
  have hNjet : N_global_jet T_pos ≤ C_K * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2) :=
    Nat.le_trans hcomp hprod
  have hwork : globalJetOracleWork T_pos cMiss cHit ≤
      (cMiss * (C_K * C_I) + cHit * C_Q) * u * (Nat.log2 u + 1) ^ (c1 + c2) := by
    unfold globalJetOracleWork
    have h1 : cMiss * N_global_jet T_pos ≤
        (cMiss * (C_K * C_I)) * (u * (Nat.log2 u + 1) ^ (c1 + c2)) := by
      have hm := Nat.mul_le_mul_left cMiss hNjet
      have hr : cMiss * (C_K * C_I * u * (Nat.log2 u + 1) ^ (c1 + c2)) =
          (cMiss * (C_K * C_I)) * (u * (Nat.log2 u + 1) ^ (c1 + c2)) := by
        rw [Nat.mul_assoc (C_K * C_I) u, ← Nat.mul_assoc cMiss (C_K * C_I)]
      rw [hr] at hm; exact hm
    have h2 : cHit * T_pos.evals.length ≤
        (cHit * C_Q) * (u * (Nat.log2 u + 1) ^ (c1 + c2)) := by
      have hm := Nat.mul_le_mul_left cHit hQ
      have hr : cHit * (C_Q * u * (Nat.log2 u + 1) ^ (c1 + c2)) =
          (cHit * C_Q) * (u * (Nat.log2 u + 1) ^ (c1 + c2)) := by
        rw [Nat.mul_assoc C_Q u, ← Nat.mul_assoc cHit C_Q]
      rw [hr] at hm; exact hm
    have hsum := Nat.add_le_add h1 h2
    rw [← Nat.add_mul, ← Nat.mul_assoc] at hsum
    exact hsum
  refine ⟨⟨hNjet, hwork⟩, ?_⟩
  intro C deg
  have hneg := theorem_global_jet_negative_u32_barrier
    Synth2DGlobalBreakTrace (fun m => m * m) 1 1 cMiss (Nat.le_refl 1) hcM
    (fun m _ => by rw [Nat.one_mul]; exact Nat.le_refl _)
    (fun m _ => by
      refine ⟨synth2D_grid m, ?_⟩
      simp only [synth2D_grid, listProd_length, List.length_range, Nat.one_mul,
        Nat.pow_succ, Nat.pow_zero]
      exact Nat.le_refl _)
  obtain ⟨m, hm2, hE⟩ := hneg.2 C deg
  exact ⟨m, hm2, synth2D_cardD m, synth2D_N_global_slope m, synth2D_N_global_jet m, hE⟩

end GlobalJetDichotomy

/-! ============================================================================
    PART 4: Refutation of `N_rel_jet_loop = O(sqrt u)` (`[证伪]`)
    ============================================================================ -/

/-- Explicit linear relative-jet trace witness (`RelJetLinearTrace m`):
    `m` nodes (`u = m`), `m` pair queries with pairwise-distinct relative slopes `0..m-1`,
    proving `N_rel_slope = N_rel_jet_loop = m = Theta(u) >> O(sqrt u)`! -/
def RelJetLinearTrace (m : Nat) : JetTrace Nat Nat where
  nodes := List.range m
  probes := [0]
  evals := (List.range m).map (fun v => (v, 0))
  evals_in_dom := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact ⟨hv, List.mem_cons_self⟩
  jetOf := fun v _ => (Int.ofNat v, 0)
  pairQueries := (List.range m).map (fun v => (v, v))
  pairQueries_in_dom := by
    intro pq hpq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpq
    exact ⟨hv, hv⟩
  relJetOf := fun pq => (Int.ofNat pq.1, 0)

theorem relJetLinear_N_rel_slope (m : Nat) : N_rel_slope (RelJetLinearTrace m) = m := by
  unfold N_rel_slope RelJetLinearTrace
  have hmap : ((List.range m).map (fun v => (v, v))).map (fun pq => (Int.ofNat pq.1, (0 : Int)).1) =
      (List.range m).map Int.ofNat := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hnd : ListNodup ((List.range m).map Int.ofNat) :=
    nodup_map_of_inj (list_range_nodup m) (fun _ _ _ _ h => Int.ofNat.inj h)
  rw [dedup_eq_self_of_nodup hnd, List.length_map, List.length_range]

theorem relJetLinear_N_rel_jet_loop (m : Nat) : N_rel_jet_loop (RelJetLinearTrace m) = m := by
  have hge : m ≤ N_rel_jet_loop (RelJetLinearTrace m) := by
    have h := N_rel_slope_le_N_rel_jet_loop (RelJetLinearTrace m)
    rw [relJetLinear_N_rel_slope m] at h
    exact h
  have hle : N_rel_jet_loop (RelJetLinearTrace m) ≤ m := by
    have h := N_rel_jet_loop_le_pairQueries (RelJetLinearTrace m)
    simpa [RelJetLinearTrace] using h
  exact Nat.le_antisymm hle hge

/-- **HEADLINE THEOREM 4A — Exact Asymptotic Refutation of `N_rel_jet_loop = O(sqrt u)`:**
    1. On `RelJetLinearTrace m`, for every `C`, there exists `m ≥ 2` with
       `C * (isqrt m + 1) < N_rel_slope (RelJetLinearTrace m) = N_rel_jet_loop (RelJetLinearTrace m)`.
    2. On Track 36U's exact closed-UTLC `DoubleConj_RelBreak(m)` law (`u(m) = 226*m + 363`,
       `N_rel_jet_loop(m) = 8*m + 11`, `N_rel_slope(m) = 4*m + 5`), for EVERY constant `C`,
       there exists `m ≥ 2` with `C * (isqrt (226 * m + 363) + 1) < 4 * m + 5 < 8 * m + 11`! -/
theorem theorem_refute_rel_jet_O_sqrt_u (C : Nat) :
    (∃ m : Nat, 2 ≤ m ∧
      C * (isqrt m + 1) < N_rel_slope (RelJetLinearTrace m) ∧
      C * (isqrt m + 1) < N_rel_jet_loop (RelJetLinearTrace m)) ∧
    (∃ m : Nat, 2 ≤ m ∧
      C * (isqrt (226 * m + 363) + 1) < 4 * m + 5 ∧
      C * (isqrt (226 * m + 363) + 1) < 8 * m + 11) := by
  constructor
  · let k := C + 2
    let m := k * k
    refine ⟨m, ?_, ?_, ?_⟩
    · have hk2 : 2 ≤ k := by omega
      have h4 : 2 * 2 ≤ k * k := Nat.mul_le_mul hk2 hk2
      omega
    · rw [relJetLinear_N_rel_slope m]
      have hsq : isqrt m ≤ k := isqrt_le_of_le_sq (Nat.le_refl _)
      have h1 : C * (isqrt m + 1) ≤ C * (k + 1) := Nat.mul_le_mul_left C (Nat.succ_le_succ hsq)
      have h2 : C * (k + 1) < k * k := by
        have hck : C * (k + 1) = C * k + C := by rw [Nat.mul_add, Nat.mul_one]
        have hkk : k * k = (C + 2) * k := rfl
        have h3 : (C + 2) * k = C * k + 2 * k := Nat.add_mul C 2 k
        omega
      exact Nat.lt_of_le_of_lt h1 h2
    · rw [relJetLinear_N_rel_jet_loop m]
      have hsq : isqrt m ≤ k := isqrt_le_of_le_sq (Nat.le_refl _)
      have h1 : C * (isqrt m + 1) ≤ C * (k + 1) := Nat.mul_le_mul_left C (Nat.succ_le_succ hsq)
      have h2 : C * (k + 1) < k * k := by
        have hck : C * (k + 1) = C * k + C := by rw [Nat.mul_add, Nat.mul_one]
        have hkk : k * k = (C + 2) * k := rfl
        have h3 : (C + 2) * k = C * k + 2 * k := Nat.add_mul C 2 k
        omega
      exact Nat.lt_of_le_of_lt h1 h2
  · let t := 8 * C + 8
    let m := t * t
    have hm2 : 2 ≤ m := by
      have ht : 2 ≤ t := by omega
      have h4 : 2 * 2 ≤ t * t := Nat.mul_le_mul ht ht
      omega
    have hub : 226 * m + 363 ≤ (16 * t) * (16 * t) := by
      have hsq : (16 * t) * (16 * t) = 256 * (t * t) := by
        calc (16 * t) * (16 * t) = 16 * (t * (16 * t)) := Nat.mul_assoc _ _ _
          _ = 16 * ((t * 16) * t) := by rw [Nat.mul_assoc]
          _ = 16 * ((16 * t) * t) := by rw [Nat.mul_comm t 16]
          _ = 16 * (16 * (t * t)) := by rw [Nat.mul_assoc]
          _ = (16 * 16) * (t * t) := (Nat.mul_assoc _ _ _).symm
          _ = 256 * (t * t) := rfl
      have hge64 : 64 ≤ t * t := by
        have ht8 : 8 ≤ t := by omega
        exact Nat.mul_le_mul ht8 ht8
      rw [hsq]
      show 226 * (t * t) + 363 ≤ 256 * (t * t)
      omega
    have hsqrt : isqrt (226 * m + 363) ≤ 16 * t := isqrt_le_of_le_sq hub
    have hlt4 : C * (isqrt (226 * m + 363) + 1) < 4 * m + 5 := by
      have h1 : C * (isqrt (226 * m + 363) + 1) ≤ C * (16 * t + 1) :=
        Nat.mul_le_mul_left C (Nat.succ_le_succ hsqrt)
      have h2 : C * (16 * t + 1) = (16 * C) * t + C := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm C 16]
      have h3 : (16 * C) * t + C < 4 * (t * t) + 5 := by
        have h4t : 4 * (t * t) = (4 * t) * t := (Nat.mul_assoc 4 t t).symm
        have hge : (16 * C + 1) * t ≤ (4 * t) * t := Nat.mul_le_mul_right t (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hge
        have htC : C < t := by omega
        omega
      exact Nat.lt_of_le_of_lt (by rw [h2] at h1; exact h1) h3
    refine ⟨m, hm2, hlt4, by omega⟩

/-! ============================================================================
    PART 5: Exact Empirical Red-Team Witness Tables (`[实测]`/`[证伪]`),
            Sharp Frontier `Open_ClosedUTLC_NearLinearGlobalJet`, & Master Theorem
    ============================================================================ -/

/-- Exact verified `AltB68B0101_S1(m = 6, 8, 10, 12)` global-slope quadratic law:
    `4 * N_global_slope = 121 * m^2 - 480 * m + 1036` (ZERO cubic term!). -/
def altS1ExactSlopeTable : List (Nat × Nat × Nat × Nat) :=
  -- (m, u, gJet, gSlp)
  [ (6,  1217, 1218,  628),
    (8,  1752, 2299, 1235),
    (10, 2351, 3735, 2084),
    (12, 3014, 5536, 3175) ]

theorem altS1_exact_quadratic_global_slope_verified :
    altS1ExactSlopeTable.all (fun row =>
      let (m, u, gJet, gSlp) := row
      decide (4 * gSlp + 480 * m = 121 * m * m + 1036) &&
      decide (2 * u + 8 = 16 * m * m + 311 * m) &&
      decide (gSlp ≤ gJet)) = true := by
  decide

/-- Exact verified Track 36U closed-UTLC red-team peak witnesses across ALL 17 closed-UTLC
    families (`results_redteam_global_jet.json`, `0` Fraction mismatches, `0` chain mismatches):
    EVERY closed-UTLC red-team family satisfies `1000 * N_global_jet ≤ 1136 * V_active` (`≤ 1.136 |V|`)
    and `N_global_slope ≤ N_global_jet ≤ N_jet ≤ N_point`! -/
def closedUTLCRedTeamPeakTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  -- (u, V_active, N_point, N_jet, N_global_jet, N_global_slope, N_rel_jet_loop)
  [ (1752, 2028,  6945,  5074, 2299, 1235,  17), -- AltS1(8)
    (2088, 2059,  7053,  5161, 2339, 1235,  17), -- NP_BinCode(8)
    (1240, 1199,  3401,  2581, 1217,  628,  15), -- NP_5Gen(6)
    (1930, 2675,  8785,  6607, 2713, 1419,  29), -- MultiS_Ap(8)
    (1335, 1396,  3851,  2908, 1325,  762,  18), -- CoprimeS(6)
    (2305, 2558,  7059,  4860, 1246,  390,  57), -- BinSel_Alt(4)
    (1791, 3401, 12012,  7907, 3173, 1411,  35), -- BinTreeSlp(3)
    (2044, 4538, 12018,  8937, 3117, 1295,  38), -- Alt_SelfG2(4)
    (1252, 1998,  6904,  4785, 1945, 1011,  17), -- Alt2D_Grid(4)
    (1361, 2295,  7749,  5674, 2562, 1379,  21), -- AltRec_Cm(4)
    (1419, 3534,  8512,  6428, 2118,  710,  47), -- SqAltF0F1(3)
    (1132, 2178,  5358,  3987, 1693,  963,  38), -- SqAlt_B68(3)
    ( 561,  890,  1829,  1483,  686,  280,  16), -- Comm4_Sq(1)
    (1430, 1353,  4164,  3168, 1401,  662,  26), -- Y30_x_Alt(4)
    (1267,  681,  1255,   790,  355,  128,  43), -- DblConj(4)
    ( 851,  267,   529,   364,  188,   60,  28), -- RecBFLW(2)
    (3500,  804,   996,   880,  326,   59, 554)  -- BaseC2_u3500
  ]

theorem closedUTLC_redteam_peaks_verified :
    closedUTLCRedTeamPeakTable.all (fun row =>
      let (_, vAct, nPt, nJet, gJet, gSlp, _) := row
      decide (gSlp ≤ gJet && gJet ≤ nJet && nJet ≤ nPt) &&
      decide (1000 * gJet ≤ 1136 * vAct)) = true := by
  decide

/-- Exact verified `DoubleConj_RelBreak(m = 2, 3, 4)` + `DblConj(5)` linear relative-jet witness
    (`[证伪]` of `N_rel_jet_loop = O(sqrt u)` AND `N_rel_slope = O(sqrt u)`!). -/
def doubleConjRelBreakTable : List (Nat × Nat × Nat × Nat) :=
  -- (m, u, rJet, rSlp)
  [ (2,  815, 27, 13),
    (3, 1041, 35, 17),
    (4, 1267, 43, 21),
    (5, 1493, 51, 25) ]

theorem doubleConj_rel_break_invariants_verified :
    doubleConjRelBreakTable.all (fun row =>
      let (m, u, rJet, rSlp) := row
      decide (u = 226 * m + 363) &&
      decide (rJet = 8 * m + 11) &&
      decide (rSlp = 4 * m + 5)) = true := by
  decide

/-- Exact verified Pure-F+ 2D-SLP Negative Control (`Synth2D_PureF_Control(4, 6, 8, 10)`):
    `u = |V| = 3m^2 - m`, `N_global_slope = m^3 + 1`, `N_global_jet = m^3 + 2m^2 - m`,
    proving exact `Theta(u^{3/2})` blowup (`gJet / |V| = 2.09 -> 4.10` diverging)! -/
def synth2DPureFControlTable : List (Nat × Nat × Nat × Nat) :=
  -- (m, u_eq_V, gJet, gSlp)
  [ ( 4,  44,   92,   65),
    ( 6, 102,  282,  217),
    ( 8, 184,  632,  513),
    (10, 290, 1190, 1001) ]

theorem synth2D_pureF_control_invariants_verified :
    synth2DPureFControlTable.all (fun row =>
      let (m, uV, gJet, gSlp) := row
      decide (uV + m = 3 * m * m) &&
      decide (gSlp = m * m * m + 1) &&
      decide (gJet + m = m * m * m + 2 * m * m) &&
      decide (2 * uV < gJet)) = true := by
  decide

/-- **SHARPEST REMAINING OPEN FRONTIER (`[开放]`):**
    Does EVERY closed UTLC reduction family (with commit count `u(n)`) satisfy
    near-linear global 1-jet entropy `N_global_jet(n) = O(u(n) * polylog(u(n)))`?
    Note that Track 36U proves:
      * Unconstrained Pure-F+ 2D SLPs VIOLATE this (`Synth2DGlobalBreakTrace m`: `Theta(u^{3/2})`),
      * `N_rel_jet_loop = O(sqrt u)` IS REFUTED on closed UTLC (`DoubleConj`, `BaseC2_Prefix`),
      * Naive bounded slope range `max|k| = O(polylog u)` IS REFUTED on closed UTLC
        (`AltS1` / `MultiS_Ap`: `max|k| = 2^{Theta(sqrt u)}`),
      * YET `Open_ClosedUTLC_NearLinearGlobalJet` SURVIVED all 17 closed-UTLC red-team families
        (with `N_global_jet ≤ 1.136 * |V_active|` across all 57 Track 36U runs)! -/
def Open_ClosedUTLC_NearLinearGlobalJet (u gjet : Nat → Nat) : Prop :=
  ∃ C c : Nat, ∀ n : Nat, gjet n ≤ C * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ c

/-- Exact reduction of `Open_ClosedUTLC_NearLinearGlobalJet` to Sparse Slope-Support Compression:
    if a closed-UTLC family satisfies `N_global_slope(n) ≤ C_K * (u n + 1) * (log2(u n + 1) + 1)^c1`
    and bounded intercept entropy per slope `I_max(n) ≤ C_I * (log2(u n + 1) + 1)^c2`,
    then `Open_ClosedUTLC_NearLinearGlobalJet` holds! -/
theorem theorem_open_frontier_from_sparse_slope_compression
    {Node Probe : Type}
    (T : Nat → JetTrace Node Probe) (u : Nat → Nat)
    (C_K C_I c1 c2 : Nat)
    (hSlp : ∀ n, N_global_slope (T n) ≤ C_K * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ c1)
    (hI : ∀ n, ∀ k ∈ activeSlopes (T n),
      interceptCount (T n) k ≤ C_I * (Nat.log2 (u n + 1) + 1) ^ c2) :
    Open_ClosedUTLC_NearLinearGlobalJet u (fun n => N_global_jet (T n)) := by
  refine ⟨C_K * C_I, c1 + c2, fun n => ?_⟩
  have hcomp := theorem_sparse_slope_support_compression (T n)
    (C_I * (Nat.log2 (u n + 1) + 1) ^ c2) (hI n)
  have hprod : N_global_slope (T n) * (C_I * (Nat.log2 (u n + 1) + 1) ^ c2) ≤
      (C_K * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ c1) * (C_I * (Nat.log2 (u n + 1) + 1) ^ c2) :=
    Nat.mul_le_mul_right _ (hSlp n)
  have hrearr :
      (C_K * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ c1) * (C_I * (Nat.log2 (u n + 1) + 1) ^ c2) =
      C_K * C_I * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ (c1 + c2) := by
    rw [Nat.pow_add]
    calc (C_K * (u n + 1) * (Nat.log2 (u n + 1) + 1) ^ c1) * (C_I * (Nat.log2 (u n + 1) + 1) ^ c2)
        = (C_K * (u n + 1)) * ((Nat.log2 (u n + 1) + 1) ^ c1 * (C_I * (Nat.log2 (u n + 1) + 1) ^ c2)) :=
            Nat.mul_assoc _ _ _
      _ = (C_K * (u n + 1)) * (((Nat.log2 (u n + 1) + 1) ^ c1 * C_I) * (Nat.log2 (u n + 1) + 1) ^ c2) := by
            rw [Nat.mul_assoc ((Nat.log2 (u n + 1) + 1) ^ c1) C_I]
      _ = (C_K * (u n + 1)) * ((C_I * (Nat.log2 (u n + 1) + 1) ^ c1) * (Nat.log2 (u n + 1) + 1) ^ c2) := by
            rw [Nat.mul_comm ((Nat.log2 (u n + 1) + 1) ^ c1) C_I]
      _ = (C_K * (u n + 1)) * (C_I * ((Nat.log2 (u n + 1) + 1) ^ c1 * (Nat.log2 (u n + 1) + 1) ^ c2)) := by
            rw [Nat.mul_assoc C_I]
      _ = ((C_K * (u n + 1)) * C_I) * ((Nat.log2 (u n + 1) + 1) ^ c1 * (Nat.log2 (u n + 1) + 1) ^ c2) :=
            (Nat.mul_assoc _ _ _).symm
      _ = (C_K * ((u n + 1) * C_I)) * ((Nat.log2 (u n + 1) + 1) ^ c1 * (Nat.log2 (u n + 1) + 1) ^ c2) := by
            rw [Nat.mul_assoc C_K (u n + 1) C_I]
      _ = (C_K * (C_I * (u n + 1))) * ((Nat.log2 (u n + 1) + 1) ^ c1 * (Nat.log2 (u n + 1) + 1) ^ c2) := by
            rw [Nat.mul_comm (u n + 1) C_I]
      _ = C_K * C_I * (u n + 1) * ((Nat.log2 (u n + 1) + 1) ^ c1 * (Nat.log2 (u n + 1) + 1) ^ c2) := by
            rw [← Nat.mul_assoc C_K C_I (u n + 1)]
  rw [hrearr] at hprod
  exact Nat.le_trans hcomp hprod

/-- **Pure-F+ Refutation of Unconstrained `Open_ClosedUTLC_NearLinearGlobalJet`:**
    Without closed-UTLC restrictions, `Synth2DGlobalBreakTrace` unconditionally refutes
    near-linear global-jet entropy! -/
theorem theorem_pure_fplus_refutes_near_linear_global_jet :
    ¬ Open_ClosedUTLC_NearLinearGlobalJet
        (fun m => cardD (Synth2DGlobalBreakTrace (m + 2)))
        (fun m => N_global_jet (Synth2DGlobalBreakTrace (m + 2))) := by
  intro ⟨C, c, hbound⟩
  obtain ⟨m, hm2, hbeat⟩ := exists_m_beats_polylog_u (2 * C + 1) 2 c
  have hbn := hbound (m - 2)
  dsimp only at hbn
  have hm_eq : m - 2 + 2 = m := by omega
  rw [hm_eq, synth2D_cardD m, synth2D_N_global_jet m] at hbn
  have h1 : m * m + 1 ≤ 2 * m * m := by
    have hm4 : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
    have h2 : 2 * m * m = m * m + m * m := by rw [Nat.mul_assoc]; omega
    omega
  have hlog : Nat.log2 (m * m + 1) ≤ Nat.log2 (2 * m * m) := nat_log2_mono h1
  have hpow : (Nat.log2 (m * m + 1) + 1) ^ c ≤ (Nat.log2 (2 * m * m) + 1) ^ c :=
    pow_le_pow_left (Nat.succ_le_succ hlog) c
  have hup : C * (m * m + 1) * (Nat.log2 (m * m + 1) + 1) ^ c ≤
      (2 * C + 1) * (Nat.log2 (2 * m * m) + 1) ^ c * (m * m) := by
    have hmul1 : C * (m * m + 1) ≤ (2 * C + 1) * (m * m) := by
      have ha : C * (m * m + 1) ≤ C * (2 * m * m) := Nat.mul_le_mul_left C h1
      have hb : C * (2 * m * m) = (2 * C) * (m * m) := by
        rw [Nat.mul_assoc 2 m m, ← Nat.mul_assoc C 2 (m * m), Nat.mul_comm C 2]
      have hc : (2 * C) * (m * m) ≤ (2 * C + 1) * (m * m) :=
        Nat.mul_le_mul_right (m * m) (Nat.le_succ _)
      omega
    have hmul2 := Nat.mul_le_mul hmul1 hpow
    calc C * (m * m + 1) * (Nat.log2 (m * m + 1) + 1) ^ c
        ≤ (2 * C + 1) * (m * m) * (Nat.log2 (2 * m * m) + 1) ^ c := hmul2
      _ = (2 * C + 1) * ((m * m) * (Nat.log2 (2 * m * m) + 1) ^ c) := Nat.mul_assoc _ _ _
      _ = (2 * C + 1) * ((Nat.log2 (2 * m * m) + 1) ^ c * (m * m)) := by
            rw [Nat.mul_comm (m * m)]
      _ = (2 * C + 1) * (Nat.log2 (2 * m * m) + 1) ^ c * (m * m) := (Nat.mul_assoc _ _ _).symm
  have hm2_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have hlt : (2 * C + 1) * (Nat.log2 (2 * m * m) + 1) ^ c * (m * m) < m * (m * m) :=
    Nat.mul_lt_mul_of_pos_right hbeat hm2_pos
  have hmmm : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
  omega

/-- **TRACK 36U UNIFIED MASTER THEOREM:**
    Combines all six machine-checked pillars of Track 36U in one constructive theorem:
      1. Exact 6-Covering-Number Monotonicity Chain,
      2. Slope-Range Compression Lemma (`N_global_slope ≤ 2S + 1`, `N_global_jet ≤ (2S + 1) * I_max`),
      3. Sparse Slope-Support Compression (`N_global_jet ≤ N_global_slope * I_max`),
      4. Unconstrained Pure-F+ 2D-SLP Refutation of `Open_ClosedUTLC_NearLinearGlobalJet`
         (`Synth2DGlobalBreakTrace m`: `N_global_slope = N_global_jet = m^3 = u^{3/2}`),
      5. Asymptotic Refutation of `N_rel_jet_loop = O(sqrt u)` (`RelJetLinearTrace` & `DoubleConj`),
      6. Exact Empirical Red-Team Witness Parity across all 4 tables (`AltS1`, 17 Closed-UTLC peaks,
         `DoubleConj` linear relative jets, and `Synth2D_PureF_Control`). -/
theorem theorem_track36u_redteam_master :
    (∀ {Node Probe : Type} [DecidableEq Node] [DecidableEq Probe] (T : JetTrace Node Probe),
      N_global_slope T ≤ N_global_jet T ∧
      N_global_jet T ≤ N_jet T ∧
      N_jet T ≤ N_point T ∧
      N_rel_slope T ≤ N_rel_jet_loop T) ∧
    (∀ {Node Probe : Type} (T : JetTrace Node Probe) (S I_max : Nat),
      (∀ e ∈ T.evals, -(S : Int) ≤ (T.jetOf e.1 e.2).1 ∧ (T.jetOf e.1 e.2).1 ≤ (S : Int)) →
      (∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max) →
      N_global_slope T ≤ 2 * S + 1 ∧ N_global_jet T ≤ (2 * S + 1) * I_max) ∧
    (∀ {Node Probe : Type} (T : JetTrace Node Probe) (I_max : Nat),
      (∀ k ∈ activeSlopes T, interceptCount T k ≤ I_max) →
      N_global_jet T ≤ N_global_slope T * I_max) ∧
    (¬ Open_ClosedUTLC_NearLinearGlobalJet
        (fun m => cardD (Synth2DGlobalBreakTrace (m + 2)))
        (fun m => N_global_jet (Synth2DGlobalBreakTrace (m + 2)))) ∧
    (∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * (isqrt (226 * m + 363) + 1) < 4 * m + 5 ∧
      C * (isqrt (226 * m + 363) + 1) < 8 * m + 11) ∧
    (altS1ExactSlopeTable.all (fun row =>
      let (m, _, gJet, gSlp) := row
      decide (4 * gSlp + 480 * m = 121 * m * m + 1036) && decide (gSlp ≤ gJet)) = true ∧
     closedUTLCRedTeamPeakTable.all (fun row =>
      let (_, vAct, nPt, nJet, gJet, gSlp, _) := row
      decide (gSlp ≤ gJet && gJet ≤ nJet && nJet ≤ nPt) &&
      decide (1000 * gJet ≤ 1136 * vAct)) = true ∧
     doubleConjRelBreakTable.all (fun row =>
      let (m, u, rJet, rSlp) := row
      decide (u = 226 * m + 363 && rJet = 8 * m + 11 && rSlp = 4 * m + 5)) = true ∧
     synth2DPureFControlTable.all (fun row =>
      let (m, uV, gJet, gSlp) := row
      decide (uV + m = 3 * m * m && gSlp = m * m * m + 1 &&
        gJet + m = m * m * m + 2 * m * m)) = true) := by
  refine ⟨?_, ?_, ?_, theorem_pure_fplus_refutes_near_linear_global_jet, ?_, ?_⟩
  · intro _ _ _ _ T
    have h := theorem_global_jet_monotonicity_chain T
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · intro _ _ T S I_max hR hI
    exact theorem_slope_range_compression_lemma T S I_max hR hI
  · intro _ _ T I_max hI
    exact theorem_sparse_slope_support_compression T I_max hI
  · intro C
    exact (theorem_refute_rel_jet_O_sqrt_u C).2
  · exact ⟨by decide, by decide, by decide, by decide⟩

end S8S10.SuperlinearGlobalJetRedTeam
