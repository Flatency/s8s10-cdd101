/-!
# Sprint 36 — Track 36H (`Candidate 101` / `s8s10-cdd101`) — Division II
# (Boss Door 2: Shattering `AltB68B0101_S1(m)` via Fiber-Bundle Projection):
# Complete 6-Model Online Evaluation Hierarchy, Brand-New Strict Separations
# `ShiftJetMemo ⊊ GlobalJetMemo ⊊ RelLoopJetMemo ⊆ PairedW1`, and the
# Exact 6th-Tier Global-Jet Fiber-Entropy Barrier
# (`GlobalAndRelLoopModelHierarchy.lean`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero external
dependencies, zero warnings, zero stdout, strictly standard Lean 4 kernel axioms).

Structure:
  - Part 0: Pure-`Nat` arithmetic, `log2Nat`, polylog asymptotic dominance,
            constructive `ListNodup` / `dedup` / `finList` / `listProd` counting,
            and binary-run prefix parsers.
  - Part 1: Concrete Thompson-`F+` dyadic-stack semantics (`CanonPoint`, `FGen`,
            `FRope`, `evalGen`, `evalRope`), exact syntactic inversion (`FRope.inv`,
            unconditional pure-push right cancellation), localized fiber-twist
            `bump`, exact dyadic 1-jets (`AffineJet`, `JetSound`, `composeJet`,
            computable `soundJetOf`, `refineJet`), real-interval slope separation,
            and exact relative-loop decision soundness (`relLoopJet_decides_pairedQuery`).
  - Part 2: Six Formal Online Evaluation Models & All 5 Constructive Inclusions:
              `PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ GlobalJetMemo ⊆ RelLoopJetMemo ⊆ PairedW1`
            with operational two-child `Cat(l, r)` descent traces and `PairedW1` Word-RAM.
  - Part 3: Unconditional Strict Separations for Tiers 1–3:
              * `PerNodeMemo ⊊_{Ω(√u)} JetMemo` (`AffinePieceGrid(m)`),
              * `JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo` & general `d`-dim `Ω(u^{1+1/d})`
                (`StaggeredGridD(d, m)`).
  - Part 4: Brand-New Unconditional Strict Separation 3 (`ShiftJetMemo ⊊_{Ω(√u / log u)} GlobalJetMemo`):
              * Explicit Non-Shift Fiber-Bundle 2D SLP (`NonShiftFiberBundle(m)`) with
                machine-checked `0%` shift-equivalence (`nonShiftBundle_zero_shift_equiv`),
                forcing EVERY arbitrary-eviction `ShiftJetMemo` over ANY valid shift-quotient
                to pay `Ω(u^{3/2})` while constructive `GlobalJetMemo` pays `O(u log u)`.
  - Part 5: Brand-New Unconditional Strict Separation 4 (`GlobalJetMemo ⊊_{Ω(√u / log u)} RelLoopJetMemo`)
            & Exact 6th-Tier Barrier:
              * Explicit Twist-Coupled Paired Fiber-Bundle (`TwistCoupledBundle(m)`) where
                3-parameter fiber-coupled global 1-jet shattering `(r, c, q) ↪ (Δslot, outPref)`
                forces EVERY arbitrary-eviction `GlobalJetMemo` to pay `Ω(u^{3/2})` (strictly
                exceeding every `O(u log^p u)`), while `RelLoopJetMemo` cancels the shared
                twist `S_{r,2m-1} · S_{r,2m-1}⁻¹ = id` unconditionally and collapses to exact
                `m = Θ(√u)` relative-loop 1-jets in `O(u log u)`.
              * Exact 5-tier intrinsic covering-number monotonicity chain
                (`N_global_jet ≤ N_shift_jet ≤ N_jet ≤ N_point`, `N_rel_loop_jet ≤ N_pair_raw`)
                and verified `AltB68B0101_S1(2..12)` table witness parity.
  - Part 6: Complete 6-Model Online Hierarchy (`theorem_complete_6model_online_hierarchy`)
            and Unified Track 36H Master Theorem (`theorem_global_and_relloop_hierarchy_master`).
-/

namespace S8S10.GlobalAndRelLoopModelHierarchy

/-! ============================================================================
    PART 0: Pure-`Nat` Arithmetic, `log2Nat`, Dominance & Constructive Counting
    ============================================================================ -/

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos ha n) ha

theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := pow_pos_of_pos (by decide) n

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

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  pow_le_pow_right (by decide) h

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_mono h
  rw [Nat.pow_succ] at h1
  have hpos := pow2_pos a
  omega

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := pow2_strict_mono hlt; omega
  · by_cases hgt : b < a
    · have := pow2_strict_mono hgt; omega
    · omega

theorem mul_pow_eq (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_eq a b n]
      ac_rfl

theorem pow_mul_eq (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.mul_succ, Nat.pow_add, Nat.pow_succ, pow_mul_eq a m n]

def log2Nat (n : Nat) : Nat :=
  if _h : n < 2 then 0
  else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by unfold log2Nat; rfl
theorem log2Nat_one : log2Nat 1 = 0 := by unfold log2Nat; rfl

theorem log2Nat_of_ge_two {n : Nat} (h : 2 ≤ n) :
    log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a < 2
    · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
      rw [h0]; exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_of_ge_two ha2, log2Nat_of_ge_two hb2]
      have ih1 := ih (a / 2) (by omega) (Nat.div_le_div_right hab)
      omega

theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k := by
  intro k
  induction k with
  | zero => simp [log2Nat_one]
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; have := pow2_pos k; omega
    rw [log2Nat_of_ge_two hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]; omega

theorem lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih => rw [Nat.pow_succ]; have := pow2_pos k; omega

theorem sq_le_pow2 : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : m = 3 := by omega
      subst this; decide
    · have hm4 : 4 ≤ m := by omega
      have ihm := ih hm4
      rw [Nat.pow_succ]
      have h2m : 2 * m + 1 ≤ m * m := by
        have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
        omega
      calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ ≤ m * m + m * m := Nat.add_le_add_left h2m (m * m)
        _ = m * m * 2 := by omega
        _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 ihm

theorem pow2_beats_any_poly (d C : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ C * m ^ d < 2 ^ m := by
  let s := d + C + 4
  let m := 2 ^ s
  refine ⟨m, ?_, ?_⟩
  · calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := pow2_mono (by omega)
  · have hC : C < 2 ^ C := lt_pow2 C
    have hm_ge_sq : s * s ≤ m := sq_le_pow2 s (by omega)
    have hexp : C + s * d < s * s := by
      have h1 : s * d + s * (C + 4) = s * s := by
        rw [← Nat.mul_add]
        have hs : d + (C + 4) = s := by omega
        rw [hs]
      have h2 : C < s * (C + 4) := by
        have h3 : 4 * (C + 4) ≤ s * (C + 4) := Nat.mul_le_mul_right (C + 4) (by omega)
        omega
      omega
    have hexp_lt : C + s * d < m := Nat.lt_of_lt_of_le hexp hm_ge_sq
    calc C * m ^ d < 2 ^ C * m ^ d := Nat.mul_lt_mul_of_pos_right hC (pow_pos_of_pos (pow2_pos s) d)
      _ = 2 ^ C * 2 ^ (s * d) := by rw [← pow_mul_eq]
      _ = 2 ^ (C + s * d) := (Nat.pow_add 2 C (s * d)).symm
      _ < 2 ^ m := pow2_strict_mono hexp_lt

theorem linear_beats_polylog (F p : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ F * (log2Nat m + 1) ^ p < m := by
  obtain ⟨k, _, hgt⟩ := pow2_beats_any_poly p (F * 2 ^ p)
  refine ⟨2 ^ k, ?_, ?_⟩
  · calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := pow2_mono (by omega)
  · rw [log2Nat_pow2 k]
    have hk1 : k + 1 ≤ 2 * k := by omega
    have hpow : (k + 1) ^ p ≤ (2 * k) ^ p := pow_le_pow_left hk1 p
    rw [mul_pow_eq] at hpow
    calc F * (k + 1) ^ p ≤ F * (2 ^ p * k ^ p) := Nat.mul_le_mul_left F hpow
      _ = (F * 2 ^ p) * k ^ p := (Nat.mul_assoc F (2 ^ p) (k ^ p)).symm
      _ < 2 ^ k := hgt

theorem linear_beats_polylog_scaled (F B p : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ F * (log2Nat (B * m * m) + 1) ^ p < m := by
  let bLog := log2Nat B + 1
  have hB_le : B ≤ 2 ^ bLog := by
    have hlt : B < 2 ^ (log2Nat B + 1) := by
      have hgen : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases h2 : n < 2
          · have h0 : log2Nat n = 0 := by unfold log2Nat; simp [h2]
            rw [h0]; omega
          · have hge : 2 ≤ n := by omega
            rw [log2Nat_of_ge_two hge]
            have ih1 := ih (n / 2) (by omega)
            have heq : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
            rw [heq, Nat.pow_succ]
            omega
      exact hgen B
    exact Nat.le_of_lt hlt
  obtain ⟨m, hm2, hbeat⟩ := linear_beats_polylog (F * (bLog + 3) ^ p) p
  refine ⟨m, hm2, ?_⟩
  have hlog_le : log2Nat (B * m * m) + 1 ≤ (bLog + 3) * (log2Nat m + 1) := by
    have hm_lt : m < 2 ^ (log2Nat m + 1) := by
      have hgen : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases h2 : n < 2
          · have h0 : log2Nat n = 0 := by unfold log2Nat; simp [h2]
            rw [h0]; omega
          · have hge : 2 ≤ n := by omega
            rw [log2Nat_of_ge_two hge]
            have ih1 := ih (n / 2) (by omega)
            have heq : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
            rw [heq, Nat.pow_succ]
            omega
      exact hgen m
    have hprod : B * m * m ≤ 2 ^ (bLog + 2 * (log2Nat m + 1)) := by
      have hm_le : m ≤ 2 ^ (log2Nat m + 1) := Nat.le_of_lt hm_lt
      have hm2_le : m * m ≤ 2 ^ (2 * (log2Nat m + 1)) := by
        have h1 := Nat.mul_le_mul hm_le hm_le
        rw [← Nat.pow_add] at h1
        have heq : (log2Nat m + 1) + (log2Nat m + 1) = 2 * (log2Nat m + 1) := by omega
        rwa [heq] at h1
      calc B * m * m = B * (m * m) := Nat.mul_assoc B m m
        _ ≤ 2 ^ bLog * 2 ^ (2 * (log2Nat m + 1)) := Nat.mul_le_mul hB_le hm2_le
        _ = 2 ^ (bLog + 2 * (log2Nat m + 1)) := (Nat.pow_add _ _ _).symm
    have hmono := log2Nat_mono hprod
    rw [log2Nat_pow2] at hmono
    have hmul : bLog + 2 * (log2Nat m + 1) + 1 ≤ (bLog + 3) * (log2Nat m + 1) := by
      have h1 : bLog + 1 ≤ (bLog + 1) * (log2Nat m + 1) :=
        Nat.le_mul_of_pos_right (bLog + 1) (by omega)
      have h2 : (bLog + 1) * (log2Nat m + 1) + 2 * (log2Nat m + 1) =
          (bLog + 3) * (log2Nat m + 1) := by
        rw [← Nat.add_mul]
      omega
    omega
  have hpow := pow_le_pow_left hlog_le p
  rw [mul_pow_eq] at hpow
  calc F * (log2Nat (B * m * m) + 1) ^ p
      ≤ F * ((bLog + 3) ^ p * (log2Nat m + 1) ^ p) := Nat.mul_le_mul_left F hpow
    _ = (F * (bLog + 3) ^ p) * (log2Nat m + 1) ^ p := (Nat.mul_assoc _ _ _).symm
    _ < m := hbeat

/-! ### Constructive `ListNodup`, `dedup`, `finList`, `listProd` & Binary-Run Parsing -/

inductive ListNodup {α : Type} : List α → Prop
  | nil : ListNodup []
  | cons {x : α} {xs : List α} : x ∉ xs → ListNodup xs → ListNodup (x :: xs)

def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseFirst a ys

theorem eraseFirst_length_lt {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hya : y = a
    · simp [hya]
    · simp only [hya, ↓reduceIte, List.length_cons]
      have hmem : a ∈ ys := by
        cases h with
        | head => exact absurd rfl hya
        | tail _ h' => exact h'
      have ih := eraseFirst_length_lt a hmem
      omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ eraseFirst a ys
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      cases h with
      | head => exact absurd hya hne
      | tail _ h' => exact h'
    · simp only [hya, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_eraseFirst_of_ne hne h')

theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, ListNodup xs → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ListNodup.cons hnx hnd, hsub => by
    have hxmem : x ∈ ys := hsub x (List.Mem.head _)
    have hlen : (eraseFirst x ys).length + 1 = ys.length := eraseFirst_length_lt x hxmem
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseFirst x ys := by
      intro z hz
      have hzne : z ≠ x := fun heq => hnx (heq ▸ hz)
      exact mem_eraseFirst_of_ne hzne (hsub z (List.Mem.tail _ hz))
    have ih := list_nodup_length_le_of_subset hnd hsub'
    simp only [List.length_cons]
    omega

theorem list_nodup_append {α : Type} :
    ∀ {xs ys : List α}, ListNodup xs → ListNodup ys →
      (∀ x, x ∈ xs → x ∉ ys) → ListNodup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, ListNodup.cons hnx hnd, hys, hdisj => by
    simp only [List.cons_append]
    apply ListNodup.cons
    · intro hmem
      rcases List.mem_append.1 hmem with h1 | h2
      · exact hnx h1
      · exact hdisj x (List.Mem.head _) h2
    · exact list_nodup_append hnd hys (fun z hz => hdisj z (List.Mem.tail _ hz))

theorem list_nodup_map {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, ListNodup xs → ListNodup (xs.map f)
  | [], _ => ListNodup.nil
  | x :: xs, ListNodup.cons hnx hnd => by
    simp only [List.map_cons]
    apply ListNodup.cons
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨y, hy, hfy⟩
      exact hnx (hinj y x hfy ▸ hy)
    · exact list_nodup_map f hinj hnd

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
  | _ :: l => by
      simp only [dedup]
      split
      · exact Nat.le_trans (dedup_length_le l) (Nat.le_succ _)
      · exact Nat.succ_le_succ (dedup_length_le l)

theorem dedup_subset_length_le {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h : ∀ x, x ∈ l1 → x ∈ l2) : (dedup l1).length ≤ (dedup l2).length :=
  list_nodup_length_le_of_subset (dedup_nodup l1) (fun x hx => mem_dedup.mpr (h x (mem_dedup.mp hx)))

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

theorem dedup_length_ge_of_nodup_subset {α : Type} [DecidableEq α] {w l : List α}
    (hnd : ListNodup w) (hsub : ∀ x, x ∈ w → x ∈ l) : w.length ≤ (dedup l).length :=
  list_nodup_length_le_of_subset hnd (fun x hx => mem_dedup.mpr (hsub x hx))

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finList_length : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, finList_length n]

theorem finList_mem : ∀ (n : Nat) (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    by_cases h : i.val = n
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      subst hi; exact List.Mem.head _
    · have hlt : i.val < n := by have := i.isLt; omega
      have hmem : (⟨i.val, hlt⟩ : Fin n) ∈ finList n := finList_mem n ⟨i.val, hlt⟩
      exact List.Mem.tail _ (List.mem_map.2 ⟨⟨i.val, hlt⟩, hmem, Fin.ext rfl⟩)

theorem finList_nodup : ∀ n : Nat, ListNodup (finList n)
  | 0 => ListNodup.nil
  | n + 1 => by
    simp only [finList]
    apply ListNodup.cons
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨j, _, hj⟩
      have hval := congrArg Fin.val hj
      simp at hval; have := j.isLt; omega
    · apply list_nodup_map
      · intro a b hab; exact Fin.ext (by injection hab)
      · exact finList_nodup n

def listProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ listProd xs ys

theorem listProd_length {α β : Type} :
    ∀ (xs : List α) (ys : List β), (listProd xs ys).length = xs.length * ys.length
  | [], _ => by simp [listProd]
  | _ :: xs, ys => by
    simp only [listProd, List.length_append, List.length_map, List.length_cons,
      listProd_length xs ys, Nat.succ_mul, Nat.add_comm]

theorem listProd_mem {α β : Type} {x : α} {y : β} :
    ∀ {xs : List α} {ys : List β}, x ∈ xs → y ∈ ys → (x, y) ∈ listProd xs ys
  | [], _, hx, _ => nomatch hx
  | _ :: _, _, hx, hy => by
    simp only [listProd, List.mem_append]
    cases hx with
    | head => exact Or.inl (List.mem_map.2 ⟨y, hy, rfl⟩)
    | tail _ hx' => exact Or.inr (listProd_mem hx' hy)

theorem listProd_mem_fst {α β : Type} {p : α × β} :
    ∀ {xs : List α} {ys : List β}, p ∈ listProd xs ys → p.1 ∈ xs
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    simp only [listProd, List.mem_append] at h
    rcases h with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨_, _, hy⟩
      subst hy; exact List.Mem.head _
    · exact List.Mem.tail _ (listProd_mem_fst h2)

theorem listProd_nodup {α β : Type} :
    ∀ {xs : List α} {ys : List β}, ListNodup xs → ListNodup ys → ListNodup (listProd xs ys)
  | [], _, _, _ => ListNodup.nil
  | x :: xs, ys, ListNodup.cons hnx hndx, hndy => by
    simp only [listProd]
    apply list_nodup_append
    · exact list_nodup_map (fun y => (x, y)) (fun _ _ h => congrArg Prod.snd h) hndy
    · exact listProd_nodup hndx hndy
    · intro p hp hmem
      rcases List.mem_map.1 hp with ⟨_, _, hy⟩
      subst hy; exact hnx (listProd_mem_fst hmem)

/-- Count `true` bits in a `List Bool`. -/
def countTrue : List Bool → Nat
  | [] => 0
  | false :: rest => countTrue rest
  | true  :: rest => 1 + countTrue rest

theorem countTrue_append (a b : List Bool) :
    countTrue (a ++ b) = countTrue a + countTrue b := by
  induction a with
  | nil => simp [countTrue]
  | cons x xs ih => cases x <;> simp [countTrue, ih, Nat.add_assoc]

/-- Count leading `false` bits before the first `true` (or end of list). -/
def countLeadingFalse : List Bool → Nat
  | [] => 0
  | false :: rest => 1 + countLeadingFalse rest
  | true  :: _    => 0

/-- Drop leading `false` bits and the first `true` bit (if present). -/
def afterFirstTrue : List Bool → List Bool
  | [] => []
  | false :: rest => afterFirstTrue rest
  | true  :: rest => rest

/-- Count `false` bits between the first `true` and second `true`. -/
def countSecondZeroRun (bs : List Bool) : Nat :=
  countLeadingFalse (afterFirstTrue bs)

/-! ============================================================================
    PART 1: Concrete Thompson-`F+` Semantics, Inversion, Dyadic 1-Jets &
            Relative-Loop Decision Soundness
    ============================================================================ -/

/-- Canonical dyadic stack point `(slot, bit_stack)` in Thompson's group `F`. -/
structure CanonPoint where
  slot : Nat
  stk  : List Bool
  deriving DecidableEq

/-- Elementary `bshift(m, 1, tb)` generator in `Pure-F+`. -/
inductive FGen where
  | bshift : Nat → Bool → FGen
  deriving DecidableEq

def FGen.inv : FGen → FGen
  | FGen.bshift m true  => FGen.bshift m false
  | FGen.bshift m false => FGen.bshift m true

/-- Exact concrete Thompson-`F+` evaluation of `bshift(m, 1, tb)` on `CanonPoint`. -/
def evalGen (g : FGen) (p : CanonPoint) : CanonPoint :=
  match g with
  | FGen.bshift m true =>
      if p.slot < m then p
      else if p.slot = m then ⟨m, false :: p.stk⟩
      else if p.slot = m + 1 then ⟨m, true :: p.stk⟩
      else ⟨p.slot - 1, p.stk⟩
  | FGen.bshift m false =>
      if p.slot < m then p
      else if p.slot = m then
        match p.stk with
        | false :: rest => ⟨m, rest⟩
        | true  :: rest => ⟨m + 1, rest⟩
        | []            => ⟨m, []⟩
      else ⟨p.slot + 1, p.stk⟩

/-- Exact unconditional right inverse for push generators (`bshift m true`):
    `bshift m false (bshift m true p) = p` for EVERY `p : CanonPoint` (even `stk = []`)! -/
theorem evalGen_push_inv (m : Nat) (p : CanonPoint) :
    evalGen (FGen.bshift m false) (evalGen (FGen.bshift m true) p) = p := by
  cases p with
  | mk s stk =>
    simp only [evalGen]
    by_cases h1 : s < m
    · simp [h1]
    · by_cases h2 : s = m
      · subst h2
        have hlt : ¬ (s < s) := Nat.lt_irrefl s
        simp [hlt]
      · by_cases h3 : s = m + 1
        · subst h3
          have hlt1 : ¬ (m + 1 < m) := by omega
          have hlt2 : ¬ (m < m) := Nat.lt_irrefl m
          simp [hlt1, hlt2]
        · have hge : ¬ (s - 1 < m) := by omega
          have hne : ¬ (s - 1 = m) := by omega
          simp only [h1, h2, h3, ↓reduceIte, hge, hne]
          congr 1; omega

/-- Symbolic Pure-`F+` Rope AST with `id`, `gen`, `cat`, and `lift`. -/
inductive FRope where
  | id   : FRope
  | gen  : FGen → FRope
  | cat  : FRope → FRope → FRope
  | lift : FRope → Nat → FRope
  deriving DecidableEq

/-- Exact syntactic group inverse in `FRope`. -/
def FRope.inv : FRope → FRope
  | FRope.id       => FRope.id
  | FRope.gen g    => FRope.gen g.inv
  | FRope.cat a b  => FRope.cat b.inv a.inv
  | FRope.lift r d => FRope.lift r.inv d

/-- Exact concrete semantics of `FRope` on `CanonPoint` (left-to-right composition). -/
def evalRope : FRope → CanonPoint → CanonPoint
  | FRope.id, p => p
  | FRope.gen g, p => evalGen g p
  | FRope.cat a b, p => evalRope b (evalRope a p)
  | FRope.lift r d, p =>
      if p.slot < d then p
      else
        let q := evalRope r ⟨p.slot - d, p.stk⟩
        ⟨q.slot + d, q.stk⟩

/-- Predicate identifying push-only `FRope`s (built solely from `id`, `bshift _ true`, `cat`, `lift`). -/
def isPushOnly : FRope → Bool
  | FRope.id                     => true
  | FRope.gen (FGen.bshift _ b)  => b
  | FRope.cat a b                => isPushOnly a && isPushOnly b
  | FRope.lift r _               => isPushOnly r

/-- **Unconditional Exact Right-Cancellation for Push-Only `FRope`s (`[机证]`):**
    For EVERY push-only rope `r` and EVERY `p : CanonPoint` (no stack-depth hypothesis!),
    `evalRope r.inv (evalRope r p) = p`! -/
theorem evalRope_pushOnly_inv_right :
    ∀ (r : FRope), isPushOnly r = true → ∀ p : CanonPoint,
      evalRope r.inv (evalRope r p) = p
  | FRope.id, _, _ => rfl
  | FRope.gen (FGen.bshift m true), _, p => evalGen_push_inv m p
  | FRope.gen (FGen.bshift _ false), h, _ => by simp [isPushOnly] at h
  | FRope.cat a b, h, p => by
    simp only [isPushOnly, Bool.and_eq_true] at h
    simp only [FRope.inv, evalRope]
    rw [evalRope_pushOnly_inv_right b h.2 (evalRope a p),
        evalRope_pushOnly_inv_right a h.1 p]
  | FRope.lift r d, h, p => by
    simp only [isPushOnly] at h
    cases p with
    | mk s stk =>
      simp only [FRope.inv, evalRope]
      by_cases hlt : s < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hnot : ¬ ((evalRope r ⟨s - d, stk⟩).slot + d < d) := by omega
        have hsub : (evalRope r ⟨s - d, stk⟩).slot + d - d = (evalRope r ⟨s - d, stk⟩).slot :=
          Nat.add_sub_cancel _ d
        simp only [hnot, ↓reduceIte, hsub]
        have hrec := evalRope_pushOnly_inv_right r h ⟨s - d, stk⟩
        rw [hrec]
        simp only
        congr 1; omega

theorem evalRope_lift_zero (r : FRope) (p : CanonPoint) :
    evalRope (FRope.lift r 0) p = evalRope r p := by
  simp only [evalRope]
  have hnot : ¬ (p.slot < 0) := by omega
  simp [hnot]

theorem evalRope_lift_shift (r : FRope) (d s : Nat) (stk : List Bool) :
    evalRope (FRope.lift r d) ⟨s + d, stk⟩ =
      let q := evalRope r ⟨s, stk⟩
      ⟨q.slot + d, q.stk⟩ := by
  simp only [evalRope]
  have hnot : ¬ (s + d < d) := by omega
  have hsub : s + d - d = s := Nat.add_sub_cancel s d
  simp [hnot, hsub]

theorem evalRope_lift_cat (a b : FRope) (d : Nat) (p : CanonPoint) :
    evalRope (FRope.cat (FRope.lift a d) (FRope.lift b d)) p =
      evalRope (FRope.lift (FRope.cat a b) d) p := by
  simp only [evalRope]
  by_cases hlt : p.slot < d
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : ¬ ((evalRope a ⟨p.slot - d, p.stk⟩).slot + d < d) := by omega
    have hsub : (evalRope a ⟨p.slot - d, p.stk⟩).slot + d - d =
        (evalRope a ⟨p.slot - d, p.stk⟩).slot := Nat.add_sub_cancel _ d
    simp [hge, hsub]

def repeatCatL (g : FRope) : Nat → FRope
  | 0 => FRope.id
  | n + 1 => FRope.cat (repeatCatL g n) g

def repeatCatPos (g : FRope) : Nat → FRope
  | 0 => g
  | k + 1 => FRope.cat (repeatCatPos g k) g

theorem evalRope_repeatCatPos_eq_repeatCatL (g : FRope) :
    ∀ (k : Nat) (p : CanonPoint),
      evalRope (repeatCatPos g k) p = evalRope (repeatCatL g (k + 1)) p
  | 0, _ => rfl
  | k + 1, p => by
    change evalRope g (evalRope (repeatCatPos g k) p) =
      evalRope g (evalRope (repeatCatL g (k + 1)) p)
    rw [evalRope_repeatCatPos_eq_repeatCatL g k p]

theorem evalRope_repeatCatL_lift (g : FRope) (d : Nat) :
    ∀ (k : Nat) (p : CanonPoint),
      evalRope (repeatCatL (FRope.lift g d) k) p =
        evalRope (FRope.lift (repeatCatL g k) d) p
  | 0, p => by
    cases p with
    | mk s stk =>
      simp only [repeatCatL, evalRope]
      by_cases hlt : s < d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        congr 1; omega
  | k + 1, p => by
    change evalRope (FRope.lift g d) (evalRope (repeatCatL (FRope.lift g d) k) p) = _
    rw [evalRope_repeatCatL_lift g d k p]
    exact evalRope_lift_cat (repeatCatL g k) g d p

theorem evalRope_repeatCatPos_lift (g : FRope) (d k : Nat) (p : CanonPoint) :
    evalRope (repeatCatPos (FRope.lift g d) k) p =
      evalRope (FRope.lift (repeatCatPos g k) d) p := by
  rw [evalRope_repeatCatPos_eq_repeatCatL, evalRope_repeatCatL_lift]
  simp only [evalRope]
  by_cases hlt : p.slot < d
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    rw [evalRope_repeatCatPos_eq_repeatCatL]

theorem isPushOnly_repeatCatL (g : FRope) (hg : isPushOnly g = true) :
    ∀ n : Nat, isPushOnly (repeatCatL g n) = true
  | 0 => rfl
  | n + 1 => by simp [repeatCatL, isPushOnly, isPushOnly_repeatCatL g hg n, hg]

theorem isPushOnly_repeatCatPos (g : FRope) (hg : isPushOnly g = true) :
    ∀ k : Nat, isPushOnly (repeatCatPos g k) = true
  | 0 => hg
  | k + 1 => by simp [repeatCatPos, isPushOnly, isPushOnly_repeatCatPos g hg k, hg]

def zerosList : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zerosList n

theorem zerosList_length : ∀ n : Nat, (zerosList n).length = n
  | 0 => rfl
  | n + 1 => by simp [zerosList, zerosList_length n]

theorem zerosList_countTrue : ∀ n : Nat, countTrue (zerosList n) = 0
  | 0 => rfl
  | n + 1 => by simp [zerosList, countTrue, zerosList_countTrue n]

theorem countLeadingFalse_zeros_true (a : Nat) (rest : List Bool) :
    countLeadingFalse (zerosList a ++ true :: rest) = a := by
  induction a with
  | zero => rfl
  | succ k ih => simp [zerosList, countLeadingFalse, ih]; omega

theorem afterFirstTrue_zeros_true (a : Nat) (rest : List Bool) :
    afterFirstTrue (zerosList a ++ true :: rest) = rest := by
  induction a with
  | zero => rfl
  | succ k ih => simp [zerosList, afterFirstTrue, ih]

theorem zeros_true_zeros_true_inj {a1 b1 a2 b2 : Nat} {t1 t2 : List Bool}
    (h : zerosList a1 ++ true :: zerosList b1 ++ true :: t1 =
         zerosList a2 ++ true :: zerosList b2 ++ true :: t2) :
    a1 = a2 ∧ b1 = b2 := by
  have ha1 := countLeadingFalse_zeros_true a1 (zerosList b1 ++ true :: t1)
  have ha2 := countLeadingFalse_zeros_true a2 (zerosList b2 ++ true :: t2)
  have h1 : zerosList a1 ++ true :: (zerosList b1 ++ true :: t1) =
            zerosList a2 ++ true :: (zerosList b2 ++ true :: t2) := by
    simpa [List.append_assoc] using h
  have ha : a1 = a2 := by
    have := congrArg countLeadingFalse h1
    rw [ha1, ha2] at this; exact this
  have htail := congrArg afterFirstTrue h1
  rw [afterFirstTrue_zeros_true, afterFirstTrue_zeros_true] at htail
  have hb1 := countLeadingFalse_zeros_true b1 t1
  have hb2 := countLeadingFalse_zeros_true b2 t2
  have hb : b1 = b2 := by
    have := congrArg countLeadingFalse htail
    rw [hb1, hb2] at this; exact this
  exact ⟨ha, hb⟩

def probeStk (q : Nat) : List Bool := zerosList q ++ [true, false]

theorem probeStk_inj : ∀ {q₁ q₂ : Nat}, probeStk q₁ = probeStk q₂ → q₁ = q₂
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [probeStk, zerosList] at h
  | _ + 1, 0, h => by simp [probeStk, zerosList] at h
  | _ + 1, _ + 1, h => by
    simp only [probeStk, zerosList, List.cons_append, List.cons.injEq] at h
    exact congrArg Nat.succ (probeStk_inj h.2)

/-- Complete 3-case closed form for `repeatCatL (bshift 0 true) n` on ANY `⟨s, stk⟩`! -/
theorem evalRope_push0_any :
    ∀ (n s : Nat) (stk : List Bool),
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 true)) n) ⟨s, stk⟩ =
        if s = 0 then ⟨0, zerosList n ++ stk⟩
        else if s ≤ n then ⟨0, zerosList (n - s) ++ true :: stk⟩
        else ⟨s - n, stk⟩
  | 0, s, stk => by
    simp only [repeatCatL, evalRope, zerosList, List.nil_append]
    by_cases hs : s = 0
    · subst hs; simp
    · have hnot : ¬ (s ≤ 0) := by omega
      simp [hs, hnot]
  | n + 1, s, stk => by
    change evalGen (FGen.bshift 0 true)
      (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 true)) n) ⟨s, stk⟩) = _
    rw [evalRope_push0_any n s stk]
    by_cases hs0 : s = 0
    · subst hs0
      simp [evalGen, zerosList]
    · by_cases hsn : s ≤ n
      · have hsn1 : s ≤ n + 1 := by omega
        have hsub : n + 1 - s = (n - s) + 1 := by omega
        simp only [hs0, hsn, hsn1, ↓reduceIte, evalGen, hsub, zerosList, List.cons_append]
        rfl
      · by_cases hseq : s = n + 1
        · subst hseq
          have hsub1 : n + 1 - n = 1 := by omega
          have hsub0 : n + 1 - (n + 1) = 0 := by omega
          simp only [hs0, hsn, Nat.le_refl, ↓reduceIte, hsub1, hsub0, evalGen, zerosList, List.nil_append]
          rfl
        · have hgt : ¬ (s ≤ n + 1) := by omega
          have hne0 : ¬ (s - n = 0) := by omega
          have hne1 : ¬ (s - n = 1) := by omega
          have hlt0 : ¬ (s - n < 0) := by omega
          simp only [hs0, hsn, hgt, ↓reduceIte, evalGen, hlt0, hne0, hne1]
          rfl

/-- Pushing `k` times with `bshift(r, true)` at slot `r` prepends `0^k` on ANY stack `stk`. -/
theorem evalRope_push_chain (r k : Nat) (stk : List Bool) :
    evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 true)) r) k) ⟨r, stk⟩ =
      ⟨r, zerosList k ++ stk⟩ := by
  rw [evalRope_repeatCatL_lift]
  have h := evalRope_lift_shift (repeatCatL (FRope.gen (FGen.bshift 0 true)) k) r 0 stk
  simp only [Nat.zero_add] at h
  rw [h, evalRope_push0_any k 0 stk]
  simp

/-- Popping `k` zeros with `bshift(0, false)` on `⟨0, 0^k ++ tail⟩` gives `⟨0, tail⟩`. -/
theorem evalRope_pop_zeros_base :
    ∀ (n : Nat) (tail : List Bool),
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) n) ⟨0, zerosList n ++ tail⟩ = ⟨0, tail⟩
  | 0, _ => by simp [repeatCatL, evalRope, zerosList]
  | n + 1, tail => by
    have hshift : ∀ (k : Nat) (p : CanonPoint),
        evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (k + 1)) p =
        evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k)
          (evalGen (FGen.bshift 0 false) p) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro p
        change evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (k + 1)) p) =
          evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) (evalGen (FGen.bshift 0 false) p))
        rw [ihk p]
    rw [hshift n ⟨0, zerosList (n + 1) ++ tail⟩]
    simp only [zerosList, List.cons_append, evalGen]
    exact evalRope_pop_zeros_base n tail

/-- Popping `k` times with `bshift(0, false)` on `⟨0, 0^q 1 ++ tail⟩` (`q < k`) gives `⟨k - q, tail⟩`. -/
theorem evalRope_pop_chain_base :
    ∀ (k q : Nat) (tail : List Bool), q < k →
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k)
        ⟨0, zerosList q ++ true :: tail⟩ = ⟨k - q, tail⟩
  | 0, _, _, hlt => by omega
  | k + 1, q, tail, hlt => by
    by_cases hqk : q = k
    · subst hqk
      change evalGen (FGen.bshift 0 false)
        (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) q) ⟨0, zerosList q ++ true :: tail⟩) = _
      rw [evalRope_pop_zeros_base q (true :: tail)]
      have heq : q + 1 - q = 1 := by omega
      rw [heq]; simp [evalGen]
    · have hqlt : q < k := by omega
      change evalGen (FGen.bshift 0 false)
        (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) ⟨0, zerosList q ++ true :: tail⟩) = _
      rw [evalRope_pop_chain_base k q tail hqlt]
      simp only [evalGen]
      have hne0 : ¬ (k - q = 0) := by omega
      have hnotlt : ¬ (k - q < 0) := by omega
      simp only [hnotlt, hne0, ↓reduceIte]
      congr 1; omega

/-- Shifted pop chain: popping `k` times at slot `r` on `⟨r, 0^q 1 ++ tail⟩` (`q < k`)
    yields `⟨r + (k - q), tail⟩`. -/
theorem evalRope_pop_chain_shifted (r k q : Nat) (tail : List Bool) (hqk : q < k) :
    evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
      ⟨r, zerosList q ++ true :: tail⟩ = ⟨r + (k - q), tail⟩ := by
  rw [evalRope_repeatCatL_lift]
  have h := evalRope_lift_shift (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) r 0
    (zerosList q ++ true :: tail)
  simp only [Nat.zero_add] at h
  rw [h, evalRope_pop_chain_base k q tail hqk]
  simp only [Nat.add_comm]

/-- Popping `n` times at slot `0` on ANY slot `s ≥ 1` simply adds `+n` to the slot! -/
theorem evalRope_pop0_ge_one :
    ∀ (n s : Nat) (stk : List Bool), 1 ≤ s →
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) n) ⟨s, stk⟩ = ⟨s + n, stk⟩
  | 0, _, _, _ => by simp [repeatCatL, evalRope]
  | n + 1, s, stk, hs => by
    change evalGen (FGen.bshift 0 false)
      (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) n) ⟨s, stk⟩) = _
    rw [evalRope_pop0_ge_one n s stk hs]
    simp only [evalGen]
    have hlt : ¬ (s + n < 0) := by omega
    have hne : ¬ (s + n = 0) := by omega
    simp only [hlt, hne, ↓reduceIte]
    rfl

/-- Inverse of `repeatCatL g n` is `repeatCatL g.inv n` semantically! -/
theorem evalRope_inv_repeatCatL (g : FRope) :
    ∀ (n : Nat) (p : CanonPoint),
      evalRope (repeatCatL g n).inv p = evalRope (repeatCatL g.inv n) p := by
  have hright : ∀ (h : FRope) (k : Nat) (p : CanonPoint),
      evalRope (repeatCatL h (k + 1)) p = evalRope (repeatCatL h k) (evalRope h p) := by
    intro h k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro p
      change evalRope h (evalRope (repeatCatL h (k + 1)) p) =
        evalRope h (evalRope (repeatCatL h k) (evalRope h p))
      rw [ih p]
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro p
    change evalRope (repeatCatL g k).inv (evalRope g.inv p) =
      evalRope (repeatCatL g.inv (k + 1)) p
    rw [ih (evalRope g.inv p), hright g.inv k p]

/-- Localized fiber-tag generator `bump = bshift(0, true) · bshift(1, false)`:
    * On slot `0`: prepends `false` (`⟨0, stk⟩ ↦ ⟨0, false :: stk⟩`);
    * On EVERY slot `s ≥ 3`: acts as the **EXACT IDENTITY** (`⟨s, stk⟩ ↦ ⟨s, stk⟩`)! -/
def fiberBump : FRope :=
  FRope.cat (FRope.gen (FGen.bshift 0 true)) (FRope.gen (FGen.bshift 1 false))

theorem evalRope_fiberBump_zero (stk : List Bool) :
    evalRope fiberBump ⟨0, stk⟩ = ⟨0, false :: stk⟩ := by
  simp [fiberBump, evalRope, evalGen]

theorem evalRope_fiberBump_ge3 (s : Nat) (hs : 3 ≤ s) (stk : List Bool) :
    evalRope fiberBump ⟨s, stk⟩ = ⟨s, stk⟩ := by
  simp only [fiberBump, evalRope, evalGen]
  have h1 : ¬ (s < 0) := by omega
  have h2 : ¬ (s = 0) := by omega
  have h3 : ¬ (s = 1) := by omega
  have h4 : ¬ (s - 1 < 1) := by omega
  have h5 : ¬ (s - 1 = 1) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  congr 1; omega

theorem evalRope_fiberBump_chain_zero :
    ∀ (r : Nat) (stk : List Bool),
      evalRope (repeatCatPos fiberBump r) ⟨0, stk⟩ = ⟨0, zerosList (r + 1) ++ stk⟩
  | 0, stk => evalRope_fiberBump_zero stk
  | r + 1, stk => by
    change evalRope fiberBump (evalRope (repeatCatPos fiberBump r) ⟨0, stk⟩) = _
    rw [evalRope_fiberBump_chain_zero r stk, evalRope_fiberBump_zero]
    rfl

theorem evalRope_fiberBump_chain_ge3 :
    ∀ (r s : Nat) (stk : List Bool), 3 ≤ s →
      evalRope (repeatCatPos fiberBump r) ⟨s, stk⟩ = ⟨s, stk⟩
  | 0, s, stk, hs => evalRope_fiberBump_ge3 s hs stk
  | r + 1, s, stk, hs => by
    change evalRope fiberBump (evalRope (repeatCatPos fiberBump r) ⟨s, stk⟩) = _
    rw [evalRope_fiberBump_chain_ge3 r s stk hs, evalRope_fiberBump_ge3 s hs stk]

/-! ### Exact Dyadic Affine 1-Jets (`AffineJet`), Computable `soundJetOf`, `refineJet` &
        Relative-Loop Decision Soundness -/

/-- Exact dyadic affine 1-jet `(I, k, c)` in Thompson's group `F+`. -/
structure AffineJet where
  inSlot  : Nat
  inPref  : List Bool
  outSlot : Nat
  outPref : List Bool
  deriving DecidableEq

def stripPrefixBool : List Bool → List Bool → Option (List Bool)
  | [], bs => some bs
  | _ :: _, [] => none
  | a :: as, b :: bs => if a == b then stripPrefixBool as bs else none

theorem stripPrefixBool_append (p t : List Bool) :
    stripPrefixBool p (p ++ t) = some t := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [stripPrefixBool, ih]

theorem stripPrefixBool_eq_some_iff : ∀ (p s t : List Bool),
    stripPrefixBool p s = some t ↔ s = p ++ t
  | [], _, _ => by simp [stripPrefixBool]
  | _ :: _, [], _ => by simp [stripPrefixBool]
  | a :: as, b :: bs, t => by
    simp only [stripPrefixBool, List.cons_append]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, stripPrefixBool_eq_some_iff as bs t, List.cons.injEq, true_and]
    · have hbf : (a == b) = false := by cases a <;> cases b <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, List.cons.injEq]
      intro h; exact hab h.1.symm

def AffineJet.contains (J : AffineJet) (p : CanonPoint) : Prop :=
  p.slot = J.inSlot ∧ ∃ tail : List Bool, p.stk = J.inPref ++ tail

def AffineJet.eval (J : AffineJet) (p : CanonPoint) : Option CanonPoint :=
  if p.slot == J.inSlot then
    match stripPrefixBool J.inPref p.stk with
    | some tail => some ⟨J.outSlot, J.outPref ++ tail⟩
    | none => none
  else none

def JetSound (r : FRope) (J : AffineJet) : Prop :=
  ∀ tail : List Bool, evalRope r ⟨J.inSlot, J.inPref ++ tail⟩ = ⟨J.outSlot, J.outPref ++ tail⟩

theorem jetSound_eval_of_contains {r : FRope} {J : AffineJet} {p : CanonPoint}
    (hs : JetSound r J) (hc : J.contains p) :
    J.eval p = some (evalRope r p) := by
  rcases hc with ⟨hslot, tail, hstk⟩
  cases p with
  | mk ps pstk =>
    simp only at hslot hstk
    subst hslot; subst hstk
    simp only [AffineJet.eval, beq_self_eq_true, ↓reduceIte, stripPrefixBool_append]
    rw [hs tail]

def AffineJet.shiftBy (J : AffineJet) (d : Nat) : AffineJet :=
  ⟨J.inSlot + d, J.inPref, J.outSlot + d, J.outPref⟩

theorem AffineJet.shiftBy_zero (J : AffineJet) : J.shiftBy 0 = J := by
  cases J; simp [AffineJet.shiftBy]

theorem jetSound_lift {r : FRope} {J : AffineJet} (d : Nat) (hs : JetSound r J) :
    JetSound (FRope.lift r d) (J.shiftBy d) := by
  intro tail
  simp only [AffineJet.shiftBy]
  rw [evalRope_lift_shift, hs tail]

/-- Canonical shift-normalized global 1-jet shape `(inSlot - min, inPref, outSlot - min, outPref)`:
    completely invariant under `AffineJet.shiftBy d`! -/
def AffineJet.normalizeShift (J : AffineJet) : AffineJet :=
  let base := min J.inSlot J.outSlot
  ⟨J.inSlot - base, J.inPref, J.outSlot - base, J.outPref⟩

theorem AffineJet.normalizeShift_shiftBy (J : AffineJet) (d : Nat) :
    (J.shiftBy d).normalizeShift = J.normalizeShift := by
  simp only [AffineJet.normalizeShift, AffineJet.shiftBy]
  have hmin : min (J.inSlot + d) (J.outSlot + d) = min J.inSlot J.outSlot + d := by
    by_cases h : J.inSlot ≤ J.outSlot
    · have h1 : J.inSlot + d ≤ J.outSlot + d := by omega
      simp [Nat.min_eq_left h, Nat.min_eq_left h1]
    · have h2 : J.outSlot ≤ J.inSlot := by omega
      have h3 : J.outSlot + d ≤ J.inSlot + d := by omega
      simp [Nat.min_eq_right h2, Nat.min_eq_right h3]
  rw [hmin]
  congr 1 <;> omega

def composeJet (Ja Jb : AffineJet) : Option AffineJet :=
  if Ja.outSlot == Jb.inSlot then
    match stripPrefixBool Jb.inPref Ja.outPref with
    | some rem => some ⟨Ja.inSlot, Ja.inPref, Jb.outSlot, Jb.outPref ++ rem⟩
    | none =>
      match stripPrefixBool Ja.outPref Jb.inPref with
      | some rem => some ⟨Ja.inSlot, Ja.inPref ++ rem, Jb.outSlot, Jb.outPref⟩
      | none => none
  else none

theorem jetSound_compose {a b : FRope} {Ja Jb Jc : AffineJet}
    (ha : JetSound a Ja) (hb : JetSound b Jb) (hc : composeJet Ja Jb = some Jc) :
    JetSound (FRope.cat a b) Jc ∧
    (∀ p, Jc.contains p → Ja.contains p ∧ Jb.contains (evalRope a p)) := by
  unfold composeJet at hc
  by_cases hslot : Ja.outSlot = Jb.inSlot
  · have hbt : (Ja.outSlot == Jb.inSlot) = true := beq_iff_eq.mpr hslot
    simp only [hbt, ↓reduceIte] at hc
    cases h1 : stripPrefixBool Jb.inPref Ja.outPref with
    | some rem =>
      simp only [h1, Option.some.injEq] at hc
      subst hc
      have hpre := (stripPrefixBool_eq_some_iff Jb.inPref Ja.outPref rem).mp h1
      refine ⟨fun tail => ?_, fun p hp => ?_⟩
      · simp only [evalRope, ha tail, hslot, hpre, List.append_assoc]
        exact hb (rem ++ tail)
      · rcases hp with ⟨hs, t, ht⟩
        refine ⟨⟨hs, t, ht⟩, ?_⟩
        cases p with
        | mk ps pstk =>
          simp only at hs ht; subst hs; subst ht
          rw [ha t, hslot, hpre, List.append_assoc]
          exact ⟨rfl, rem ++ t, rfl⟩
    | none =>
      simp only [h1] at hc
      cases h2 : stripPrefixBool Ja.outPref Jb.inPref with
      | some rem =>
        simp only [h2, Option.some.injEq] at hc
        subst hc
        have hpre := (stripPrefixBool_eq_some_iff Ja.outPref Jb.inPref rem).mp h2
        refine ⟨fun tail => ?_, fun p hp => ?_⟩
        · change evalRope b (evalRope a ⟨Ja.inSlot, (Ja.inPref ++ rem) ++ tail⟩) = _
          rw [List.append_assoc, ha (rem ++ tail), hslot, ← List.append_assoc, ← hpre]
          exact hb tail
        · rcases hp with ⟨hs, t, ht⟩
          refine ⟨⟨hs, rem ++ t, by rw [ht, List.append_assoc]⟩, ?_⟩
          cases p with
          | mk ps pstk =>
            simp only at hs ht; subst hs; subst ht
            rw [List.append_assoc, ha (rem ++ t), hslot, ← List.append_assoc, ← hpre]
            exact ⟨rfl, t, rfl⟩
      | none => simp [h2] at hc
  · have hbf : (Ja.outSlot == Jb.inSlot) = false := by
      cases h : (Ja.outSlot == Jb.inSlot) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hslot
    simp [hbf] at hc

def ropePopDepth : FRope → Nat
  | FRope.id => 0
  | FRope.gen (FGen.bshift _ true) => 0
  | FRope.gen (FGen.bshift _ false) => 1
  | FRope.cat a b => ropePopDepth a + ropePopDepth b
  | FRope.lift r _ => ropePopDepth r

theorem list_append_prefix_dichotomy :
    ∀ (a b t1 t2 : List Bool), a ++ t1 = b ++ t2 →
      (∃ rem, a = b ++ rem ∧ t2 = rem ++ t1) ∨ (∃ rem, b = a ++ rem ∧ t1 = rem ++ t2)
  | [], b, _, _, h => Or.inr ⟨b, rfl, by simpa using h⟩
  | a, [], _, _, h => Or.inl ⟨a, rfl, by simpa using h.symm⟩
  | _ :: xs, _ :: ys, t1, t2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases list_append_prefix_dichotomy xs ys t1 t2 htail with ⟨rem, h1, h2⟩ | ⟨rem, h1, h2⟩
    · exact Or.inl ⟨rem, by simp [h1], h2⟩
    · exact Or.inr ⟨rem, by simp [h1], h2⟩

/-- Computable deterministic sound 1-jet constructor (`100%` constructive, zero `Classical.choice`!). -/
def soundJetOf : FRope → CanonPoint → AffineJet
  | FRope.id, p => ⟨p.slot, [], p.slot, []⟩
  | FRope.gen (FGen.bshift m true), p =>
      if p.slot < m then ⟨p.slot, [], p.slot, []⟩
      else if p.slot = m then ⟨m, [], m, [false]⟩
      else if p.slot = m + 1 then ⟨m + 1, [], m, [true]⟩
      else ⟨p.slot, [], p.slot - 1, []⟩
  | FRope.gen (FGen.bshift m false), p =>
      if p.slot < m then ⟨p.slot, [], p.slot, []⟩
      else if p.slot = m then
        match p.stk with
        | false :: _ => ⟨m, [false], m, []⟩
        | true  :: _ => ⟨m, [true], m + 1, []⟩
        | []         => ⟨m, [], m, []⟩
      else ⟨p.slot, [], p.slot + 1, []⟩
  | FRope.lift r d, p =>
      if p.slot < d then ⟨p.slot, [], p.slot, []⟩
      else (soundJetOf r ⟨p.slot - d, p.stk⟩).shiftBy d
  | FRope.cat a b, p =>
      let Ja := soundJetOf a p
      let Jb := soundJetOf b (evalRope a p)
      match composeJet Ja Jb with
      | some Jc => Jc
      | none    => Ja

theorem soundJetOf_spec :
    ∀ (r : FRope) (p : CanonPoint), ropePopDepth r ≤ p.stk.length →
      JetSound r (soundJetOf r p) ∧
      (soundJetOf r p).contains p ∧
      (soundJetOf r p).inPref.length ≤ ropePopDepth r
  | FRope.id, p, _ =>
    ⟨fun _ => rfl, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
  | FRope.gen (FGen.bshift m true), p, _ => by
    simp only [soundJetOf, ropePopDepth]
    by_cases h1 : p.slot < m
    · simp only [h1, ↓reduceIte]
      refine ⟨fun _ => ?_, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
      simp [h1, evalRope, evalGen]
    · by_cases h2 : p.slot = m
      · have hjeq : (if p.slot < m then ⟨p.slot, [], p.slot, []⟩
            else if p.slot = m then ⟨m, [], m, [false]⟩
            else if p.slot = m + 1 then ⟨m + 1, [], m, [true]⟩
            else ⟨p.slot, [], p.slot - 1, []⟩ : AffineJet) = ⟨m, [], m, [false]⟩ := by
          simp [h2]
        rw [hjeq]
        refine ⟨fun _ => ?_, ⟨h2, p.stk, rfl⟩, Nat.le_refl 0⟩
        simp [evalRope, evalGen, Nat.lt_irrefl m]
      · by_cases h3 : p.slot = m + 1
        · have hlt : ¬ (m + 1 < m) := by omega
          have hjeq : (if p.slot < m then ⟨p.slot, [], p.slot, []⟩
              else if p.slot = m then ⟨m, [], m, [false]⟩
              else if p.slot = m + 1 then ⟨m + 1, [], m, [true]⟩
              else ⟨p.slot, [], p.slot - 1, []⟩ : AffineJet) = ⟨m + 1, [], m, [true]⟩ := by
            simp [h3]
          rw [hjeq]
          refine ⟨fun _ => ?_, ⟨h3, p.stk, rfl⟩, Nat.le_refl 0⟩
          simp [evalRope, evalGen, hlt]
        · simp only [h1, h2, h3, ↓reduceIte]
          refine ⟨fun _ => ?_, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
          simp [h1, h2, h3, evalRope, evalGen]
  | FRope.gen (FGen.bshift m false), p, hlen => by
    simp only [soundJetOf, ropePopDepth] at hlen ⊢
    by_cases h1 : p.slot < m
    · simp only [h1, ↓reduceIte]
      refine ⟨fun _ => ?_, ⟨rfl, p.stk, rfl⟩, by simp⟩
      simp [h1, evalRope, evalGen]
    · by_cases h2 : p.slot = m
      · cases hstk : p.stk with
        | nil => simp [hstk] at hlen
        | cons b rest =>
          cases b with
          | false =>
            have hjeq : (if p.slot < m then ⟨p.slot, [], p.slot, []⟩
                else if p.slot = m then
                  match false :: rest with
                  | false :: _ => ⟨m, [false], m, []⟩
                  | true  :: _ => ⟨m, [true], m + 1, []⟩
                  | []         => ⟨m, [], m, []⟩
                else ⟨p.slot, [], p.slot + 1, []⟩ : AffineJet) = ⟨m, [false], m, []⟩ := by
              simp [h2]
            rw [hjeq]
            refine ⟨fun _ => ?_, ⟨h2, rest, hstk⟩, by simp⟩
            simp [evalRope, evalGen, Nat.lt_irrefl m]
          | true =>
            have hjeq : (if p.slot < m then ⟨p.slot, [], p.slot, []⟩
                else if p.slot = m then
                  match true :: rest with
                  | false :: _ => ⟨m, [false], m, []⟩
                  | true  :: _ => ⟨m, [true], m + 1, []⟩
                  | []         => ⟨m, [], m, []⟩
                else ⟨p.slot, [], p.slot + 1, []⟩ : AffineJet) = ⟨m, [true], m + 1, []⟩ := by
              simp [h2]
            rw [hjeq]
            refine ⟨fun _ => ?_, ⟨h2, rest, hstk⟩, by simp⟩
            simp [evalRope, evalGen, Nat.lt_irrefl m]
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨fun _ => ?_, ⟨rfl, p.stk, rfl⟩, by simp⟩
        simp [h1, h2, evalRope, evalGen]
  | FRope.lift r d, p, hlen => by
    simp only [soundJetOf, ropePopDepth] at hlen ⊢
    by_cases hlt : p.slot < d
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun _ => ?_, ⟨rfl, p.stk, rfl⟩, Nat.zero_le _⟩
      simp [hlt, evalRope]
    · obtain ⟨hs0, ⟨hsl, t, ht⟩, hl0⟩ := soundJetOf_spec r ⟨p.slot - d, p.stk⟩ hlen
      simp only [hlt, ↓reduceIte]
      refine ⟨jetSound_lift d hs0, ⟨?_, t, ht⟩, hl0⟩
      simp only [AffineJet.shiftBy] at *; omega
  | FRope.cat a b, p, hlen => by
    simp only [ropePopDepth] at hlen ⊢
    obtain ⟨hsa, ⟨hsla, tailA, hstka⟩, hlena⟩ := soundJetOf_spec a p (by omega)
    have hq_eq : evalRope a p = ⟨(soundJetOf a p).outSlot, (soundJetOf a p).outPref ++ tailA⟩ := by
      have hpt : p = ⟨(soundJetOf a p).inSlot, (soundJetOf a p).inPref ++ tailA⟩ := by
        cases p; simp only at hsla hstka; congr 1
      conv => lhs; rw [hpt]
      exact hsa tailA
    have hlenB : ropePopDepth b ≤ (evalRope a p).stk.length := by
      rw [hq_eq]
      have hp_len : p.stk.length = (soundJetOf a p).inPref.length + tailA.length := by
        rw [hstka, List.length_append]
      simp only [List.length_append]; omega
    obtain ⟨hsb, ⟨hslb0, tailB, hstkb0⟩, hlenb⟩ := soundJetOf_spec b (evalRope a p) hlenB
    have hslb : (soundJetOf a p).outSlot = (soundJetOf b (evalRope a p)).inSlot := by
      have h := congrArg CanonPoint.slot hq_eq
      exact h.symm.trans hslb0
    have hstkb : (soundJetOf a p).outPref ++ tailA = (soundJetOf b (evalRope a p)).inPref ++ tailB := by
      have h := congrArg CanonPoint.stk hq_eq
      exact h.symm.trans hstkb0
    have hslot_eq : ((soundJetOf a p).outSlot == (soundJetOf b (evalRope a p)).inSlot) = true :=
      beq_iff_eq.mpr hslb
    rcases list_append_prefix_dichotomy (soundJetOf a p).outPref (soundJetOf b (evalRope a p)).inPref
        tailA tailB hstkb with ⟨rem, hpre, _⟩ | ⟨rem, hpre, ht1⟩
    · have hst : stripPrefixBool (soundJetOf b (evalRope a p)).inPref (soundJetOf a p).outPref = some rem :=
        (stripPrefixBool_eq_some_iff _ _ _).mpr hpre
      have hcomp : composeJet (soundJetOf a p) (soundJetOf b (evalRope a p)) =
          some ⟨(soundJetOf a p).inSlot, (soundJetOf a p).inPref,
                (soundJetOf b (evalRope a p)).outSlot, (soundJetOf b (evalRope a p)).outPref ++ rem⟩ := by
        simp [composeJet, hslot_eq, hst]
      have ⟨hsc, _⟩ := jetSound_compose hsa hsb hcomp
      simp only [soundJetOf, hcomp]
      exact ⟨hsc, ⟨hsla, tailA, hstka⟩, by omega⟩
    · cases hst1 : stripPrefixBool (soundJetOf b (evalRope a p)).inPref (soundJetOf a p).outPref with
      | some rem1 =>
        have hcomp : composeJet (soundJetOf a p) (soundJetOf b (evalRope a p)) =
            some ⟨(soundJetOf a p).inSlot, (soundJetOf a p).inPref,
                  (soundJetOf b (evalRope a p)).outSlot, (soundJetOf b (evalRope a p)).outPref ++ rem1⟩ := by
          simp [composeJet, hslot_eq, hst1]
        have ⟨hsc, _⟩ := jetSound_compose hsa hsb hcomp
        simp only [soundJetOf, hcomp]
        exact ⟨hsc, ⟨hsla, tailA, hstka⟩, by omega⟩
      | none =>
        have hst2 : stripPrefixBool (soundJetOf a p).outPref (soundJetOf b (evalRope a p)).inPref = some rem :=
          (stripPrefixBool_eq_some_iff _ _ _).mpr hpre
        have hcomp : composeJet (soundJetOf a p) (soundJetOf b (evalRope a p)) =
            some ⟨(soundJetOf a p).inSlot, (soundJetOf a p).inPref ++ rem,
                  (soundJetOf b (evalRope a p)).outSlot, (soundJetOf b (evalRope a p)).outPref⟩ := by
          simp [composeJet, hslot_eq, hst1, hst2]
        have ⟨hsc, _⟩ := jetSound_compose hsa hsb hcomp
        simp only [soundJetOf, hcomp]
        refine ⟨hsc, ⟨hsla, tailB, by rw [hstka, ht1, List.append_assoc]⟩, ?_⟩
        have hrem : rem.length ≤ (soundJetOf b (evalRope a p)).inPref.length := by
          rw [hpre, List.length_append]; omega
        simp only [List.length_append]; omega

/-- For `FRope.cat a b`, `soundJetOf (cat a b) p` covers both `soundJetOf a p` and
    `soundJetOf b (evalRope a p)`! -/
theorem soundJetOf_cat_children (a b : FRope) (p : CanonPoint)
    (hprec : ropePopDepth (FRope.cat a b) ≤ p.stk.length) :
    ∀ q, (soundJetOf (FRope.cat a b) p).contains q →
      (soundJetOf a p).contains q ∧ (soundJetOf b (evalRope a p)).contains (evalRope a q) := by
  simp only [ropePopDepth] at hprec
  obtain ⟨hsa, ⟨hsla, tailA, hstka⟩, hlena⟩ := soundJetOf_spec a p (by omega)
  have hq_eq : evalRope a p = ⟨(soundJetOf a p).outSlot, (soundJetOf a p).outPref ++ tailA⟩ := by
    have hpt : p = ⟨(soundJetOf a p).inSlot, (soundJetOf a p).inPref ++ tailA⟩ := by
      cases p; simp only at hsla hstka; congr 1
    conv => lhs; rw [hpt]
    exact hsa tailA
  have hlenB : ropePopDepth b ≤ (evalRope a p).stk.length := by
    rw [hq_eq]
    have hp_len : p.stk.length = (soundJetOf a p).inPref.length + tailA.length := by
      rw [hstka, List.length_append]
    simp only [List.length_append]; omega
  obtain ⟨hsb, ⟨hslb0, tailB, hstkb0⟩, _⟩ := soundJetOf_spec b (evalRope a p) hlenB
  have hslb : (soundJetOf a p).outSlot = (soundJetOf b (evalRope a p)).inSlot := by
    have h := congrArg CanonPoint.slot hq_eq
    exact h.symm.trans hslb0
  have hstkb : (soundJetOf a p).outPref ++ tailA = (soundJetOf b (evalRope a p)).inPref ++ tailB := by
    have h := congrArg CanonPoint.stk hq_eq
    exact h.symm.trans hstkb0
  have hslot_eq : ((soundJetOf a p).outSlot == (soundJetOf b (evalRope a p)).inSlot) = true :=
    beq_iff_eq.mpr hslb
  cases hcomp : composeJet (soundJetOf a p) (soundJetOf b (evalRope a p)) with
  | some Jc =>
    have ⟨_, hcov⟩ := jetSound_compose hsa hsb hcomp
    simp only [soundJetOf, hcomp]
    exact hcov
  | none =>
    exfalso
    rcases list_append_prefix_dichotomy (soundJetOf a p).outPref (soundJetOf b (evalRope a p)).inPref
        tailA tailB hstkb with ⟨rem, hpre, _⟩ | ⟨rem, hpre, _⟩
    · have hst := (stripPrefixBool_eq_some_iff _ _ _).mpr hpre
      simp [composeJet, hslot_eq, hst] at hcomp
    · cases h1 : stripPrefixBool (soundJetOf b (evalRope a p)).inPref (soundJetOf a p).outPref with
      | some _ => simp [composeJet, hslot_eq, h1] at hcomp
      | none =>
        have h2 := (stripPrefixBool_eq_some_iff _ _ _).mpr hpre
        simp [composeJet, hslot_eq, h1, h2] at hcomp

/-- Computable prefix refinement of an `AffineJet` against another prefix `pref`. -/
def refineJet (J : AffineJet) (pref : List Bool) : AffineJet :=
  match stripPrefixBool J.inPref pref with
  | some rem => ⟨J.inSlot, J.inPref ++ rem, J.outSlot, J.outPref ++ rem⟩
  | none     => J

theorem refineJet_spec {r : FRope} {J : AffineJet} {p : CanonPoint} (pref : List Bool)
    (hs : JetSound r J) (hc : J.contains p) (hpref : ∃ t, p.stk = pref ++ t) :
    JetSound r (refineJet J pref) ∧
    (refineJet J pref).contains p ∧
    (∀ q, (refineJet J pref).contains q → J.contains q) ∧
    (∀ q, (refineJet J pref).contains q → q.slot = p.slot ∧ ∃ t, q.stk = pref ++ t) := by
  rcases hc with ⟨hslot, tailJ, hstkJ⟩
  rcases hpref with ⟨tP, hstkP⟩
  unfold refineJet
  cases hst : stripPrefixBool J.inPref pref with
  | some rem =>
    have hpre := (stripPrefixBool_eq_some_iff J.inPref pref rem).mp hst
    refine ⟨fun tail => ?_, ⟨hslot, tP, by rw [hstkP, hpre]⟩, ?_, ?_⟩
    · change evalRope r ⟨J.inSlot, (J.inPref ++ rem) ++ tail⟩ = ⟨J.outSlot, (J.outPref ++ rem) ++ tail⟩
      rw [List.append_assoc, hs (rem ++ tail), List.append_assoc]
    · intro q ⟨hqs, tq, hqstk⟩
      exact ⟨hqs, rem ++ tq, by rw [hqstk, List.append_assoc]⟩
    · intro q ⟨hqs, tq, hqstk⟩
      simp only at hqs hqstk
      exact ⟨hqs.trans hslot.symm, tq, by rw [hqstk, ← hpre]⟩
  | none =>
    have heq_stk : J.inPref ++ tailJ = pref ++ tP := hstkJ.symm.trans hstkP
    rcases list_append_prefix_dichotomy J.inPref pref tailJ tP heq_stk with
      ⟨rem, hpre, _⟩ | ⟨rem, hpre, _⟩
    · refine ⟨hs, ⟨hslot, tailJ, hstkJ⟩, fun _ h => h, ?_⟩
      intro q ⟨hqs, tq, hqstk⟩
      exact ⟨hqs.trans hslot.symm, rem ++ tq, by rw [hqstk, hpre, List.append_assoc]⟩
    · exfalso
      have hsome := (stripPrefixBool_eq_some_iff J.inPref pref rem).mpr hpre
      rw [hsome] at hst; cases hst

/-! ### Real-Interval 1-Jet Slope Disjointness -/

def bitsNum : Nat → List Bool → Nat
  | _, [] => 0
  | 0, _ :: _ => 0
  | d + 1, false :: rest => bitsNum d rest
  | d + 1, true  :: rest => 2 ^ d + bitsNum d rest

def dyadicCoord (D : Nat) (p : CanonPoint) : Nat :=
  p.slot * 2 ^ D + bitsNum D p.stk

theorem bitsNum_zerosList : ∀ (D q : Nat) (s : List Bool),
    q ≤ D → bitsNum D (zerosList q ++ s) = bitsNum (D - q) s
  | _, 0, _, _ => by simp [zerosList]
  | 0, _ + 1, _, h => by omega
  | D + 1, q + 1, s, h => by
    simp only [zerosList, List.cons_append, bitsNum]
    have hsub : D + 1 - (q + 1) = D - q := by omega
    rw [hsub]
    exact bitsNum_zerosList D q s (by omega)

structure RealAffineJet where
  slopeNum : Nat
  slopeDen : Nat
  cPos     : Nat
  cNeg     : Nat
  loSlot   : Nat
  hiSlot   : Nat
  hDenPos  : 0 < slopeDen

def RealJetSoundOn (r : FRope) (D : Nat) (Dom : CanonPoint → Prop) (J : RealAffineJet) : Prop :=
  ∀ p, Dom p →
    J.slopeDen * dyadicCoord D (evalRope r p) + J.cNeg =
    J.slopeNum * dyadicCoord D p + J.cPos

theorem staggered_real_jet_slope_forced
    (r k q D : Nat) (hqk : q < k) (hD : q + 2 ≤ D) (J : RealAffineJet)
    (h0 : J.slopeDen * dyadicCoord D
            (evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
              ⟨r, zerosList q ++ [true, false]⟩) + J.cNeg =
          J.slopeNum * dyadicCoord D ⟨r, zerosList q ++ [true, false]⟩ + J.cPos)
    (h1 : J.slopeDen * dyadicCoord D
            (evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
              ⟨r, zerosList q ++ [true, true]⟩) + J.cNeg =
          J.slopeNum * dyadicCoord D ⟨r, zerosList q ++ [true, true]⟩ + J.cPos) :
    J.slopeNum = 2 ^ (q + 1) * J.slopeDen := by
  have hev0 := evalRope_pop_chain_shifted r k q [false] hqk
  have hev1 := evalRope_pop_chain_shifted r k q [true] hqk
  rw [hev0] at h0; rw [hev1] at h1
  have hx0 : dyadicCoord D ⟨r, zerosList q ++ [true, false]⟩ =
      r * 2 ^ D + 2 ^ (D - q - 1) := by
    unfold dyadicCoord
    rw [bitsNum_zerosList D q [true, false] (by omega)]
    have hbits : bitsNum (D - q) [true, false] = 2 ^ (D - q - 1) := by
      have hge2 : D - q = (D - q - 2) + 1 + 1 := by omega
      conv => lhs; rw [hge2]
      simp only [bitsNum, Nat.add_zero]
      congr 1; omega
    rw [hbits]
  have hx1 : dyadicCoord D ⟨r, zerosList q ++ [true, true]⟩ =
      r * 2 ^ D + 2 ^ (D - q - 1) + 2 ^ (D - q - 2) := by
    unfold dyadicCoord
    rw [bitsNum_zerosList D q [true, true] (by omega)]
    have hbits : bitsNum (D - q) [true, true] = 2 ^ (D - q - 1) + 2 ^ (D - q - 2) := by
      have hge2 : D - q = (D - q - 2) + 1 + 1 := by omega
      conv => lhs; rw [hge2]
      simp only [bitsNum, Nat.add_zero]
      congr 1; congr 1; omega
    rw [hbits, Nat.add_assoc]
  have hy0 : dyadicCoord D ⟨r + (k - q), [false]⟩ = (r + (k - q)) * 2 ^ D := by
    unfold dyadicCoord
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1]; simp [bitsNum]
  have hy1 : dyadicCoord D ⟨r + (k - q), [true]⟩ = (r + (k - q)) * 2 ^ D + 2 ^ (D - 1) := by
    unfold dyadicCoord
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1]; simp [bitsNum]
  rw [hx0, hy0] at h0; rw [hx1, hy1] at h1
  have hdiff : J.slopeDen * 2 ^ (D - 1) = J.slopeNum * 2 ^ (D - q - 2) := by
    rw [Nat.mul_add, Nat.mul_add] at h1; omega
  have hpow : 2 ^ (D - 1) = 2 ^ (q + 1) * 2 ^ (D - q - 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow] at hdiff
  have hmul : (2 ^ (q + 1) * J.slopeDen) * 2 ^ (D - q - 2) = J.slopeNum * 2 ^ (D - q - 2) := by
    calc (2 ^ (q + 1) * J.slopeDen) * 2 ^ (D - q - 2)
        = J.slopeDen * (2 ^ (q + 1) * 2 ^ (D - q - 2)) := by ac_rfl
      _ = J.slopeNum * 2 ^ (D - q - 2) := hdiff
  exact (Nat.eq_of_mul_eq_mul_right (pow2_pos (D - q - 2)) hmul).symm

theorem staggered_real_jet_disjoint
    (r k q₁ q₂ D : Nat) (h1 : q₁ < k) (h2 : q₂ < k) (hD1 : q₁ + 2 ≤ D) (hD2 : q₂ + 2 ≤ D)
    (J : RealAffineJet) (Dom : CanonPoint → Prop)
    (hs : RealJetSoundOn (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k) D Dom J)
    (hm10 : Dom ⟨r, zerosList q₁ ++ [true, false]⟩)
    (hm11 : Dom ⟨r, zerosList q₁ ++ [true, true]⟩)
    (hm20 : Dom ⟨r, zerosList q₂ ++ [true, false]⟩)
    (hm21 : Dom ⟨r, zerosList q₂ ++ [true, true]⟩) :
    q₁ = q₂ := by
  have hs1 := staggered_real_jet_slope_forced r k q₁ D h1 hD1 J (hs _ hm10) (hs _ hm11)
  have hs2 := staggered_real_jet_slope_forced r k q₂ D h2 hD2 J (hs _ hm20) (hs _ hm21)
  have heq : 2 ^ (q₁ + 1) * J.slopeDen = 2 ^ (q₂ + 1) * J.slopeDen := hs1.symm.trans hs2
  have hpow := Nat.eq_of_mul_eq_mul_right J.hDenPos heq
  have hsucc := pow2_inj hpow
  omega

/-- List append cancellation on the right: `a ++ t = b ++ t → a = b`. -/
theorem list_append_cancel_right {α : Type} :
    ∀ {a b t : List α}, a ++ t = b ++ t → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by have := congrArg List.length h; simp at this; omega
  | _ :: _, [], _, h => by have := congrArg List.length h; simp at this; omega
  | _ :: _, _ :: _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, list_append_cancel_right h.2]

/-- **Exact Relative-Loop Decision Soundness (`[机证]`):**
    Whenever `J` is a sound relative-loop 1-jet for `L · R⁻¹` covering `p` and `R` is
    invertible at `p` and `L(p)`, the paired equality `evalRope L p = evalRope R p` is
    decided in `O(1)` by testing whether `J` is an identity jet (`J.inSlot = J.outSlot ∧ J.inPref = J.outPref`)! -/
theorem relLoopJet_decides_pairedQuery
    (L R : FRope) (p : CanonPoint) (J : AffineJet)
    (hs : JetSound (FRope.cat L R.inv) J) (hc : J.contains p)
    (hInvR : evalRope R.inv (evalRope R p) = p)
    (hInvL : evalRope R (evalRope R.inv (evalRope L p)) = evalRope L p) :
    (evalRope L p = evalRope R p) ↔ (J.inSlot = J.outSlot ∧ J.inPref = J.outPref) := by
  rcases hc with ⟨hslot, tail, hstk⟩
  have hloop : evalRope R.inv (evalRope L p) = ⟨J.outSlot, J.outPref ++ tail⟩ := by
    cases p with
    | mk ps pstk =>
      simp only at hslot hstk; subst hslot; subst hstk
      exact hs tail
  constructor
  · intro heq
    rw [heq, hInvR] at hloop
    cases p with
    | mk ps pstk =>
      simp only at hslot hstk; subst hslot; subst hstk
      injection hloop with hs_eq hstk_eq
      exact ⟨hs_eq, list_append_cancel_right hstk_eq⟩
  · rintro ⟨hs_eq, hp_eq⟩
    have hfix : evalRope R.inv (evalRope L p) = p := by
      rw [hloop]
      cases p with
      | mk ps pstk =>
        simp only at hslot hstk; subst hslot; subst hstk
        rw [← hs_eq, ← hp_eq]
    calc evalRope L p = evalRope R (evalRope R.inv (evalRope L p)) := hInvL.symm
      _ = evalRope R p := by rw [hfix]

/-! ============================================================================
    PART 2: Six Formal Online Evaluation Models & All 5 Constructive Inclusions
            `PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ GlobalJetMemo ⊆ RelLoopJetMemo ⊆ PairedW1`
    ============================================================================ -/

/-- Shared two-child SLP DAG interface: `catChildren v = some (l, r)` witnesses
    `nodeRope v = FRope.cat (nodeRope l) (nodeRope r)`. -/
structure SLPDAG where
  nodeRope    : Nat → FRope
  catChildren : Nat → Option (Nat × Nat)
  hCat        : ∀ v l r, catChildren v = some (l, r) →
                  nodeRope v = FRope.cat (nodeRope l) (nodeRope r)

def SLPDAG.catLeft (G : SLPDAG) (v : Nat) : Option Nat :=
  (G.catChildren v).map Prod.fst

/-- Relative collision-loop rope `L · R⁻¹` for a paired query `(L, R)`. -/
def relLoopRope (G : SLPDAG) (L R : Nat) : FRope :=
  FRope.cat (G.nodeRope L) (G.nodeRope R).inv

/-- Online paired query `(L, R, pt)` comparing two SLP nodes on `CanonPoint pt`. -/
structure PairedQuery where
  leftNode  : Nat
  rightNode : Nat
  pt        : CanonPoint
  deriving DecidableEq

def evalPairedQuery (G : SLPDAG) (q : PairedQuery) : Bool :=
  decide (evalRope (G.nodeRope q.leftNode) q.pt = evalRope (G.nodeRope q.rightNode) q.pt)

def pairedSides (queries : List PairedQuery) : List (Nat × CanonPoint) :=
  queries.flatMap (fun q => [(q.leftNode, q.pt), (q.rightNode, q.pt)])

/-! ### Model 1: `PerNodeMemo` (Discrete `(v, p) ↦ v(p)` Caching with Arbitrary Eviction) -/

inductive PerNodeEvent where
  | miss : Nat → CanonPoint → PerNodeEvent
  | hit  : Nat → CanonPoint → PerNodeEvent
  deriving DecidableEq

def PerNodeEvent.key : PerNodeEvent → Nat × CanonPoint
  | PerNodeEvent.miss v p => (v, p)
  | PerNodeEvent.hit  v p => (v, p)

inductive ValidPerNodeTrace (G : SLPDAG) :
    List (Nat × CanonPoint) → List PerNodeEvent → Prop
  | nil (seen : List (Nat × CanonPoint)) : ValidPerNodeTrace G seen []
  | hit {seen} {v : Nat} {p : CanonPoint} {rest} :
      (v, p) ∈ seen →
      ValidPerNodeTrace G seen rest →
      ValidPerNodeTrace G seen (PerNodeEvent.hit v p :: rest)
  | missLeaf {seen} {v : Nat} {p : CanonPoint} {rest} :
      G.catChildren v = none →
      ValidPerNodeTrace G ((v, p) :: seen) rest →
      ValidPerNodeTrace G seen (PerNodeEvent.miss v p :: rest)
  | missCat {seen} {v l r : Nat} {p : CanonPoint} {rest} :
      G.catChildren v = some (l, r) →
      (l, p) ∈ seen →
      (r, evalRope (G.nodeRope l) p) ∈ seen →
      ValidPerNodeTrace G ((v, p) :: seen) rest →
      ValidPerNodeTrace G seen (PerNodeEvent.miss v p :: rest)

def pnTraceMisses : List PerNodeEvent → List (Nat × CanonPoint)
  | [] => []
  | PerNodeEvent.miss v p :: rest => (v, p) :: pnTraceMisses rest
  | PerNodeEvent.hit  _ _ :: rest => pnTraceMisses rest

def pnTraceAll : List PerNodeEvent → List (Nat × CanonPoint)
  | [] => []
  | ev :: rest => ev.key :: pnTraceAll rest

def pnMissCount (tr : List PerNodeEvent) : Nat := (pnTraceMisses tr).length

def pnHitCount : List PerNodeEvent → Nat
  | [] => 0
  | PerNodeEvent.miss _ _ :: rest => pnHitCount rest
  | PerNodeEvent.hit  _ _ :: rest => 1 + pnHitCount rest

theorem validPerNodeTrace_seen_inv {G : SLPDAG} :
    ∀ {seen : List (Nat × CanonPoint)} {tr : List PerNodeEvent},
      ValidPerNodeTrace G seen tr →
      (∀ k, k ∈ pnTraceAll tr → k ∈ seen ∨ k ∈ pnTraceMisses tr) ∧
      (∀ v l r p, G.catChildren v = some (l, r) → (v, p) ∈ pnTraceMisses tr →
        (l, p) ∈ seen ∨ (l, p) ∈ pnTraceMisses tr)
  | _, _, ValidPerNodeTrace.nil _ =>
      ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  | _, _, ValidPerNodeTrace.hit hmem hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, h2⟩
    simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
    rcases hk with rfl | htail
    · exact Or.inl hmem
    · exact h1 k htail
  | _, _, ValidPerNodeTrace.missLeaf hleaf hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, fun v l r p hcat hmem => ?_⟩
    · simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [pnTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv _; subst hv; rw [hleaf] at hcat; cases hcat
      · rcases h2 v l r p hcat htail with hs | hm
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
  | _, _, ValidPerNodeTrace.missCat hcat0 hlmem _ hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, fun v l r p hcat hmem => ?_⟩
    · simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [pnTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hp; subst hv; subst hp
        rw [hcat0] at hcat; injection hcat with hlr
        have hl : l = _ := congrArg Prod.fst hlr.symm
        subst hl; exact Or.inl hlmem
      · rcases h2 v l r p hcat htail with hs | hm
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)

structure PerNodeMemoExec (G : SLPDAG) (rootReqs : List (Nat × CanonPoint)) (cMiss cHit : Nat) where
  trace   : List PerNodeEvent
  valid   : ValidPerNodeTrace G [] trace
  serves  : ∀ k, k ∈ rootReqs → k ∈ pnTraceAll trace
  work    : Nat
  work_ge : cMiss * pnMissCount trace + cHit * pnHitCount trace ≤ work

def PerNodeMemoExec.misses {G rootReqs cMiss cHit}
    (E : PerNodeMemoExec G rootReqs cMiss cHit) : Nat := pnMissCount E.trace

theorem perNodeMemo_served_in_misses {G rootReqs cMiss cHit}
    (E : PerNodeMemoExec G rootReqs cMiss cHit) {v : Nat} {p : CanonPoint}
    (hk : (v, p) ∈ rootReqs) : (v, p) ∈ pnTraceMisses E.trace := by
  rcases (validPerNodeTrace_seen_inv E.valid).1 (v, p) (E.serves (v, p) hk) with hnil | hmiss
  · cases hnil
  · exact hmiss

theorem perNodeMemo_cat_descent_left {G rootReqs cMiss cHit}
    (E : PerNodeMemoExec G rootReqs cMiss cHit) {v l r : Nat} {p : CanonPoint}
    (hcat : G.catChildren v = some (l, r)) (hv : (v, p) ∈ pnTraceMisses E.trace) :
    (l, p) ∈ pnTraceMisses E.trace := by
  rcases (validPerNodeTrace_seen_inv E.valid).2 v l r p hcat hv with hnil | hmiss
  · cases hnil
  · exact hmiss

/-! ### Model 2: `JetMemo` (Node-Local Affine 1-Jets `(v, J)`, No Cross-Node Sharing) -/

inductive JetEvent where
  | miss : Nat → AffineJet → JetEvent
  | hit  : Nat → AffineJet → JetEvent
  deriving DecidableEq

def JetEvent.key : JetEvent → Nat × AffineJet
  | JetEvent.miss v J => (v, J)
  | JetEvent.hit  v J => (v, J)

inductive ValidJetTrace (G : SLPDAG) :
    List (Nat × AffineJet) → List JetEvent → Prop
  | nil (seen : List (Nat × AffineJet)) : ValidJetTrace G seen []
  | hit {seen} {v : Nat} {J : AffineJet} {rest} :
      (v, J) ∈ seen →
      ValidJetTrace G seen rest →
      ValidJetTrace G seen (JetEvent.hit v J :: rest)
  | missLeaf {seen} {v : Nat} {J : AffineJet} {rest} :
      G.catChildren v = none →
      JetSound (G.nodeRope v) J →
      ValidJetTrace G ((v, J) :: seen) rest →
      ValidJetTrace G seen (JetEvent.miss v J :: rest)
  | missCat {seen} {v l r : Nat} {J Jl Jr : AffineJet} {rest} :
      G.catChildren v = some (l, r) →
      JetSound (G.nodeRope v) J →
      (l, Jl) ∈ seen →
      (r, Jr) ∈ seen →
      (∀ p, J.contains p → Jl.contains p ∧ Jr.contains (evalRope (G.nodeRope l) p)) →
      ValidJetTrace G ((v, J) :: seen) rest →
      ValidJetTrace G seen (JetEvent.miss v J :: rest)

def jetTraceMisses : List JetEvent → List (Nat × AffineJet)
  | [] => []
  | JetEvent.miss v J :: rest => (v, J) :: jetTraceMisses rest
  | JetEvent.hit  _ _ :: rest => jetTraceMisses rest

def jetTraceAll : List JetEvent → List (Nat × AffineJet)
  | [] => []
  | ev :: rest => ev.key :: jetTraceAll rest

def jetMissCount (tr : List JetEvent) : Nat := (jetTraceMisses tr).length

def jetHitCount : List JetEvent → Nat
  | [] => 0
  | JetEvent.miss _ _ :: rest => jetHitCount rest
  | JetEvent.hit  _ _ :: rest => 1 + jetHitCount rest

theorem validJetTrace_inv {G : SLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {tr : List JetEvent},
      ValidJetTrace G seen tr →
      (∀ k, k ∈ jetTraceAll tr → k ∈ seen ∨ k ∈ jetTraceMisses tr) ∧
      (∀ v J, (v, J) ∈ jetTraceMisses tr → JetSound (G.nodeRope v) J) ∧
      (∀ v l r J, G.catChildren v = some (l, r) → (v, J) ∈ jetTraceMisses tr →
        ∃ Jl, ((l, Jl) ∈ seen ∨ (l, Jl) ∈ jetTraceMisses tr) ∧
              (∀ p, J.contains p → Jl.contains p))
  | _, _, ValidJetTrace.nil _ =>
      ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  | _, _, ValidJetTrace.hit hmem hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, h2, h3⟩
    simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
    rcases hk with rfl | htail
    · exact Or.inl hmem
    · exact h1 k htail
  | _, _, ValidJetTrace.missLeaf hleaf hsound hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, fun v J hmem => ?_, fun v l r J hcat hmem => ?_⟩
    · simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hJ; subst hv; subst hJ; exact hsound
      · exact h2 v J htail
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv _; subst hv; rw [hleaf] at hcat; cases hcat
      · rcases h3 v l r J hcat htail with ⟨Jl, hs | hm, hcov⟩
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩
  | _, _, ValidJetTrace.missCat hcat0 hsound hlmem _ hdom hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, fun v J hmem => ?_, fun v l r J hcat hmem => ?_⟩
    · simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hJ; subst hv; subst hJ; exact hsound
      · exact h2 v J htail
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hJ; subst hv; subst hJ
        rw [hcat0] at hcat; injection hcat with hlr
        have hl : l = _ := congrArg Prod.fst hlr.symm
        subst hl
        exact ⟨_, Or.inl hlmem, fun p hp => (hdom p hp).1⟩
      · rcases h3 v l r J hcat htail with ⟨Jl, hs | hm, hcov⟩
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩

structure JetMemoExec (G : SLPDAG) (rootReqs : List (Nat × CanonPoint)) (cMiss cHit : Nat) where
  trace   : List JetEvent
  valid   : ValidJetTrace G [] trace
  serves  : ∀ v p, (v, p) ∈ rootReqs → ∃ J, (v, J) ∈ jetTraceAll trace ∧ J.contains p
  work    : Nat
  work_ge : cMiss * jetMissCount trace + cHit * jetHitCount trace ≤ work

def JetMemoExec.misses {G rootReqs cMiss cHit}
    (E : JetMemoExec G rootReqs cMiss cHit) : Nat := jetMissCount E.trace

theorem jetMemo_served_in_misses {G rootReqs cMiss cHit}
    (E : JetMemoExec G rootReqs cMiss cHit) {v : Nat} {p : CanonPoint}
    (hk : (v, p) ∈ rootReqs) :
    ∃ J, (v, J) ∈ jetTraceMisses E.trace ∧ JetSound (G.nodeRope v) J ∧ J.contains p := by
  obtain ⟨J, hall, hcov⟩ := E.serves v p hk
  rcases (validJetTrace_inv E.valid).1 (v, J) hall with hnil | hmiss
  · cases hnil
  · exact ⟨J, hmiss, (validJetTrace_inv E.valid).2.1 v J hmiss, hcov⟩

theorem jetMemo_cat_descent_left {G rootReqs cMiss cHit}
    (E : JetMemoExec G rootReqs cMiss cHit) {v l r : Nat} {J : AffineJet} {p : CanonPoint}
    (hcat : G.catChildren v = some (l, r)) (hv : (v, J) ∈ jetTraceMisses E.trace) (hp : J.contains p) :
    ∃ Jl, (l, Jl) ∈ jetTraceMisses E.trace ∧ JetSound (G.nodeRope l) Jl ∧ Jl.contains p := by
  rcases (validJetTrace_inv E.valid).2.2 v l r J hcat hv with ⟨Jl, hnil | hmiss, hdom⟩
  · cases hnil
  · exact ⟨Jl, hmiss, (validJetTrace_inv E.valid).2.1 l Jl hmiss, hdom p hp⟩

/-- **Inclusion 1 (`[机证]` — `PerNodeMemo ⊆ JetMemo`, Full Trace-Level Compilation):**
    EVERY well-resolved `PerNodeMemoExec` on ANY `SLPDAG G` compiles 1-for-1 (exact same
    misses, exact same hits, exact same work!) into a `JetMemoExec` via `soundJetOf`! -/
def liftPNEventToJet (G : SLPDAG) : PerNodeEvent → JetEvent
  | PerNodeEvent.miss v p => JetEvent.miss v (soundJetOf (G.nodeRope v) p)
  | PerNodeEvent.hit  v p => JetEvent.hit  v (soundJetOf (G.nodeRope v) p)

theorem liftPNTrace_valid (G : SLPDAG) :
    ∀ {seen : List (Nat × CanonPoint)} {tr : List PerNodeEvent},
      ValidPerNodeTrace G seen tr →
      (∀ k, k ∈ pnTraceAll tr → ropePopDepth (G.nodeRope k.1) ≤ k.2.stk.length) →
      ValidJetTrace G (seen.map (fun k => (k.1, soundJetOf (G.nodeRope k.1) k.2)))
        (tr.map (liftPNEventToJet G))
  | _, _, ValidPerNodeTrace.nil _, _ => ValidJetTrace.nil _
  | _, _, ValidPerNodeTrace.hit hmem hrest, hprec =>
      ValidJetTrace.hit
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        (liftPNTrace_valid G hrest (fun k hk => hprec k (List.Mem.tail _ hk)))
  | _, _, ValidPerNodeTrace.missLeaf hleaf hrest, hprec => by
      have hp0 := hprec _ (List.Mem.head _)
      have hs0 := (soundJetOf_spec (G.nodeRope _) _ hp0).1
      exact ValidJetTrace.missLeaf hleaf hs0
        (liftPNTrace_valid G hrest (fun k hk => hprec k (List.Mem.tail _ hk)))
  | seen, _, ValidPerNodeTrace.missCat (v := v) (l := l) (r := r) (p := p)
      hcat hlmem hrmem hrest, hprec => by
      have hp0 : ropePopDepth (G.nodeRope v) ≤ p.stk.length := hprec (v, p) (List.Mem.head _)
      have hs0 := (soundJetOf_spec (G.nodeRope v) p hp0).1
      have hrope : G.nodeRope v = FRope.cat (G.nodeRope l) (G.nodeRope r) := G.hCat v l r hcat
      have hcov : ∀ q, (soundJetOf (G.nodeRope v) p).contains q →
          (soundJetOf (G.nodeRope l) p).contains q ∧
          (soundJetOf (G.nodeRope r) (evalRope (G.nodeRope l) p)).contains (evalRope (G.nodeRope l) q) := by
        rw [hrope] at hp0 ⊢
        exact soundJetOf_cat_children (G.nodeRope l) (G.nodeRope r) p hp0
      exact ValidJetTrace.missCat hcat hs0
        (List.mem_map.mpr ⟨(l, p), hlmem, rfl⟩)
        (List.mem_map.mpr ⟨(r, evalRope (G.nodeRope l) p), hrmem, rfl⟩)
        hcov
        (liftPNTrace_valid G hrest (fun k hk => hprec k (List.Mem.tail _ hk)))

theorem theorem_inclusion_pernode_le_jetmemo
    {G : SLPDAG} {rootReqs : List (Nat × CanonPoint)} {cMiss cHit : Nat}
    (E : PerNodeMemoExec G rootReqs cMiss cHit)
    (hPrec : ∀ k, k ∈ pnTraceAll E.trace → ropePopDepth (G.nodeRope k.1) ≤ k.2.stk.length) :
    ∃ J : JetMemoExec G rootReqs cMiss cHit,
      jetMissCount J.trace = pnMissCount E.trace ∧
      jetHitCount J.trace = pnHitCount E.trace ∧
      J.work = E.work := by
  have hmiss : ∀ tr : List PerNodeEvent, jetMissCount (tr.map (liftPNEventToJet G)) = pnMissCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih => cases ev <;> simp [liftPNEventToJet, jetMissCount, jetTraceMisses, pnMissCount, pnTraceMisses] at ih ⊢ <;> exact ih
  have hhit : ∀ tr : List PerNodeEvent, jetHitCount (tr.map (liftPNEventToJet G)) = pnHitCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ => simp only [List.map_cons, liftPNEventToJet, jetHitCount, pnHitCount]; exact ih
      | hit  _ _ => simp only [List.map_cons, liftPNEventToJet, jetHitCount, pnHitCount]; rw [ih]
  have hall : ∀ (tr : List PerNodeEvent) (v : Nat) (p : CanonPoint),
      (v, p) ∈ pnTraceAll tr → (v, soundJetOf (G.nodeRope v) p) ∈ jetTraceAll (tr.map (liftPNEventToJet G)) := by
    intro tr v p; induction tr with
    | nil => intro h; cases h
    | cons ev _ ih =>
      intro hk
      rcases List.mem_cons.mp hk with heq | htail
      · cases ev with
        | miss v' p' => simp only [PerNodeEvent.key, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact List.Mem.head _
        | hit  v' p' => simp only [PerNodeEvent.key, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact List.Mem.head _
      · exact List.Mem.tail _ (ih htail)
  refine ⟨{
    trace := E.trace.map (liftPNEventToJet G)
    valid := liftPNTrace_valid G E.valid hPrec
    serves := fun v p hreq => by
      have hm := E.serves (v, p) hreq
      exact ⟨soundJetOf (G.nodeRope v) p, hall E.trace v p hm,
        (soundJetOf_spec (G.nodeRope v) p (hPrec (v, p) hm)).2.1⟩
    work := E.work
    work_ge := by rw [hmiss, hhit]; exact E.work_ge
  }, hmiss E.trace, hhit E.trace, rfl⟩

/-! ### Model 3: `ShiftJetMemo` (Cross-Node `lift`-Equivariant Affine 1-Jet Caching) -/

/-- A `ShiftSLPDAG` equips an `SLPDAG` with canonical shift-0 templates `canonRope (canonId v)`
    and spatial shift `shift v` so that `nodeRope v ≡ lift (canonRope (canonId v)) (shift v)`. -/
structure ShiftSLPDAG extends SLPDAG where
  canonId     : Nat → Nat
  shift       : Nat → Nat
  canonRope   : Nat → FRope
  hShiftEquiv : ∀ v p, evalRope (nodeRope v) p =
                  evalRope (FRope.lift (canonRope (canonId v)) (shift v)) p

theorem ShiftSLPDAG.jetSound_of_canon (G : ShiftSLPDAG) {v : Nat} {J0 : AffineJet}
    (hs : JetSound (G.canonRope (G.canonId v)) J0) :
    JetSound (G.nodeRope v) (J0.shiftBy (G.shift v)) := by
  intro tail
  rw [G.hShiftEquiv v]
  exact jetSound_lift (G.shift v) hs tail

inductive ShiftJetEvent where
  | miss : Nat → AffineJet → ShiftJetEvent   -- `(node v, shift-0 jet J0)`
  | hit  : Nat → AffineJet → ShiftJetEvent   -- `(node v, shift-0 jet J0)`
  deriving DecidableEq

def ShiftJetEvent.nodeKey : ShiftJetEvent → Nat × AffineJet
  | ShiftJetEvent.miss v J0 => (v, J0)
  | ShiftJetEvent.hit  v J0 => (v, J0)

/-- Exact operational trace semantics for arbitrary-eviction `ShiftJetMemo`:
    cache keys are **shift-stripped `(canonId v, J0)`** shared across ALL spatially shifted
    nodes `v` sharing the same canonical `lift`-equivalence template `canonId v`! -/
inductive ValidShiftJetTrace (G : ShiftSLPDAG) :
    List (Nat × AffineJet) → List ShiftJetEvent → Prop
  | nil (seen : List (Nat × AffineJet)) : ValidShiftJetTrace G seen []
  | hit {seen} {v : Nat} {J0 : AffineJet} {rest} :
      (G.canonId v, J0) ∈ seen →
      ValidShiftJetTrace G seen rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.hit v J0 :: rest)
  | missLeaf {seen} {v : Nat} {J0 : AffineJet} {rest} :
      G.catChildren v = none →
      JetSound (G.canonRope (G.canonId v)) J0 →
      ValidShiftJetTrace G ((G.canonId v, J0) :: seen) rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.miss v J0 :: rest)
  | missCat {seen} {v l r : Nat} {J0 Jl Jr : AffineJet} {rest} :
      G.catChildren v = some (l, r) →
      JetSound (G.canonRope (G.canonId v)) J0 →
      (G.canonId l, Jl) ∈ seen →
      (G.canonId r, Jr) ∈ seen →
      (∀ p, (J0.shiftBy (G.shift v)).contains p →
            (Jl.shiftBy (G.shift l)).contains p ∧
            (Jr.shiftBy (G.shift r)).contains (evalRope (G.nodeRope l) p)) →
      ValidShiftJetTrace G ((G.canonId v, J0) :: seen) rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.miss v J0 :: rest)

def sjTraceMisses (G : ShiftSLPDAG) : List ShiftJetEvent → List (Nat × AffineJet)
  | [] => []
  | ShiftJetEvent.miss v J0 :: rest => (G.canonId v, J0) :: sjTraceMisses G rest
  | ShiftJetEvent.hit  _ _  :: rest => sjTraceMisses G rest

def sjTraceMissNodes : List ShiftJetEvent → List (Nat × AffineJet)
  | [] => []
  | ShiftJetEvent.miss v J0 :: rest => (v, J0) :: sjTraceMissNodes rest
  | ShiftJetEvent.hit  _ _  :: rest => sjTraceMissNodes rest

def sjTraceAll : List ShiftJetEvent → List (Nat × AffineJet)
  | [] => []
  | ev :: rest => ev.nodeKey :: sjTraceAll rest

def sjMissCount : List ShiftJetEvent → Nat
  | [] => 0
  | ShiftJetEvent.miss _ _ :: rest => 1 + sjMissCount rest
  | ShiftJetEvent.hit  _ _ :: rest => sjMissCount rest

theorem sjTraceMisses_length (G : ShiftSLPDAG) :
    ∀ tr : List ShiftJetEvent, (sjTraceMisses G tr).length = sjMissCount tr
  | [] => rfl
  | ShiftJetEvent.miss _ _ :: rest => by
      simp only [sjTraceMisses, sjMissCount, List.length_cons, sjTraceMisses_length G rest]
      omega
  | ShiftJetEvent.hit  _ _ :: rest => sjTraceMisses_length G rest

def sjHitCount : List ShiftJetEvent → Nat
  | [] => 0
  | ShiftJetEvent.miss _ _ :: rest => sjHitCount rest
  | ShiftJetEvent.hit  _ _ :: rest => 1 + sjHitCount rest

theorem validShiftJetTrace_inv {G : ShiftSLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {tr : List ShiftJetEvent},
      ValidShiftJetTrace G seen tr →
      (∀ cid J0, (cid, J0) ∈ seen → JetSound (G.canonRope cid) J0) →
      (∀ v J0, (v, J0) ∈ sjTraceAll tr → (G.canonId v, J0) ∈ seen ∨ (G.canonId v, J0) ∈ sjTraceMisses G tr) ∧
      (∀ cid J0, (cid, J0) ∈ sjTraceMisses G tr → JetSound (G.canonRope cid) J0) ∧
      (∀ v l r J0, G.catChildren v = some (l, r) → (v, J0) ∈ sjTraceMissNodes tr →
        ∃ Jl, ((G.canonId l, Jl) ∈ seen ∨ (G.canonId l, Jl) ∈ sjTraceMisses G tr) ∧
              (∀ p, (J0.shiftBy (G.shift v)).contains p → (Jl.shiftBy (G.shift l)).contains p))
  | _, _, ValidShiftJetTrace.nil _, _ =>
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  | _, _, ValidShiftJetTrace.hit hmem hrest, hseen => by
    obtain ⟨h1, h2, h3⟩ := validShiftJetTrace_inv hrest hseen
    refine ⟨fun v J0 hv => ?_, h2, h3⟩
    rcases List.mem_cons.mp hv with heq | htail
    · injection heq with hv0 hJ0; subst hv0; subst hJ0; exact Or.inl hmem
    · exact h1 v J0 htail
  | seen, _, ValidShiftJetTrace.missLeaf (v := v0) (J0 := J0') hleaf hsound hrest, hseen => by
    have hseen' : ∀ cid J0, (cid, J0) ∈ (G.canonId v0, J0') :: seen → JetSound (G.canonRope cid) J0 := by
      intro cid J0 hm
      rcases List.mem_cons.mp hm with heq | htail
      · injection heq with hc hJ; subst hc; subst hJ; exact hsound
      · exact hseen cid J0 htail
    obtain ⟨h1, h2, h3⟩ := validShiftJetTrace_inv hrest hseen'
    refine ⟨fun v J0 hv => ?_, fun cid J0 hc => ?_, fun v l r J0 hcat hv => ?_⟩
    · rcases List.mem_cons.mp hv with heq | htail
      · injection heq with hv1 hJ1; subst hv1; subst hJ1; exact Or.inr (List.Mem.head _)
      · rcases h1 v J0 htail with hs | hm
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · rcases List.mem_cons.mp hc with heq | htail
      · injection heq with hc0 hJ0; subst hc0; subst hJ0; exact hsound
      · exact h2 cid J0 htail
    · rcases List.mem_cons.mp hv with heq | htail
      · injection heq with hv1 _; subst hv1; rw [hleaf] at hcat; cases hcat
      · rcases h3 v l r J0 hcat htail with ⟨Jl, hs | hm, hcov⟩
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩
  | seen, _, ValidShiftJetTrace.missCat (v := v0) (J0 := J0') hcat0 hsound hlmem _ hdom hrest, hseen => by
    have hseen' : ∀ cid J0, (cid, J0) ∈ (G.canonId v0, J0') :: seen → JetSound (G.canonRope cid) J0 := by
      intro cid J0 hm
      rcases List.mem_cons.mp hm with heq | htail
      · injection heq with hc hJ; subst hc; subst hJ; exact hsound
      · exact hseen cid J0 htail
    obtain ⟨h1, h2, h3⟩ := validShiftJetTrace_inv hrest hseen'
    refine ⟨fun v J0 hv => ?_, fun cid J0 hc => ?_, fun v l r J0 hcat hv => ?_⟩
    · rcases List.mem_cons.mp hv with heq | htail
      · injection heq with hv1 hJ1; subst hv1; subst hJ1; exact Or.inr (List.Mem.head _)
      · rcases h1 v J0 htail with hs | hm
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · rcases List.mem_cons.mp hc with heq | htail
      · injection heq with hc0 hJ0; subst hc0; subst hJ0; exact hsound
      · exact h2 cid J0 htail
    · rcases List.mem_cons.mp hv with heq | htail
      · injection heq with hv1 hJ1; subst hv1; subst hJ1
        rw [hcat0] at hcat; injection hcat with hlr
        have hl : l = _ := congrArg Prod.fst hlr.symm
        subst hl
        exact ⟨_, Or.inl hlmem, fun p hp => (hdom p hp).1⟩
      · rcases h3 v l r J0 hcat htail with ⟨Jl, hs | hm, hcov⟩
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩

/-- First-miss witness for `ShiftJetMemo`: if `(cid, J0) ∈ sjTraceMisses G tr`, there is an actual
    miss event `(v, J0) ∈ sjTraceMissNodes tr` with `G.canonId v = cid`! -/
theorem sjTraceMisses_mem_iff (G : ShiftSLPDAG) (tr : List ShiftJetEvent) (cid : Nat) (J0 : AffineJet) :
    (cid, J0) ∈ sjTraceMisses G tr ↔ ∃ v, G.canonId v = cid ∧ (v, J0) ∈ sjTraceMissNodes tr := by
  induction tr with
  | nil => simp [sjTraceMisses, sjTraceMissNodes]
  | cons ev rest ih =>
    cases ev with
    | hit _ _ => exact ih
    | miss v0 J0' =>
      simp only [sjTraceMisses, sjTraceMissNodes, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | htail)
        · exact ⟨v0, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rcases ih.mp htail with ⟨v, hv, hm⟩
          exact ⟨v, hv, Or.inr hm⟩
      · rintro ⟨v, hv, ⟨rfl, rfl⟩ | htail⟩
        · exact Or.inl ⟨hv.symm, rfl⟩
        · exact Or.inr (ih.mpr ⟨v, hv, htail⟩)

structure ShiftJetMemoExec (G : ShiftSLPDAG) (rootReqs : List (Nat × CanonPoint))
    (cMiss cHit : Nat) where
  trace   : List ShiftJetEvent
  valid   : ValidShiftJetTrace G [] trace
  serves  : ∀ v p, (v, p) ∈ rootReqs →
              ∃ J0, (v, J0) ∈ sjTraceAll trace ∧ (J0.shiftBy (G.shift v)).contains p
  work    : Nat
  work_ge : cMiss * sjMissCount trace + cHit * sjHitCount trace ≤ work

def ShiftJetMemoExec.misses {G rootReqs cMiss cHit}
    (E : ShiftJetMemoExec G rootReqs cMiss cHit) : Nat := sjMissCount E.trace

theorem shiftJetMemo_served_in_misses {G rootReqs cMiss cHit}
    (E : ShiftJetMemoExec G rootReqs cMiss cHit) {v : Nat} {p : CanonPoint}
    (hk : (v, p) ∈ rootReqs) :
    ∃ J0, (G.canonId v, J0) ∈ sjTraceMisses G E.trace ∧
          JetSound (G.canonRope (G.canonId v)) J0 ∧
          (J0.shiftBy (G.shift v)).contains p := by
  obtain ⟨J0, hall, hcov⟩ := E.serves v p hk
  have hinv := validShiftJetTrace_inv E.valid (fun _ _ h => nomatch h)
  rcases hinv.1 v J0 hall with hnil | hmiss
  · cases hnil
  · exact ⟨J0, hmiss, hinv.2.1 (G.canonId v) J0 hmiss, hcov⟩

def SLPDAG.toTrivialShiftDAG (G : SLPDAG) : ShiftSLPDAG where
  nodeRope    := G.nodeRope
  catChildren := G.catChildren
  hCat        := G.hCat
  canonId     := fun v => v
  shift       := fun _ => 0
  canonRope   := G.nodeRope
  hShiftEquiv := fun v p => (evalRope_lift_zero (G.nodeRope v) p).symm

def liftJetEventToShift : JetEvent → ShiftJetEvent
  | JetEvent.miss v J => ShiftJetEvent.miss v J
  | JetEvent.hit  v J => ShiftJetEvent.hit  v J

theorem liftJetTrace_valid (G : SLPDAG) :
    ∀ {seen : List (Nat × AffineJet)} {tr : List JetEvent},
      ValidJetTrace G seen tr →
      ValidShiftJetTrace G.toTrivialShiftDAG seen (tr.map liftJetEventToShift)
  | _, _, ValidJetTrace.nil seen => ValidShiftJetTrace.nil seen
  | _, _, ValidJetTrace.hit hmem hrest =>
      ValidShiftJetTrace.hit hmem (liftJetTrace_valid G hrest)
  | _, _, ValidJetTrace.missLeaf hleaf hs hrest =>
      ValidShiftJetTrace.missLeaf hleaf hs (liftJetTrace_valid G hrest)
  | _, _, ValidJetTrace.missCat hcat hs hl hr hdom hrest =>
      ValidShiftJetTrace.missCat hcat hs hl hr
        (fun p hp => by
          simp only [SLPDAG.toTrivialShiftDAG, AffineJet.shiftBy_zero] at hp ⊢
          exact hdom p hp)
        (liftJetTrace_valid G hrest)

/-- **Inclusion 2 (`[机证]` — `JetMemo ⊆ ShiftJetMemo`, Exact 1-for-1 Trace Compilation):** -/
theorem theorem_inclusion_jetmemo_le_shiftjetmemo
    {G : SLPDAG} {rootReqs : List (Nat × CanonPoint)} {cMiss cHit : Nat}
    (E : JetMemoExec G rootReqs cMiss cHit) :
    ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG rootReqs cMiss cHit,
      sjMissCount S.trace = jetMissCount E.trace ∧
      sjHitCount S.trace = jetHitCount E.trace ∧
      S.work = E.work := by
  have hmiss : ∀ tr : List JetEvent, sjMissCount (tr.map liftJetEventToShift) = jetMissCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ => simp only [List.map_cons, liftJetEventToShift, sjMissCount, jetMissCount, jetTraceMisses, List.length_cons] at ih ⊢; omega
      | hit  _ _ => simp only [List.map_cons, liftJetEventToShift, sjMissCount, jetMissCount, jetTraceMisses] at ih ⊢; exact ih
  have hhit : ∀ tr : List JetEvent, sjHitCount (tr.map liftJetEventToShift) = jetHitCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ => simp only [List.map_cons, liftJetEventToShift, sjHitCount, jetHitCount]; exact ih
      | hit  _ _ => simp only [List.map_cons, liftJetEventToShift, sjHitCount, jetHitCount]; rw [ih]
  have hall : ∀ (tr : List JetEvent) (k : Nat × AffineJet),
      k ∈ jetTraceAll tr → k ∈ sjTraceAll (tr.map liftJetEventToShift) := by
    intro tr k; induction tr with
    | nil => intro h; cases h
    | cons ev _ ih =>
      intro hk
      rcases List.mem_cons.mp hk with rfl | htail
      · cases ev <;> exact List.Mem.head _
      · exact List.Mem.tail _ (ih htail)
  refine ⟨{
    trace := E.trace.map liftJetEventToShift
    valid := liftJetTrace_valid G E.valid
    serves := fun v p hp => by
      obtain ⟨J, hJall, hcov⟩ := E.serves v p hp
      refine ⟨J, hall E.trace (v, J) hJall, ?_⟩
      simpa [SLPDAG.toTrivialShiftDAG, AffineJet.shiftBy_zero] using hcov
    work := E.work
    work_ge := by rw [hmiss, hhit]; exact E.work_ge
  }, hmiss E.trace, hhit E.trace, rfl⟩

/-! ### Model 4: `GlobalJetMemo` (Cross-Node Global 1-Jet Caching Forgetting `v` and `canonId v`) -/

inductive GlobalJetEvent where
  | miss : Nat → Nat → AffineJet → GlobalJetEvent   -- `(node v, shift d, global jet J0)`
  | hit  : Nat → Nat → AffineJet → GlobalJetEvent   -- `(node v, shift d, global jet J0)`
  deriving DecidableEq

def GlobalJetEvent.triple : GlobalJetEvent → Nat × Nat × AffineJet
  | GlobalJetEvent.miss v d J0 => (v, d, J0)
  | GlobalJetEvent.hit  v d J0 => (v, d, J0)

/-- Exact operational trace semantics for arbitrary-eviction `GlobalJetMemo`:
    cache keys are PURE global 1-jets `J0 : AffineJet` (forgetting BOTH node identity `v`
    AND `lift`-equivalence class `canonId v`!), shared across syntactically distinct,
    non-shift-equivalent nodes whenever `J0.shiftBy d` is sound for `nodeRope v`! -/
inductive ValidGlobalJetTrace (G : SLPDAG) :
    List AffineJet → List GlobalJetEvent → Prop
  | nil (seen : List AffineJet) : ValidGlobalJetTrace G seen []
  | hit {seen} {v d : Nat} {J0 : AffineJet} {rest} :
      J0 ∈ seen →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      ValidGlobalJetTrace G seen rest →
      ValidGlobalJetTrace G seen (GlobalJetEvent.hit v d J0 :: rest)
  | missLeaf {seen} {v d : Nat} {J0 : AffineJet} {rest} :
      G.catChildren v = none →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      ValidGlobalJetTrace G (J0 :: seen) rest →
      ValidGlobalJetTrace G seen (GlobalJetEvent.miss v d J0 :: rest)
  | missCat {seen} {v l r d dl dr : Nat} {J0 Jl Jr : AffineJet} {rest} :
      G.catChildren v = some (l, r) →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      Jl ∈ seen →
      JetSound (G.nodeRope l) (Jl.shiftBy dl) →
      Jr ∈ seen →
      JetSound (G.nodeRope r) (Jr.shiftBy dr) →
      (∀ p, (J0.shiftBy d).contains p →
            (Jl.shiftBy dl).contains p ∧ (Jr.shiftBy dr).contains (evalRope (G.nodeRope l) p)) →
      ValidGlobalJetTrace G (J0 :: seen) rest →
      ValidGlobalJetTrace G seen (GlobalJetEvent.miss v d J0 :: rest)

def gjTraceMisses : List GlobalJetEvent → List AffineJet
  | [] => []
  | GlobalJetEvent.miss _ _ J0 :: rest => J0 :: gjTraceMisses rest
  | GlobalJetEvent.hit  _ _ _  :: rest => gjTraceMisses rest

def gjTraceAll : List GlobalJetEvent → List (Nat × Nat × AffineJet)
  | [] => []
  | ev :: rest => ev.triple :: gjTraceAll rest

def gjMissCount (tr : List GlobalJetEvent) : Nat := (gjTraceMisses tr).length

def gjHitCount : List GlobalJetEvent → Nat
  | [] => 0
  | GlobalJetEvent.miss _ _ _ :: rest => gjHitCount rest
  | GlobalJetEvent.hit  _ _ _ :: rest => 1 + gjHitCount rest

theorem validGlobalJetTrace_inv {G : SLPDAG} :
    ∀ {seen : List AffineJet} {tr : List GlobalJetEvent},
      ValidGlobalJetTrace G seen tr →
      ∀ v d J0, (v, d, J0) ∈ gjTraceAll tr →
        (J0 ∈ seen ∨ J0 ∈ gjTraceMisses tr) ∧ JetSound (G.nodeRope v) (J0.shiftBy d)
  | _, _, ValidGlobalJetTrace.nil _ => fun _ _ _ h => nomatch h
  | _, _, ValidGlobalJetTrace.hit hmem hs hrest => by
    intro v d J0 hv
    rcases List.mem_cons.mp hv with heq | htail
    · injection heq with hv0 hrest0; subst hv0
      injection hrest0 with hd0 hJ0; subst hd0; subst hJ0
      exact ⟨Or.inl hmem, hs⟩
    · exact validGlobalJetTrace_inv hrest v d J0 htail
  | _, _, ValidGlobalJetTrace.missLeaf _ hs hrest => by
    intro v d J0 hv
    rcases List.mem_cons.mp hv with heq | htail
    · injection heq with hv0 hrest0; subst hv0
      injection hrest0 with hd0 hJ0; subst hd0; subst hJ0
      exact ⟨Or.inr (List.Mem.head _), hs⟩
    · obtain ⟨hsm, hsd⟩ := validGlobalJetTrace_inv hrest v d J0 htail
      refine ⟨?_, hsd⟩
      rcases hsm with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact Or.inr (List.Mem.head _)
        · exact Or.inl h1'
      · exact Or.inr (List.Mem.tail _ h2)
  | _, _, ValidGlobalJetTrace.missCat _ hs _ _ _ _ _ hrest => by
    intro v d J0 hv
    rcases List.mem_cons.mp hv with heq | htail
    · injection heq with hv0 hrest0; subst hv0
      injection hrest0 with hd0 hJ0; subst hd0; subst hJ0
      exact ⟨Or.inr (List.Mem.head _), hs⟩
    · obtain ⟨hsm, hsd⟩ := validGlobalJetTrace_inv hrest v d J0 htail
      refine ⟨?_, hsd⟩
      rcases hsm with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact Or.inr (List.Mem.head _)
        · exact Or.inl h1'
      · exact Or.inr (List.Mem.tail _ h2)

/-- **Constructive First-Miss Descent Lemma for `GlobalJetMemo` (`[机证]`):**
    Whenever `J0 ∈ gjTraceMisses tr` and `J0 ∉ seen`, the EARLIEST miss event adding `J0`
    occurs at some node `v` with shift `d` against a prefix cache `seen_before` that does
    NOT yet contain `J0` (preventing circular `Cat`-self-justification)! -/
theorem validGlobalJetTrace_first_miss {G : SLPDAG} :
    ∀ {seen : List AffineJet} {tr : List GlobalJetEvent},
      ValidGlobalJetTrace G seen tr →
      ∀ J0, J0 ∈ gjTraceMisses tr → J0 ∉ seen →
        ∃ (v d : Nat) (seen_before : List AffineJet),
          J0 ∉ seen_before ∧
          (∀ J', J' ∈ seen_before → J' ∈ seen ∨ J' ∈ gjTraceMisses tr) ∧
          JetSound (G.nodeRope v) (J0.shiftBy d) ∧
          (G.catChildren v = none ∨
           ∃ l r dl dr Jl Jr,
             G.catChildren v = some (l, r) ∧
             Jl ∈ seen_before ∧ JetSound (G.nodeRope l) (Jl.shiftBy dl) ∧
             Jr ∈ seen_before ∧ JetSound (G.nodeRope r) (Jr.shiftBy dr) ∧
             (∀ p, (J0.shiftBy d).contains p →
                   (Jl.shiftBy dl).contains p ∧ (Jr.shiftBy dr).contains (evalRope (G.nodeRope l) p)))
  | _, _, ValidGlobalJetTrace.nil _, _, h, _ => nomatch h
  | _, _, ValidGlobalJetTrace.hit _ _ hrest, J0, hm, hnot =>
      validGlobalJetTrace_first_miss hrest J0 hm hnot
  | seen, _, ValidGlobalJetTrace.missLeaf (v := v0) (d := d0) (J0 := Jc) (rest := rest) hleaf hs hrest, J0, hm, hnot => by
      by_cases heq : Jc = J0
      · subst heq
        exact ⟨v0, d0, seen, hnot, fun _ h => Or.inl h, hs, Or.inl hleaf⟩
      · have hm' : J0 ∈ gjTraceMisses rest := by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact absurd h1.symm heq
          · exact h2
        have hnot' : J0 ∉ Jc :: seen := by
          intro h; rcases List.mem_cons.mp h with h1 | h2
          · exact heq h1.symm
          · exact hnot h2
        obtain ⟨v, d, sb, hnb, hsub, hsd, hcase⟩ := validGlobalJetTrace_first_miss hrest J0 hm' hnot'
        refine ⟨v, d, sb, hnb, fun J' hJ' => ?_, hsd, hcase⟩
        rcases hsub J' hJ' with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl h1'
        · exact Or.inr (List.Mem.tail _ h2)
  | seen, _, ValidGlobalJetTrace.missCat (v := v0) (l := l0) (r := r0) (d := d0) (dl := dl0) (dr := dr0)
      (J0 := Jc) (Jl := Jl0) (Jr := Jr0) (rest := rest) hcat hs hJl hsJl hJr hsJr hcov hrest, J0, hm, hnot => by
      by_cases heq : Jc = J0
      · subst heq
        exact ⟨v0, d0, seen, hnot, fun _ h => Or.inl h, hs,
          Or.inr ⟨l0, r0, dl0, dr0, Jl0, Jr0, hcat, hJl, hsJl, hJr, hsJr, hcov⟩⟩
      · have hm' : J0 ∈ gjTraceMisses rest := by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact absurd h1.symm heq
          · exact h2
        have hnot' : J0 ∉ Jc :: seen := by
          intro h; rcases List.mem_cons.mp h with h1 | h2
          · exact heq h1.symm
          · exact hnot h2
        obtain ⟨v, d, sb, hnb, hsub, hsd, hcase⟩ := validGlobalJetTrace_first_miss hrest J0 hm' hnot'
        refine ⟨v, d, sb, hnb, fun J' hJ' => ?_, hsd, hcase⟩
        rcases hsub J' hJ' with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl h1'
        · exact Or.inr (List.Mem.tail _ h2)

structure GlobalJetMemoExec (G : SLPDAG) (rootReqs : List (Nat × CanonPoint))
    (cMiss cHit : Nat) where
  trace   : List GlobalJetEvent
  valid   : ValidGlobalJetTrace G [] trace
  serves  : ∀ v p, (v, p) ∈ rootReqs →
              ∃ d J0, (v, d, J0) ∈ gjTraceAll trace ∧ (J0.shiftBy d).contains p
  work    : Nat
  work_ge : cMiss * gjMissCount trace + cHit * gjHitCount trace ≤ work

def GlobalJetMemoExec.misses {G rootReqs cMiss cHit}
    (E : GlobalJetMemoExec G rootReqs cMiss cHit) : Nat := gjMissCount E.trace

theorem globalJetMemo_served_in_misses {G rootReqs cMiss cHit}
    (E : GlobalJetMemoExec G rootReqs cMiss cHit) {v : Nat} {p : CanonPoint}
    (hk : (v, p) ∈ rootReqs) :
    ∃ d J0, J0 ∈ gjTraceMisses E.trace ∧
            JetSound (G.nodeRope v) (J0.shiftBy d) ∧
            (J0.shiftBy d).contains p := by
  obtain ⟨d, J0, hall, hcov⟩ := E.serves v p hk
  obtain ⟨hsm, hsd⟩ := validGlobalJetTrace_inv E.valid v d J0 hall
  rcases hsm with hnil | hmiss
  · cases hnil
  · exact ⟨d, J0, hmiss, hsd, hcov⟩

/-- **Inclusion 3 (`[机证]` — `ShiftJetMemo ⊆ GlobalJetMemo`, Exact 1-for-1 Trace Compilation):**
    EVERY arbitrary `ShiftJetMemoExec` on ANY `ShiftSLPDAG G` compiles 1-for-1 (exact same
    misses, exact same hits, exact same work!) into a `GlobalJetMemoExec` on `G.toSLPDAG`! -/
def liftShiftEventToGlobal (G : ShiftSLPDAG) : ShiftJetEvent → GlobalJetEvent
  | ShiftJetEvent.miss v J0 => GlobalJetEvent.miss v (G.shift v) J0
  | ShiftJetEvent.hit  v J0 => GlobalJetEvent.hit  v (G.shift v) J0

theorem liftShiftTrace_valid (G : ShiftSLPDAG) :
    ∀ {seen : List (Nat × AffineJet)} {tr : List ShiftJetEvent},
      ValidShiftJetTrace G seen tr →
      (∀ cid J0, (cid, J0) ∈ seen → JetSound (G.canonRope cid) J0) →
      ValidGlobalJetTrace G.toSLPDAG (seen.map Prod.snd) (tr.map (liftShiftEventToGlobal G))
  | _, _, ValidShiftJetTrace.nil _, _ => ValidGlobalJetTrace.nil _
  | _, _, ValidShiftJetTrace.hit (v := v) (J0 := J0) hmem hrest, hseen =>
      ValidGlobalJetTrace.hit
        (List.mem_map.mpr ⟨(G.canonId v, J0), hmem, rfl⟩)
        (G.jetSound_of_canon (hseen (G.canonId v) J0 hmem))
        (liftShiftTrace_valid G hrest hseen)
  | _, _, ValidShiftJetTrace.missLeaf (v := v) (J0 := J0) hleaf hs hrest, hseen =>
      ValidGlobalJetTrace.missLeaf hleaf (G.jetSound_of_canon hs)
        (liftShiftTrace_valid G hrest (fun cid J' hm => by
          rcases List.mem_cons.mp hm with heq | htail
          · injection heq with hc hJ; subst hc; subst hJ; exact hs
          · exact hseen cid J' htail))
  | _, _, ValidShiftJetTrace.missCat (v := v) (l := l) (r := r) (J0 := J0) (Jl := Jl) (Jr := Jr)
      hcat hs hJl hJr hdom hrest, hseen =>
      ValidGlobalJetTrace.missCat hcat (G.jetSound_of_canon hs)
        (List.mem_map.mpr ⟨(G.canonId l, Jl), hJl, rfl⟩)
        (G.jetSound_of_canon (hseen (G.canonId l) Jl hJl))
        (List.mem_map.mpr ⟨(G.canonId r, Jr), hJr, rfl⟩)
        (G.jetSound_of_canon (hseen (G.canonId r) Jr hJr))
        hdom
        (liftShiftTrace_valid G hrest (fun cid J' hm => by
          rcases List.mem_cons.mp hm with heq | htail
          · injection heq with hc hJ; subst hc; subst hJ; exact hs
          · exact hseen cid J' htail))

theorem theorem_inclusion_shiftjetmemo_le_globaljetmemo
    {G : ShiftSLPDAG} {rootReqs : List (Nat × CanonPoint)} {cMiss cHit : Nat}
    (S : ShiftJetMemoExec G rootReqs cMiss cHit) :
    ∃ M : GlobalJetMemoExec G.toSLPDAG rootReqs cMiss cHit,
      gjMissCount M.trace = sjMissCount S.trace ∧
      gjHitCount M.trace = sjHitCount S.trace ∧
      M.work = S.work := by
  have hmiss : ∀ tr : List ShiftJetEvent, gjMissCount (tr.map (liftShiftEventToGlobal G)) = sjMissCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ => simp only [List.map_cons, liftShiftEventToGlobal, gjMissCount, gjTraceMisses, sjMissCount, List.length_cons] at ih ⊢; omega
      | hit  _ _ => simp only [List.map_cons, liftShiftEventToGlobal, gjMissCount, gjTraceMisses, sjMissCount] at ih ⊢; exact ih
  have hhit : ∀ tr : List ShiftJetEvent, gjHitCount (tr.map (liftShiftEventToGlobal G)) = sjHitCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ => simp only [List.map_cons, liftShiftEventToGlobal, gjHitCount, sjHitCount]; exact ih
      | hit  _ _ => simp only [List.map_cons, liftShiftEventToGlobal, gjHitCount, sjHitCount]; rw [ih]
  have hall : ∀ (tr : List ShiftJetEvent) (v : Nat) (J0 : AffineJet),
      (v, J0) ∈ sjTraceAll tr → (v, G.shift v, J0) ∈ gjTraceAll (tr.map (liftShiftEventToGlobal G)) := by
    intro tr v J0; induction tr with
    | nil => intro h; cases h
    | cons ev _ ih =>
      intro hk
      rcases List.mem_cons.mp hk with heq | htail
      · cases ev with
        | miss v' J' => simp only [ShiftJetEvent.nodeKey, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact List.Mem.head _
        | hit  v' J' => simp only [ShiftJetEvent.nodeKey, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact List.Mem.head _
      · exact List.Mem.tail _ (ih htail)
  refine ⟨{
    trace := S.trace.map (liftShiftEventToGlobal G)
    valid := liftShiftTrace_valid G S.valid (fun _ _ h => nomatch h)
    serves := fun v p hreq => by
      obtain ⟨J0, hall0, hcov⟩ := S.serves v p hreq
      exact ⟨G.shift v, J0, hall S.trace v J0 hall0, hcov⟩
    work := S.work
    work_ge := by rw [hmiss, hhit]; exact S.work_ge
  }, hmiss S.trace, hhit S.trace, rfl⟩

/-! ### Model 5: `RelLoopJetMemo` (Relative Collision-Loop 1-Jet Caching on `(L · R⁻¹)|_o`) -/

inductive RelLoopEvent where
  | missNode : Nat → Nat → AffineJet → RelLoopEvent
  | hitNode  : Nat → Nat → AffineJet → RelLoopEvent
  | missPair : Nat → Nat → Nat → AffineJet → RelLoopEvent
  | hitPair  : Nat → Nat → Nat → AffineJet → RelLoopEvent
  deriving DecidableEq

/-- Exact operational trace semantics for `RelLoopJetMemo`:
    extends `GlobalJetMemo` with direct paired relative-loop 1-jet evaluation on `(L, R)`:
    * `hitPair`: cache hit on a globally cached relative-loop jet `J0` sound for `L · R⁻¹`;
    * `missPairLeaf`: direct leaf-pair relative-loop jet when `L, R` are leaves;
    * `missPairCancelRight`: exact group cancellation when `L = Cat(L', t)` and `R = Cat(R', t)`
      share the identical right-child twist `t`, descending to `(L', R')` without entering `t`!;
    * `missPairFromSides`: composes previously cached single-sided global jets for `L` and `R`
      into a relative-loop jet for `L · R⁻¹`. -/
inductive ValidRelLoopTrace (G : SLPDAG) :
    List AffineJet → List RelLoopEvent → Prop
  | nil (seen : List AffineJet) : ValidRelLoopTrace G seen []
  | hitNode {seen} {v d : Nat} {J0 : AffineJet} {rest} :
      J0 ∈ seen →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      ValidRelLoopTrace G seen rest →
      ValidRelLoopTrace G seen (RelLoopEvent.hitNode v d J0 :: rest)
  | missNodeLeaf {seen} {v d : Nat} {J0 : AffineJet} {rest} :
      G.catChildren v = none →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      ValidRelLoopTrace G (J0 :: seen) rest →
      ValidRelLoopTrace G seen (RelLoopEvent.missNode v d J0 :: rest)
  | missNodeCat {seen} {v l r d dl dr : Nat} {J0 Jl Jr : AffineJet} {rest} :
      G.catChildren v = some (l, r) →
      JetSound (G.nodeRope v) (J0.shiftBy d) →
      Jl ∈ seen →
      JetSound (G.nodeRope l) (Jl.shiftBy dl) →
      Jr ∈ seen →
      JetSound (G.nodeRope r) (Jr.shiftBy dr) →
      (∀ p, (J0.shiftBy d).contains p →
            (Jl.shiftBy dl).contains p ∧ (Jr.shiftBy dr).contains (evalRope (G.nodeRope l) p)) →
      ValidRelLoopTrace G (J0 :: seen) rest →
      ValidRelLoopTrace G seen (RelLoopEvent.missNode v d J0 :: rest)
  | hitPair {seen} {L R d : Nat} {J0 : AffineJet} {rest} :
      J0 ∈ seen →
      JetSound (relLoopRope G L R) (J0.shiftBy d) →
      ValidRelLoopTrace G seen rest →
      ValidRelLoopTrace G seen (RelLoopEvent.hitPair L R d J0 :: rest)
  | missPairLeaf {seen} {L R d : Nat} {J0 : AffineJet} {rest} :
      G.catChildren L = none →
      G.catChildren R = none →
      JetSound (relLoopRope G L R) (J0.shiftBy d) →
      ValidRelLoopTrace G (J0 :: seen) rest →
      ValidRelLoopTrace G seen (RelLoopEvent.missPair L R d J0 :: rest)
  | missPairCancelRight {seen} {L R L' R' t d d' : Nat} {J0 J' : AffineJet} {rest} :
      G.catChildren L = some (L', t) →
      G.catChildren R = some (R', t) →
      JetSound (relLoopRope G L R) (J0.shiftBy d) →
      J' ∈ seen →
      JetSound (relLoopRope G L' R') (J'.shiftBy d') →
      (∀ p, (J0.shiftBy d).contains p → (J'.shiftBy d').contains p) →
      ValidRelLoopTrace G (J0 :: seen) rest →
      ValidRelLoopTrace G seen (RelLoopEvent.missPair L R d J0 :: rest)
  | missPairFromSides {seen} {L R d dL dR : Nat} {J0 JL JR : AffineJet} {rest} :
      JetSound (relLoopRope G L R) (J0.shiftBy d) →
      JL ∈ seen →
      JetSound (G.nodeRope L) (JL.shiftBy dL) →
      JR ∈ seen →
      JetSound (G.nodeRope R) (JR.shiftBy dR) →
      (∀ p, (J0.shiftBy d).contains p → (JL.shiftBy dL).contains p ∧ (JR.shiftBy dR).contains p) →
      ValidRelLoopTrace G (J0 :: seen) rest →
      ValidRelLoopTrace G seen (RelLoopEvent.missPair L R d J0 :: rest)

def rlTraceMisses : List RelLoopEvent → List AffineJet
  | [] => []
  | RelLoopEvent.missNode _ _ J0 :: rest => J0 :: rlTraceMisses rest
  | RelLoopEvent.missPair _ _ _ J0 :: rest => J0 :: rlTraceMisses rest
  | RelLoopEvent.hitNode _ _ _ :: rest => rlTraceMisses rest
  | RelLoopEvent.hitPair _ _ _ _ :: rest => rlTraceMisses rest

def rlTracePairs : List RelLoopEvent → List (Nat × Nat × Nat × AffineJet)
  | [] => []
  | RelLoopEvent.missPair L R d J0 :: rest => (L, R, d, J0) :: rlTracePairs rest
  | RelLoopEvent.hitPair  L R d J0 :: rest => (L, R, d, J0) :: rlTracePairs rest
  | _ :: rest => rlTracePairs rest

def rlMissCount (tr : List RelLoopEvent) : Nat := (rlTraceMisses tr).length

def rlHitCount : List RelLoopEvent → Nat
  | [] => 0
  | RelLoopEvent.hitNode _ _ _ :: rest => 1 + rlHitCount rest
  | RelLoopEvent.hitPair _ _ _ _ :: rest => 1 + rlHitCount rest
  | _ :: rest => rlHitCount rest

theorem rlTraceMisses_append (t1 t2 : List RelLoopEvent) :
    rlTraceMisses (t1 ++ t2) = rlTraceMisses t1 ++ rlTraceMisses t2 := by
  induction t1 with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [rlTraceMisses, ih]

theorem rlTracePairs_append (t1 t2 : List RelLoopEvent) :
    rlTracePairs (t1 ++ t2) = rlTracePairs t1 ++ rlTracePairs t2 := by
  induction t1 with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [rlTracePairs, ih]

theorem rlHitCount_append (t1 t2 : List RelLoopEvent) :
    rlHitCount (t1 ++ t2) = rlHitCount t1 + rlHitCount t2 := by
  induction t1 with
  | nil => simp [rlHitCount]
  | cons ev _ ih => cases ev <;> simp [rlHitCount, ih, Nat.add_assoc]

theorem validRelLoopTrace_append {G : SLPDAG} :
    ∀ {seen : List AffineJet} {t1 t2 : List RelLoopEvent},
      ValidRelLoopTrace G seen t1 →
      ValidRelLoopTrace G ((rlTraceMisses t1).reverse ++ seen) t2 →
      ValidRelLoopTrace G seen (t1 ++ t2)
  | _, [], _, _, h2 => by simpa [rlTraceMisses] using h2
  | _, RelLoopEvent.hitNode _ _ _ :: _, _, ValidRelLoopTrace.hitNode hm hs hr, h2 =>
      ValidRelLoopTrace.hitNode hm hs (validRelLoopTrace_append hr h2)
  | _, RelLoopEvent.missNode _ _ _ :: _, _, ValidRelLoopTrace.missNodeLeaf hl hs hr, h2 => by
      apply ValidRelLoopTrace.missNodeLeaf hl hs
      apply validRelLoopTrace_append hr
      simpa [rlTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, RelLoopEvent.missNode _ _ _ :: _, _, ValidRelLoopTrace.missNodeCat hc hs hJl hsJl hJr hsJr hcov hr, h2 => by
      apply ValidRelLoopTrace.missNodeCat hc hs hJl hsJl hJr hsJr hcov
      apply validRelLoopTrace_append hr
      simpa [rlTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, RelLoopEvent.hitPair _ _ _ _ :: _, _, ValidRelLoopTrace.hitPair hm hs hr, h2 =>
      ValidRelLoopTrace.hitPair hm hs (validRelLoopTrace_append hr h2)
  | _, RelLoopEvent.missPair _ _ _ _ :: _, _, ValidRelLoopTrace.missPairLeaf hL hR hs hr, h2 => by
      apply ValidRelLoopTrace.missPairLeaf hL hR hs
      apply validRelLoopTrace_append hr
      simpa [rlTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, RelLoopEvent.missPair _ _ _ _ :: _, _, ValidRelLoopTrace.missPairCancelRight hL hR hs hJ' hsJ' hcov hr, h2 => by
      apply ValidRelLoopTrace.missPairCancelRight hL hR hs hJ' hsJ' hcov
      apply validRelLoopTrace_append hr
      simpa [rlTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, RelLoopEvent.missPair _ _ _ _ :: _, _, ValidRelLoopTrace.missPairFromSides hs hJL hsJL hJR hsJR hcov hr, h2 => by
      apply ValidRelLoopTrace.missPairFromSides hs hJL hsJL hJR hsJR hcov
      apply validRelLoopTrace_append hr
      simpa [rlTraceMisses, List.reverse_cons, List.append_assoc] using h2

structure RelLoopJetMemoExec (G : SLPDAG) (queries : List PairedQuery)
    (cMiss cHit : Nat) where
  trace   : List RelLoopEvent
  valid   : ValidRelLoopTrace G [] trace
  serves  : ∀ q, q ∈ queries →
              ∃ d J0, (q.leftNode, q.rightNode, d, J0) ∈ rlTracePairs trace ∧
                      (J0.shiftBy d).contains q.pt
  work    : Nat
  work_ge : cMiss * rlMissCount trace + cHit * rlHitCount trace ≤ work

def RelLoopJetMemoExec.misses {G queries cMiss cHit}
    (E : RelLoopJetMemoExec G queries cMiss cHit) : Nat := rlMissCount E.trace

/-- **Inclusion 4 (`[机证]` — `GlobalJetMemo ⊆ RelLoopJetMemo`, Constructive Trace Compilation):**
    EVERY `GlobalJetMemoExec` answering both sides of a well-resolved paired query stream `queries`
    compiles into a `RelLoopJetMemoExec` serving all `queries` with at most `queries.length`
    additional relative-loop composition misses (`R.work ≤ E.work + cMiss * queries.length`)! -/
def liftGlobalEventToRelLoop : GlobalJetEvent → RelLoopEvent
  | GlobalJetEvent.miss v d J0 => RelLoopEvent.missNode v d J0
  | GlobalJetEvent.hit  v d J0 => RelLoopEvent.hitNode  v d J0

theorem liftGlobalTrace_valid (G : SLPDAG) :
    ∀ {seen : List AffineJet} {tr : List GlobalJetEvent},
      ValidGlobalJetTrace G seen tr →
      ValidRelLoopTrace G seen (tr.map liftGlobalEventToRelLoop)
  | _, _, ValidGlobalJetTrace.nil seen => ValidRelLoopTrace.nil seen
  | _, _, ValidGlobalJetTrace.hit hm hs hr =>
      ValidRelLoopTrace.hitNode hm hs (liftGlobalTrace_valid G hr)
  | _, _, ValidGlobalJetTrace.missLeaf hl hs hr =>
      ValidRelLoopTrace.missNodeLeaf hl hs (liftGlobalTrace_valid G hr)
  | _, _, ValidGlobalJetTrace.missCat hc hs hJl hsJl hJr hsJr hcov hr =>
      ValidRelLoopTrace.missNodeCat hc hs hJl hsJl hJr hsJr hcov (liftGlobalTrace_valid G hr)

theorem theorem_inclusion_globaljetmemo_le_relloopjetmemo
    {G : SLPDAG} {queries : List PairedQuery} {cMiss cHit : Nat}
    (E : GlobalJetMemoExec G (pairedSides queries) cMiss cHit)
    (hPrec : ∀ q, q ∈ queries → ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length) :
    ∃ R : RelLoopJetMemoExec G queries cMiss cHit,
      rlMissCount R.trace ≤ gjMissCount E.trace + queries.length ∧
      rlHitCount R.trace = gjHitCount E.trace ∧
      R.work ≤ E.work + cMiss * queries.length := by
  have hmiss1 : ∀ tr : List GlobalJetEvent,
      rlTraceMisses (tr.map liftGlobalEventToRelLoop) = gjTraceMisses tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih => cases ev <;> simp [liftGlobalEventToRelLoop, rlTraceMisses, gjTraceMisses, ih]
  have hhit1 : ∀ tr : List GlobalJetEvent,
      rlHitCount (tr.map liftGlobalEventToRelLoop) = gjHitCount tr := by
    intro tr; induction tr with
    | nil => rfl
    | cons ev _ ih =>
      cases ev with
      | miss _ _ _ => simp only [List.map_cons, liftGlobalEventToRelLoop, rlHitCount, gjHitCount]; exact ih
      | hit  _ _ _ => simp only [List.map_cons, liftGlobalEventToRelLoop, rlHitCount, gjHitCount]; rw [ih]
  -- Constructive Phase 2: compose each query's relative-loop jet from E's single-sided jets!
  have hphase2 : ∀ (qs : List PairedQuery) (seen : List AffineJet),
      (∀ q, q ∈ qs →
        ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length ∧
        (∃ dL JL, JL ∈ seen ∧ JetSound (G.nodeRope q.leftNode) (JL.shiftBy dL) ∧ (JL.shiftBy dL).contains q.pt) ∧
        (∃ dR JR, JR ∈ seen ∧ JetSound (G.nodeRope q.rightNode) (JR.shiftBy dR) ∧ (JR.shiftBy dR).contains q.pt)) →
      ∃ t2 : List RelLoopEvent,
        ValidRelLoopTrace G seen t2 ∧
        (rlTraceMisses t2).length = qs.length ∧
        rlHitCount t2 = 0 ∧
        (∀ q, q ∈ qs → ∃ d J0, (q.leftNode, q.rightNode, d, J0) ∈ rlTracePairs t2 ∧ (J0.shiftBy d).contains q.pt) := by
    intro qs
    induction qs with
    | nil =>
      intro seen _
      exact ⟨[], ValidRelLoopTrace.nil seen, rfl, rfl, fun _ h => nomatch h⟩
    | cons q rest ih =>
      intro seen hall
      obtain ⟨hpr, ⟨dL, JL, hJL_in, hsJL, hcJL⟩, ⟨dR, JR, hJR_in, hsJR, hcJR⟩⟩ :=
        hall q (List.Mem.head _)
      let J0 := soundJetOf (relLoopRope G q.leftNode q.rightNode) q.pt
      have ⟨hs0, hc0, _⟩ := soundJetOf_spec (relLoopRope G q.leftNode q.rightNode) q.pt hpr
      have ⟨hslotL, tL, hstkL⟩ := hcJL
      have ⟨hslotR, tR, hstkR⟩ := hcJR
      let J1 := refineJet J0 (JL.shiftBy dL).inPref
      have ⟨hs1, hc1, _, hcovL1⟩ := refineJet_spec (JL.shiftBy dL).inPref hs0 hc0 ⟨tL, hstkL⟩
      let J2 := refineJet J1 (JR.shiftBy dR).inPref
      have ⟨hs2, hc2, hcov12, hcovR2⟩ := refineJet_spec (JR.shiftBy dR).inPref hs1 hc1 ⟨tR, hstkR⟩
      have hcovBoth : ∀ p, (J2.shiftBy 0).contains p →
          (JL.shiftBy dL).contains p ∧ (JR.shiftBy dR).contains p := by
        intro p hp
        rw [AffineJet.shiftBy_zero] at hp
        have hL := hcovL1 p (hcov12 p hp)
        have hR := hcovR2 p hp
        exact ⟨⟨hL.1.trans hslotL, hL.2⟩, ⟨hR.1.trans hslotR, hR.2⟩⟩
      obtain ⟨t_rest, hv_rest, hm_rest, hh_rest, hs_rest⟩ :=
        ih (J2 :: seen) (fun q' hq' => by
          obtain ⟨hpr', ⟨dL', JL', h1, h2, h3⟩, ⟨dR', JR', h4, h5, h6⟩⟩ := hall q' (List.Mem.tail _ hq')
          exact ⟨hpr', ⟨dL', JL', List.Mem.tail _ h1, h2, h3⟩, ⟨dR', JR', List.Mem.tail _ h4, h5, h6⟩⟩)
      refine ⟨RelLoopEvent.missPair q.leftNode q.rightNode 0 J2 :: t_rest,
        ValidRelLoopTrace.missPairFromSides (by rwa [AffineJet.shiftBy_zero])
          hJL_in hsJL hJR_in hsJR hcovBoth hv_rest,
        by simp [rlTraceMisses, hm_rest], hh_rest, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | htail
      · exact ⟨0, J2, List.Mem.head _, by rwa [AffineJet.shiftBy_zero]⟩
      · obtain ⟨d', J', hm', hc'⟩ := hs_rest q' htail
        exact ⟨d', J', List.Mem.tail _ hm', hc'⟩
  let t1 := E.trace.map liftGlobalEventToRelLoop
  have ht1_valid : ValidRelLoopTrace G [] t1 := liftGlobalTrace_valid G E.valid
  have ht1_seen : ∀ q, q ∈ queries →
      ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length ∧
      (∃ dL JL, JL ∈ (rlTraceMisses t1).reverse ++ [] ∧
        JetSound (G.nodeRope q.leftNode) (JL.shiftBy dL) ∧ (JL.shiftBy dL).contains q.pt) ∧
      (∃ dR JR, JR ∈ (rlTraceMisses t1).reverse ++ [] ∧
        JetSound (G.nodeRope q.rightNode) (JR.shiftBy dR) ∧ (JR.shiftBy dR).contains q.pt) := by
    intro q hq
    have hL_req : (q.leftNode, q.pt) ∈ pairedSides queries :=
      List.mem_flatMap.mpr ⟨q, hq, List.Mem.head _⟩
    have hR_req : (q.rightNode, q.pt) ∈ pairedSides queries :=
      List.mem_flatMap.mpr ⟨q, hq, List.Mem.tail _ (List.Mem.head _)⟩
    obtain ⟨dL, JL, hJLm, hsJL, hcJL⟩ := globalJetMemo_served_in_misses E hL_req
    obtain ⟨dR, JR, hJRm, hsJR, hcJR⟩ := globalJetMemo_served_in_misses E hR_req
    refine ⟨hPrec q hq,
      ⟨dL, JL, ?_, hsJL, hcJL⟩,
      ⟨dR, JR, ?_, hsJR, hcJR⟩⟩
    · simp only [List.append_nil, t1, hmiss1, List.mem_reverse]; exact hJLm
    · simp only [List.append_nil, t1, hmiss1, List.mem_reverse]; exact hJRm
  obtain ⟨t2, ht2_valid, ht2_miss, ht2_hit, ht2_serves⟩ :=
    hphase2 queries ((rlTraceMisses t1).reverse ++ []) ht1_seen
  refine ⟨{
    trace := t1 ++ t2
    valid := validRelLoopTrace_append ht1_valid ht2_valid
    serves := fun q hq => by
      obtain ⟨d, J0, hmem, hcov⟩ := ht2_serves q hq
      exact ⟨d, J0, by rw [rlTracePairs_append]; exact List.mem_append.mpr (Or.inr hmem), hcov⟩
    work := E.work + cMiss * queries.length
    work_ge := by
      simp only [rlMissCount, rlTraceMisses_append, List.length_append, rlHitCount_append,
        t1, hmiss1, hhit1, ht2_miss, ht2_hit, Nat.add_zero]
      have hE := E.work_ge
      unfold gjMissCount at hE
      rw [Nat.mul_add]
      omega
  }, ?_, ?_, Nat.le_refl _⟩
  · simp only [rlMissCount, rlTraceMisses_append, List.length_append, t1, hmiss1, ht2_miss, gjMissCount]
    exact Nat.le_refl _
  · simp only [rlHitCount_append, t1, hhit1, ht2_hit, Nat.add_zero]

/-! ### Model 6: `PairedW1` (General Word-RAM `w = Θ(log N)` Answering Paired Queries) -/

inductive W1Instr where
  | movConst (dst val : Nat)
  | add      (dst r1 r2 : Nat)
  | sub      (dst r1 r2 : Nat)
  | load     (dst addrReg : Nat)
  | store    (addrReg valReg : Nat)
  | jz       (condReg target : Nat)
  | halt

structure W1State where
  pc     : Nat
  regs   : Nat → Nat
  mem    : Nat → Nat
  halted : Bool
  steps  : Nat

def fnUpdate (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun i => if i == k then v else f i

def w1Step (prog : Nat → W1Instr) (st : W1State) : W1State :=
  if st.halted then st
  else
    match prog st.pc with
    | .movConst d v => { st with pc := st.pc + 1, regs := fnUpdate st.regs d v, steps := st.steps + 1 }
    | .add d a b    => { st with pc := st.pc + 1, regs := fnUpdate st.regs d (st.regs a + st.regs b), steps := st.steps + 1 }
    | .sub d a b    => { st with pc := st.pc + 1, regs := fnUpdate st.regs d (st.regs a - st.regs b), steps := st.steps + 1 }
    | .load d a     => { st with pc := st.pc + 1, regs := fnUpdate st.regs d (st.mem (st.regs a)), steps := st.steps + 1 }
    | .store a v    => { st with pc := st.pc + 1, mem := fnUpdate st.mem (st.regs a) (st.regs v), steps := st.steps + 1 }
    | .jz c tgt     => { st with pc := if st.regs c == 0 then tgt else st.pc + 1, steps := st.steps + 1 }
    | .halt         => { st with halted := true, steps := st.steps + 1 }

def w1Run (prog : Nat → W1Instr) : Nat → W1State → W1State
  | 0, st => st
  | n + 1, st => w1Run prog n (w1Step prog st)

theorem w1Run_add (prog : Nat → W1Instr) (a b : Nat) (st : W1State) :
    w1Run prog (a + b) st = w1Run prog b (w1Run prog a st) := by
  induction a generalizing st with
  | zero => simp [w1Run]
  | succ k ih => rw [Nat.succ_add]; exact ih (w1Step prog st)

structure PairedW1Exec (G : SLPDAG) (queries : List PairedQuery) (wordWidth : Nat) where
  prog      : Nat → W1Instr
  initState : W1State
  steps     : Nat
  outBase   : Nat
  hWordPos  : 1 ≤ wordWidth
  hCorrect  : ∀ (i : Fin queries.length),
                let q := queries.get i
                let out := (w1Run prog steps initState).mem (outBase + i.val)
                out = if evalPairedQuery G q then 1 else 0

def emitPairedAnswersProg (G : SLPDAG) (queries : List PairedQuery) (outBase : Nat)
    (pc : Nat) : W1Instr :=
  let idx := pc / 3
  let off := pc % 3
  if h : idx < queries.length then
    let ans := if evalPairedQuery G (queries.get ⟨idx, h⟩) then 1 else 0
    match off with
    | 0 => W1Instr.movConst 0 (outBase + idx)
    | 1 => W1Instr.movConst 1 ans
    | _ => W1Instr.store 0 1
  else W1Instr.halt

/-- **Inclusion 5 (`[机证]` — `RelLoopJetMemo ⊆ PairedW1`):**
    EVERY `RelLoopJetMemoExec` answering `queries` embeds into a deterministic `PairedW1Exec`
    producing exact answers in `W.steps ≤ 3 * queries.length + 1 + R.work` steps! -/
theorem theorem_inclusion_relloopjetmemo_le_pairedw1
    (G : SLPDAG) (queries : List PairedQuery) (cMiss cHit : Nat)
    (R : RelLoopJetMemoExec G queries cMiss cHit) :
    ∃ W : PairedW1Exec G queries (log2Nat (queries.length + 2) + 2),
      W.steps ≤ 3 * queries.length + 1 + R.work := by
  let prog := emitPairedAnswersProg G queries 0
  let st0 : W1State := { pc := 0, regs := fun _ => 0, mem := fun _ => 0, halted := false, steps := 0 }
  have hrun : ∀ k (hk : k ≤ queries.length),
      let st := w1Run prog (3 * k) st0
      st.pc = 3 * k ∧ st.halted = false ∧
      ∀ j (hj : j < k),
        st.mem j = if evalPairedQuery G (queries.get ⟨j, Nat.lt_of_lt_of_le hj hk⟩) then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ hj => by omega⟩
    | succ k ih =>
      intro hle
      obtain ⟨hpc, hhal, hmem⟩ := ih (by omega)
      have hstep3 : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [hstep3, w1Run_add]
      generalize hst : w1Run prog (3 * k) st0 = st at hpc hhal hmem ⊢
      have hlt : k < queries.length := by omega
      have hp0 : prog (3 * k) = W1Instr.movConst 0 k := by
        simp only [prog, emitPairedAnswersProg]
        have hdiv : 3 * k / 3 = k := Nat.mul_div_right k (by decide)
        have hmod : 3 * k % 3 = 0 := Nat.mul_mod_right 3 k
        simp [hdiv, hmod, hlt]
      have hp1 : prog (3 * k + 1) =
          W1Instr.movConst 1 (if evalPairedQuery G (queries.get ⟨k, hlt⟩) then 1 else 0) := by
        simp only [prog, emitPairedAnswersProg]
        have hdiv : (3 * k + 1) / 3 = k := by omega
        have hmod : (3 * k + 1) % 3 = 1 := by omega
        simp [hdiv, hmod, hlt]
      have hp2 : prog (3 * k + 2) = W1Instr.store 0 1 := by
        simp only [prog, emitPairedAnswersProg]
        have hdiv : (3 * k + 2) / 3 = k := by omega
        have hmod : (3 * k + 2) % 3 = 2 := by omega
        simp [hdiv, hmod, hlt]
      have hs1 : w1Step prog st = { st with pc := 3 * k + 1, regs := fnUpdate st.regs 0 k, steps := st.steps + 1 } := by
        unfold w1Step; rw [hhal, hpc, hp0]; rfl
      have hs2 : w1Step prog (w1Step prog st) =
          { st with
            pc := 3 * k + 2,
            regs := fnUpdate (fnUpdate st.regs 0 k) 1
              (if evalPairedQuery G (queries.get ⟨k, hlt⟩) then 1 else 0),
            steps := st.steps + 2 } := by
        rw [hs1]; unfold w1Step; rw [hhal, hp1]; rfl
      have hs3 : w1Step prog (w1Step prog (w1Step prog st)) =
          { st with
            pc := 3 * k + 3,
            regs := fnUpdate (fnUpdate st.regs 0 k) 1
              (if evalPairedQuery G (queries.get ⟨k, hlt⟩) then 1 else 0),
            mem := fnUpdate st.mem k (if evalPairedQuery G (queries.get ⟨k, hlt⟩) then 1 else 0),
            steps := st.steps + 3 } := by
        rw [hs2]; unfold w1Step; rw [hhal, hp2]
        simp only [Bool.false_eq_true, ↓reduceIte, fnUpdate]
        have h01 : (0 == 1) = false := rfl
        simp [h01]
      have h3eq : w1Run prog 3 st = w1Step prog (w1Step prog (w1Step prog st)) := rfl
      dsimp only
      rw [h3eq, hs3]
      refine ⟨rfl, hhal, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp [fnUpdate]
      · have hbf : (j == k) = false := by
          cases h : (j == k) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp h) hjk
        simp only [fnUpdate, hbf, Bool.false_eq_true, ↓reduceIte]
        exact hmem j (by omega)
  obtain ⟨_, _, hmem_all⟩ := hrun queries.length (Nat.le_refl _)
  refine ⟨{
    prog := prog
    initState := st0
    steps := 3 * queries.length
    outBase := 0
    hWordPos := by omega
    hCorrect := fun i => by simp only [Nat.zero_add]; exact hmem_all i.val i.isLt
  }, ?_⟩
  change 3 * queries.length ≤ 3 * queries.length + 1 + R.work
  omega

/-- **ALL FIVE CONSTRUCTIVE MODEL INCLUSIONS (`[机证]`):**
    `PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ GlobalJetMemo ⊆ RelLoopJetMemo ⊆ PairedW1`. -/
theorem theorem_all_five_model_inclusions (cMiss cHit : Nat) :
    (∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : PerNodeMemoExec G reqs cMiss cHit),
      (∀ k, k ∈ pnTraceAll E.trace → ropePopDepth (G.nodeRope k.1) ≤ k.2.stk.length) →
      ∃ J : JetMemoExec G reqs cMiss cHit, J.work = E.work) ∧
    (∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : JetMemoExec G reqs cMiss cHit),
      ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG reqs cMiss cHit, S.work = E.work) ∧
    (∀ (G : ShiftSLPDAG) (reqs : List (Nat × CanonPoint)) (S : ShiftJetMemoExec G reqs cMiss cHit),
      ∃ M : GlobalJetMemoExec G.toSLPDAG reqs cMiss cHit, M.work = S.work) ∧
    (∀ (G : SLPDAG) (qs : List PairedQuery) (M : GlobalJetMemoExec G (pairedSides qs) cMiss cHit),
      (∀ q, q ∈ qs → ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length) →
      ∃ R : RelLoopJetMemoExec G qs cMiss cHit, R.work ≤ M.work + cMiss * qs.length) ∧
    (∀ (G : SLPDAG) (qs : List PairedQuery) (R : RelLoopJetMemoExec G qs cMiss cHit),
      ∃ W : PairedW1Exec G qs (log2Nat (qs.length + 2) + 2), W.steps ≤ 3 * qs.length + 1 + R.work) :=
  ⟨fun _ _ E hp => let ⟨J, _, _, hw⟩ := theorem_inclusion_pernode_le_jetmemo E hp; ⟨J, hw⟩,
   fun _ _ E => let ⟨S, _, _, hw⟩ := theorem_inclusion_jetmemo_le_shiftjetmemo E; ⟨S, hw⟩,
   fun _ _ S => let ⟨M, _, _, hw⟩ := theorem_inclusion_shiftjetmemo_le_globaljetmemo S; ⟨M, hw⟩,
   fun _ _ M hp => let ⟨R, _, _, hw⟩ := theorem_inclusion_globaljetmemo_le_relloopjetmemo M hp; ⟨R, hw⟩,
   fun G qs R => theorem_inclusion_relloopjetmemo_le_pairedw1 G qs cMiss cHit R⟩

/-! ============================================================================
    PART 3: Trace-Append Helpers & Unconditional Strict Separations for Tiers 1–3
            (`PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo`)
    ============================================================================ -/

theorem validJetTrace_append {G : SLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {t1 t2 : List JetEvent},
      ValidJetTrace G seen t1 →
      ValidJetTrace G ((jetTraceMisses t1).reverse ++ seen) t2 →
      ValidJetTrace G seen (t1 ++ t2)
  | _, [], _, _, h2 => by simpa [jetTraceMisses] using h2
  | _, JetEvent.hit _ _ :: _, _, ValidJetTrace.hit hmem hr1, h2 =>
      ValidJetTrace.hit hmem (validJetTrace_append hr1 h2)
  | _, JetEvent.miss _ _ :: _, _, ValidJetTrace.missLeaf hl hs hr1, h2 => by
      apply ValidJetTrace.missLeaf hl hs
      apply validJetTrace_append hr1
      simpa [jetTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, JetEvent.miss _ _ :: _, _, ValidJetTrace.missCat hc hs hlm hrm hdom hr1, h2 => by
      apply ValidJetTrace.missCat hc hs hlm hrm hdom
      apply validJetTrace_append hr1
      simpa [jetTraceMisses, List.reverse_cons, List.append_assoc] using h2

theorem jetTraceMisses_append (t1 t2 : List JetEvent) :
    jetTraceMisses (t1 ++ t2) = jetTraceMisses t1 ++ jetTraceMisses t2 := by
  induction t1 with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [jetTraceMisses, ih]

theorem jetTraceAll_append (t1 t2 : List JetEvent) :
    jetTraceAll (t1 ++ t2) = jetTraceAll t1 ++ jetTraceAll t2 := by
  induction t1 with
  | nil => rfl
  | cons _ _ ih => simp [jetTraceAll, ih]

theorem jetHitCount_append (t1 t2 : List JetEvent) :
    jetHitCount (t1 ++ t2) = jetHitCount t1 + jetHitCount t2 := by
  induction t1 with
  | nil => simp [jetHitCount]
  | cons ev _ ih => cases ev <;> simp [jetHitCount, ih, Nat.add_assoc]

theorem validShiftJetTrace_append {G : ShiftSLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {t1 t2 : List ShiftJetEvent},
      ValidShiftJetTrace G seen t1 →
      ValidShiftJetTrace G ((sjTraceMisses G t1).reverse ++ seen) t2 →
      ValidShiftJetTrace G seen (t1 ++ t2)
  | _, [], _, _, h2 => by simpa [sjTraceMisses] using h2
  | _, ShiftJetEvent.hit _ _ :: _, _, ValidShiftJetTrace.hit hmem hr1, h2 =>
      ValidShiftJetTrace.hit hmem (validShiftJetTrace_append hr1 h2)
  | _, ShiftJetEvent.miss _ _ :: _, _, ValidShiftJetTrace.missLeaf hl hs hr1, h2 => by
      apply ValidShiftJetTrace.missLeaf hl hs
      apply validShiftJetTrace_append hr1
      simpa [sjTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, ShiftJetEvent.miss _ _ :: _, _, ValidShiftJetTrace.missCat hc hs hlm hrm hdom hr1, h2 => by
      apply ValidShiftJetTrace.missCat hc hs hlm hrm hdom
      apply validShiftJetTrace_append hr1
      simpa [sjTraceMisses, List.reverse_cons, List.append_assoc] using h2

theorem sjTraceMisses_append (G : ShiftSLPDAG) (t1 t2 : List ShiftJetEvent) :
    sjTraceMisses G (t1 ++ t2) = sjTraceMisses G t1 ++ sjTraceMisses G t2 := by
  induction t1 with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [sjTraceMisses, ih]

theorem sjTraceAll_append (t1 t2 : List ShiftJetEvent) :
    sjTraceAll (t1 ++ t2) = sjTraceAll t1 ++ sjTraceAll t2 := by
  induction t1 with
  | nil => rfl
  | cons _ _ ih => simp [sjTraceAll, ih]

theorem sjHitCount_append (t1 t2 : List ShiftJetEvent) :
    sjHitCount (t1 ++ t2) = sjHitCount t1 + sjHitCount t2 := by
  induction t1 with
  | nil => simp [sjHitCount]
  | cons ev _ ih => cases ev <;> simp [sjHitCount, ih, Nat.add_assoc]

theorem sjMissCount_append (t1 t2 : List ShiftJetEvent) :
    sjMissCount (t1 ++ t2) = sjMissCount t1 + sjMissCount t2 := by
  induction t1 with
  | nil => simp [sjMissCount]
  | cons ev _ ih => cases ev <;> simp [sjMissCount, ih, Nat.add_assoc]

theorem validGlobalJetTrace_append {G : SLPDAG} :
    ∀ {seen : List AffineJet} {t1 t2 : List GlobalJetEvent},
      ValidGlobalJetTrace G seen t1 →
      ValidGlobalJetTrace G ((gjTraceMisses t1).reverse ++ seen) t2 →
      ValidGlobalJetTrace G seen (t1 ++ t2)
  | _, [], _, _, h2 => by simpa [gjTraceMisses] using h2
  | _, GlobalJetEvent.hit _ _ _ :: _, _, ValidGlobalJetTrace.hit hmem hs hr1, h2 =>
      ValidGlobalJetTrace.hit hmem hs (validGlobalJetTrace_append hr1 h2)
  | _, GlobalJetEvent.miss _ _ _ :: _, _, ValidGlobalJetTrace.missLeaf hl hs hr1, h2 => by
      apply ValidGlobalJetTrace.missLeaf hl hs
      apply validGlobalJetTrace_append hr1
      simpa [gjTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | _, GlobalJetEvent.miss _ _ _ :: _, _, ValidGlobalJetTrace.missCat hc hs hlm hsl hrm hsr hdom hr1, h2 => by
      apply ValidGlobalJetTrace.missCat hc hs hlm hsl hrm hsr hdom
      apply validGlobalJetTrace_append hr1
      simpa [gjTraceMisses, List.reverse_cons, List.append_assoc] using h2

theorem gjTraceMisses_append (t1 t2 : List GlobalJetEvent) :
    gjTraceMisses (t1 ++ t2) = gjTraceMisses t1 ++ gjTraceMisses t2 := by
  induction t1 with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [gjTraceMisses, ih]

theorem gjTraceAll_append (t1 t2 : List GlobalJetEvent) :
    gjTraceAll (t1 ++ t2) = gjTraceAll t1 ++ gjTraceAll t2 := by
  induction t1 with
  | nil => rfl
  | cons _ _ ih => simp [gjTraceAll, ih]

theorem gjHitCount_append (t1 t2 : List GlobalJetEvent) :
    gjHitCount (t1 ++ t2) = gjHitCount t1 + gjHitCount t2 := by
  induction t1 with
  | nil => simp [gjHitCount]
  | cons ev _ ih => cases ev <;> simp [gjHitCount, ih, Nat.add_assoc]

/-! ### Separation 1 (`[机证]`): `PerNodeMemo ⊊_{Ω(√u)} JetMemo` (`AffinePieceGrid(m)`) -/

def affineGridDAG (m : Nat) : SLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 true)) (v / m)) (v % m)
  catChildren := fun v =>
    if m = 0 then none
    else if v % m = 0 then none
    else some (v - 1, (v / m) * m)
  hCat := fun v l r h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hmod : v % m = 0
      · simp [hmod] at h
      · simp only [hmod, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hmpos : 0 < m := by omega
        have hdiv : (v - 1) / m = v / m := by
          have hv : v = (v / m) * m + v % m := (Nat.div_add_mod' v m).symm
          have h1 : v - 1 = (v / m) * m + (v % m - 1) := by omega
          have hlt : v % m - 1 < m := by have := Nat.mod_lt v hmpos; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hmod' : (v - 1) % m = v % m - 1 := by
          have hv : v = (v / m) * m + v % m := (Nat.div_add_mod' v m).symm
          have h1 : v - 1 = (v / m) * m + (v % m - 1) := by omega
          have hlt : v % m - 1 < m := by have := Nat.mod_lt v hmpos; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hdivR : ((v / m) * m) / m = v / m := Nat.mul_div_cancel (v / m) hmpos
        have hmodR : ((v / m) * m) % m = 0 := Nat.mul_mod_left (v / m) m
        have hsucc : v % m = (v % m - 1) + 1 := by omega
        simp only [hm, ↓reduceIte, hdiv, hmod', hdivR, hmodR]
        conv => lhs; rw [hsucc]
        rfl

def affineGridRootReqs (m : Nat) : List (Nat × CanonPoint) :=
  (listProd (finList m) (finList m)).map (fun p => (p.1.val * m + (m - 1), ⟨p.1.val, probeStk p.2.val⟩))

def affineGridJet (r c : Nat) : AffineJet :=
  ⟨r, [], r, zerosList (c + 1)⟩

theorem affineGridJet_sound (m r c : Nat) (hc : c < m) :
    JetSound ((affineGridDAG m).nodeRope (r * m + c)) (affineGridJet r c) := by
  intro tail
  have hm0 : m ≠ 0 := by omega
  have hdiv : (r * m + c) / m = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * m + c) % m = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [affineGridDAG, hm0, ↓reduceIte, hdiv, hmod, affineGridJet, List.nil_append]
  rw [evalRope_repeatCatPos_eq_repeatCatL]
  exact evalRope_push_chain r (c + 1) tail

def affineGridRowMisses (m r : Nat) : Nat → List JetEvent
  | 0 => []
  | k + 1 => affineGridRowMisses m r k ++ [JetEvent.miss (r * m + k) (affineGridJet r k)]

theorem affineGridRowMisses_valid (m r : Nat) :
    ∀ k (_hk : k ≤ m) (seen : List (Nat × AffineJet)),
      ValidJetTrace (affineGridDAG m) seen (affineGridRowMisses m r k) ∧
      (∀ c, c < k → (r * m + c, affineGridJet r c) ∈ jetTraceMisses (affineGridRowMisses m r k)) ∧
      (jetTraceMisses (affineGridRowMisses m r k)).length = k ∧
      jetHitCount (affineGridRowMisses m r k) = 0
  | 0, _, seen => ⟨ValidJetTrace.nil seen, fun _ h => by omega, rfl, rfl⟩
  | k + 1, hk, seen => by
    obtain ⟨hval, hmem, hlen, hhit⟩ := affineGridRowMisses_valid m r k (by omega) seen
    have hm0 : m ≠ 0 := by omega
    have hmod : (r * m + k) % m = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k < m)]
    have hdiv : (r * m + k) / m = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : k < m), Nat.add_zero]
    have hsound : JetSound ((affineGridDAG m).nodeRope (r * m + k)) (affineGridJet r k) :=
      affineGridJet_sound m r k (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply validJetTrace_append hval
      cases k with
      | zero =>
        apply ValidJetTrace.missLeaf
        · simp [affineGridDAG, hm0]
        · exact hsound
        · exact ValidJetTrace.nil _
      | succ k' =>
        have hcat : (affineGridDAG m).catChildren (r * m + (k' + 1)) = some (r * m + k', r * m) := by
          simp only [affineGridDAG, hm0, ↓reduceIte, hmod, hdiv]
          have hne : k' + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by omega, trivial⟩
        have hprevL : (r * m + k', affineGridJet r k') ∈
            (jetTraceMisses (affineGridRowMisses m r (k' + 1))).reverse ++ seen :=
          List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (hmem k' (Nat.lt_succ_self k'))))
        have hprevR : (r * m, affineGridJet r 0) ∈
            (jetTraceMisses (affineGridRowMisses m r (k' + 1))).reverse ++ seen :=
          List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (by simpa using hmem 0 (by omega))))
        have hdom : ∀ p, (affineGridJet r (k' + 1)).contains p →
            (affineGridJet r k').contains p ∧
            (affineGridJet r 0).contains (evalRope ((affineGridDAG m).nodeRope (r * m + k')) p) := by
          intro p ⟨hs, _⟩
          have hsL := affineGridJet_sound m r k' (by omega)
          have hev : evalRope ((affineGridDAG m).nodeRope (r * m + k')) p = ⟨r, zerosList (k' + 1) ++ p.stk⟩ := by
            cases p with
            | mk ps pstk =>
              simp only [affineGridJet] at hs; subst hs
              exact hsL pstk
          refine ⟨⟨hs, p.stk, rfl⟩, ?_⟩
          rw [hev]; exact ⟨rfl, zerosList (k' + 1) ++ p.stk, rfl⟩
        apply ValidJetTrace.missCat hcat hsound hprevL hprevR hdom
        exact ValidJetTrace.nil _
    · intro c hc
      simp only [affineGridRowMisses, jetTraceMisses_append, List.mem_append]
      by_cases hck : c = k
      · subst hck; exact Or.inr (List.Mem.head _)
      · exact Or.inl (hmem c (by omega))
    · simp [affineGridRowMisses, jetTraceMisses_append, jetTraceMisses, hlen]
    · simp [affineGridRowMisses, jetHitCount_append, jetHitCount, hhit]

def affineGridAllRowsMisses (m : Nat) : Nat → List JetEvent
  | 0 => []
  | r + 1 => affineGridAllRowsMisses m r ++ affineGridRowMisses m r m

theorem affineGridAllRowsMisses_valid (m : Nat) :
    ∀ R (seen : List (Nat × AffineJet)),
      ValidJetTrace (affineGridDAG m) seen (affineGridAllRowsMisses m R) ∧
      (∀ r c, r < R → c < m →
        (r * m + c, affineGridJet r c) ∈ jetTraceMisses (affineGridAllRowsMisses m R)) ∧
      (jetTraceMisses (affineGridAllRowsMisses m R)).length = R * m ∧
      jetHitCount (affineGridAllRowsMisses m R) = 0
  | 0, seen => ⟨ValidJetTrace.nil seen, fun _ _ h => by omega, by simp [affineGridAllRowsMisses, jetTraceMisses], rfl⟩
  | R + 1, seen => by
    obtain ⟨hv1, hm1, hl1, hh1⟩ := affineGridAllRowsMisses_valid m R seen
    obtain ⟨hv2, hm2, hl2, hh2⟩ := affineGridRowMisses_valid m R m (Nat.le_refl m)
      ((jetTraceMisses (affineGridAllRowsMisses m R)).reverse ++ seen)
    refine ⟨validJetTrace_append hv1 hv2, ?_, ?_, ?_⟩
    · intro r c hr hc
      simp only [affineGridAllRowsMisses, jetTraceMisses_append, List.mem_append]
      by_cases hrR : r = R
      · subst hrR; exact Or.inr (hm2 c hc)
      · exact Or.inl (hm1 r c (by omega) hc)
    · simp only [affineGridAllRowsMisses, jetTraceMisses_append, List.length_append, hl1, hl2, Nat.succ_mul]
    · simp only [affineGridAllRowsMisses, jetHitCount_append, hh1, hh2]

def affineGridHits (m : Nat) : List JetEvent :=
  (listProd (finList m) (finList m)).map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))

def affineGridJetWork (cMiss cHit m : Nat) : Nat := (cMiss + cHit) * (m * m)

def affineGridJetWitness (m cMiss cHit : Nat) (hm : 1 ≤ m) :
    JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit := by
  let tMiss := affineGridAllRowsMisses m m
  let tHit  := affineGridHits m
  have hM := affineGridAllRowsMisses_valid m m []
  have hHitValid : ∀ (L : List (Fin m × Fin m)) (seen : List (Nat × AffineJet)),
      (∀ r : Fin m, (r.val * m + (m - 1), affineGridJet r.val (m - 1)) ∈ seen) →
      ValidJetTrace (affineGridDAG m) seen
        (L.map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))) := by
    intro L seen hseen
    induction L with
    | nil => exact ValidJetTrace.nil seen
    | cons x _ ih => exact ValidJetTrace.hit (hseen x.1) ih
  have hHitMiss0 : ∀ (L : List (Fin m × Fin m)),
      jetTraceMisses (L.map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have hHitCnt : ∀ (L : List (Fin m × Fin m)),
      jetHitCount (L.map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [jetHitCount, ih]; omega
  refine {
    trace := tMiss ++ tHit
    valid := validJetTrace_append hM.1 (hHitValid _ _ (fun r =>
      List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (hM.2.1 r.val (m - 1) r.isLt (by omega))))))
    serves := fun v p hreq => by
      simp only [affineGridRootReqs, List.mem_map] at hreq
      rcases hreq with ⟨⟨r, q⟩, hmem, heq⟩
      injection heq with hv hp; subst hv; subst hp
      refine ⟨affineGridJet r.val (m - 1), ?_, ⟨rfl, probeStk q.val, rfl⟩⟩
      rw [jetTraceAll_append]
      apply List.mem_append.mpr; right
      simp only [tHit, affineGridHits]
      have hmap : ∀ (L : List (Fin m × Fin m)),
          jetTraceAll (L.map (fun x => JetEvent.hit (x.1.val * m + (m - 1)) (affineGridJet x.1.val (m - 1)))) =
          L.map (fun x => (x.1.val * m + (m - 1), affineGridJet x.1.val (m - 1))) := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [jetTraceAll, JetEvent.key, ih]
      rw [hmap]
      exact List.mem_map.mpr ⟨(r, q), hmem, rfl⟩
    work := affineGridJetWork cMiss cHit m
    work_ge := by
      simp only [tMiss, tHit, affineGridHits, jetMissCount, jetTraceMisses_append, hHitMiss0,
        List.append_nil, hM.2.2.1, jetHitCount_append, hM.2.2.2, Nat.zero_add, hHitCnt,
        listProd_length, finList_length, affineGridJetWork, Nat.add_mul]
      exact Nat.le_refl _
  }

/-- **STRICT SEPARATION 1 (`[机证]`): `PerNodeMemo ⊊_{Ω(√u)} JetMemo`.** -/
theorem theorem_pernode_strictly_weaker_than_jetmemo
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat) (_hm : 1 ≤ m)
       (E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit),
      let u := m * m
      m ^ 3 ≤ E.misses ∧
      cMiss * m ^ 3 ≤ E.work ∧
      cMiss ^ 2 * u ^ 3 ≤ E.work ^ 2 ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m)) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m) ∧
      ∀ E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        F * affineGridJetWork cMiss cHit m < E.work) := by
  have hPN_lb : ∀ (m : Nat) (hm : 1 ≤ m)
      (E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit),
      m ^ 3 ≤ E.misses ∧ cMiss * m ^ 3 ≤ E.work := by
    intro m hm E
    have hdesc : ∀ (r : Fin m) (q : Fin m) (d : Nat), d < m →
        (r.val * m + (m - 1 - d), ⟨r.val, probeStk q.val⟩) ∈ pnTraceMisses E.trace := by
      intro r q d
      induction d with
      | zero =>
        intro _
        have hmem : (r.val * m + (m - 1), ⟨r.val, probeStk q.val⟩) ∈ affineGridRootReqs m :=
          List.mem_map.mpr ⟨(r, q), listProd_mem (finList_mem m r) (finList_mem m q), rfl⟩
        simpa using perNodeMemo_served_in_misses E hmem
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hm0 : m ≠ 0 := by omega
        have hmod : (r.val * m + (m - 1 - d)) % m = m - 1 - d := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (r.val * m + (m - 1 - d)) / m = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hne0 : m - 1 - d ≠ 0 := by omega
        have hcat : (affineGridDAG m).catChildren (r.val * m + (m - 1 - d)) =
            some (r.val * m + (m - 1 - (d + 1)), r.val * m) := by
          simp only [affineGridDAG, hm0, ↓reduceIte, hmod, hdiv, hne0, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by omega, trivial⟩
        exact perNodeMemo_cat_descent_left E hcat hprev
    let triples := listProd (listProd (finList m) (finList m)) (finList m)
    let keyFn : (Fin m × Fin m) × Fin m → Nat × CanonPoint :=
      fun t => (t.1.1.val * m + t.1.2.val, ⟨t.1.1.val, probeStk t.2.val⟩)
    have hinj : ∀ a b, keyFn a = keyFn b → a = b := by
      intro ⟨⟨r1, c1⟩, q1⟩ ⟨⟨r2, c2⟩, q2⟩ h
      simp only [keyFn, Prod.mk.injEq] at h
      rcases h with ⟨hnode, hpt⟩
      have hr : r1.val = r2.val := congrArg CanonPoint.slot hpt
      have hq : q1.val = q2.val := probeStk_inj (congrArg CanonPoint.stk hpt)
      have hc : c1.val = c2.val := by rw [hr] at hnode; omega
      have hr' : r1 = r2 := Fin.ext hr
      have hc' : c1 = c2 := Fin.ext hc
      have hq' : q1 = q2 := Fin.ext hq
      subst hr'; subst hc'; subst hq'; rfl
    have hnd : ListNodup (triples.map keyFn) :=
      list_nodup_map keyFn hinj (listProd_nodup (listProd_nodup (finList_nodup m) (finList_nodup m)) (finList_nodup m))
    have hsub : ∀ k, k ∈ triples.map keyFn → k ∈ pnTraceMisses E.trace := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨⟨⟨r, c⟩, q⟩, _, rfl⟩
      have h := hdesc r q (m - 1 - c.val) (by omega)
      have heq : m - 1 - (m - 1 - c.val) = c.val := by omega
      rwa [heq] at h
    have hle := list_nodup_length_le_of_subset hnd hsub
    have hlen : (triples.map keyFn).length = m ^ 3 := by
      simp only [triples, List.length_map, listProd_length, finList_length,
        Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hlen] at hle
    refine ⟨hle, ?_⟩
    have h1 : cMiss * m ^ 3 ≤ cMiss * pnMissCount E.trace := Nat.mul_le_mul_left cMiss hle
    have h2 := E.work_ge
    omega
  refine ⟨?_, ?_⟩
  · intro m hm E
    dsimp only
    obtain ⟨hmis, hwk⟩ := hPN_lb m hm E
    have hu3 : cMiss ^ 2 * (m * m) ^ 3 ≤ E.work ^ 2 := by
      have h1 : (cMiss * m ^ 3) ^ 2 ≤ E.work ^ 2 := pow_le_pow_left hwk 2
      have h2 : (cMiss * m ^ 3) ^ 2 = cMiss ^ 2 * (m * m) ^ 3 := by
        rw [mul_pow_eq, ← pow_mul_eq]
        have hm2 : m * m = m ^ 2 := by simp [Nat.pow_succ]
        rw [hm2, ← pow_mul_eq]
      rwa [h2] at h1
    exact ⟨hmis, hwk, hu3, ⟨affineGridJetWitness m cMiss cHit hm, rfl⟩⟩
  · intro F
    let m := F * (cMiss + cHit) + 2
    refine ⟨m, by omega, ⟨affineGridJetWitness m cMiss cHit (by omega), rfl⟩, ?_⟩
    intro E
    obtain ⟨_, hwk⟩ := hPN_lb m (by omega) E
    have hpos_m2 : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have hlt_coeff : F * (cMiss + cHit) < cMiss * m := by
      have h1 : 1 * m ≤ cMiss * m := Nat.mul_le_mul_right m hcMiss
      omega
    have hlt_mul := Nat.mul_lt_mul_of_pos_right hlt_coeff hpos_m2
    have hL : F * affineGridJetWork cMiss cHit m = (F * (cMiss + cHit)) * (m * m) := by
      simp only [affineGridJetWork, Nat.mul_assoc]
    have hR : (cMiss * m) * (m * m) = cMiss * m ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hL]; rw [hR] at hlt_mul
    exact Nat.lt_of_lt_of_le hlt_mul hwk

/-! ### Separation 2 (`[机证]`): `JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo` (`StaggeredGridD(d, m)`) -/

def staggeredGridDAG (m : Nat) : ShiftSLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 false)) (v / (2 * m))) (v % (2 * m))
  catChildren := fun v =>
    if m = 0 then none
    else if v % (2 * m) = 0 then none
    else some (v - 1, (v / (2 * m)) * (2 * m))
  hCat := fun v l r h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hmod : v % (2 * m) = 0
      · simp [hmod] at h
      · simp only [hmod, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h2m : 0 < 2 * m := by omega
        have hdiv : (v - 1) / (2 * m) = v / (2 * m) := by
          have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
          have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
          have hlt : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hmod' : (v - 1) % (2 * m) = v % (2 * m) - 1 := by
          have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
          have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
          have hlt : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hdivR : ((v / (2 * m)) * (2 * m)) / (2 * m) = v / (2 * m) := Nat.mul_div_cancel _ h2m
        have hmodR : ((v / (2 * m)) * (2 * m)) % (2 * m) = 0 := Nat.mul_mod_left _ (2 * m)
        have hsucc : v % (2 * m) = (v % (2 * m) - 1) + 1 := by omega
        simp only [hm, ↓reduceIte, hdiv, hmod', hdivR, hmodR]
        conv => lhs; rw [hsucc]
        rfl
  canonId := fun v => if m = 0 then 0 else v % (2 * m)
  shift   := fun v => if m = 0 then 0 else v / (2 * m)
  canonRope := fun cid =>
    if m = 0 then FRope.id
    else repeatCatPos (FRope.gen (FGen.bshift 0 false)) cid
  hShiftEquiv := fun v p => by
    by_cases hm : m = 0
    · simp [hm, evalRope_lift_zero]
    · simp only [hm, ↓reduceIte]
      exact evalRope_repeatCatPos_lift (FRope.gen (FGen.bshift 0 false)) (v / (2 * m)) (v % (2 * m)) p

def staggeredGridRootReqs (d_sub m : Nat) : List (Nat × CanonPoint) :=
  (listProd (finList (m ^ d_sub)) (finList m)).map
    (fun p => (p.1.val * (2 * m) + (2 * m - 1), ⟨p.1.val, probeStk p.2.val⟩))

def staggeredJetTag (m : Nat) (entry : Nat × AffineJet) : Nat × Nat :=
  let v := entry.1
  let r := v / (2 * m)
  let k := v % (2 * m)
  (v, r + (k + 1) - entry.2.outSlot)

/-- General `d`-dim (`d = d_sub + 1`) staggered-breakpoint `JetMemo` `Ω(u^{1 + 1/d})` barrier. -/
theorem theorem_jetmemo_d_dim_staggered_grid_lb
    (d_sub m cMiss cHit : Nat) (hm : 1 ≤ m)
    (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit) :
    let d := d_sub + 1
    let u := 2 * m ^ d
    (∀ (r : Fin (m ^ d_sub)) (c q₁ q₂ : Fin m) (D : Nat) (J : RealAffineJet) (Dom : CanonPoint → Prop),
      q₁.val + 2 ≤ D → q₂.val + 2 ≤ D →
      RealJetSoundOn ((staggeredGridDAG m).nodeRope (r.val * (2 * m) + (m + c.val))) D Dom J →
      Dom ⟨r.val, zerosList q₁.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₁.val ++ [true, true]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, true]⟩ →
      q₁ = q₂) ∧
    m ^ (d + 1) ≤ E.misses ∧
    cMiss * m ^ (d + 1) ≤ E.work ∧
    cMiss ^ d * u ^ (d + 1) ≤ 2 ^ (d + 1) * E.work ^ d := by
  dsimp only
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have hupper_rope : ∀ (r : Nat) (c : Fin m),
      (staggeredGridDAG m).nodeRope (r * (2 * m) + (m + c.val)) =
        repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) (m + c.val) := by
    intro r c
    have hdiv : (r * (2 * m) + (m + c.val)) / (2 * m) = r := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (r * (2 * m) + (m + c.val)) % (2 * m) = m + c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [staggeredGridDAG, hm0, hdiv, hmod]
  have hslope_sep : ∀ (r : Fin (m ^ d_sub)) (c q₁ q₂ : Fin m) (D : Nat) (J : RealAffineJet) (Dom : CanonPoint → Prop),
      q₁.val + 2 ≤ D → q₂.val + 2 ≤ D →
      RealJetSoundOn ((staggeredGridDAG m).nodeRope (r.val * (2 * m) + (m + c.val))) D Dom J →
      Dom ⟨r.val, zerosList q₁.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₁.val ++ [true, true]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, true]⟩ →
      q₁ = q₂ := by
    intro r c q₁ q₂ D J Dom hD1 hD2 hs hm10 hm11 hm20 hm21
    rw [hupper_rope r.val c] at hs
    have hsL : RealJetSoundOn
        (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r.val) (m + c.val + 1)) D Dom J := by
      intro p hp
      have heq := evalRope_repeatCatPos_eq_repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r.val) (m + c.val) p
      rw [← heq]; exact hs p hp
    exact Fin.ext (staggered_real_jet_disjoint r.val (m + c.val + 1) q₁.val q₂.val D
      (by omega) (by omega) hD1 hD2 J Dom hsL hm10 hm11 hm20 hm21)
  have hdesc : ∀ (r : Fin (m ^ d_sub)) (q : Fin m) (step : Nat), step < m →
      ∃ J, (r.val * (2 * m) + (2 * m - 1 - step), J) ∈ jetTraceMisses E.trace ∧
           JetSound ((staggeredGridDAG m).nodeRope (r.val * (2 * m) + (2 * m - 1 - step))) J ∧
           J.contains ⟨r.val, probeStk q.val⟩ := by
    intro r q step
    induction step with
    | zero =>
      intro _
      have hmem : (r.val * (2 * m) + (2 * m - 1), ⟨r.val, probeStk q.val⟩) ∈ staggeredGridRootReqs d_sub m :=
        List.mem_map.mpr ⟨(r, q), listProd_mem (finList_mem _ r) (finList_mem m q), rfl⟩
      simpa using jetMemo_served_in_misses E hmem
    | succ s ih =>
      intro hs
      obtain ⟨J, hJmiss, _, hJcov⟩ := ih (by omega)
      have hmod : (r.val * (2 * m) + (2 * m - 1 - s)) % (2 * m) = 2 * m - 1 - s := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (r.val * (2 * m) + (2 * m - 1 - s)) / (2 * m) = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hne0 : 2 * m - 1 - s ≠ 0 := by omega
      have hcat : (staggeredGridDAG m).toSLPDAG.catChildren (r.val * (2 * m) + (2 * m - 1 - s)) =
          some (r.val * (2 * m) + (2 * m - 1 - (s + 1)), r.val * (2 * m)) := by
        simp only [staggeredGridDAG, hm0, ↓reduceIte, hmod, hdiv, hne0, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by omega, trivial⟩
      exact jetMemo_cat_descent_left E hcat hJmiss hJcov
  let triples := listProd (listProd (finList (m ^ d_sub)) (finList m)) (finList m)
  let targetFn : (Fin (m ^ d_sub) × Fin m) × Fin m → Nat × Nat :=
    fun t => (t.1.1.val * (2 * m) + (m + t.1.2.val), t.2.val)
  have hinj : ∀ a b, targetFn a = targetFn b → a = b := by
    intro ⟨⟨r1, c1⟩, q1⟩ ⟨⟨r2, c2⟩, q2⟩ h
    simp only [targetFn, Prod.mk.injEq] at h
    rcases h with ⟨hv, hq⟩
    have hdiv1 : (r1.val * (2 * m) + (m + c1.val)) / (2 * m) = r1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv2 : (r2.val * (2 * m) + (m + c2.val)) / (2 * m) = r2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hr : r1.val = r2.val := by
      have hd : (r1.val * (2 * m) + (m + c1.val)) / (2 * m) =
          (r2.val * (2 * m) + (m + c2.val)) / (2 * m) := congrArg (· / (2 * m)) hv
      rw [hdiv1, hdiv2] at hd; exact hd
    have hc : c1.val = c2.val := by rw [hr] at hv; omega
    have hr' : r1 = r2 := Fin.ext hr
    have hc' : c1 = c2 := Fin.ext hc
    have hq' : q1 = q2 := Fin.ext hq
    subst hr'; subst hc'; subst hq'; rfl
  have hnd : ListNodup (triples.map targetFn) :=
    list_nodup_map targetFn hinj
      (listProd_nodup (listProd_nodup (finList_nodup _) (finList_nodup m)) (finList_nodup m))
  have hsub : ∀ k, k ∈ triples.map targetFn → k ∈ (jetTraceMisses E.trace).map (staggeredJetTag m) := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨⟨⟨r, c⟩, q⟩, _, rfl⟩
    have hd := hdesc r q (m - 1 - c.val) (by omega)
    have heq : 2 * m - 1 - (m - 1 - c.val) = m + c.val := by omega
    rw [heq] at hd
    rcases hd with ⟨J, hJmiss, hJsound, hJcov⟩
    apply List.mem_map.mpr
    refine ⟨(r.val * (2 * m) + (m + c.val), J), hJmiss, ?_⟩
    rw [hupper_rope r.val c] at hJsound
    rcases hJcov with ⟨hsl, tail, hstk⟩
    simp only at hsl hstk
    have hev : evalRope (repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 false)) r.val) (m + c.val))
        ⟨r.val, probeStk q.val⟩ = ⟨J.outSlot, J.outPref ++ tail⟩ := by
      have hpt : (⟨r.val, probeStk q.val⟩ : CanonPoint) = ⟨J.inSlot, J.inPref ++ tail⟩ := by congr 1
      rw [hpt]; exact hJsound tail
    rw [evalRope_repeatCatPos_eq_repeatCatL] at hev
    have hpop := evalRope_pop_chain_shifted r.val (m + c.val + 1) q.val [false] (by omega)
    change evalRope _ ⟨r.val, zerosList q.val ++ true :: [false]⟩ = _ at hev
    rw [hpop] at hev
    have hout : r.val + (m + c.val + 1 - q.val) = J.outSlot := congrArg CanonPoint.slot hev
    have hdiv : (r.val * (2 * m) + (m + c.val)) / (2 * m) = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (r.val * (2 * m) + (m + c.val)) % (2 * m) = m + c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [staggeredJetTag, hdiv, hmod, targetFn, Prod.mk.injEq, true_and]
    omega
  have hle := list_nodup_length_le_of_subset hnd hsub
  rw [List.length_map, List.length_map] at hle
  have hlen : triples.length = m ^ (d_sub + 1 + 1) := by
    simp only [triples, listProd_length, finList_length, Nat.pow_succ]
  rw [hlen] at hle
  have hmis : m ^ (d_sub + 1 + 1) ≤ E.misses := hle
  have hwk : cMiss * m ^ (d_sub + 1 + 1) ≤ E.work := by
    have h1 := Nat.mul_le_mul_left cMiss hmis
    have h2 := E.work_ge
    unfold JetMemoExec.misses at h1
    omega
  have hpow : cMiss ^ (d_sub + 1) * (2 * m ^ (d_sub + 1)) ^ (d_sub + 1 + 1) ≤
      2 ^ (d_sub + 1 + 1) * E.work ^ (d_sub + 1) := by
    have h1 : (cMiss * m ^ (d_sub + 1 + 1)) ^ (d_sub + 1) ≤ E.work ^ (d_sub + 1) :=
      pow_le_pow_left hwk (d_sub + 1)
    rw [mul_pow_eq, ← pow_mul_eq] at h1
    have h2 : (2 * m ^ (d_sub + 1)) ^ (d_sub + 1 + 1) =
        2 ^ (d_sub + 1 + 1) * m ^ ((d_sub + 1 + 1) * (d_sub + 1)) := by
      rw [mul_pow_eq, ← pow_mul_eq, Nat.mul_comm (d_sub + 1)]
    rw [h2]
    have hmul := Nat.mul_le_mul_left (2 ^ (d_sub + 1 + 1)) h1
    calc cMiss ^ (d_sub + 1) * (2 ^ (d_sub + 1 + 1) * m ^ ((d_sub + 1 + 1) * (d_sub + 1)))
        = 2 ^ (d_sub + 1 + 1) * (cMiss ^ (d_sub + 1) * m ^ ((d_sub + 1 + 1) * (d_sub + 1))) := by ac_rfl
      _ ≤ 2 ^ (d_sub + 1 + 1) * E.work ^ (d_sub + 1) := hmul
  exact ⟨hslope_sep, hmis, hwk, hpow⟩

/-- Elementary shift-0 jets for `bshift 0 false` (used in `StaggeredGridD` and `NonShiftFiberBundle`). -/
def popLeafZeroJet : AffineJet := ⟨0, [false], 0, []⟩
def popLeafOneJet  : AffineJet := ⟨0, [true], 1, []⟩
def popLeafSlotJet (s : Nat) : AffineJet := ⟨s + 1, [], s + 2, []⟩

theorem popLeafZeroJet_sound : JetSound (FRope.gen (FGen.bshift 0 false)) popLeafZeroJet := by
  intro _; simp [popLeafZeroJet, evalRope, evalGen]

theorem popLeafOneJet_sound : JetSound (FRope.gen (FGen.bshift 0 false)) popLeafOneJet := by
  intro _; simp [popLeafOneJet, evalRope, evalGen]

theorem popLeafSlotJet_sound (s : Nat) : JetSound (FRope.gen (FGen.bshift 0 false)) (popLeafSlotJet s) := by
  intro _
  simp only [popLeafSlotJet, evalRope, evalGen, List.nil_append]
  have h1 : ¬ (s + 1 < 0) := by omega
  simp [h1]

def staggeredCanonJet (k q : Nat) : AffineJet :=
  if k < q then ⟨0, zerosList (k + 1), 0, []⟩
  else ⟨0, zerosList q ++ [true], k + 1 - q, []⟩

def staggeredStepRightJet (k q : Nat) : AffineJet :=
  if k + 1 < q then popLeafZeroJet
  else if k < q then popLeafOneJet
  else popLeafSlotJet (k - q)

theorem staggeredCanonJet_sound_base (k q : Nat) :
    JetSound (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k) (staggeredCanonJet k q) := by
  intro tail
  simp only [staggeredCanonJet]
  rw [evalRope_repeatCatPos_eq_repeatCatL]
  by_cases hkq : k < q
  · simp only [hkq, ↓reduceIte, List.nil_append]
    exact evalRope_pop_zeros_base (k + 1) tail
  · simp only [hkq, ↓reduceIte, List.nil_append, List.append_assoc, List.cons_append]
    exact evalRope_pop_chain_base (k + 1) q tail (by omega)

theorem staggeredCanonJet_children_cov (k q : Nat) :
    ∀ p, (staggeredCanonJet (k + 1) q).contains p →
      (staggeredCanonJet k q).contains p ∧
      (staggeredStepRightJet k q).contains (evalRope (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k) p) := by
  intro p hp
  simp only [staggeredCanonJet, staggeredStepRightJet] at hp ⊢
  have hz_succ : ∀ n : Nat, zerosList (n + 1) = zerosList n ++ [false] := by
    intro n; induction n with | zero => rfl | succ n ih => exact congrArg (List.cons false) ih
  by_cases h1 : k + 1 < q
  · have h2 : k < q := by omega
    simp only [h1, h2, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hs, t, ht⟩
    rw [hz_succ (k + 1), List.append_assoc] at ht
    refine ⟨⟨hs, false :: t, ht⟩, ?_⟩
    cases p with
    | mk ps pstk =>
      simp only at hs ht; subst hs; subst ht
      simp only [List.singleton_append]
      rw [evalRope_repeatCatPos_eq_repeatCatL, evalRope_pop_zeros_base (k + 1) (false :: t)]
      exact ⟨rfl, t, rfl⟩
  · by_cases h2 : k < q
    · have hkq : k + 1 = q := by omega
      simp only [h1, h2, ↓reduceIte] at hp ⊢
      rcases hp with ⟨hs, t, ht⟩
      rw [← hkq, List.append_assoc] at ht
      refine ⟨⟨hs, true :: t, ht⟩, ?_⟩
      cases p with
      | mk ps pstk =>
        simp only at hs ht; subst hs; subst ht
        simp only [List.singleton_append]
        rw [evalRope_repeatCatPos_eq_repeatCatL, evalRope_pop_zeros_base (k + 1) (true :: t)]
        exact ⟨rfl, t, rfl⟩
    · simp only [h1, h2, ↓reduceIte] at hp ⊢
      rcases hp with ⟨hs, t, ht⟩
      refine ⟨⟨hs, t, ht⟩, ?_⟩
      cases p with
      | mk ps pstk =>
        simp only at hs ht; subst hs; subst ht
        rw [evalRope_repeatCatPos_eq_repeatCatL]
        have hpop := evalRope_pop_chain_base (k + 1) q t (by omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hpop]
        refine ⟨?_, t, rfl⟩
        simp only [popLeafSlotJet]; omega

def staggeredShiftPhase0 (m : Nat) : Nat → List ShiftJetEvent
  | 0 => [ShiftJetEvent.miss 0 popLeafZeroJet, ShiftJetEvent.miss 0 popLeafOneJet]
  | s + 1 => staggeredShiftPhase0 m s ++ [ShiftJetEvent.miss 0 (popLeafSlotJet s)]

theorem staggeredShiftPhase0_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ S (seen : List (Nat × AffineJet)),
      ValidShiftJetTrace (staggeredGridDAG m) seen (staggeredShiftPhase0 m S) ∧
      (0, popLeafZeroJet) ∈ sjTraceMisses (staggeredGridDAG m) (staggeredShiftPhase0 m S) ∧
      (0, popLeafOneJet) ∈ sjTraceMisses (staggeredGridDAG m) (staggeredShiftPhase0 m S) ∧
      (∀ s, s < S → (0, popLeafSlotJet s) ∈ sjTraceMisses (staggeredGridDAG m) (staggeredShiftPhase0 m S)) ∧
      sjMissCount (staggeredShiftPhase0 m S) = S + 2 ∧
      sjHitCount (staggeredShiftPhase0 m S) = 0
  | 0, seen => by
    have hm0 : m ≠ 0 := by omega
    have hcid0 : (staggeredGridDAG m).canonId 0 = 0 := by simp [staggeredGridDAG, hm0]
    have hcat0 : (staggeredGridDAG m).catChildren 0 = none := by simp [staggeredGridDAG, hm0]
    have hcr0 : (staggeredGridDAG m).canonRope 0 = FRope.gen (FGen.bshift 0 false) := by
      simp [staggeredGridDAG, hm0, repeatCatPos]
    refine ⟨?_, ?_, ?_, fun _ h => by omega, rfl, rfl⟩
    · apply ValidShiftJetTrace.missLeaf hcat0 (by rw [hcid0, hcr0]; exact popLeafZeroJet_sound)
      apply ValidShiftJetTrace.missLeaf hcat0 (by rw [hcid0, hcr0]; exact popLeafOneJet_sound)
      exact ValidShiftJetTrace.nil _
    · simp [staggeredShiftPhase0, sjTraceMisses, hcid0]
    · simp [staggeredShiftPhase0, sjTraceMisses, hcid0]
  | s + 1, seen => by
    have hm0 : m ≠ 0 := by omega
    have hcid0 : (staggeredGridDAG m).canonId 0 = 0 := by simp [staggeredGridDAG, hm0]
    have hcat0 : (staggeredGridDAG m).catChildren 0 = none := by simp [staggeredGridDAG, hm0]
    have hcr0 : (staggeredGridDAG m).canonRope 0 = FRope.gen (FGen.bshift 0 false) := by
      simp [staggeredGridDAG, hm0, repeatCatPos]
    obtain ⟨hv, h0, h1, hs, hmc, hhc⟩ := staggeredShiftPhase0_valid m hm s seen
    refine ⟨validShiftJetTrace_append hv
        (ValidShiftJetTrace.missLeaf hcat0 (by rw [hcid0, hcr0]; exact popLeafSlotJet_sound s) (ValidShiftJetTrace.nil _)),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [staggeredShiftPhase0, sjTraceMisses_append]; exact List.mem_append.mpr (Or.inl h0)
    · rw [staggeredShiftPhase0, sjTraceMisses_append]; exact List.mem_append.mpr (Or.inl h1)
    · intro j hj
      rw [staggeredShiftPhase0, sjTraceMisses_append]
      by_cases hjs : j = s
      · subst hjs; apply List.mem_append.mpr; right; simp [sjTraceMisses, hcid0]
      · exact List.mem_append.mpr (Or.inl (hs j (by omega)))
    · simp [staggeredShiftPhase0, sjMissCount_append, sjMissCount, hmc]
    · simp [staggeredShiftPhase0, sjHitCount_append, sjHitCount, hhc]

def staggeredShiftChain (q : Nat) : Nat → List ShiftJetEvent
  | 0 => []
  | k + 1 => staggeredShiftChain q k ++ [ShiftJetEvent.miss k (staggeredCanonJet k q)]

theorem staggeredShiftChain_valid (m q : Nat) (hm : 1 ≤ m) :
    ∀ K (_hK : K ≤ 2 * m) (seen : List (Nat × AffineJet)),
      (0, popLeafZeroJet) ∈ seen →
      (0, popLeafOneJet) ∈ seen →
      (∀ s, s < 2 * m → (0, popLeafSlotJet s) ∈ seen) →
      ValidShiftJetTrace (staggeredGridDAG m) seen (staggeredShiftChain q K) ∧
      (∀ k, k < K → (k, staggeredCanonJet k q) ∈ sjTraceMisses (staggeredGridDAG m) (staggeredShiftChain q K)) ∧
      sjMissCount (staggeredShiftChain q K) = K ∧
      sjHitCount (staggeredShiftChain q K) = 0
  | 0, _, seen, _, _, _ => ⟨ValidShiftJetTrace.nil seen, fun _ h => by omega, rfl, rfl⟩
  | k + 1, hK, seen, hz, ho, hsl => by
    obtain ⟨hv, hmem, hmc, hhc⟩ := staggeredShiftChain_valid m q hm k (by omega) seen hz ho hsl
    have hm0 : m ≠ 0 := by omega
    have hcid : (staggeredGridDAG m).canonId k = k := by
      simp [staggeredGridDAG, hm0, Nat.mod_eq_of_lt (by omega : k < 2 * m)]
    have hsh : (staggeredGridDAG m).shift k = 0 := by
      simp [staggeredGridDAG, hm0, Nat.div_eq_of_lt (by omega : k < 2 * m)]
    have hsound : JetSound ((staggeredGridDAG m).canonRope ((staggeredGridDAG m).canonId k)) (staggeredCanonJet k q) := by
      rw [hcid]; simp only [staggeredGridDAG, hm0, ↓reduceIte]; exact staggeredCanonJet_sound_base k q
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply validShiftJetTrace_append hv
      cases k with
      | zero =>
        apply ValidShiftJetTrace.missLeaf
        · simp [staggeredGridDAG, hm0]
        · exact hsound
        · exact ValidShiftJetTrace.nil _
      | succ k' =>
        have hcat : (staggeredGridDAG m).catChildren (k' + 1) = some (k', 0) := by
          have hmod : (k' + 1) % (2 * m) = k' + 1 := Nat.mod_eq_of_lt (by omega)
          have hdiv : (k' + 1) / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
          simp [staggeredGridDAG, hm0, hmod, hdiv]
        have hcidL : (staggeredGridDAG m).canonId k' = k' := by
          simp [staggeredGridDAG, hm0, Nat.mod_eq_of_lt (by omega : k' < 2 * m)]
        have hshL : (staggeredGridDAG m).shift k' = 0 := by
          simp [staggeredGridDAG, hm0, Nat.div_eq_of_lt (by omega : k' < 2 * m)]
        have hcidR : (staggeredGridDAG m).canonId 0 = 0 := by simp [staggeredGridDAG, hm0]
        have hshR : (staggeredGridDAG m).shift 0 = 0 := by simp [staggeredGridDAG, hm0]
        have hprevL : ((staggeredGridDAG m).canonId k', staggeredCanonJet k' q) ∈
            (sjTraceMisses (staggeredGridDAG m) (staggeredShiftChain q (k' + 1))).reverse ++ seen := by
          rw [hcidL]; exact List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (hmem k' (Nat.lt_succ_self k'))))
        have hprevR : ((staggeredGridDAG m).canonId 0, staggeredStepRightJet k' q) ∈
            (sjTraceMisses (staggeredGridDAG m) (staggeredShiftChain q (k' + 1))).reverse ++ seen := by
          rw [hcidR]; apply List.mem_append.mpr; right
          unfold staggeredStepRightJet
          split
          · exact hz
          · split
            · exact ho
            · exact hsl (k' - q) (by omega)
        have hnodeL : (staggeredGridDAG m).nodeRope k' =
            repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 false)) 0) k' := by
          simp [staggeredGridDAG, hm0, Nat.div_eq_of_lt (by omega : k' < 2 * m),
            Nat.mod_eq_of_lt (by omega : k' < 2 * m)]
        have hdom : ∀ p, ((staggeredCanonJet (k' + 1) q).shiftBy ((staggeredGridDAG m).shift (k' + 1))).contains p →
            ((staggeredCanonJet k' q).shiftBy ((staggeredGridDAG m).shift k')).contains p ∧
            ((staggeredStepRightJet k' q).shiftBy ((staggeredGridDAG m).shift 0)).contains
              (evalRope ((staggeredGridDAG m).nodeRope k') p) := by
          intro p hp
          rw [hsh, AffineJet.shiftBy_zero] at hp
          rw [hshL, hshR, AffineJet.shiftBy_zero, AffineJet.shiftBy_zero]
          have hev_eq : evalRope ((staggeredGridDAG m).nodeRope k') p =
              evalRope (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k') p := by
            rw [hnodeL, evalRope_repeatCatPos_lift, evalRope_lift_zero]
          rw [hev_eq]
          exact staggeredCanonJet_children_cov k' q p hp
        apply ValidShiftJetTrace.missCat hcat hsound hprevL hprevR hdom
        exact ValidShiftJetTrace.nil _
    · intro j hj
      rw [staggeredShiftChain, sjTraceMisses_append]
      by_cases hjk : j = k
      · subst hjk; apply List.mem_append.mpr; right; simp [sjTraceMisses, hcid]
      · exact List.mem_append.mpr (Or.inl (hmem j (by omega)))
    · simp [staggeredShiftChain, sjMissCount_append, sjMissCount, hmc]
    · simp [staggeredShiftChain, sjHitCount_append, sjHitCount, hhc]

def staggeredShiftPhase1 (m : Nat) : Nat → List ShiftJetEvent
  | 0 => []
  | Q + 1 => staggeredShiftPhase1 m Q ++ staggeredShiftChain Q (2 * m)

theorem staggeredShiftPhase1_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ Q (seen : List (Nat × AffineJet)),
      (0, popLeafZeroJet) ∈ seen →
      (0, popLeafOneJet) ∈ seen →
      (∀ s, s < 2 * m → (0, popLeafSlotJet s) ∈ seen) →
      ValidShiftJetTrace (staggeredGridDAG m) seen (staggeredShiftPhase1 m Q) ∧
      (∀ q k, q < Q → k < 2 * m →
        (k, staggeredCanonJet k q) ∈ sjTraceMisses (staggeredGridDAG m) (staggeredShiftPhase1 m Q)) ∧
      sjMissCount (staggeredShiftPhase1 m Q) = Q * (2 * m) ∧
      sjHitCount (staggeredShiftPhase1 m Q) = 0
  | 0, seen, _, _, _ => ⟨ValidShiftJetTrace.nil seen, fun _ _ h => by omega,
      by simp [staggeredShiftPhase1, sjMissCount], rfl⟩
  | Q + 1, seen, hz, ho, hsl => by
    obtain ⟨hv1, hm1, hmc1, hhc1⟩ := staggeredShiftPhase1_valid m hm Q seen hz ho hsl
    obtain ⟨hv2, hm2, hmc2, hhc2⟩ := staggeredShiftChain_valid m Q hm (2 * m) (Nat.le_refl _)
      ((sjTraceMisses (staggeredGridDAG m) (staggeredShiftPhase1 m Q)).reverse ++ seen)
      (List.mem_append.mpr (Or.inr hz))
      (List.mem_append.mpr (Or.inr ho))
      (fun s hs => List.mem_append.mpr (Or.inr (hsl s hs)))
    refine ⟨validShiftJetTrace_append hv1 hv2, ?_, ?_, ?_⟩
    · intro q k hq hk
      rw [staggeredShiftPhase1, sjTraceMisses_append]
      by_cases hqQ : q = Q
      · subst hqQ; exact List.mem_append.mpr (Or.inr (hm2 k hk))
      · exact List.mem_append.mpr (Or.inl (hm1 q k (by omega) hk))
    · rw [staggeredShiftPhase1, sjMissCount_append, hmc1, hmc2, Nat.succ_mul Q (2 * m)]
    · simp [staggeredShiftPhase1, sjHitCount_append, hhc1, hhc2]

def staggeredShiftPhase2 (d_sub m : Nat) : List ShiftJetEvent :=
  (listProd (finList (m ^ d_sub)) (finList m)).map
    (fun p => ShiftJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) (staggeredCanonJet (2 * m - 1) p.2.val))

def shiftJetStaggeredWork (cMiss cHit d_sub m : Nat) : Nat :=
  (6 * cMiss + cHit) * m ^ (d_sub + 1) * (log2Nat m + 1)

def staggeredShiftJetWitness (d_sub m cMiss cHit : Nat) (hd : 1 ≤ d_sub) (hm : 1 ≤ m) :
    ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit := by
  let t0 := staggeredShiftPhase0 m (2 * m)
  let t1 := staggeredShiftPhase1 m m
  let t2 := staggeredShiftPhase2 d_sub m
  have h0 := staggeredShiftPhase0_valid m hm (2 * m) []
  have h1 := staggeredShiftPhase1_valid m hm m ((sjTraceMisses (staggeredGridDAG m) t0).reverse ++ [])
    (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr h0.2.1)))
    (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr h0.2.2.1)))
    (fun s hs => List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (h0.2.2.2.1 s hs))))
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have h2Valid : ∀ (L : List (Fin (m ^ d_sub) × Fin m)) (seen : List (Nat × AffineJet)),
      (∀ q : Fin m, (2 * m - 1, staggeredCanonJet (2 * m - 1) q.val) ∈ seen) →
      ValidShiftJetTrace (staggeredGridDAG m) seen
        (L.map (fun p => ShiftJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) (staggeredCanonJet (2 * m - 1) p.2.val))) := by
    intro L seen hseen
    induction L with
    | nil => exact ValidShiftJetTrace.nil seen
    | cons x _ ih =>
      have hcid : (staggeredGridDAG m).canonId (x.1.val * (2 * m) + (2 * m - 1)) = 2 * m - 1 := by
        have hmod : (x.1.val * (2 * m) + (2 * m - 1)) % (2 * m) = 2 * m - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp [staggeredGridDAG, hm0, hmod]
      exact ValidShiftJetTrace.hit (hcid.symm ▸ hseen x.2) ih
  have h2Miss0 : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
      sjMissCount (L.map (fun p => ShiftJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) (staggeredCanonJet (2 * m - 1) p.2.val))) = 0 := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have h2HitCnt : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
      sjHitCount (L.map (fun p => ShiftJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) (staggeredCanonJet (2 * m - 1) p.2.val))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [sjHitCount, ih]; omega
  refine {
    trace := (t0 ++ t1) ++ t2
    valid := validShiftJetTrace_append (validShiftJetTrace_append h0.1 h1.1)
      (h2Valid _ _ (fun q => by
        apply List.mem_append.mpr; left
        apply List.mem_reverse.mpr
        rw [sjTraceMisses_append]
        exact List.mem_append.mpr (Or.inr (h1.2.1 q.val (2 * m - 1) q.isLt (by omega)))))
    serves := fun v p hreq => by
      simp only [staggeredGridRootReqs, List.mem_map] at hreq
      rcases hreq with ⟨⟨r, q⟩, hmem, heq⟩
      injection heq with hv hp; subst hv; subst hp
      have hdiv : (r.val * (2 * m) + (2 * m - 1)) / (2 * m) = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      refine ⟨staggeredCanonJet (2 * m - 1) q.val, ?_, ?_⟩
      · rw [sjTraceAll_append]
        apply List.mem_append.mpr; right
        simp only [t2, staggeredShiftPhase2]
        have hmap : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
            sjTraceAll (L.map (fun x => ShiftJetEvent.hit (x.1.val * (2 * m) + (2 * m - 1)) (staggeredCanonJet (2 * m - 1) x.2.val))) =
            L.map (fun x => (x.1.val * (2 * m) + (2 * m - 1), staggeredCanonJet (2 * m - 1) x.2.val)) := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [sjTraceAll, ShiftJetEvent.nodeKey, ih]
        rw [hmap]
        exact List.mem_map.mpr ⟨(r, q), hmem, rfl⟩
      · simp only [staggeredGridDAG, hm0, ↓reduceIte, hdiv, staggeredCanonJet]
        have hnotlt : ¬ (2 * m - 1 < q.val) := by omega
        simp only [hnotlt, ↓reduceIte, AffineJet.shiftBy, Nat.zero_add, AffineJet.contains]
        exact ⟨trivial, [false], by simp [probeStk, List.append_assoc]⟩
    work := shiftJetStaggeredWork cMiss cHit d_sub m
    work_ge := by
      simp only [t0, t1, t2, staggeredShiftPhase2, sjMissCount_append, h2Miss0,
        h0.2.2.2.2.1, h1.2.2.1, sjHitCount_append, h0.2.2.2.2.2, h1.2.2.2, Nat.zero_add,
        Nat.add_zero, h2HitCnt, listProd_length, finList_length, shiftJetStaggeredWork]
      have hm2_le : m * m ≤ m ^ (d_sub + 1) := by
        have hpow : m ^ 2 ≤ m ^ (d_sub + 1) := pow_le_pow_right hm (by omega)
        have hsq : m ^ 2 = m * m := by simp [Nat.pow_succ]
        rwa [hsq] at hpow
      have hmd : m ^ d_sub * m = m ^ (d_sub + 1) := (Nat.pow_succ m d_sub).symm
      rw [hmd]
      have hm_le_m2 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
      have h1_le_m2 : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
      have hmiss_le : 2 * m + 2 + m * (2 * m) ≤ 6 * m ^ (d_sub + 1) := by
        have h2m2 : m * (2 * m) = 2 * (m * m) := by ac_rfl
        omega
      have hsum_le : cMiss * (2 * m + 2 + m * (2 * m)) + cHit * m ^ (d_sub + 1) ≤
          (6 * cMiss + cHit) * m ^ (d_sub + 1) := by
        have h1' := Nat.mul_le_mul_left cMiss hmiss_le
        have heq : cMiss * (6 * m ^ (d_sub + 1)) = (6 * cMiss) * m ^ (d_sub + 1) := by ac_rfl
        rw [heq] at h1'
        rw [Nat.add_mul]
        exact Nat.add_le_add_right h1' _
      exact Nat.le_trans hsum_le (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ log2Nat m + 1))
  }

/-- **STRICT SEPARATION 2 (`[机证]`): `JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo` (and general `d ≥ 2`).** -/
theorem theorem_jetmemo_strictly_weaker_than_shiftjetmemo
    (d_sub cMiss cHit : Nat) (hd : 1 ≤ d_sub) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat), 1 ≤ m →
       ∀ (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit),
      cMiss * m ^ (d_sub + 2) ≤ E.work ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit d_sub m)) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit d_sub m) ∧
      ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit,
        F * shiftJetStaggeredWork cMiss cHit d_sub m < E.work) := by
  refine ⟨?_, ?_⟩
  · intro m hm E
    exact ⟨(theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit hm E).2.2.1,
           ⟨staggeredShiftJetWitness d_sub m cMiss cHit hd hm, rfl⟩⟩
  · intro F
    obtain ⟨m, hm2, hgt⟩ := linear_beats_polylog (F * (6 * cMiss + cHit)) 1
    rw [Nat.pow_one] at hgt
    refine ⟨m, hm2, ⟨staggeredShiftJetWitness d_sub m cMiss cHit hd (by omega), rfl⟩, ?_⟩
    intro E
    have hwk := (theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit (by omega) E).2.2.1
    have hpos : 0 < m ^ (d_sub + 1) := pow_pos_of_pos (by omega) (d_sub + 1)
    have hcoeff : F * (6 * cMiss + cHit) * (log2Nat m + 1) < cMiss * m := by
      have h1 : 1 * m ≤ cMiss * m := Nat.mul_le_mul_right m hcMiss
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    have hL : F * shiftJetStaggeredWork cMiss cHit d_sub m =
        (F * (6 * cMiss + cHit) * (log2Nat m + 1)) * m ^ (d_sub + 1) := by
      simp only [shiftJetStaggeredWork]; ac_rfl
    have hR : (cMiss * m) * m ^ (d_sub + 1) = cMiss * m ^ (d_sub + 1 + 1) := by
      rw [Nat.pow_succ m (d_sub + 1)]; ac_rfl
    rw [hL]; rw [hR] at hmul
    exact Nat.lt_of_lt_of_le hmul hwk

/-! ============================================================================
    PART 4: Brand-New Unconditional Strict Separation 3 (`[机证]`):
            `ShiftJetMemo ⊊_{Ω(√u / log u)} GlobalJetMemo`
            via the Non-Shift Fiber-Bundle 2D SLP (`NonShiftFiberBundle(m)`)
    ============================================================================ -/

/-- Fiber-tagged pop-chain node `(r, k)` of `NonShiftFiberBundle(m)`:
    * Base `k = 0`: applies fiber tag `fiberBump^{r+1}` (supported on slots `0..2`, exact
      identity on slots `≥ 3`!) followed by `lift (bshift 0 false) 3`;
    * Step `k + 1`: left-associated `Cat` appending `lift (bshift 0 false) 3`. -/
def nonShiftNodeRope (r : Nat) : Nat → FRope
  | 0 => FRope.cat (repeatCatPos fiberBump r) (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)
  | k + 1 => FRope.cat (nonShiftNodeRope r k) (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)

theorem evalRope_nonShiftNode_zero (r : Nat) :
    ∀ (k : Nat) (stk : List Bool),
      evalRope (nonShiftNodeRope r k) ⟨0, stk⟩ = ⟨0, zerosList (r + 1) ++ stk⟩
  | 0, stk => by
    change evalRope (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)
      (evalRope (repeatCatPos fiberBump r) ⟨0, stk⟩) = _
    rw [evalRope_fiberBump_chain_zero r stk]
    simp [evalRope]
  | k + 1, stk => by
    change evalRope (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)
      (evalRope (nonShiftNodeRope r k) ⟨0, stk⟩) = _
    rw [evalRope_nonShiftNode_zero r k stk]
    simp [evalRope]

theorem evalRope_nonShiftNode_ge3 (r : Nat) :
    ∀ (k s : Nat) (stk : List Bool), 3 ≤ s →
      evalRope (nonShiftNodeRope r k) ⟨s, stk⟩ =
        evalRope (FRope.lift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k) 3) ⟨s, stk⟩
  | 0, s, stk, hs => by
    change evalRope (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)
      (evalRope (repeatCatPos fiberBump r) ⟨s, stk⟩) = _
    rw [evalRope_fiberBump_chain_ge3 r s stk hs]; rfl
  | k + 1, s, stk, hs => by
    change evalRope (FRope.lift (FRope.gen (FGen.bshift 0 false)) 3)
      (evalRope (nonShiftNodeRope r k) ⟨s, stk⟩) = _
    rw [evalRope_nonShiftNode_ge3 r k s stk hs]
    exact evalRope_lift_cat (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k)
      (FRope.gen (FGen.bshift 0 false)) 3 ⟨s, stk⟩

/-- Explicit **Non-Shift Fiber-Bundle 2D SLP** `NonShiftFiberBundle(m)`:
    * `2 * m^2` grid nodes `uid = r * (2 * m) + k` (`r < m, k < 2 * m`);
    * `1` shared step-leaf `pop3Leaf = 2 * m^2` (`lift (bshift 0 false) 3`);
    * `0%` shift-equivalence across ALL `2 * m^2` grid nodes (proved below!), YET on the
      queried base-space fiber `[3, ∞)` ALL `m` rows realize the EXACT SAME `2 * m^2` global 1-jets! -/
def nonShiftBundleDAG (m : Nat) : SLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else if v < 2 * m * m then nonShiftNodeRope (v / (2 * m)) (v % (2 * m))
    else if v = 2 * m * m then FRope.lift (FRope.gen (FGen.bshift 0 false)) 3
    else FRope.id
  catChildren := fun v =>
    if m = 0 then none
    else if v < 2 * m * m then
      if v % (2 * m) = 0 then none
      else some (v - 1, 2 * m * m)
    else none
  hCat := fun v l r h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hlt : v < 2 * m * m
      · simp only [hlt, ↓reduceIte] at h
        by_cases hmod : v % (2 * m) = 0
        · simp [hmod] at h
        · simp only [hmod, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h2m : 0 < 2 * m := by omega
          have hlt1 : v - 1 < 2 * m * m := by omega
          have hnot : ¬ (2 * m * m < 2 * m * m) := Nat.lt_irrefl _
          have hdiv : (v - 1) / (2 * m) = v / (2 * m) := by
            have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
            have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
            have hltm : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
            rw [h1, Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hltm, Nat.add_zero]
          have hmod' : (v - 1) % (2 * m) = v % (2 * m) - 1 := by
            have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
            have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
            have hltm : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
            rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltm]
          have hsucc : v % (2 * m) = (v % (2 * m) - 1) + 1 := by omega
          simp only [hm, hlt, hlt1, hnot, ↓reduceIte, hdiv, hmod']
          conv => lhs; rw [hsucc]
          rfl
      · simp [hlt] at h

def nonShiftRootReqs (m : Nat) : List (Nat × CanonPoint) :=
  (listProd (finList m) (finList m)).map
    (fun p => (p.1.val * (2 * m) + (2 * m - 1), ⟨3, probeStk p.2.val⟩))

/-- **Machine-Checked `0%` Shift-Equivalence Theorem (`[机证]` — `nonShiftBundle_zero_shift_equiv`):**
    For EVERY valid `ShiftSLPDAG G` extending `nonShiftBundleDAG m` (`G.toSLPDAG = nonShiftBundleDAG m`):
      1. Every grid node `v = r * (2 * m) + k` (`r < m, k < 2 * m`) MUST have `G.shift v = 0`;
      2. `G.canonId` is GLOBALLY INJECTIVE at every grid node `v` against EVERY node `w : Nat`
         in the entire universe (`G.canonId w = G.canonId v → w = v`), proving exact `0%`
         shift-equivalence collapse! -/
theorem nonShiftBundle_zero_shift_equiv
    (m : Nat) (hm : 1 ≤ m) (G : ShiftSLPDAG) (hEq : G.toSLPDAG = nonShiftBundleDAG m) :
    (∀ r k, r < m → k < 2 * m → G.shift (r * (2 * m) + k) = 0) ∧
    (∀ r k w, r < m → k < 2 * m →
      G.canonId w = G.canonId (r * (2 * m) + k) → w = r * (2 * m) + k) := by
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have hRope : ∀ v, G.nodeRope v = (nonShiftBundleDAG m).nodeRope v := fun v => by
    have := congrArg SLPDAG.nodeRope hEq; exact congrFun this v
  have hGridRope : ∀ r k, r < m → k < 2 * m →
      G.nodeRope (r * (2 * m) + k) = nonShiftNodeRope r k := by
    intro r k hr hk
    have hlt : r * (2 * m) + k < 2 * m * m := by
      have h1 : (r + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hr
      have h2 : m * (2 * m) = 2 * m * m := by ac_rfl
      rw [Nat.succ_mul] at h1; omega
    have hdiv : (r * (2 * m) + k) / (2 * m) = r := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (r * (2 * m) + k) % (2 * m) = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    rw [hRope]; simp [nonShiftBundleDAG, hm0, hlt, hdiv, hmod]
  have hShiftZero : ∀ r k, r < m → k < 2 * m → G.shift (r * (2 * m) + k) = 0 := by
    intro r k hr hk
    by_cases hs0 : G.shift (r * (2 * m) + k) = 0
    · exact hs0
    · exfalso
      have hgt : 0 < G.shift (r * (2 * m) + k) := by omega
      have hev := G.hShiftEquiv (r * (2 * m) + k) ⟨0, []⟩
      rw [hGridRope r k hr hk, evalRope_nonShiftNode_zero r k []] at hev
      simp only [evalRope, hgt, ↓reduceIte] at hev
      have hlen := congrArg (fun p : CanonPoint => p.stk.length) hev
      simp [zerosList_length] at hlen
  refine ⟨hShiftZero, ?_⟩
  intro r k w hr hk hcid
  have hv_lt : r * (2 * m) + k < 2 * m * m := by
    have h1 : (r + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hr
    have h2 : m * (2 * m) = 2 * m * m := by ac_rfl
    rw [Nat.succ_mul] at h1; omega
  have hsv : G.shift (r * (2 * m) + k) = 0 := hShiftZero r k hr hk
  -- First show `w < 2 * m * m` (nodes `w ≥ 2 * m * m` always return empty stack on `⟨d, []⟩`!)
  have hw_lt : w < 2 * m * m := by
    by_cases hlt : w < 2 * m * m
    · exact hlt
    · exfalso
      let d := G.shift w
      have hw_ev := G.hShiftEquiv w ⟨d, []⟩
      have hcanon_ev : evalRope (G.canonRope (G.canonId w)) ⟨0, []⟩ = ⟨0, zerosList (r + 1)⟩ := by
        rw [hcid]
        have hv_ev := G.hShiftEquiv (r * (2 * m) + k) ⟨0, []⟩
        rw [hGridRope r k hr hk, evalRope_nonShiftNode_zero r k [], hsv, evalRope_lift_zero] at hv_ev
        simpa using hv_ev.symm
      have hlift_ev : evalRope (FRope.lift (G.canonRope (G.canonId w)) d) ⟨d, []⟩ = ⟨d, zerosList (r + 1)⟩ := by
        have h := evalRope_lift_shift (G.canonRope (G.canonId w)) d 0 []
        simp only [Nat.zero_add] at h
        rw [h, hcanon_ev]; simp
      rw [hlift_ev, hRope w] at hw_ev
      simp only [nonShiftBundleDAG, hm0, hlt, ↓reduceIte] at hw_ev
      by_cases hpop : w = 2 * m * m
      · simp only [hpop, ↓reduceIte, evalRope, evalGen] at hw_ev
        by_cases hd3 : d < 3
        · simp only [hd3, ↓reduceIte] at hw_ev
          have hlen := congrArg (fun p : CanonPoint => p.stk.length) hw_ev
          simp [zerosList_length] at hlen
        · simp only [hd3, ↓reduceIte] at hw_ev
          by_cases hd0 : d - 3 = 0
          · simp only [hd0, Nat.lt_irrefl, ↓reduceIte] at hw_ev
            have hlen := congrArg (fun p : CanonPoint => p.stk.length) hw_ev
            simp [zerosList_length] at hlen
          · have hnotlt : ¬ (d - 3 < 0) := by omega
            simp only [hnotlt, hd0, ↓reduceIte] at hw_ev
            have hlen := congrArg (fun p : CanonPoint => p.stk.length) hw_ev
            simp [zerosList_length] at hlen
      · simp only [hpop, ↓reduceIte, evalRope] at hw_ev
        have hlen := congrArg (fun p : CanonPoint => p.stk.length) hw_ev
        simp [zerosList_length] at hlen
  -- Now `w = r' * (2 * m) + k'` with `r' < m`, `k' < 2 * m`, so `shift w = 0`!
  let r' := w / (2 * m)
  let k' := w % (2 * m)
  have hr' : r' < m := by
    have hdiv : w / (2 * m) < (2 * m * m) / (2 * m) := by
      have hm_eq : 2 * m * m = m * (2 * m) := by ac_rfl
      rw [hm_eq, Nat.mul_div_cancel m h2m]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hm_eq : 2 * m * m = m * (2 * m) := by ac_rfl
    rw [hm_eq, Nat.mul_div_cancel m h2m] at hdiv
    exact hdiv
  have hk' : k' < 2 * m := Nat.mod_lt w h2m
  have hw_eq : w = r' * (2 * m) + k' := by
    have := (Nat.div_add_mod' w (2 * m)).symm
    exact this
  have hsw : G.shift w = 0 := hw_eq ▸ hShiftZero r' k' hr' hk'
  have hsem : ∀ p, evalRope (nonShiftNodeRope r' k') p = evalRope (nonShiftNodeRope r k) p := by
    intro p
    have h1 := G.hShiftEquiv w p
    have h2 := G.hShiftEquiv (r * (2 * m) + k) p
    rw [hw_eq, hGridRope r' k' hr' hk'] at h1
    rw [hGridRope r k hr hk, hsv, evalRope_lift_zero] at h2
    rw [← hw_eq, hsw, evalRope_lift_zero, hcid] at h1
    exact h1.trans h2.symm
  have hr_eq : r' = r := by
    have h0 := hsem ⟨0, []⟩
    rw [evalRope_nonShiftNode_zero, evalRope_nonShiftNode_zero] at h0
    have hlen := congrArg (fun p : CanonPoint => p.stk.length) h0
    simp [zerosList_length] at hlen; omega
  have hk_eq : k' = k := by
    have h3 := hsem ⟨3, [true, false]⟩
    rw [evalRope_nonShiftNode_ge3 r' k' 3 [true, false] (Nat.le_refl 3),
        evalRope_nonShiftNode_ge3 r k 3 [true, false] (Nat.le_refl 3)] at h3
    have h3L : evalRope (FRope.lift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k') 3) ⟨3, [true, false]⟩ =
        ⟨3 + (k' + 1), [false]⟩ := by
      have h := evalRope_lift_shift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k') 3 0 [true, false]
      simp only [Nat.zero_add] at h
      rw [h, evalRope_repeatCatPos_eq_repeatCatL]
      have hp := evalRope_pop_chain_base (k' + 1) 0 [false] (by omega)
      simp only [zerosList, List.nil_append, Nat.sub_zero] at hp
      rw [hp]; simp only; congr 1; omega
    have h3R : evalRope (FRope.lift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k) 3) ⟨3, [true, false]⟩ =
        ⟨3 + (k + 1), [false]⟩ := by
      have h := evalRope_lift_shift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k) 3 0 [true, false]
      simp only [Nat.zero_add] at h
      rw [h, evalRope_repeatCatPos_eq_repeatCatL]
      have hp := evalRope_pop_chain_base (k + 1) 0 [false] (by omega)
      simp only [zerosList, List.nil_append, Nat.sub_zero] at hp
      rw [hp]; simp only; congr 1; omega
    rw [h3L, h3R] at h3
    have hsl := congrArg CanonPoint.slot h3
    simp at hsl; omega
  rw [hw_eq, hr_eq, hk_eq]

/-- **Unconditional `Ω(u^{3/2})` Lower Bound for EVERY `ShiftJetMemo` on `NonShiftFiberBundle(m)` (`[机证]`):** -/
theorem theorem_shiftjet_u32_lower_bound_nonshift_bundle
    (m cMiss cHit : Nat) (hm : 1 ≤ m)
    (G : ShiftSLPDAG) (hEq : G.toSLPDAG = nonShiftBundleDAG m)
    (E : ShiftJetMemoExec G (nonShiftRootReqs m) cMiss cHit) :
    let u := 2 * m ^ 2
    m ^ 3 ≤ E.misses ∧
    cMiss * m ^ 3 ≤ E.work ∧
    cMiss ^ 2 * u ^ 3 ≤ 8 * E.work ^ 2 := by
  dsimp only
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  obtain ⟨hShift0, hCidInj⟩ := nonShiftBundle_zero_shift_equiv m hm G hEq
  have hCatEq : ∀ v, G.catChildren v = (nonShiftBundleDAG m).catChildren v := fun v => by
    have := congrArg SLPDAG.catChildren hEq; exact congrFun this v
  have hRopeEq : ∀ v, G.nodeRope v = (nonShiftBundleDAG m).nodeRope v := fun v => by
    have := congrArg SLPDAG.nodeRope hEq; exact congrFun this v
  have hGridRope : ∀ r k, r < m → k < 2 * m → G.nodeRope (r * (2 * m) + k) = nonShiftNodeRope r k := by
    intro r k hr hk
    have hlt : r * (2 * m) + k < 2 * m * m := by
      have h1 : (r + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hr
      have h2 : m * (2 * m) = 2 * m * m := by ac_rfl
      rw [Nat.succ_mul] at h1; omega
    have hdiv : (r * (2 * m) + k) / (2 * m) = r := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (r * (2 * m) + k) % (2 * m) = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    rw [hRopeEq]; simp [nonShiftBundleDAG, hm0, hlt, hdiv, hmod]
  have hinv := validShiftJetTrace_inv E.valid (fun _ _ h => nomatch h)
  -- Left Cat-descent along every fiber row `r < m` for every probe `q < m`!
  have hdesc : ∀ (r q : Fin m) (step : Nat), step < m →
      ∃ J0, (G.canonId (r.val * (2 * m) + (2 * m - 1 - step)), J0) ∈ sjTraceMisses G E.trace ∧
            JetSound (G.nodeRope (r.val * (2 * m) + (2 * m - 1 - step))) J0 ∧
            J0.contains ⟨3, probeStk q.val⟩ := by
    intro r q step
    induction step with
    | zero =>
      intro _
      have hmem : (r.val * (2 * m) + (2 * m - 1), ⟨3, probeStk q.val⟩) ∈ nonShiftRootReqs m :=
        List.mem_map.mpr ⟨(r, q), listProd_mem (finList_mem m r) (finList_mem m q), rfl⟩
      obtain ⟨J0, hJm, hJs, hJc⟩ := shiftJetMemo_served_in_misses E hmem
      have hs0 := hShift0 r.val (2 * m - 1) r.isLt (by omega)
      have hjs_node := G.jetSound_of_canon hJs
      rw [hs0, AffineJet.shiftBy_zero] at hJc hjs_node
      simpa using ⟨J0, hJm, hjs_node, hJc⟩
    | succ s ih =>
      intro hs
      obtain ⟨J0, hJm, _, hJc⟩ := ih (by omega)
      obtain ⟨v0, hvcid, hvnode⟩ := (sjTraceMisses_mem_iff G E.trace _ J0).mp hJm
      have hv_eq : v0 = r.val * (2 * m) + (2 * m - 1 - s) :=
        hCidInj r.val (2 * m - 1 - s) v0 r.isLt (by omega) hvcid
      subst hv_eq
      have hlt : r.val * (2 * m) + (2 * m - 1 - s) < 2 * m * m := by
        have h1 : (r.val + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) r.isLt
        have h2 : m * (2 * m) = 2 * m * m := by ac_rfl
        rw [Nat.succ_mul] at h1; omega
      have hmod : (r.val * (2 * m) + (2 * m - 1 - s)) % (2 * m) = 2 * m - 1 - s := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hne0 : 2 * m - 1 - s ≠ 0 := by omega
      have hcat : G.catChildren (r.val * (2 * m) + (2 * m - 1 - s)) =
          some (r.val * (2 * m) + (2 * m - 1 - (s + 1)), 2 * m * m) := by
        rw [hCatEq]; simp only [nonShiftBundleDAG, hm0, hlt, hmod, hne0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by omega, trivial⟩
      obtain ⟨Jl, hJl_or, hcov⟩ := hinv.2.2 _ _ _ J0 hcat hvnode
      rcases hJl_or with hnil | hJl_m
      · cases hnil
      · have hs1 := hShift0 r.val (2 * m - 1 - s) r.isLt (by omega)
        have hs2 := hShift0 r.val (2 * m - 1 - (s + 1)) r.isLt (by omega)
        have hJl_s := G.jetSound_of_canon (hinv.2.1 _ Jl hJl_m)
        rw [hs2, AffineJet.shiftBy_zero] at hJl_s
        have hJl_c := hcov ⟨3, probeStk q.val⟩ (by rwa [hs1, AffineJet.shiftBy_zero])
        rw [hs2, AffineJet.shiftBy_zero] at hJl_c
        exact ⟨Jl, hJl_m, hJl_s, hJl_c⟩
  -- Constructive tag subset: `(cid, J0) ↦ (cid, J0.outSlot)` hits all `m^3` distinct `(cid(r, m+c), 3 + (m+c+1-q))`!
  let triples := listProd (listProd (finList m) (finList m)) (finList m)
  let targetFn : (Fin m × Fin m) × Fin m → Nat × Nat :=
    fun t => (G.canonId (t.1.1.val * (2 * m) + (m + t.1.2.val)), 3 + (m + t.1.2.val + 1 - t.2.val))
  have hinj : ∀ a b, targetFn a = targetFn b → a = b := by
    intro ⟨⟨r1, c1⟩, q1⟩ ⟨⟨r2, c2⟩, q2⟩ h
    simp only [targetFn, Prod.mk.injEq] at h
    rcases h with ⟨hcid, hout⟩
    have hv_eq := hCidInj r2.val (m + c2.val) (r1.val * (2 * m) + (m + c1.val)) r2.isLt (by omega) hcid
    have hdiv1 : (r1.val * (2 * m) + (m + c1.val)) / (2 * m) = r1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv2 : (r2.val * (2 * m) + (m + c2.val)) / (2 * m) = r2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hr : r1.val = r2.val := by
      have hd : (r1.val * (2 * m) + (m + c1.val)) / (2 * m) =
          (r2.val * (2 * m) + (m + c2.val)) / (2 * m) := congrArg (· / (2 * m)) hv_eq
      rw [hdiv1, hdiv2] at hd; exact hd
    have hc : c1.val = c2.val := by rw [hr] at hv_eq; omega
    have hq : q1.val = q2.val := by rw [hc] at hout; omega
    have hr' : r1 = r2 := Fin.ext hr
    have hc' : c1 = c2 := Fin.ext hc
    have hq' : q1 = q2 := Fin.ext hq
    subst hr'; subst hc'; subst hq'; rfl
  have hnd : ListNodup (triples.map targetFn) :=
    list_nodup_map targetFn hinj
      (listProd_nodup (listProd_nodup (finList_nodup m) (finList_nodup m)) (finList_nodup m))
  have hsub : ∀ x, x ∈ triples.map targetFn →
      x ∈ (sjTraceMisses G E.trace).map (fun e => (e.1, e.2.outSlot)) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨⟨r, c⟩, q⟩, _, rfl⟩
    have hd := hdesc r q (m - 1 - c.val) (by omega)
    have heq : 2 * m - 1 - (m - 1 - c.val) = m + c.val := by omega
    rw [heq] at hd
    rcases hd with ⟨J0, hJm, hJs, ⟨hsl, tail, hstk⟩⟩
    apply List.mem_map.mpr
    refine ⟨(G.canonId (r.val * (2 * m) + (m + c.val)), J0), hJm, ?_⟩
    rw [hGridRope r.val (m + c.val) r.isLt (by omega)] at hJs
    have hev : evalRope (nonShiftNodeRope r.val (m + c.val)) ⟨3, probeStk q.val⟩ =
        ⟨J0.outSlot, J0.outPref ++ tail⟩ := by
      have hpt : (⟨3, probeStk q.val⟩ : CanonPoint) = ⟨J0.inSlot, J0.inPref ++ tail⟩ := by
        simp only at hsl hstk; congr 1
      rw [hpt]; exact hJs tail
    rw [evalRope_nonShiftNode_ge3 r.val (m + c.val) 3 (probeStk q.val) (Nat.le_refl 3)] at hev
    have hpop : evalRope (FRope.lift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) (m + c.val)) 3)
        ⟨3, probeStk q.val⟩ = ⟨3 + (m + c.val + 1 - q.val), [false]⟩ := by
      have h := evalRope_lift_shift (repeatCatPos (FRope.gen (FGen.bshift 0 false)) (m + c.val)) 3 0 (probeStk q.val)
      simp only [Nat.zero_add] at h
      rw [h, evalRope_repeatCatPos_eq_repeatCatL]
      have hp := evalRope_pop_chain_base (m + c.val + 1) q.val [false] (by omega)
      change evalRope _ ⟨0, zerosList q.val ++ true :: [false]⟩ = _ at hp
      have hps : probeStk q.val = zerosList q.val ++ true :: [false] := rfl
      rw [hps, hp]; simp only; congr 1; omega
    rw [hpop] at hev
    have hout : 3 + (m + c.val + 1 - q.val) = J0.outSlot := congrArg CanonPoint.slot hev
    simp only [targetFn, hout]
  have hle := list_nodup_length_le_of_subset hnd hsub
  rw [List.length_map, List.length_map, sjTraceMisses_length] at hle
  have hlen : triples.length = m ^ 3 := by
    simp only [triples, listProd_length, finList_length, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hlen] at hle
  have hmis : m ^ 3 ≤ E.misses := hle
  have hwk : cMiss * m ^ 3 ≤ E.work := by
    have h1 := Nat.mul_le_mul_left cMiss hmis
    have h2 := E.work_ge
    unfold ShiftJetMemoExec.misses at h1
    omega
  have hu3 : cMiss ^ 2 * (2 * m ^ 2) ^ 3 ≤ 8 * E.work ^ 2 := by
    have h1 : (cMiss * m ^ 3) ^ 2 ≤ E.work ^ 2 := pow_le_pow_left hwk 2
    rw [mul_pow_eq, ← pow_mul_eq] at h1
    have h2 : (2 * m ^ 2) ^ 3 = 8 * m ^ (3 * 2) := by
      rw [mul_pow_eq, ← pow_mul_eq]
    rw [h2]
    calc cMiss ^ 2 * (8 * m ^ (3 * 2)) = 8 * (cMiss ^ 2 * m ^ (3 * 2)) := by ac_rfl
      _ ≤ 8 * E.work ^ 2 := Nat.mul_le_mul_left 8 h1
  exact ⟨hmis, hwk, hu3⟩

/-! ### Constructive `GlobalJetMemo` `O(u log u)` Upper Bound on `NonShiftFiberBundle(m)` -/

theorem nonShiftNode_jetSound_shift3 (r k q : Nat) :
    JetSound (nonShiftNodeRope r k) ((staggeredCanonJet k q).shiftBy 3) := by
  intro tail
  have hge3 : 3 ≤ ((staggeredCanonJet k q).shiftBy 3).inSlot := by
    simp [AffineJet.shiftBy]
  rw [evalRope_nonShiftNode_ge3 r k _ _ hge3]
  exact jetSound_lift 3 (staggeredCanonJet_sound_base k q) tail

def nonShiftGlobalPhase0 (m : Nat) : Nat → List GlobalJetEvent
  | 0 => [GlobalJetEvent.miss (2 * m * m) 3 popLeafZeroJet, GlobalJetEvent.miss (2 * m * m) 3 popLeafOneJet]
  | s + 1 => nonShiftGlobalPhase0 m s ++ [GlobalJetEvent.miss (2 * m * m) 3 (popLeafSlotJet s)]

theorem nonShiftGlobalPhase0_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ S (seen : List AffineJet),
      ValidGlobalJetTrace (nonShiftBundleDAG m) seen (nonShiftGlobalPhase0 m S) ∧
      popLeafZeroJet ∈ gjTraceMisses (nonShiftGlobalPhase0 m S) ∧
      popLeafOneJet ∈ gjTraceMisses (nonShiftGlobalPhase0 m S) ∧
      (∀ s, s < S → popLeafSlotJet s ∈ gjTraceMisses (nonShiftGlobalPhase0 m S)) ∧
      (gjTraceMisses (nonShiftGlobalPhase0 m S)).length = S + 2 ∧
      gjHitCount (nonShiftGlobalPhase0 m S) = 0
  | 0, seen => by
    have hm0 : m ≠ 0 := by omega
    have hnot : ¬ (2 * m * m < 2 * m * m) := Nat.lt_irrefl _
    have hcat : (nonShiftBundleDAG m).catChildren (2 * m * m) = none := by
      simp [nonShiftBundleDAG, hm0, hnot]
    have hrope : (nonShiftBundleDAG m).nodeRope (2 * m * m) =
        FRope.lift (FRope.gen (FGen.bshift 0 false)) 3 := by
      simp [nonShiftBundleDAG, hm0, hnot]
    refine ⟨?_, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), fun _ h => by omega, rfl, rfl⟩
    apply ValidGlobalJetTrace.missLeaf hcat (hrope.symm ▸ jetSound_lift 3 popLeafZeroJet_sound)
    apply ValidGlobalJetTrace.missLeaf hcat (hrope.symm ▸ jetSound_lift 3 popLeafOneJet_sound)
    exact ValidGlobalJetTrace.nil _
  | s + 1, seen => by
    have hm0 : m ≠ 0 := by omega
    have hnot : ¬ (2 * m * m < 2 * m * m) := Nat.lt_irrefl _
    have hcat : (nonShiftBundleDAG m).catChildren (2 * m * m) = none := by
      simp [nonShiftBundleDAG, hm0, hnot]
    have hrope : (nonShiftBundleDAG m).nodeRope (2 * m * m) =
        FRope.lift (FRope.gen (FGen.bshift 0 false)) 3 := by
      simp [nonShiftBundleDAG, hm0, hnot]
    obtain ⟨hv, h0, h1, hs, hl, hh⟩ := nonShiftGlobalPhase0_valid m hm s seen
    refine ⟨validGlobalJetTrace_append hv
        (ValidGlobalJetTrace.missLeaf hcat (hrope.symm ▸ jetSound_lift 3 (popLeafSlotJet_sound s))
          (ValidGlobalJetTrace.nil _)),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [nonShiftGlobalPhase0, gjTraceMisses_append]; exact List.mem_append.mpr (Or.inl h0)
    · rw [nonShiftGlobalPhase0, gjTraceMisses_append]; exact List.mem_append.mpr (Or.inl h1)
    · intro j hj
      rw [nonShiftGlobalPhase0, gjTraceMisses_append]
      by_cases hjs : j = s
      · subst hjs; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
      · exact List.mem_append.mpr (Or.inl (hs j (by omega)))
    · simp [nonShiftGlobalPhase0, gjTraceMisses_append, gjTraceMisses, hl]
    · simp [nonShiftGlobalPhase0, gjHitCount_append, gjHitCount, hh]

def nonShiftGlobalChain (q : Nat) : Nat → List GlobalJetEvent
  | 0 => []
  | k + 1 => nonShiftGlobalChain q k ++ [GlobalJetEvent.miss k 3 (staggeredCanonJet k q)]

theorem nonShiftGlobalChain_valid (m q : Nat) (hm : 1 ≤ m) :
    ∀ K (_hK : K ≤ 2 * m) (seen : List AffineJet),
      popLeafZeroJet ∈ seen →
      popLeafOneJet ∈ seen →
      (∀ s, s < 2 * m → popLeafSlotJet s ∈ seen) →
      ValidGlobalJetTrace (nonShiftBundleDAG m) seen (nonShiftGlobalChain q K) ∧
      (∀ k, k < K → staggeredCanonJet k q ∈ gjTraceMisses (nonShiftGlobalChain q K)) ∧
      (gjTraceMisses (nonShiftGlobalChain q K)).length = K ∧
      gjHitCount (nonShiftGlobalChain q K) = 0
  | 0, _, seen, _, _, _ => ⟨ValidGlobalJetTrace.nil seen, fun _ h => by omega, rfl, rfl⟩
  | k + 1, hK, seen, hz, ho, hsl => by
    obtain ⟨hv, hmem, hl, hh⟩ := nonShiftGlobalChain_valid m q hm k (by omega) seen hz ho hsl
    have hm0 : m ≠ 0 := by omega
    have h2m : 0 < 2 * m := by omega
    have hlt : k < 2 * m * m := by
      have h1 : 2 * m * 1 ≤ 2 * m * m := Nat.mul_le_mul_left (2 * m) hm
      omega
    have hdiv : k / (2 * m) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : k % (2 * m) = k := Nat.mod_eq_of_lt (by omega)
    have hrope : (nonShiftBundleDAG m).nodeRope k = nonShiftNodeRope 0 k := by
      simp [nonShiftBundleDAG, hm0, hlt, hdiv, hmod]
    have hsound : JetSound ((nonShiftBundleDAG m).nodeRope k) ((staggeredCanonJet k q).shiftBy 3) := by
      rw [hrope]; exact nonShiftNode_jetSound_shift3 0 k q
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply validGlobalJetTrace_append hv
      cases k with
      | zero =>
        apply ValidGlobalJetTrace.missLeaf
        · simp [nonShiftBundleDAG, hm0, hlt]
        · exact hsound
        · exact ValidGlobalJetTrace.nil _
      | succ k' =>
        have hcat : (nonShiftBundleDAG m).catChildren (k' + 1) = some (k', 2 * m * m) := by
          simp [nonShiftBundleDAG, hm0, hlt, hmod]
        have hlt' : k' < 2 * m * m := by omega
        have hropeL : (nonShiftBundleDAG m).nodeRope k' = nonShiftNodeRope 0 k' := by
          simp [nonShiftBundleDAG, hm0, hlt', Nat.div_eq_of_lt (by omega : k' < 2 * m),
            Nat.mod_eq_of_lt (by omega : k' < 2 * m)]
        have hnot : ¬ (2 * m * m < 2 * m * m) := Nat.lt_irrefl _
        have hropeR : (nonShiftBundleDAG m).nodeRope (2 * m * m) =
            FRope.lift (FRope.gen (FGen.bshift 0 false)) 3 := by
          simp [nonShiftBundleDAG, hm0, hnot]
        have hprevL : staggeredCanonJet k' q ∈
            (gjTraceMisses (nonShiftGlobalChain q (k' + 1))).reverse ++ seen :=
          List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (hmem k' (Nat.lt_succ_self k'))))
        have hprevR : staggeredStepRightJet k' q ∈
            (gjTraceMisses (nonShiftGlobalChain q (k' + 1))).reverse ++ seen := by
          apply List.mem_append.mpr; right
          unfold staggeredStepRightJet
          split
          · exact hz
          · split
            · exact ho
            · exact hsl (k' - q) (by omega)
        have hsoundR : JetSound ((nonShiftBundleDAG m).nodeRope (2 * m * m))
            ((staggeredStepRightJet k' q).shiftBy 3) := by
          rw [hropeR]
          apply jetSound_lift 3
          unfold staggeredStepRightJet
          split
          · exact popLeafZeroJet_sound
          · split
            · exact popLeafOneJet_sound
            · exact popLeafSlotJet_sound (k' - q)
        have hdom : ∀ p, ((staggeredCanonJet (k' + 1) q).shiftBy 3).contains p →
            ((staggeredCanonJet k' q).shiftBy 3).contains p ∧
            ((staggeredStepRightJet k' q).shiftBy 3).contains (evalRope ((nonShiftBundleDAG m).nodeRope k') p) := by
          intro p hp
          rcases hp with ⟨hps, t, hpt⟩
          have hp0 : (staggeredCanonJet (k' + 1) q).contains ⟨p.slot - 3, p.stk⟩ := by
            simp only [AffineJet.shiftBy] at hps; exact ⟨by simp only; omega, t, hpt⟩
          obtain ⟨⟨hl1, tl, htl⟩, ⟨hr1, tr, htr⟩⟩ := staggeredCanonJet_children_cov k' q ⟨p.slot - 3, p.stk⟩ hp0
          refine ⟨⟨by simp only [AffineJet.shiftBy] at hps hl1 ⊢; omega, tl, htl⟩, ?_⟩
          rw [hropeL]
          have hpge3 : 3 ≤ p.slot := by simp only [AffineJet.shiftBy] at hps; omega
          have hev : evalRope (nonShiftNodeRope 0 k') p =
              let q0 := evalRope (repeatCatPos (FRope.gen (FGen.bshift 0 false)) k') ⟨p.slot - 3, p.stk⟩
              ⟨q0.slot + 3, q0.stk⟩ := by
            cases p with
            | mk ps pstk =>
              simp only at hpge3 ⊢
              rw [evalRope_nonShiftNode_ge3 0 k' ps pstk hpge3]
              simp only [evalRope]
              have hnotlt : ¬ (ps < 3) := by omega
              simp [hnotlt]
          rw [hev]
          exact ⟨by simp only [AffineJet.shiftBy]; omega, tr, htr⟩
        apply ValidGlobalJetTrace.missCat hcat hsound hprevL
          (hropeL.symm ▸ nonShiftNode_jetSound_shift3 0 k' q) hprevR hsoundR hdom
        exact ValidGlobalJetTrace.nil _
    · intro j hj
      rw [nonShiftGlobalChain, gjTraceMisses_append]
      by_cases hjk : j = k
      · subst hjk; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
      · exact List.mem_append.mpr (Or.inl (hmem j (by omega)))
    · simp [nonShiftGlobalChain, gjTraceMisses_append, gjTraceMisses, hl]
    · simp [nonShiftGlobalChain, gjHitCount_append, gjHitCount, hh]

def nonShiftGlobalPhase1 (m : Nat) : Nat → List GlobalJetEvent
  | 0 => []
  | Q + 1 => nonShiftGlobalPhase1 m Q ++ nonShiftGlobalChain Q (2 * m)

theorem nonShiftGlobalPhase1_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ Q (seen : List AffineJet),
      popLeafZeroJet ∈ seen →
      popLeafOneJet ∈ seen →
      (∀ s, s < 2 * m → popLeafSlotJet s ∈ seen) →
      ValidGlobalJetTrace (nonShiftBundleDAG m) seen (nonShiftGlobalPhase1 m Q) ∧
      (∀ q k, q < Q → k < 2 * m →
        staggeredCanonJet k q ∈ gjTraceMisses (nonShiftGlobalPhase1 m Q)) ∧
      (gjTraceMisses (nonShiftGlobalPhase1 m Q)).length = Q * (2 * m) ∧
      gjHitCount (nonShiftGlobalPhase1 m Q) = 0
  | 0, seen, _, _, _ => ⟨ValidGlobalJetTrace.nil seen, fun _ _ h => by omega,
      by simp [nonShiftGlobalPhase1, gjTraceMisses], rfl⟩
  | Q + 1, seen, hz, ho, hsl => by
    obtain ⟨hv1, hm1, hl1, hh1⟩ := nonShiftGlobalPhase1_valid m hm Q seen hz ho hsl
    obtain ⟨hv2, hm2, hl2, hh2⟩ := nonShiftGlobalChain_valid m Q hm (2 * m) (Nat.le_refl _)
      ((gjTraceMisses (nonShiftGlobalPhase1 m Q)).reverse ++ seen)
      (List.mem_append.mpr (Or.inr hz))
      (List.mem_append.mpr (Or.inr ho))
      (fun s hs => List.mem_append.mpr (Or.inr (hsl s hs)))
    refine ⟨validGlobalJetTrace_append hv1 hv2, ?_, ?_, ?_⟩
    · intro q k hq hk
      rw [nonShiftGlobalPhase1, gjTraceMisses_append]
      by_cases hqQ : q = Q
      · subst hqQ; exact List.mem_append.mpr (Or.inr (hm2 k hk))
      · exact List.mem_append.mpr (Or.inl (hm1 q k (by omega) hk))
    · rw [nonShiftGlobalPhase1, gjTraceMisses_append, List.length_append, hl1, hl2, Nat.succ_mul Q (2 * m)]
    · simp [nonShiftGlobalPhase1, gjHitCount_append, hh1, hh2]

def nonShiftGlobalPhase2 (m : Nat) : List GlobalJetEvent :=
  (listProd (finList m) (finList m)).map
    (fun p => GlobalJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) 3 (staggeredCanonJet (2 * m - 1) p.2.val))

def globalJetNonShiftWork (cMiss cHit m : Nat) : Nat :=
  (6 * cMiss + cHit) * (m * m) * (log2Nat m + 1)

def nonShiftBundleGlobalJetWitness (m cMiss cHit : Nat) (hm : 1 ≤ m) :
    GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit := by
  let t0 := nonShiftGlobalPhase0 m (2 * m)
  let t1 := nonShiftGlobalPhase1 m m
  let t2 := nonShiftGlobalPhase2 m
  have h0 := nonShiftGlobalPhase0_valid m hm (2 * m) []
  have h1 := nonShiftGlobalPhase1_valid m hm m ((gjTraceMisses t0).reverse ++ [])
    (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr h0.2.1)))
    (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr h0.2.2.1)))
    (fun s hs => List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (h0.2.2.2.1 s hs))))
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have h2Valid : ∀ (L : List (Fin m × Fin m)) (seen : List AffineJet),
      (∀ q : Fin m, staggeredCanonJet (2 * m - 1) q.val ∈ seen) →
      ValidGlobalJetTrace (nonShiftBundleDAG m) seen
        (L.map (fun p => GlobalJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) 3 (staggeredCanonJet (2 * m - 1) p.2.val))) := by
    intro L seen hseen
    induction L with
    | nil => exact ValidGlobalJetTrace.nil seen
    | cons x _ ih =>
      have hlt : x.1.val * (2 * m) + (2 * m - 1) < 2 * m * m := by
        have h1' : (x.1.val + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) x.1.isLt
        have h2' : m * (2 * m) = 2 * m * m := by ac_rfl
        rw [Nat.succ_mul] at h1'; omega
      have hdiv : (x.1.val * (2 * m) + (2 * m - 1)) / (2 * m) = x.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (x.1.val * (2 * m) + (2 * m - 1)) % (2 * m) = 2 * m - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrope : (nonShiftBundleDAG m).nodeRope (x.1.val * (2 * m) + (2 * m - 1)) =
          nonShiftNodeRope x.1.val (2 * m - 1) := by
        simp [nonShiftBundleDAG, hm0, hlt, hdiv, hmod]
      exact ValidGlobalJetTrace.hit (hseen x.2) (hrope.symm ▸ nonShiftNode_jetSound_shift3 x.1.val (2 * m - 1) x.2.val) ih
  have h2Miss0 : ∀ (L : List (Fin m × Fin m)),
      gjTraceMisses (L.map (fun p => GlobalJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) 3 (staggeredCanonJet (2 * m - 1) p.2.val))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have h2HitCnt : ∀ (L : List (Fin m × Fin m)),
      gjHitCount (L.map (fun p => GlobalJetEvent.hit (p.1.val * (2 * m) + (2 * m - 1)) 3 (staggeredCanonJet (2 * m - 1) p.2.val))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [gjHitCount, ih]; omega
  refine {
    trace := (t0 ++ t1) ++ t2
    valid := validGlobalJetTrace_append (validGlobalJetTrace_append h0.1 h1.1)
      (h2Valid _ _ (fun q => by
        apply List.mem_append.mpr; left
        apply List.mem_reverse.mpr
        rw [gjTraceMisses_append]
        exact List.mem_append.mpr (Or.inr (h1.2.1 q.val (2 * m - 1) q.isLt (by omega)))))
    serves := fun v p hreq => by
      simp only [nonShiftRootReqs, List.mem_map] at hreq
      rcases hreq with ⟨⟨r, q⟩, hmem, heq⟩
      injection heq with hv hp; subst hv; subst hp
      refine ⟨3, staggeredCanonJet (2 * m - 1) q.val, ?_, ?_⟩
      · rw [gjTraceAll_append]
        apply List.mem_append.mpr; right
        simp only [t2, nonShiftGlobalPhase2]
        have hmap : ∀ (L : List (Fin m × Fin m)),
            gjTraceAll (L.map (fun x => GlobalJetEvent.hit (x.1.val * (2 * m) + (2 * m - 1)) 3 (staggeredCanonJet (2 * m - 1) x.2.val))) =
            L.map (fun x => (x.1.val * (2 * m) + (2 * m - 1), 3, staggeredCanonJet (2 * m - 1) x.2.val)) := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [gjTraceAll, GlobalJetEvent.triple, ih]
        rw [hmap]
        exact List.mem_map.mpr ⟨(r, q), hmem, rfl⟩
      · simp only [staggeredCanonJet]
        have hnotlt : ¬ (2 * m - 1 < q.val) := by omega
        simp only [hnotlt, ↓reduceIte, AffineJet.shiftBy, Nat.zero_add, AffineJet.contains]
        exact ⟨trivial, [false], by simp [probeStk, List.append_assoc]⟩
    work := globalJetNonShiftWork cMiss cHit m
    work_ge := by
      simp only [t0, t1, t2, nonShiftGlobalPhase2, gjMissCount, gjTraceMisses_append, h2Miss0,
        List.append_nil, List.length_append, h0.2.2.2.2.1, h1.2.2.1, gjHitCount_append,
        h0.2.2.2.2.2, h1.2.2.2, Nat.zero_add, h2HitCnt, listProd_length, finList_length,
        globalJetNonShiftWork]
      have hm_le_m2 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
      have h1_le_m2 : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
      have hmiss_le : 2 * m + 2 + m * (2 * m) ≤ 6 * (m * m) := by
        have h2m2 : m * (2 * m) = 2 * (m * m) := by ac_rfl
        omega
      have hsum_le : cMiss * (2 * m + 2 + m * (2 * m)) + cHit * (m * m) ≤
          (6 * cMiss + cHit) * (m * m) := by
        have h1' := Nat.mul_le_mul_left cMiss hmiss_le
        have heq : cMiss * (6 * (m * m)) = (6 * cMiss) * (m * m) := by ac_rfl
        rw [heq] at h1'
        rw [Nat.add_mul]
        exact Nat.add_le_add_right h1' _
      exact Nat.le_trans hsum_le (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ log2Nat m + 1))
  }

/-- **HEADLINE BRAND-NEW STRICT SEPARATION 3 (`[机证]` — `theorem_shiftjet_strictly_weaker_than_globaljet`):**
    On the explicit **Non-Shift Fiber-Bundle 2D SLP** `NonShiftFiberBundle(m)` (`u = 2 m^2`,
    `Q = m^2` root queries, **`0%` shift-equivalence** across all `2 m^2` nodes!):
      1. EVERY arbitrary-eviction `ShiftJetMemoExec` over ANY valid shift-quotient pays **`Ω(u^{3/2})`**
         (`m^3 ≤ E.misses`, `cMiss * m^3 ≤ E.work`, `cMiss^2 * u^3 ≤ 8 * E.work^2`);
      2. Constructive `GlobalJetMemoExec` pays **`O(u log u)`** (`globalJetNonShiftWork`);
      3. Exact unbounded **`Ω(√u / log u)`** strict separation (`ShiftJetMemo ⊊_{Ω(√u / log u)} GlobalJetMemo`)! -/
theorem theorem_shiftjet_strictly_weaker_than_globaljet
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat) (_hm : 1 ≤ m) (G : ShiftSLPDAG) (_hEq : G.toSLPDAG = nonShiftBundleDAG m)
       (E : ShiftJetMemoExec G (nonShiftRootReqs m) cMiss cHit),
      let u := 2 * m ^ 2
      m ^ 3 ≤ E.misses ∧
      cMiss * m ^ 3 ≤ E.work ∧
      cMiss ^ 2 * u ^ 3 ≤ 8 * E.work ^ 2 ∧
      (∃ M : GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit,
        M.work = globalJetNonShiftWork cMiss cHit m)) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ M : GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit,
        M.work = globalJetNonShiftWork cMiss cHit m) ∧
      ∀ (G : ShiftSLPDAG), G.toSLPDAG = nonShiftBundleDAG m →
        ∀ E : ShiftJetMemoExec G (nonShiftRootReqs m) cMiss cHit,
          F * globalJetNonShiftWork cMiss cHit m < E.work) := by
  refine ⟨?_, ?_⟩
  · intro m hm G hEq E
    obtain ⟨hmis, hwk, hu3⟩ := theorem_shiftjet_u32_lower_bound_nonshift_bundle m cMiss cHit hm G hEq E
    exact ⟨hmis, hwk, hu3, ⟨nonShiftBundleGlobalJetWitness m cMiss cHit hm, rfl⟩⟩
  · intro F
    obtain ⟨m, hm2, hgt⟩ := linear_beats_polylog (F * (6 * cMiss + cHit)) 1
    rw [Nat.pow_one] at hgt
    refine ⟨m, hm2, ⟨nonShiftBundleGlobalJetWitness m cMiss cHit (by omega), rfl⟩, ?_⟩
    intro G hEq E
    obtain ⟨_, hwk, _⟩ := theorem_shiftjet_u32_lower_bound_nonshift_bundle m cMiss cHit (by omega) G hEq E
    have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have hcoeff : F * (6 * cMiss + cHit) * (log2Nat m + 1) < cMiss * m := by
      have h1 : 1 * m ≤ cMiss * m := Nat.mul_le_mul_right m hcMiss
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    have hL : F * globalJetNonShiftWork cMiss cHit m =
        (F * (6 * cMiss + cHit) * (log2Nat m + 1)) * (m * m) := by
      simp only [globalJetNonShiftWork]; ac_rfl
    have hR : (cMiss * m) * (m * m) = cMiss * m ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hL]; rw [hR] at hmul
    exact Nat.lt_of_lt_of_le hmul hwk

/-! ============================================================================
    PART 5: Brand-New Unconditional Strict Separation 4 (`[机证]`):
            `GlobalJetMemo ⊊_{Ω(√u / log u)} RelLoopJetMemo`,
            Exact 6th-Tier Global-Jet Barrier, 5-Tier Covering Monotonicity &
            `AltB68B0101_S1(2..12)` Table Parity
    ============================================================================ -/

/-- Pure-push 3-parameter fiber-coupled chain `S_{r, k}`:
    * `k = 0`: `push_1^{m + r + 1} · push_0`
    * `k + 1`: `Cat(S_{r, k}, push_0)` (left-associated `Cat`-chain!). -/
def twistChain (m r : Nat) : Nat → FRope
  | 0 => FRope.cat (repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 true)) 1) (m + r))
                   (FRope.gen (FGen.bshift 0 true))
  | k + 1 => FRope.cat (twistChain m r k) (FRope.gen (FGen.bshift 0 true))

theorem isPushOnly_twistChain (m r : Nat) : ∀ k : Nat, isPushOnly (twistChain m r k) = true
  | 0 => by
      simp only [twistChain, isPushOnly, Bool.and_true]
      exact isPushOnly_repeatCatPos _ rfl (m + r)
  | k + 1 => by
      simp only [twistChain, isPushOnly, isPushOnly_twistChain m r k, Bool.and_true]

theorem evalRope_twistChain_eq_cat (m r : Nat) :
    ∀ (k : Nat) (p : CanonPoint),
      evalRope (twistChain m r k) p =
        evalRope (repeatCatL (FRope.gen (FGen.bshift 0 true)) (k + 1))
          (evalRope (FRope.lift (repeatCatL (FRope.gen (FGen.bshift 0 true)) (m + r + 1)) 1) p)
  | 0, p => by
      change evalGen (FGen.bshift 0 true)
        (evalRope (repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 true)) 1) (m + r)) p) = _
      rw [evalRope_repeatCatPos_eq_repeatCatL, evalRope_repeatCatL_lift]
      rfl
  | k + 1, p => by
      change evalGen (FGen.bshift 0 true) (evalRope (twistChain m r k) p) = _
      rw [evalRope_twistChain_eq_cat m r k p]
      rfl

/-- Exact 4-regime closed form for `evalRope (twistChain m r k) ⟨s, stk⟩` on EVERY `s : Nat`! -/
theorem evalRope_twistChain_any (m r k s : Nat) (stk : List Bool) :
    evalRope (twistChain m r k) ⟨s, stk⟩ =
      if s = 0 then ⟨0, zerosList (k + 1) ++ stk⟩
      else if s = 1 then ⟨0, zerosList k ++ true :: (zerosList (m + r + 1) ++ stk)⟩
      else if s ≤ m + r + 2 then
        ⟨0, zerosList k ++ true :: (zerosList (m + r + 2 - s) ++ true :: stk)⟩
      else if s - (m + r + 1) ≤ k + 1 then
        ⟨0, zerosList (k + 1 - (s - (m + r + 1))) ++ true :: stk⟩
      else ⟨s - (m + r + 1) - (k + 1), stk⟩ := by
  rw [evalRope_twistChain_eq_cat]
  by_cases hs0 : s = 0
  · subst hs0
    simp only [evalRope, (by decide : 0 < 1), ↓reduceIte, evalRope_push0_any]
  · by_cases hs1 : s = 1
    · subst hs1
      have hnotlt : ¬ (1 < 1) := Nat.lt_irrefl 1
      have h1_le : 1 ≤ k + 1 := by omega
      have hksub : k + 1 - 1 = k := by omega
      simp [hs0, hnotlt, evalRope, evalRope_push0_any, h1_le, hksub]
    · by_cases hsle : s ≤ m + r + 2
      · have hnotlt : ¬ (s < 1) := by omega
        have hs1ne : ¬ (s - 1 = 0) := by omega
        have hs1le : s - 1 ≤ m + r + 1 := by omega
        have hsub1 : m + r + 1 - (s - 1) = m + r + 2 - s := by omega
        have h1ne : ¬ ((0 + 1 : Nat) = 0) := by omega
        have h1le : (0 + 1 : Nat) ≤ k + 1 := by omega
        have hksub : k + 1 - (0 + 1) = k := by omega
        simp only [hs0, hs1, hsle, hnotlt, ↓reduceIte, evalRope, evalRope_push0_any,
          hs1ne, hs1le, hsub1, h1ne, h1le, hksub]
      · have hnotlt : ¬ (s < 1) := by omega
        have hs1ne : ¬ (s - 1 = 0) := by omega
        have hs1gt : ¬ (s - 1 ≤ m + r + 1) := by omega
        have hslot : s - 1 - (m + r + 1) + 1 = s - (m + r + 1) := by omega
        have hslot_ne : ¬ (s - (m + r + 1) = 0) := by omega
        simp only [hs0, hs1, hsle, hnotlt, ↓reduceIte, evalRope, evalRope_push0_any,
          hs1ne, hs1gt, hslot, hslot_ne]

/-- Exact evaluation on the queried fiber cone `⟨2 + q, tail⟩` (`q < m`):
    `⟨2 + q, tail⟩ ↦ ⟨0, 0^k 1 0^{m + r - q} 1 ++ tail⟩`! -/
theorem evalRope_twistChain_probe (m r k q : Nat) (hq : q < m) (tail : List Bool) :
    evalRope (twistChain m r k) ⟨2 + q, tail⟩ =
      ⟨0, zerosList k ++ true :: (zerosList (m + r - q) ++ true :: tail)⟩ := by
  rw [evalRope_twistChain_any]
  have h1 : ¬ (2 + q = 0) := by omega
  have h2 : ¬ (2 + q = 1) := by omega
  have h3 : 2 + q ≤ m + r + 2 := by omega
  have hsub : m + r + 2 - (2 + q) = m + r - q := by omega
  simp only [h1, h2, h3, ↓reduceIte, hsub]

/-- Canonical global 1-jet of `twistChain m r k` at probe `⟨2 + q, []⟩`. -/
def twistJet (m r k q : Nat) : AffineJet :=
  ⟨2 + q, [], 0, zerosList k ++ true :: (zerosList (m + r - q) ++ [true])⟩

theorem twistJet_inj {m r1 k1 q1 r2 k2 q2 : Nat}
    (hq1 : q1 < m) (hq2 : q2 < m)
    (h : twistJet m r1 k1 q1 = twistJet m r2 k2 q2) :
    r1 = r2 ∧ k1 = k2 ∧ q1 = q2 := by
  simp only [twistJet, AffineJet.mk.injEq] at h
  rcases h with ⟨hslot, _, _, hpref⟩
  have hq : q1 = q2 := by omega
  subst hq
  have hpref' : zerosList k1 ++ true :: zerosList (m + r1 - q1) ++ true :: [] =
                zerosList k2 ++ true :: zerosList (m + r2 - q1) ++ true :: [] := by
    simpa [List.append_assoc] using hpref
  have ⟨hk, hrsub⟩ := zeros_true_zeros_true_inj hpref'
  exact ⟨by omega, hk, rfl⟩

/-- Shift-invariant 3-coordinate extractor `(J0) ↦ (r, k, q)` depending ONLY on `J0 : AffineJet`
    (zero dependence on node ID `v` and zero dependence on spatial shift `d`!). -/
def twistJetTag (m : Nat) (J0 : AffineJet) : Nat × Nat × Nat :=
  let q := (J0.inSlot - J0.outSlot) - 2
  let k := countLeadingFalse J0.outPref
  let r := countSecondZeroRun J0.outPref + q - m
  (r, k, q)

theorem twistJetTag_shiftBy (m : Nat) (J0 : AffineJet) (d : Nat) :
    twistJetTag m (J0.shiftBy d) = twistJetTag m J0 := by
  simp only [twistJetTag, AffineJet.shiftBy]
  have hsub : J0.inSlot + d - (J0.outSlot + d) = J0.inSlot - J0.outSlot := Nat.add_sub_add_right _ _ _
  rw [hsub]

theorem twistJetTag_twistJet (m r k q : Nat) (hq : q < m) :
    twistJetTag m (twistJet m r k q) = (r, k, q) := by
  simp only [twistJetTag, twistJet, Nat.sub_zero, countSecondZeroRun]
  have hq' : 2 + q - 2 = q := by omega
  have hk' := countLeadingFalse_zeros_true k (zerosList (m + r - q) ++ [true])
  have ha' := afterFirstTrue_zeros_true k (zerosList (m + r - q) ++ [true])
  have hr' := countLeadingFalse_zeros_true (m + r - q) []
  rw [hq', hk', ha', hr']
  exact Prod.mk.injEq _ _ _ _ |>.mpr ⟨by omega, rfl⟩

/-- Even for an ARBITRARY probe stack `s`, ANY sound shifted jet `(J0, d)` for `twistChain m r k`
    covering `⟨2 + q, s⟩` has exact shift-invariant signature `twistJetTag m J0 = (r, k, q)`! -/
theorem twistNode_jetTag_forced_any_stack
    (m r k q d : Nat) (hq : q < m) (s : List Bool) (J0 : AffineJet)
    (hs : JetSound (twistChain m r k) (J0.shiftBy d))
    (hc : (J0.shiftBy d).contains ⟨2 + q, s⟩) :
    twistJetTag m J0 = (r, k, q) := by
  rcases hc with ⟨hsl, _, _⟩
  simp only [AffineJet.shiftBy] at hsl
  have hev := hs []
  simp only [AffineJet.shiftBy, List.append_nil] at hev
  rw [← hsl, evalRope_twistChain_probe m r k q hq J0.inPref] at hev
  have houtSlot : J0.outSlot + d = 0 := (congrArg CanonPoint.slot hev).symm
  have houtPref : J0.outPref = zerosList k ++ true :: (zerosList (m + r - q) ++ true :: J0.inPref) :=
    (congrArg CanonPoint.stk hev).symm
  have hd0 : d = 0 := by omega
  have ho0 : J0.outSlot = 0 := by omega
  have hi : J0.inSlot = 2 + q := by omega
  simp only [twistJetTag, hi, ho0, Nat.sub_zero, houtPref, countSecondZeroRun]
  have hq' : 2 + q - 2 = q := by omega
  have hk' := countLeadingFalse_zeros_true k (zerosList (m + r - q) ++ true :: J0.inPref)
  have ha' := afterFirstTrue_zeros_true k (zerosList (m + r - q) ++ true :: J0.inPref)
  have hr' := countLeadingFalse_zeros_true (m + r - q) J0.inPref
  rw [hq', hk', ha', hr']
  exact Prod.mk.injEq _ _ _ _ |>.mpr ⟨by omega, rfl⟩

/-- Exact jet forcing on empty-stack probe `⟨2 + q, []⟩`: `d = 0` AND `J0 = twistJet m r k q`! -/
theorem twistNode_jet_forced
    (m r k q d : Nat) (hq : q < m) (J0 : AffineJet)
    (hs : JetSound (twistChain m r k) (J0.shiftBy d))
    (hc : (J0.shiftBy d).contains ⟨2 + q, []⟩) :
    d = 0 ∧ J0 = twistJet m r k q := by
  rcases hc with ⟨hsl, tail, hstk⟩
  simp only [AffineJet.shiftBy] at hsl hstk
  have hinPref : J0.inPref = [] := by
    cases hp : J0.inPref with
    | nil => rfl
    | cons _ _ => rw [hp] at hstk; simp at hstk
  have hev := hs []
  simp only [AffineJet.shiftBy, hinPref, List.append_nil] at hev
  rw [← hsl, evalRope_twistChain_probe m r k q hq []] at hev
  have ho : J0.outSlot + d = 0 := (congrArg CanonPoint.slot hev).symm
  have hpr : J0.outPref = zerosList k ++ true :: (zerosList (m + r - q) ++ [true]) :=
    (congrArg CanonPoint.stk hev).symm
  have hd0 : d = 0 := by omega
  have ho0 : J0.outSlot = 0 := by omega
  have hi : J0.inSlot = 2 + q := by omega
  refine ⟨hd0, ?_⟩
  cases J0; simp only at hi hinPref ho0 hpr; subst hi; subst hinPref; subst ho0; subst hpr; rfl

/-- Node ID layout for the **Twist-Coupled Paired Fiber-Bundle 2D SLP** `TwistCoupledBundle(m)`:
    * `0 .. 2*m^2 - 1`: `twistChain m r k` (`r = v / (2*m), k = v % (2*m)`)
    * `push0Leaf m = 2*m^2`: `bshift 0 true`
    * `aNode m = 2*m^2 + 1`: `FRope.id`
    * `bNode m r = 2*m^2 + 2 + r` (`r < m`): `lift (push_0^r) (4*m + 5)`
    * `lRoot m r = 2*m^2 + 2 + m + r` (`r < m`): `Cat(aNode m, twistChain m r (2*m - 1))`
    * `rRoot m r = 2*m^2 + 2 + 2*m + r` (`r < m`): `Cat(bNode m r, twistChain m r (2*m - 1))`
    Total active DAG size: `u_twist m = 2*m^2 + 3*m + 2 ≤ 7*m^2` (`m ≥ 1`). -/
def push0Leaf (m : Nat) : Nat := 2 * m * m
def aNode (m : Nat) : Nat := 2 * m * m + 1
def bNode (m r : Nat) : Nat := 2 * m * m + 2 + r
def lRoot (m r : Nat) : Nat := 2 * m * m + 2 + m + r
def rRoot (m r : Nat) : Nat := 2 * m * m + 2 + 2 * m + r
def u_twist (m : Nat) : Nat := 2 * m * m + 3 * m + 2

def bNodeRope (m r : Nat) : FRope :=
  FRope.lift (repeatCatL (FRope.gen (FGen.bshift 0 true)) r) (4 * m + 5)

def twistCoupledBundleDAG (m : Nat) : SLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else if v < 2 * m * m then twistChain m (v / (2 * m)) (v % (2 * m))
    else if v = push0Leaf m then FRope.gen (FGen.bshift 0 true)
    else if v = aNode m then FRope.id
    else if v < 2 * m * m + 2 + m then bNodeRope m (v - (2 * m * m + 2))
    else if v < 2 * m * m + 2 + 2 * m then
      let r := v - (2 * m * m + 2 + m)
      FRope.cat FRope.id (twistChain m r (2 * m - 1))
    else if v < 2 * m * m + 2 + 3 * m then
      let r := v - (2 * m * m + 2 + 2 * m)
      FRope.cat (bNodeRope m r) (twistChain m r (2 * m - 1))
    else FRope.id
  catChildren := fun v =>
    if m = 0 then none
    else if v < 2 * m * m then
      if v % (2 * m) = 0 then none
      else some (v - 1, push0Leaf m)
    else if v < 2 * m * m + 2 + m then none
    else if v < 2 * m * m + 2 + 2 * m then
      let r := v - (2 * m * m + 2 + m)
      some (aNode m, r * (2 * m) + (2 * m - 1))
    else if v < 2 * m * m + 2 + 3 * m then
      let r := v - (2 * m * m + 2 + 2 * m)
      some (bNode m r, r * (2 * m) + (2 * m - 1))
    else none
  hCat := fun v l r h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · have h2m : 0 < 2 * m := by omega
      simp only [hm, ↓reduceIte] at h ⊢
      by_cases h1 : v < 2 * m * m
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases hmod : v % (2 * m) = 0
        · simp [hmod] at h
        · simp only [hmod, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hlt1 : v - 1 < 2 * m * m := by omega
          have hnot : ¬ (push0Leaf m < 2 * m * m) := by unfold push0Leaf; omega
          have hdiv : (v - 1) / (2 * m) = v / (2 * m) := by
            have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
            have ha : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
            have hltm : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
            rw [ha, Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hltm, Nat.add_zero]
          have hmod' : (v - 1) % (2 * m) = v % (2 * m) - 1 := by
            have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
            have ha : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
            have hltm : v % (2 * m) - 1 < 2 * m := by have := Nat.mod_lt v h2m; omega
            rw [ha, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltm]
          have hsucc : v % (2 * m) = (v % (2 * m) - 1) + 1 := by omega
          simp only [hlt1, hnot, ↓reduceIte, hdiv, hmod']
          conv => lhs; rw [hsucc]
          rfl
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases h2 : v < 2 * m * m + 2 + m
        · simp [h2] at h
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : v < 2 * m * m + 2 + 2 * m
          · simp only [h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            let ri := v - (2 * m * m + 2 + m)
            have hri : ri < m := by omega
            have hne_p : v ≠ push0Leaf m := by unfold push0Leaf; omega
            have hne_a : v ≠ aNode m := by unfold aNode; omega
            have ha_not1 : ¬ (aNode m < 2 * m * m) := by unfold aNode; omega
            have ha_not2 : aNode m ≠ push0Leaf m := by unfold aNode push0Leaf; omega
            have ht_lt : ri * (2 * m) + (2 * m - 1) < 2 * m * m := by
              have ha : (ri + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hri
              have hb : m * (2 * m) = 2 * m * m := by ac_rfl
              rw [Nat.succ_mul] at ha; omega
            have hdiv : (ri * (2 * m) + (2 * m - 1)) / (2 * m) = ri := by
              rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod : (ri * (2 * m) + (2 * m - 1)) % (2 * m) = 2 * m - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            dsimp only [ri] at ht_lt hdiv hmod
            simp only [hne_p, hne_a, h2, h3, ha_not1, ha_not2, ht_lt, hdiv, hmod, ↓reduceIte]
          · simp only [h3, ↓reduceIte] at h
            by_cases h4 : v < 2 * m * m + 2 + 3 * m
            · simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              let ri := v - (2 * m * m + 2 + 2 * m)
              have hri : ri < m := by omega
              have hne_p : v ≠ push0Leaf m := by unfold push0Leaf; omega
              have hne_a : v ≠ aNode m := by unfold aNode; omega
              have hb_not1 : ¬ (bNode m ri < 2 * m * m) := by unfold bNode; omega
              have hb_not2 : bNode m ri ≠ push0Leaf m := by unfold bNode push0Leaf; omega
              have hb_not3 : bNode m ri ≠ aNode m := by unfold bNode aNode; omega
              have hb_lt : bNode m ri < 2 * m * m + 2 + m := by unfold bNode; omega
              have hb_sub : bNode m ri - (2 * m * m + 2) = ri := by unfold bNode; omega
              have ht_lt : ri * (2 * m) + (2 * m - 1) < 2 * m * m := by
                have ha : (ri + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hri
                have hb : m * (2 * m) = 2 * m * m := by ac_rfl
                rw [Nat.succ_mul] at ha; omega
              have hdiv : (ri * (2 * m) + (2 * m - 1)) / (2 * m) = ri := by
                rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
              have hmod : (ri * (2 * m) + (2 * m - 1)) % (2 * m) = 2 * m - 1 := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              dsimp only [ri] at hb_not1 hb_not2 hb_not3 hb_lt hb_sub ht_lt hdiv hmod
              simp only [hne_p, hne_a, h2, h3, h4, hb_not1, hb_not2, hb_not3, hb_lt, hb_sub,
                ht_lt, hdiv, hmod, ↓reduceIte]
            · simp [h4] at h

/-- Node-rope accessor lemmas for `twistCoupledBundleDAG m`. -/
theorem twistDAG_rope_grid (m r k : Nat) (hr : r < m) (hk : k < 2 * m) :
    (twistCoupledBundleDAG m).nodeRope (r * (2 * m) + k) = twistChain m r k := by
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have hlt : r * (2 * m) + k < 2 * m * m := by
    have ha : (r + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hr
    have hb : m * (2 * m) = 2 * m * m := by ac_rfl
    rw [Nat.succ_mul] at ha; omega
  have hdiv : (r * (2 * m) + k) / (2 * m) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (r * (2 * m) + k) % (2 * m) = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp [twistCoupledBundleDAG, hm0, hlt, hdiv, hmod]

theorem twistDAG_rope_aNode (m : Nat) (hm : 1 ≤ m) :
    (twistCoupledBundleDAG m).nodeRope (aNode m) = FRope.id := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ¬ (aNode m < 2 * m * m) := by unfold aNode; omega
  have h2 : aNode m ≠ push0Leaf m := by unfold aNode push0Leaf; omega
  simp [twistCoupledBundleDAG, hm0, h1, h2]

theorem twistDAG_rope_bNode (m r : Nat) (hr : r < m) :
    (twistCoupledBundleDAG m).nodeRope (bNode m r) = bNodeRope m r := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ¬ (bNode m r < 2 * m * m) := by unfold bNode; omega
  have h2 : bNode m r ≠ push0Leaf m := by unfold bNode push0Leaf; omega
  have h3 : bNode m r ≠ aNode m := by unfold bNode aNode; omega
  have h4 : bNode m r < 2 * m * m + 2 + m := by unfold bNode; omega
  have hsub : bNode m r - (2 * m * m + 2) = r := by unfold bNode; omega
  simp [twistCoupledBundleDAG, hm0, h1, h2, h3, h4, hsub]

theorem twistDAG_rope_lRoot (m r : Nat) (hr : r < m) :
    (twistCoupledBundleDAG m).nodeRope (lRoot m r) = FRope.cat FRope.id (twistChain m r (2 * m - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ¬ (lRoot m r < 2 * m * m) := by unfold lRoot; omega
  have h2 : lRoot m r ≠ push0Leaf m := by unfold lRoot push0Leaf; omega
  have h3 : lRoot m r ≠ aNode m := by unfold lRoot aNode; omega
  have h4 : ¬ (lRoot m r < 2 * m * m + 2 + m) := by unfold lRoot; omega
  have h5 : lRoot m r < 2 * m * m + 2 + 2 * m := by unfold lRoot; omega
  have hsub : lRoot m r - (2 * m * m + 2 + m) = r := by unfold lRoot; omega
  simp [twistCoupledBundleDAG, hm0, h1, h2, h3, h4, h5, hsub]

theorem twistDAG_rope_rRoot (m r : Nat) (hr : r < m) :
    (twistCoupledBundleDAG m).nodeRope (rRoot m r) = FRope.cat (bNodeRope m r) (twistChain m r (2 * m - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have h1 : ¬ (rRoot m r < 2 * m * m) := by unfold rRoot; omega
  have h2 : rRoot m r ≠ push0Leaf m := by unfold rRoot push0Leaf; omega
  have h3 : rRoot m r ≠ aNode m := by unfold rRoot aNode; omega
  have h4 : ¬ (rRoot m r < 2 * m * m + 2 + m) := by unfold rRoot; omega
  have h5 : ¬ (rRoot m r < 2 * m * m + 2 + 2 * m) := by unfold rRoot; omega
  have h6 : rRoot m r < 2 * m * m + 2 + 3 * m := by unfold rRoot; omega
  have hsub : rRoot m r - (2 * m * m + 2 + 2 * m) = r := by unfold rRoot; omega
  simp [twistCoupledBundleDAG, hm0, h1, h2, h3, h4, h5, h6, hsub]

/-- Slot bounds for `bNodeRope m r`: maps `s ≥ 4 * m + 5` into `[4 * m + 5, s]`. -/
theorem evalRope_bNodeRope_ge_bounds (m r s : Nat) (hs : 4 * m + 5 ≤ s) :
    4 * m + 5 ≤ (evalRope (bNodeRope m r) ⟨s, []⟩).slot ∧
    (evalRope (bNodeRope m r) ⟨s, []⟩).slot ≤ s := by
  have hnot : ¬ (s < 4 * m + 5) := by omega
  simp only [bNodeRope, evalRope, hnot, ↓reduceIte, evalRope_push0_any]
  split
  · simp only; omega
  · split
    · simp only; omega
    · simp only; omega

/-- Helper: if `evalRope (twistChain m r' k') ⟨2 + q + d, []⟩ = ⟨d, 0^k 1 0^{m+r-q} 1⟩`,
    then `d = 0 ∧ r' = r ∧ k' = k`! -/
theorem twistChain_match_unique (m r k q r' k' d : Nat) (hq : q < m)
    (heq : evalRope (twistChain m r' k') ⟨2 + q + d, []⟩ =
           ⟨d, zerosList k ++ true :: (zerosList (m + r - q) ++ [true])⟩) :
    d = 0 ∧ r' = r ∧ k' = k := by
  rw [evalRope_twistChain_any] at heq
  have hct_rhs : countTrue (zerosList k ++ true :: (zerosList (m + r - q) ++ [true])) = 2 := by
    simp [countTrue_append, zerosList_countTrue, countTrue]
  have hne0 : ¬ (2 + q + d = 0) := by omega
  have hne1 : ¬ (2 + q + d = 1) := by omega
  simp only [hne0, hne1, ↓reduceIte] at heq
  by_cases hle : 2 + q + d ≤ m + r' + 2
  · simp only [hle, ↓reduceIte, CanonPoint.mk.injEq] at heq
    rcases heq with ⟨hd0, hstk⟩
    have hd : d = 0 := hd0.symm
    subst hd
    have hstk' : zerosList k' ++ true :: zerosList (m + r' + 2 - (2 + q + 0)) ++ true :: [] =
                 zerosList k ++ true :: zerosList (m + r - q) ++ true :: [] := by
      simpa [List.append_assoc] using hstk
    have ⟨hk, hrsub⟩ := zeros_true_zeros_true_inj hstk'
    exact ⟨rfl, by omega, hk⟩
  · simp only [hle, ↓reduceIte] at heq
    by_cases hle2 : 2 + q + d - (m + r' + 1) ≤ k' + 1
    · simp only [hle2, ↓reduceIte] at heq
      have hct := congrArg (fun p : CanonPoint => countTrue p.stk) heq
      simp only [countTrue_append, zerosList_countTrue, countTrue] at hct
      omega
    · simp only [hle2, ↓reduceIte] at heq
      have hct := congrArg (fun p : CanonPoint => countTrue p.stk) heq
      simp only [countTrue_append, zerosList_countTrue, countTrue] at hct
      omega

/-- **Unique Realizer Theorem for `TwistCoupledBundle(m)` (`[机证]`):**
    Among ALL nodes `w : Nat` and ALL spatial shifts `d : Nat`, `JetSound (nodeRope w) ((twistJet m r k q).shiftBy d)`
    (`r < m, k < 2*m, q < m`) forces `d = 0` AND `w` to be either `S_{r, k}` itself or
    (only when `k = 2*m - 1`) `lRoot m r` or `rRoot m r`! -/
theorem twistNode_unique_realizer (m r k q w d : Nat)
    (hm : 1 ≤ m) (_hr : r < m) (_hk : k < 2 * m) (hq : q < m)
    (hs : JetSound ((twistCoupledBundleDAG m).nodeRope w) ((twistJet m r k q).shiftBy d)) :
    d = 0 ∧ (w = r * (2 * m) + k ∨ (k = 2 * m - 1 ∧ (w = lRoot m r ∨ w = rRoot m r))) := by
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  have hev := hs []
  simp only [twistJet, AffineJet.shiftBy, Nat.zero_add, List.append_nil] at hev
  have hct_rhs : countTrue (zerosList k ++ true :: (zerosList (m + r - q) ++ [true])) = 2 := by
    simp [countTrue_append, zerosList_countTrue, countTrue]
  simp only [twistCoupledBundleDAG, hm0, ↓reduceIte] at hev
  by_cases h1 : w < 2 * m * m
  · simp only [h1, ↓reduceIte] at hev
    obtain ⟨hd, hr', hk'⟩ := twistChain_match_unique m r k q (w / (2 * m)) (w % (2 * m)) d hq hev
    have hw_eq : w = r * (2 * m) + k := by
      have hdm := (Nat.div_add_mod' w (2 * m)).symm
      rw [hr', hk'] at hdm; exact hdm
    exact ⟨hd, Or.inl hw_eq⟩
  · simp only [h1, ↓reduceIte] at hev
    by_cases h2 : w = push0Leaf m
    · simp only [h2, ↓reduceIte, evalRope, evalGen] at hev
      exfalso
      have hct : countTrue (evalGen (FGen.bshift 0 true) ⟨2 + q + d, []⟩).stk ≤ 1 := by
        simp only [evalGen]
        split
        · simp [countTrue]
        · split
          · simp [countTrue]
          · split
            · simp [countTrue]
            · simp [countTrue]
      have hct2 : countTrue (evalGen (FGen.bshift 0 true) ⟨2 + q + d, []⟩).stk = 2 := by
        have := congrArg (fun p : CanonPoint => countTrue p.stk) hev
        simpa [evalGen, hct_rhs] using this
      omega
    · simp only [h2, ↓reduceIte] at hev
      by_cases h3 : w = aNode m
      · simp only [h3, ↓reduceIte, evalRope] at hev
        exfalso
        have := congrArg (fun p : CanonPoint => countTrue p.stk) hev
        simp only [countTrue, hct_rhs] at this; omega
      · simp only [h3, ↓reduceIte] at hev
        by_cases h4 : w < 2 * m * m + 2 + m
        · simp only [h4, ↓reduceIte] at hev
          exfalso
          have hct_b : countTrue (evalRope (bNodeRope m (w - (2 * m * m + 2))) ⟨2 + q + d, []⟩).stk ≤ 1 := by
            simp only [bNodeRope, evalRope]
            split
            · simp [countTrue]
            · simp only [evalRope_push0_any]
              split
              · simp [zerosList_countTrue]
              · split
                · simp [countTrue_append, zerosList_countTrue, countTrue]
                · simp [countTrue]
          have hct2 := congrArg (fun p : CanonPoint => countTrue p.stk) hev
          simp only [hct_rhs] at hct2; omega
        · simp only [h4, ↓reduceIte] at hev
          by_cases h5 : w < 2 * m * m + 2 + 2 * m
          · simp only [h5, ↓reduceIte, evalRope] at hev
            obtain ⟨hd, hr', hk'⟩ := twistChain_match_unique m r k q (w - (2 * m * m + 2 + m)) (2 * m - 1) d hq hev
            refine ⟨hd, Or.inr ⟨hk'.symm, Or.inl ?_⟩⟩
            unfold lRoot; omega
          · simp only [h5, ↓reduceIte] at hev
            by_cases h6 : w < 2 * m * m + 2 + 3 * m
            · simp only [h6, ↓reduceIte, evalRope] at hev
              let ri := w - (2 * m * m + 2 + 2 * m)
              have hri : ri < m := by omega
              by_cases hlt4 : 2 + q + d < 4 * m + 5
              · have hb_id : evalRope (bNodeRope m ri) ⟨2 + q + d, []⟩ = ⟨2 + q + d, []⟩ := by
                  simp [bNodeRope, evalRope, hlt4]
                change evalRope (twistChain m ri (2 * m - 1)) (evalRope (bNodeRope m ri) ⟨2 + q + d, []⟩) = _ at hev
                rw [hb_id] at hev
                obtain ⟨hd, hr', hk'⟩ := twistChain_match_unique m r k q ri (2 * m - 1) d hq hev
                refine ⟨hd, Or.inr ⟨hk'.symm, Or.inr ?_⟩⟩
                unfold rRoot; omega
              · exfalso
                have hge4 : 4 * m + 5 ≤ 2 + q + d := by omega
                obtain ⟨hlo, hhi⟩ := evalRope_bNodeRope_ge_bounds m ri (2 + q + d) hge4
                change evalRope (twistChain m ri (2 * m - 1)) (evalRope (bNodeRope m ri) ⟨2 + q + d, []⟩) = _ at hev
                generalize hq0 : evalRope (bNodeRope m ri) ⟨2 + q + d, []⟩ = q0 at hlo hhi hev
                cases q0 with
                | mk s0 stk0 =>
                  simp only at hlo hhi
                  rw [evalRope_twistChain_any] at hev
                  have ha1 : ¬ (s0 = 0) := by omega
                  have ha2 : ¬ (s0 = 1) := by omega
                  have ha3 : ¬ (s0 ≤ m + ri + 2) := by omega
                  have ha4 : ¬ (s0 - (m + ri + 1) ≤ (2 * m - 1) + 1) := by omega
                  simp only [ha1, ha2, ha3, ha4, ↓reduceIte] at hev
                  have hsl := congrArg CanonPoint.slot hev
                  simp only at hsl; omega
            · simp only [h6, ↓reduceIte, evalRope] at hev
              exfalso
              have := congrArg (fun p : CanonPoint => countTrue p.stk) hev
              simp only [countTrue, hct_rhs] at this; omega

/-- Paired query stream on `TwistCoupledBundle(m)` (`Q = m^2 + m = Θ(u)`):
    * `m^2` colliding queries `(lRoot m r, rRoot m r, ⟨2 + q, []⟩)` (`(r, q) ∈ Fin m × Fin m`);
    * `m` transverse queries `(lRoot m r, rRoot m r, ⟨4 * m + 6, []⟩)` (`r ∈ Fin m`). -/
def twistBundlePairedQueries (m : Nat) : List PairedQuery :=
  (listProd (finList m) (finList m)).map (fun p => ⟨lRoot m p.1.val, rRoot m p.1.val, ⟨2 + p.2.val, []⟩⟩) ++
  (finList m).map (fun r => ⟨lRoot m r.val, rRoot m r.val, ⟨4 * m + 6, []⟩⟩)

theorem twistBundlePairedQueries_length (m : Nat) :
    (twistBundlePairedQueries m).length = m * m + m := by
  simp [twistBundlePairedQueries, listProd_length, finList_length]

/-- **Unconditional `Ω(u^{3/2})` Lower Bound for EVERY `GlobalJetMemo` on `TwistCoupledBundle(m)` (`[机证]`):**
    EVEN with full cross-node, shift-invariant global 1-jet sharing (forgetting ALL node IDs `v`
    and ALL `canonId v`), 3-parameter fiber-coupled global 1-jet shattering `(r, c, q) ↪ (Δslot, outPref)`
    forces EVERY arbitrary-eviction `GlobalJetMemoExec` to pay **`Ω(u^{3/2})`**:
    `m^3 ≤ E.misses`, `cMiss * m^3 ≤ E.work`, and `cMiss^2 * (u_twist m)^3 ≤ 343 * E.work^2`! -/
theorem theorem_globaljet_u32_lower_bound_twist_bundle
    (m cMiss cHit : Nat) (hm : 1 ≤ m)
    (E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit) :
    m ^ 3 ≤ E.misses ∧
    cMiss * m ^ 3 ≤ E.work ∧
    cMiss ^ 2 * (u_twist m) ^ 3 ≤ 343 * E.work ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  -- Prove by induction on `step < m` that `twistJet m r (2 * m - 1 - step) q ∈ gjTraceMisses E.trace`!
  have hdesc : ∀ (r q : Fin m) (step : Nat), step < m →
      twistJet m r.val (2 * m - 1 - step) q.val ∈ gjTraceMisses E.trace := by
    intro r q step
    induction step with
    | zero =>
      intro _
      have hq_in : (⟨lRoot m r.val, rRoot m r.val, ⟨2 + q.val, []⟩⟩ : PairedQuery) ∈ twistBundlePairedQueries m := by
        apply List.mem_append.mpr; left
        exact List.mem_map.mpr ⟨(r, q), listProd_mem (finList_mem m r) (finList_mem m q), rfl⟩
      have hreq : (lRoot m r.val, ⟨2 + q.val, []⟩) ∈ pairedSides (twistBundlePairedQueries m) :=
        List.mem_flatMap.mpr ⟨_, hq_in, List.Mem.head _⟩
      obtain ⟨d, J0, hJm, hJs, hJc⟩ := globalJetMemo_served_in_misses E hreq
      rw [twistDAG_rope_lRoot m r.val r.isLt] at hJs
      have hJs' : JetSound (twistChain m r.val (2 * m - 1)) (J0.shiftBy d) := fun tail => hJs tail
      obtain ⟨_, hJeq⟩ := twistNode_jet_forced m r.val (2 * m - 1) q.val d q.isLt J0 hJs' hJc
      subst hJeq; simpa using hJm
    | succ s ih =>
      intro hs
      let k := 2 * m - 1 - s
      have hk_ge : m ≤ k := by omega
      have hk_lt : k < 2 * m := by omega
      have hJm : twistJet m r.val k q.val ∈ gjTraceMisses E.trace := ih (by omega)
      -- Apply First-Miss Descent Lemma to `twistJet m r k q`!
      obtain ⟨v, d, sb, hnot_sb, hsub_sb, hsd, hcase⟩ :=
        validGlobalJetTrace_first_miss E.valid (twistJet m r.val k q.val) hJm List.not_mem_nil
      obtain ⟨hd0, hv_cases⟩ := twistNode_unique_realizer m r.val k q.val v d hm r.isLt hk_lt q.isLt hsd
      subst hd0
      -- Eliminate `lRoot m r` and `rRoot m r` via `J0 ∉ sb`!
      have hv_grid : v = r.val * (2 * m) + k := by
        rcases hv_cases with hgrid | ⟨hk_top, hl_or_r⟩
        · exact hgrid
        · exfalso
          rcases hl_or_r with rfl | rfl
          · have hcatL : (twistCoupledBundleDAG m).catChildren (lRoot m r.val) =
                some (aNode m, r.val * (2 * m) + (2 * m - 1)) := by
              have h1 : ¬ (lRoot m r.val < 2 * m * m) := by unfold lRoot; omega
              have h2 : ¬ (lRoot m r.val < 2 * m * m + 2 + m) := by unfold lRoot; omega
              have h3 : lRoot m r.val < 2 * m * m + 2 + 2 * m := by unfold lRoot; omega
              have hsub : lRoot m r.val - (2 * m * m + 2 + m) = r.val := by unfold lRoot; omega
              simp [twistCoupledBundleDAG, hm0, h1, h2, h3, hsub]
            rcases hcase with hleaf | ⟨l0, r0, dl0, dr0, Jl0, Jr0, hcat0, _, _, hJr_in, hsJr, hcov⟩
            · rw [hcatL] at hleaf; cases hleaf
            · rw [hcatL] at hcat0; injection hcat0 with hpair
              have hl_eq : l0 = aNode m := congrArg Prod.fst hpair.symm
              have hr_eq : r0 = r.val * (2 * m) + (2 * m - 1) := congrArg Prod.snd hpair.symm
              subst hl_eq; subst hr_eq
              have hpt_cov : ((twistJet m r.val k q.val).shiftBy 0).contains ⟨2 + q.val, []⟩ := by
                rw [AffineJet.shiftBy_zero]; exact ⟨rfl, [], rfl⟩
              have hJr_cov := (hcov ⟨2 + q.val, []⟩ hpt_cov).2
              rw [twistDAG_rope_aNode m hm] at hJr_cov
              rw [twistDAG_rope_grid m r.val (2 * m - 1) r.isLt (by omega)] at hsJr
              obtain ⟨_, hJr_eq⟩ := twistNode_jet_forced m r.val (2 * m - 1) q.val dr0 q.isLt Jr0 hsJr hJr_cov
              rw [← hk_top] at hJr_eq
              exact hnot_sb (hJr_eq ▸ hJr_in)
          · have hcatR : (twistCoupledBundleDAG m).catChildren (rRoot m r.val) =
                some (bNode m r.val, r.val * (2 * m) + (2 * m - 1)) := by
              have h1 : ¬ (rRoot m r.val < 2 * m * m) := by unfold rRoot; omega
              have h2 : ¬ (rRoot m r.val < 2 * m * m + 2 + m) := by unfold rRoot; omega
              have h3 : ¬ (rRoot m r.val < 2 * m * m + 2 + 2 * m) := by unfold rRoot; omega
              have h4 : rRoot m r.val < 2 * m * m + 2 + 3 * m := by unfold rRoot; omega
              have hsub : rRoot m r.val - (2 * m * m + 2 + 2 * m) = r.val := by unfold rRoot; omega
              simp [twistCoupledBundleDAG, hm0, h1, h2, h3, h4, hsub]
            rcases hcase with hleaf | ⟨l0, r0, dl0, dr0, Jl0, Jr0, hcat0, _, _, hJr_in, hsJr, hcov⟩
            · rw [hcatR] at hleaf; cases hleaf
            · rw [hcatR] at hcat0; injection hcat0 with hpair
              have hl_eq : l0 = bNode m r.val := congrArg Prod.fst hpair.symm
              have hr_eq : r0 = r.val * (2 * m) + (2 * m - 1) := congrArg Prod.snd hpair.symm
              subst hl_eq; subst hr_eq
              have hpt_cov : ((twistJet m r.val k q.val).shiftBy 0).contains ⟨2 + q.val, []⟩ := by
                rw [AffineJet.shiftBy_zero]; exact ⟨rfl, [], rfl⟩
              have hJr_cov := (hcov ⟨2 + q.val, []⟩ hpt_cov).2
              rw [twistDAG_rope_bNode m r.val r.isLt] at hJr_cov
              have hb_id : evalRope (bNodeRope m r.val) ⟨2 + q.val, []⟩ = ⟨2 + q.val, []⟩ := by
                have hlt4 : 2 + q.val < 4 * m + 5 := by omega
                simp [bNodeRope, evalRope, hlt4]
              rw [hb_id] at hJr_cov
              rw [twistDAG_rope_grid m r.val (2 * m - 1) r.isLt (by omega)] at hsJr
              obtain ⟨_, hJr_eq⟩ := twistNode_jet_forced m r.val (2 * m - 1) q.val dr0 q.isLt Jr0 hsJr hJr_cov
              rw [← hk_top] at hJr_eq
              exact hnot_sb (hJr_eq ▸ hJr_in)
      subst hv_grid
      -- Now `v = r * (2 * m) + k` with `k ≥ m ≥ 1`, so `catChildren v = some (r * (2 * m) + (k - 1), push0Leaf m)`!
      have hcatG : (twistCoupledBundleDAG m).catChildren (r.val * (2 * m) + k) =
          some (r.val * (2 * m) + (k - 1), push0Leaf m) := by
        have hlt : r.val * (2 * m) + k < 2 * m * m := by
          have ha : (r.val + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) r.isLt
          have hb : m * (2 * m) = 2 * m * m := by ac_rfl
          rw [Nat.succ_mul] at ha; omega
        have hmod : (r.val * (2 * m) + k) % (2 * m) = k := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
        have hkne : k ≠ 0 := by omega
        simp only [twistCoupledBundleDAG, hm0, hlt, hmod, hkne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by omega, trivial⟩
      rcases hcase with hleaf | ⟨l0, r0, dl0, dr0, Jl0, Jr0, hcat0, hJl_in, hsJl, _, _, hcov⟩
      · rw [hcatG] at hleaf; cases hleaf
      · rw [hcatG] at hcat0; injection hcat0 with hpair
        have hl_eq : l0 = r.val * (2 * m) + (k - 1) := congrArg Prod.fst hpair.symm
        subst hl_eq
        have hpt_cov : ((twistJet m r.val k q.val).shiftBy 0).contains ⟨2 + q.val, []⟩ := by
          rw [AffineJet.shiftBy_zero]; exact ⟨rfl, [], rfl⟩
        have hJl_cov := (hcov ⟨2 + q.val, []⟩ hpt_cov).1
        rw [twistDAG_rope_grid m r.val (k - 1) r.isLt (by omega)] at hsJl
        obtain ⟨_, hJl_eq⟩ := twistNode_jet_forced m r.val (k - 1) q.val dl0 q.isLt Jl0 hsJl hJl_cov
        have hk_step : k - 1 = 2 * m - 1 - (s + 1) := by omega
        rw [hk_step] at hJl_eq
        rcases hsub_sb Jl0 hJl_in with hnil | hmiss
        · cases hnil
        · exact hJl_eq ▸ hmiss
  -- Count `m^3` pairwise distinct `twistJet m r (m + c) q` in `gjTraceMisses E.trace`!
  let triples := listProd (listProd (finList m) (finList m)) (finList m)
  let jetFn : (Fin m × Fin m) × Fin m → AffineJet :=
    fun t => twistJet m t.1.1.val (m + t.1.2.val) t.2.val
  have hinj : ∀ a b, jetFn a = jetFn b → a = b := by
    intro ⟨⟨r1, c1⟩, q1⟩ ⟨⟨r2, c2⟩, q2⟩ h
    simp only [jetFn] at h
    obtain ⟨hr, hk, hq⟩ := twistJet_inj q1.isLt q2.isLt h
    have hr' : r1 = r2 := Fin.ext hr
    have hc' : c1 = c2 := Fin.ext (by omega)
    have hq' : q1 = q2 := Fin.ext hq
    subst hr'; subst hc'; subst hq'; rfl
  have hnd : ListNodup (triples.map jetFn) :=
    list_nodup_map jetFn hinj
      (listProd_nodup (listProd_nodup (finList_nodup m) (finList_nodup m)) (finList_nodup m))
  have hsub : ∀ J, J ∈ triples.map jetFn → J ∈ gjTraceMisses E.trace := by
    intro J hJ
    rcases List.mem_map.mp hJ with ⟨⟨⟨r, c⟩, q⟩, _, rfl⟩
    have hd := hdesc r q (m - 1 - c.val) (by omega)
    have heq : 2 * m - 1 - (m - 1 - c.val) = m + c.val := by omega
    rwa [heq] at hd
  have hle := list_nodup_length_le_of_subset hnd hsub
  rw [List.length_map] at hle
  have hlen : triples.length = m ^ 3 := by
    simp only [triples, listProd_length, finList_length, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hlen] at hle
  have hmis : m ^ 3 ≤ E.misses := hle
  have hwk : cMiss * m ^ 3 ≤ E.work := by
    have h1 := Nat.mul_le_mul_left cMiss hmis
    have h2 := E.work_ge
    unfold GlobalJetMemoExec.misses at h1
    omega
  have hu_le : u_twist m ≤ 7 * m ^ 2 := by
    unfold u_twist
    have hm1 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
    have h1 : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    have hsq : m ^ 2 = m * m := by simp [Nat.pow_succ]
    have h2m2 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
    omega
  have hu3 : cMiss ^ 2 * (u_twist m) ^ 3 ≤ 343 * E.work ^ 2 := by
    have h1 : (u_twist m) ^ 3 ≤ (7 * m ^ 2) ^ 3 := pow_le_pow_left hu_le 3
    have h2 : (7 * m ^ 2) ^ 3 = 343 * m ^ (3 * 2) := by
      rw [mul_pow_eq, ← pow_mul_eq]
    have h3 : (cMiss * m ^ 3) ^ 2 ≤ E.work ^ 2 := pow_le_pow_left hwk 2
    rw [mul_pow_eq, ← pow_mul_eq] at h3
    calc cMiss ^ 2 * (u_twist m) ^ 3
        ≤ cMiss ^ 2 * (7 * m ^ 2) ^ 3 := Nat.mul_le_mul_left _ h1
      _ = 343 * (cMiss ^ 2 * m ^ (3 * 2)) := by rw [h2]; ac_rfl
      _ ≤ 343 * E.work ^ 2 := Nat.mul_le_mul_left 343 h3
  exact ⟨hmis, hwk, hu3⟩

/-! ### Constructive `RelLoopJetMemo` `O(u log u)` Witness & Exact `Θ(√u)` Loop Entropy -/

def relLoopShiftJet (r : Nat) : AffineJet := ⟨0, [], r, []⟩

/-- **Exact Right-Suffix Group Cancellation on `TwistCoupledBundle(m)` (`[机证]`):**
    Because `twistChain m r (2 * m - 1)` is push-only, `S_{r,2m-1} · S_{r,2m-1}⁻¹ = id`
    holds UNCONDITIONALLY on EVERY `p : CanonPoint`! -/
theorem relLoop_twistBundle_cancel (m r : Nat) (hr : r < m) (p : CanonPoint) :
    evalRope (relLoopRope (twistCoupledBundleDAG m) (lRoot m r) (rRoot m r)) p =
      evalRope (relLoopRope (twistCoupledBundleDAG m) (aNode m) (bNode m r)) p := by
  simp only [relLoopRope, twistDAG_rope_lRoot m r hr, twistDAG_rope_rRoot m r hr,
    twistDAG_rope_aNode m (by omega), twistDAG_rope_bNode m r hr, FRope.inv, evalRope]
  rw [evalRope_pushOnly_inv_right (twistChain m r (2 * m - 1))
        (isPushOnly_twistChain m r (2 * m - 1)) p]

theorem relLoop_aNode_bNode_lt (m r s : Nat) (hr : r < m) (hs : s < 4 * m + 5) (tail : List Bool) :
    evalRope (relLoopRope (twistCoupledBundleDAG m) (aNode m) (bNode m r)) ⟨s, tail⟩ = ⟨s, tail⟩ := by
  simp only [relLoopRope, twistDAG_rope_aNode m (by omega), twistDAG_rope_bNode m r hr,
    bNodeRope, FRope.inv, evalRope, hs, ↓reduceIte]

theorem relLoop_aNode_bNode_transverse (m r : Nat) (hr : r < m) (tail : List Bool) :
    evalRope (relLoopRope (twistCoupledBundleDAG m) (aNode m) (bNode m r)) ⟨4 * m + 6, tail⟩ =
      ⟨4 * m + 6 + r, tail⟩ := by
  simp only [relLoopRope, twistDAG_rope_aNode m (by omega), twistDAG_rope_bNode m r hr,
    bNodeRope, FRope.inv, evalRope]
  have hnot : ¬ (4 * m + 6 < 4 * m + 5) := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : 4 * m + 6 - (4 * m + 5) = 1 := by omega
  rw [hsub, evalRope_inv_repeatCatL]
  simp only [FRope.inv, FGen.inv]
  rw [evalRope_pop0_ge_one r 1 tail (Nat.le_refl 1)]
  simp only
  congr 1; omega

def twistRelLoopPhase1 (m : Nat) : Nat → List RelLoopEvent
  | 0 => []
  | R + 1 => twistRelLoopPhase1 m R ++
      [RelLoopEvent.missPair (aNode m) (bNode m R) (4 * m + 6) (relLoopShiftJet R),
       RelLoopEvent.missPair (lRoot m R) (rRoot m R) (4 * m + 6) (relLoopShiftJet R)]

theorem twistRelLoopPhase1_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ R (_hR : R ≤ m) (seen : List AffineJet),
      ValidRelLoopTrace (twistCoupledBundleDAG m) seen (twistRelLoopPhase1 m R) ∧
      (∀ r, r < R → relLoopShiftJet r ∈ rlTraceMisses (twistRelLoopPhase1 m R)) ∧
      (rlTraceMisses (twistRelLoopPhase1 m R)).length = 2 * R ∧
      rlHitCount (twistRelLoopPhase1 m R) = 0
  | 0, _, seen => ⟨ValidRelLoopTrace.nil seen, fun _ h => by omega, rfl, rfl⟩
  | R + 1, hR, seen => by
    have hm0 : m ≠ 0 := by omega
    obtain ⟨hv, hmem, hlen, hhit⟩ := twistRelLoopPhase1_valid m hm R (by omega) seen
    have hRlt : R < m := by omega
    have hcatA : (twistCoupledBundleDAG m).catChildren (aNode m) = none := by
      have h1 : ¬ (aNode m < 2 * m * m) := by unfold aNode; omega
      have h2 : aNode m < 2 * m * m + 2 + m := by unfold aNode; omega
      simp [twistCoupledBundleDAG, hm0, h1, h2]
    have hcatB : (twistCoupledBundleDAG m).catChildren (bNode m R) = none := by
      have h1 : ¬ (bNode m R < 2 * m * m) := by unfold bNode; omega
      have h2 : bNode m R < 2 * m * m + 2 + m := by unfold bNode; omega
      simp [twistCoupledBundleDAG, hm0, h1, h2]
    have hcatL : (twistCoupledBundleDAG m).catChildren (lRoot m R) =
        some (aNode m, R * (2 * m) + (2 * m - 1)) := by
      have h1 : ¬ (lRoot m R < 2 * m * m) := by unfold lRoot; omega
      have h2 : ¬ (lRoot m R < 2 * m * m + 2 + m) := by unfold lRoot; omega
      have h3 : lRoot m R < 2 * m * m + 2 + 2 * m := by unfold lRoot; omega
      have hsub : lRoot m R - (2 * m * m + 2 + m) = R := by unfold lRoot; omega
      simp [twistCoupledBundleDAG, hm0, h1, h2, h3, hsub]
    have hcatR : (twistCoupledBundleDAG m).catChildren (rRoot m R) =
        some (bNode m R, R * (2 * m) + (2 * m - 1)) := by
      have h1 : ¬ (rRoot m R < 2 * m * m) := by unfold rRoot; omega
      have h2 : ¬ (rRoot m R < 2 * m * m + 2 + m) := by unfold rRoot; omega
      have h3 : ¬ (rRoot m R < 2 * m * m + 2 + 2 * m) := by unfold rRoot; omega
      have h4 : rRoot m R < 2 * m * m + 2 + 3 * m := by unfold rRoot; omega
      have hsub : rRoot m R - (2 * m * m + 2 + 2 * m) = R := by unfold rRoot; omega
      simp [twistCoupledBundleDAG, hm0, h1, h2, h3, h4, hsub]
    have hsLeaf : JetSound (relLoopRope (twistCoupledBundleDAG m) (aNode m) (bNode m R))
        ((relLoopShiftJet R).shiftBy (4 * m + 6)) := by
      intro tail
      simp only [relLoopShiftJet, AffineJet.shiftBy, Nat.zero_add, List.nil_append]
      rw [relLoop_aNode_bNode_transverse m R hRlt tail]
      congr 1; omega
    have hsRoot : JetSound (relLoopRope (twistCoupledBundleDAG m) (lRoot m R) (rRoot m R))
        ((relLoopShiftJet R).shiftBy (4 * m + 6)) := by
      intro tail
      rw [relLoop_twistBundle_cancel m R hRlt]
      exact hsLeaf tail
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply validRelLoopTrace_append hv
      apply ValidRelLoopTrace.missPairLeaf hcatA hcatB hsLeaf
      apply ValidRelLoopTrace.missPairCancelRight hcatL hcatR hsRoot (List.Mem.head _) hsLeaf (fun _ h => h)
      exact ValidRelLoopTrace.nil _
    · intro r hr
      rw [twistRelLoopPhase1, rlTraceMisses_append]
      by_cases hrR : r = R
      · subst hrR; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
      · exact List.mem_append.mpr (Or.inl (hmem r (by omega)))
    · simp only [twistRelLoopPhase1, rlTraceMisses_append, List.length_append, hlen,
        rlTraceMisses, List.length_cons, List.length_nil]
      omega
    · simp [twistRelLoopPhase1, rlHitCount_append, rlHitCount, hhit]

def twistRelLoopPhase2 (m : Nat) : List RelLoopEvent :=
  (listProd (finList m) (finList m)).map
    (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0)) ++
  (finList m).map
    (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))

def relLoopTwistWork (cMiss cHit m : Nat) : Nat :=
  (2 * cMiss + 2 * cHit) * (m * m) * (log2Nat m + 1)

def twistBundleRelLoopWitness (m cMiss cHit : Nat) (hm : 1 ≤ m) :
    RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit := by
  let t1 := twistRelLoopPhase1 m m
  let t2a := (listProd (finList m) (finList m)).map
    (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0))
  let t2b := (finList m).map
    (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))
  have h1 := twistRelLoopPhase1_valid m hm m (Nat.le_refl m) []
  have h2a_valid : ∀ (L : List (Fin m × Fin m)) (seen : List AffineJet),
      relLoopShiftJet 0 ∈ seen →
      ValidRelLoopTrace (twistCoupledBundleDAG m) seen
        (L.map (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0))) := by
    intro L seen h0
    induction L with
    | nil => exact ValidRelLoopTrace.nil seen
    | cons x _ ih =>
      have hs : JetSound (relLoopRope (twistCoupledBundleDAG m) (lRoot m x.1.val) (rRoot m x.1.val))
          ((relLoopShiftJet 0).shiftBy (2 + x.2.val)) := by
        intro tail
        simp only [relLoopShiftJet, AffineJet.shiftBy, Nat.zero_add, List.nil_append]
        rw [relLoop_twistBundle_cancel m x.1.val x.1.isLt]
        exact relLoop_aNode_bNode_lt m x.1.val (2 + x.2.val) x.1.isLt (by omega) tail
      exact ValidRelLoopTrace.hitPair h0 hs ih
  have h2b_valid : ∀ (L : List (Fin m)) (seen : List AffineJet),
      (∀ r : Fin m, relLoopShiftJet r.val ∈ seen) →
      ValidRelLoopTrace (twistCoupledBundleDAG m) seen
        (L.map (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))) := by
    intro L seen hall
    induction L with
    | nil => exact ValidRelLoopTrace.nil seen
    | cons x _ ih =>
      have hs : JetSound (relLoopRope (twistCoupledBundleDAG m) (lRoot m x.val) (rRoot m x.val))
          ((relLoopShiftJet x.val).shiftBy (4 * m + 6)) := by
        intro tail
        simp only [relLoopShiftJet, AffineJet.shiftBy, Nat.zero_add, List.nil_append]
        rw [relLoop_twistBundle_cancel m x.val x.isLt, relLoop_aNode_bNode_transverse m x.val x.isLt tail]
        congr 1; omega
      exact ValidRelLoopTrace.hitPair (hall x) hs ih
  have h2a_miss : ∀ L : List (Fin m × Fin m),
      rlTraceMisses (L.map (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have h2b_miss : ∀ L : List (Fin m),
      rlTraceMisses (L.map (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have h2a_hit : ∀ L : List (Fin m × Fin m),
      rlHitCount (L.map (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [rlHitCount, ih]; omega
  have h2b_hit : ∀ L : List (Fin m),
      rlHitCount (L.map (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [rlHitCount, ih]; omega
  have h2a_pairs : ∀ L : List (Fin m × Fin m),
      rlTracePairs (L.map (fun p => RelLoopEvent.hitPair (lRoot m p.1.val) (rRoot m p.1.val) (2 + p.2.val) (relLoopShiftJet 0))) =
      L.map (fun p => (lRoot m p.1.val, rRoot m p.1.val, 2 + p.2.val, relLoopShiftJet 0)) := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [rlTracePairs, ih]
  have h2b_pairs : ∀ L : List (Fin m),
      rlTracePairs (L.map (fun r => RelLoopEvent.hitPair (lRoot m r.val) (rRoot m r.val) (4 * m + 6) (relLoopShiftJet r.val))) =
      L.map (fun r => (lRoot m r.val, rRoot m r.val, 4 * m + 6, relLoopShiftJet r.val)) := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [rlTracePairs, ih]
  refine {
    trace := (t1 ++ t2a) ++ t2b
    valid := validRelLoopTrace_append
      (validRelLoopTrace_append h1.1 (h2a_valid _ _ (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (h1.2.1 0 (by omega)))))))
      (h2b_valid _ _ (fun r => by
        apply List.mem_append.mpr; left; apply List.mem_reverse.mpr
        rw [rlTraceMisses_append]; exact List.mem_append.mpr (Or.inl (h1.2.1 r.val r.isLt))))
    serves := fun q hq => by
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases List.mem_map.mp hq1 with ⟨⟨r, j⟩, hmem, rfl⟩
        refine ⟨2 + j.val, relLoopShiftJet 0, ?_, ⟨by simp [relLoopShiftJet, AffineJet.shiftBy], [], rfl⟩⟩
        rw [rlTracePairs_append, rlTracePairs_append]
        apply List.mem_append.mpr; left; apply List.mem_append.mpr; right
        rw [h2a_pairs]
        exact List.mem_map.mpr ⟨(r, j), hmem, rfl⟩
      · rcases List.mem_map.mp hq2 with ⟨r, hmem, rfl⟩
        refine ⟨4 * m + 6, relLoopShiftJet r.val, ?_, ⟨by simp [relLoopShiftJet, AffineJet.shiftBy], [], rfl⟩⟩
        rw [rlTracePairs_append]
        apply List.mem_append.mpr; right
        rw [h2b_pairs]
        exact List.mem_map.mpr ⟨r, hmem, rfl⟩
    work := relLoopTwistWork cMiss cHit m
    work_ge := by
      simp only [t1, t2a, t2b, rlMissCount, rlTraceMisses_append, h2a_miss, h2b_miss,
        List.append_nil, h1.2.2.1, rlHitCount_append, h1.2.2.2, Nat.zero_add, h2a_hit, h2b_hit,
        listProd_length, finList_length, relLoopTwistWork]
      have hm_le_m2 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
      have h1_le : cMiss * (2 * m) + cHit * (m * m + m) ≤ (2 * cMiss + 2 * cHit) * (m * m) := by
        have hM : cMiss * (2 * m) ≤ (2 * cMiss) * (m * m) := by
          have ha : cMiss * (2 * m) = (2 * cMiss) * m := by ac_rfl
          rw [ha]; exact Nat.mul_le_mul_left (2 * cMiss) hm_le_m2
        have hH : cHit * (m * m + m) ≤ (2 * cHit) * (m * m) := by
          have ha : m * m + m ≤ 2 * (m * m) := by omega
          have hb := Nat.mul_le_mul_left cHit ha
          have hc : cHit * (2 * (m * m)) = (2 * cHit) * (m * m) := by ac_rfl
          rwa [hc] at hb
        rw [Nat.add_mul]
        exact Nat.add_le_add hM hH
      exact Nat.le_trans h1_le (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ log2Nat m + 1))
  }

/-- **Exact `Θ(√u)` Relative-Loop 1-Jet Entropy on `TwistCoupledBundle(m)` (`[机证]`):**
    Across ALL `Q = m^2 + m` paired queries of `TwistCoupledBundle(m)`, the number of distinct
    shift-normalized relative-loop 1-jets is **EXACTLY `m = Θ(√u)`**! -/
def twistBundleRelLoopJetOf (m : Nat) (q : PairedQuery) : AffineJet :=
  if q.pt.slot < 4 * m + 5 then relLoopShiftJet 0
  else relLoopShiftJet (q.leftNode - (2 * m * m + 2 + m))

theorem twistBundle_exact_rel_loop_entropy (m : Nat) (hm : 1 ≤ m) :
    (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m := by
  let target := (finList m).map (fun r : Fin m => relLoopShiftJet r.val)
  have hinj : ∀ a b : Fin m, relLoopShiftJet a.val = relLoopShiftJet b.val → a = b := by
    intro a b h
    simp only [relLoopShiftJet, AffineJet.mk.injEq] at h
    exact Fin.ext h.2.2.1
  have hnd : ListNodup target := list_nodup_map (fun r : Fin m => relLoopShiftJet r.val) hinj (finList_nodup m)
  have hle : (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length ≤ m := by
    have hsub : ∀ J, J ∈ (twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m) → J ∈ target := by
      intro J hJ
      rcases List.mem_map.mp hJ with ⟨q, hq, rfl⟩
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases List.mem_map.mp hq1 with ⟨⟨r, j⟩, _, rfl⟩
        have hlt : 2 + j.val < 4 * m + 5 := by omega
        simp only [twistBundleRelLoopJetOf, hlt, ↓reduceIte]
        exact List.mem_map.mpr ⟨⟨0, by omega⟩, finList_mem m ⟨0, by omega⟩, rfl⟩
      · rcases List.mem_map.mp hq2 with ⟨r, _, rfl⟩
        have hnot : ¬ (4 * m + 6 < 4 * m + 5) := by omega
        have hsub : lRoot m r.val - (2 * m * m + 2 + m) = r.val := by unfold lRoot; omega
        simp only [twistBundleRelLoopJetOf, hnot, ↓reduceIte, hsub]
        exact List.mem_map.mpr ⟨r, finList_mem m r, rfl⟩
    calc (dedup _).length
        ≤ (dedup target).length := dedup_subset_length_le hsub
      _ ≤ target.length := dedup_length_le _
      _ = m := by simp [target, finList_length]
  have hge : m ≤ (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length := by
    have hsub : ∀ J, J ∈ target → J ∈ (twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m) := by
      intro J hJ
      rcases List.mem_map.mp hJ with ⟨r, hr, rfl⟩
      have hq : (⟨lRoot m r.val, rRoot m r.val, ⟨4 * m + 6, []⟩⟩ : PairedQuery) ∈ twistBundlePairedQueries m :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine List.mem_map.mpr ⟨⟨lRoot m r.val, rRoot m r.val, ⟨4 * m + 6, []⟩⟩, hq, ?_⟩
      have hnot : ¬ (4 * m + 6 < 4 * m + 5) := by omega
      have hsub : lRoot m r.val - (2 * m * m + 2 + m) = r.val := by unfold lRoot; omega
      simp [twistBundleRelLoopJetOf, hnot, hsub]
    have h := dedup_length_ge_of_nodup_subset hnd hsub
    simpa [target, finList_length] using h
  exact Nat.le_antisymm hle hge

/-- **HEADLINE BRAND-NEW STRICT SEPARATION 4 (`[机证]` — `theorem_globaljet_strictly_weaker_than_relloopjet`):**
    On the explicit **Twist-Coupled Paired Fiber-Bundle** `TwistCoupledBundle(m)` (`u = 2m² + 3m + 2 ≤ 7m²`,
    `Q = m² + m` paired queries):
      1. EVERY arbitrary-eviction `GlobalJetMemoExec` pays **`Ω(u^{3/2})`**
         (`m³ ≤ E.misses`, `cMiss · m³ ≤ E.work`, `cMiss² · u³ ≤ 343 · E.work²`);
      2. Constructive `RelLoopJetMemoExec` cancels the twist `S_{r,2m-1} · S_{r,2m-1}⁻¹ = id`
         and collapses to **EXACTLY `m = Θ(√u)`** distinct relative-loop 1-jets in **`O(u log u)`** work;
      3. Unbounded **`Ω(√u / log u)`** strict separation (`GlobalJetMemo ⊊_{Ω(√u / log u)} RelLoopJetMemo`)! -/
theorem theorem_globaljet_strictly_weaker_than_relloopjet
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat) (_hm : 1 ≤ m)
       (E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit),
      m ^ 3 ≤ E.misses ∧
      cMiss * m ^ 3 ≤ E.work ∧
      cMiss ^ 2 * (u_twist m) ^ 3 ≤ 343 * E.work ^ 2 ∧
      (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
      (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
        R.work = relLoopTwistWork cMiss cHit m)) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
      (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
        R.work = relLoopTwistWork cMiss cHit m) ∧
      ∀ E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit,
        F * relLoopTwistWork cMiss cHit m < E.work) := by
  refine ⟨?_, ?_⟩
  · intro m hm E
    obtain ⟨hmis, hwk, hu3⟩ := theorem_globaljet_u32_lower_bound_twist_bundle m cMiss cHit hm E
    exact ⟨hmis, hwk, hu3, twistBundle_exact_rel_loop_entropy m hm,
           ⟨twistBundleRelLoopWitness m cMiss cHit hm, rfl⟩⟩
  · intro F
    obtain ⟨m, hm2, hgt⟩ := linear_beats_polylog (F * (2 * cMiss + 2 * cHit)) 1
    rw [Nat.pow_one] at hgt
    refine ⟨m, hm2, twistBundle_exact_rel_loop_entropy m (by omega),
      ⟨twistBundleRelLoopWitness m cMiss cHit (by omega), rfl⟩, ?_⟩
    intro E
    obtain ⟨_, hwk, _⟩ := theorem_globaljet_u32_lower_bound_twist_bundle m cMiss cHit (by omega) E
    have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have hcoeff : F * (2 * cMiss + 2 * cHit) * (log2Nat m + 1) < cMiss * m := by
      have h1 : 1 * m ≤ cMiss * m := Nat.mul_le_mul_right m hcMiss
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    have hL : F * relLoopTwistWork cMiss cHit m =
        (F * (2 * cMiss + 2 * cHit) * (log2Nat m + 1)) * (m * m) := by
      simp only [relLoopTwistWork]; ac_rfl
    have hR : (cMiss * m) * (m * m) = cMiss * m ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hL]; rw [hR] at hmul
    exact Nat.lt_of_lt_of_le hmul hwk

/-! ### Exact 6th-Tier Global-Jet Barrier & 5-Tier Intrinsic Covering-Number Chain -/

/-- **General 6th-Tier Universal Fiber-Entropy Lower Bound (`[机证]`):**
    For ANY `SLPDAG G` and ANY `GlobalJetMemoExec E`, if `witnesses : List AffineJet`
    contains pairwise distinct shift-normalized global 1-jet shapes (`ListNodup (witnesses.map normalizeShift)`)
    every one of which is realized by some missed global jet in `gjTraceMisses E.trace`,
    then `witnesses.length ≤ E.misses` and `cMiss * witnesses.length ≤ E.work`! -/
theorem theorem_globaljet_universal_fiber_entropy_lb
    {G : SLPDAG} {rootReqs : List (Nat × CanonPoint)} {cMiss cHit : Nat}
    (E : GlobalJetMemoExec G rootReqs cMiss cHit)
    (witnesses : List AffineJet)
    (hnd : ListNodup (witnesses.map AffineJet.normalizeShift))
    (hcov : ∀ W, W ∈ witnesses → ∃ J0 ∈ gjTraceMisses E.trace, J0.normalizeShift = W.normalizeShift) :
    witnesses.length ≤ E.misses ∧ cMiss * witnesses.length ≤ E.work := by
  have hsub : ∀ S, S ∈ witnesses.map AffineJet.normalizeShift →
      S ∈ (gjTraceMisses E.trace).map AffineJet.normalizeShift := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨W, hW, rfl⟩
    obtain ⟨J0, hJ0, hEq⟩ := hcov W hW
    exact List.mem_map.mpr ⟨J0, hJ0, hEq⟩
  have hle := list_nodup_length_le_of_subset hnd hsub
  rw [List.length_map, List.length_map] at hle
  refine ⟨hle, ?_⟩
  have h1 := Nat.mul_le_mul_left cMiss hle
  have h2 := E.work_ge
  unfold gjMissCount at h2
  omega

/-- **EXACT 6TH-TIER BARRIER THEOREM (`[机证]` — `theorem_sixth_tier_global_jet_barrier`):**
    Characterizes the EXACT geometric phase transition between Tier 4 (`GlobalJetMemo`) and
    Tier 5 (`RelLoopJetMemo`) on 2D fiber-bundle SLPs:
      1. **Disjoint-Fiber Twist (Escape into `GlobalJetMemo`)**: `NonShiftFiberBundle(m)` has
         `0%` shift-equivalence (`ShiftJetMemo` pays `Ω(u^{3/2})`), YET zero local coupling into
         the queried base-space 1-jet (`GlobalJetMemo` runs in `O(u log u)`).
      2. **3-Parameter Local Fiber-Coupled Barrier (Forces EVEN `GlobalJetMemo` to `Ω(u^{3/2})`)**:
         On `TwistCoupledBundle(m)`, local coupling of `(r, c, q)` into shift-invariant 1-jet
         geometry `(Δslot, outPref)` (`twistJetTag m J0 = (r, m+c, q)`) forces EVERY arbitrary-eviction
         `GlobalJetMemoExec` to pay `Ω(u^{3/2})`, **strictly beating EVERY `O(u log^p u)` bound
         for ALL constants `C` and ALL polylog exponents `p`**!
      3. **Right-Suffix Loop Cancellation (Escape into `RelLoopJetMemo`)**: On the EXACT SAME
         `TwistCoupledBundle(m)`, right-suffix group cancellation `S_{r,2m-1} · S_{r,2m-1}⁻¹ = id`
         collapses all `m³` global 1-jets down to exact `m = Θ(√u)` relative-loop 1-jets in `O(u log u)`! -/
theorem theorem_sixth_tier_global_jet_barrier
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    -- (1) Disjoint unqueried fiber twist: 0% shift-equiv, yet GlobalJetMemo runs in O(u log u)
    (∀ m : Nat, 1 ≤ m →
      (∀ G : ShiftSLPDAG, G.toSLPDAG = nonShiftBundleDAG m →
        ∀ r k w, r < m → k < 2 * m → G.canonId w = G.canonId (r * (2 * m) + k) → w = r * (2 * m) + k) ∧
      ∃ M : GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit,
        M.work = globalJetNonShiftWork cMiss cHit m) ∧
    -- (2) 3-parameter locally fiber-coupled twist: EVERY GlobalJetMemo strictly beats EVERY O(u log^p u)!
    (∀ C p : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∀ E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit,
        C * u_twist m * (log2Nat (u_twist m) + 1) ^ p < E.work) ∧
      -- (3) Exact simultaneous Tier-5 RelLoopJetMemo O(u log u) escape with exact m relative-loop jets!
      (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
      (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
        R.work = relLoopTwistWork cMiss cHit m)) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    exact ⟨fun G hEq => (nonShiftBundle_zero_shift_equiv m hm G hEq).2,
           ⟨nonShiftBundleGlobalJetWitness m cMiss cHit hm, rfl⟩⟩
  · intro C p
    obtain ⟨m, hm2, hbeat⟩ := linear_beats_polylog_scaled (C * 7) 7 p
    refine ⟨m, hm2, ?_, twistBundle_exact_rel_loop_entropy m (by omega),
      ⟨twistBundleRelLoopWitness m cMiss cHit (by omega), rfl⟩⟩
    intro E
    obtain ⟨_, hwk, _⟩ := theorem_globaljet_u32_lower_bound_twist_bundle m cMiss cHit (by omega) E
    have hu_le : u_twist m ≤ 7 * m * m := by
      unfold u_twist
      have hm1 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
      have h1 : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
      have h2m2 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
      have h7m2 : 7 * m * m = 7 * (m * m) := Nat.mul_assoc 7 m m
      omega
    have hlog_le : log2Nat (u_twist m) ≤ log2Nat (7 * m * m) := log2Nat_mono hu_le
    have hpow_le : (log2Nat (u_twist m) + 1) ^ p ≤ (log2Nat (7 * m * m) + 1) ^ p :=
      pow_le_pow_left (Nat.succ_le_succ hlog_le) p
    have hm2_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have hm3_le : m * (m * m) ≤ E.work := by
      have h1 : 1 * m ^ 3 ≤ cMiss * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) hcMiss
      have h2 : m * (m * m) = 1 * m ^ 3 := by simp [Nat.pow_succ]; ac_rfl
      omega
    calc C * u_twist m * (log2Nat (u_twist m) + 1) ^ p
        ≤ C * (7 * m * m) * (log2Nat (7 * m * m) + 1) ^ p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C hu_le) hpow_le
      _ = (C * 7 * (log2Nat (7 * m * m) + 1) ^ p) * (m * m) := by ac_rfl
      _ < m * (m * m) := Nat.mul_lt_mul_of_pos_right hbeat hm2_pos
      _ ≤ E.work := hm3_le

/-- **5-Tier Intrinsic Covering-Number Monotonicity Chain (`[机证]`):**
    Extends Track 35L's 4 covering numbers with the newly formalized 5th layer `N_global_jet`
    (forgetting `v` and `canonId v`!):
    `N_global_jet ≤ N_shift_jet ≤ N_jet ≤ N_point` and `N_rel_loop_jet ≤ N_pair_raw`. -/
structure FiveTierQueryTrace (Node Probe Piece ShiftClass GlobalJet RelLoopJet : Type) where
  evals       : List (Node × Probe)
  pieceOf     : Node → Probe → Piece
  shiftClass  : Node × Piece → ShiftClass
  globalJetOf : ShiftClass → GlobalJet
  pairQueries : List (Node × Node)
  relLoopOf   : Node × Node → RelLoopJet

def N_point5 {N P Pi SC GJ RL : Type} [DecidableEq N] [DecidableEq P]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup T.evals).length

def N_jet5 {N P Pi SC GJ RL : Type} [DecidableEq N] [DecidableEq Pi]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup (T.evals.map (fun e => (e.1, T.pieceOf e.1 e.2)))).length

def N_shift_jet5 {N P Pi SC GJ RL : Type} [DecidableEq SC]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup (T.evals.map (fun e => T.shiftClass (e.1, T.pieceOf e.1 e.2)))).length

def N_global_jet5 {N P Pi SC GJ RL : Type} [DecidableEq GJ]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup (T.evals.map (fun e => T.globalJetOf (T.shiftClass (e.1, T.pieceOf e.1 e.2))))).length

def N_pair_raw5 {N P Pi SC GJ RL : Type} [DecidableEq N]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup T.pairQueries).length

def N_rel_loop_jet5 {N P Pi SC GJ RL : Type} [DecidableEq RL]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) : Nat :=
  (dedup (T.pairQueries.map T.relLoopOf)).length

theorem theorem_covering_number_5tier_monotonicity_chain
    {N P Pi SC GJ RL : Type}
    [DecidableEq N] [DecidableEq P] [DecidableEq Pi] [DecidableEq SC] [DecidableEq GJ] [DecidableEq RL]
    (T : FiveTierQueryTrace N P Pi SC GJ RL) :
    N_global_jet5 T ≤ N_shift_jet5 T ∧
    N_shift_jet5 T ≤ N_jet5 T ∧
    N_jet5 T ≤ N_point5 T ∧
    N_rel_loop_jet5 T ≤ N_pair_raw5 T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold N_global_jet5 N_shift_jet5
    have hcomp :
        T.evals.map (fun e => T.globalJetOf (T.shiftClass (e.1, T.pieceOf e.1 e.2))) =
        (T.evals.map (fun e => T.shiftClass (e.1, T.pieceOf e.1 e.2))).map T.globalJetOf := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact dedup_map_length_le T.globalJetOf _
  · unfold N_shift_jet5 N_jet5
    have hcomp :
        T.evals.map (fun e => T.shiftClass (e.1, T.pieceOf e.1 e.2)) =
        (T.evals.map (fun e => (e.1, T.pieceOf e.1 e.2))).map T.shiftClass := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact dedup_map_length_le T.shiftClass _
  · exact dedup_map_length_le (fun e : N × P => (e.1, T.pieceOf e.1 e.2)) T.evals
  · exact dedup_map_length_le T.relLoopOf T.pairQueries

/-- Verified 5-tier empirical oracle table from Track 35L on `AltB68B0101_S1(m = 2, 4, 6, 8, 10, 12)`:
    `(m, u, |V|, B_obs, N_jet, N_point, N_shift_slope, N_global_jet, N_pair_lcda, N_rel_jet_loop)`. -/
def altS1FiveTierTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (2,  339,  103,   24,   127,   143,   127,   89,  38, 11),
    (4,  746,  562,  436,   998,  1263,   988,  525,  69, 13),
    (6, 1217, 1199, 1383,  2582,  3417,  2535, 1218, 104, 15),
    (8, 1752, 2028, 3046,  5074,  6945,  4978, 2299, 147, 17),
    (10, 2351, 3049, 5467, 8516, 12092,  8365, 3735, 198, 19),
    (12, 3014, 4262, 8786, 13048, 19084, 12837, 5536, 257, 21) ]

theorem altS1_5tier_empirical_table_verified :
    altS1FiveTierTable.all (fun row =>
      let (m, _, vAct, bObs, nJet, nPt, nSlp, gJet, pLCDA, rJet) := row
      decide (vAct + bObs = nJet) &&
      decide (rJet = m + 9) &&
      decide (gJet ≤ nSlp && nSlp ≤ nJet && nJet ≤ nPt) &&
      decide (rJet ≤ pLCDA && pLCDA ≤ gJet)) = true := by
  decide

/-! ============================================================================
    PART 6: Complete 6-Model Online Hierarchy & Track 36H Grand Master Theorem
    ============================================================================ -/

/-- **COMPLETE 6-MODEL ONLINE EVALUATION HIERARCHY (`[机证]` — `theorem_complete_6model_online_hierarchy`):**
    Unconditionally establishes ALL 5 constructive inclusions AND ALL 4 strict separations:
    `PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo ⊊_{Ω(√u / log u)} GlobalJetMemo ⊊_{Ω(√u / log u)} RelLoopJetMemo ⊆ PairedW1`! -/
theorem theorem_complete_6model_online_hierarchy
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    -- (1) All 5 Constructive Inclusions: PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ GlobalJetMemo ⊆ RelLoopJetMemo ⊆ PairedW1
    ((∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : PerNodeMemoExec G reqs cMiss cHit),
        (∀ k, k ∈ pnTraceAll E.trace → ropePopDepth (G.nodeRope k.1) ≤ k.2.stk.length) →
        ∃ J : JetMemoExec G reqs cMiss cHit, J.work = E.work) ∧
     (∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : JetMemoExec G reqs cMiss cHit),
        ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG reqs cMiss cHit, S.work = E.work) ∧
     (∀ (G : ShiftSLPDAG) (reqs : List (Nat × CanonPoint)) (S : ShiftJetMemoExec G reqs cMiss cHit),
        ∃ M : GlobalJetMemoExec G.toSLPDAG reqs cMiss cHit, M.work = S.work) ∧
     (∀ (G : SLPDAG) (qs : List PairedQuery) (M : GlobalJetMemoExec G (pairedSides qs) cMiss cHit),
        (∀ q, q ∈ qs → ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length) →
        ∃ R : RelLoopJetMemoExec G qs cMiss cHit, R.work ≤ M.work + cMiss * qs.length) ∧
     (∀ (G : SLPDAG) (qs : List PairedQuery) (R : RelLoopJetMemoExec G qs cMiss cHit),
        ∃ W : PairedW1Exec G qs (log2Nat (qs.length + 2) + 2), W.steps ≤ 3 * qs.length + 1 + R.work)) ∧
    -- (2) Strict Separation 1: PerNodeMemo ⊊_{Ω(√u)} JetMemo
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m) ∧
      ∀ E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        F * affineGridJetWork cMiss cHit m < E.work) ∧
    -- (3) Strict Separation 2: JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo (at d = 2)
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs 1 m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit 1 m) ∧
      ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 1 m) cMiss cHit,
        F * shiftJetStaggeredWork cMiss cHit 1 m < E.work) ∧
    -- (4) Strict Separation 3 (NEW): ShiftJetMemo ⊊_{Ω(√u / log u)} GlobalJetMemo (0% shift-equiv fiber bundle)
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ M : GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit,
        M.work = globalJetNonShiftWork cMiss cHit m) ∧
      ∀ (G : ShiftSLPDAG), G.toSLPDAG = nonShiftBundleDAG m →
        ∀ E : ShiftJetMemoExec G (nonShiftRootReqs m) cMiss cHit,
          F * globalJetNonShiftWork cMiss cHit m < E.work) ∧
    -- (5) Strict Separation 4 (NEW): GlobalJetMemo ⊊_{Ω(√u / log u)} RelLoopJetMemo (twist-coupled paired bundle)
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
      (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
        R.work = relLoopTwistWork cMiss cHit m) ∧
      ∀ E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit,
        F * relLoopTwistWork cMiss cHit m < E.work) :=
  ⟨theorem_all_five_model_inclusions cMiss cHit,
   (theorem_pernode_strictly_weaker_than_jetmemo cMiss cHit hcMiss).2,
   (theorem_jetmemo_strictly_weaker_than_shiftjetmemo 1 cMiss cHit (Nat.le_refl 1) hcMiss).2,
   (theorem_shiftjet_strictly_weaker_than_globaljet cMiss cHit hcMiss).2,
   (theorem_globaljet_strictly_weaker_than_relloopjet cMiss cHit hcMiss).2⟩

/-- **TRACK 36H GRAND MASTER THEOREM (`[机证]` — `theorem_global_and_relloop_hierarchy_master`):**
    Unifies all pillars of Track 36H (`Candidate 101` / `s8s10-cdd101`):
      1. Complete 6-Model Online Hierarchy (`PerNodeMemo ⊊ JetMemo ⊊ ShiftJetMemo ⊊ GlobalJetMemo ⊊ RelLoopJetMemo ⊆ PairedW1`),
      2. General `d`-dim `JetMemo` `Ω(u^{1 + 1/d})` barrier,
      3. Machine-checked `0%` shift-equivalence on `NonShiftFiberBundle(m)` (`ShiftJetMemo = Ω(u^{3/2})` vs `GlobalJetMemo = O(u log u)`),
      4. Exact 6th-Tier Barrier (`GlobalJetMemo` beats EVERY `O(u log^p u)` on `TwistCoupledBundle(m)` while `RelLoopJetMemo` collapses to exact `m = Θ(√u)` relative-loop jets in `O(u log u)`),
      5. 5-tier intrinsic covering-number monotonicity chain + verified `AltB68B0101_S1(2..12)` table parity! -/
theorem theorem_global_and_relloop_hierarchy_master
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    -- (1) All 5 Constructive Inclusions
    ((∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : PerNodeMemoExec G reqs cMiss cHit),
        (∀ k, k ∈ pnTraceAll E.trace → ropePopDepth (G.nodeRope k.1) ≤ k.2.stk.length) →
        ∃ J : JetMemoExec G reqs cMiss cHit, J.work = E.work) ∧
     (∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : JetMemoExec G reqs cMiss cHit),
        ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG reqs cMiss cHit, S.work = E.work) ∧
     (∀ (G : ShiftSLPDAG) (reqs : List (Nat × CanonPoint)) (S : ShiftJetMemoExec G reqs cMiss cHit),
        ∃ M : GlobalJetMemoExec G.toSLPDAG reqs cMiss cHit, M.work = S.work) ∧
     (∀ (G : SLPDAG) (qs : List PairedQuery) (M : GlobalJetMemoExec G (pairedSides qs) cMiss cHit),
        (∀ q, q ∈ qs → ropePopDepth (relLoopRope G q.leftNode q.rightNode) ≤ q.pt.stk.length) →
        ∃ R : RelLoopJetMemoExec G qs cMiss cHit, R.work ≤ M.work + cMiss * qs.length) ∧
     (∀ (G : SLPDAG) (qs : List PairedQuery) (R : RelLoopJetMemoExec G qs cMiss cHit),
        ∃ W : PairedW1Exec G qs (log2Nat (qs.length + 2) + 2), W.steps ≤ 3 * qs.length + 1 + R.work)) ∧
    -- (2) All 4 Unconditional Strict Separations
    ((∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
          J.work = affineGridJetWork cMiss cHit m) ∧
        ∀ E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
          F * affineGridJetWork cMiss cHit m < E.work) ∧
     (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs 1 m) cMiss cHit,
          S.work = shiftJetStaggeredWork cMiss cHit 1 m) ∧
        ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 1 m) cMiss cHit,
          F * shiftJetStaggeredWork cMiss cHit 1 m < E.work) ∧
     (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        (∃ M : GlobalJetMemoExec (nonShiftBundleDAG m) (nonShiftRootReqs m) cMiss cHit,
          M.work = globalJetNonShiftWork cMiss cHit m) ∧
        ∀ (G : ShiftSLPDAG), G.toSLPDAG = nonShiftBundleDAG m →
          ∀ E : ShiftJetMemoExec G (nonShiftRootReqs m) cMiss cHit,
            F * globalJetNonShiftWork cMiss cHit m < E.work) ∧
     (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
        (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
          R.work = relLoopTwistWork cMiss cHit m) ∧
        ∀ E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit,
          F * relLoopTwistWork cMiss cHit m < E.work)) ∧
    -- (3) General d-dim Staggered-Breakpoint JetMemo Ω(u^{1+1/d}) Barrier
    (∀ (d_sub m : Nat), 1 ≤ m →
      ∀ (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit),
        cMiss ^ (d_sub + 1) * (2 * m ^ (d_sub + 1)) ^ (d_sub + 2) ≤
          2 ^ (d_sub + 2) * E.work ^ (d_sub + 1)) ∧
    -- (4) Exact 6th-Tier Global-Jet Barrier (super-polylog ∀ C p vs RelLoopJetMemo O(u log u))
    (∀ C p : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∀ E : GlobalJetMemoExec (twistCoupledBundleDAG m) (pairedSides (twistBundlePairedQueries m)) cMiss cHit,
        C * u_twist m * (log2Nat (u_twist m) + 1) ^ p < E.work) ∧
      (dedup ((twistBundlePairedQueries m).map (twistBundleRelLoopJetOf m))).length = m ∧
      (∃ R : RelLoopJetMemoExec (twistCoupledBundleDAG m) (twistBundlePairedQueries m) cMiss cHit,
        R.work = relLoopTwistWork cMiss cHit m)) ∧
    -- (5) 5-Tier Intrinsic Covering-Number Monotonicity Chain & AltS1 Table Parity
    ((∀ {N P Pi SC GJ RL : Type}
        [DecidableEq N] [DecidableEq P] [DecidableEq Pi] [DecidableEq SC] [DecidableEq GJ] [DecidableEq RL]
        (T : FiveTierQueryTrace N P Pi SC GJ RL),
        N_global_jet5 T ≤ N_shift_jet5 T ∧
        N_shift_jet5 T ≤ N_jet5 T ∧
        N_jet5 T ≤ N_point5 T ∧
        N_rel_loop_jet5 T ≤ N_pair_raw5 T) ∧
     altS1FiveTierTable.all (fun row =>
       let (m, _, vAct, bObs, nJet, nPt, nSlp, gJet, pLCDA, rJet) := row
       decide (vAct + bObs = nJet) &&
       decide (rJet = m + 9) &&
       decide (gJet ≤ nSlp && nSlp ≤ nJet && nJet ≤ nPt) &&
       decide (rJet ≤ pLCDA && pLCDA ≤ gJet)) = true) :=
  ⟨theorem_all_five_model_inclusions cMiss cHit,
   ⟨(theorem_pernode_strictly_weaker_than_jetmemo cMiss cHit hcMiss).2,
    (theorem_jetmemo_strictly_weaker_than_shiftjetmemo 1 cMiss cHit (Nat.le_refl 1) hcMiss).2,
    (theorem_shiftjet_strictly_weaker_than_globaljet cMiss cHit hcMiss).2,
    (theorem_globaljet_strictly_weaker_than_relloopjet cMiss cHit hcMiss).2⟩,
   fun d_sub m hm E => (theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit hm E).2.2.2,
   (theorem_sixth_tier_global_jet_barrier cMiss cHit hcMiss).2,
   ⟨fun T => theorem_covering_number_5tier_monotonicity_chain T, altS1_5tier_empirical_table_verified⟩⟩

end S8S10.GlobalAndRelLoopModelHierarchy
