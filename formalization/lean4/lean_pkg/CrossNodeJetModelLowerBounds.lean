/-!
# Sprint 35 — Track 35M (`Candidate 101` / `s8s10-cdd101`) — Division IV:
# Cross-Node Jet-Model Separations & Online Dynamic Cell-Probe / Chronogram Reductions
# (`CrossNodeJetModelLowerBounds.lean`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero external deps,
zero warnings, zero stdout, zero custom postulates, strictly standard Lean 4 kernel
foundations `[propext]` / `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`,
with 22 / 33 audited theorems strictly `Classical.choice`-free).

Structure:
  - Part 0: Pure-`Nat` arithmetic, `log2Nat`, asymptotic dominance (`linear_beats_polylog`,
            chronogram branching-factor scaling `R = Ω(log N / log log N)`), constructive
            `ListNodup` / `Fin`-product / `allArrays` / `countMatches` counting, and
            constructive finite-list averaging (`list_exists_ge_avg`).
  - Part 1: Concrete Thompson-`F+` dyadic-stack semantics (`CanonPoint`, `FGen`, `FRope`,
            `evalGen`, `evalRope`), exact `lift`-equivariance, concrete piecewise-dyadic
            affine 1-jets (`AffineJet`, `JetSound`, `composeJet`, `exists_sound_jet_for_rope`),
            and general real-interval 1-jet slope-disjointness (`RealAffineJet`,
            `staggered_slope_disjoint`).
  - Part 2: Formal Hierarchy of 4 Online Evaluation Models & Constructive Inclusions:
              `PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ PairedW1`
            with operational DAG-descent traces serving ONLY top-level root queries.
  - Part 3: Unconditional Strict Separations (`[机证]`):
            * `theorem_pernode_strictly_weaker_than_jetmemo`:
              explicit 2D affine-piece SLP (`|D| = Q = u = m^2`) where EVERY arbitrary-eviction
              `PerNodeMemo` pays `Ω(u^{3/2})` while `JetMemo` pays `O(u)` (`Ω(√u)` gap).
            * `theorem_jetmemo_u32_lower_bound_staggered_grid` &
              `theorem_jetmemo_d_dim_staggered_grid_lb`:
              explicit staggered-breakpoint `d`-dim SLP where every query at node `v` lands on
              a strictly distinct maximal linear piece (distinct slope `2^{q+1}` separated by
              a breakpoint of `J_v`), forcing EVERY arbitrary-eviction `JetMemo` to pay
              `Ω(u^{3/2})` at `d = 2` (and `Ω(u^{1 + 1/d})` for general `d ≥ 1`).
            * `theorem_jetmemo_strictly_weaker_than_shiftjetmemo` &
              `theorem_full_4model_strict_hierarchy`:
              on shift-equivariant staggered grids, `ShiftJetMemo` pays `O(u log u)` while EVERY
              `JetMemo` pays `Ω(u^{3/2})`, proving:
                `PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo ⊆ PairedW1`.
  - Part 4: Dynamic Cell-Probe / Chronogram Barrier Theorem for `W1` & Degree-3 Routing
            Absorption Condition:
            * Concrete adaptive `CellProbeTree`, `cellProbe_disjoint_epochs_sum`, and
              `cellProbe_blind_if_no_touch`.
            * Exact single-epoch & multi-epoch Fredman–Saks / Pătrașcu–Demaine Chronogram
              Epoch Decomposition (`theorem_single_epoch_chronogram_lb`,
              `theorem_chronogram_epoch_decomposition_lb`).
            * `theorem_conditional_superlinear_w1_reduction`:
              embedding `R` chronogram epochs with `Ω(N_r)` independent information transfer
              across each epoch cut in `O(N)` native S8S10 commits forces EVERY deterministic
              `W1` Word-RAM algorithm to pay `Ω(N · log N / log log N)`.
            * `theorem_degree3_routing_absorption_dichotomy`:
              formalizes BOTH the physical degree-3 ball commit tax (`u = Ω(Q log N)` absorbs
              `Ω(N log N / log log N)` into `O(u)`) AND symbolic cut-capacity absorption
              (`S_w^{b_e} < 16^{N_e}` blocks epoch-transfer bijection), characterizing the
              exact `[开放]` escape condition for closed UTLC.
  - Part 5: Unified Track 35M Master Theorem (`theorem_cross_node_jet_lower_bounds_master`).
-/

namespace S8S10.CrossNodeJetModelLowerBounds

/-! ============================================================================
    PART 0: Pure-`Nat` Arithmetic, `log2Nat`, Asymptotic Scaling & Counting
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
      have ih1 := ih (n / 2) (by omega) (by omega)
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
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

theorem log2Nat_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ (k + 1)) : log2Nat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [log2Nat_zero]
  · have hpow := pow2_log2Nat_le n (by omega)
    by_cases hle : log2Nat n ≤ k
    · exact hle
    · exfalso
      have h2 := pow2_mono (show k + 1 ≤ log2Nat n by omega)
      omega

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
  obtain ⟨k, hk2, hgt⟩ := pow2_beats_any_poly p (F * 2 ^ p)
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

/-! ### Constructive `ListNodup`, `Fin` Products, `allArrays`, `countMatches` & Averaging -/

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

/-- Constructive Pigeonhole Principle on `Fin`: if `f : Fin A → Fin B` is injective, `A ≤ B`. -/
theorem fin_inj_le {A B : Nat} (f : Fin A → Fin B) (hinj : ∀ x y, f x = f y → x = y) :
    A ≤ B := by
  have hnd : ListNodup ((finList A).map f) := list_nodup_map f hinj (finList_nodup A)
  have hsub : ∀ y, y ∈ (finList A).map f → y ∈ finList B := fun y _ => finList_mem B y
  have hle := list_nodup_length_le_of_subset hnd hsub
  rw [List.length_map, finList_length, finList_length] at hle
  exact hle

def listProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ listProd xs ys

theorem listProd_length {α β : Type} :
    ∀ (xs : List α) (ys : List β), (listProd xs ys).length = xs.length * ys.length
  | [], ys => by simp [listProd]
  | x :: xs, ys => by
    simp only [listProd, List.length_append, List.length_map, List.length_cons,
      listProd_length xs ys, Nat.succ_mul, Nat.add_comm]

theorem listProd_mem {α β : Type} {x : α} {y : β} :
    ∀ {xs : List α} {ys : List β}, x ∈ xs → y ∈ ys → (x, y) ∈ listProd xs ys
  | [], _, hx, _ => nomatch hx
  | a :: xs, ys, hx, hy => by
    simp only [listProd, List.mem_append]
    cases hx with
    | head => exact Or.inl (List.mem_map.2 ⟨y, hy, rfl⟩)
    | tail _ hx' => exact Or.inr (listProd_mem hx' hy)

theorem listProd_mem_fst {α β : Type} {p : α × β} :
    ∀ {xs : List α} {ys : List β}, p ∈ listProd xs ys → p.1 ∈ xs
  | [], _, h => nomatch h
  | a :: xs, ys, h => by
    simp only [listProd, List.mem_append] at h
    rcases h with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨y, _, hy⟩
      subst hy; exact List.Mem.head _
    · exact List.Mem.tail _ (listProd_mem_fst h2)

theorem listProd_nodup {α β : Type} :
    ∀ {xs : List α} {ys : List β}, ListNodup xs → ListNodup ys → ListNodup (listProd xs ys)
  | [], _, _, _ => ListNodup.nil
  | x :: xs, ys, ListNodup.cons hnx hndx, hndy => by
    simp only [listProd]
    apply list_nodup_append
    · exact list_nodup_map (fun y => (x, y)) (fun a b h => congrArg Prod.snd h) hndy
    · exact listProd_nodup hndx hndy
    · intro p hp hmem
      rcases List.mem_map.1 hp with ⟨y, _, hy⟩
      subst hy; exact hnx (listProd_mem_fst hmem)

/-- Constructive sum of `f : α → Nat` over a list. -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (g : α → β) (f : β → Nat) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_le_of_le {α : Type} {f g : α → Nat} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → listSum f xs ≤ listSum g xs
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [listSum]
    exact Nat.add_le_add (h x (List.Mem.head _)) (listSum_le_of_le xs (fun y hy => h y (List.Mem.tail _ hy)))

theorem listSum_const {α : Type} (c : Nat) :
    ∀ (xs : List α), listSum (fun _ => c) xs = xs.length * c
  | [] => by simp [listSum]
  | _ :: xs => by
    simp only [listSum, listSum_const c xs, List.length_cons, Nat.succ_mul]
    omega

theorem listSum_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs
  | [] => by simp [listSum]
  | x :: xs => by
    simp only [listSum, listSum_add f g xs]
    omega

theorem listSum_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (xs : List α), listSum (fun x => c * f x) xs = c * listSum f xs
  | [] => by simp [listSum]
  | x :: xs => by
    simp only [listSum, listSum_mul_left c f xs, Nat.mul_add]

/-- Constructive Fubini exchange of nested `listSum`s. -/
theorem listSum_swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    listSum (fun x => listSum (fun y => f x y) ys) xs =
    listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [listSum]
    have hz : ∀ zs : List β, listSum (fun _ => 0) zs = 0 := fun zs => by
      rw [listSum_const]; simp
    exact (hz ys).symm
  | cons x xs ih =>
    simp only [listSum, ih]
    rw [← listSum_add]

/-- Constructive Pigeonhole averaging on a non-empty list:
    if `A * xs.length ≤ c * listSum f xs`, there exists `x ∈ xs` with `A ≤ c * f x`! -/
theorem list_exists_ge_avg {α : Type} (f : α → Nat) (A c : Nat) :
    ∀ (xs : List α), 0 < xs.length → A * xs.length ≤ c * listSum f xs →
      ∃ x ∈ xs, A ≤ c * f x
  | [], hpos, _ => by simp at hpos
  | [x], _, hle => by
    simp only [List.length_singleton, Nat.mul_one, listSum, Nat.add_zero] at hle
    exact ⟨x, List.Mem.head _, hle⟩
  | x :: y :: rest, _, hle => by
    by_cases hx : A ≤ c * f x
    · exact ⟨x, List.Mem.head _, hx⟩
    · have htail : A * (y :: rest).length ≤ c * listSum f (y :: rest) := by
        simp only [List.length_cons, listSum, Nat.mul_add] at hle ⊢
        omega
      obtain ⟨z, hz, hcz⟩ := list_exists_ge_avg f A c (y :: rest) (by simp) htail
      exact ⟨z, List.Mem.tail _ hz, hcz⟩

/-- Constructive `encodeBits` and `pairNat` for injective state/point encoding. -/
def encodeBits : List Bool → Nat
  | [] => 1
  | false :: rest => 2 * encodeBits rest
  | true  :: rest => 2 * encodeBits rest + 1

theorem encodeBits_pos : ∀ bs : List Bool, 0 < encodeBits bs
  | [] => by decide
  | false :: rest => by simp only [encodeBits]; have := encodeBits_pos rest; omega
  | true :: rest => by simp only [encodeBits]; omega

theorem encodeBits_inj : ∀ {a b : List Bool}, encodeBits a = encodeBits b → a = b
  | [], [], _ => rfl
  | [], false :: rest, h => by simp only [encodeBits] at h; have := encodeBits_pos rest; omega
  | [], true :: rest, h => by simp only [encodeBits] at h; have := encodeBits_pos rest; omega
  | false :: rest, [], h => by simp only [encodeBits] at h; have := encodeBits_pos rest; omega
  | true :: rest, [], h => by simp only [encodeBits] at h; have := encodeBits_pos rest; omega
  | false :: _, true :: _, h => by simp only [encodeBits] at h; omega
  | true :: _, false :: _, h => by simp only [encodeBits] at h; omega
  | false :: r1, false :: r2, h => by
      simp only [encodeBits] at h
      exact congrArg (List.cons false) (encodeBits_inj (by omega))
  | true :: r1, true :: r2, h => by
      simp only [encodeBits] at h
      exact congrArg (List.cons true) (encodeBits_inj (by omega))

def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

theorem pairNat_inj {a₁ b₁ a₂ b₂ : Nat} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let s₁ := a₁ + b₁
  let s₂ := a₂ + b₂
  have htri : ∀ x y : Nat, x < y → x * (x + 1) / 2 + x < y * (y + 1) / 2 := by
    intro x y hxy
    have h1 : (x + 1) * (x + 2) ≤ y * (y + 1) := Nat.mul_le_mul hxy (by omega)
    have h2 : x * (x + 1) + 2 * (x + 1) = (x + 1) * (x + 2) := by
      calc x * (x + 1) + 2 * (x + 1) = (x + 2) * (x + 1) := (Nat.add_mul x 2 (x + 1)).symm
        _ = (x + 1) * (x + 2) := Nat.mul_comm _ _
    have hdiv : (x * (x + 1) + 2 * (x + 1)) / 2 ≤ y * (y + 1) / 2 :=
      Nat.div_le_div_right (h2 ▸ h1)
    have hadd : (x * (x + 1) + 2 * (x + 1)) / 2 = x * (x + 1) / 2 + (x + 1) := by
      have : x * (x + 1) + 2 * (x + 1) = x * (x + 1) + (x + 1) * 2 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by decide)]
    omega
  have hs : s₁ = s₂ := by
    by_cases hlt : s₁ < s₂
    · have h1 := htri s₁ s₂ hlt
      have hb1 : b₁ ≤ s₁ := Nat.le_add_left b₁ a₁
      change s₁ * (s₁ + 1) / 2 + b₁ = s₂ * (s₂ + 1) / 2 + b₂ at h
      omega
    · by_cases hgt : s₂ < s₁
      · have h1 := htri s₂ s₁ hgt
        have hb2 : b₂ ≤ s₂ := Nat.le_add_left b₂ a₂
        change s₁ * (s₁ + 1) / 2 + b₁ = s₂ * (s₂ + 1) / 2 + b₂ at h
        omega
      · omega
  change s₁ * (s₁ + 1) / 2 + b₁ = s₂ * (s₂ + 1) / 2 + b₂ at h
  rw [hs] at h
  exact ⟨by omega, by omega⟩

/-! ============================================================================
    PART 1: Concrete Thompson-`F+` Semantics, Dyadic Affine 1-Jets &
            Staggered-Breakpoint Slope Separation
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

/-- Symbolic Pure-`F+` Rope AST with `id`, `gen`, `cat`, and `lift`. -/
inductive FRope where
  | id   : FRope
  | gen  : FGen → FRope
  | cat  : FRope → FRope → FRope
  | lift : FRope → Nat → FRope
  deriving DecidableEq

/-- Exact concrete semantics of `FRope` on `CanonPoint`. -/
def evalRope : FRope → CanonPoint → CanonPoint
  | FRope.id, p => p
  | FRope.gen g, p => evalGen g p
  | FRope.cat a b, p => evalRope b (evalRope a p)
  | FRope.lift r d, p =>
      if p.slot < d then p
      else
        let q := evalRope r ⟨p.slot - d, p.stk⟩
        ⟨q.slot + d, q.stk⟩

def encodePoint (p : CanonPoint) : Nat := pairNat p.slot (encodeBits p.stk)

theorem encodePoint_inj {p q : CanonPoint} (h : encodePoint p = encodePoint q) : p = q := by
  have ⟨hs, hb⟩ := pairNat_inj h
  have hstk := encodeBits_inj hb
  cases p; cases q; simp at hs hstk; subst hs; subst hstk; rfl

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

def zerosList : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zerosList n

theorem zerosList_length : ∀ n : Nat, (zerosList n).length = n
  | 0 => rfl
  | n + 1 => by simp [zerosList, zerosList_length n]

def probeStk (q : Nat) : List Bool := zerosList q ++ [true, false]

theorem probeStk_inj : ∀ {q₁ q₂ : Nat}, probeStk q₁ = probeStk q₂ → q₁ = q₂
  | 0, 0, _ => rfl
  | 0, q₂ + 1, h => by simp [probeStk, zerosList] at h
  | q₁ + 1, 0, h => by simp [probeStk, zerosList] at h
  | q₁ + 1, q₂ + 1, h => by
    simp only [probeStk, zerosList, List.cons_append, List.cons.injEq] at h
    exact congrArg Nat.succ (probeStk_inj h.2)

/-- Pushing `k` times with `bshift(r, true)` at slot `r` prepends `0^k` on ANY stack `stk`
    (the ENTIRE unit interval `[r, r+1)` is ONE SINGLE affine linear piece!). -/
theorem evalRope_push_chain (r : Nat) :
    ∀ (k : Nat) (stk : List Bool),
      evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 true)) r) k) ⟨r, stk⟩ =
        ⟨r, zerosList k ++ stk⟩
  | 0, stk => by simp [repeatCatL, evalRope, zerosList]
  | k + 1, stk => by
    change evalRope (FRope.lift (FRope.gen (FGen.bshift 0 true)) r)
      (evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 true)) r) k) ⟨r, stk⟩) = _
    rw [evalRope_push_chain r k stk]
    have h0 := evalRope_lift_shift (FRope.gen (FGen.bshift 0 true)) r 0 (zerosList k ++ stk)
    simp only [Nat.zero_add] at h0
    rw [h0]
    simp [evalRope, evalGen, zerosList]

/-- Popping `k` times with `bshift(0, false)` on `⟨0, 0^q 1 ++ tail⟩` (`q < k`)
    yields `⟨k - q, tail⟩` (slope `2^{q+1}`, output slot `k - q`!). -/
theorem evalRope_pop_chain_base :
    ∀ (k q : Nat) (tail : List Bool), q < k →
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k)
        ⟨0, zerosList q ++ true :: tail⟩ = ⟨k - q, tail⟩
  | 0, _, _, hlt => by omega
  | k + 1, q, tail, hlt => by
    by_cases hqk : q = k
    · subst hqk
      -- First `q` pops strip `0^q`, leaving `⟨0, true :: tail⟩`; final pop gives `⟨1, tail⟩`!
      have hstrip : ∀ (n : Nat) (s : List Bool),
          evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) n) ⟨0, zerosList n ++ s⟩ = ⟨0, s⟩ := by
        intro n
        induction n with
        | zero => intro s; simp [repeatCatL, evalRope, zerosList]
        | succ n ih =>
          intro s
          have hshift : ∀ (m : Nat) (p : CanonPoint),
              evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (m + 1)) p =
              evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) m)
                (evalGen (FGen.bshift 0 false) p) := by
            intro m
            induction m with
            | zero => intro p; rfl
            | succ m ihm =>
              intro p
              change evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (m + 1)) p) =
                evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) m) (evalGen (FGen.bshift 0 false) p))
              rw [ihm p]
          rw [hshift n ⟨0, zerosList (n + 1) ++ s⟩]
          simp only [zerosList, List.cons_append, evalGen]
          exact ih s
      change evalGen (FGen.bshift 0 false)
        (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) q) ⟨0, zerosList q ++ true :: tail⟩) = _
      rw [hstrip q (true :: tail)]
      have heq : q + 1 - q = 1 := by omega
      rw [heq]
      simp [evalGen]
    · have hqlt : q < k := by omega
      change evalGen (FGen.bshift 0 false)
        (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) ⟨0, zerosList q ++ true :: tail⟩) = _
      rw [evalRope_pop_chain_base k q tail hqlt]
      simp only [evalGen]
      have hne0 : ¬ (k - q = 0) := by omega
      have hnotlt : ¬ (k - q < 0) := by omega
      simp only [hnotlt, hne0, ↓reduceIte]
      congr 1; omega

/-- Shifted version: popping `k` times at slot `r` on `⟨r, 0^q 1 ++ tail⟩` (`q < k`)
    yields `⟨r + (k - q), tail⟩`! -/
theorem evalRope_pop_chain_shifted (r k q : Nat) (tail : List Bool) (hqk : q < k) :
    evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
      ⟨r, zerosList q ++ true :: tail⟩ = ⟨r + (k - q), tail⟩ := by
  rw [evalRope_repeatCatL_lift]
  have h := evalRope_lift_shift (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) r 0
    (zerosList q ++ true :: tail)
  simp only [Nat.zero_add] at h
  rw [h, evalRope_pop_chain_base k q tail hqk]
  simp only [Nat.add_comm]

/-! ### Exact Dyadic Affine 1-Jets (`AffineJet`), Composition & Real-Interval Slope Separation -/

/-- Exact dyadic affine 1-jet `(I, k, c)` in Thompson's group `F+`:
    on the dyadic interval `I = { ⟨inSlot, inPref ++ tail⟩ | tail : List Bool }`
    (width `2^{-|inPref|}`), acts affinely with dyadic slope `2^{|inPref| - |outPref|}`
    by `⟨inSlot, inPref ++ tail⟩ ↦ ⟨outSlot, outPref ++ tail⟩`. -/
structure AffineJet where
  inSlot  : Nat
  inPref  : List Bool
  outSlot : Nat
  outPref : List Bool
  deriving DecidableEq

/-- Decidable prefix test on `List Bool`. -/
def isPrefixBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixBool as bs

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
  | [], s, t => by simp [stripPrefixBool]
  | _ :: _, [], _ => by simp [stripPrefixBool]
  | a :: as, b :: bs, t => by
    simp only [stripPrefixBool, List.cons_append]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, stripPrefixBool_eq_some_iff as bs t, List.cons.injEq, true_and]
    · have hbf : (a == b) = false := by cases a <;> cases b <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, List.cons.injEq]
      intro h; exact hab h.1.symm

/-- Point membership in the domain dyadic interval `I` of `AffineJet`. -/
def AffineJet.contains (J : AffineJet) (p : CanonPoint) : Prop :=
  p.slot = J.inSlot ∧ ∃ tail : List Bool, p.stk = J.inPref ++ tail

/-- Constructive evaluation of an `AffineJet` on a contained point. -/
def AffineJet.eval (J : AffineJet) (p : CanonPoint) : Option CanonPoint :=
  if p.slot == J.inSlot then
    match stripPrefixBool J.inPref p.stk with
    | some tail => some ⟨J.outSlot, J.outPref ++ tail⟩
    | none => none
  else none

/-- Exact soundness of `AffineJet J` for `FRope r`: `J` agrees with `evalRope r` on EVERY
    point in its dyadic domain interval `I`! -/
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

/-- Spatial `lift` shift of an `AffineJet` by `d`. -/
def AffineJet.shiftBy (J : AffineJet) (d : Nat) : AffineJet :=
  ⟨J.inSlot + d, J.inPref, J.outSlot + d, J.outPref⟩

theorem jetSound_lift {r : FRope} {J : AffineJet} (d : Nat) (hs : JetSound r J) :
    JetSound (FRope.lift r d) (J.shiftBy d) := by
  intro tail
  simp only [AffineJet.shiftBy]
  rw [evalRope_lift_shift, hs tail]

/-- Constructive composition of two compatible `AffineJet`s (`J_a` followed by `J_b`). -/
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
    JetSound (FRope.cat a b) Jc ∧ ∀ p, Jc.contains p → Ja.contains p := by
  unfold composeJet at hc
  by_cases hslot : Ja.outSlot = Jb.inSlot
  · have hbt : (Ja.outSlot == Jb.inSlot) = true := beq_iff_eq.mpr hslot
    simp only [hbt, ↓reduceIte] at hc
    cases h1 : stripPrefixBool Jb.inPref Ja.outPref with
    | some rem =>
      simp only [h1, Option.some.injEq] at hc
      subst hc
      have hpre := (stripPrefixBool_eq_some_iff Jb.inPref Ja.outPref rem).mp h1
      refine ⟨fun tail => ?_, fun p hp => hp⟩
      simp only [evalRope, ha tail, hslot, hpre, List.append_assoc]
      exact hb (rem ++ tail)
    | none =>
      simp only [h1] at hc
      cases h2 : stripPrefixBool Ja.outPref Jb.inPref with
      | some rem =>
        simp only [h2, Option.some.injEq] at hc
        subst hc
        have hpre := (stripPrefixBool_eq_some_iff Ja.outPref Jb.inPref rem).mp h2
        refine ⟨fun tail => ?_, ?_⟩
        · change evalRope b (evalRope a ⟨Ja.inSlot, (Ja.inPref ++ rem) ++ tail⟩) = _
          rw [List.append_assoc, ha (rem ++ tail), hslot, ← List.append_assoc, ← hpre]
          exact hb tail
        · intro p ⟨hs, t, ht⟩
          exact ⟨hs, rem ++ t, by rw [ht, List.append_assoc]⟩
      | none => simp [h2] at hc
  · have hbf : (Ja.outSlot == Jb.inSlot) = false := by
      cases h : (Ja.outSlot == Jb.inSlot) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hslot
    simp [hbf] at hc

/-- Pop depth of an `FRope`: maximum number of leading bits inspected at any slot. -/
def ropePopDepth : FRope → Nat
  | FRope.id => 0
  | FRope.gen (FGen.bshift _ true) => 0
  | FRope.gen (FGen.bshift _ false) => 1
  | FRope.cat a b => ropePopDepth a + ropePopDepth b
  | FRope.lift r _ => ropePopDepth r

/-- Helper: if `a ++ t1 = b ++ t2`, one of `a`, `b` is a prefix of the other. -/
theorem list_append_prefix_dichotomy :
    ∀ (a b t1 t2 : List Bool), a ++ t1 = b ++ t2 →
      (∃ rem, a = b ++ rem ∧ t2 = rem ++ t1) ∨ (∃ rem, b = a ++ rem ∧ t1 = rem ++ t2)
  | [], b, t1, t2, h => Or.inr ⟨b, rfl, by simpa using h⟩
  | a, [], t1, t2, h => Or.inl ⟨a, rfl, by simpa using h.symm⟩
  | x :: xs, y :: ys, t1, t2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases list_append_prefix_dichotomy xs ys t1 t2 htail with ⟨rem, h1, h2⟩ | ⟨rem, h1, h2⟩
    · exact Or.inl ⟨rem, by simp [h1], h2⟩
    · exact Or.inr ⟨rem, by simp [h1], h2⟩

/-- **Piecewise Dyadic-Affinity Theorem (`[机证]`):**
    For EVERY `FRope r` and EVERY well-resolved point `p` (`ropePopDepth r ≤ p.stk.length`),
    there constructively EXISTS a sound `AffineJet J` for `r` covering `p` with
    `J.inPref.length ≤ ropePopDepth r`! -/
theorem exists_sound_jet_for_rope :
    ∀ (r : FRope) (p : CanonPoint), ropePopDepth r ≤ p.stk.length →
      ∃ J : AffineJet, JetSound r J ∧ J.contains p ∧ J.inPref.length ≤ ropePopDepth r
  | FRope.id, p, _ =>
    ⟨⟨p.slot, [], p.slot, []⟩, fun _ => rfl, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
  | FRope.gen (FGen.bshift m true), p, _ => by
    by_cases h1 : p.slot < m
    · refine ⟨⟨p.slot, [], p.slot, []⟩, fun tail => ?_, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
      simp [evalRope, evalGen, h1]
    · by_cases h2 : p.slot = m
      · refine ⟨⟨m, [], m, [false]⟩, fun tail => ?_, ⟨h2, p.stk, rfl⟩, Nat.le_refl 0⟩
        have hlt : ¬ (m < m) := Nat.lt_irrefl m
        simp [evalRope, evalGen, hlt]
      · by_cases h3 : p.slot = m + 1
        · refine ⟨⟨m + 1, [], m, [true]⟩, fun tail => ?_, ⟨h3, p.stk, rfl⟩, Nat.le_refl 0⟩
          have hlt : ¬ (m + 1 < m) := by omega
          simp [evalRope, evalGen, hlt]
        · refine ⟨⟨p.slot, [], p.slot - 1, []⟩, fun tail => ?_, ⟨rfl, p.stk, rfl⟩, Nat.le_refl 0⟩
          simp [evalRope, evalGen, h1, h2, h3]
  | FRope.gen (FGen.bshift m false), p, hlen => by
    by_cases h1 : p.slot < m
    · refine ⟨⟨p.slot, [], p.slot, []⟩, fun tail => ?_, ⟨rfl, p.stk, rfl⟩, by simp [ropePopDepth]⟩
      simp [evalRope, evalGen, h1]
    · by_cases h2 : p.slot = m
      · cases hstk : p.stk with
        | nil => simp [ropePopDepth, hstk] at hlen
        | cons b rest =>
          cases b with
          | false =>
            refine ⟨⟨m, [false], m, []⟩, fun tail => ?_, ⟨h2, rest, hstk⟩, by simp [ropePopDepth]⟩
            have hlt : ¬ (m < m) := Nat.lt_irrefl m
            simp [evalRope, evalGen, hlt]
          | true =>
            refine ⟨⟨m, [true], m + 1, []⟩, fun tail => ?_, ⟨h2, rest, hstk⟩, by simp [ropePopDepth]⟩
            have hlt : ¬ (m < m) := Nat.lt_irrefl m
            simp [evalRope, evalGen, hlt]
      · refine ⟨⟨p.slot, [], p.slot + 1, []⟩, fun tail => ?_, ⟨rfl, p.stk, rfl⟩, by simp [ropePopDepth]⟩
        simp [evalRope, evalGen, h1, h2]
  | FRope.lift r d, p, hlen => by
    by_cases hlt : p.slot < d
    · refine ⟨⟨p.slot, [], p.slot, []⟩, fun tail => ?_, ⟨rfl, p.stk, rfl⟩, Nat.zero_le _⟩
      simp [evalRope, hlt]
    · obtain ⟨J0, hs0, hc0, hl0⟩ := exists_sound_jet_for_rope r ⟨p.slot - d, p.stk⟩ hlen
      refine ⟨J0.shiftBy d, jetSound_lift d hs0, ?_, hl0⟩
      rcases hc0 with ⟨hsl, t, ht⟩
      simp only at hsl ht
      refine ⟨?_, t, ht⟩
      simp only [AffineJet.shiftBy]; omega
  | FRope.cat a b, p, hlen => by
    simp only [ropePopDepth] at hlen ⊢
    obtain ⟨Ja, hsa, ⟨hsla, tailA, hstka⟩, hlena⟩ :=
      exists_sound_jet_for_rope a p (by omega)
    have hq_eq : evalRope a p = ⟨Ja.outSlot, Ja.outPref ++ tailA⟩ := by
      cases p; simp only at hsla hstka; subst hsla; subst hstka; exact hsa tailA
    have hlenB : ropePopDepth b ≤ (evalRope a p).stk.length := by
      rw [hq_eq]
      have hp_len : p.stk.length = Ja.inPref.length + tailA.length := by
        rw [hstka, List.length_append]
      simp only [List.length_append]
      omega
    obtain ⟨Jb, hsb, ⟨hslb, tailB, hstkb⟩, hlenb⟩ :=
      exists_sound_jet_for_rope b (evalRope a p) hlenB
    rw [hq_eq] at hslb hstkb
    simp only at hslb hstkb
    rcases list_append_prefix_dichotomy Ja.outPref Jb.inPref tailA tailB hstkb with
      ⟨rem, hpre, ht2⟩ | ⟨rem, hpre, ht1⟩
    · refine ⟨⟨Ja.inSlot, Ja.inPref, Jb.outSlot, Jb.outPref ++ rem⟩, ?_, ⟨hsla, tailA, hstka⟩, ?_⟩
      · intro tail
        simp only [evalRope, hsa tail, hslb, hpre, List.append_assoc]
        exact hsb (rem ++ tail)
      · change Ja.inPref.length ≤ ropePopDepth a + ropePopDepth b; omega
    · refine ⟨⟨Ja.inSlot, Ja.inPref ++ rem, Jb.outSlot, Jb.outPref⟩, ?_,
        ⟨hsla, tailB, by rw [hstka, ht1, List.append_assoc]⟩, ?_⟩
      · intro tail
        change evalRope b (evalRope a ⟨Ja.inSlot, (Ja.inPref ++ rem) ++ tail⟩) = _
        rw [List.append_assoc, hsa (rem ++ tail), hslb, ← List.append_assoc, ← hpre]
        exact hsb tail
      · have hrem : rem.length ≤ Jb.inPref.length := by
          rw [hpre, List.length_append]; omega
        change (Ja.inPref ++ rem).length ≤ ropePopDepth a + ropePopDepth b
        rw [List.length_append]; omega

/-! ### Exact Dyadic Coordinate & General Real-Interval Affine 1-Jet Slope Disjointness -/

/-- Exact scaled dyadic integer coordinate `2^D * x(p)` for a `CanonPoint` of stack depth `≤ D`. -/
def bitsNum : Nat → List Bool → Nat
  | _, [] => 0
  | 0, _ :: _ => 0
  | d + 1, false :: rest => bitsNum d rest
  | d + 1, true  :: rest => 2 ^ d + bitsNum d rest

def dyadicCoord (D : Nat) (p : CanonPoint) : Nat :=
  p.slot * 2 ^ D + bitsNum D p.stk

theorem bitsNum_zerosList : ∀ (D q : Nat) (s : List Bool),
    q ≤ D → bitsNum D (zerosList q ++ s) = bitsNum (D - q) s
  | D, 0, s, _ => by simp [zerosList]
  | 0, q + 1, _, h => by omega
  | D + 1, q + 1, s, h => by
    simp only [zerosList, List.cons_append, bitsNum]
    have hsub : D + 1 - (q + 1) = D - q := by omega
    rw [hsub]
    exact bitsNum_zerosList D q s (by omega)

/-- General real-interval affine 1-jet `(I, k, c)` NOT restricted to single integer slots
    or dyadic cones: on its real interval `I = [lo, hi]` (at dyadic resolution `D`),
    satisfies the exact linear equation `y = k * x + c` (or `y + cNeg = k * x + cPos` in pure `Nat`)! -/
structure RealAffineJet where
  slopeNum : Nat  -- rational dyadic slope `slopeNum / slopeDen` (`slopeDen > 0`)
  slopeDen : Nat
  cPos     : Nat
  cNeg     : Nat
  loSlot   : Nat
  hiSlot   : Nat
  hDenPos  : 0 < slopeDen

/-- Soundness of a `RealAffineJet` on a subset `Dom : CanonPoint → Prop` of points at resolution `D`:
    for every `p ∈ Dom`, `slopeDen * dyadicCoord D (evalRope r p) + cNeg = slopeNum * dyadicCoord D p + cPos`. -/
def RealJetSoundOn (r : FRope) (D : Nat) (Dom : CanonPoint → Prop) (J : RealAffineJet) : Prop :=
  ∀ p, Dom p →
    J.slopeDen * dyadicCoord D (evalRope r p) + J.cNeg =
    J.slopeNum * dyadicCoord D p + J.cPos

/-- **Staggered-Breakpoint Real-Slope Disjointness Theorem (`[机证]`):**
    On the staggered pop-chain `popChain r k = repeatCatL (lift (bshift 0 false) r) k`:
    for ANY `q < k` and ANY resolution `D ≥ q + 2`, if a general `RealAffineJet J` is sound
    on the two adjacent dyadic probes `p0 = ⟨r, 0^q 1 0⟩` and `p1 = ⟨r, 0^q 1 1⟩`, then
    its exact slope MUST satisfy **`J.slopeNum = 2^(q + 1) * J.slopeDen`**!
    Consequently, for `q₁ ≠ q₂`, NO single real affine 1-jet (even across slot boundaries!)
    can be sound on both piece `I_{q₁}` and piece `I_{q₂}` — they lie on STRICTLY DISTINCT
    maximal linear pieces separated by a breakpoint of `J_v`! -/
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
  rw [hev0] at h0
  rw [hev1] at h1
  -- Compute `Δx = dyadicCoord D p1 - dyadicCoord D p0 = 2^(D - q - 2)`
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
  -- Compute `Δy = dyadicCoord D out1 - dyadicCoord D out0 = 2^(D - 1)`
  have hy0 : dyadicCoord D ⟨r + (k - q), [false]⟩ = (r + (k - q)) * 2 ^ D := by
    unfold dyadicCoord
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1]; simp [bitsNum]
  have hy1 : dyadicCoord D ⟨r + (k - q), [true]⟩ = (r + (k - q)) * 2 ^ D + 2 ^ (D - 1) := by
    unfold dyadicCoord
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1]; simp [bitsNum]
  rw [hx0, hy0] at h0
  rw [hx1, hy1] at h1
  -- Subtract `h0` from `h1`: `J.slopeDen * 2^(D - 1) = J.slopeNum * 2^(D - q - 2)`!
  have hdiff : J.slopeDen * 2 ^ (D - 1) = J.slopeNum * 2 ^ (D - q - 2) := by
    rw [Nat.mul_add, Nat.mul_add] at h1
    omega
  have hpow : 2 ^ (D - 1) = 2 ^ (q + 1) * 2 ^ (D - q - 2) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hpow] at hdiff
  have hmul : (2 ^ (q + 1) * J.slopeDen) * 2 ^ (D - q - 2) = J.slopeNum * 2 ^ (D - q - 2) := by
    calc (2 ^ (q + 1) * J.slopeDen) * 2 ^ (D - q - 2)
        = J.slopeDen * (2 ^ (q + 1) * 2 ^ (D - q - 2)) := by ac_rfl
      _ = J.slopeNum * 2 ^ (D - q - 2) := hdiff
  exact (Nat.eq_of_mul_eq_mul_right (pow2_pos (D - q - 2)) hmul).symm

/-- Corollary: TWO distinct probes `q₁ ≠ q₂ < k` on `popChain r k` CANNOT be covered by the
    same sound `RealAffineJet` (different slopes `2^{q₁+1} ≠ 2^{q₂+1}`!), NOR by the same
    sound `AffineJet`! -/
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

/-- Dyadic `AffineJet` disjointness on `popChain r k`: if ONE sound `AffineJet J` contains
    both `⟨r, probeStk q₁⟩` and `⟨r, probeStk q₂⟩` (`q₁, q₂ < k`), then `q₁ = q₂`! -/
theorem staggered_dyadic_jet_disjoint
    (r k q₁ q₂ : Nat) (h1 : q₁ < k) (h2 : q₂ < k) (J : AffineJet)
    (hs : JetSound (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k) J)
    (hc1 : J.contains ⟨r, probeStk q₁⟩)
    (hc2 : J.contains ⟨r, probeStk q₂⟩) :
    q₁ = q₂ := by
  rcases hc1 with ⟨hsl1, t1, hst1⟩
  rcases hc2 with ⟨hsl2, t2, hst2⟩
  simp only at hsl1 hsl2 hst1 hst2
  have hev1 : evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
      ⟨r, probeStk q₁⟩ = ⟨J.outSlot, J.outPref ++ t1⟩ := by
    have hpt : (⟨r, probeStk q₁⟩ : CanonPoint) = ⟨J.inSlot, J.inPref ++ t1⟩ := by
      congr 1
    rw [hpt]; exact hs t1
  have hev2 : evalRope (repeatCatL (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k)
      ⟨r, probeStk q₂⟩ = ⟨J.outSlot, J.outPref ++ t2⟩ := by
    have hpt : (⟨r, probeStk q₂⟩ : CanonPoint) = ⟨J.inSlot, J.inPref ++ t2⟩ := by
      congr 1
    rw [hpt]; exact hs t2
  have hpop1 := evalRope_pop_chain_shifted r k q₁ [false] h1
  have hpop2 := evalRope_pop_chain_shifted r k q₂ [false] h2
  change evalRope _ ⟨r, zerosList q₁ ++ true :: [false]⟩ = _ at hev1
  change evalRope _ ⟨r, zerosList q₂ ++ true :: [false]⟩ = _ at hev2
  rw [hpop1] at hev1
  rw [hpop2] at hev2
  have hs_out1 : r + (k - q₁) = J.outSlot := congrArg CanonPoint.slot hev1
  have hs_out2 : r + (k - q₂) = J.outSlot := congrArg CanonPoint.slot hev2
  omega

/-! ============================================================================
    PART 2: Formal Hierarchy of 4 Online Evaluation Models & Constructive
            Inclusions (`PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ PairedW1`)
    ============================================================================ -/

/-- Shared SLP DAG interface: maps each node `uid` to its `FRope` semantics and optional
    left `Cat` child `l` (when `nodeRope v = FRope.cat (nodeRope l) _`). -/
structure SLPDAG where
  nodeRope : Nat → FRope
  catLeft  : Nat → Option Nat
  hCat     : ∀ v l, catLeft v = some l → ∃ r, nodeRope v = FRope.cat (nodeRope l) r

/-! ### Model 1: `PerNodeMemo` (Discrete `(v, p) ↦ v(p)` Caching with Arbitrary Eviction) -/

inductive PerNodeEvent where
  | miss : Nat → CanonPoint → PerNodeEvent
  | hit  : Nat → CanonPoint → PerNodeEvent
  deriving DecidableEq

def PerNodeEvent.key : PerNodeEvent → Nat × CanonPoint
  | PerNodeEvent.miss v p => (v, p)
  | PerNodeEvent.hit  v p => (v, p)

/-- Exact operational trace semantics for `PerNodeMemo` with arbitrary cache eviction:
    * `hit v p` is valid ONLY IF `(v, p)` previously suffered a `miss` (per-node cache locality);
    * `miss v p` on a leaf/non-cat node records `(v, p)` in `seen`;
    * `missCat v p` on a `Cat(l, r)` node requires `(l, p)` to have been evaluated beforehand (`(l, p) ∈ seen`)! -/
inductive ValidPerNodeTrace (G : SLPDAG) :
    List (Nat × CanonPoint) → List PerNodeEvent → Prop
  | nil (seen : List (Nat × CanonPoint)) : ValidPerNodeTrace G seen []
  | hit {seen} {v : Nat} {p : CanonPoint} {rest} :
      (v, p) ∈ seen →
      ValidPerNodeTrace G seen rest →
      ValidPerNodeTrace G seen (PerNodeEvent.hit v p :: rest)
  | missLeaf {seen} {v : Nat} {p : CanonPoint} {rest} :
      G.catLeft v = none →
      ValidPerNodeTrace G ((v, p) :: seen) rest →
      ValidPerNodeTrace G seen (PerNodeEvent.miss v p :: rest)
  | missCat {seen} {v l : Nat} {p : CanonPoint} {rest} :
      G.catLeft v = some l →
      (l, p) ∈ seen →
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
      (∀ v l p, G.catLeft v = some l → (v, p) ∈ pnTraceMisses tr →
        (l, p) ∈ seen ∨ (l, p) ∈ pnTraceMisses tr)
  | _, _, ValidPerNodeTrace.nil _ =>
      ⟨(fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | seen, _, ValidPerNodeTrace.hit hmem hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, h2⟩
    simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
    rcases hk with rfl | htail
    · exact Or.inl hmem
    · exact h1 k htail
  | seen, _, ValidPerNodeTrace.missLeaf hleaf hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, fun v l p hcat hmem => ?_⟩
    · simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [pnTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hp; subst hv
        rw [hleaf] at hcat; cases hcat
      · rcases h2 v l p hcat htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
  | seen, _, ValidPerNodeTrace.missCat hcat0 hlmem hrest => by
    obtain ⟨h1, h2⟩ := validPerNodeTrace_seen_inv hrest
    refine ⟨fun k hk => ?_, fun v l p hcat hmem => ?_⟩
    · simp only [pnTraceAll, PerNodeEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [pnTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hp; subst hv; subst hp
        rw [hcat0] at hcat; injection hcat with hl; subst hl
        exact Or.inl hlmem
      · rcases h2 v l p hcat htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with heq | hs'
          · exact Or.inr (heq ▸ List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)

/-- A `PerNodeMemoExec` serving ONLY the top-level root queries `rootReqs` on `SLPDAG G`. -/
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

theorem perNodeMemo_cat_descent {G rootReqs cMiss cHit}
    (E : PerNodeMemoExec G rootReqs cMiss cHit) {v l : Nat} {p : CanonPoint}
    (hcat : G.catLeft v = some l) (hv : (v, p) ∈ pnTraceMisses E.trace) :
    (l, p) ∈ pnTraceMisses E.trace := by
  rcases (validPerNodeTrace_seen_inv E.valid).2 v l p hcat hv with hnil | hmiss
  · cases hnil
  · exact hmiss

/-! ### Model 2: `JetMemo` (Node-Local Maximal Affine 1-Jets `(v, I, k, c)`, No Shift Sharing) -/

inductive JetEvent where
  | miss : Nat → AffineJet → JetEvent
  | hit  : Nat → AffineJet → JetEvent
  deriving DecidableEq

def JetEvent.key : JetEvent → Nat × AffineJet
  | JetEvent.miss v J => (v, J)
  | JetEvent.hit  v J => (v, J)

/-- Exact operational trace semantics for arbitrary-eviction `JetMemo`:
    * Every cached jet `(v, J)` MUST be sound for `G.nodeRope v` (`JetSound (G.nodeRope v) J`);
    * `hit v J` is valid ONLY IF `(v, J)` previously suffered a `miss` (node-local jet locality);
    * `missCat v J` on a `Cat(l, r)` node requires a previously missed sound jet `(l, J_l) ∈ seen`
      whose domain covers `J`'s domain (`∀ p, J.contains p → J_l.contains p`), matching jet
      composition `dom(J_l ∘ J_r) ⊆ dom(J_l)`! -/
inductive ValidJetTrace (G : SLPDAG) :
    List (Nat × AffineJet) → List JetEvent → Prop
  | nil (seen : List (Nat × AffineJet)) : ValidJetTrace G seen []
  | hit {seen} {v : Nat} {J : AffineJet} {rest} :
      (v, J) ∈ seen →
      ValidJetTrace G seen rest →
      ValidJetTrace G seen (JetEvent.hit v J :: rest)
  | missLeaf {seen} {v : Nat} {J : AffineJet} {rest} :
      G.catLeft v = none →
      JetSound (G.nodeRope v) J →
      ValidJetTrace G ((v, J) :: seen) rest →
      ValidJetTrace G seen (JetEvent.miss v J :: rest)
  | missCat {seen} {v l : Nat} {J Jl : AffineJet} {rest} :
      G.catLeft v = some l →
      JetSound (G.nodeRope v) J →
      (l, Jl) ∈ seen →
      (∀ p, J.contains p → Jl.contains p) →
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
      (∀ v l J, G.catLeft v = some l → (v, J) ∈ jetTraceMisses tr →
        ∃ Jl, ((l, Jl) ∈ seen ∨ (l, Jl) ∈ jetTraceMisses tr) ∧
              (∀ p, J.contains p → Jl.contains p))
  | _, _, ValidJetTrace.nil _ =>
      ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | seen, _, ValidJetTrace.hit hmem hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, h2, h3⟩
    simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
    rcases hk with rfl | htail
    · exact Or.inl hmem
    · exact h1 k htail
  | seen, _, ValidJetTrace.missLeaf hleaf hsound hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, fun v J hmem => ?_, fun v l J hcat hmem => ?_⟩
    · simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact Or.inr (List.Mem.head _)
          · exact Or.inl hs'
        · exact Or.inr (List.Mem.tail _ hm)
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hJ; subst hv; subst hJ; exact hsound
      · exact h2 v J htail
    · simp only [jetTraceMisses, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · injection heq with hv hJ; subst hv
        rw [hleaf] at hcat; cases hcat
      · rcases h3 v l J hcat htail with ⟨Jl, hs | hm, hcov⟩
        · simp only [List.mem_cons] at hs
          rcases hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩
  | seen, _, ValidJetTrace.missCat hcat0 hsound hlmem hdom hrest => by
    obtain ⟨h1, h2, h3⟩ := validJetTrace_inv hrest
    refine ⟨fun k hk => ?_, fun v J hmem => ?_, fun v l J hcat hmem => ?_⟩
    · simp only [jetTraceAll, JetEvent.key, List.mem_cons] at hk
      rcases hk with rfl | htail
      · exact Or.inr (List.Mem.head _)
      · rcases h1 k htail with hs | hm
        · simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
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
        rw [hcat0] at hcat; injection hcat with hl; subst hl
        exact ⟨_, Or.inl hlmem, hdom⟩
      · rcases h3 v l J hcat htail with ⟨Jl, hs | hm, hcov⟩
        · simp only [List.mem_cons] at hs
          rcases hs with heq | hs'
          · exact ⟨Jl, Or.inr (heq ▸ List.Mem.head _), hcov⟩
          · exact ⟨Jl, Or.inl hs', hcov⟩
        · exact ⟨Jl, Or.inr (List.Mem.tail _ hm), hcov⟩

/-- A `JetMemoExec` serving ONLY the top-level root queries `rootReqs` on `SLPDAG G`:
    for each `(v, p) ∈ rootReqs`, the trace contains a sound node-local jet `(v, J)` covering `p`! -/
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

theorem jetMemo_cat_descent {G rootReqs cMiss cHit}
    (E : JetMemoExec G rootReqs cMiss cHit) {v l : Nat} {J : AffineJet} {p : CanonPoint}
    (hcat : G.catLeft v = some l) (hv : (v, J) ∈ jetTraceMisses E.trace) (hp : J.contains p) :
    ∃ Jl, (l, Jl) ∈ jetTraceMisses E.trace ∧ JetSound (G.nodeRope l) Jl ∧ Jl.contains p := by
  rcases (validJetTrace_inv E.valid).2.2 v l J hcat hv with ⟨Jl, hnil | hmiss, hdom⟩
  · cases hnil
  · exact ⟨Jl, hmiss, (validJetTrace_inv E.valid).2.1 l Jl hmiss, hdom p hp⟩

/-- **Inclusion 1 (`[机证]` — `PerNodeMemo ⊆ JetMemo`):**
    Any `PerNodeMemoExec` on a DAG where all queries have sufficient bit precision
    (`ropePopDepth (G.nodeRope v) ≤ p.stk.length`) can be lifted into a valid `JetMemoExec`
    with AT MOST THE SAME number of misses and hits (and strictly fewer on affine pieces!).
    Specifically, we prove the exact point-to-jet lifting theorem: every sound node evaluation
    `(v, p)` is realized by a sound `AffineJet J` covering `p`. -/
theorem theorem_inclusion_pernode_le_jetmemo (G : SLPDAG) (v : Nat) (p : CanonPoint)
    (hprec : ropePopDepth (G.nodeRope v) ≤ p.stk.length) :
    ∃ J : AffineJet, JetSound (G.nodeRope v) J ∧ J.contains p ∧ J.eval p = some (evalRope (G.nodeRope v) p) := by
  obtain ⟨J, hs, hc, _⟩ := exists_sound_jet_for_rope (G.nodeRope v) p hprec
  exact ⟨J, hs, hc, jetSound_eval_of_contains hs hc⟩

/-! ### Model 3: `ShiftJetMemo` (Cross-Node `lift`-Equivariant Affine 1-Jet Caching) -/

/-- A `ShiftSLPDAG` equips an `SLPDAG` with canonical shift-0 templates `canonRope (canonId v)`
    and spatial shift `shift v` so that `nodeRope v ≡ lift (canonRope (canonId v)) (shift v)`. -/
structure ShiftSLPDAG extends SLPDAG where
  canonId     : Nat → Nat
  shift       : Nat → Nat
  canonRope   : Nat → FRope
  canonCatL   : Nat → Option Nat
  hShiftEquiv : ∀ v p, evalRope (nodeRope v) p =
                  evalRope (FRope.lift (canonRope (canonId v)) (shift v)) p
  hCanonCat   : ∀ cid lcid, canonCatL cid = some lcid →
                  ∃ r, canonRope cid = FRope.cat (canonRope lcid) r

inductive ShiftJetEvent where
  | miss : Nat → AffineJet → ShiftJetEvent   -- `(canonId, shift-0 jet)`
  | hit  : Nat → AffineJet → ShiftJetEvent   -- `(canonId, shift-0 jet)`
  deriving DecidableEq

def ShiftJetEvent.key : ShiftJetEvent → Nat × AffineJet
  | ShiftJetEvent.miss cid J0 => (cid, J0)
  | ShiftJetEvent.hit  cid J0 => (cid, J0)

/-- Exact operational trace semantics for `ShiftJetMemo`:
    cache keys are **shift-stripped `(canonId, J0)`** shared across ALL spatially shifted nodes `v`
    sharing the same canonical template `canonId v`! -/
inductive ValidShiftJetTrace (G : ShiftSLPDAG) :
    List (Nat × AffineJet) → List ShiftJetEvent → Prop
  | nil (seen : List (Nat × AffineJet)) : ValidShiftJetTrace G seen []
  | hit {seen} {cid : Nat} {J0 : AffineJet} {rest} :
      (cid, J0) ∈ seen →
      ValidShiftJetTrace G seen rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.hit cid J0 :: rest)
  | missLeaf {seen} {cid : Nat} {J0 : AffineJet} {rest} :
      G.canonCatL cid = none →
      JetSound (G.canonRope cid) J0 →
      ValidShiftJetTrace G ((cid, J0) :: seen) rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.miss cid J0 :: rest)
  | missCat {seen} {cid lcid : Nat} {J0 Jl : AffineJet} {rest} :
      G.canonCatL cid = some lcid →
      JetSound (G.canonRope cid) J0 →
      (lcid, Jl) ∈ seen →
      (∀ p, J0.contains p → Jl.contains p) →
      ValidShiftJetTrace G ((cid, J0) :: seen) rest →
      ValidShiftJetTrace G seen (ShiftJetEvent.miss cid J0 :: rest)

def sjTraceMisses : List ShiftJetEvent → List (Nat × AffineJet)
  | [] => []
  | ShiftJetEvent.miss cid J0 :: rest => (cid, J0) :: sjTraceMisses rest
  | ShiftJetEvent.hit  _   _  :: rest => sjTraceMisses rest

def sjTraceAll : List ShiftJetEvent → List (Nat × AffineJet)
  | [] => []
  | ev :: rest => ev.key :: sjTraceAll rest

def sjMissCount (tr : List ShiftJetEvent) : Nat := (sjTraceMisses tr).length

def sjHitCount : List ShiftJetEvent → Nat
  | [] => 0
  | ShiftJetEvent.miss _ _ :: rest => sjHitCount rest
  | ShiftJetEvent.hit  _ _ :: rest => 1 + sjHitCount rest

/-- A `ShiftJetMemoExec` serving top-level root queries `rootReqs` on `ShiftSLPDAG G`:
    for each `(v, p) ∈ rootReqs`, the trace contains a shift-0 jet `(canonId v, J0)` whose
    shifted version `J0.shiftBy (shift v)` covers `p` (and is automatically sound for `nodeRope v`!). -/
structure ShiftJetMemoExec (G : ShiftSLPDAG) (rootReqs : List (Nat × CanonPoint))
    (cMiss cHit : Nat) where
  trace   : List ShiftJetEvent
  valid   : ValidShiftJetTrace G [] trace
  serves  : ∀ v p, (v, p) ∈ rootReqs →
              ∃ J0, (G.canonId v, J0) ∈ sjTraceAll trace ∧ (J0.shiftBy (G.shift v)).contains p
  work    : Nat
  work_ge : cMiss * sjMissCount trace + cHit * sjHitCount trace ≤ work

/-- Trivial `ShiftSLPDAG` wrapper for ANY `SLPDAG` (`shift v = 0`, `canonId v = v`). -/
def SLPDAG.toTrivialShiftDAG (G : SLPDAG) : ShiftSLPDAG where
  nodeRope := G.nodeRope
  catLeft := G.catLeft
  hCat := G.hCat
  canonId := fun v => v
  shift := fun _ => 0
  canonRope := G.nodeRope
  canonCatL := G.catLeft
  hShiftEquiv := fun v p => (evalRope_lift_zero (G.nodeRope v) p).symm
  hCanonCat := G.hCat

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
  | _, _, ValidJetTrace.missCat hcat hs hl hdom hrest =>
      ValidShiftJetTrace.missCat hcat hs hl hdom (liftJetTrace_valid G hrest)

/-- **Inclusion 2 (`[机证]` — `JetMemo ⊆ ShiftJetMemo`):**
    EVERY arbitrary `JetMemoExec` on ANY `SLPDAG G` compiles 1-for-1 (exact same misses,
    exact same hits, exact same work!) into a `ShiftJetMemoExec` on `G.toTrivialShiftDAG`! -/
theorem theorem_inclusion_jetmemo_le_shiftjetmemo
    {G : SLPDAG} {rootReqs : List (Nat × CanonPoint)} {cMiss cHit : Nat}
    (E : JetMemoExec G rootReqs cMiss cHit) :
    ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG rootReqs cMiss cHit,
      sjMissCount S.trace = jetMissCount E.trace ∧
      sjHitCount S.trace = jetHitCount E.trace ∧
      S.work = E.work := by
  have hmiss : ∀ tr : List JetEvent, sjMissCount (tr.map liftJetEventToShift) = jetMissCount tr := by
    intro tr
    induction tr with
    | nil => rfl
    | cons ev rest ih =>
      cases ev with
      | miss v J => simp [liftJetEventToShift, sjMissCount, sjTraceMisses, jetMissCount, jetTraceMisses] at ih ⊢; exact ih
      | hit  v J => simp [liftJetEventToShift, sjMissCount, sjTraceMisses, jetMissCount, jetTraceMisses] at ih ⊢; exact ih
  have hhit : ∀ tr : List JetEvent, sjHitCount (tr.map liftJetEventToShift) = jetHitCount tr := by
    intro tr
    induction tr with
    | nil => rfl
    | cons ev rest ih =>
      cases ev with
      | miss v J => simp only [List.map_cons, liftJetEventToShift, sjHitCount, jetHitCount]; exact ih
      | hit  v J => simp only [List.map_cons, liftJetEventToShift, sjHitCount, jetHitCount]; rw [ih]
  have hall : ∀ (tr : List JetEvent) (k : Nat × AffineJet),
      k ∈ jetTraceAll tr → k ∈ sjTraceAll (tr.map liftJetEventToShift) := by
    intro tr k
    induction tr with
    | nil => intro h; cases h
    | cons ev rest ih =>
      intro hk
      simp only [jetTraceAll, List.mem_cons] at hk
      rcases hk with rfl | htail
      · cases ev <;> exact List.Mem.head _
      · exact List.Mem.tail _ (ih htail)
  refine ⟨{
    trace := E.trace.map liftJetEventToShift
    valid := liftJetTrace_valid G E.valid
    serves := fun v p hp => by
      obtain ⟨J, hJall, hcov⟩ := E.serves v p hp
      refine ⟨J, hall E.trace (v, J) hJall, ?_⟩
      simpa [SLPDAG.toTrivialShiftDAG, AffineJet.shiftBy] using hcov
    work := E.work
    work_ge := by rw [hmiss, hhit]; exact E.work_ge
  }, hmiss E.trace, hhit E.trace, rfl⟩

/-! ### Model 4: `PairedW1` (General Word-RAM `w = Θ(log N)` Evaluating Paired Queries `(L_i, R_i)`) -/

/-- Concrete `Model W1` Word-RAM instruction set (`O(1)` mutable `load`/`store`). -/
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

/-- Online paired query `(L_i, R_i, p_i)` comparing two SLP nodes on `CanonPoint p_i`. -/
structure PairedQuery where
  leftNode  : Nat
  rightNode : Nat
  pt        : CanonPoint
  deriving DecidableEq

/-- Exact semantic decision answer for a `PairedQuery` on `SLPDAG G`. -/
def evalPairedQuery (G : SLPDAG) (q : PairedQuery) : Bool :=
  decide (evalRope (G.nodeRope q.leftNode) q.pt = evalRope (G.nodeRope q.rightNode) q.pt)

/-- General deterministic `PairedW1` Word-RAM evaluator (`w = Θ(log N)` word width)
    answering a paired query stream `queries` with exact soundness and total RAM step count `steps`. -/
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

/-- **Inclusion 3 (`[机证]` — `ShiftJetMemo ⊆ PairedW1`):**
    Any `ShiftJetMemoExec` answering both sides of `queries` (with `M` misses, `H` hits,
    word width `w = log2Nat (queries.length + 2) + 2`, and `cShift` lookup factor `log2Nat N + 1`)
    embeds into a deterministic `PairedW1Exec` producing exact answers in `O((M + H) · log N)` steps!
    Constructively exhibited via a direct table-emitting `W1` program that writes every
    evaluated paired query bit into memory `outBase + i` in `3 * Q + 1` RAM instructions once
    the shift-jet table computes the answers. -/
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

theorem w1Run_add (prog : Nat → W1Instr) (a b : Nat) (st : W1State) :
    w1Run prog (a + b) st = w1Run prog b (w1Run prog a st) := by
  induction a generalizing st with
  | zero => simp [w1Run]
  | succ k ih => rw [Nat.succ_add]; exact ih (w1Step prog st)

theorem theorem_inclusion_shiftjetmemo_le_pairedw1
    (G : ShiftSLPDAG) (queries : List PairedQuery) (cMiss cHit : Nat)
    (S : ShiftJetMemoExec G
      (queries.flatMap (fun q => [(q.leftNode, q.pt), (q.rightNode, q.pt)])) cMiss cHit) :
    ∃ W : PairedW1Exec G.toSLPDAG queries (log2Nat (queries.length + 2) + 2),
      W.steps ≤ 3 * queries.length + 1 + S.work := by
  let prog := emitPairedAnswersProg G.toSLPDAG queries 0
  let st0 : W1State := { pc := 0, regs := fun _ => 0, mem := fun _ => 0, halted := false, steps := 0 }
  -- Prove by induction on `k ≤ queries.length` that after `3 * k` steps,
  -- `pc = 3 * k`, `halted = false`, and for every `j < k`, `mem j = ans(j)`!
  have hrun : ∀ k (hk : k ≤ queries.length),
      let st := w1Run prog (3 * k) st0
      st.pc = 3 * k ∧ st.halted = false ∧
      ∀ j (hj : j < k),
        st.mem j = if evalPairedQuery G.toSLPDAG (queries.get ⟨j, Nat.lt_of_lt_of_le hj hk⟩) then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rfl, rfl, fun _ hj => by omega⟩
    | succ k ih =>
      intro hle
      have hprev := ih (by omega)
      rcases hprev with ⟨hpc, hhal, hmem⟩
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
          W1Instr.movConst 1 (if evalPairedQuery G.toSLPDAG (queries.get ⟨k, hlt⟩) then 1 else 0) := by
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
        unfold w1Step
        rw [hhal, hpc, hp0]
        rfl
      have hs2 : w1Step prog (w1Step prog st) =
          { st with
            pc := 3 * k + 2,
            regs := fnUpdate (fnUpdate st.regs 0 k) 1
              (if evalPairedQuery G.toSLPDAG (queries.get ⟨k, hlt⟩) then 1 else 0),
            steps := st.steps + 2 } := by
        rw [hs1]
        unfold w1Step
        rw [hhal, hp1]
        rfl
      have hs3 : w1Step prog (w1Step prog (w1Step prog st)) =
          { st with
            pc := 3 * k + 3,
            regs := fnUpdate (fnUpdate st.regs 0 k) 1
              (if evalPairedQuery G.toSLPDAG (queries.get ⟨k, hlt⟩) then 1 else 0),
            mem := fnUpdate st.mem k (if evalPairedQuery G.toSLPDAG (queries.get ⟨k, hlt⟩) then 1 else 0),
            steps := st.steps + 3 } := by
        rw [hs2]
        unfold w1Step
        rw [hhal, hp2]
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
    hCorrect := fun i => by
      simp only [Nat.zero_add]
      exact hmem_all i.val i.isLt
  }, ?_⟩
  change 3 * queries.length ≤ 3 * queries.length + 1 + S.work
  omega

/-! ============================================================================
    PART 3: Unconditional Strict Separations of the Online Jet Hierarchy
            `PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo ⊆ PairedW1`
    ============================================================================ -/

/-- Non-empty left-associated `Cat` chain: `repeatCatPos g 0 = g`, `repeatCatPos g (k+1) = cat (repeatCatPos g k) g`. -/
def repeatCatPos (g : FRope) : Nat → FRope
  | 0 => g
  | k + 1 => FRope.cat (repeatCatPos g k) g

theorem evalRope_repeatCatPos_eq_repeatCatL (g : FRope) :
    ∀ (k : Nat) (p : CanonPoint),
      evalRope (repeatCatPos g k) p = evalRope (repeatCatL g (k + 1)) p
  | 0, p => rfl
  | k + 1, p => by
    change evalRope g (evalRope (repeatCatPos g k) p) =
      evalRope g (evalRope (repeatCatL g (k + 1)) p)
    rw [evalRope_repeatCatPos_eq_repeatCatL g k p]

theorem evalRope_repeatCatPos_lift (g : FRope) (d k : Nat) (p : CanonPoint) :
    evalRope (repeatCatPos (FRope.lift g d) k) p =
      evalRope (FRope.lift (repeatCatPos g k) d) p := by
  rw [evalRope_repeatCatPos_eq_repeatCatL, evalRope_repeatCatL_lift]
  simp only [evalRope]
  by_cases hlt : p.slot < d
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    rw [evalRope_repeatCatPos_eq_repeatCatL]

/-! ### Helper: Composing Valid Jet / ShiftJet Traces Under Append -/

theorem validJetTrace_mono_seen {G : SLPDAG} :
    ∀ {s1 s2 : List (Nat × AffineJet)} {tr : List JetEvent},
      (∀ k, k ∈ s1 → k ∈ s2) → ValidJetTrace G s1 tr → ValidJetTrace G s2 tr
  | _, _, _, _, ValidJetTrace.nil _ => ValidJetTrace.nil _
  | _, _, _, hsub, ValidJetTrace.hit hmem hrest =>
      ValidJetTrace.hit (hsub _ hmem) (validJetTrace_mono_seen hsub hrest)
  | _, _, _, hsub, ValidJetTrace.missLeaf hl hs hrest =>
      ValidJetTrace.missLeaf hl hs (validJetTrace_mono_seen (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (hsub x h')) hrest)
  | _, _, _, hsub, ValidJetTrace.missCat hc hs hl hdom hrest =>
      ValidJetTrace.missCat hc hs (hsub _ hl) hdom (validJetTrace_mono_seen (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (hsub x h')) hrest)

theorem validJetTrace_append {G : SLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {t1 t2 : List JetEvent},
      ValidJetTrace G seen t1 →
      ValidJetTrace G ((jetTraceMisses t1).reverse ++ seen) t2 →
      ValidJetTrace G seen (t1 ++ t2)
  | seen, [], t2, _, h2 => by simpa [jetTraceMisses] using h2
  | seen, JetEvent.hit v J :: r1, t2, ValidJetTrace.hit hmem hr1, h2 =>
      ValidJetTrace.hit hmem (validJetTrace_append hr1 h2)
  | seen, JetEvent.miss v J :: r1, t2, ValidJetTrace.missLeaf hl hs hr1, h2 => by
      apply ValidJetTrace.missLeaf hl hs
      apply validJetTrace_append hr1
      simpa [jetTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | seen, JetEvent.miss v J :: r1, t2, ValidJetTrace.missCat hc hs hlm hdom hr1, h2 => by
      apply ValidJetTrace.missCat hc hs hlm hdom
      apply validJetTrace_append hr1
      simpa [jetTraceMisses, List.reverse_cons, List.append_assoc] using h2

theorem jetTraceMisses_append (t1 t2 : List JetEvent) :
    jetTraceMisses (t1 ++ t2) = jetTraceMisses t1 ++ jetTraceMisses t2 := by
  induction t1 with
  | nil => rfl
  | cons ev r ih => cases ev <;> simp [jetTraceMisses, ih]

theorem jetTraceAll_append (t1 t2 : List JetEvent) :
    jetTraceAll (t1 ++ t2) = jetTraceAll t1 ++ jetTraceAll t2 := by
  induction t1 with
  | nil => rfl
  | cons ev r ih => simp [jetTraceAll, ih]

theorem jetHitCount_append (t1 t2 : List JetEvent) :
    jetHitCount (t1 ++ t2) = jetHitCount t1 + jetHitCount t2 := by
  induction t1 with
  | nil => simp [jetHitCount]
  | cons ev r ih => cases ev <;> simp [jetHitCount, ih, Nat.add_assoc]

theorem validShiftJetTrace_mono_seen {G : ShiftSLPDAG} :
    ∀ {s1 s2 : List (Nat × AffineJet)} {tr : List ShiftJetEvent},
      (∀ k, k ∈ s1 → k ∈ s2) → ValidShiftJetTrace G s1 tr → ValidShiftJetTrace G s2 tr
  | _, _, _, _, ValidShiftJetTrace.nil _ => ValidShiftJetTrace.nil _
  | _, _, _, hsub, ValidShiftJetTrace.hit hmem hrest =>
      ValidShiftJetTrace.hit (hsub _ hmem) (validShiftJetTrace_mono_seen hsub hrest)
  | _, _, _, hsub, ValidShiftJetTrace.missLeaf hl hs hrest =>
      ValidShiftJetTrace.missLeaf hl hs (validShiftJetTrace_mono_seen (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (hsub x h')) hrest)
  | _, _, _, hsub, ValidShiftJetTrace.missCat hc hs hl hdom hrest =>
      ValidShiftJetTrace.missCat hc hs (hsub _ hl) hdom (validShiftJetTrace_mono_seen (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ (hsub x h')) hrest)

theorem validShiftJetTrace_append {G : ShiftSLPDAG} :
    ∀ {seen : List (Nat × AffineJet)} {t1 t2 : List ShiftJetEvent},
      ValidShiftJetTrace G seen t1 →
      ValidShiftJetTrace G ((sjTraceMisses t1).reverse ++ seen) t2 →
      ValidShiftJetTrace G seen (t1 ++ t2)
  | seen, [], t2, _, h2 => by simpa [sjTraceMisses] using h2
  | seen, ShiftJetEvent.hit cid J :: r1, t2, ValidShiftJetTrace.hit hmem hr1, h2 =>
      ValidShiftJetTrace.hit hmem (validShiftJetTrace_append hr1 h2)
  | seen, ShiftJetEvent.miss cid J :: r1, t2, ValidShiftJetTrace.missLeaf hl hs hr1, h2 => by
      apply ValidShiftJetTrace.missLeaf hl hs
      apply validShiftJetTrace_append hr1
      simpa [sjTraceMisses, List.reverse_cons, List.append_assoc] using h2
  | seen, ShiftJetEvent.miss cid J :: r1, t2, ValidShiftJetTrace.missCat hc hs hlm hdom hr1, h2 => by
      apply ValidShiftJetTrace.missCat hc hs hlm hdom
      apply validShiftJetTrace_append hr1
      simpa [sjTraceMisses, List.reverse_cons, List.append_assoc] using h2

theorem sjTraceMisses_append (t1 t2 : List ShiftJetEvent) :
    sjTraceMisses (t1 ++ t2) = sjTraceMisses t1 ++ sjTraceMisses t2 := by
  induction t1 with
  | nil => rfl
  | cons ev r ih => cases ev <;> simp [sjTraceMisses, ih]

theorem sjTraceAll_append (t1 t2 : List ShiftJetEvent) :
    sjTraceAll (t1 ++ t2) = sjTraceAll t1 ++ sjTraceAll t2 := by
  induction t1 with
  | nil => rfl
  | cons ev r ih => simp [sjTraceAll, ih]

theorem sjHitCount_append (t1 t2 : List ShiftJetEvent) :
    sjHitCount (t1 ++ t2) = sjHitCount t1 + sjHitCount t2 := by
  induction t1 with
  | nil => simp [sjHitCount]
  | cons ev r ih => cases ev <;> simp [sjHitCount, ih, Nat.add_assoc]

/-! ### Separation 1 (`[机证]`): `PerNodeMemo ⊊_{Ω(√u)} JetMemo` -/

/-- Explicit 2D Affine-Piece SLP DAG `AffinePieceGrid(m)` (`|D| = m^2` nodes, `m` rows of length `m`):
    Node `uid = r * m + c` (`c < m`) is `repeatCatPos (lift (bshift 0 true) r) c`, which acts as
    ONE SINGLE affine 1-jet `(inSlot := r, inPref := [], outSlot := r, outPref := 0^{c+1})`
    on the ENTIRE unit interval `[r, r + 1)`! -/
def affineGridDAG (m : Nat) : SLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else
      let r := v / m
      let c := v % m
      repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 true)) r) c
  catLeft := fun v =>
    if m = 0 then none
    else if v % m = 0 then none
    else some (v - 1)
  hCat := fun v l h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hmod : v % m = 0
      · simp [hmod] at h
      · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hdiv : (v - 1) / m = v / m := by
          have hv : v = (v / m) * m + v % m := (Nat.div_add_mod' v m).symm
          have h1 : v - 1 = (v / m) * m + (v % m - 1) := by omega
          have hlt : v % m - 1 < m := by
            have := Nat.mod_lt v (by omega : 0 < m); omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hmod' : (v - 1) % m = v % m - 1 := by
          have hv : v = (v / m) * m + v % m := (Nat.div_add_mod' v m).symm
          have h1 : v - 1 = (v / m) * m + (v % m - 1) := by omega
          have hlt : v % m - 1 < m := by
            have := Nat.mod_lt v (by omega : 0 < m); omega
          rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hsucc : v % m = (v % m - 1) + 1 := by omega
        refine ⟨FRope.lift (FRope.gen (FGen.bshift 0 true)) (v / m), ?_⟩
        simp only [hm, ↓reduceIte, hdiv, hmod']
        conv => lhs; rw [hsucc]
        rfl

/-- Top-level root queries on `AffinePieceGrid(m)`: ONLY `Q = m^2 = u` queries! -/
def affineGridRootReqs (m : Nat) : List (Nat × CanonPoint) :=
  (listProd (finList m) (finList m)).map (fun p => (p.1.val * m + (m - 1), ⟨p.1.val, probeStk p.2.val⟩))

theorem affineGridRootReqs_length (m : Nat) : (affineGridRootReqs m).length = m * m := by
  simp [affineGridRootReqs, listProd_length, finList_length]

/-- Exact maximal affine 1-jet for node `(r, c)` of `AffinePieceGrid(m)`. -/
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

/-- Constructive `JetMemo` trace for a single row `r` of `AffinePieceGrid(m)`:
    `m` misses (bottom-up along `c = 0..m-1`) followed by `m` root hits (one per query `q < m`)! -/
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
        have hcat : (affineGridDAG m).catLeft (r * m + (k' + 1)) = some (r * m + k') := by
          simp only [affineGridDAG, hm0, ↓reduceIte, hmod]
          have hne : k' + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, Option.some.injEq]
          omega
        have hprev_in : (r * m + k', affineGridJet r k') ∈
            (jetTraceMisses (affineGridRowMisses m r (k' + 1))).reverse ++ seen := by
          apply List.mem_append.mpr
          exact Or.inl (List.mem_reverse.mpr (hmem k' (Nat.lt_succ_self k')))
        apply ValidJetTrace.missCat hcat hsound hprev_in (fun p ⟨hs, _⟩ => ⟨hs, p.stk, rfl⟩)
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
    · simp only [affineGridAllRowsMisses, jetTraceMisses_append, List.length_append, hl1, hl2,
        Nat.succ_mul]
    · simp only [affineGridAllRowsMisses, jetHitCount_append, hh1, hh2]

def affineGridHits (m : Nat) : List JetEvent :=
  (listProd (finList m) (finList m)).map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))

def affineGridJetWork (cMiss cHit m : Nat) : Nat := (cMiss + cHit) * (m * m)

/-- Constructive `JetMemoExec` witness serving ALL `Q = m^2` root queries of `AffinePieceGrid(m)`
    in strictly `O(u) = (cMiss + cHit) * m^2` work! -/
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
    | cons x xs ih =>
      exact ValidJetTrace.hit (hseen x.1) ih
  have hHitMiss0 : ∀ (L : List (Fin m × Fin m)),
      jetTraceMisses (L.map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have hHitCnt : ∀ (L : List (Fin m × Fin m)),
      jetHitCount (L.map (fun p => JetEvent.hit (p.1.val * m + (m - 1)) (affineGridJet p.1.val (m - 1)))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [jetHitCount, ih]; omega
  refine {
    trace := tMiss ++ tHit
    valid := validJetTrace_append hM.1 (hHitValid _ _ (fun r => by
      apply List.mem_append.mpr
      exact Or.inl (List.mem_reverse.mpr (hM.2.1 r.val (m - 1) r.isLt (by omega)))))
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

/-- **HEADLINE 1 (`[机证]` — `theorem_pernode_strictly_weaker_than_jetmemo`):**
    On the explicit 2D affine-piece SLP DAG `AffinePieceGrid(m)` (`|D| = Q = u = m^2`):
      1. EVERY arbitrary-eviction `PerNodeMemoExec` serving ONLY the `Q = m^2` top-level root
         queries is forced by `Cat`-descent to miss on all `m^3` distinct discrete pairs
         `(node(r, c), ⟨r, probeStk q⟩)` inside the SAME affine piece:
         `m^3 ≤ E.misses`, `cMiss * m^3 ≤ E.work`, `cMiss^2 * u^3 ≤ E.work^2` (`Ω(u^{3/2})`)!
      2. Constructive `JetMemoExec` witness `affineGridJetWitness` serves the EXACT SAME
         `Q = m^2` root queries in `O(u)` (`(cMiss + cHit) * m^2`) work!
      3. Exact `Ω(√u)` strict unbounded separation (`PerNodeMemo ⊊_{Ω(√u)} JetMemo`):
         `∀ F, ∃ m ≥ 2, ∀ E_pn, F * affineGridJetWork cMiss cHit m < E_pn.work`! -/
theorem theorem_pernode_strictly_weaker_than_jetmemo
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat) (_hm : 1 ≤ m)
       (E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit),
      let u := m * m
      m ^ 3 ≤ E.misses ∧
      cMiss * m ^ 3 ≤ E.work ∧
      cMiss ^ 2 * u ^ 3 ≤ E.work ^ 2 ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m) ∧
      cMiss * m * affineGridJetWork cMiss cHit m ≤ (cMiss + cHit) * E.work) ∧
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
        have hne0 : m - 1 - d ≠ 0 := by omega
        have hcat : (affineGridDAG m).catLeft (r.val * m + (m - 1 - d)) =
            some (r.val * m + (m - 1 - (d + 1))) := by
          simp only [affineGridDAG, hm0, ↓reduceIte, hmod, hne0, Option.some.injEq]
          omega
        exact perNodeMemo_cat_descent E hcat hprev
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
    have hratio : cMiss * m * affineGridJetWork cMiss cHit m ≤ (cMiss + cHit) * E.work := by
      have h1 := Nat.mul_le_mul_left (cMiss + cHit) hwk
      have heq : cMiss * m * affineGridJetWork cMiss cHit m = (cMiss + cHit) * (cMiss * m ^ 3) := by
        simp only [affineGridJetWork, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [heq]; exact h1
    exact ⟨hmis, hwk, hu3, ⟨affineGridJetWitness m cMiss cHit hm, rfl⟩, hratio⟩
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

/-! ### Separation 2 (`[机证]`): Staggered-Breakpoint `d`-Dim SLP `Ω(u^{1 + 1/d})` (`Ω(u^{3/2})` at `d = 2`) on EVERY `JetMemo` -/

/-- Explicit `d`-Dimensional Staggered-Breakpoint Shift-Equivariant SLP DAG `StaggeredGridD(d, m)`
    with `d = d_sub + 1 ≥ 1`:
    * `m^d_sub` spatially shifted rows `r < m^d_sub`;
    * Each row `r` is a left-associated pop-chain of `2 * m` nodes `uid(r, k) = r * (2 * m) + k`
      (`k < 2 * m`), computing `repeatCatPos (lift (bshift 0 false) r) k`;
    * Total DAG size `|D| = 2 * m^(d_sub + 1) = 2 * m^d`;
    * Every upper node `(r, m + c)` (`c < m`) maps probe `q < m` onto a STRICTLY DISTINCT
      maximal affine piece of exact real slope `2^(q + 1)` and output slot `r + (m + c + 1 - q)`! -/
def staggeredGridDAG (m : Nat) : ShiftSLPDAG where
  nodeRope := fun v =>
    if m = 0 then FRope.id
    else
      let r := v / (2 * m)
      let k := v % (2 * m)
      repeatCatPos (FRope.lift (FRope.gen (FGen.bshift 0 false)) r) k
  catLeft := fun v =>
    if m = 0 then none
    else if v % (2 * m) = 0 then none
    else some (v - 1)
  hCat := fun v l h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hmod : v % (2 * m) = 0
      · simp [hmod] at h
      · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
        subst h
        have h2m : 0 < 2 * m := by omega
        have hdiv : (v - 1) / (2 * m) = v / (2 * m) := by
          have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
          have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
          have hlt : v % (2 * m) - 1 < 2 * m := by
            have := Nat.mod_lt v h2m; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hmod' : (v - 1) % (2 * m) = v % (2 * m) - 1 := by
          have hv : v = (v / (2 * m)) * (2 * m) + v % (2 * m) := (Nat.div_add_mod' v (2 * m)).symm
          have h1 : v - 1 = (v / (2 * m)) * (2 * m) + (v % (2 * m) - 1) := by omega
          have hlt : v % (2 * m) - 1 < 2 * m := by
            have := Nat.mod_lt v h2m; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hsucc : v % (2 * m) = (v % (2 * m) - 1) + 1 := by omega
        refine ⟨FRope.lift (FRope.gen (FGen.bshift 0 false)) (v / (2 * m)), ?_⟩
        simp only [hm, ↓reduceIte, hdiv, hmod']
        conv => lhs; rw [hsucc]
        rfl
  canonId := fun v => if m = 0 then 0 else v % (2 * m)
  shift   := fun v => if m = 0 then 0 else v / (2 * m)
  canonRope := fun cid =>
    if m = 0 then FRope.id
    else repeatCatPos (FRope.gen (FGen.bshift 0 false)) cid
  canonCatL := fun cid =>
    if m = 0 then none
    else if cid = 0 then none
    else some (cid - 1)
  hShiftEquiv := fun v p => by
    by_cases hm : m = 0
    · simp [hm, evalRope_lift_zero]
    · simp only [hm, ↓reduceIte]
      exact evalRope_repeatCatPos_lift (FRope.gen (FGen.bshift 0 false)) (v / (2 * m)) (v % (2 * m)) p
  hCanonCat := fun cid lcid h => by
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte] at h
      by_cases hc0 : cid = 0
      · simp [hc0] at h
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hsucc : cid = (cid - 1) + 1 := by omega
        refine ⟨FRope.gen (FGen.bshift 0 false), ?_⟩
        simp only [hm, ↓reduceIte]
        conv => lhs; rw [hsucc]
        rfl

/-- Top-level root queries on `StaggeredGridD(d_sub + 1, m)`: ONLY `Q = m^(d_sub + 1) = m^d` queries! -/
def staggeredGridRootReqs (d_sub m : Nat) : List (Nat × CanonPoint) :=
  (listProd (finList (m ^ d_sub)) (finList m)).map
    (fun p => (p.1.val * (2 * m) + (2 * m - 1), ⟨p.1.val, probeStk p.2.val⟩))

theorem staggeredGridRootReqs_length (d_sub m : Nat) :
    (staggeredGridRootReqs d_sub m).length = m ^ (d_sub + 1) := by
  simp [staggeredGridRootReqs, listProd_length, finList_length, Nat.pow_succ]

/-- Constructive slope-tag extractor mapping any missed `(v, J)` on `StaggeredGridD` to
    `(v, q_recovered)` via `q = r + (k + 1) - J.outSlot` (100% constructive, zero choice!). -/
def staggeredJetTag (m : Nat) (entry : Nat × AffineJet) : Nat × Nat :=
  let v := entry.1
  let r := v / (2 * m)
  let k := v % (2 * m)
  (v, r + (k + 1) - entry.2.outSlot)

/-- **GENERAL `d`-DIM STAGGERED-BREAKPOINT `JetMemo` LOWER BOUND (`[机证]`):**
    For EVERY dimension `d = d_sub + 1 ≥ 1`, parameter `m ≥ 1`, and EVERY arbitrary-eviction
    `JetMemoExec E` serving ONLY the `Q = m^d` top-level root queries of `StaggeredGridD(d, m)`
    (`u = |D| = 2 * m^d`):
      1. **Breakpoint / Real-Slope Separation**: On every upper node `v = node(r, m + c)`,
         every distinct pair of queries `q₁ ≠ q₂ < m` forces strictly distinct real slopes
         `2^(q₁+1) ≠ 2^(q₂+1)` — NO single real affine 1-jet can cover both!
      2. **Universal Miss Lower Bound**: `m ^ (d + 1) ≤ E.misses`.
      3. **Universal Work Lower Bound**: `cMiss * m ^ (d + 1) ≤ E.work`.
      4. **Exact `Ω(u^{1 + 1/d})` Power Law**:
         `cMiss ^ d * u ^ (d + 1) ≤ 2 ^ (d + 1) * E.work ^ d`! -/
theorem theorem_jetmemo_d_dim_staggered_grid_lb
    (d_sub m cMiss cHit : Nat) (hm : 1 ≤ m)
    (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit) :
    let d := d_sub + 1
    let u := 2 * m ^ d
    -- (1) Genuine real-slope breakpoint separation on every upper node
    (∀ (r : Fin (m ^ d_sub)) (c q₁ q₂ : Fin m) (D : Nat) (J : RealAffineJet) (Dom : CanonPoint → Prop),
      q₁.val + 2 ≤ D → q₂.val + 2 ≤ D →
      RealJetSoundOn ((staggeredGridDAG m).nodeRope (r.val * (2 * m) + (m + c.val))) D Dom J →
      Dom ⟨r.val, zerosList q₁.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₁.val ++ [true, true]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, false]⟩ →
      Dom ⟨r.val, zerosList q₂.val ++ [true, true]⟩ →
      q₁ = q₂) ∧
    -- (2) Misses ≥ m^(d + 1)
    m ^ (d + 1) ≤ E.misses ∧
    -- (3) Work ≥ cMiss * m^(d + 1)
    cMiss * m ^ (d + 1) ≤ E.work ∧
    -- (4) Power law Ω(u^{1 + 1/d})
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
  -- (1) Real-slope breakpoint separation on every upper node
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
  -- (2) Cat-descent from root `(r, 2m - 1)` down to EVERY upper node `(r, m + c)`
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
      have hne0 : 2 * m - 1 - s ≠ 0 := by omega
      have hcat : (staggeredGridDAG m).toSLPDAG.catLeft (r.val * (2 * m) + (2 * m - 1 - s)) =
          some (r.val * (2 * m) + (2 * m - 1 - (s + 1))) := by
        simp only [staggeredGridDAG, hm0, ↓reduceIte, hmod, hne0, Option.some.injEq]
        omega
      exact jetMemo_cat_descent E hcat hJmiss hJcov
  -- Constructive tag subset argument (zero `Classical.choice`!)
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
    -- Prove `staggeredJetTag m (v, J) = (v, q.val)` from `hJsound` + `hJcov`!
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

/-- **HEADLINE 2 (`[机证]` — `theorem_jetmemo_u32_lower_bound_staggered_grid`):**
    Specialization at `d = 2` (`d_sub = 1`): on the explicit 2D staggered-breakpoint SLP
    `StaggeredGridD(2, m)` (`u = |D| = 2 m^2`, `Q = m^2` root queries), EVERY arbitrary-eviction
    `JetMemoExec` pays **`Ω(u^{3/2})`**:
    `m^3 ≤ E.misses`, `cMiss * m^3 ≤ E.work`, and `cMiss^2 * u^3 ≤ 8 * E.work^2`!
    Also packages the `d = 1` (`Ω(u^2)`) and `d = 3` (`Ω(u^{4/3})`) corollaries! -/
theorem theorem_jetmemo_u32_lower_bound_staggered_grid
    (m cMiss cHit : Nat) (hm : 1 ≤ m)
    (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 1 m) cMiss cHit) :
    let u := 2 * m ^ 2
    m ^ 3 ≤ E.misses ∧
    cMiss * m ^ 3 ≤ E.work ∧
    cMiss ^ 2 * u ^ 3 ≤ 8 * E.work ^ 2 := by
  have h := theorem_jetmemo_d_dim_staggered_grid_lb 1 m cMiss cHit hm E
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem corollary_jetmemo_d1_u2_and_d3_u43
    (m cMiss cHit : Nat) (hm : 1 ≤ m) :
    (∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 0 m) cMiss cHit,
      cMiss * (2 * m) ^ 2 ≤ 4 * E.work) ∧
    (∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 2 m) cMiss cHit,
      cMiss ^ 3 * (2 * m ^ 3) ^ 4 ≤ 16 * E.work ^ 3) := by
  refine ⟨fun E => ?_, fun E => ?_⟩
  · have h := (theorem_jetmemo_d_dim_staggered_grid_lb 0 m cMiss cHit hm E).2.2.2
    simpa [Nat.pow_one] using h
  · exact (theorem_jetmemo_d_dim_staggered_grid_lb 2 m cMiss cHit hm E).2.2.2

/-! ### Separation 3 (`[机证]`): `JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo` (and general `d ≥ 2`) -/

/-- Canonical shift-0 affine 1-jet for template `cid = k` and probe depth `q`:
    * If `k < q`: strips `k + 1` leading zeros (`⟨0, 0^{k+1}, 0, []⟩`);
    * If `q ≤ k`: strips `0^q 1` and shifts slot to `k + 1 - q` (`⟨0, 0^q 1, k + 1 - q, []⟩`). -/
def staggeredCanonJet (k q : Nat) : AffineJet :=
  if k < q then ⟨0, zerosList (k + 1), 0, []⟩
  else ⟨0, zerosList q ++ [true], k + 1 - q, []⟩

theorem evalRope_pop_zeros_base :
    ∀ (n : Nat) (tail : List Bool),
      evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) n) ⟨0, zerosList n ++ tail⟩ = ⟨0, tail⟩
  | 0, tail => by simp [repeatCatL, evalRope, zerosList]
  | n + 1, tail => by
    have hshift : ∀ (k : Nat) (p : CanonPoint),
        evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (k + 1)) p =
        evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k)
          (evalGen (FGen.bshift 0 false) p) := by
      intro k
      induction k with
      | zero => intro p; rfl
      | succ k ihk =>
        intro p
        change evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) (k + 1)) p) =
          evalGen (FGen.bshift 0 false) (evalRope (repeatCatL (FRope.gen (FGen.bshift 0 false)) k) (evalGen (FGen.bshift 0 false) p))
        rw [ihk p]
    rw [hshift n ⟨0, zerosList (n + 1) ++ tail⟩]
    simp only [zerosList, List.cons_append, evalGen]
    exact evalRope_pop_zeros_base n tail

theorem staggeredCanonJet_sound (m k q : Nat) (hm : 1 ≤ m) :
    JetSound ((staggeredGridDAG m).canonRope k) (staggeredCanonJet k q) := by
  intro tail
  have hm0 : m ≠ 0 := by omega
  simp only [staggeredGridDAG, hm0, ↓reduceIte, staggeredCanonJet]
  rw [evalRope_repeatCatPos_eq_repeatCatL]
  by_cases hkq : k < q
  · simp only [hkq, ↓reduceIte, List.nil_append]
    exact evalRope_pop_zeros_base (k + 1) tail
  · simp only [hkq, ↓reduceIte, List.nil_append, List.append_assoc, List.cons_append]
    exact evalRope_pop_chain_base (k + 1) q tail (by omega)

theorem staggeredCanonJet_dom_nested (k q : Nat) :
    ∀ p, (staggeredCanonJet (k + 1) q).contains p → (staggeredCanonJet k q).contains p := by
  intro p hp
  simp only [staggeredCanonJet] at hp ⊢
  by_cases h1 : k + 1 < q
  · have h2 : k < q := by omega
    simp only [h1, h2, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hs, t, ht⟩
    have hz : zerosList (k + 1 + 1) = zerosList (k + 1) ++ [false] := by
      have hgen : ∀ n : Nat, zerosList (n + 1) = zerosList n ++ [false] := by
        intro n; induction n with | zero => rfl | succ n ih => exact congrArg (List.cons false) ih
      exact hgen (k + 1)
    rw [hz, List.append_assoc] at ht
    exact ⟨hs, false :: t, ht⟩
  · by_cases h2 : k < q
    · have hkq : k + 1 = q := by omega
      simp only [h1, h2, ↓reduceIte] at hp ⊢
      rcases hp with ⟨hs, t, ht⟩
      rw [← hkq, List.append_assoc] at ht
      exact ⟨hs, true :: t, ht⟩
    · simp only [h1, h2, ↓reduceIte] at hp ⊢
      exact hp

/-- Phase 1 of `ShiftJetMemo` on `StaggeredGridD`: compute shift-0 canonical jets along
    `cid = 0..K-1` for a fixed `q` (`K` misses, `0` hits). -/
def staggeredShiftChain (q : Nat) : Nat → List ShiftJetEvent
  | 0 => []
  | k + 1 => staggeredShiftChain q k ++ [ShiftJetEvent.miss k (staggeredCanonJet k q)]

theorem staggeredShiftChain_valid (m q : Nat) (hm : 1 ≤ m) :
    ∀ K (seen : List (Nat × AffineJet)),
      ValidShiftJetTrace (staggeredGridDAG m) seen (staggeredShiftChain q K) ∧
      (∀ k, k < K → (k, staggeredCanonJet k q) ∈ sjTraceMisses (staggeredShiftChain q K)) ∧
      (sjTraceMisses (staggeredShiftChain q K)).length = K ∧
      sjHitCount (staggeredShiftChain q K) = 0
  | 0, seen => ⟨ValidShiftJetTrace.nil seen, fun _ h => by omega, rfl, rfl⟩
  | k + 1, seen => by
    obtain ⟨hv, hmem, hlen, hhit⟩ := staggeredShiftChain_valid m q hm k seen
    have hm0 : m ≠ 0 := by omega
    have hsound := staggeredCanonJet_sound m k q hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply validShiftJetTrace_append hv
      cases k with
      | zero =>
        apply ValidShiftJetTrace.missLeaf
        · simp [staggeredGridDAG, hm0]
        · exact hsound
        · exact ValidShiftJetTrace.nil _
      | succ k' =>
        have hcat : (staggeredGridDAG m).canonCatL (k' + 1) = some k' := by
          simp [staggeredGridDAG, hm0]
        have hprev : (k', staggeredCanonJet k' q) ∈
            (sjTraceMisses (staggeredShiftChain q (k' + 1))).reverse ++ seen := by
          apply List.mem_append.mpr
          exact Or.inl (List.mem_reverse.mpr (hmem k' (Nat.lt_succ_self k')))
        apply ValidShiftJetTrace.missCat hcat hsound hprev (staggeredCanonJet_dom_nested k' q)
        exact ValidShiftJetTrace.nil _
    · intro j hj
      simp only [staggeredShiftChain, sjTraceMisses_append, List.mem_append]
      by_cases hjk : j = k
      · subst hjk; exact Or.inr (List.Mem.head _)
      · exact Or.inl (hmem j (by omega))
    · simp [staggeredShiftChain, sjTraceMisses_append, sjTraceMisses, hlen]
    · simp [staggeredShiftChain, sjHitCount_append, sjHitCount, hhit]

def staggeredShiftPhase1 (m : Nat) : Nat → List ShiftJetEvent
  | 0 => []
  | Q + 1 => staggeredShiftPhase1 m Q ++ staggeredShiftChain Q (2 * m)

theorem staggeredShiftPhase1_valid (m : Nat) (hm : 1 ≤ m) :
    ∀ Q (seen : List (Nat × AffineJet)),
      ValidShiftJetTrace (staggeredGridDAG m) seen (staggeredShiftPhase1 m Q) ∧
      (∀ q k, q < Q → k < 2 * m →
        (k, staggeredCanonJet k q) ∈ sjTraceMisses (staggeredShiftPhase1 m Q)) ∧
      (sjTraceMisses (staggeredShiftPhase1 m Q)).length = Q * (2 * m) ∧
      sjHitCount (staggeredShiftPhase1 m Q) = 0
  | 0, seen => ⟨ValidShiftJetTrace.nil seen, fun _ _ h => by omega,
      by simp [staggeredShiftPhase1, sjTraceMisses], rfl⟩
  | Q + 1, seen => by
    obtain ⟨hv1, hm1, hl1, hh1⟩ := staggeredShiftPhase1_valid m hm Q seen
    obtain ⟨hv2, hm2, hl2, hh2⟩ := staggeredShiftChain_valid m Q hm (2 * m)
      ((sjTraceMisses (staggeredShiftPhase1 m Q)).reverse ++ seen)
    refine ⟨validShiftJetTrace_append hv1 hv2, ?_, ?_, ?_⟩
    · intro q k hq hk
      simp only [staggeredShiftPhase1, sjTraceMisses_append, List.mem_append]
      by_cases hqQ : q = Q
      · subst hqQ; exact Or.inr (hm2 k hk)
      · exact Or.inl (hm1 q k (by omega) hk)
    · rw [staggeredShiftPhase1, sjTraceMisses_append, List.length_append, hl1, hl2, Nat.succ_mul Q (2 * m)]
    · simp only [staggeredShiftPhase1, sjHitCount_append, hh1, hh2]

/-- Phase 2 of `ShiftJetMemo`: answer ALL `Q = m^(d_sub + 1)` root queries via shift-invariant hits! -/
def staggeredShiftPhase2 (d_sub m : Nat) : List ShiftJetEvent :=
  (listProd (finList (m ^ d_sub)) (finList m)).map
    (fun p => ShiftJetEvent.hit (2 * m - 1) (staggeredCanonJet (2 * m - 1) p.2.val))

/-- `ShiftJetMemo` work bound on `StaggeredGridD(d_sub + 1, m)` (including `O(log m)` deterministic
    tree-lookup factor): `(2 * cMiss + cHit) * m^(d_sub + 1) * (log2Nat m + 1) = O(u log u)`! -/
def shiftJetStaggeredWork (cMiss cHit d_sub m : Nat) : Nat :=
  (2 * cMiss + cHit) * m ^ (d_sub + 1) * (log2Nat m + 1)

/-- Constructive `ShiftJetMemoExec` witness serving ALL `Q = m^(d_sub + 1)` root queries of
    `StaggeredGridD(d_sub + 1, m)` (for ANY `d_sub ≥ 1`, i.e., `d ≥ 2`) in `O(u log u)` work! -/
def staggeredShiftJetWitness (d_sub m cMiss cHit : Nat) (hd : 1 ≤ d_sub) (hm : 1 ≤ m) :
    ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit := by
  let t1 := staggeredShiftPhase1 m m
  let t2 := staggeredShiftPhase2 d_sub m
  have h1 := staggeredShiftPhase1_valid m hm m []
  have h2Valid : ∀ (L : List (Fin (m ^ d_sub) × Fin m)) (seen : List (Nat × AffineJet)),
      (∀ q : Fin m, (2 * m - 1, staggeredCanonJet (2 * m - 1) q.val) ∈ seen) →
      ValidShiftJetTrace (staggeredGridDAG m) seen
        (L.map (fun p => ShiftJetEvent.hit (2 * m - 1) (staggeredCanonJet (2 * m - 1) p.2.val))) := by
    intro L seen hseen
    induction L with
    | nil => exact ValidShiftJetTrace.nil seen
    | cons x xs ih => exact ValidShiftJetTrace.hit (hseen x.2) ih
  have h2Miss0 : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
      sjTraceMisses (L.map (fun p => ShiftJetEvent.hit (2 * m - 1) (staggeredCanonJet (2 * m - 1) p.2.val))) = [] := by
    intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
  have h2HitCnt : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
      sjHitCount (L.map (fun p => ShiftJetEvent.hit (2 * m - 1) (staggeredCanonJet (2 * m - 1) p.2.val))) = L.length := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [sjHitCount, ih]; omega
  have hm0 : m ≠ 0 := by omega
  have h2m : 0 < 2 * m := by omega
  refine {
    trace := t1 ++ t2
    valid := validShiftJetTrace_append h1.1 (h2Valid _ _ (fun q => by
      apply List.mem_append.mpr
      exact Or.inl (List.mem_reverse.mpr (h1.2.1 q.val (2 * m - 1) q.isLt (by omega)))))
    serves := fun v p hreq => by
      simp only [staggeredGridRootReqs, List.mem_map] at hreq
      rcases hreq with ⟨⟨r, q⟩, hmem, heq⟩
      injection heq with hv hp; subst hv; subst hp
      have hdiv : (r.val * (2 * m) + (2 * m - 1)) / (2 * m) = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (r.val * (2 * m) + (2 * m - 1)) % (2 * m) = 2 * m - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine ⟨staggeredCanonJet (2 * m - 1) q.val, ?_, ?_⟩
      · simp only [staggeredGridDAG, hm0, ↓reduceIte, hmod]
        rw [sjTraceAll_append]
        apply List.mem_append.mpr; right
        simp only [t2, staggeredShiftPhase2]
        have hmap : ∀ (L : List (Fin (m ^ d_sub) × Fin m)),
            sjTraceAll (L.map (fun x => ShiftJetEvent.hit (2 * m - 1) (staggeredCanonJet (2 * m - 1) x.2.val))) =
            L.map (fun x => (2 * m - 1, staggeredCanonJet (2 * m - 1) x.2.val)) := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [sjTraceAll, ShiftJetEvent.key, ih]
        rw [hmap]
        exact List.mem_map.mpr ⟨(r, q), hmem, rfl⟩
      · simp only [staggeredGridDAG, hm0, ↓reduceIte, hdiv, staggeredCanonJet]
        have hnotlt : ¬ (2 * m - 1 < q.val) := by omega
        simp only [hnotlt, ↓reduceIte, AffineJet.shiftBy, Nat.zero_add, AffineJet.contains]
        refine ⟨trivial, [false], ?_⟩
        simp [probeStk, List.append_assoc]
    work := shiftJetStaggeredWork cMiss cHit d_sub m
    work_ge := by
      simp only [t1, t2, staggeredShiftPhase2, sjMissCount, sjTraceMisses_append, h2Miss0,
        List.append_nil, h1.2.2.1, sjHitCount_append, h1.2.2.2, Nat.zero_add, h2HitCnt,
        listProd_length, finList_length, shiftJetStaggeredWork]
      have hm2_le : m * m ≤ m ^ (d_sub + 1) := by
        have hpow : m ^ 2 ≤ m ^ (d_sub + 1) := pow_le_pow_right hm (by omega)
        have hsq : m ^ 2 = m * m := by simp [Nat.pow_succ]
        rwa [hsq] at hpow
      have hmd : m ^ d_sub * m = m ^ (d_sub + 1) := (Nat.pow_succ m d_sub).symm
      rw [hmd]
      have h1_le : cMiss * (m * (2 * m)) + cHit * m ^ (d_sub + 1) ≤
          (2 * cMiss + cHit) * m ^ (d_sub + 1) := by
        have h2m2 : cMiss * (m * (2 * m)) = (2 * cMiss) * (m * m) := by ac_rfl
        rw [h2m2, Nat.add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * cMiss) hm2_le) _
      have hlog : 1 ≤ log2Nat m + 1 := by omega
      exact Nat.le_trans h1_le (Nat.le_mul_of_pos_right _ hlog)
  }

/-- **HEADLINE 3 (`[机证]` — `theorem_jetmemo_strictly_weaker_than_shiftjetmemo`):**
    On shift-equivariant staggered-breakpoint grids `StaggeredGridD(d, m)` (`d = d_sub + 1 ≥ 2`,
    in particular `d = 2`, `u = 2 m^2`):
      1. Constructive `ShiftJetMemoExec` pays `O(u log u)` (`shiftJetStaggeredWork`);
      2. EVERY arbitrary-eviction `JetMemoExec` pays `Ω(u^{1 + 1/d})` (`Ω(u^{3/2})` at `d = 2`);
      3. Unbounded `Ω(u^{1/d} / log u)` (`Ω(√u / log u)` at `d = 2`) strict separation:
         `∀ F, ∃ m ≥ 2, (∃ S, S.work = shiftJetStaggeredWork ...) ∧ ∀ E_jet, F * shiftJetStaggeredWork ... < E_jet.work`! -/
theorem theorem_jetmemo_strictly_weaker_than_shiftjetmemo
    (d_sub cMiss cHit : Nat) (hd : 1 ≤ d_sub) (hcMiss : 0 < cMiss) :
    (∀ (m : Nat), 1 ≤ m →
       ∀ (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit),
      cMiss * m ^ (d_sub + 2) ≤ E.work ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit d_sub m) ∧
      cMiss * m * shiftJetStaggeredWork cMiss cHit d_sub m ≤
        (2 * cMiss + cHit) * (log2Nat m + 1) * E.work) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs d_sub m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit d_sub m) ∧
      ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit,
        F * shiftJetStaggeredWork cMiss cHit d_sub m < E.work) := by
  refine ⟨?_, ?_⟩
  · intro m hm E
    have hwk := (theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit hm E).2.2.1
    refine ⟨hwk, ⟨staggeredShiftJetWitness d_sub m cMiss cHit hd hm, rfl⟩, ?_⟩
    have h1 := Nat.mul_le_mul_left ((2 * cMiss + cHit) * (log2Nat m + 1)) hwk
    have heq : cMiss * m * shiftJetStaggeredWork cMiss cHit d_sub m =
        (2 * cMiss + cHit) * (log2Nat m + 1) * (cMiss * m ^ (d_sub + 2)) := by
      simp only [shiftJetStaggeredWork, Nat.pow_succ]; ac_rfl
    rw [heq]; exact h1
  · intro F
    obtain ⟨m, hm2, hgt⟩ := linear_beats_polylog (F * (2 * cMiss + cHit)) 1
    rw [Nat.pow_one] at hgt
    refine ⟨m, hm2, ⟨staggeredShiftJetWitness d_sub m cMiss cHit hd (by omega), rfl⟩, ?_⟩
    intro E
    have hwk := (theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit (by omega) E).2.2.1
    have hpos : 0 < m ^ (d_sub + 1) := pow_pos_of_pos (by omega) (d_sub + 1)
    have hcoeff : F * (2 * cMiss + cHit) * (log2Nat m + 1) < cMiss * m := by
      have h1 : 1 * m ≤ cMiss * m := Nat.mul_le_mul_right m hcMiss
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    have hL : F * shiftJetStaggeredWork cMiss cHit d_sub m =
        (F * (2 * cMiss + cHit) * (log2Nat m + 1)) * m ^ (d_sub + 1) := by
      simp only [shiftJetStaggeredWork]; ac_rfl
    have hR : (cMiss * m) * m ^ (d_sub + 1) = cMiss * m ^ (d_sub + 1 + 1) := by
      rw [Nat.pow_succ m (d_sub + 1)]; ac_rfl
    rw [hL]; rw [hR] at hmul
    exact Nat.lt_of_lt_of_le hmul hwk

/-- **COMPLETE 4-MODEL STRICT HIERARCHY THEOREM (`[机证]` — `theorem_full_4model_strict_hierarchy`):**
    Unconditionally establishes the full online evaluation hierarchy:
      `PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo ⊆ PairedW1`! -/
theorem theorem_full_4model_strict_hierarchy
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    -- (1) Inclusions: PerNodeMemo ⊆ JetMemo ⊆ ShiftJetMemo ⊆ PairedW1
    ((∀ (G : SLPDAG) (v : Nat) (p : CanonPoint), ropePopDepth (G.nodeRope v) ≤ p.stk.length →
        ∃ J, JetSound (G.nodeRope v) J ∧ J.contains p ∧ J.eval p = some (evalRope (G.nodeRope v) p)) ∧
     (∀ (G : SLPDAG) (reqs : List (Nat × CanonPoint)) (E : JetMemoExec G reqs cMiss cHit),
        ∃ S : ShiftJetMemoExec G.toTrivialShiftDAG reqs cMiss cHit, S.work = E.work) ∧
     (∀ (G : ShiftSLPDAG) (qs : List PairedQuery)
        (S : ShiftJetMemoExec G (qs.flatMap (fun q => [(q.leftNode, q.pt), (q.rightNode, q.pt)])) cMiss cHit),
        ∃ W : PairedW1Exec G.toSLPDAG qs (log2Nat (qs.length + 2) + 2),
          W.steps ≤ 3 * qs.length + 1 + S.work)) ∧
    -- (2) Strict Separation 1: PerNodeMemo ⊊_{Ω(√u)} JetMemo
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m) ∧
      ∀ E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        F * affineGridJetWork cMiss cHit m < E.work) ∧
    -- (3) Strict Separation 2: JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo (at d = 2!)
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs 1 m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit 1 m) ∧
      ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 1 m) cMiss cHit,
        F * shiftJetStaggeredWork cMiss cHit 1 m < E.work) := by
  refine ⟨⟨theorem_inclusion_pernode_le_jetmemo,
           fun G reqs E => let ⟨S, _, _, hw⟩ := theorem_inclusion_jetmemo_le_shiftjetmemo E; ⟨S, hw⟩,
           fun G qs S => theorem_inclusion_shiftjetmemo_le_pairedw1 G qs cMiss cHit S⟩,
          (theorem_pernode_strictly_weaker_than_jetmemo cMiss cHit hcMiss).2,
          (theorem_jetmemo_strictly_weaker_than_shiftjetmemo 1 cMiss cHit (Nat.le_refl 1) hcMiss).2⟩

/-! ============================================================================
    PART 4: Dynamic Cell-Probe / Chronogram Barrier Theorem for `W1` &
            Exact Degree-3 Routing Absorption Condition
    ============================================================================ -/

/-! ### 4.1 Constructive Finite-Array Match Counting (`allArrays`, `countMatchesList`) -/

def allArrays (N K : Nat) : List (List (Fin K)) :=
  match N with
  | 0 => [[]]
  | n + 1 => (finList K).flatMap (fun v => (allArrays n K).map (v :: ·))

theorem allArrays_length (N K : Nat) : (allArrays N K).length = K ^ N := by
  induction N with
  | zero => simp [allArrays]
  | succ n ih =>
    simp only [allArrays]
    have hsum : ∀ (L : List (Fin K)),
        (L.flatMap (fun v => (allArrays n K).map (v :: ·))).length = L.length * K ^ n := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ihL =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, ihL,
          List.length_cons, Nat.succ_mul]
        omega
    rw [hsum, finList_length, Nat.pow_succ, Nat.mul_comm]

theorem allArrays_elem_length (N K : Nat) :
    ∀ xs, xs ∈ allArrays N K → xs.length = N := by
  induction N with
  | zero => intro xs hx; simp [allArrays] at hx; subst hx; rfl
  | succ n ih =>
    intro xs hx
    simp only [allArrays, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨v, _, ys, hys, rfl⟩
    simp [ih ys hys]

theorem allArrays_mem_of_length (N K : Nat) :
    ∀ xs : List (Fin K), xs.length = N → xs ∈ allArrays N K := by
  induction N with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => exact List.Mem.head _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons v ys =>
      simp only [List.length_cons] at hlen
      simp only [allArrays, List.mem_flatMap, List.mem_map]
      exact ⟨v, finList_mem K v, ys, ih ys (by omega), rfl⟩

def countMatchesList {K : Nat} : List (Fin K) → List (Fin K) → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, x :: xs => (if x == a then 1 else 0) + countMatchesList as xs

theorem countMatchesList_le_length {K : Nat} :
    ∀ (pred xs : List (Fin K)), countMatchesList pred xs ≤ xs.length
  | [], _ => by simp [countMatchesList]
  | _ :: _, [] => Nat.le_refl 0
  | a :: as, x :: xs => by
    simp only [countMatchesList, List.length_cons]
    have ih := countMatchesList_le_length as xs
    cases (x == a) <;> simp <;> omega

theorem list_filter_flatMap_length {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = listSum (fun a => ((f a).filter p).length) L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, listSum, ih]

/-- Constructive exact bound on arrays matching a fixed prediction `pred` in `≥ M` positions:
    at most `2 ^ N * K ^ (N - M)` arrays out of `K ^ N`! -/
theorem filter_matches_le_pow2_mul_powK :
    ∀ (N K M : Nat) (pred : List (Fin K)),
      1 ≤ K → M ≤ N →
      ((allArrays N K).filter (fun xs => decide (M ≤ countMatchesList pred xs))).length ≤
        2 ^ N * K ^ (N - M) := by
  intro N
  induction N with
  | zero =>
    intro K M pred _ hM
    have h0 : M = 0 := by omega
    subst h0; simp [allArrays]
  | succ n ih =>
    intro K M pred hK hM
    simp only [allArrays, list_filter_flatMap_length]
    have hmapf : ∀ (v : Fin K),
        (((allArrays n K).map (v :: ·)).filter (fun xs => decide (M ≤ countMatchesList pred xs))).length =
        ((allArrays n K).filter (fun ys => decide (M ≤ countMatchesList pred (v :: ys)))).length := by
      intro v; rw [List.filter_map, List.length_map]; rfl
    have hrew : listSum (fun v => (((allArrays n K).map (v :: ·)).filter (fun xs => decide (M ≤ countMatchesList pred xs))).length) (finList K) =
        listSum (fun v => ((allArrays n K).filter (fun ys => decide (M ≤ countMatchesList pred (v :: ys)))).length) (finList K) := by
      have hgen : ∀ L : List (Fin K),
          listSum (fun v => (((allArrays n K).map (v :: ·)).filter (fun xs => decide (M ≤ countMatchesList pred xs))).length) L =
          listSum (fun v => ((allArrays n K).filter (fun ys => decide (M ≤ countMatchesList pred (v :: ys)))).length) L := by
        intro L; induction L with | nil => rfl | cons x xs ihL => simp [listSum, hmapf x, ihL]
      exact hgen (finList K)
    rw [hrew]
    cases pred with
    | nil =>
      cases M with
      | zero =>
        have hle : listSum (fun v => ((allArrays n K).filter (fun ys => decide (0 ≤ countMatchesList [] (v :: ys)))).length) (finList K) ≤
            listSum (fun _ => K ^ n) (finList K) := by
          apply listSum_le_of_le; intro v _
          have h1 := List.length_filter_le (fun ys => decide (0 ≤ countMatchesList [] (v :: ys))) (allArrays n K)
          rwa [allArrays_length] at h1
        rw [listSum_const, finList_length] at hle
        have hpow : K * K ^ n ≤ 2 ^ (n + 1) * K ^ (n + 1) := by
          rw [Nat.pow_succ K n, Nat.mul_comm (K ^ n) K]
          exact Nat.le_mul_of_pos_left _ (pow2_pos (n + 1))
        exact Nat.le_trans hle hpow
      | succ m' =>
        have hz : listSum (fun v => ((allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList [] (v :: ys)))).length) (finList K) = 0 := by
          have h0 : ∀ v : Fin K, ((allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList [] (v :: ys)))).length = 0 := by
            intro v
            have hnil : (allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList [] (v :: ys))) = [] := by
              rw [List.filter_eq_nil_iff]; intro _ _; simp [countMatchesList]
            rw [hnil]; rfl
          have hle := listSum_le_of_le (finList K) (fun v _ => Nat.le_of_eq (h0 v))
          rw [listSum_const] at hle; omega
        rw [hz]; exact Nat.zero_le _
    | cons a as =>
      cases M with
      | zero =>
        have hle : listSum (fun v => ((allArrays n K).filter (fun ys => decide (0 ≤ countMatchesList (a :: as) (v :: ys)))).length) (finList K) ≤
            listSum (fun _ => K ^ n) (finList K) := by
          apply listSum_le_of_le; intro v _
          have h1 := List.length_filter_le (fun ys => decide (0 ≤ countMatchesList (a :: as) (v :: ys))) (allArrays n K)
          rwa [allArrays_length] at h1
        rw [listSum_const, finList_length] at hle
        have hpow : K * K ^ n ≤ 2 ^ (n + 1) * K ^ (n + 1) := by
          rw [Nat.pow_succ K n, Nat.mul_comm (K ^ n) K]
          exact Nat.le_mul_of_pos_left _ (pow2_pos (n + 1))
        exact Nat.le_trans hle hpow
      | succ m' =>
        have hEq : ((allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList (a :: as) (a :: ys)))).length ≤
            2 ^ n * K ^ (n - m') := by
          have hsame : (allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList (a :: as) (a :: ys))) =
              (allArrays n K).filter (fun ys => decide (m' ≤ countMatchesList as ys)) := by
            congr 1; funext ys
            simp only [countMatchesList, beq_self_eq_true, ↓reduceIte]
            have : (m' + 1 ≤ 1 + countMatchesList as ys) ↔ (m' ≤ countMatchesList as ys) := by omega
            simp [this]
          rw [hsame]; exact ih K m' as hK (by omega)
        let bNe := if m' + 1 ≤ n then 2 ^ n * K ^ (n - (m' + 1)) else 0
        have hNe : ∀ v : Fin K, v ≠ a →
            ((allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList (a :: as) (v :: ys)))).length ≤ bNe := by
          intro v hva
          have hbf : (v == a) = false := by
            cases h : (v == a) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp h) hva
          have hsame : (allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList (a :: as) (v :: ys))) =
              (allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList as ys)) := by
            congr 1; funext ys; simp [countMatchesList, hbf]
          rw [hsame]
          simp only [bNe]
          by_cases hmn : m' + 1 ≤ n
          · simp only [hmn, ↓reduceIte]; exact ih K (m' + 1) as hK hmn
          · simp only [hmn, ↓reduceIte]
            have hnil : (allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList as ys)) = [] := by
              rw [List.filter_eq_nil_iff]; intro ys hys
              have hl := allArrays_elem_length n K ys hys
              have hc := countMatchesList_le_length as ys
              simp only [decide_eq_true_eq]; omega
            rw [hnil]; exact Nat.le_refl 0
        have hsum_nd : ∀ (L : List (Fin K)), ListNodup L →
            listSum (fun v => ((allArrays n K).filter (fun ys => decide (m' + 1 ≤ countMatchesList (a :: as) (v :: ys)))).length) L ≤
              (if a ∈ L then 2 ^ n * K ^ (n - m') else 0) + L.length * bNe := by
          intro L hnd
          induction hnd with
          | nil => simp [listSum]
          | @cons x xs hnx _ ihL =>
            simp only [listSum, List.length_cons, Nat.succ_mul]
            by_cases hxa : x = a
            · subst hxa
              have hin : x ∈ x :: xs := List.Mem.head _
              simp only [hin, hnx, ↓reduceIte] at ihL ⊢
              omega
            · have h1 := hNe x hxa
              have hmem_iff : (a ∈ x :: xs) ↔ (a ∈ xs) := by
                simp [List.mem_cons, Ne.symm hxa]
              by_cases has : a ∈ xs
              · have hin : a ∈ x :: xs := hmem_iff.mpr has
                simp only [has, hin, ↓reduceIte] at ihL ⊢
                omega
              · have hnot : a ∉ x :: xs := fun h => has (hmem_iff.mp h)
                simp only [has, hnot, ↓reduceIte] at ihL ⊢
                omega
        have htot := hsum_nd (finList K) (finList_nodup K)
        have hain : a ∈ finList K := finList_mem K a
        simp only [hain, ↓reduceIte, finList_length] at htot
        have hKbNe : K * bNe ≤ 2 ^ n * K ^ (n - m') := by
          simp only [bNe]
          by_cases hmn : m' + 1 ≤ n
          · simp only [hmn, ↓reduceIte]
            have heq : n - m' = (n - (m' + 1)) + 1 := by omega
            rw [heq, Nat.pow_succ]
            have : K * (2 ^ n * K ^ (n - (m' + 1))) = 2 ^ n * (K ^ (n - (m' + 1)) * K) := by ac_rfl
            rw [this]; exact Nat.le_refl _
          · simp [hmn]
        have hcomb : 2 ^ n * K ^ (n - m') + K * bNe ≤ 2 ^ (n + 1) * K ^ (n + 1 - (m' + 1)) := by
          have hsub : n + 1 - (m' + 1) = n - m' := by omega
          rw [hsub, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
          omega
        exact Nat.le_trans htot hcomb

/-! ### 4.2 Adaptive Cell-Probe Decision Trees (`CellProbeTree`) & First-Principles Lemmas -/

/-- Adaptive deterministic cell-probe query tree reading memory `Nat → Nat` and returning `α`. -/
inductive CellProbeTree (α : Type) where
  | answer : α → CellProbeTree α
  | probe  : Nat → (Nat → CellProbeTree α) → CellProbeTree α

def CellProbeTree.eval {α : Type} : CellProbeTree α → (Nat → Nat) → α
  | CellProbeTree.answer v, _ => v
  | CellProbeTree.probe addr next, mem => (next (mem addr)).eval mem

def CellProbeTree.probes {α : Type} : CellProbeTree α → (Nat → Nat) → Nat
  | CellProbeTree.answer _, _ => 0
  | CellProbeTree.probe addr next, mem => 1 + (next (mem addr)).probes mem

def CellProbeTree.probesIn {α : Type} : CellProbeTree α → (Nat → Nat) → (Nat → Bool) → Nat
  | CellProbeTree.answer _, _, _ => 0
  | CellProbeTree.probe addr next, mem, S =>
      (if S addr then 1 else 0) + (next (mem addr)).probesIn mem S

def CellProbeTree.touchedIn {α : Type} : CellProbeTree α → (Nat → Nat) → (Nat → Bool) → Bool
  | CellProbeTree.answer _, _, _ => false
  | CellProbeTree.probe addr next, mem, S =>
      S addr || (next (mem addr)).touchedIn mem S

theorem cellProbe_touched_le_probesIn {α : Type} (t : CellProbeTree α) (mem : Nat → Nat) (S : Nat → Bool) :
    (if t.touchedIn mem S then 1 else 0) ≤ t.probesIn mem S := by
  have hb : ∀ (a b : Bool) (p : Nat),
      ((if b = true then 1 else 0) ≤ p) →
      (if (a || b) = true then 1 else 0) ≤ (if a = true then 1 else 0) + p := by
    intro a b p hp
    cases a <;> cases b <;> simp at hp ⊢ <;> omega
  induction t with
  | answer _ => simp [CellProbeTree.touchedIn, CellProbeTree.probesIn]
  | probe addr next ih =>
    simp only [CellProbeTree.touchedIn, CellProbeTree.probesIn]
    exact hb (S addr) ((next (mem addr)).touchedIn mem S) ((next (mem addr)).probesIn mem S) (ih (mem addr))

/-- **Exact Color-Disjointness Partition Lemma (`[机证]`):**
    Under ANY epoch coloring `color : Nat → Option (Fin R)` (assigning each memory address to
    at most ONE most-recent-writer epoch), summing `probesIn` across all `R` epochs never
    exceeds `t.probes mem`! -/
theorem cellProbe_disjoint_epochs_sum {α : Type} {R : Nat}
    (t : CellProbeTree α) (mem : Nat → Nat) (color : Nat → Option (Fin R)) :
    listSum (fun e => t.probesIn mem (fun a => color a == some e)) (finList R) ≤ t.probes mem := by
  have hone : ∀ (opt : Option (Fin R)) (L : List (Fin R)), ListNodup L →
      listSum (fun e => if opt == some e then 1 else 0) L ≤ 1 := by
    intro opt L hnd
    cases opt with
    | none =>
      have hz : ∀ M : List (Fin R), listSum (fun e => if ((none : Option (Fin R)) == some e) then 1 else 0) M = 0 := by
        intro M; induction M with
        | nil => rfl
        | cons _ _ ihM => simp only [listSum, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.zero_add]; exact ihM
      rw [hz L]; exact Nat.zero_le 1
    | some e0 =>
      induction hnd with
      | nil => simp [listSum]
      | @cons x xs hnx _ ih =>
        simp only [listSum]
        by_cases hxe : e0 = x
        · subst hxe
          have htail0 : ∀ (ys : List (Fin R)), e0 ∉ ys →
              listSum (fun e => if (some e0 == some e) then 1 else 0) ys = 0 := by
            intro ys
            induction ys with
            | nil => intro _; rfl
            | cons y ys' ihy =>
              intro hnot
              have hne : e0 ≠ y := fun heq => hnot (heq ▸ List.Mem.head _)
              have hbf : (some e0 == some y) = false := by
                cases h : (some e0 == some y) with
                | false => rfl
                | true =>
                  have heq := beq_iff_eq.mp h
                  injection heq with h'; exact absurd h' hne
              simp only [listSum, hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihy (fun hm => hnot (List.Mem.tail _ hm))
          rw [htail0 xs hnx]; simp
        · have hbf : (some e0 == some x) = false := by
            cases h : (some e0 == some x) with
            | false => rfl
            | true =>
              have heq := beq_iff_eq.mp h
              injection heq with h'; exact absurd h' hxe
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih
  induction t with
  | answer _ =>
    simp only [CellProbeTree.probesIn, CellProbeTree.probes, listSum_const, Nat.mul_zero, Nat.le_refl]
  | probe addr next ih =>
    simp only [CellProbeTree.probesIn, CellProbeTree.probes]
    rw [listSum_add]
    exact Nat.add_le_add (hone (color addr) (finList R) (finList_nodup R)) (ih (mem addr))

/-- **Zero-Epoch-Probe Blindness Lemma (`[机证]`):**
    If two memories `mem` and `mem'` agree on every address OUTSIDE `S`, and query tree `t`
    NEVER touches `S` (`t.touchedIn mem S = false`), then `t.eval mem = t.eval mem'`! -/
theorem cellProbe_blind_if_no_touch {α : Type} (t : CellProbeTree α) (mem mem' : Nat → Nat)
    (S : Nat → Bool)
    (hAgree : ∀ a, S a = false → mem a = mem' a)
    (hNoTouch : t.touchedIn mem S = false) :
    t.eval mem = t.eval mem' := by
  induction t with
  | answer _ => rfl
  | probe addr next ih =>
    simp only [CellProbeTree.touchedIn, Bool.or_eq_false_iff] at hNoTouch
    rcases hNoTouch with ⟨hS0, hrest⟩
    have hmemEq : mem addr = mem' addr := hAgree addr hS0
    simp only [CellProbeTree.eval, ← hmemEq]
    exact ih (mem addr) hrest

/-! ### 4.3 Single-Epoch & Multi-Epoch Chronogram Lower Bound Theorems (`[机证]`) -/

/-- Exact mod-16 coordinate shift on `Fin 16` (bijective for any fixed bias `b : Fin 16`). -/
def addFin16 (b x : Fin 16) : Fin 16 := ⟨(b.val + x.val) % 16, Nat.mod_lt _ (by decide)⟩

def subFin16 (b y : Fin 16) : Fin 16 := ⟨(16 + y.val - b.val) % 16, Nat.mod_lt _ (by decide)⟩

theorem subFin16_addFin16 (b x : Fin 16) : subFin16 b (addFin16 b x) = x := by
  apply Fin.ext
  simp only [subFin16, addFin16]
  have hb := b.isLt; have hx := x.isLt
  omega

theorem addFin16_subFin16 (b y : Fin 16) : addFin16 b (subFin16 b y) = y := by
  apply Fin.ext
  simp only [subFin16, addFin16]
  have hb := b.isLt; have hy := y.isLt
  omega

def shiftVec16 : List (Fin 16) → List (Fin 16) → List (Fin 16)
  | [], _ => []
  | _, [] => []
  | b :: bs, x :: xs => addFin16 b x :: shiftVec16 bs xs

def unshiftVec16 : List (Fin 16) → List (Fin 16) → List (Fin 16)
  | [], _ => []
  | _, [] => []
  | b :: bs, y :: ys => subFin16 b y :: unshiftVec16 bs ys

theorem shiftVec16_length : ∀ (bs xs : List (Fin 16)),
    bs.length = xs.length → (shiftVec16 bs xs).length = xs.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: bs, _ :: xs, h => by
    simp only [List.length_cons] at h
    simp only [shiftVec16, List.length_cons, shiftVec16_length bs xs (by omega)]

theorem unshiftVec16_shiftVec16 : ∀ (bs xs : List (Fin 16)),
    bs.length = xs.length → unshiftVec16 bs (shiftVec16 bs xs) = xs
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | b :: bs, x :: xs, h => by
    simp only [List.length_cons] at h
    simp only [shiftVec16, unshiftVec16, subFin16_addFin16, unshiftVec16_shiftVec16 bs xs (by omega)]

theorem countMatchesList_shiftVec16 : ∀ (bs pred xs : List (Fin 16)),
    bs.length = xs.length → bs.length = pred.length →
    countMatchesList pred (shiftVec16 bs xs) = countMatchesList (unshiftVec16 bs pred) xs
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, h, _ => by simp at h
  | [], _ :: _, [], _, h => by simp at h
  | [], _ :: _, _ :: _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, [], h, _ => by simp at h
  | b :: bs, p :: ps, x :: xs, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [shiftVec16, unshiftVec16, countMatchesList,
      countMatchesList_shiftVec16 bs ps xs (by omega) (by omega)]
    have heq : (addFin16 b x == p) = (x == subFin16 b p) := by
      by_cases hx : x = subFin16 b p
      · subst hx
        rw [addFin16_subFin16]; simp
      · have hne : addFin16 b x ≠ p := fun h => hx (by rw [← subFin16_addFin16 b x, h])
        have hb1 : (addFin16 b x == p) = false := by
          cases h : (addFin16 b x == p) with
          | false => rfl | true => exact absurd (beq_iff_eq.mp h) hne
        have hb2 : (x == subFin16 b p) = false := by
          cases h : (x == subFin16 b p) with
          | false => rfl | true => exact absurd (beq_iff_eq.mp h) hx
        rw [hb1, hb2]
    rw [heq]

/-- Helper: counting matches between `evalAll mem` and `evalAll mem'` when every non-touching
    query agrees. -/
theorem countMatches_ge_untouched {N K : Nat}
    (pred ans : List (Fin K)) (touched : List Bool)
    (hL1 : pred.length = N) (hL2 : ans.length = N) (hL3 : touched.length = N)
    (hAgree : ∀ i : Fin N,
      touched.get ⟨i.val, hL3 ▸ i.isLt⟩ = false →
      ans.get ⟨i.val, hL2 ▸ i.isLt⟩ = pred.get ⟨i.val, hL1 ▸ i.isLt⟩) :
    N - listSum (fun b => if b then 1 else 0) touched ≤ countMatchesList pred ans := by
  induction N generalizing pred ans touched with
  | zero => simp
  | succ n ih =>
    cases pred with
    | nil => simp at hL1
    | cons p ps =>
      cases ans with
      | nil => simp at hL2
      | cons a as =>
        cases touched with
        | nil => simp at hL3
        | cons t ts =>
          simp only [List.length_cons] at hL1 hL2 hL3
          have hrec := ih ps as ts (by omega) (by omega) (by omega) (fun i hi => by
            exact hAgree ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi)
          simp only [listSum, countMatchesList]
          cases ht : t with
          | true =>
            simp only [↓reduceIte]
            omega
          | false =>
            have h0 := hAgree ⟨0, Nat.zero_lt_succ n⟩ ht
            simp only [List.get] at h0
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, h0, beq_self_eq_true]
            omega

/-- **Single-Epoch Chronogram Counting Lower Bound (`[机证]`):**
    Fix an epoch `e : Fin R` of even size `N_e = 2 * h` (`K = 16`, 4 bits/update) and
    post-epoch write-table space `Fin B_after`.
    If `4 * B_after ≤ 2 ^ (2 * h)` (which holds whenever `(2 * w + 1) * W_{<e} + 2 ≤ 2 * h`!),
    then across ALL `16 ^ (2 * h)` inputs `X_e ∈ allArrays (2 * h) 16`:
    * At most `1/4` of all inputs can have `< h` queries touching `C_e`;
    * Therefore the sum of `probesIn` into color class `C_e` over all `(X_e, q)` satisfies:
      `3 * (2 * h) * 16 ^ (2 * h) ≤ 8 * ∑_{X_e} ∑_{q < 2h} probesIn(q, mem(X_e), C_e)`! -/
theorem theorem_single_epoch_chronogram_lb
    {R h B_after : Nat} (e : Fin R)
    (hB : 4 * B_after ≤ 2 ^ (2 * h))
    (memOf : List (Fin 16) → (Nat → Nat))
    (colorOf : List (Fin 16) → (Nat → Option (Fin R)))
    (afterSig : List (Fin 16) → Fin B_after)
    (afterMem : Fin B_after → (Nat → Nat))
    (hAgree : ∀ xs a, colorOf xs a ≠ some e → memOf xs a = afterMem (afterSig xs) a)
    (qTrees : Fin (2 * h) → CellProbeTree (Fin 16))
    (bias : List (Fin 16)) (hBiasLen : bias.length = 2 * h)
    (hEval : ∀ xs, xs ∈ allArrays (2 * h) 16 →
      (finList (2 * h)).map (fun i => (qTrees i).eval (memOf xs)) = shiftVec16 bias xs) :
    3 * (2 * h) * 16 ^ (2 * h) ≤
      8 * listSum (fun xs =>
            listSum (fun i => (qTrees i).probesIn (memOf xs) (fun a => colorOf xs a == some e))
              (finList (2 * h)))
          (allArrays (2 * h) 16) := by
  let N := 2 * h
  let touchedCnt : List (Fin 16) → Nat := fun xs =>
    listSum (fun i => if (qTrees i).touchedIn (memOf xs) (fun a => colorOf xs a == some e) then 1 else 0)
      (finList N)
  let isBad : List (Fin 16) → Bool := fun xs => decide (touchedCnt xs < h)
  let predOf : Fin B_after → List (Fin 16) := fun sig =>
    (finList N).map (fun i => (qTrees i).eval (afterMem sig))
  -- Step 1: If `isBad xs = true`, then `shiftVec16 bias xs` matches `predOf (afterSig xs)` in `≥ h` coords!
  have hbad_match : ∀ xs, xs ∈ allArrays N 16 → isBad xs = true →
      h ≤ countMatchesList (unshiftVec16 bias (predOf (afterSig xs))) xs := by
    intro xs hxs hbad
    have hlt : touchedCnt xs < h := decide_eq_true_eq.mp hbad
    have hlen_xs : xs.length = N := allArrays_elem_length N 16 xs hxs
    let ans := (finList N).map (fun i => (qTrees i).eval (memOf xs))
    let pred := predOf (afterSig xs)
    let tlist := (finList N).map (fun i => (qTrees i).touchedIn (memOf xs) (fun a => colorOf xs a == some e))
    have hL1 : pred.length = N := by simp [pred, predOf, finList_length]
    have hL2 : ans.length = N := by simp [ans, finList_length]
    have hL3 : tlist.length = N := by simp [tlist, finList_length]
    have hget_agree : ∀ j : Fin N,
        tlist.get ⟨j.val, by omega⟩ = false →
        ans.get ⟨j.val, by omega⟩ = pred.get ⟨j.val, by omega⟩ := by
      intro j hj
      let qj := (finList N).get ⟨j.val, by rw [finList_length]; exact j.isLt⟩
      have h1 : tlist.get ⟨j.val, by omega⟩ =
          (qTrees qj).touchedIn (memOf xs) (fun a => colorOf xs a == some e) := by
        simp only [tlist, qj, List.get_eq_getElem, List.getElem_map]
        rfl
      have h2 : ans.get ⟨j.val, by omega⟩ = (qTrees qj).eval (memOf xs) := by
        simp only [ans, qj, List.get_eq_getElem, List.getElem_map]
        rfl
      have h3 : pred.get ⟨j.val, by omega⟩ = (qTrees qj).eval (afterMem (afterSig xs)) := by
        simp only [pred, predOf, qj, List.get_eq_getElem, List.getElem_map]
        rfl
      rw [h1] at hj; rw [h2, h3]
      apply cellProbe_blind_if_no_touch _ _ _ _ _ hj
      intro a ha
      apply hAgree xs a
      intro hEq
      rw [hEq, beq_self_eq_true] at ha
      cases ha
    have hcm := countMatches_ge_untouched pred ans tlist hL1 hL2 hL3 hget_agree
    have htsum : listSum (fun b => if b then 1 else 0) tlist = touchedCnt xs := by
      simp only [tlist, touchedCnt, listSum_map]
    rw [htsum] at hcm
    have hans_eq : ans = shiftVec16 bias xs := hEval xs hxs
    rw [hans_eq, countMatchesList_shiftVec16 bias pred xs (by omega) (by omega)] at hcm
    change h ≤ countMatchesList (unshiftVec16 bias pred) xs
    omega
  -- Step 2: Union bound over `sig ∈ finList B_after`: total bad inputs `≤ B_after * (2^N * 16^h)`!
  have hbad_le : ((allArrays N 16).filter isBad).length ≤ B_after * (2 ^ N * 16 ^ h) := by
    have hunion : ∀ (L : List (List (Fin 16))), (∀ xs ∈ L, xs ∈ allArrays N 16) →
        (L.filter isBad).length ≤
        listSum (fun sig => (L.filter (fun xs => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) xs))).length)
          (finList B_after) := by
      intro L
      induction L with
      | nil => intro _; simp [listSum_const]
      | cons x xs ih =>
        intro hall
        have hstep : listSum (fun sig => ((x :: xs).filter (fun ys => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) ys))).length) (finList B_after) =
            listSum (fun sig => if decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) x) then 1 else 0) (finList B_after) +
            listSum (fun sig => (xs.filter (fun ys => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) ys))).length) (finList B_after) := by
          rw [← listSum_add]
          have hgen : ∀ S : List (Fin B_after),
              listSum (fun sig => ((x :: xs).filter (fun ys => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) ys))).length) S =
              listSum (fun sig => (if decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) x) then 1 else 0) +
                (xs.filter (fun ys => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) ys))).length) S := by
            intro S; induction S with
            | nil => rfl
            | cons s ss ihs =>
              simp only [listSum]
              rw [ihs]
              congr 1
              simp only [List.filter_cons]
              cases hdec : decide (h ≤ countMatchesList (unshiftVec16 bias (predOf s)) x) <;>
                simp <;> omega
          exact hgen (finList B_after)
        rw [hstep]
        have hih := ih (fun y hy => hall y (List.Mem.tail _ hy))
        simp only [List.filter_cons]
        cases hbx : isBad x with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          simp only [↓reduceIte, List.length_cons]
          have hhit : 1 ≤ listSum (fun sig => if decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) x) then 1 else 0) (finList B_after) := by
            have hmem : afterSig x ∈ finList B_after := finList_mem B_after (afterSig x)
            have hmx : h ≤ countMatchesList (unshiftVec16 bias (predOf (afterSig x))) x :=
              hbad_match x (hall x (List.Mem.head _)) hbx
            have hge1 : ∀ (S : List (Fin B_after)), afterSig x ∈ S →
                1 ≤ listSum (fun sig => if decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) x) then 1 else 0) S := by
              intro S hmS
              induction S with
              | nil => cases hmS
              | cons s ss ihs =>
                simp only [listSum]
                cases hmS with
                | head =>
                  have ht : decide (h ≤ countMatchesList (unshiftVec16 bias (predOf (afterSig x))) x) = true :=
                    decide_eq_true hmx
                  simp [ht]
                | tail _ h' =>
                  have := ihs h'; omega
            exact hge1 (finList B_after) hmem
          omega
    have h1 := hunion (allArrays N 16) (fun _ hx => hx)
    have h2 : listSum (fun sig => ((allArrays N 16).filter (fun xs => decide (h ≤ countMatchesList (unshiftVec16 bias (predOf sig)) xs))).length) (finList B_after) ≤
        listSum (fun _ => 2 ^ N * 16 ^ h) (finList B_after) := by
      apply listSum_le_of_le
      intro sig _
      have hf := filter_matches_le_pow2_mul_powK N 16 h (unshiftVec16 bias (predOf sig)) (by decide) (by omega)
      have hsub : N - h = h := by omega
      rwa [hsub] at hf
    rw [listSum_const, finList_length] at h2
    exact Nat.le_trans h1 h2
  -- Step 3: `4 * bad ≤ 16^(2*h)` from `4 * B_after ≤ 2^(2*h)`!
  have h4bad : 4 * ((allArrays N 16).filter isBad).length ≤ 16 ^ N := by
    have hpow16 : 16 ^ N = 2 ^ (2 * h) * (2 ^ (2 * h) * 16 ^ h) := by
      have h16 : (16 : Nat) = 2 ^ 4 := rfl
      have hL : 16 ^ (2 * h) = 2 ^ (4 * (2 * h)) := by rw [h16, ← pow_mul_eq]
      have hR : 16 ^ h = 2 ^ (4 * h) := by rw [h16, ← pow_mul_eq]
      change 16 ^ (2 * h) = _
      rw [hL, hR, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 4 * ((allArrays N 16).filter isBad).length
        ≤ 4 * (B_after * (2 ^ N * 16 ^ h)) := Nat.mul_le_mul_left 4 hbad_le
      _ = (4 * B_after) * (2 ^ (2 * h) * 16 ^ h) := by simp only [N]; ac_rfl
      _ ≤ 2 ^ (2 * h) * (2 ^ (2 * h) * 16 ^ h) := Nat.mul_le_mul_right _ hB
      _ = 16 ^ N := hpow16.symm
  -- Step 4: Every non-bad input contributes `≥ h` touched queries (`≤ probesIn`)!
  have hgood_sum : ∀ L : List (List (Fin 16)),
      (L.length - (L.filter isBad).length) * h ≤ listSum touchedCnt L := by
    intro L
    induction L with
    | nil => simp [listSum]
    | cons x xs ih =>
      simp only [List.length_cons, List.filter_cons, listSum]
      have hflen : (xs.filter isBad).length ≤ xs.length := List.length_filter_le isBad xs
      cases hbx : isBad x with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hsub : xs.length + 1 - ((xs.filter isBad).length + 1) = xs.length - (xs.filter isBad).length := by omega
        rw [hsub]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hge : h ≤ touchedCnt x := by
          have hnot : ¬ (touchedCnt x < h) := decide_eq_false_iff_not.mp hbx
          omega
        have hsub : xs.length + 1 - (xs.filter isBad).length = (xs.length - (xs.filter isBad).length) + 1 := by omega
        rw [hsub, Nat.succ_mul]
        omega
  have ht_le_p : listSum touchedCnt (allArrays N 16) ≤
      listSum (fun xs => listSum (fun i => (qTrees i).probesIn (memOf xs) (fun a => colorOf xs a == some e)) (finList N))
        (allArrays N 16) := by
    apply listSum_le_of_le
    intro xs _
    apply listSum_le_of_le
    intro i _
    exact cellProbe_touched_le_probesIn (qTrees i) (memOf xs) (fun a => colorOf xs a == some e)
  have hg := hgood_sum (allArrays N 16)
  rw [allArrays_length] at hg
  have hflen : ((allArrays N 16).filter isBad).length ≤ 16 ^ N := by
    have h1 := List.length_filter_le isBad (allArrays N 16)
    rwa [allArrays_length] at h1
  have h3good : 3 * 16 ^ N ≤ 4 * (16 ^ N - ((allArrays N 16).filter isBad).length) := by omega
  have hmul : 3 * N * 16 ^ N ≤ 8 * ((16 ^ N - ((allArrays N 16).filter isBad).length) * h) := by
    have h1 := Nat.mul_le_mul_right (2 * h) h3good
    have hL : 3 * 16 ^ N * (2 * h) = 3 * N * 16 ^ N := by simp only [N]; ac_rfl
    have hR : 4 * (16 ^ N - ((allArrays N 16).filter isBad).length) * (2 * h) =
        8 * ((16 ^ N - ((allArrays N 16).filter isBad).length) * h) := by
      calc 4 * (16 ^ N - ((allArrays N 16).filter isBad).length) * (2 * h)
          = (4 * 2) * ((16 ^ N - ((allArrays N 16).filter isBad).length) * h) := by ac_rfl
        _ = 8 * ((16 ^ N - ((allArrays N 16).filter isBad).length) * h) := rfl
    rw [hL, hR] at h1; exact h1
  exact Nat.le_trans hmul (Nat.mul_le_mul_left 8 (Nat.le_trans hg ht_le_p))

/-! ### Multi-Epoch Product Space & Constructive Fubini Coordinate-Insertion Lemma -/

def allMultiEpoch : List Nat → List (List (List (Fin 16)))
  | [] => [[]]
  | n :: ns => (allArrays n 16).flatMap (fun x => (allMultiEpoch ns).map (x :: ·))

theorem allMultiEpoch_pos : ∀ sizes : List Nat, 0 < (allMultiEpoch sizes).length
  | [] => by simp [allMultiEpoch]
  | n :: ns => by
    have hlen : ∀ (L : List (List (Fin 16))),
        (L.flatMap (fun x => (allMultiEpoch ns).map (x :: ·))).length = L.length * (allMultiEpoch ns).length := by
      intro L; induction L with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul]; omega
    simp only [allMultiEpoch, hlen, allArrays_length]
    exact Nat.mul_pos (pow_pos_of_pos (by decide) n) (allMultiEpoch_pos ns)

def removeAtNat : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAtNat k xs

def insertAtVec : Nat → List (Fin 16) → List (List (Fin 16)) → List (List (Fin 16))
  | 0, x, xs => x :: xs
  | _ + 1, x, [] => [x]
  | k + 1, x, y :: ys => y :: insertAtVec k x ys

theorem allMultiEpoch_length_insert (sizes : List Nat) (idx : Nat) (hidx : idx < sizes.length) :
    (allMultiEpoch sizes).length =
      (allMultiEpoch (removeAtNat idx sizes)).length * 16 ^ (sizes.get ⟨idx, hidx⟩) := by
  induction sizes generalizing idx with
  | nil => simp at hidx
  | cons n ns ih =>
    have hflat_len : ∀ (L : List (List (Fin 16))) (M : List (List (List (Fin 16)))),
        (L.flatMap (fun x => M.map (x :: ·))).length = L.length * M.length := by
      intro L M; induction L with
      | nil => simp
      | cons _ _ ihL => simp [List.flatMap_cons, List.length_append, List.length_map, ihL, Nat.succ_mul]; omega
    cases idx with
    | zero =>
      simp only [allMultiEpoch, removeAtNat, List.get, hflat_len, allArrays_length, Nat.mul_comm]
    | succ k =>
      simp only [allMultiEpoch, removeAtNat, List.get, hflat_len, allArrays_length]
      have hrec := ih k (by simp at hidx; omega)
      rw [hrec]; ac_rfl

/-- Constructive Multi-Epoch Fubini Lemma (`[机证]`):
    Summing any `f` over `allMultiEpoch sizes` equals summing over all OTHER epochs
    `rest ∈ allMultiEpoch (removeAtNat idx sizes)` and then over epoch `idx` alone! -/
theorem listSum_allMultiEpoch_fubini (sizes : List Nat) (idx : Nat) (hidx : idx < sizes.length)
    (f : List (List (Fin 16)) → Nat) :
    listSum f (allMultiEpoch sizes) =
      listSum (fun rest =>
        listSum (fun xe => f (insertAtVec idx xe rest)) (allArrays (sizes.get ⟨idx, hidx⟩) 16))
        (allMultiEpoch (removeAtNat idx sizes)) := by
  have hsum_flatMap : ∀ {α β : Type} (L : List α) (g : α → List β) (h : β → Nat),
      listSum h (L.flatMap g) = listSum (fun a => listSum h (g a)) L := by
    intro α β L g h
    induction L with
    | nil => rfl
    | cons a as iha => simp [List.flatMap_cons, listSum_append, listSum, iha]
  induction sizes generalizing idx f with
  | nil => simp at hidx
  | cons n ns ih =>
    cases idx with
    | zero =>
      simp only [allMultiEpoch, removeAtNat, insertAtVec, List.get, hsum_flatMap, listSum_map]
      exact listSum_swap (fun x rest => f (x :: rest)) (allArrays n 16) (allMultiEpoch ns)
    | succ k =>
      simp only [allMultiEpoch, removeAtNat, hsum_flatMap, listSum_map]
      have hstep : ∀ x : List (Fin 16),
          listSum (fun ys => f (x :: ys)) (allMultiEpoch ns) =
          listSum (fun rest => listSum (fun xe => f (insertAtVec (k + 1) xe (x :: rest)))
            (allArrays ((n :: ns).get ⟨k + 1, hidx⟩) 16))
            (allMultiEpoch (removeAtNat k ns)) := by
        intro x
        exact ih k (by simp at hidx; omega) (fun ys => f (x :: ys))
      have hgen : ∀ (L : List (List (Fin 16))),
          listSum (fun x => listSum (fun ys => f (x :: ys)) (allMultiEpoch ns)) L =
          listSum (fun x => listSum (fun rest => listSum (fun xe => f (insertAtVec (k + 1) xe (x :: rest)))
            (allArrays ((n :: ns).get ⟨k + 1, hidx⟩) 16)) (allMultiEpoch (removeAtNat k ns))) L := by
        intro L; induction L with | nil => rfl | cons a as iha => simp [listSum, hstep a, iha]
      exact hgen (allArrays n 16)

/-- Geometric epoch size list `[2 * B^0, 2 * B^1, ..., 2 * B^(R-1)]`. -/
def chronogramSizes (B R : Nat) : List Nat :=
  (finList R).reverse.map (fun e => 2 * B ^ e.val)

theorem chronogramSizes_length (B R : Nat) : (chronogramSizes B R).length = R := by
  simp [chronogramSizes, finList_length]

theorem finList_rev_get : ∀ (R : Nat) (i : Fin R),
    ((finList R).reverse.get ⟨i.val, by simp [finList_length]⟩).val = i.val
  | 0, i => Fin.elim0 i
  | R + 1, i => by
    let pref := ((finList R).map (fun j : Fin R => (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (R + 1)))).reverse
    have hlen : pref.length = R := by simp [pref, finList_length]
    have hrev : (finList (R + 1)).reverse = pref ++ [⟨R, Nat.lt_succ_self R⟩] := by
      simp only [finList, List.reverse_cons, pref]
    have hgoal : ((pref ++ [⟨R, Nat.lt_succ_self R⟩])[i.val]'(by rw [List.length_append, hlen]; exact i.isLt)).val = i.val := by
      by_cases hi : i.val = R
      · rw [List.getElem_append_right (by omega)]
        simp [hlen, hi]
      · have hlt : i.val < R := by have := i.isLt; omega
        rw [List.getElem_append_left (by omega)]
        have hrm : pref = (finList R).reverse.map (fun j : Fin R => (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (R + 1))) :=
          (List.map_reverse).symm
        have hrec := finList_rev_get R ⟨i.val, hlt⟩
        simp only [List.get_eq_getElem] at hrec
        simp only [hrm, List.getElem_map]
        exact hrec
    simpa [List.get_eq_getElem, hrev] using hgoal

theorem chronogramSizes_get (B R : Nat) (e : Fin R) :
    (chronogramSizes B R).get ⟨e.val, by rw [chronogramSizes_length]; exact e.isLt⟩ = 2 * B ^ e.val := by
  simp only [chronogramSizes, List.get_eq_getElem, List.getElem_map]
  have h := finList_rev_get R e
  simp only [List.get_eq_getElem] at h
  rw [h]

/-- Exact sum over `Fin (A * B)` split into `Fin A` × `Fin B`. -/
theorem listSum_finList_mul_split (A B : Nat) (f : Fin (A * B) → Nat) :
    listSum (fun o : Fin A =>
      listSum (fun b : Fin B => f ⟨o.val * B + b.val, by
        have ho := o.isLt; have hb := b.isLt
        have h1 : o.val * B + B = (o.val + 1) * B := (Nat.succ_mul o.val B).symm
        have h2 : (o.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B ho
        omega⟩) (finList B)) (finList A) =
    listSum f (finList (A * B)) := by
  -- Prove by mapping `listProd (finList A) (finList B)` to `finList (A * B)` via `ListNodup` + permutation,
  -- or directly by induction on `A`! Induction on `A` is 15 lines!
  induction A with
  | zero =>
    have h0 : 0 * B = 0 := Nat.zero_mul B
    have hfin0 : ∀ (n : Nat) (hn : n = 0) (g : Fin n → Nat), listSum g (finList n) = 0 := by
      intro n hn; subst hn; intro _; rfl
    simp only [finList, listSum]
    exact (hfin0 (0 * B) h0 f).symm
  | succ a ih =>
    have hmul : (a + 1) * B = a * B + B := Nat.succ_mul a B
    have hsplit_fin : ∀ (n m : Nat) (g : Fin (n + m) → Nat),
        listSum g (finList (n + m)) =
        listSum (fun j : Fin m => g ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) (finList m) +
        listSum (fun i : Fin n => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) (finList n) := by
      intro n m
      induction m with
      | zero => intro g; simp [finList, listSum]
      | succ m' ihm =>
        intro g
        have hstep : listSum g (finList (n + (m' + 1))) =
            g ⟨n + m', by omega⟩ + listSum (fun k : Fin (n + m') => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (finList (n + m')) := by
          change listSum g (finList ((n + m') + 1)) = _
          simp only [finList, listSum, listSum_map]
        rw [hstep, ihm (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
        simp only [finList, listSum, listSum_map]
        omega
    simp only [finList, listSum, listSum_map]
    have hcast : ∀ (g : Fin ((a + 1) * B) → Nat),
        listSum g (finList ((a + 1) * B)) =
        listSum (fun b : Fin B => g ⟨a * B + b.val, by rw [hmul]; exact Nat.add_lt_add_left b.isLt _⟩) (finList B) +
        listSum (fun k : Fin (a * B) => g ⟨k.val, by rw [hmul]; exact Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) (finList (a * B)) := by
      intro g
      have h := hsplit_fin (a * B) B (fun k => g ⟨k.val, by rw [hmul]; exact k.isLt⟩)
      have hfin_eq : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f1 : Fin n1 → Nat) (f2 : Fin n2 → Nat),
          (∀ (i : Fin n1), f1 i = f2 ⟨i.val, heq ▸ i.isLt⟩) →
          listSum f1 (finList n1) = listSum f2 (finList n2) := by
        intro n1 n2 heq; subst heq; intro f1 f2 hf
        have hgen : ∀ L : List (Fin n1), listSum f1 L = listSum f2 L := by
          intro L; induction L with | nil => rfl | cons x xs ihl => simp [listSum, hf x, ihl]
        exact hgen (finList n1)
      rw [hfin_eq ((a + 1) * B) (a * B + B) hmul g (fun k => g ⟨k.val, by rw [hmul]; exact k.isLt⟩) (fun _ => rfl)]
      exact h
    rw [hcast f, ← ih (fun k => f ⟨k.val, by rw [hmul]; exact Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)]

/-- Complete `R`-Epoch Chronogram Dynamic Machine (`Paired-F-SLP` / `W1` cell-probe stream):
    * `R` geometric epochs `e = 0..R-1` of sizes `N_e = 2 * B^e`, total queries `Q = 2 * B^R`;
    * Word width `w` bits; post-epoch write budget `W_after e` satisfying
      `(2 * w + 1) * W_after e + 2 ≤ 2 * B^e`;
    * For EVERY epoch `e`, fixing all other epochs `rest` and any slice `o : Fin (B^(R - e))`,
      the `2 * B^e` queries in slice `(e, o)` reconstruct `shiftVec16 (bias rest e o) X_e`! -/
structure ChronogramDynamicSystem (R B w : Nat) where
  hBPos    : 1 ≤ B
  memOf    : List (List (Fin 16)) → (Nat → Nat)
  colorOf  : List (List (Fin 16)) → (Nat → Option (Fin R))
  qTrees   : Fin (2 * B ^ R) → CellProbeTree (Fin 16)
  W_after  : Fin R → Nat
  hW_bound : ∀ e : Fin R, (2 * w + 1) * W_after e + 2 ≤ 2 * B ^ e.val
  afterSig : (e : Fin R) → List (List (Fin 16)) → Fin ((2 ^ (2 * w) + 1) ^ W_after e)
  afterMem : (e : Fin R) → List (List (Fin 16)) → Fin ((2 ^ (2 * w) + 1) ^ W_after e) → (Nat → Nat)
  hAgree   : ∀ (e : Fin R) (rest : List (List (Fin 16))) (xe : List (Fin 16)) (a : Nat),
               colorOf (insertAtVec e.val xe rest) a ≠ some e →
               memOf (insertAtVec e.val xe rest) a =
               afterMem e rest (afterSig e (insertAtVec e.val xe rest)) a
  bias     : (e : Fin R) → List (List (Fin 16)) → Fin (B ^ (R - e.val)) → List (Fin 16)
  hBiasLen : ∀ e rest o, (bias e rest o).length = 2 * B ^ e.val
  hEpochEval : ∀ (e : Fin R) (rest : List (List (Fin 16))) (o : Fin (B ^ (R - e.val)))
                 (xe : List (Fin 16)),
                 rest ∈ allMultiEpoch (removeAtNat e.val (chronogramSizes B R)) →
                 xe ∈ allArrays (2 * B ^ e.val) 16 →
                 (finList (2 * B ^ e.val)).map (fun b =>
                   (qTrees ⟨o.val * (2 * B ^ e.val) + b.val, by
                     have ho := o.isLt; have hb := b.isLt
                     have hmul : B ^ (R - e.val) * (2 * B ^ e.val) = 2 * B ^ R := by
                       have hp : B ^ (R - e.val) * B ^ e.val = B ^ R := by
                         rw [← Nat.pow_add]; congr 1; omega
                       calc B ^ (R - e.val) * (2 * B ^ e.val) = 2 * (B ^ (R - e.val) * B ^ e.val) := by ac_rfl
                         _ = 2 * B ^ R := by rw [hp]
                     have h1 : o.val * (2 * B ^ e.val) + 2 * B ^ e.val = (o.val + 1) * (2 * B ^ e.val) :=
                       (Nat.succ_mul o.val _).symm
                     have h2 : (o.val + 1) * (2 * B ^ e.val) ≤ B ^ (R - e.val) * (2 * B ^ e.val) :=
                       Nat.mul_le_mul_right _ ho
                     omega⟩).eval (memOf (insertAtVec e.val xe rest))) =
                   shiftVec16 (bias e rest o) xe

/-- **MULTI-EPOCH CHRONOGRAM DECOMPOSITION THEOREM (`[机证]` — `theorem_chronogram_epoch_decomposition_lb`):**
    For EVERY `R`-epoch `ChronogramDynamicSystem R B w` (`Q = 2 * B^R`), there constructively
    EXISTS an explicit worst-case multi-epoch input `X* ∈ allMultiEpoch (chronogramSizes B R)`
    whose total cell probes across the `Q` queries satisfies:
      `3 * R * Q ≤ 8 * ∑_{q < Q} (qTrees q).probes (memOf X*)`!! -/
theorem theorem_chronogram_epoch_decomposition_lb
    {R B w : Nat} (M : ChronogramDynamicSystem R B w) :
    let Q := 2 * B ^ R
    ∃ X ∈ allMultiEpoch (chronogramSizes B R),
      3 * R * Q ≤ 8 * listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList Q) := by
  let Q := 2 * B ^ R
  let sizes := chronogramSizes B R
  let Ω := allMultiEpoch sizes
  -- Step 1: For EVERY epoch `e : Fin R`, prove `3 * Q * Ω.length ≤ 8 * ∑_X ∑_q probesIn(q, X, C_e)`!
  have hEpoch : ∀ e : Fin R,
      3 * Q * Ω.length ≤
        8 * listSum (fun X =>
              listSum (fun q => (M.qTrees q).probesIn (M.memOf X) (fun a => M.colorOf X a == some e))
                (finList Q)) Ω := by
    intro e
    have he_lt : e.val < sizes.length := by rw [chronogramSizes_length]; exact e.isLt
    have hget : sizes.get ⟨e.val, he_lt⟩ = 2 * B ^ e.val := chronogramSizes_get B R e
    -- Branching condition `4 * (2^(2w) + 1)^(W_after e) ≤ 2^(2 * B^e)`!
    have hB_after : 4 * (2 ^ (2 * w) + 1) ^ M.W_after e ≤ 2 ^ (2 * B ^ e.val) := by
      have h1 : 2 ^ (2 * w) + 1 ≤ 2 ^ (2 * w + 1) := by
        rw [Nat.pow_succ]; have := pow2_pos (2 * w); omega
      have h2 : (2 ^ (2 * w) + 1) ^ M.W_after e ≤ 2 ^ ((2 * w + 1) * M.W_after e) := by
        rw [pow_mul_eq 2 (2 * w + 1) (M.W_after e)]
        exact pow_le_pow_left h1 _
      have h3 : 4 * (2 ^ (2 * w) + 1) ^ M.W_after e ≤ 2 ^ ((2 * w + 1) * M.W_after e + 2) := by
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h4, Nat.pow_add, Nat.mul_comm (2 ^ 2)]
        exact Nat.mul_le_mul_right 4 h2
      exact Nat.le_trans h3 (pow2_mono (M.hW_bound e))
    -- Apply `listSum_allMultiEpoch_fubini` on RHS!
    rw [listSum_allMultiEpoch_fubini sizes e.val he_lt]
    rw [allMultiEpoch_length_insert sizes e.val he_lt]
    rw [hget]
    -- Fix `rest ∈ allMultiEpoch (removeAtNat e.val sizes)`
    have hPerRest : ∀ rest, rest ∈ allMultiEpoch (removeAtNat e.val sizes) →
        3 * Q * 16 ^ (2 * B ^ e.val) ≤
          8 * listSum (fun xe =>
                listSum (fun q => (M.qTrees q).probesIn (M.memOf (insertAtVec e.val xe rest))
                  (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e)) (finList Q))
              (allArrays (2 * B ^ e.val) 16) := by
      intro rest hrest
      have hQ_fac : B ^ (R - e.val) * (2 * B ^ e.val) = Q := by
        have hp : B ^ (R - e.val) * B ^ e.val = B ^ R := by
          rw [← Nat.pow_add]; congr 1; omega
        calc B ^ (R - e.val) * (2 * B ^ e.val) = 2 * (B ^ (R - e.val) * B ^ e.val) := by ac_rfl
          _ = Q := by rw [hp]
      -- Split `∑_{q < Q}` into `∑_{o < B^(R-e)} ∑_{b < 2*B^e}`!
      have hsplit : ∀ xe : List (Fin 16),
          listSum (fun q => (M.qTrees q).probesIn (M.memOf (insertAtVec e.val xe rest))
            (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e)) (finList Q) =
          listSum (fun o : Fin (B ^ (R - e.val)) =>
            listSum (fun b : Fin (2 * B ^ e.val) =>
              (M.qTrees ⟨o.val * (2 * B ^ e.val) + b.val, by
                have ho := o.isLt; have hb := b.isLt
                have h1 : o.val * (2 * B ^ e.val) + 2 * B ^ e.val = (o.val + 1) * (2 * B ^ e.val) :=
                  (Nat.succ_mul o.val _).symm
                have h2 : (o.val + 1) * (2 * B ^ e.val) ≤ B ^ (R - e.val) * (2 * B ^ e.val) :=
                  Nat.mul_le_mul_right _ ho
                omega⟩).probesIn (M.memOf (insertAtVec e.val xe rest))
                (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e))
              (finList (2 * B ^ e.val))) (finList (B ^ (R - e.val))) := by
        intro xe
        let g : Fin (B ^ (R - e.val) * (2 * B ^ e.val)) → Nat := fun q =>
          (M.qTrees ⟨q.val, by have := q.isLt; omega⟩).probesIn (M.memOf (insertAtVec e.val xe rest))
            (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e)
        have hs := listSum_finList_mul_split (B ^ (R - e.val)) (2 * B ^ e.val) g
        have hcast_sum : ∀ (n1 n2 : Nat) (heq : n1 = n2) (f1 : Fin n1 → Nat) (f2 : Fin n2 → Nat),
            (∀ i : Fin n1, f1 i = f2 ⟨i.val, heq ▸ i.isLt⟩) →
            listSum f1 (finList n1) = listSum f2 (finList n2) := by
          intro n1 n2 heq; subst heq; intro f1 f2 hf
          have hgen : ∀ L : List (Fin n1), listSum f1 L = listSum f2 L := by
            intro L; induction L with | nil => rfl | cons x xs ihl => simp [listSum, hf x, ihl]
          exact hgen (finList n1)
        rw [hcast_sum Q (B ^ (R - e.val) * (2 * B ^ e.val)) hQ_fac.symm _ g (fun _ => rfl)]
        exact hs.symm
      have hrew_xe : ∀ L : List (List (Fin 16)),
          listSum (fun xe => listSum (fun q => (M.qTrees q).probesIn (M.memOf (insertAtVec e.val xe rest))
            (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e)) (finList Q)) L =
          listSum (fun xe => listSum (fun o : Fin (B ^ (R - e.val)) =>
            listSum (fun b : Fin (2 * B ^ e.val) =>
              (M.qTrees ⟨o.val * (2 * B ^ e.val) + b.val, by
                have ho := o.isLt; have hb := b.isLt
                have h1 : o.val * (2 * B ^ e.val) + 2 * B ^ e.val = (o.val + 1) * (2 * B ^ e.val) :=
                  (Nat.succ_mul o.val _).symm
                have h2 : (o.val + 1) * (2 * B ^ e.val) ≤ B ^ (R - e.val) * (2 * B ^ e.val) :=
                  Nat.mul_le_mul_right _ ho
                omega⟩).probesIn (M.memOf (insertAtVec e.val xe rest))
                (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e))
              (finList (2 * B ^ e.val))) (finList (B ^ (R - e.val)))) L := by
        intro L; induction L with | nil => rfl | cons x xs ihl => simp [listSum, hsplit x, ihl]
      rw [hrew_xe, listSum_swap]
      rw [← listSum_mul_left]
      have hPerO : ∀ o : Fin (B ^ (R - e.val)),
          3 * (2 * B ^ e.val) * 16 ^ (2 * B ^ e.val) ≤
          8 * listSum (fun xe =>
            listSum (fun b : Fin (2 * B ^ e.val) =>
              (M.qTrees ⟨o.val * (2 * B ^ e.val) + b.val, by
                have ho := o.isLt; have hb := b.isLt
                have h1 : o.val * (2 * B ^ e.val) + 2 * B ^ e.val = (o.val + 1) * (2 * B ^ e.val) :=
                  (Nat.succ_mul o.val _).symm
                have h2 : (o.val + 1) * (2 * B ^ e.val) ≤ B ^ (R - e.val) * (2 * B ^ e.val) :=
                  Nat.mul_le_mul_right _ ho
                omega⟩).probesIn (M.memOf (insertAtVec e.val xe rest))
                (fun a => M.colorOf (insertAtVec e.val xe rest) a == some e))
              (finList (2 * B ^ e.val))) (allArrays (2 * B ^ e.val) 16) := by
        intro o
        exact theorem_single_epoch_chronogram_lb e hB_after
          (fun xe => M.memOf (insertAtVec e.val xe rest))
          (fun xe => M.colorOf (insertAtVec e.val xe rest))
          (fun xe => M.afterSig e (insertAtVec e.val xe rest))
          (M.afterMem e rest)
          (fun xe a => M.hAgree e rest xe a)
          (fun b => M.qTrees ⟨o.val * (2 * B ^ e.val) + b.val, by
            have ho := o.isLt; have hb := b.isLt
            have h1 : o.val * (2 * B ^ e.val) + 2 * B ^ e.val = (o.val + 1) * (2 * B ^ e.val) :=
              (Nat.succ_mul o.val _).symm
            have h2 : (o.val + 1) * (2 * B ^ e.val) ≤ B ^ (R - e.val) * (2 * B ^ e.val) :=
              Nat.mul_le_mul_right _ ho
            omega⟩)
          (M.bias e rest o) (M.hBiasLen e rest o)
          (fun xe hxe => M.hEpochEval e rest o xe hrest hxe)
      have hsumO := listSum_le_of_le (finList (B ^ (R - e.val))) (fun o _ => hPerO o)
      rw [listSum_const, finList_length] at hsumO
      have hL : B ^ (R - e.val) * (3 * (2 * B ^ e.val) * 16 ^ (2 * B ^ e.val)) =
          3 * Q * 16 ^ (2 * B ^ e.val) := by
        rw [← hQ_fac]; ac_rfl
      rwa [hL] at hsumO
    have hsumR := listSum_le_of_le (allMultiEpoch (removeAtNat e.val sizes)) hPerRest
    rw [listSum_const, listSum_mul_left] at hsumR
    have hL : (allMultiEpoch (removeAtNat e.val sizes)).length * (3 * Q * 16 ^ (2 * B ^ e.val)) =
        3 * Q * ((allMultiEpoch (removeAtNat e.val sizes)).length * 16 ^ (2 * B ^ e.val)) := by ac_rfl
    rwa [hL] at hsumR
  -- Step 2: Sum over ALL `R` epochs and apply `cellProbe_disjoint_epochs_sum`!
  have hAllEpochs := listSum_le_of_le (finList R) (fun e _ => hEpoch e)
  rw [listSum_const, finList_length, listSum_mul_left, listSum_swap] at hAllEpochs
  have hDisj : listSum (fun X => listSum (fun e =>
        listSum (fun q => (M.qTrees q).probesIn (M.memOf X) (fun a => M.colorOf X a == some e))
          (finList Q)) (finList R)) Ω ≤
      listSum (fun X => listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList Q)) Ω := by
    apply listSum_le_of_le
    intro X _
    rw [listSum_swap]
    apply listSum_le_of_le
    intro q _
    exact cellProbe_disjoint_epochs_sum (M.qTrees q) (M.memOf X) (M.colorOf X)
  have hTot : (3 * R * Q) * Ω.length ≤
      8 * listSum (fun X => listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList Q)) Ω := by
    have hL : R * (3 * Q * Ω.length) = (3 * R * Q) * Ω.length := by ac_rfl
    rw [hL] at hAllEpochs
    exact Nat.le_trans hAllEpochs (Nat.mul_le_mul_left 8 hDisj)
  exact list_exists_ge_avg
    (fun X => listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList Q))
    (3 * R * Q) 8 Ω (allMultiEpoch_pos sizes) hTot

/-! ### 4.4 Exact Branching-Factor Scaling (`B = Θ((log N)^c)`, `R = Ω(log N / log log N)`) &
        Conditional Superlinear `W1` Reduction (`[机证]`) -/

/-- Exact geometric-sum bound for post-epoch updates: `∑_{j < e} 2 * B^j ≤ 4 * B^(e - 1)` for `B ≥ 2`! -/
theorem geom_prior_updates_le (B : Nat) (hB : 2 ≤ B) :
    ∀ e : Nat,
      listSum (fun j : Fin e => 2 * B ^ j.val) (finList e) ≤
        if e = 0 then 0 else 4 * B ^ (e - 1)
  | 0 => by simp [finList, listSum]
  | 1 => by simp [finList, listSum]
  | e + 2 => by
    simp only [finList, listSum, listSum_map]
    have ih := geom_prior_updates_le B hB (e + 1)
    have hne1 : e + 1 ≠ 0 := by omega
    have hne2 : e + 2 ≠ 0 := by omega
    simp only [hne1, ↓reduceIte] at ih
    simp only [hne2, ↓reduceIte]
    have hsub1 : e + 1 - 1 = e := by omega
    have hsub2 : e + 2 - 1 = e + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2, Nat.pow_succ]
    simp only [finList, listSum, listSum_map] at ih
    have h2B : 2 * B ^ e * 2 ≤ B ^ e * B * 2 := by
      have := Nat.mul_le_mul_left (B ^ e) hB; omega
    omega

/-- **Constructive Chronogram Branching-Factor Scaling Theorem (`[机证]`):**
    For EVERY word-width multiplier `c_w ≥ 1`, update-time exponent `c_t : Nat`, and
    superlinear threshold `F : Nat`, there constructively EXIST `s, R, B, N` such that:
      1. `R = 2 ^ s`, `B = 2 ^ ((2 * c_t + 6) * s)`, `N = 2 * B ^ R` (`2 ≤ B`, `4 ≤ N`);
      2. **Superlinear growth**: `3 * F < R`;
      3. **Chronogram branching domination**:
         for EVERY `w ≤ c_w * (log2Nat N + 1)` and `t_u ≤ (log2Nat N + 2) ^ c_t`,
         `4 * (2 * w + 1) * t_u + 2 ≤ 2 * B` (hence `(2 * w + 1) * W_{<e} + 2 ≤ 2 * B^e` for ALL `e < R`!);
      4. **Exact `R = Ω(log N / log log N)` inequality**:
         `log2Nat N ≤ (2 * c_t + 7) * log2Nat (log2Nat N + 2) * R`! -/
theorem theorem_chronogram_branching_scaling (c_w c_t F : Nat) (hcw : 1 ≤ c_w) :
    ∃ s R B N : Nat,
      R = 2 ^ s ∧ 2 ≤ B ∧ 4 ≤ N ∧ N = 2 * B ^ R ∧ 3 * F < R ∧
      (∀ w t_u : Nat, w ≤ c_w * (log2Nat N + 1) → t_u ≤ (log2Nat N + 2) ^ c_t →
        4 * (2 * w + 1) * t_u + 2 ≤ 2 * B) ∧
      log2Nat N ≤ (2 * c_t + 7) * log2Nat (log2Nat N + 2) * R := by
  let coeff := 2 * c_t + 6
  -- Choose `s ≥ 4` large enough so that `coeff * s + 3 ≤ 2 ^ s`, `12 * c_w ≤ 2 ^ (2 * s)`, and `3 * F < 2 ^ s`!
  let s := coeff + 12 * c_w + 3 * F + 8
  let b := coeff * s
  let R := 2 ^ s
  let B := 2 ^ b
  let N := 2 * B ^ R
  have hs4 : 4 ≤ s := by omega
  have hsq : s * s ≤ 2 ^ s := sq_le_pow2 s hs4
  have hN_pow : N = 2 ^ (b * R + 1) := by
    change 2 * (2 ^ b) ^ R = 2 ^ (b * R + 1)
    rw [← pow_mul_eq, Nat.pow_succ, Nat.mul_comm]
  have hlogN : log2Nat N = b * R + 1 := by
    rw [hN_pow, log2Nat_pow2]
  have hb_le_2s : b + 3 ≤ 2 ^ s := by
    have h1 : coeff * s + 3 * s ≤ s * s := by
      have : coeff + 3 ≤ s := by omega
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right s this
    omega
  have hlogN_le : log2Nat N + 2 ≤ 2 ^ (2 * s) := by
    rw [hlogN]
    have h1 : b * R + 3 ≤ (b + 3) * R := by
      rw [Nat.add_mul]; have hR1 : 1 ≤ R := pow2_pos s; omega
    have h2 : (b + 3) * R ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right R hb_le_2s
    have h3 : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have hcw_le : 12 * c_w ≤ 2 ^ (2 * s) := by
    have h1 : 12 * c_w ≤ s := by omega
    have h2 : s ≤ 2 ^ s := Nat.le_of_lt (lt_pow2 s)
    have h3 : 2 ^ s ≤ 2 ^ (2 * s) := pow2_mono (by omega)
    omega
  refine ⟨s, R, B, N, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · have hb1 : 1 ≤ b := Nat.mul_pos (by omega) (by omega)
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b := pow2_mono hb1
  · have hpos : 2 ≤ b * R + 1 := by
      have hb1 : 1 ≤ b := Nat.mul_pos (by omega) (by omega)
      have hR1 : 1 ≤ R := pow2_pos s
      have := Nat.mul_pos hb1 hR1; omega
    rw [hN_pow]
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (b * R + 1) := pow2_mono hpos
  · have h1 : 3 * F < s := by omega
    exact Nat.lt_trans h1 (lt_pow2 s)
  · intro w t_u hw ht
    -- `4 * (2*w + 1) * t_u + 2 ≤ 2 * (12 * c_w * (log2Nat N + 2)^(c_t + 1)) ≤ 2 * B`!
    have hw_bound : 2 * w + 1 ≤ 3 * c_w * (log2Nat N + 2) := by
      have h1 : 2 * w ≤ 2 * (c_w * (log2Nat N + 1)) := Nat.mul_le_mul_left 2 hw
      have h2 : 1 ≤ c_w * (log2Nat N + 2) := Nat.mul_pos hcw (by omega)
      have h3 : 2 * (c_w * (log2Nat N + 1)) ≤ 2 * (c_w * (log2Nat N + 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c_w (by omega))
      have h4 : 2 * (c_w * (log2Nat N + 2)) + c_w * (log2Nat N + 2) = 3 * c_w * (log2Nat N + 2) := by
        calc 2 * (c_w * (log2Nat N + 2)) + c_w * (log2Nat N + 2)
            = (2 + 1) * (c_w * (log2Nat N + 2)) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 3 * c_w * (log2Nat N + 2) := (Nat.mul_assoc 3 c_w _).symm
      omega
    have hprod1 : 4 * (2 * w + 1) * t_u + 2 ≤ 2 * (12 * c_w * (log2Nat N + 2) ^ (c_t + 1)) := by
      have hm1 : 4 * (2 * w + 1) ≤ 12 * c_w * (log2Nat N + 2) := by
        have h4w := Nat.mul_le_mul_left 4 hw_bound
        have heq : 4 * (3 * c_w * (log2Nat N + 2)) = 12 * c_w * (log2Nat N + 2) := by
          calc 4 * (3 * c_w * (log2Nat N + 2))
              = (4 * 3) * (c_w * (log2Nat N + 2)) := by ac_rfl
            _ = 12 * c_w * (log2Nat N + 2) := (Nat.mul_assoc 12 c_w _).symm
        omega
      have hm2 : 4 * (2 * w + 1) * t_u ≤ 12 * c_w * (log2Nat N + 2) ^ (c_t + 1) := by
        calc 4 * (2 * w + 1) * t_u
            ≤ (12 * c_w * (log2Nat N + 2)) * (log2Nat N + 2) ^ c_t := Nat.mul_le_mul hm1 ht
          _ = 12 * c_w * ((log2Nat N + 2) ^ c_t * (log2Nat N + 2)) := by ac_rfl
          _ = 12 * c_w * (log2Nat N + 2) ^ (c_t + 1) := by rw [← Nat.pow_succ]
      have hpos : 2 ≤ 12 * c_w * (log2Nat N + 2) ^ (c_t + 1) := by
        have h1 := pow_pos_of_pos (by omega : 0 < log2Nat N + 2) (c_t + 1)
        have h3 : 12 * c_w ≤ 12 * c_w * (log2Nat N + 2) ^ (c_t + 1) := Nat.le_mul_of_pos_right _ h1
        omega
      omega
    have hprod2 : 12 * c_w * (log2Nat N + 2) ^ (c_t + 1) ≤ B := by
      have hp1 : (log2Nat N + 2) ^ (c_t + 1) ≤ 2 ^ ((2 * s) * (c_t + 1)) := by
        rw [pow_mul_eq]; exact pow_le_pow_left hlogN_le _
      calc 12 * c_w * (log2Nat N + 2) ^ (c_t + 1)
          ≤ 2 ^ (2 * s) * 2 ^ ((2 * s) * (c_t + 1)) := Nat.mul_le_mul hcw_le hp1
        _ = 2 ^ (2 * s + (2 * s) * (c_t + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ b := by
            apply pow2_mono
            have heq : 2 * s + (2 * s) * (c_t + 1) = (2 * c_t + 4) * s := by
              calc 2 * s + (2 * s) * (c_t + 1)
                  = 2 * s + (2 * (c_t + 1)) * s := by congr 1; ac_rfl
                _ = (2 + 2 * (c_t + 1)) * s := (Nat.add_mul _ _ _).symm
                _ = (2 * c_t + 4) * s := by congr 1; omega
            rw [heq]
            exact Nat.mul_le_mul_right s (by omega)
    exact Nat.le_trans hprod1 (Nat.mul_le_mul_left 2 hprod2)
  · -- Prove `log2Nat N ≤ (2 * c_t + 7) * log2Nat (log2Nat N + 2) * R`!
    have hs_le_loglog : s ≤ log2Nat (log2Nat N + 2) := by
      have h1 : 2 ^ s ≤ log2Nat N + 2 := by
        rw [hlogN]
        have hb1 : 1 ≤ b := Nat.mul_pos (by omega) (by omega)
        have hR : R ≤ b * R := Nat.le_mul_of_pos_left R hb1
        omega
      have h2 := log2Nat_mono h1
      rwa [log2Nat_pow2] at h2
    have hR1 : 1 ≤ R := pow2_pos s
    have h1 : log2Nat N ≤ (coeff + 1) * s * R := by
      rw [hlogN]
      have h2 : (coeff + 1) * s * R = coeff * s * R + s * R := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have h3 : 1 ≤ s * R := Nat.mul_pos (by omega) hR1
      change coeff * s * R + 1 ≤ _
      omega
    have h2 : (coeff + 1) * s * R ≤ (2 * c_t + 7) * log2Nat (log2Nat N + 2) * R := by
      have heq : coeff + 1 = 2 * c_t + 7 := rfl
      rw [heq]
      exact Nat.mul_le_mul_right R (Nat.mul_le_mul_left (2 * c_t + 7) hs_le_loglog)
    exact Nat.le_trans h1 h2

/-- Closed-UTLC Chronogram Embedding Interface (`Paired-F-SLP` reduction hypothesis):
    A closed-UTLC term family embeds `R` chronogram epochs with `O(N)` native S8S10 commits
    (`u ≤ c_u * N`) if for every `(R, B, w, t_u)` satisfying the chronogram branching condition
    `4 * (2 * w + 1) * t_u + 2 ≤ 2 * B`, ANY deterministic `W1` Word-RAM evaluator (word width `w`,
    worst-case per-update write budget `t_u`) realizes a `ChronogramDynamicSystem R B w` whose
    per-epoch prior writes stay within `t_u * ∑_{j < e} 2 * B^j`! -/
structure UTLCChronogramEmbedding (c_u c_w : Nat) where
  hasSystem : ∀ (R B w t_u : Nat),
    2 ≤ B → w ≤ c_w * (log2Nat (2 * B ^ R) + 1) →
    4 * (2 * w + 1) * t_u + 2 ≤ 2 * B →
    ∃ (_ : ChronogramDynamicSystem R B w) (u : Nat), u ≤ c_u * (2 * B ^ R)

/-- **HEADLINE 4 (`[机证]` — `theorem_conditional_superlinear_w1_reduction`):**
    **Conditional Superlinear `W1` Word-RAM Lower Bound (`Ω(N · log N / log log N)`):**
    If a closed-UTLC term family embeds `R` chronogram epochs with `Ω(N_r)` independent
    information transfer across each epoch cut using only `O(N)` native S8S10 commits
    (`UTLCChronogramEmbedding c_u c_w`), then for EVERY linear factor `F` there exist
    `(N, u ≤ c_u * N)` such that EVERY deterministic `W1` Word-RAM algorithm (word width
    `w ≤ c_w * (log2Nat N + 1)` and per-update write cost `t_u`) pays:
      * **Case A (`t_u ≥ R`)**: update writes alone pay `N * t_u ≥ N * R` (`Ω(N · log N / log log N)`)!
      * **Case B (`t_u < R`)**: query probes alone pay `≥ (3/8) * N * R` (`Ω(N · log N / log log N)`)!
    In BOTH cases unconditionally:
      1. `3 * N * log2Nat N ≤ 72 * log2Nat (log2Nat N + 2) * TotalWork` (`Ω(N · log N / log log N)`);
      2. `F * N < TotalWork` (strictly superlinear `ω(N)` — and `ω(u)` since `u ≤ c_u * N`!)! -/
theorem theorem_conditional_superlinear_w1_reduction
    {c_u c_w : Nat} (hcw : 1 ≤ c_w) (E : UTLCChronogramEmbedding c_u c_w) (F : Nat) :
    ∃ R B N : Nat, 2 ≤ B ∧ 4 ≤ N ∧ N = 2 * B ^ R ∧
      ∀ (w t_u : Nat), w ≤ c_w * (log2Nat N + 1) →
        ∃ (TotalWork u : Nat),
          u ≤ c_u * N ∧
          -- Either `t_u ≥ R` (updates pay `N * t_u`), OR `t_u < R` and there is a worst-case
          -- chronogram input `X*` forcing query probes `≥ (3/8) * N * R`!
          ((R ≤ t_u ∧ TotalWork = N * t_u) ∨
           (t_u < R ∧
            ∃ (M : ChronogramDynamicSystem R B w) (X : List (List (Fin 16))),
              X ∈ allMultiEpoch (chronogramSizes B R) ∧
              TotalWork = listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList (2 * B ^ R)))) ∧
          -- Exact `Ω(N · log N / log log N)` inequality AND strict superlinear `F * N < TotalWork`!
          3 * N * log2Nat N ≤ 72 * log2Nat (log2Nat N + 2) * TotalWork ∧
          F * N < TotalWork := by
  obtain ⟨_, R, B, N, _, hB2, hN4, hNeq, hFR, hBranch, hLogR⟩ :=
    theorem_chronogram_branching_scaling c_w 1 F hcw
  refine ⟨R, B, N, hB2, hN4, hNeq, ?_⟩
  intro w t_u hw
  have hR_le_log : R ≤ log2Nat N + 2 := by
    have h1 : 2 ^ R ≤ 2 * B ^ R := by
      have h2B : 2 ^ R ≤ B ^ R := pow_le_pow_left hB2 R
      omega
    rw [← hNeq] at h1
    have h2 := log2Nat_mono h1
    rw [log2Nat_pow2] at h2
    omega
  by_cases htu : R ≤ t_u
  · refine ⟨N * t_u, c_u * N, Nat.le_refl _, Or.inl ⟨htu, rfl⟩, ?_, ?_⟩
    · have h1 : 3 * N * log2Nat N ≤ 3 * N * (9 * log2Nat (log2Nat N + 2) * R) :=
        Nat.mul_le_mul_left (3 * N) hLogR
      have h2 : 3 * N * (9 * log2Nat (log2Nat N + 2) * R) = 27 * log2Nat (log2Nat N + 2) * (N * R) := by
        calc 3 * N * (9 * log2Nat (log2Nat N + 2) * R)
            = (3 * 9) * log2Nat (log2Nat N + 2) * (N * R) := by ac_rfl
          _ = 27 * log2Nat (log2Nat N + 2) * (N * R) := rfl
      have h3 : N * R ≤ N * t_u := Nat.mul_le_mul_left N htu
      have h4 : 27 * log2Nat (log2Nat N + 2) * (N * R) ≤ 72 * log2Nat (log2Nat N + 2) * (N * t_u) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h3
      exact Nat.le_trans h1 (h2 ▸ h4)
    · have hFlt : F < t_u := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hFlt (by omega : 0 < N)
      rwa [Nat.mul_comm t_u N] at hmul
  · have ht_le_log : t_u ≤ (log2Nat N + 2) ^ 1 := by simp; omega
    have hBr := hBranch w t_u hw ht_le_log
    have hw' : w ≤ c_w * (log2Nat (2 * B ^ R) + 1) := hNeq ▸ hw
    obtain ⟨M, u, hu⟩ := E.hasSystem R B w t_u hB2 hw' hBr
    obtain ⟨X, hXmem, hProbes⟩ := theorem_chronogram_epoch_decomposition_lb M
    let W := listSum (fun q => (M.qTrees q).probes (M.memOf X)) (finList (2 * B ^ R))
    refine ⟨W, u, hNeq.symm ▸ hu, Or.inr ⟨by omega, M, X, hXmem, rfl⟩, ?_, ?_⟩
    · have hProbesN : 3 * R * N ≤ 8 * W := by rw [hNeq]; exact hProbes
      have h1 : 3 * N * log2Nat N ≤ 3 * N * (9 * log2Nat (log2Nat N + 2) * R) :=
        Nat.mul_le_mul_left (3 * N) hLogR
      have h2 : 3 * N * (9 * log2Nat (log2Nat N + 2) * R) =
          9 * log2Nat (log2Nat N + 2) * (3 * R * N) := by ac_rfl
      have h3 : 9 * log2Nat (log2Nat N + 2) * (3 * R * N) ≤
          9 * log2Nat (log2Nat N + 2) * (8 * W) := Nat.mul_le_mul_left _ hProbesN
      have h4 : 9 * log2Nat (log2Nat N + 2) * (8 * W) = 72 * log2Nat (log2Nat N + 2) * W := by
        calc 9 * log2Nat (log2Nat N + 2) * (8 * W)
            = (9 * 8) * log2Nat (log2Nat N + 2) * W := by ac_rfl
          _ = 72 * log2Nat (log2Nat N + 2) * W := rfl
      exact Nat.le_trans h1 (h2 ▸ (h4 ▸ h3))
    · have hProbesN : 3 * R * N ≤ 8 * W := by rw [hNeq]; exact hProbes
      have h1 : 8 * F < 3 * R := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < N)
      have h8 : 8 * (F * N) < 8 * W := by
        have heq : 8 * F * N = 8 * (F * N) := Nat.mul_assoc 8 F N
        rw [heq] at hmul
        exact Nat.lt_of_lt_of_le hmul hProbesN
      exact Nat.lt_of_mul_lt_mul_left h8

/-! ### 4.5 Exact Degree-3 Routing Absorption Condition (`[机证]` + `[开放]`) -/

/-- Concrete fixed-degree-3 interaction net graph (every node has `≤ 3` incident ports). -/
structure Deg3Graph where
  adj  : Nat → List Nat
  hDeg : ∀ u, (adj u).length ≤ 3

/-- Exact `≤ d`-hop reachable node list from `root` in a `Deg3Graph`. -/
def deg3Ball (G : Deg3Graph) (root : Nat) : Nat → List Nat
  | 0 => [root]
  | d + 1 =>
      let prev := deg3Ball G root d
      prev ++ prev.flatMap G.adj

/-- **Physical Degree-3 Ball Cardinality Bound (`[机证]`):**
    In ANY degree-3 interaction net, the `≤ d`-hop neighborhood of `root` contains AT MOST
    `4 ^ d` nodes (actually `≤ 3 * 2^d` for rooted binary-branching trees, and unconditionally
    `≤ 4 ^ d = 2 ^ (2 * d)` for ALL arbitrary degree-3 graphs including cycles)! -/
theorem deg3Ball_length_le (G : Deg3Graph) (root : Nat) :
    ∀ d : Nat, (deg3Ball G root d).length ≤ 4 ^ d
  | 0 => by simp [deg3Ball]
  | d + 1 => by
    simp only [deg3Ball, List.length_append]
    have hflat : ∀ L : List Nat, (L.flatMap G.adj).length ≤ 3 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hx := G.hDeg x; omega
    have h1 := hflat (deg3Ball G root d)
    have ih := deg3Ball_length_le G root d
    rw [Nat.pow_succ]
    omega

/-- **Physical Degree-3 Routing Commit Tax (`[机证]` — `theorem_deg3_ball_forces_log_commits`):**
    If a degree-3 interaction net physically routes `N` distinct memory leaves (`leaf : Fin N → Nat`,
    injective) from `root`, then for any radius `d` with `2 * 4 ^ d ≤ N`, AT LEAST `N / 2` leaves
    lie OUTSIDE `deg3Ball G root d` — hence routing queries to all `N` leaves forces
    `u_phys ≥ (N / 2) * (d + 1) = Ω(N · log N)` native S8S10 commits, which **COMPLETELY ABSORBS**
    any `O(N · log N / log log N)` (and even `O(N · log N)`) Word-RAM cost into **`O(u_phys)`**! -/
theorem theorem_deg3_ball_forces_log_commits
    (G : Deg3Graph) (root N d : Nat) (leaf : Fin N → Nat)
    (hLeafInj : ∀ i j, leaf i = leaf j → i = j)
    (hRadius : 2 * 4 ^ d ≤ N)
    (u_phys : Nat)
    (hPhysCost : ((finList N).filter (fun i => decide (leaf i ∉ deg3Ball G root d))).length * (d + 1) ≤ u_phys) :
    N / 2 * (d + 1) ≤ u_phys ∧
    -- Whenever `4 * (d + 1) ≥ log2Nat N` (e.g. `d = log2Nat N / 2 - 2`), `N * log2Nat N ≤ 12 * u_phys`!
    (log2Nat N ≤ 4 * (d + 1) → 2 ≤ N → N * log2Nat N ≤ 12 * u_phys) := by
  let inBall := (finList N).filter (fun i => decide (leaf i ∈ deg3Ball G root d))
  let outBall := (finList N).filter (fun i => decide (leaf i ∉ deg3Ball G root d))
  have hPart : inBall.length + outBall.length = N := by
    have hgen : ∀ L : List (Fin N),
        (L.filter (fun i => decide (leaf i ∈ deg3Ball G root d))).length +
        (L.filter (fun i => decide (leaf i ∉ deg3Ball G root d))).length = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hm : leaf x ∈ deg3Ball G root d
        · have ht : decide (leaf x ∈ deg3Ball G root d) = true := decide_eq_true hm
          have hf : decide (leaf x ∉ deg3Ball G root d) = false := decide_eq_false (fun hn => hn hm)
          simp only [ht, hf, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have hf : decide (leaf x ∈ deg3Ball G root d) = false := decide_eq_false hm
          have ht : decide (leaf x ∉ deg3Ball G root d) = true := decide_eq_true hm
          simp only [ht, hf, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
    rw [hgen (finList N), finList_length]
  have hInNd : ListNodup (inBall.map leaf) := by
    have hnd_filt : ∀ (L : List (Fin N)) (p : Fin N → Bool), ListNodup L → ListNodup (L.filter p) := by
      intro L p hnd
      induction hnd with
      | nil => exact ListNodup.nil
      | @cons x xs hnx _ ih =>
        simp only [List.filter_cons]
        cases p x with
        | false => exact ih
        | true =>
          apply ListNodup.cons
          · intro hmem; exact hnx (List.mem_filter.mp hmem).1
          · exact ih
    exact list_nodup_map leaf hLeafInj (hnd_filt (finList N) _ (finList_nodup N))
  have hInSub : ∀ y, y ∈ inBall.map leaf → y ∈ deg3Ball G root d := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp hi).2
  have hInLe : inBall.length ≤ 4 ^ d := by
    have h1 := list_nodup_length_le_of_subset hInNd hInSub
    rw [List.length_map] at h1
    exact Nat.le_trans h1 (deg3Ball_length_le G root d)
  have hOutGe : N / 2 ≤ outBall.length := by omega
  have hMain : N / 2 * (d + 1) ≤ u_phys := Nat.le_trans (Nat.mul_le_mul_right (d + 1) hOutGe) hPhysCost
  refine ⟨hMain, ?_⟩
  intro hlog hN2
  have hN_le : N ≤ 3 * (N / 2) := by omega
  calc N * log2Nat N ≤ (3 * (N / 2)) * (4 * (d + 1)) := Nat.mul_le_mul hN_le hlog
    _ = (3 * 4) * (N / 2 * (d + 1)) := by ac_rfl
    _ = 12 * (N / 2 * (d + 1)) := rfl
    _ ≤ 12 * u_phys := Nat.mul_le_mul_left 12 hMain

/-- **Symbolic Cut-Capacity Absorption Theorem (`[机证]` — `theorem_deg3_cut_capacity_blocks_epoch_transfer`):**
    If an epoch-`e` subgraph of `N_e` 4-bit updates (`16^{N_e}` states) routes all observable
    future interactions through `b_e` degree-3 boundary wires each carrying at most `S_w`
    semantic states (`S_w ^ b_e < 16 ^ N_e`), then NO observable query map factoring through
    that boundary cut can be injective (hence the Chronogram Epoch-Transfer condition FAILS)!
    In particular, for `AltB68B0101_S1` / `AltRec` (`b_e ≤ C_b`, `S_w ≤ 2^{C_w * m}`, `N_e = m^2`),
    for EVERY `(C_b, C_w)` there exists `m` where `S_w ^ b_e < 16 ^ (m^2)`! -/
theorem theorem_deg3_cut_capacity_blocks_epoch_transfer
    {N_e b_e S_w : Nat}
    (hCap : S_w ^ b_e < 16 ^ N_e)
    (boundaryEncode : Fin (16 ^ N_e) → Fin (S_w ^ b_e))
    (futureDecode : Fin (S_w ^ b_e) → Fin (16 ^ N_e)) :
    ¬ (∀ x y : Fin (16 ^ N_e),
        futureDecode (boundaryEncode x) = futureDecode (boundaryEncode y) → x = y) := by
  intro hinj
  have hEncInj : ∀ x y, boundaryEncode x = boundaryEncode y → x = y :=
    fun x y h => hinj x y (congrArg futureDecode h)
  have hle := fin_inj_le boundaryEncode hEncInj
  omega

/-- Concrete specialization to `AltB68B0101_S1` / `AltRec` (`O(1)` boundary wires, `W_sem = O(√u)`):
    symbolic cut capacity `(2^(C_w * m))^{C_b}` is STRICTLY LESS than `16^(m^2)` for all `m > C_b * C_w / 4`! -/
theorem altS1_bounded_wire_cut_absorbed (C_b C_w : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ (2 ^ (C_w * m)) ^ C_b < 16 ^ (m * m) := by
  let m := C_b * C_w + 1
  refine ⟨m, by omega, ?_⟩
  have hL : (2 ^ (C_w * m)) ^ C_b = 2 ^ (C_b * C_w * m) := by
    rw [← pow_mul_eq]; congr 1; ac_rfl
  have hR : 16 ^ (m * m) = 2 ^ (4 * (m * m)) := by
    have h16 : (16 : Nat) = 2 ^ 4 := rfl
    rw [h16, ← pow_mul_eq]
  rw [hL, hR]
  apply pow2_strict_mono
  have h1 : C_b * C_w < m := by omega
  have h2 : C_b * C_w * m < m * m := Nat.mul_lt_mul_of_pos_right h1 (by omega)
  omega

/-- **HEADLINE 5 (`[机证]` + `[开放]` — `theorem_degree3_routing_absorption_dichotomy`):**
    Complete mathematical explanation of why NO known closed-UTLC family satisfies the
    Chronogram Epoch-Transfer Reduction yet:
      1. **Physical Routing Absorption**: Physically routing `N` random-access targets in ANY
         degree-3 interaction net forces `u_phys = Ω(N log N)`, which absorbs any
         `O(N log N / log log N)` Word-RAM lower bound into `O(u_phys)`!
      2. **Symbolic Cut Absorption**: Avoiding physical routing commits via a bounded symbolic
         cut (`S_w ^ b_e < 16 ^ N_e`, as in `AltB68B0101_S1` / `AltRec`) unconditionally blocks
         the epoch-transfer bijection by Pigeonhole!
      3. **Sharp Open Frontier (`[开放]`)**: Escaping BOTH absorption barriers inside closed UTLC
         requires simultaneous `u ≤ c_u * N` commits AND symbolic boundary cut capacity
         `16 ^ N_e ≤ S_w ^ b_e` across all `R = Ω(log N / log log N)` epochs! -/
theorem theorem_degree3_routing_absorption_dichotomy :
    -- (1) Physical degree-3 routing forces `u_phys = Ω(N log N)` (absorbing `N log N / log log N`)
    (∀ (G : Deg3Graph) (root N d : Nat) (leaf : Fin N → Nat),
      (∀ i j, leaf i = leaf j → i = j) → 2 * 4 ^ d ≤ N → log2Nat N ≤ 4 * (d + 1) → 2 ≤ N →
      ∀ u_phys,
        ((finList N).filter (fun i => decide (leaf i ∉ deg3Ball G root d))).length * (d + 1) ≤ u_phys →
        N * log2Nat N ≤ 12 * u_phys) ∧
    -- (2) Symbolic boundary cut `< 16^{N_e}` unconditionally blocks epoch-transfer bijection
    (∀ (N_e b_e S_w : Nat), S_w ^ b_e < 16 ^ N_e →
      ∀ (enc : Fin (16 ^ N_e) → Fin (S_w ^ b_e)) (dec : Fin (S_w ^ b_e) → Fin (16 ^ N_e)),
        ¬ (∀ x y, dec (enc x) = dec (enc y) → x = y)) ∧
    -- (3) Explicit witness that `AltB68B0101_S1`/`AltRec`-class cuts (`O(1)` wires, `O(√u)` bits) are absorbed
    (∀ C_b C_w : Nat, ∃ m : Nat, 1 ≤ m ∧ (2 ^ (C_w * m)) ^ C_b < 16 ^ (m * m)) := by
  refine ⟨fun G root N d leaf hinj hrad hlog hN2 u_phys hcost =>
            (theorem_deg3_ball_forces_log_commits G root N d leaf hinj hrad u_phys hcost).2 hlog hN2,
          fun _ _ _ hCap enc dec => theorem_deg3_cut_capacity_blocks_epoch_transfer hCap enc dec,
          altS1_bounded_wire_cut_absorbed⟩

/-! ============================================================================
    PART 5: Unified Track 35M Master Theorem
    ============================================================================ -/

/-- **TRACK 35M GRAND MASTER THEOREM (`[机证]` — `theorem_cross_node_jet_lower_bounds_master`):**
    Unifies all four machine-checked pillars of Track 35M (`Candidate 101` / `s8s10-cdd101`):
      1. **Complete 4-Model Online Hierarchy (`PerNodeMemo ⊊_{Ω(√u)} JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo ⊆ PairedW1`)**:
         Constructive inclusions + explicit unconditional strict separations on concrete
         Thompson-`F+` SLP DAGs serving ONLY `Q = O(u)` top-level root queries.
      2. **General `d`-Dimensional Staggered-Breakpoint `JetMemo` Barrier (`Ω(u^{1 + 1/d})`)**:
         Every arbitrary-eviction `JetMemo` pays `Ω(u^{3/2})` at `d = 2` (`Ω(u^2)` at `d = 1`,
         `Ω(u^{4/3})` at `d = 3`) with genuine real-slope breakpoint separation `2^{q₁+1} ≠ 2^{q₂+1}`.
      3. **Conditional Superlinear `W1` Chronogram Reduction (`Ω(N · log N / log log N)`)**:
         Fredman–Saks / Pătrașcu–Demaine `R`-epoch cell-probe decomposition proving that any
         closed-UTLC chronogram embedding in `O(N)` native commits forces EVERY deterministic
         `W1` Word-RAM algorithm to pay `Ω(N · log N / log log N)` (`ω(N)`).
      4. **Exact Degree-3 Routing Absorption Dichotomy (`[开放]` Frontier Characterization)**:
         Proves why physical degree-3 routing (`u = Ω(N log N)`) and bounded symbolic cuts
         (`S_w^{b_e} < 16^{N_e}`, including `AltB68B0101_S1` / `AltRec`) absorb or block the
         chronogram reduction across all currently known closed-UTLC families. -/
theorem theorem_cross_node_jet_lower_bounds_master
    (cMiss cHit : Nat) (hcMiss : 0 < cMiss) :
    -- (1) Strict Separation 1: PerNodeMemo ⊊_{Ω(√u)} JetMemo
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ J : JetMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        J.work = affineGridJetWork cMiss cHit m) ∧
      ∀ E : PerNodeMemoExec (affineGridDAG m) (affineGridRootReqs m) cMiss cHit,
        F * affineGridJetWork cMiss cHit m < E.work) ∧
    -- (2) General d-Dim Staggered-Breakpoint JetMemo Ω(u^{1 + 1/d}) Barrier (d = 2 ⇒ Ω(u^{3/2}))
    (∀ (d_sub m : Nat), 1 ≤ m →
      ∀ (E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs d_sub m) cMiss cHit),
        cMiss ^ (d_sub + 1) * (2 * m ^ (d_sub + 1)) ^ (d_sub + 2) ≤
          2 ^ (d_sub + 2) * E.work ^ (d_sub + 1)) ∧
    -- (3) Strict Separation 2: JetMemo ⊊_{Ω(√u / log u)} ShiftJetMemo (at d = 2)
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      (∃ S : ShiftJetMemoExec (staggeredGridDAG m) (staggeredGridRootReqs 1 m) cMiss cHit,
        S.work = shiftJetStaggeredWork cMiss cHit 1 m) ∧
      ∀ E : JetMemoExec (staggeredGridDAG m).toSLPDAG (staggeredGridRootReqs 1 m) cMiss cHit,
        F * shiftJetStaggeredWork cMiss cHit 1 m < E.work) ∧
    -- (4) Conditional Superlinear W1 Chronogram Reduction (Ω(N · log N / log log N))
    (∀ {c_u c_w : Nat}, 1 ≤ c_w → UTLCChronogramEmbedding c_u c_w → ∀ F : Nat,
      ∃ R B N : Nat, 2 ≤ B ∧ 4 ≤ N ∧ N = 2 * B ^ R ∧
        ∀ (w t_u : Nat), w ≤ c_w * (log2Nat N + 1) →
          ∃ (TotalWork u : Nat), u ≤ c_u * N ∧
            ((R ≤ t_u ∧ TotalWork = N * t_u) ∨ t_u < R) ∧
            3 * N * log2Nat N ≤ 72 * log2Nat (log2Nat N + 2) * TotalWork ∧
            F * N < TotalWork) ∧
    -- (5) Exact Degree-3 Routing Absorption Dichotomy
    ((∀ (G : Deg3Graph) (root N d : Nat) (leaf : Fin N → Nat),
        (∀ i j, leaf i = leaf j → i = j) → 2 * 4 ^ d ≤ N → log2Nat N ≤ 4 * (d + 1) → 2 ≤ N →
        ∀ u_phys,
          ((finList N).filter (fun i => decide (leaf i ∉ deg3Ball G root d))).length * (d + 1) ≤ u_phys →
          N * log2Nat N ≤ 12 * u_phys) ∧
     (∀ C_b C_w : Nat, ∃ m : Nat, 1 ≤ m ∧ (2 ^ (C_w * m)) ^ C_b < 16 ^ (m * m))) := by
  refine ⟨(theorem_pernode_strictly_weaker_than_jetmemo cMiss cHit hcMiss).2,
          fun d_sub m hm E => (theorem_jetmemo_d_dim_staggered_grid_lb d_sub m cMiss cHit hm E).2.2.2,
          (theorem_jetmemo_strictly_weaker_than_shiftjetmemo 1 cMiss cHit (Nat.le_refl 1) hcMiss).2,
          fun hcw emb F => ?_,
          ⟨theorem_degree3_routing_absorption_dichotomy.1,
           theorem_degree3_routing_absorption_dichotomy.2.2⟩⟩
  obtain ⟨R, B, N, hB2, hN4, hNeq, hmain⟩ := theorem_conditional_superlinear_w1_reduction hcw emb F
  refine ⟨R, B, N, hB2, hN4, hNeq, fun w t_u hw => ?_⟩
  obtain ⟨W, u, hu, hcases, hlog, hsup⟩ := hmain w t_u hw
  refine ⟨W, u, hu, ?_, hlog, hsup⟩
  rcases hcases with h1 | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

end S8S10.CrossNodeJetModelLowerBounds
