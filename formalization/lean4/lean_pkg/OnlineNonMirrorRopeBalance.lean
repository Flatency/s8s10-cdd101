/-!
# Sprint 30 — Track 30C (`Candidate 101` / `s8s10-cdd101`):
# Online Non-Mirror Balanced Rope & Summary-Augmented Evaluation (`Keystone G3`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`,
zero custom axioms, zero `native_decide`).

Formalizes and machine-checks:
  - Part 1: Arbitrary non-abelian group interface (`NonAbelianGroup`, zero commutativity)
            and power algebra (`gpow`, `inv_mul_rev`).
  - Part 2: Persistent non-abelian `Rope` (`leaf`, `cat`, `inv`, `pow`), AVL balance
            invariant (`IsBalanced`), Fibonacci weight lower bound (`isBalanced_minWeight_le`),
            exact logarithmic height bound (`isBalanced_height_le_two_log2_add_one`:
            `r.height ≤ 2 * Nat.log2 r.weight + 1`), and honest exponential-unfolded-length
            barrier (`theorem_exp_unfolded_height_lower_bound`).
  - Part 3: Persistent non-abelian rotations (`rotLeft`, `rotRight`) and persistent
            AVL join (`joinBalanced`) with exact semantic preservation (`rotLeft_eval_eq`,
            `rotRight_eval_eq`, `joinBalanced_eval_eq`), weight preservation, height bounds,
            and balance preservation (`joinBalanced_isBalanced`).
  - Part 4: Adversarial left-associative non-mirror append chains (`foldUnbalanced`
            vs `foldBalanced`) proving `theorem_balanced_rope_depth_ologn`.
  - Part 5: Summary-augmented balanced rope evaluation (`SummaryTrace`), exact semantic
            soundness (`evalSummaryRope_eq_act`), per-query `O(B · log N)` bound,
            `theorem_summary_balanced_rope_eval_ologu` (`O(u log u)` total `eval_ops`),
            and strict asymptotic separation
            `theorem_unbalanced_omega_u32_vs_balanced_oulogu`.
  - Part 6: Unified master theorem `online_nonmirror_rope_balance_master`.
-/

namespace S8S10.OnlineNonMirrorRopeBalance

universe u v

/-! ## Part 1: Arbitrary Non-Abelian Group Interface (Zero Commutativity) -/

/-- Non-abelian group structure capturing Thompson's group `F` / `F⁺` (associativity
    and inverses only; NO commutativity axiom). -/
structure NonAbelianGroup (α : Type u) where
  id : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  id_mul : ∀ a : α, mul id a = a
  mul_id : ∀ a : α, mul a id = a
  inv_mul : ∀ a : α, mul (inv a) a = id
  mul_inv : ∀ a : α, mul a (inv a) = id

/-- Natural-number power `a^e` in any non-abelian group. -/
def gpow {α : Type u} (G : NonAbelianGroup α) (a : α) : Nat → α
  | 0 => G.id
  | n + 1 => G.mul (gpow G a n) a

theorem gpow_zero {α : Type u} (G : NonAbelianGroup α) (a : α) :
    gpow G a 0 = G.id := rfl

theorem gpow_one {α : Type u} (G : NonAbelianGroup α) (a : α) :
    gpow G a 1 = a := by
  simp [gpow, G.id_mul]

theorem gpow_add {α : Type u} (G : NonAbelianGroup α) (a : α) (m n : Nat) :
    gpow G a (m + n) = G.mul (gpow G a m) (gpow G a n) := by
  induction n with
  | zero =>
    simp [gpow, G.mul_id]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, gpow, ih, gpow, G.mul_assoc]

theorem inv_unique_left {α : Type u} (G : NonAbelianGroup α) {a b : α}
    (h : G.mul b a = G.id) : b = G.inv a := by
  calc
    b = G.mul b G.id := (G.mul_id b).symm
    _ = G.mul b (G.mul a (G.inv a)) := by rw [G.mul_inv]
    _ = G.mul (G.mul b a) (G.inv a) := (G.mul_assoc b a (G.inv a)).symm
    _ = G.mul G.id (G.inv a) := by rw [h]
    _ = G.inv a := G.id_mul (G.inv a)

theorem inv_mul_rev {α : Type u} (G : NonAbelianGroup α) (a b : α) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply inv_unique_left G
  calc
    G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)
        = G.mul (G.inv b) (G.mul (G.inv a) (G.mul a b)) := G.mul_assoc _ _ _
    _ = G.mul (G.inv b) (G.mul (G.mul (G.inv a) a) b) := by rw [G.mul_assoc]
    _ = G.mul (G.inv b) (G.mul G.id b) := by rw [G.inv_mul]
    _ = G.mul (G.inv b) b := by rw [G.id_mul]
    _ = G.id := G.inv_mul b

/-! ## Part 2: Persistent Non-Abelian Rope & Exact AVL Height Bound -/

/-- Persistent non-abelian rope AST over Thompson-`F⁺` / arbitrary group generators. -/
inductive Rope (α : Type u) where
  | leaf (x : α) : Rope α
  | cat (l r : Rope α) : Rope α
  | inv (c : Rope α) : Rope α
  | pow (b : Rope α) (e : Nat) : Rope α

/-- Exact denotational semantics of a `Rope` in any non-abelian group `G`. -/
def Rope.eval {α : Type u} (G : NonAbelianGroup α) : Rope α → α
  | .leaf x => x
  | .cat l r => G.mul (l.eval G) (r.eval G)
  | .inv c => G.inv (c.eval G)
  | .pow b e => gpow G (b.eval G) e

/-- Height of the `Cat` tree (`leaf`, `inv`, `pow` are atomic blocks of `Cat`-height `0`). -/
def Rope.height {α : Type u} : Rope α → Nat
  | .leaf _ => 0
  | .cat l r => max l.height r.height + 1
  | .inv _ => 0
  | .pow _ _ => 0

/-- Weight = number of atomic `Cat`-leaves (`≥ 1` for every rope). -/
def Rope.weight {α : Type u} : Rope α → Nat
  | .leaf _ => 1
  | .cat l r => l.weight + r.weight
  | .inv _ => 1
  | .pow _ _ => 1

theorem Rope.weight_pos {α : Type u} (r : Rope α) : 1 ≤ r.weight := by
  induction r with
  | leaf _ => exact Nat.le_refl 1
  | inv _ => exact Nat.le_refl 1
  | pow _ _ => exact Nat.le_refl 1
  | cat l r ihl ihr =>
    simp [Rope.weight]
    omega

/-- AVL balance invariant on persistent `Rope` nodes. -/
def Rope.IsBalanced {α : Type u} : Rope α → Prop
  | .leaf _ => True
  | .inv c => c.IsBalanced
  | .pow b _ => b.IsBalanced
  | .cat l r => l.IsBalanced ∧ r.IsBalanced ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Minimum number of leaves (`minWeight h`) of an AVL-balanced rope of height `h`
    (Fibonacci lower bound: `1, 2, 3, 5, 8, ...`). -/
def minWeight : Nat → Nat
  | 0 => 1
  | 1 => 2
  | h + 2 => minWeight (h + 1) + minWeight h

theorem minWeight_mono_step (h : Nat) : minWeight h ≤ minWeight (h + 1) := by
  induction h with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      simp [minWeight]

theorem minWeight_mono {a b : Nat} (hab : a ≤ b) : minWeight a ≤ minWeight b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (minWeight_mono_step _)

theorem isBalanced_minWeight_le {α : Type u} (r : Rope α) (hb : r.IsBalanced) :
    minWeight r.height ≤ r.weight := by
  induction r with
  | leaf _ => exact Nat.le_refl 1
  | inv _ _ => exact Nat.le_refl 1
  | pow _ _ _ => exact Nat.le_refl 1
  | cat l r ihl ihr =>
    rcases hb with ⟨hbl, hbr, hlr, hrl⟩
    have wl := ihl hbl
    have wr := ihr hbr
    simp only [Rope.height, Rope.weight]
    by_cases hcmp : l.height ≤ r.height
    · have hmax : max l.height r.height = r.height := Nat.max_eq_right hcmp
      rw [hmax]
      cases hr : r.height with
      | zero =>
        simp [minWeight]
        have := l.weight_pos
        have := r.weight_pos
        omega
      | succ k =>
        have hlge : k ≤ l.height := by omega
        have hml : minWeight k ≤ minWeight l.height := minWeight_mono hlge
        have hmr : minWeight (k + 1) ≤ r.weight := by rw [← hr]; exact wr
        simp [minWeight]
        omega
    · have hmax : max l.height r.height = l.height := Nat.max_eq_left (by omega)
      rw [hmax]
      cases hl : l.height with
      | zero =>
        omega
      | succ k =>
        have hrge : k ≤ r.height := by omega
        have hmr : minWeight k ≤ minWeight r.height := minWeight_mono hrge
        have hml : minWeight (k + 1) ≤ l.weight := by rw [← hl]; exact wl
        simp [minWeight]
        omega

theorem pow2_le_minWeight_two_mul (k : Nat) : 2 ^ k ≤ minWeight (2 * k) := by
  induction k with
  | zero => decide
  | succ j ih =>
    have h1 : 2 * (j + 1) = (2 * j) + 2 := by omega
    rw [h1, minWeight]
    have hm : minWeight (2 * j) ≤ minWeight (2 * j + 1) := minWeight_mono_step (2 * j)
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    omega

theorem pow2_half_le_minWeight (h : Nat) : 2 ^ (h / 2) ≤ minWeight h := by
  have h1 : 2 ^ (h / 2) ≤ minWeight (2 * (h / 2)) := pow2_le_minWeight_two_mul (h / 2)
  have h2 : 2 * (h / 2) ≤ h := by omega
  exact Nat.le_trans h1 (minWeight_mono h2)

/-- Pure `Init` helper: `2^k ≤ n` implies `k ≤ Nat.log2 n`. -/
theorem le_log2_of_pow2_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    have hge2 : 2 ≤ n := by
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      omega
    have hdiv : 2 ^ j ≤ n / 2 := by omega
    have hj : j ≤ Nat.log2 (n / 2) := ih hdiv
    rw [Nat.log2_def]
    simp [hge2]
    omega

/-- Pure `Init` helper: `0 < n` implies `2 ^ Nat.log2 n ≤ n`. -/
theorem pow2_log2_le : ∀ n : Nat, 0 < n → 2 ^ Nat.log2 n ≤ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih hpos
  rw [Nat.log2_def]
  by_cases h2 : 2 ≤ k
  · simp only [h2, ↓reduceIte]
    have hlt : k / 2 < k := by omega
    have hpos2 : 0 < k / 2 := by omega
    have hsub : 2 ^ Nat.log2 (k / 2) ≤ k / 2 := ih (k / 2) hlt hpos2
    rw [Nat.pow_succ]
    omega
  · simp only [h2, ↓reduceIte]
    omega

/-- **Exact AVL Logarithmic Height Bound (`[机证]`):**
    Every AVL-balanced non-abelian rope satisfies `height ≤ 2 * log2(weight) + 1`. -/
theorem isBalanced_height_le_two_log2_add_one {α : Type u} (r : Rope α) (hb : r.IsBalanced) :
    r.height ≤ 2 * Nat.log2 r.weight + 1 := by
  have h1 : 2 ^ (r.height / 2) ≤ minWeight r.height := pow2_half_le_minWeight r.height
  have h2 : minWeight r.height ≤ r.weight := isBalanced_minWeight_le r hb
  have h3 : 2 ^ (r.height / 2) ≤ r.weight := Nat.le_trans h1 h2
  have h4 : r.height / 2 ≤ Nat.log2 r.weight := le_log2_of_pow2_le h3
  omega

/-- Upper bound on weight of any binary `Cat`-tree of height `h`: `weight ≤ 2 ^ height`. -/
theorem weight_le_pow2_height {α : Type u} (r : Rope α) : r.weight ≤ 2 ^ r.height := by
  induction r with
  | leaf _ => simp [Rope.weight, Rope.height]
  | inv _ _ => simp [Rope.weight, Rope.height]
  | pow _ _ _ => simp [Rope.weight, Rope.height]
  | cat l r ihl ihr =>
    simp only [Rope.weight, Rope.height]
    have hml : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hp : 2 ^ (max l.height r.height + 1) = 2 ^ max l.height r.height + 2 ^ max l.height r.height := by
      rw [Nat.pow_succ]
      omega
    omega

/-- **Honest Frontier Theorem (`[机证]` — Exponential Unfolded-Length Height Barrier):**
    Even under optimal balancing, any binary `Cat`-rope whose unfolded leaf count satisfies
    `2 ^ m ≤ r.weight` MUST have height `m ≤ r.height` (explaining formally why pure binary
    tree rebalancing cannot reduce `AltB68B0101_S1(m)`'s height below `Ω(m) = Ω(√u)` when
    `unfolded_len ≈ 12.5^m`). -/
theorem theorem_exp_unfolded_height_lower_bound {α : Type u} (r : Rope α) (m : Nat)
    (hw : 2 ^ m ≤ r.weight) : m ≤ r.height := by
  have h1 : 2 ^ m ≤ 2 ^ r.height := Nat.le_trans hw (weight_le_pow2_height r)
  by_cases hle : m ≤ r.height
  · exact hle
  · have hgt : r.height + 1 ≤ m := by omega
    have h2 : 2 ^ (r.height + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hgt
    have h3 : 2 ^ r.height < 2 ^ (r.height + 1) := by
      have hp1 : 1 ≤ 2 ^ r.height := Nat.one_le_pow r.height 2 (by omega)
      rw [Nat.pow_succ]
      omega
    omega

/-! ## Part 3: Persistent Non-Abelian Rotations & Persistent AVL Join (`joinBalanced`) -/

/-- Single persistent left rotation: `A · (B · C) ↦ (A · B) · C`. -/
def rotLeft {α : Type u} : Rope α → Rope α
  | .cat a (.cat b c) => .cat (.cat a b) c
  | r => r

/-- Single persistent right rotation: `(A · B) · C ↦ A · (B · C)`. -/
def rotRight {α : Type u} : Rope α → Rope α
  | .cat (.cat a b) c => .cat a (.cat b c)
  | r => r

theorem rotLeft_eval_eq {α : Type u} (G : NonAbelianGroup α) (r : Rope α) :
    (rotLeft r).eval G = r.eval G := by
  cases r with
  | cat a bc =>
    cases bc with
    | cat b c => simp [rotLeft, Rope.eval, G.mul_assoc]
    | leaf _ => rfl
    | inv _ => rfl
    | pow _ _ => rfl
  | leaf _ => rfl
  | inv _ => rfl
  | pow _ _ => rfl

theorem rotRight_eval_eq {α : Type u} (G : NonAbelianGroup α) (r : Rope α) :
    (rotRight r).eval G = r.eval G := by
  cases r with
  | cat ab c =>
    cases ab with
    | cat a b => simp [rotRight, Rope.eval, G.mul_assoc]
    | leaf _ => rfl
    | inv _ => rfl
    | pow _ _ => rfl
  | leaf _ => rfl
  | inv _ => rfl
  | pow _ _ => rfl

theorem rotLeft_weight {α : Type u} (r : Rope α) : (rotLeft r).weight = r.weight := by
  cases r with
  | cat a bc =>
    cases bc with
    | cat b c => simp [rotLeft, Rope.weight]; omega
    | _ => rfl
  | _ => rfl

theorem rotRight_weight {α : Type u} (r : Rope α) : (rotRight r).weight = r.weight := by
  cases r with
  | cat ab c =>
    cases ab with
    | cat a b => simp [rotRight, Rope.weight]; omega
    | _ => rfl
  | _ => rfl

/-- Persistent AVL rebalance when right child `r` may be taller than `l` by `2`. -/
def balanceR {α : Type u} (l r : Rope α) : Rope α :=
  if r.height > l.height + 1 then
    match r with
    | .cat rl rr =>
      if rl.height > rr.height then
        match rl with
        | .cat rll rlr => .cat (.cat l rll) (.cat rlr rr)
        | _ => .cat (.cat l rl) rr
      else
        .cat (.cat l rl) rr
    | _ => .cat l r
  else
    .cat l r

/-- Persistent AVL rebalance when left child `l` may be taller than `r` by `2`. -/
def balanceL {α : Type u} (l r : Rope α) : Rope α :=
  if l.height > r.height + 1 then
    match l with
    | .cat ll lr =>
      if lr.height > ll.height then
        match lr with
        | .cat lrl lrr => .cat (.cat ll lrl) (.cat lrr r)
        | _ => .cat ll (.cat lr r)
      else
        .cat ll (.cat lr r)
    | _ => .cat l r
  else
    .cat l r

theorem balanceR_eval_eq {α : Type u} (G : NonAbelianGroup α) (l r : Rope α) :
    (balanceR l r).eval G = G.mul (l.eval G) (r.eval G) := by
  unfold balanceR
  split
  · cases r with
    | cat rl rr =>
      dsimp only
      split
      · cases rl with
        | cat rll rlr => simp only [Rope.eval, G.mul_assoc]
        | leaf _ => simp only [Rope.eval, G.mul_assoc]
        | inv _ => simp only [Rope.eval, G.mul_assoc]
        | pow _ _ => simp only [Rope.eval, G.mul_assoc]
      · simp only [Rope.eval, G.mul_assoc]
    | leaf _ => rfl
    | inv _ => rfl
    | pow _ _ => rfl
  · rfl

theorem balanceL_eval_eq {α : Type u} (G : NonAbelianGroup α) (l r : Rope α) :
    (balanceL l r).eval G = G.mul (l.eval G) (r.eval G) := by
  unfold balanceL
  split
  · cases l with
    | cat ll lr =>
      dsimp only
      split
      · cases lr with
        | cat lrl lrr => simp only [Rope.eval, G.mul_assoc]
        | leaf _ => simp only [Rope.eval, G.mul_assoc]
        | inv _ => simp only [Rope.eval, G.mul_assoc]
        | pow _ _ => simp only [Rope.eval, G.mul_assoc]
      · simp only [Rope.eval, G.mul_assoc]
    | leaf _ => rfl
    | inv _ => rfl
    | pow _ _ => rfl
  · rfl

theorem balanceR_weight {α : Type u} (l r : Rope α) :
    (balanceR l r).weight = l.weight + r.weight := by
  unfold balanceR
  split
  · cases r with
    | cat rl rr =>
      dsimp only
      split
      · cases rl with
        | cat rll rlr => simp [Rope.weight]; omega
        | _ => simp [Rope.weight]; omega
      · simp [Rope.weight]; omega
    | _ => rfl
  · rfl

theorem balanceL_weight {α : Type u} (l r : Rope α) :
    (balanceL l r).weight = l.weight + r.weight := by
  unfold balanceL
  split
  · cases l with
    | cat ll lr =>
      dsimp only
      split
      · cases lr with
        | cat lrl lrr => simp [Rope.weight]; omega
        | _ => simp [Rope.weight]; omega
      · simp [Rope.weight]; omega
    | _ => rfl
  · rfl

theorem balanceR_spec {α : Type u} (l r : Rope α)
    (hbl : l.IsBalanced) (hbr : r.IsBalanced)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 2) :
    (balanceR l r).IsBalanced ∧
    max (l.height + 1) r.height ≤ (balanceR l r).height ∧
    (r.height ≤ l.height + 1 → (balanceR l r).height = max l.height r.height + 1) ∧
    (balanceR l r).height ≤ max l.height r.height + 1 := by
  unfold balanceR
  by_cases hgt : r.height > l.height + 1
  · simp only [hgt, ↓reduceIte]
    have hreq : r.height = l.height + 2 := by omega
    cases r with
    | leaf _ => simp [Rope.height] at hreq
    | inv _ => simp [Rope.height] at hreq
    | pow _ _ => simp [Rope.height] at hreq
    | cat rl rr =>
      dsimp only
      rcases hbr with ⟨hbrl, hbrr, hrlrr, hrrrl⟩
      simp only [Rope.height] at hreq
      by_cases hinner : rl.height > rr.height
      · simp only [hinner, ↓reduceIte]
        have hrleq : rl.height = l.height + 1 := by omega
        have hrreq : rr.height = l.height := by omega
        cases rl with
        | leaf _ => simp [Rope.height] at hrleq
        | inv _ => simp [Rope.height] at hrleq
        | pow _ _ => simp [Rope.height] at hrleq
        | cat rll rlr =>
          dsimp only
          rcases hbrl with ⟨hbrll, hbrlr, hrll_lr, hrlr_ll⟩
          simp only [Rope.height] at hrleq
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨⟨hbl, hbrll, by omega, by omega⟩, ⟨hbrlr, hbrr, by omega, by omega⟩, ?_, ?_⟩
            · simp [Rope.height]; omega
            · simp [Rope.height]; omega
          · simp [Rope.height]; omega
          · intro hle; simp [Rope.height] at hle; omega
          · simp [Rope.height]; omega
      · simp only [hinner, ↓reduceIte]
        have hrreq : rr.height = l.height + 1 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨⟨hbl, hbrl, by omega, by omega⟩, hbrr, ?_, ?_⟩
          · simp [Rope.height]; omega
          · simp [Rope.height]; omega
        · simp [Rope.height]; omega
        · intro hle; simp [Rope.height] at hle; omega
        · simp [Rope.height]; omega
  · simp only [hgt, ↓reduceIte]
    refine ⟨⟨hbl, hbr, h1, by omega⟩, ?_, ?_, ?_⟩
    · simp [Rope.height]; omega
    · intro _; rfl
    · simp [Rope.height]

theorem balanceL_spec {α : Type u} (l r : Rope α)
    (hbl : l.IsBalanced) (hbr : r.IsBalanced)
    (h1 : r.height ≤ l.height + 1) (h2 : l.height ≤ r.height + 2) :
    (balanceL l r).IsBalanced ∧
    max l.height (r.height + 1) ≤ (balanceL l r).height ∧
    (l.height ≤ r.height + 1 → (balanceL l r).height = max l.height r.height + 1) ∧
    (balanceL l r).height ≤ max l.height r.height + 1 := by
  unfold balanceL
  by_cases hgt : l.height > r.height + 1
  · simp only [hgt, ↓reduceIte]
    have hleq : l.height = r.height + 2 := by omega
    cases l with
    | leaf _ => simp [Rope.height] at hleq
    | inv _ => simp [Rope.height] at hleq
    | pow _ _ => simp [Rope.height] at hleq
    | cat ll lr =>
      dsimp only
      rcases hbl with ⟨hbll, hblr, hlllr, hlrll⟩
      simp only [Rope.height] at hleq
      by_cases hinner : lr.height > ll.height
      · simp only [hinner, ↓reduceIte]
        have hlreq : lr.height = r.height + 1 := by omega
        have hlleq : ll.height = r.height := by omega
        cases lr with
        | leaf _ => simp [Rope.height] at hlreq
        | inv _ => simp [Rope.height] at hlreq
        | pow _ _ => simp [Rope.height] at hlreq
        | cat lrl lrr =>
          dsimp only
          rcases hblr with ⟨hblrl, hblrr, hlrl_rr, hlrr_rl⟩
          simp only [Rope.height] at hlreq
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨⟨hbll, hblrl, by omega, by omega⟩, ⟨hblrr, hbr, by omega, by omega⟩, ?_, ?_⟩
            · simp [Rope.height]; omega
            · simp [Rope.height]; omega
          · simp [Rope.height]; omega
          · intro hle; simp [Rope.height] at hle; omega
          · simp [Rope.height]; omega
      · simp only [hinner, ↓reduceIte]
        have hlleq : ll.height = r.height + 1 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨hbll, ⟨hblr, hbr, by omega, by omega⟩, ?_, ?_⟩
          · simp [Rope.height]; omega
          · simp [Rope.height]; omega
        · simp [Rope.height]; omega
        · intro hle; simp [Rope.height] at hle; omega
        · simp [Rope.height]; omega
  · simp only [hgt, ↓reduceIte]
    refine ⟨⟨hbl, hbr, by omega, h1⟩, ?_, ?_, ?_⟩
    · simp [Rope.height]; omega
    · intro _; rfl
    · simp [Rope.height]

/-- Persistent AVL join of two arbitrary non-abelian balanced ropes `l` and `r`.
    Uses ONLY non-abelian associativity `(A · B) · C = A · (B · C)` — zero commutativity
    and zero mirror cancellation. -/
def joinBalanced {α : Type u} (l r : Rope α) : Rope α :=
  if l.height > r.height + 1 then
    match l with
    | .cat ll lr => balanceR ll (joinBalanced lr r)
    | _ => .cat l r
  else if r.height > l.height + 1 then
    match r with
    | .cat rl rr => balanceL (joinBalanced l rl) rr
    | _ => .cat l r
  else
    .cat l r
termination_by l.height + r.height
decreasing_by
  all_goals simp [Rope.height]; omega

/-- **Exact Non-Abelian Semantic Preservation of `joinBalanced` (`[机证]`):** -/
theorem joinBalanced_eval_eq {α : Type u} (G : NonAbelianGroup α) (l r : Rope α) :
    (joinBalanced l r).eval G = G.mul (l.eval G) (r.eval G) := by
  unfold joinBalanced
  split
  · cases l with
    | cat ll lr =>
      dsimp only
      rw [balanceR_eval_eq, joinBalanced_eval_eq, Rope.eval, G.mul_assoc]
    | leaf _ => rfl
    | inv _ => rfl
    | pow _ _ => rfl
  · split
    · cases r with
      | cat rl rr =>
        dsimp only
        rw [balanceL_eval_eq, joinBalanced_eval_eq, Rope.eval, G.mul_assoc]
      | leaf _ => rfl
      | inv _ => rfl
      | pow _ _ => rfl
    · rfl
termination_by l.height + r.height
decreasing_by
  all_goals simp [Rope.height]; omega

theorem joinBalanced_weight {α : Type u} (l r : Rope α) :
    (joinBalanced l r).weight = l.weight + r.weight := by
  unfold joinBalanced
  split
  · cases l with
    | cat ll lr =>
      dsimp only
      rw [balanceR_weight, joinBalanced_weight]
      simp [Rope.weight]; omega
    | _ => rfl
  · split
    · cases r with
      | cat rl rr =>
        dsimp only
        rw [balanceL_weight, joinBalanced_weight]
        simp [Rope.weight]; omega
      | _ => rfl
    · rfl
termination_by l.height + r.height
decreasing_by
  all_goals simp [Rope.height]; omega

theorem joinBalanced_spec {α : Type u} (l r : Rope α)
    (hbl : l.IsBalanced) (hbr : r.IsBalanced) :
    (joinBalanced l r).IsBalanced ∧
    max l.height r.height ≤ (joinBalanced l r).height ∧
    (joinBalanced l r).height ≤ max l.height r.height + 1 := by
  unfold joinBalanced
  by_cases hL : l.height > r.height + 1
  · simp only [hL, ↓reduceIte]
    cases hl : l with
    | leaf _ => rw [hl] at hL; simp [Rope.height] at hL
    | inv _ => rw [hl] at hL; simp [Rope.height] at hL
    | pow _ _ => rw [hl] at hL; simp [Rope.height] at hL
    | cat ll lr =>
      dsimp only
      rw [hl] at hbl hL
      rcases hbl with ⟨hbll, hblr, hlllr, hlrll⟩
      have hterm : lr.height + r.height < l.height + r.height := by
        rw [hl]; simp [Rope.height]; omega
      have ih := joinBalanced_spec lr r hblr hbr
      rcases ih with ⟨hb', hge', hle'⟩
      have hspec := balanceR_spec ll (joinBalanced lr r) hbll hb'
        (by simp [Rope.height] at hL; omega)
        (by simp [Rope.height] at hL; omega)
      rcases hspec with ⟨hb_res, hge_res, heq_res, hle_res⟩
      refine ⟨hb_res, ?_, ?_⟩
      · by_cases hle1 : (joinBalanced lr r).height ≤ ll.height + 1
        · have heq := heq_res hle1
          simp [Rope.height] at hL ⊢; omega
        · simp [Rope.height] at hL ⊢; omega
      · simp [Rope.height] at hL ⊢; omega
  · simp only [hL, ↓reduceIte]
    by_cases hR : r.height > l.height + 1
    · simp only [hR, ↓reduceIte]
      cases hr : r with
      | leaf _ => rw [hr] at hR; simp [Rope.height] at hR
      | inv _ => rw [hr] at hR; simp [Rope.height] at hR
      | pow _ _ => rw [hr] at hR; simp [Rope.height] at hR
      | cat rl rr =>
        dsimp only
        rw [hr] at hbr hR
        rcases hbr with ⟨hbrl, hbrr, hrlrr, hrrrl⟩
        have hterm : l.height + rl.height < l.height + r.height := by
          rw [hr]; simp [Rope.height]; omega
        have ih := joinBalanced_spec l rl hbl hbrl
        rcases ih with ⟨hb', hge', hle'⟩
        have hspec := balanceL_spec (joinBalanced l rl) rr hb' hbrr
          (by simp [Rope.height] at hR; omega)
          (by simp [Rope.height] at hR; omega)
        rcases hspec with ⟨hb_res, hge_res, heq_res, hle_res⟩
        refine ⟨hb_res, ?_, ?_⟩
        · by_cases hle1 : (joinBalanced l rl).height ≤ rr.height + 1
          · have heq := heq_res hle1
            simp [Rope.height] at hR ⊢; omega
          · simp [Rope.height] at hR ⊢; omega
        · simp [Rope.height] at hR ⊢; omega
    · simp only [hR, ↓reduceIte]
      refine ⟨⟨hbl, hbr, by omega, by omega⟩, ?_, ?_⟩
      · simp [Rope.height]
      · simp [Rope.height]
termination_by l.height + r.height
decreasing_by
  · exact hterm
  · exact hterm

/-- **Balance Preservation of `joinBalanced` (`[机证]`):** -/
theorem joinBalanced_isBalanced {α : Type u} (l r : Rope α)
    (hbl : l.IsBalanced) (hbr : r.IsBalanced) :
    (joinBalanced l r).IsBalanced :=
  (joinBalanced_spec l r hbl hbr).1

/-! ## Part 4: Adversarial Left-Associative Append Chains (`O(log N)` Height) -/

/-- Unbalanced left-associative append fold: `(((a₀ · a₁) · a₂) · ... · a_{n-1})`. -/
def foldUnbalanced {α : Type u} : Rope α → List (Rope α) → Rope α
  | acc, [] => acc
  | acc, x :: xs => foldUnbalanced (.cat acc x) xs

/-- Online persistent AVL-balanced append fold. -/
def foldBalanced {α : Type u} : Rope α → List (Rope α) → Rope α
  | acc, [] => acc
  | acc, x :: xs => foldBalanced (joinBalanced acc x) xs

theorem foldBalanced_eval_eq {α : Type u} (G : NonAbelianGroup α)
    (acc1 acc2 : Rope α) (xs : List (Rope α)) (hacc : acc1.eval G = acc2.eval G) :
    (foldBalanced acc1 xs).eval G = (foldUnbalanced acc2 xs).eval G := by
  induction xs generalizing acc1 acc2 with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [foldBalanced, foldUnbalanced]
    apply ih
    rw [joinBalanced_eval_eq, Rope.eval, hacc]

theorem foldBalanced_weight {α : Type u} (acc : Rope α) (xs : List (Rope α)) :
    (foldBalanced acc xs).weight = acc.weight + (xs.map Rope.weight).sum := by
  induction xs generalizing acc with
  | nil => simp [foldBalanced]
  | cons x rest ih =>
    simp only [foldBalanced, List.map_cons, List.sum_cons]
    rw [ih, joinBalanced_weight]
    omega

theorem foldBalanced_isBalanced {α : Type u} (acc : Rope α) (xs : List (Rope α))
    (hacc : acc.IsBalanced) (hxs : ∀ x ∈ xs, x.IsBalanced) :
    (foldBalanced acc xs).IsBalanced := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [foldBalanced]
    apply ih
    · exact joinBalanced_isBalanced acc x hacc (hxs x (List.Mem.head _))
    · intro y hy
      exact hxs y (List.Mem.tail _ hy)

theorem foldUnbalanced_height_leaves {α : Type u} (acc : Rope α) (xs : List α) :
    (foldUnbalanced acc (xs.map Rope.leaf)).height = acc.height + xs.length := by
  induction xs generalizing acc with
  | nil => simp [foldUnbalanced]
  | cons x rest ih =>
    simp only [List.map_cons, foldUnbalanced, List.length_cons]
    rw [ih]
    simp [Rope.height]
    omega

theorem map_leaf_weight_sum {α : Type u} (xs : List α) :
    ((xs.map Rope.leaf).map Rope.weight).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, Rope.weight, List.sum_cons, List.length_cons]
    omega

/-- **Headline Theorem 1 (`[机证]` — `O(log N)` Height Under Adversarial Non-Mirror Appends):**
    Appending `n` arbitrary non-mirror generators left-associatively into a persistent
    `joinBalanced` rope produces the exact same non-abelian group element as the
    unbalanced depth-`n` spine, while guaranteeing height `≤ 2 * log2(n + 1) + 1`. -/
theorem theorem_balanced_rope_depth_ologn {α : Type u} (G : NonAbelianGroup α)
    (x0 : α) (xs : List α) :
    let bal := foldBalanced (.leaf x0) (xs.map Rope.leaf)
    let unb := foldUnbalanced (.leaf x0) (xs.map Rope.leaf)
    bal.eval G = unb.eval G ∧
    bal.IsBalanced ∧
    unb.height = xs.length ∧
    bal.height ≤ 2 * Nat.log2 (xs.length + 1) + 1 := by
  intro bal unb
  have heval : bal.eval G = unb.eval G :=
    foldBalanced_eval_eq G (.leaf x0) (.leaf x0) (xs.map Rope.leaf) rfl
  have hbal : bal.IsBalanced := by
    apply foldBalanced_isBalanced (.leaf x0) (xs.map Rope.leaf) trivial
    intro y hy
    rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
    trivial
  have hunb_h : unb.height = xs.length := by
    have := foldUnbalanced_height_leaves (.leaf x0) xs
    simpa [Rope.height] using this
  have hwt : bal.weight = xs.length + 1 := by
    dsimp only [bal]
    have h1 := foldBalanced_weight (.leaf x0) (xs.map Rope.leaf)
    rw [map_leaf_weight_sum] at h1
    simp [Rope.weight] at h1
    omega
  have hbal_h : bal.height ≤ 2 * Nat.log2 (xs.length + 1) + 1 := by
    have := isBalanced_height_le_two_log2_add_one bal hbal
    rwa [hwt] at this
  exact ⟨heval, hbal, hunb_h, hbal_h⟩

/-! ## Part 5: Summary-Augmented Balanced Rope Evaluation & `O(u log u)` Separation -/

/-- Left-to-right group action of Thompson-`F⁺` elements on points `(slot, bits)`. -/
structure GroupAction {α : Type u} (G : NonAbelianGroup α) (P : Type v) where
  act : α → P → P
  act_id : ∀ p : P, act G.id p = p
  act_mul : ∀ a b : α, ∀ p : P, act (G.mul a b) p = act b (act a p)

/-- Bounded-width summary descriptor attached to a rope node:
    an exact summary lookup (`lookup p = act g p`) executing in `cost` primitive steps. -/
structure NodeSummary {α : Type u} {P : Type v} (G : NonAbelianGroup α)
    (A : GroupAction G P) (g : α) where
  lookup : P → P
  cost : Nat
  sound : ∀ p : P, lookup p = A.act g p

/-- Bounded-width (`W_sem ≤ B`) summary-augmented evaluation trace on a rope `r` at point `p`:
    at every `Cat(l, r)` node, either a direct `W_sem ≤ B` summary finishes immediately in `≤ B`
    steps, OR one child is skipped via its `≤ B` summary/shift while recursion descends ONLY
    into the single active child! -/
def SummaryTrace {α : Type u} {P : Type v} (G : NonAbelianGroup α)
    (A : GroupAction G P) (B : Nat) : Rope α → P → P → Nat → Prop
  | .leaf x, p, q, steps =>
      q = A.act x p ∧ steps ≤ B
  | .inv c, p, q, steps =>
      q = A.act (G.inv (c.eval G)) p ∧ steps ≤ B
  | .pow b e, p, q, steps =>
      q = A.act (gpow G (b.eval G) e) p ∧ steps ≤ B
  | .cat l r, p, q, steps =>
      (∃ sm : NodeSummary G A (G.mul (l.eval G) (r.eval G)),
        sm.cost ≤ B ∧ q = sm.lookup p ∧ steps = sm.cost)
      ∨
      (∃ (p1 : P) (sL : Nat) (smR : NodeSummary G A (r.eval G)),
        SummaryTrace G A B l p p1 sL ∧
        smR.cost ≤ B ∧ q = smR.lookup p1 ∧ steps = sL + smR.cost)
      ∨
      (∃ (p1 : P) (smL : NodeSummary G A (l.eval G)) (sR : Nat),
        smL.cost ≤ B ∧ p1 = smL.lookup p ∧
        SummaryTrace G A B r p1 q sR ∧ steps = smL.cost + sR)

/-- **Exact Soundness of Summary-Augmented Rope Evaluation (`[机证]`):** -/
theorem evalSummaryRope_eq_act {α : Type u} {P : Type v} (G : NonAbelianGroup α)
    (A : GroupAction G P) (B : Nat) (r : Rope α) (p q : P) (steps : Nat)
    (ht : SummaryTrace G A B r p q steps) :
    q = A.act (r.eval G) p := by
  induction r generalizing p q steps with
  | leaf x => exact ht.1
  | inv c _ => exact ht.1
  | pow b e _ => exact ht.1
  | cat l r ihl ihr =>
    rcases ht with ⟨sm, _, hq, _⟩ | ⟨p1, sL, smR, hL, _, hq, _⟩ | ⟨p1, smL, sR, _, hp1, hR, _⟩
    · rw [hq, sm.sound]
      rfl
    · have h1 := ihl p p1 sL hL
      rw [hq, smR.sound, h1, Rope.eval, A.act_mul]
    · have h2 := ihr p1 q sR hR
      rw [h2, hp1, smL.sound, Rope.eval, A.act_mul]

/-- **Per-Query Step Bound by Height (`[机证]`):** -/
theorem summaryTrace_steps_le_height {α : Type u} {P : Type v} (G : NonAbelianGroup α)
    (A : GroupAction G P) (B : Nat) (r : Rope α) (p q : P) (steps : Nat)
    (ht : SummaryTrace G A B r p q steps) :
    steps ≤ B * (r.height + 1) := by
  induction r generalizing p q steps with
  | leaf _ => simpa [Rope.height] using ht.2
  | inv _ _ => simpa [Rope.height] using ht.2
  | pow _ _ _ => simpa [Rope.height] using ht.2
  | cat l r ihl ihr =>
    simp only [Rope.height]
    rcases ht with ⟨sm, hcost, _, hst⟩ | ⟨p1, sL, smR, hL, hcostR, _, hst⟩ | ⟨p1, smL, sR, hcostL, _, hR, hst⟩
    · rw [hst]
      have h1 : B * 1 ≤ B * (max l.height r.height + 1 + 1) :=
        Nat.mul_le_mul_left B (by omega)
      omega
    · have hL' := ihl p p1 sL hL
      have hml : l.height + 1 ≤ max l.height r.height + 1 := by omega
      have hmul : B * (l.height + 1) ≤ B * (max l.height r.height + 1) :=
        Nat.mul_le_mul_left B hml
      have hdist : B * (max l.height r.height + 1 + 1) = B * (max l.height r.height + 1) + B := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have hR' := ihr p1 q sR hR
      have hmr : r.height + 1 ≤ max l.height r.height + 1 := by omega
      have hmul : B * (r.height + 1) ≤ B * (max l.height r.height + 1) :=
        Nat.mul_le_mul_left B hmr
      have hdist : B * (max l.height r.height + 1 + 1) = B * (max l.height r.height + 1) + B := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

/-- **Per-Query `O(B · log N)` Bound on Balanced Summary Ropes (`[机证]`):** -/
theorem summary_balanced_query_cost_le {α : Type u} {P : Type v} (G : NonAbelianGroup α)
    (A : GroupAction G P) (B : Nat) (r : Rope α) (p q : P) (steps : Nat)
    (hb : r.IsBalanced) (ht : SummaryTrace G A B r p q steps) :
    steps ≤ B * (2 * Nat.log2 r.weight + 2) := by
  have hs := summaryTrace_steps_le_height G A B r p q steps ht
  have hh := isBalanced_height_le_two_log2_add_one r hb
  have h1 : r.height + 1 ≤ 2 * Nat.log2 r.weight + 2 := by omega
  exact Nat.le_trans hs (Nat.mul_le_mul_left B h1)

/-- Monotonicity of `Nat.log2` in pure `Init`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hpow : 2 ^ Nat.log2 (k + 1) ≤ k + 1 := pow2_log2_le (k + 1) (Nat.succ_pos k)
    exact le_log2_of_pow2_le (Nat.le_trans hpow h)

/-- **Headline Theorem 2 (`[机证]` — `O(u log u)` Total Online `eval_ops`):**
    If `Q` online queries execute on AVL-balanced summary-augmented ropes of weight `≤ N`
    (with `N ≤ u` and `Q ≤ c_q * u`, summary width `≤ B`), then total online evaluation work
    satisfies `totalOps ≤ 2 * c_q * B * u * (Nat.log2 u + 1) = O(u log u)`. -/
theorem theorem_summary_balanced_rope_eval_ologu
    (B c_q u Q N : Nat) (costs : List Nat)
    (hLen : costs.length = Q)
    (hQ : Q ≤ c_q * u)
    (hN : N ≤ u)
    (hEach : ∀ c ∈ costs, c ≤ B * (2 * Nat.log2 N + 2)) :
    costs.sum ≤ 2 * c_q * B * u * (Nat.log2 u + 1) := by
  have hlog : Nat.log2 N ≤ Nat.log2 u := log2_mono hN
  have hbound : B * (2 * Nat.log2 N + 2) ≤ 2 * B * (Nat.log2 u + 1) := by
    have h1 : 2 * Nat.log2 N + 2 ≤ 2 * (Nat.log2 u + 1) := by omega
    have h2 : B * (2 * Nat.log2 N + 2) ≤ B * (2 * (Nat.log2 u + 1)) := Nat.mul_le_mul_left B h1
    have h3 : B * (2 * (Nat.log2 u + 1)) = 2 * B * (Nat.log2 u + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm B 2]
    omega
  have hsum : ∀ (xs : List Nat), (∀ c ∈ xs, c ≤ 2 * B * (Nat.log2 u + 1)) →
      xs.sum ≤ xs.length * (2 * B * (Nat.log2 u + 1)) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hall
      have hx : x ≤ 2 * B * (Nat.log2 u + 1) := hall x (List.Mem.head _)
      have hr : rest.sum ≤ rest.length * (2 * B * (Nat.log2 u + 1)) :=
        ih (fun y hy => hall y (List.Mem.tail _ hy))
      simp only [List.sum_cons, List.length_cons]
      rw [Nat.succ_mul]
      omega
  have h1 := hsum costs (fun c hc => Nat.le_trans (hEach c hc) hbound)
  rw [hLen] at h1
  have h2 : Q * (2 * B * (Nat.log2 u + 1)) ≤ (c_q * u) * (2 * B * (Nat.log2 u + 1)) :=
    Nat.mul_le_mul_right _ hQ
  have h3 : (c_q * u) * (2 * B * (Nat.log2 u + 1)) = 2 * c_q * B * u * (Nat.log2 u + 1) := by
    calc
      (c_q * u) * (2 * B * (Nat.log2 u + 1))
          = ((c_q * u) * (2 * B)) * (Nat.log2 u + 1) := (Nat.mul_assoc (c_q * u) (2 * B) _).symm
      _ = (c_q * (u * (2 * B))) * (Nat.log2 u + 1) := by rw [Nat.mul_assoc c_q u (2 * B)]
      _ = (c_q * ((2 * B) * u)) * (Nat.log2 u + 1) := by rw [Nat.mul_comm u (2 * B)]
      _ = ((c_q * (2 * B)) * u) * (Nat.log2 u + 1) := by rw [← Nat.mul_assoc c_q (2 * B) u]
      _ = (((2 * c_q) * B) * u) * (Nat.log2 u + 1) := by
            have : c_q * (2 * B) = 2 * c_q * B := by
              rw [← Nat.mul_assoc, Nat.mul_comm c_q 2]
            rw [this]
  exact Nat.le_trans h1 (by rw [← h3]; exact h2)

theorem nat_lt_pow2 (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

theorem log2_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : Nat.log2 n ≤ k := by
  by_cases hle : Nat.log2 n ≤ k
  · exact hle
  · cases n with
    | zero =>
      simp at hle
    | succ j =>
      have hgt : k < Nat.log2 (j + 1) := by omega
      have hp : 2 ^ Nat.log2 (j + 1) ≤ j + 1 := pow2_log2_le (j + 1) (Nat.succ_pos j)
      have h2 : 2 ^ k < 2 ^ Nat.log2 (j + 1) := Nat.pow_lt_pow_right (by omega) hgt
      omega

theorem sq_lt_pow2_two_add_two (n : Nat) : n * n < 2 ^ (2 * n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ]
    cases k with
    | zero => decide
    | succ j =>
      have hstep : (j + 1 + 1) * (j + 1 + 1) ≤ 4 * ((j + 1) * (j + 1)) := by
        have ha : (j + 1 + 1) * (j + 1 + 1) = j * j + 4 * j + 4 := by
          simp [Nat.add_mul, Nat.mul_add]; omega
        have hb : 4 * ((j + 1) * (j + 1)) = 4 * (j * j) + 8 * j + 4 := by
          simp [Nat.add_mul, Nat.mul_add]; omega
        omega
      omega

theorem eighteen_sq_lt_pow2_four_add_four (M : Nat) (hM : 1 ≤ M) :
    18 * (M * M) < 2 ^ (4 * M + 4) := by
  have hpow_split : 2 ^ (4 * M + 4) = 2 ^ (2 * M + 2) * 2 ^ (2 * M + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow_split]
  cases M with
  | zero => omega
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      have hge18 : 18 ≤ 2 ^ (2 * (k + 2) + 2) := by
        have hle : 2 ^ 6 ≤ 2 ^ (2 * (k + 2) + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h64 : 18 ≤ 2 ^ 6 := by decide
        exact Nat.le_trans h64 hle
      have hlt := sq_lt_pow2_two_add_two (k + 2)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by omega))
        (Nat.mul_le_mul_right _ hge18)

private theorem sep_pos_case_aux
    (c₂ c₁ c₀ c_q c_d C_b K A M t m : Nat)
    (hcq : 0 < c_q) (hcd : 0 < c_d) (hK1 : 1 ≤ K) (hC1 : 1 ≤ C_b)
    (hA : A = c₂ + c₁ + c₀ + 1)
    (hM : M = K * C_b * A + 1)
    (ht : t = 4 * M + 4)
    (hm : m = 2 ^ t)
    (unbalOps balOps : Nat → Nat)
    (hUnb : ∀ n, c_q * c_d * (n * n * n) ≤ unbalOps n)
    (hBal : ∀ n, balOps n ≤ C_b * (c₂ * (n * n) + c₁ * n + c₀) *
                            (Nat.log2 (c₂ * (n * n) + c₁ * n + c₀) + 1)) :
    K * balOps m < unbalOps m := by
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow t 2 (by omega)
  have hu_le : c₂ * (m * m) + c₁ * m + c₀ ≤ A * (m * m) := by
    have h1 : c₁ * m ≤ c₁ * (m * m) := Nat.mul_le_mul_left c₁ (Nat.le_mul_of_pos_right m hm_pos)
    have h2 : c₀ ≤ c₀ * (m * m) := Nat.le_mul_of_pos_right c₀ (Nat.mul_pos hm_pos hm_pos)
    have h3 : (c₂ + c₁ + c₀ + 1) * (m * m) =
        c₂ * (m * m) + c₁ * (m * m) + c₀ * (m * m) + 1 * (m * m) := by
      simp [Nat.add_mul]
    rw [hA, h3, Nat.one_mul]
    omega
  have hu_lt_pow : c₂ * (m * m) + c₁ * m + c₀ < 2 ^ (A + 2 * t) := by
    have hA_lt : A < 2 ^ A := nat_lt_pow2 A
    have hmm : m * m = 2 ^ (2 * t) := by
      rw [hm, ← Nat.pow_add]
      congr 1
      omega
    have hmul : A * (m * m) < 2 ^ A * 2 ^ (2 * t) := by
      rw [hmm]
      exact Nat.mul_lt_mul_of_pos_right hA_lt (Nat.one_le_pow (2 * t) 2 (by omega))
    rw [← Nat.pow_add] at hmul
    exact Nat.lt_of_le_of_lt hu_le hmul
  have hlog_le : Nat.log2 (c₂ * (m * m) + c₁ * m + c₀) ≤ A + 2 * t :=
    log2_le_of_lt_pow2 hu_lt_pow
  have hkb : K * balOps m ≤ K * C_b * A * (m * m) * (A + 2 * t + 1) := by
    have hb1 := Nat.mul_le_mul_left K (hBal m)
    have hb2 : C_b * (c₂ * (m * m) + c₁ * m + c₀) ≤ C_b * (A * (m * m)) :=
      Nat.mul_le_mul_left C_b hu_le
    have hb3 : C_b * (c₂ * (m * m) + c₁ * m + c₀) *
        (Nat.log2 (c₂ * (m * m) + c₁ * m + c₀) + 1) ≤
        C_b * (A * (m * m)) * (A + 2 * t + 1) :=
      Nat.mul_le_mul hb2 (by omega)
    have hb4 := Nat.le_trans hb1 (Nat.mul_le_mul_left K hb3)
    have hassoc : K * (C_b * (A * (m * m)) * (A + 2 * t + 1)) =
        K * C_b * A * (m * m) * (A + 2 * t + 1) := by
      simp [Nat.mul_assoc]
    rwa [hassoc] at hb4
  have hA_le_M : A ≤ M := by
    have h1 : 1 ≤ K * C_b := Nat.mul_pos hK1 hC1
    have h2 : A ≤ (K * C_b) * A := Nat.le_mul_of_pos_left A h1
    omega
  have hM1 : 1 ≤ M := by omega
  have h18 : 18 * (M * M) < m := by
    rw [hm, ht]
    exact eighteen_sq_lt_pow2_four_add_four M hM1
  have hfac : K * C_b * A * (A + 2 * t + 1) ≤ 18 * (M * M) := by
    have h1 : K * C_b * A ≤ M := by omega
    have h2 : A + 2 * t + 1 ≤ 18 * M := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : M * (18 * M) = 18 * (M * M) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 18, Nat.mul_assoc]
    omega
  have hlt_m : K * C_b * A * (A + 2 * t + 1) < m := Nat.lt_of_le_of_lt hfac h18
  have hmm_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hkb_lt_m3 : K * balOps m < m * m * m := by
    have h1 : K * C_b * A * (m * m) * (A + 2 * t + 1) =
        (K * C_b * A * (A + 2 * t + 1)) * (m * m) := by
      calc
        K * C_b * A * (m * m) * (A + 2 * t + 1)
            = (K * C_b * A) * ((m * m) * (A + 2 * t + 1)) := by rw [Nat.mul_assoc]
        _ = (K * C_b * A) * ((A + 2 * t + 1) * (m * m)) := by rw [Nat.mul_comm (m * m)]
        _ = (K * C_b * A * (A + 2 * t + 1)) * (m * m) := by rw [← Nat.mul_assoc]
    have h2 : (K * C_b * A * (A + 2 * t + 1)) * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right hlt_m hmm_pos
    have h3 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
    omega
  have hm3_le_unb : m * m * m ≤ unbalOps m := by
    have hcd1 : 1 ≤ c_q * c_d := Nat.mul_pos hcq hcd
    have h1 : m * m * m ≤ (c_q * c_d) * (m * m * m) := Nat.le_mul_of_pos_left _ hcd1
    exact Nat.le_trans h1 (hUnb m)
  exact Nat.lt_of_lt_of_le hkb_lt_m3 hm3_le_unb

private theorem sep_pos_case
    (c₂ c₁ c₀ c_q c_d C_b K : Nat)
    (hcq : 0 < c_q) (hcd : 0 < c_d) (hK1 : 1 ≤ K) (hC1 : 1 ≤ C_b)
    (unbalOps balOps : Nat → Nat)
    (hUnb : ∀ n, c_q * c_d * (n * n * n) ≤ unbalOps n)
    (hBal : ∀ n, balOps n ≤ C_b * (c₂ * (n * n) + c₁ * n + c₀) *
                            (Nat.log2 (c₂ * (n * n) + c₁ * n + c₀) + 1)) :
    ∃ m : Nat, K * balOps m < unbalOps m := by
  refine ⟨2 ^ (4 * (K * C_b * (c₂ + c₁ + c₀ + 1) + 1) + 4), ?_⟩
  exact sep_pos_case_aux c₂ c₁ c₀ c_q c_d C_b K
    (c₂ + c₁ + c₀ + 1)
    (K * C_b * (c₂ + c₁ + c₀ + 1) + 1)
    (4 * (K * C_b * (c₂ + c₁ + c₀ + 1) + 1) + 4)
    (2 ^ (4 * (K * C_b * (c₂ + c₁ + c₀ + 1) + 1) + 4))
    hcq hcd hK1 hC1 rfl rfl rfl rfl unbalOps balOps hUnb hBal

/-- **Headline Theorem 3 (`[机证]` — Strict Unbounded Separation: `Ω(u^{3/2})` vs `O(u log u)`):**
    For any quadratic commit count `u(m) = c₂ * m² + c₁ * m + c₀` (`c₂ > 0`),
    - Unbalanced left-associative non-mirror chains (`Q(m) ≥ c_q * m²` queries × `c_d * m` depth)
      force `unbalOps(m) ≥ c_q * c_d * m³ = Ω(u^{3/2})`,
    - Summary-augmented persistent balanced ropes pay `balOps(m) ≤ C_b * u(m) * (Nat.log2 u(m) + 1)`,
    and for EVERY constant factor `K : Nat`, there exists `m : Nat` such that
    `K * balOps(m) < unbalOps(m)`! -/
theorem theorem_unbalanced_omega_u32_vs_balanced_oulogu
    (c₂ c₁ c₀ c_q c_d C_b : Nat)
    (_hc2 : 0 < c₂) (hcq : 0 < c_q) (hcd : 0 < c_d)
    (unbalOps balOps : Nat → Nat)
    (hUnb : ∀ m, c_q * c_d * (m * m * m) ≤ unbalOps m)
    (hBal : ∀ m, balOps m ≤ C_b * (c₂ * (m * m) + c₁ * m + c₀) *
                            (Nat.log2 (c₂ * (m * m) + c₁ * m + c₀) + 1)) :
    ∀ K : Nat, ∃ m : Nat, K * balOps m < unbalOps m := by
  intro K
  by_cases hK0 : K = 0
  · refine ⟨1, ?_⟩
    subst hK0
    simp only [Nat.zero_mul]
    have h1 : 1 ≤ c_q * c_d * (1 * 1 * 1) := by
      have := Nat.mul_pos hcq hcd
      omega
    exact Nat.lt_of_lt_of_le (by omega) (hUnb 1)
  · by_cases hC0 : C_b = 0
    · refine ⟨1, ?_⟩
      have hb0 : balOps 1 = 0 := by
        have := hBal 1
        simp [hC0] at this
        exact this
      rw [hb0, Nat.mul_zero]
      have h1 : 1 ≤ c_q * c_d * (1 * 1 * 1) := by
        have := Nat.mul_pos hcq hcd
        omega
      exact Nat.lt_of_lt_of_le (by omega) (hUnb 1)
    · exact sep_pos_case c₂ c₁ c₀ c_q c_d C_b K hcq hcd
        (Nat.pos_of_ne_zero hK0) (Nat.pos_of_ne_zero hC0) unbalOps balOps hUnb hBal

/-! ## Part 6: Unified Master Theorem (`Keystone G3`) -/

/-- **Track 30C Master Theorem (`[机证]`):**
    Combines all machine-checked pillars of Keystone G3 in one theorem:
      1. Exact non-abelian semantic preservation of persistent AVL rotations & `joinBalanced`,
      2. Exact AVL balance & `height ≤ 2 * log2(weight) + 1` on adversarial non-mirror chains,
      3. Exact soundness & `O(B · log N)` per-query bound for bounded-width summary evaluation,
      4. Honest exponential-unfolded-length barrier (`2^m ≤ weight → m ≤ height`). -/
theorem online_nonmirror_rope_balance_master
    {α : Type u} {P : Type v} (G : NonAbelianGroup α) (A : GroupAction G P) :
    (∀ l r : Rope α,
      (joinBalanced l r).eval G = G.mul (l.eval G) (r.eval G) ∧
      (l.IsBalanced → r.IsBalanced → (joinBalanced l r).IsBalanced)) ∧
    (∀ (x0 : α) (xs : List α),
      (foldBalanced (.leaf x0) (xs.map Rope.leaf)).height ≤ 2 * Nat.log2 (xs.length + 1) + 1) ∧
    (∀ (B : Nat) (r : Rope α) (p q : P) (steps : Nat),
      r.IsBalanced → SummaryTrace G A B r p q steps →
      q = A.act (r.eval G) p ∧ steps ≤ B * (2 * Nat.log2 r.weight + 2)) ∧
    (∀ (r : Rope α) (m : Nat), 2 ^ m ≤ r.weight → m ≤ r.height) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l r
    exact ⟨joinBalanced_eval_eq G l r, joinBalanced_isBalanced l r⟩
  · intro x0 xs
    exact (theorem_balanced_rope_depth_ologn G x0 xs).2.2.2
  · intro B r p q steps hb ht
    exact ⟨evalSummaryRope_eq_act G A B r p q steps ht,
           summary_balanced_query_cost_le G A B r p q steps hb ht⟩
  · intro r m hw
    exact theorem_exp_unfolded_height_lower_bound r m hw

end S8S10.OnlineNonMirrorRopeBalance
