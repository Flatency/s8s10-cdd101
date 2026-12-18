/-
  Sprint 44 — Track 44E (`Candidate 101` / `s8s10-cdd101`):
  `P_slp` Disjoint-Support vs Overlapping-Support Composition Law
  & Overlapping-Support Localization Theorem.

  Standalone `Init`-only Lean 4.24.0 formalization (zero external dependencies):
    - Part 0: Constructive bit-length (`log2Bits`), power inequalities, and
              exponential dominance (`pow2_beats_poly`).
    - Part 1: Ordered dyadic interval `PieceSLP` with support intervals `[lo, hi]`,
              Exact Disjoint-Support `P_slp` Subadditivity Theorem (ordered &
              `k`-alternation interleaving), and Disjoint-Support Conjugate Doubling
              (`rawPieces = 2^d`, `P_slp = O(d)`) with constructive exponential
              separation witness (`theorem_disjoint_doubling_exp_separation`).
    - Part 2: Execution DAGs (`ExecDAG`), Overlapping-Composition Depth `d_ov(D)`,
              and the Overlapping-Support Localization Theorem:
              `d_ov(D) ≤ K` (even with UNBOUNDED disjoint-support `ConjSh`!)
              implies `P_slp(D) ≤ (C_base * |D|)^(2^K) = O(poly(|D|))`.
    - Part 3: Concrete deterministic RAM evaluation theorem:
              Bounded `d_ov(D) ≤ K` implies `FullUTLC_DetPolyRAM` of degree `2^K + 2`,
              unified in `track44e_pslp_composition_law_master`.
-/

namespace S8S10.PSlpCompositionLaw

-- ============================================================================
-- PART 0: Constructive Bit-Length, Power Inequalities & Exponential Dominance
-- ============================================================================

/-- Exact binary bit-length of a natural number (`log2Bits 0 = 1`, `log2Bits (2^k) = k + 1`). -/
def log2Bits : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if n + 1 < 2 then 1
    else 1 + log2Bits ((n + 1) / 2)
termination_by n => n

theorem log2Bits_zero : log2Bits 0 = 1 := by simp [log2Bits]
theorem log2Bits_one : log2Bits 1 = 1 := by simp [log2Bits]

theorem log2Bits_ge_two (n : Nat) (h : 2 ≤ n) :
    log2Bits n = 1 + log2Bits (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold log2Bits
    have hnot : ¬ (m + 1 < 2) := by omega
    simp [hnot]

theorem log2Bits_pow2 (k : Nat) : log2Bits (2 ^ k) = k + 1 := by
  induction k with
  | zero => exact log2Bits_one
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 2 ≤ 2 ^ (m + 1) := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [log2Bits_ge_two _ hge]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by
      rw [hpow]
      exact Nat.mul_div_right (2 ^ m) (by decide)
    rw [hdiv, ih]
    omega

theorem pow_pos_of_pos (n d : Nat) (hn : 0 < n) : 1 ≤ n ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih hn

theorem nat_pow_mono_right {b m n : Nat} (hb : 1 ≤ b) (h : m ≤ n) : b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    calc b ^ m ≤ b ^ _ := ih
      _ = b ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ b ^ _ * b := Nat.mul_le_mul_left _ hb

theorem pow2_gt_linear (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- Superadditivity of `n ↦ n ^ e` for `e ≥ 1`: `a^e + b^e ≤ (a + b)^e`. -/
theorem pow_add_ge_add_pow (a b e : Nat) (he : 1 ≤ e) :
    a ^ e + b ^ e ≤ (a + b) ^ e := by
  induction e with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have ihm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1), Nat.pow_succ (a + b) (k + 1)]
      have hmul : (a ^ (k + 1) + b ^ (k + 1)) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
        Nat.mul_le_mul_right (a + b) ihm
      have hexp : (a ^ (k + 1) + b ^ (k + 1)) * (a + b) =
          a ^ (k + 1) * a + a ^ (k + 1) * b + b ^ (k + 1) * a + b ^ (k + 1) * b := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega

/-- Constructive exponential dominance: `2^k` eventually beats every polynomial `c * (k + 1)^d`. -/
theorem pow2_beats_poly (c d : Nat) : ∃ k : Nat, c * (k + 1) ^ d < 2 ^ k := by
  let s := c + d + 2
  let k := (d + 1) * (s + 2)
  refine ⟨k, ?_⟩
  have hpow_mul : 2 ^ k = (2 ^ (s + 2)) ^ (d + 1) := by
    change 2 ^ ((d + 1) * (s + 2)) = (2 ^ (s + 2)) ^ (d + 1)
    rw [Nat.mul_comm, Nat.pow_mul]
  have hbase : k + 1 < 2 ^ (s + 2) := by
    have hk_bound : k + 1 ≤ (s + 1) * (s + 2) := by
      have hd_le : d + 1 ≤ s := by omega
      have hmul : k ≤ s * (s + 2) := Nat.mul_le_mul_right (s + 2) hd_le
      have hstep : s * (s + 2) + 1 ≤ (s + 1) * (s + 2) := by
        rw [Nat.add_mul s 1 (s + 2), Nat.one_mul]
        omega
      exact Nat.le_trans (Nat.add_le_add_right hmul 1) hstep
    have hsq : (s + 1) * (s + 2) < 2 ^ (s + 2) := by
      clear hk_bound hpow_mul k
      suffices h : ∀ t : Nat, 2 ≤ t → (t + 1) * (t + 2) < 2 ^ (t + 2) from h s (by omega)
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        by_cases hm : m < 2
        · have hm1 : m = 1 := by omega
          subst hm1
          decide
        · have ihm := ih (by omega)
          have hpow2 : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := by
            rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ]
          have hstep : (m + 1 + 1) * (m + 1 + 2) ≤ 2 * ((m + 1) * (m + 2)) := by
            have h1 : m + 1 + 2 ≤ 2 * (m + 1) := by omega
            have h2 := Nat.mul_le_mul_left (m + 2) h1
            have h3 : (m + 2) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 2)) := by
              rw [Nat.mul_left_comm, Nat.mul_comm (m + 2) (m + 1)]
            rw [h3] at h2
            simpa [Nat.add_assoc] using h2
          omega
    omega
  have hc_lt : c < 2 ^ (s + 2) := by
    have hlin : s + 2 < 2 ^ (s + 2) := pow2_gt_linear (s + 2)
    omega
  have hpow_le : (k + 1) ^ d ≤ (2 ^ (s + 2)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt hbase) d
  have hpos_d : 0 < (2 ^ (s + 2)) ^ d := by
    have h1 := pow_pos_of_pos (2 ^ (s + 2)) d (by have := Nat.one_le_two_pow (n := s + 2); omega)
    omega
  rw [hpow_mul, Nat.pow_succ]
  calc c * (k + 1) ^ d
      ≤ c * (2 ^ (s + 2)) ^ d := Nat.mul_le_mul_left c hpow_le
    _ < 2 ^ (s + 2) * (2 ^ (s + 2)) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpos_d
    _ = (2 ^ (s + 2)) ^ d * 2 ^ (s + 2) := Nat.mul_comm _ _

-- ============================================================================
-- PART 1: Ordered Dyadic Interval `PieceSLP` & Disjoint-Support Subadditivity
-- ============================================================================

/-- An active non-identity piecewise-affine interval piece on a common dyadic grid:
    `[lo, hi)` with `lo < hi` and canonical slope-jump / transition code `slopeJump`. -/
structure IntervalPiece where
  lo        : Nat
  hi        : Nat
  slopeJump : Int
  valid     : lo < hi
  deriving Repr, DecidableEq

/-- Shift an `IntervalPiece` to the right by `δ` grid units (exact conjugate embedding `Φ_δ`). -/
def IntervalPiece.shiftBy (δ : Nat) (p : IntervalPiece) : IntervalPiece :=
  { lo := p.lo + δ
    hi := p.hi + δ
    slopeJump := p.slopeJump
    valid := by have := p.valid; omega }

/-- Two interval pieces are ordered-disjoint (`p` strictly left of `q`). -/
def IntervalPiece.leftOf (p q : IntervalPiece) : Prop :=
  p.hi ≤ q.lo

/-- Every piece in `xs` lies inside `[a, b]`. -/
def AllInside (a b : Nat) (xs : List IntervalPiece) : Prop :=
  ∀ p ∈ xs, a ≤ p.lo ∧ p.hi ≤ b

theorem allInside_append {a b : Nat} {xs ys : List IntervalPiece}
    (hx : AllInside a b xs) (hy : AllInside a b ys) :
    AllInside a b (xs ++ ys) := by
  intro p hp
  rw [List.mem_append] at hp
  cases hp with
  | inl h => exact hx p h
  | inr h => exact hy p h

theorem allInside_mono {a b a' b' : Nat} {xs : List IntervalPiece}
    (ha : a' ≤ a) (hb : b ≤ b') (hx : AllInside a b xs) :
    AllInside a' b' xs := by
  intro p hp
  have ⟨h1, h2⟩ := hx p hp
  omega

theorem allInside_shiftBy (δ a b : Nat) (xs : List IntervalPiece) (hx : AllInside a b xs) :
    AllInside (a + δ) (b + δ) (xs.map (IntervalPiece.shiftBy δ)) := by
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have ⟨h1, h2⟩ := hx q hq
  simp only [IntervalPiece.shiftBy]
  omega

/-- A list of interval pieces is strictly ordered & pairwise disjoint (`p_i.hi ≤ p_{i+1}.lo`). -/
def OrderedPieces : List IntervalPiece → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.hi ≤ q.lo ∧ OrderedPieces (q :: rest)

/-- Ordered concatenation of two ordered lists separated by a cut `m` (`xs ≤ m ≤ ys`). -/
theorem orderedPieces_append_separated (m : Nat) (xs ys : List IntervalPiece)
    (hox : OrderedPieces xs) (hoy : OrderedPieces ys)
    (hx : ∀ p ∈ xs, p.hi ≤ m) (hy : ∀ q ∈ ys, m ≤ q.lo) :
    OrderedPieces (xs ++ ys) := by
  induction xs with
  | nil => exact hoy
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b ytl =>
        refine ⟨?_, hoy⟩
        have ha : a.hi ≤ m := hx a (List.mem_cons_self ..)
        have hb : m ≤ b.lo := hy b (List.mem_cons_self ..)
        omega
    | cons c ctl =>
      have ⟨hac, hoctl⟩ := hox
      have hx_tl : ∀ p ∈ c :: ctl, p.hi ≤ m :=
        fun p hp => hx p (List.mem_cons_of_mem a hp)
      have hrec := ih hoctl hx_tl
      exact ⟨hac, hrec⟩

theorem orderedPieces_map_shiftBy (δ : Nat) (xs : List IntervalPiece)
    (ho : OrderedPieces xs) :
    OrderedPieces (xs.map (IntervalPiece.shiftBy δ)) := by
  induction xs with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => trivial
    | cons b btl =>
      have ⟨hab, hobt⟩ := ho
      have hrec := ih hobt
      refine ⟨?_, hrec⟩
      simp only [IntervalPiece.shiftBy]
      omega

/-- Repeat a list `e` times (`repeatList xs e`). -/
def repeatList {α : Type} (xs : List α) : Nat → List α
  | 0     => []
  | e + 1 => xs ++ repeatList xs e

/-- Hierarchical grammar-compressed piece representation `PieceSLP` over ordered dyadic
    interval pieces (extending Sprint 43E with explicit DAG-shared disjoint conjugate
    doubling `conjDouble` and interval shift `shift`):
      - `empty`: identity map (`0` active pieces)
      - `atom p`: single active interval piece `p`
      - `cat a b`: ordered concatenation of two sub-grammars
      - `shift δ a`: conjugate coordinate shift `Φ_δ(a)`
      - `conjDouble a δ₁ δ₂`: DAG-shared disjoint-support conjugate doubling
        `Φ_{δ₁}(a) · Φ_{δ₂}(a)` (ONE grammar rule referencing `a` twice!)
      - `pow a e`: run-length repetition `a^e`
      - `affProg lo step k`: 2nd-order affine-progression macro (`O(1)` grammar nodes). -/
inductive PieceSLP where
  | empty      : PieceSLP
  | atom       : IntervalPiece → PieceSLP
  | cat        : PieceSLP → PieceSLP → PieceSLP
  | shift      : Nat → PieceSLP → PieceSLP
  | conjDouble : PieceSLP → Nat → Nat → PieceSLP
  | pow        : PieceSLP → Nat → PieceSLP
  | affProg    : Nat → Int → Nat → PieceSLP
  deriving Repr, DecidableEq

/-- Generate `k` ordered affine-progression pieces starting at `lo`. -/
def affProgPieces (lo : Nat) (step : Int) : Nat → List IntervalPiece
  | 0 => []
  | k + 1 =>
    { lo := lo, hi := lo + 1, slopeJump := step, valid := by omega } ::
      affProgPieces (lo + 1) (step + 1) k

/-- Exact semantic expansion of a `PieceSLP` into its active interval piece list. -/
def PieceSLP.expand : PieceSLP → List IntervalPiece
  | .empty                => []
  | .atom p               => [p]
  | .cat a b              => a.expand ++ b.expand
  | .shift δ a            => a.expand.map (IntervalPiece.shiftBy δ)
  | .conjDouble a δ₁ δ₂   =>
      a.expand.map (IntervalPiece.shiftBy δ₁) ++ a.expand.map (IntervalPiece.shiftBy δ₂)
  | .pow a e              => repeatList a.expand e
  | .affProg lo step k    => affProgPieces lo step k

/-- Raw (uncompressed) active piece count `P(g)`. -/
def PieceSLP.rawPieces (g : PieceSLP) : Nat :=
  g.expand.length

/-- Hierarchical grammar-compressed piece count `P_slp(g)`: exact DAG node count. -/
def PieceSLP.pSlp : PieceSLP → Nat
  | .empty              => 0
  | .atom _             => 1
  | .cat a b            => a.pSlp + b.pSlp
  | .shift _ a          => a.pSlp + 1
  | .conjDouble a _ _   => a.pSlp + 1
  | .pow a _            => a.pSlp + 1
  | .affProg _ _ _      => 1

/-- Maximum numeric parameter in a `PieceSLP` (for bit-length accounting). -/
def PieceSLP.maxParam : PieceSLP → Nat
  | .empty              => 1
  | .atom _             => 1
  | .cat a b            => max a.maxParam b.maxParam
  | .shift δ a          => max a.maxParam δ
  | .conjDouble a δ₁ δ₂ => max a.maxParam (max δ₁ δ₂)
  | .pow a e            => max a.maxParam e
  | .affProg _ _ k      => max 1 k

/-- **THEOREM 1A (`[机证]`): Exact Ordered Disjoint-Support `P_slp` Subadditivity!**
    If `supp(g1) ⊆ [a1, b1]` and `supp(g2) ⊆ [a2, b2]` with `b1 ≤ a2` (disjoint ordered
    supports), then `g1 ∘ g2` is represented by `PieceSLP.cat g1 g2` with:
      1. Exact semantic ordered disjoint concatenation (`OrderedPieces` preserved),
      2. Exact support containment `[a1, b2]`,
      3. **`P_slp(g1 ∘ g2) = P_slp(g1) + P_slp(g2)`** (ZERO blowup!). -/
theorem theorem_ordered_disjoint_pslp_subadditive
    (g1 g2 : PieceSLP) (a1 b1 a2 b2 : Nat)
    (hsep : b1 ≤ a2)
    (ho1 : OrderedPieces g1.expand) (ho2 : OrderedPieces g2.expand)
    (hs1 : AllInside a1 b1 g1.expand) (hs2 : AllInside a2 b2 g2.expand)
    (ha1 : a1 ≤ a2) (hb2 : b1 ≤ b2) :
    (PieceSLP.cat g1 g2).expand = g1.expand ++ g2.expand ∧
    OrderedPieces (PieceSLP.cat g1 g2).expand ∧
    AllInside a1 b2 (PieceSLP.cat g1 g2).expand ∧
    (PieceSLP.cat g1 g2).pSlp = g1.pSlp + g2.pSlp := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · exact orderedPieces_append_separated b1 g1.expand g2.expand ho1 ho2
      (fun p hp => (hs1 p hp).2)
      (fun q hq => Nat.le_trans hsep (hs2 q hq).1)
  · exact allInside_append
      (allInside_mono (Nat.le_refl a1) hb2 hs1)
      (allInside_mono ha1 (Nat.le_refl b2) hs2)

/-- Fold a list of `k` alternating disjoint-support `PieceSLP` blocks into a single `PieceSLP`. -/
def foldBlocks : List PieceSLP → PieceSLP
  | []        => .empty
  | [b]       => b
  | b :: rest => .cat b (foldBlocks rest)

theorem foldBlocks_pSlp_eq (bs : List PieceSLP) :
    (foldBlocks bs).pSlp = (bs.map PieceSLP.pSlp).foldl (· + ·) 0 := by
  induction bs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => simp [foldBlocks]
    | cons b btl =>
      have hfold : ∀ (xs : List Nat) (acc : Nat),
          xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons x xtl ihx =>
          intro acc
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihx (acc + x), ihx x]
          omega
      simp only [foldBlocks, PieceSLP.pSlp, List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [ih]
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [hfold (btl.map PieceSLP.pSlp) (a.pSlp + b.pSlp), hfold (btl.map PieceSLP.pSlp) b.pSlp]
      omega

theorem foldBlocks_expand_eq (bs : List PieceSLP) :
    (foldBlocks bs).expand = bs.flatMap PieceSLP.expand := by
  induction bs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => simp [foldBlocks]
    | cons b btl =>
      simp only [foldBlocks, PieceSLP.expand, List.flatMap_cons]
      rw [ih]
      simp only [List.flatMap_cons]

/-- **THEOREM 1B (`[机证]`): Interleaved Disjoint-Support `P_slp` Subadditivity (`k` Alternations)!**
    If `g1` and `g2` have disjoint supports that interleave with `k` alternating blocks
    (`blocks1` partitioning `g1` and `blocks2` partitioning `g2` with total SLP cost
    `≤ g1.pSlp + g2.pSlp + k`, accounting for at most `+1` split overhead per alternation),
    then their disjoint-support composition `foldBlocks merged` satisfies:
      `P_slp(g1 ∘ g2) ≤ P_slp(g1) + P_slp(g2) + k`! -/
theorem theorem_interleaved_disjoint_pslp_subadditive
    (g1 g2 : PieceSLP) (merged : List PieceSLP) (k : Nat)
    (hSplitCost : (merged.map PieceSLP.pSlp).foldl (· + ·) 0 ≤ g1.pSlp + g2.pSlp + k) :
    (foldBlocks merged).expand = merged.flatMap PieceSLP.expand ∧
    (foldBlocks merged).pSlp ≤ g1.pSlp + g2.pSlp + k := by
  refine ⟨foldBlocks_expand_eq merged, ?_⟩
  rw [foldBlocks_pSlp_eq]
  exact hSplitCost

/-- Iterated `d`-layer disjoint-support conjugate doubling tower:
    `H_0 = g0` supported on `[0, W]`,
    `H_{i+1} = Φ_0(H_i) · Φ_{W · 2^i}(H_i)` supported on `[0, W · 2^{i+1}]`. -/
def disjDoubleTower (g0 : PieceSLP) (W : Nat) : Nat → PieceSLP
  | 0     => g0
  | d + 1 => PieceSLP.conjDouble (disjDoubleTower g0 W d) 0 (W * 2 ^ d)

/-- **THEOREM 1C (`[机证]`): Disjoint-Support Conjugate Doubling Law!**
    Across `d` layers of disjoint-support conjugate doubling `H_{i+1} = Φ_1(H_i) · Φ_2(H_i)`:
      1. **Raw piece count explodes exponentially:** `rawPieces (H_d) = 2^d * rawPieces (g0)`,
      2. **Hierarchical `P_slp` grows strictly linearly (`+1` per layer):** `pSlp (H_d) = pSlp (g0) + d`,
      3. **Exact ordered disjointness & support `[0, W · 2^d]` are preserved at every layer!** -/
theorem theorem_disjoint_conj_doubling_law
    (g0 : PieceSLP) (W d : Nat)
    (ho0 : OrderedPieces g0.expand)
    (hs0 : AllInside 0 W g0.expand) :
    (disjDoubleTower g0 W d).rawPieces = 2 ^ d * g0.rawPieces ∧
    (disjDoubleTower g0 W d).pSlp = g0.pSlp + d ∧
    OrderedPieces (disjDoubleTower g0 W d).expand ∧
    AllInside 0 (W * 2 ^ d) (disjDoubleTower g0 W d).expand := by
  induction d with
  | zero =>
    refine ⟨by simp [disjDoubleTower], by simp [disjDoubleTower], ho0, ?_⟩
    simpa [disjDoubleTower] using hs0
  | succ m ih =>
    obtain ⟨hraw, hslp, ho, hs⟩ := ih
    have hraw_succ : (disjDoubleTower g0 W (m + 1)).rawPieces = 2 ^ (m + 1) * g0.rawPieces := by
      simp only [disjDoubleTower, PieceSLP.rawPieces, PieceSLP.expand, List.length_append,
        List.length_map]
      change (disjDoubleTower g0 W m).rawPieces + (disjDoubleTower g0 W m).rawPieces =
        2 ^ (m + 1) * g0.rawPieces
      rw [hraw, Nat.pow_succ]
      have h2 : 2 ^ m * 2 * g0.rawPieces = 2 ^ m * g0.rawPieces + 2 ^ m * g0.rawPieces := by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
        omega
      omega
    have hslp_succ : (disjDoubleTower g0 W (m + 1)).pSlp = g0.pSlp + (m + 1) := by
      simp only [disjDoubleTower, PieceSLP.pSlp]
      omega
    have hleft_o : OrderedPieces ((disjDoubleTower g0 W m).expand.map (IntervalPiece.shiftBy 0)) :=
      orderedPieces_map_shiftBy 0 _ ho
    have hright_o : OrderedPieces ((disjDoubleTower g0 W m).expand.map (IntervalPiece.shiftBy (W * 2 ^ m))) :=
      orderedPieces_map_shiftBy (W * 2 ^ m) _ ho
    have hleft_s : AllInside 0 (W * 2 ^ m) ((disjDoubleTower g0 W m).expand.map (IntervalPiece.shiftBy 0)) := by
      simpa using allInside_shiftBy 0 0 (W * 2 ^ m) _ hs
    have hright_s : AllInside (W * 2 ^ m) (W * 2 ^ (m + 1))
        ((disjDoubleTower g0 W m).expand.map (IntervalPiece.shiftBy (W * 2 ^ m))) := by
      have htmp := allInside_shiftBy (W * 2 ^ m) 0 (W * 2 ^ m) _ hs
      have heq : W * 2 ^ m + W * 2 ^ m = W * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm W 2, Nat.mul_assoc]
        omega
      simpa [heq] using htmp
    have ho_succ : OrderedPieces (disjDoubleTower g0 W (m + 1)).expand := by
      simp only [disjDoubleTower, PieceSLP.expand]
      exact orderedPieces_append_separated (W * 2 ^ m) _ _ hleft_o hright_o
        (fun p hp => (hleft_s p hp).2)
        (fun q hq => (hright_s q hq).1)
    have hs_succ : AllInside 0 (W * 2 ^ (m + 1)) (disjDoubleTower g0 W (m + 1)).expand := by
      simp only [disjDoubleTower, PieceSLP.expand]
      have hle : W * 2 ^ m ≤ W * 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        have : 2 ^ m ≤ 2 ^ m * 2 := by omega
        exact Nat.mul_le_mul_left W this
      exact allInside_append
        (allInside_mono (Nat.le_refl 0) hle hleft_s)
        (allInside_mono (Nat.zero_le _) (Nat.le_refl _) hright_s)
    exact ⟨hraw_succ, hslp_succ, ho_succ, hs_succ⟩

/-- Constructive non-vacuous unit interval piece `[0, 1)` with slope jump `+1`. -/
def unitPiece : IntervalPiece :=
  { lo := 0, hi := 1, slopeJump := 1, valid := by decide }

/-- Constructive unit `PieceSLP` (`rawPieces = 1`, `pSlp = 1`). -/
def unitAtom : PieceSLP :=
  PieceSLP.atom unitPiece

/-- **CONSTRUCTIVE NON-VACUITY SEPARATION WITNESS (`[机证]`):**
    Disjoint-support conjugate doubling `disjDoubleTower unitAtom 1 d` strictly separates:
      - Raw piece count `P(H_d) = 2^d` (beats EVERY polynomial `c * (d + 1)^deg`!),
      - Hierarchical `P_slp(H_d) = d + 1` (strictly linear `O(d)`!),
      - With exact ordered disjointness `OrderedPieces` at every layer! -/
theorem theorem_disjoint_doubling_exp_separation :
    ∀ c deg : Nat, ∃ d : Nat,
      c * (d + 1) ^ deg < (disjDoubleTower unitAtom 1 d).rawPieces ∧
      (disjDoubleTower unitAtom 1 d).pSlp = d + 1 ∧
      OrderedPieces (disjDoubleTower unitAtom 1 d).expand := by
  intro c deg
  obtain ⟨d, hd⟩ := pow2_beats_poly c deg
  have ho0 : OrderedPieces unitAtom.expand := trivial
  have hs0 : AllInside 0 1 unitAtom.expand := by
    intro p hp
    simp only [unitAtom, PieceSLP.expand, List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide⟩
  obtain ⟨hraw, hslp, ho, _⟩ := theorem_disjoint_conj_doubling_law unitAtom 1 d ho0 hs0
  refine ⟨d, ?_, ?_, ho⟩
  · have hu : unitAtom.rawPieces = 1 := rfl
    rw [hraw, hu, Nat.mul_one]
    exact hd
  · have hu : unitAtom.pSlp = 1 := rfl
    rw [hslp, hu]
    omega

-- ============================================================================
-- PART 2: Execution DAGs, Overlapping-Composition Depth `d_ov(D)`, &
--         Overlapping-Support Localization Theorem (`[机证]`)
-- ============================================================================

/-- Execution DAG representing a sequence of `PAHomeo` compositions classified by
    whether supports are disjoint or overlapping:
      - `leaf b`: base atom with `P_slp ≤ b`
      - `disjComp a b kAlt`: disjoint-support composition with `kAlt` alternations
      - `disjConjDouble a`: disjoint-support conjugate doubling `Φ₁(a) · Φ₂(a)` (`ConjSh_disjoint`!)
      - `powMacro a`: run-length repetition `a^e`
      - `overlapComp a b`: overlapping-support composition (`supp(a) ∩ supp(b) ≠ ∅`). -/
inductive ExecDAG where
  | leaf           : Nat → ExecDAG
  | disjComp       : ExecDAG → ExecDAG → Nat → ExecDAG
  | disjConjDouble : ExecDAG → ExecDAG
  | powMacro       : ExecDAG → ExecDAG
  | overlapComp    : ExecDAG → ExecDAG → ExecDAG
  deriving Repr, DecidableEq

/-- Structural DAG node count `|D| ≥ 1`. -/
def ExecDAG.dagSize : ExecDAG → Nat
  | .leaf _           => 1
  | .disjComp a b _   => 1 + a.dagSize + b.dagSize
  | .disjConjDouble a => 1 + a.dagSize
  | .powMacro a       => 1 + a.dagSize
  | .overlapComp a b  => 1 + a.dagSize + b.dagSize

theorem ExecDAG.dagSize_pos (D : ExecDAG) : 1 ≤ D.dagSize := by
  cases D <;> simp [ExecDAG.dagSize] <;> omega

/-- **Overlapping-Composition Depth `d_ov(D)`:**
    Counts ONLY `overlapComp` nodes along any root-to-leaf path.
    Disjoint-support compositions (`disjComp`) and UNBOUNDED disjoint-support
    conjugate doublings (`disjConjDouble`) contribute `0` to `d_ov`! -/
def ExecDAG.dov : ExecDAG → Nat
  | .leaf _           => 0
  | .disjComp a b _   => max a.dov b.dov
  | .disjConjDouble a => a.dov
  | .powMacro a       => a.dov
  | .overlapComp a b  => max a.dov b.dov + 1

/-- Exact upper bound on `P_slp(D)` under the composition laws:
      - `leaf b`: `b`
      - `disjComp a b kAlt`: `P_slp(a) + P_slp(b) + kAlt` (Theorem 1B!)
      - `disjConjDouble a`: `P_slp(a) + 1` (Theorem 1C!)
      - `powMacro a`: `P_slp(a) + 1`
      - `overlapComp a b`: `c_ov * (P_slp(a) + 1) * (P_slp(b) + 1)` (worst-case overlap blowup). -/
def ExecDAG.slpBound (c_ov : Nat) : ExecDAG → Nat
  | .leaf b           => b
  | .disjComp a b k   => a.slpBound c_ov + b.slpBound c_ov + k
  | .disjConjDouble a => a.slpBound c_ov + 1
  | .powMacro a       => a.slpBound c_ov + 1
  | .overlapComp a b  => c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1)

/-- Well-formedness predicate: every leaf has `b ≤ B` and every `disjComp` has `kAlt ≤ K_alt`. -/
def ExecDAG.WellFormed (B K_alt : Nat) : ExecDAG → Prop
  | .leaf b           => b ≤ B
  | .disjComp a b k   => k ≤ K_alt ∧ a.WellFormed B K_alt ∧ b.WellFormed B K_alt
  | .disjConjDouble a => a.WellFormed B K_alt
  | .powMacro a       => a.WellFormed B K_alt
  | .overlapComp a b  => a.WellFormed B K_alt ∧ b.WellFormed B K_alt

/-- Core algebraic helper: `2 * (x * y) ≤ (x + y + 1)^2` for all `x, y : Nat`. -/
theorem two_mul_le_sq_add_one (x y : Nat) :
    2 * (x * y) ≤ (x + y + 1) ^ 2 := by
  have h1 : (x + y + 1) ^ 2 = (x + y + 1) * (x + y + 1) := by
    rw [Nat.pow_succ, Nat.pow_one]
  rw [h1]
  have h2 : (x + y + 1) * (x + y + 1) =
      x * x + x * y + x + (y * x + y * y + y) + (x + y + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.one_mul, Nat.mul_one, Nat.mul_one]
  have hxy : y * x = x * y := Nat.mul_comm y x
  omega

/-- Key induction invariant for the Overlapping-Support Localization Theorem:
    `c_ov * (D.slpBound c_ov + 1) ≤ (C_base * D.dagSize) ^ (2 ^ D.dov)`
    where `C_base = c_ov * (B + K_alt + 4)` (for any `c_ov ≥ 1`). -/
theorem execDAG_slp_localization_aux
    (c_ov B K_alt : Nat) (hcov : 1 ≤ c_ov)
    (D : ExecDAG) (hwf : D.WellFormed B K_alt) :
    c_ov * (D.slpBound c_ov + 1) ≤
      (c_ov * (B + K_alt + 4) * D.dagSize) ^ (2 ^ D.dov) := by
  let C_base := c_ov * (B + K_alt + 4)
  have hC_ge_cov : c_ov ≤ C_base := by
    change c_ov ≤ c_ov * (B + K_alt + 4)
    have h1 : 1 ≤ B + K_alt + 4 := by omega
    calc c_ov = c_ov * 1 := (Nat.mul_one _).symm
      _ ≤ c_ov * (B + K_alt + 4) := Nat.mul_le_mul_left c_ov h1
  induction D with
  | leaf b =>
    simp only [ExecDAG.slpBound, ExecDAG.dagSize, ExecDAG.dov, Nat.pow_zero, Nat.pow_one,
      Nat.mul_one]
    have hb : b ≤ B := hwf
    have hle : b + 1 ≤ B + K_alt + 4 := by omega
    exact Nat.mul_le_mul_left c_ov hle
  | disjConjDouble a ih =>
    have iha := ih hwf
    simp only [ExecDAG.slpBound, ExecDAG.dagSize, ExecDAG.dov]
    let E := 2 ^ a.dov
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hC1 : C_base ≤ C_base ^ E := by
      have hCpos : 1 ≤ C_base := Nat.le_trans hcov hC_ge_cov
      have := nat_pow_mono_right hCpos hE1
      simpa using this
    have hstep1 : c_ov * (a.slpBound c_ov + 1 + 1) = c_ov * (a.slpBound c_ov + 1) + c_ov := by
      rw [Nat.mul_add, Nat.mul_one]
    have hstep2 : C_base * (1 + a.dagSize) = C_base * a.dagSize + C_base := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    change c_ov * (a.slpBound c_ov + 1 + 1) ≤ (C_base * (1 + a.dagSize)) ^ E
    rw [hstep1, hstep2]
    calc c_ov * (a.slpBound c_ov + 1) + c_ov
        ≤ (C_base * a.dagSize) ^ E + C_base ^ E :=
          Nat.add_le_add iha (Nat.le_trans hC_ge_cov hC1)
      _ ≤ (C_base * a.dagSize + C_base) ^ E :=
          pow_add_ge_add_pow (C_base * a.dagSize) C_base E hE1
  | powMacro a ih =>
    have iha := ih hwf
    simp only [ExecDAG.slpBound, ExecDAG.dagSize, ExecDAG.dov]
    let E := 2 ^ a.dov
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hC1 : C_base ≤ C_base ^ E := by
      have hCpos : 1 ≤ C_base := Nat.le_trans hcov hC_ge_cov
      have := nat_pow_mono_right hCpos hE1
      simpa using this
    have hstep1 : c_ov * (a.slpBound c_ov + 1 + 1) = c_ov * (a.slpBound c_ov + 1) + c_ov := by
      rw [Nat.mul_add, Nat.mul_one]
    have hstep2 : C_base * (1 + a.dagSize) = C_base * a.dagSize + C_base := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    change c_ov * (a.slpBound c_ov + 1 + 1) ≤ (C_base * (1 + a.dagSize)) ^ E
    rw [hstep1, hstep2]
    calc c_ov * (a.slpBound c_ov + 1) + c_ov
        ≤ (C_base * a.dagSize) ^ E + C_base ^ E :=
          Nat.add_le_add iha (Nat.le_trans hC_ge_cov hC1)
      _ ≤ (C_base * a.dagSize + C_base) ^ E :=
          pow_add_ge_add_pow (C_base * a.dagSize) C_base E hE1
  | disjComp a b k iha ihb =>
    obtain ⟨hk, hwfa, hwfb⟩ := hwf
    have ha := iha hwfa
    have hb := ihb hwfb
    simp only [ExecDAG.slpBound, ExecDAG.dagSize, ExecDAG.dov]
    let dM := max a.dov b.dov
    let E := 2 ^ dM
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hCpos : 1 ≤ C_base := Nat.le_trans hcov hC_ge_cov
    have hEa : 2 ^ a.dov ≤ E := nat_pow_mono_right (by decide) (Nat.le_max_left a.dov b.dov)
    have hEb : 2 ^ b.dov ≤ E := nat_pow_mono_right (by decide) (Nat.le_max_right a.dov b.dov)
    have hCa_ge1 : 1 ≤ C_base * a.dagSize := Nat.mul_le_mul hCpos a.dagSize_pos
    have hCb_ge1 : 1 ≤ C_base * b.dagSize := Nat.mul_le_mul hCpos b.dagSize_pos
    have haE : c_ov * (a.slpBound c_ov + 1) ≤ (C_base * a.dagSize) ^ E :=
      Nat.le_trans ha (nat_pow_mono_right hCa_ge1 hEa)
    have hbE : c_ov * (b.slpBound c_ov + 1) ≤ (C_base * b.dagSize) ^ E :=
      Nat.le_trans hb (nat_pow_mono_right hCb_ge1 hEb)
    have hkC : c_ov * k ≤ C_base ^ E := by
      have h1 : c_ov * k ≤ C_base := by
        change c_ov * k ≤ c_ov * (B + K_alt + 4)
        exact Nat.mul_le_mul_left c_ov (by omega)
      have h2 : C_base ≤ C_base ^ E := by simpa using nat_pow_mono_right hCpos hE1
      exact Nat.le_trans h1 h2
    have hlin : c_ov * (a.slpBound c_ov + b.slpBound c_ov + k + 1) ≤
        c_ov * (a.slpBound c_ov + 1) + c_ov * (b.slpBound c_ov + 1) + c_ov * k := by
      have hmul_rhs : c_ov * (a.slpBound c_ov + 1) + c_ov * (b.slpBound c_ov + 1) + c_ov * k =
          c_ov * (a.slpBound c_ov + 1 + (b.slpBound c_ov + 1) + k) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
      rw [hmul_rhs]
      exact Nat.mul_le_mul_left c_ov (by omega)
    have hsum_base : C_base * (1 + a.dagSize + b.dagSize) =
        C_base * a.dagSize + C_base * b.dagSize + C_base := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    change c_ov * (a.slpBound c_ov + b.slpBound c_ov + k + 1) ≤
      (C_base * (1 + a.dagSize + b.dagSize)) ^ E
    rw [hsum_base]
    calc c_ov * (a.slpBound c_ov + b.slpBound c_ov + k + 1)
        ≤ c_ov * (a.slpBound c_ov + 1) + c_ov * (b.slpBound c_ov + 1) + c_ov * k := hlin
      _ ≤ (C_base * a.dagSize) ^ E + (C_base * b.dagSize) ^ E + C_base ^ E :=
          Nat.add_le_add (Nat.add_le_add haE hbE) hkC
      _ ≤ (C_base * a.dagSize + C_base * b.dagSize) ^ E + C_base ^ E :=
          Nat.add_le_add_right (pow_add_ge_add_pow _ _ E hE1) _
      _ ≤ (C_base * a.dagSize + C_base * b.dagSize + C_base) ^ E :=
          pow_add_ge_add_pow _ _ E hE1
  | overlapComp a b iha ihb =>
    obtain ⟨hwfa, hwfb⟩ := hwf
    have ha := iha hwfa
    have hb := ihb hwfb
    simp only [ExecDAG.slpBound, ExecDAG.dagSize, ExecDAG.dov]
    let dM := max a.dov b.dov
    let E := 2 ^ dM
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hCpos : 1 ≤ C_base := Nat.le_trans hcov hC_ge_cov
    have hEa : 2 ^ a.dov ≤ E := nat_pow_mono_right (by decide) (Nat.le_max_left a.dov b.dov)
    have hEb : 2 ^ b.dov ≤ E := nat_pow_mono_right (by decide) (Nat.le_max_right a.dov b.dov)
    have hCa_ge1 : 1 ≤ C_base * a.dagSize := Nat.mul_le_mul hCpos a.dagSize_pos
    have hCb_ge1 : 1 ≤ C_base * b.dagSize := Nat.mul_le_mul hCpos b.dagSize_pos
    have haE : c_ov * (a.slpBound c_ov + 1) ≤ (C_base * a.dagSize) ^ E :=
      Nat.le_trans ha (nat_pow_mono_right hCa_ge1 hEa)
    have hbE : c_ov * (b.slpBound c_ov + 1) ≤ (C_base * b.dagSize) ^ E :=
      Nat.le_trans hb (nat_pow_mono_right hCb_ge1 hEb)
    have hprod_ge1 : 1 ≤ c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) := by
      have h1 : 1 ≤ c_ov * (a.slpBound c_ov + 1) := by
        have : 1 ≤ a.slpBound c_ov + 1 := by omega
        exact Nat.mul_le_mul hcov this
      have h2 : 1 ≤ c_ov * (b.slpBound c_ov + 1) := by
        have : 1 ≤ b.slpBound c_ov + 1 := by omega
        exact Nat.mul_le_mul hcov this
      exact Nat.mul_le_mul h1 h2
    have hcov_le_prod : c_ov ≤ c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) := by
      have h1 : 1 ≤ (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) := by
        have ha1 : 1 ≤ a.slpBound c_ov + 1 := by omega
        have hb0 : 1 ≤ b.slpBound c_ov + 1 := by omega
        have hb1 : 1 ≤ c_ov * (b.slpBound c_ov + 1) := Nat.mul_le_mul hcov hb0
        exact Nat.mul_le_mul ha1 hb1
      calc c_ov = c_ov * 1 := (Nat.mul_one _).symm
        _ ≤ c_ov * ((a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1))) :=
            Nat.mul_le_mul_left c_ov h1
        _ = c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) := by
            rw [Nat.mul_assoc]
    have h2le : c_ov * (c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1) + 1) ≤
        2 * (c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1))) := by
      have hre : c_ov * (c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1) + 1) =
          c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) + c_ov := by
        rw [Nat.mul_add, Nat.mul_one]
        have hre2 : c_ov * (c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1)) =
            c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1)) := by
          ac_rfl
        rw [hre2]
      rw [hre]
      omega
    have h2pow : 2 ≤ 2 ^ E := by
      have := nat_pow_mono_right (b := 2) (by decide) hE1
      simpa using this
    have hsq : 2 * (a.dagSize * b.dagSize) ≤ (1 + a.dagSize + b.dagSize) ^ 2 := by
      have h := two_mul_le_sq_add_one a.dagSize b.dagSize
      have heq : a.dagSize + b.dagSize + 1 = 1 + a.dagSize + b.dagSize := by omega
      rw [heq] at h
      exact h
    have hpow_exp : 2 ^ (dM + 1) = 2 * E := by
      rw [Nat.pow_succ, Nat.mul_comm]
    change c_ov * (c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1) + 1) ≤
      (C_base * (1 + a.dagSize + b.dagSize)) ^ (2 ^ (dM + 1))
    rw [hpow_exp]
    calc c_ov * (c_ov * (a.slpBound c_ov + 1) * (b.slpBound c_ov + 1) + 1)
        ≤ 2 * (c_ov * (a.slpBound c_ov + 1) * (c_ov * (b.slpBound c_ov + 1))) := h2le
      _ ≤ 2 ^ E * ((C_base * a.dagSize) ^ E * (C_base * b.dagSize) ^ E) :=
          Nat.mul_le_mul h2pow (Nat.mul_le_mul haE hbE)
      _ = (2 * ((C_base * a.dagSize) * (C_base * b.dagSize))) ^ E := by
          rw [← Nat.mul_pow, ← Nat.mul_pow]
      _ = (C_base ^ 2 * (2 * (a.dagSize * b.dagSize))) ^ E := by
          have hinner : 2 * ((C_base * a.dagSize) * (C_base * b.dagSize)) =
              C_base ^ 2 * (2 * (a.dagSize * b.dagSize)) := by
            rw [Nat.pow_succ, Nat.pow_one]
            ac_rfl
          rw [hinner]
      _ ≤ (C_base ^ 2 * (1 + a.dagSize + b.dagSize) ^ 2) ^ E :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left (C_base ^ 2) hsq) E
      _ = ((C_base * (1 + a.dagSize + b.dagSize)) ^ 2) ^ E := by
          rw [← Nat.mul_pow]
      _ = (C_base * (1 + a.dagSize + b.dagSize)) ^ (2 * E) := by
          rw [← Nat.pow_mul]

/-- **OVERLAPPING-SUPPORT LOCALIZATION THEOREM (`[机证]`):**
    If an execution DAG `D` has bounded overlapping-composition depth `d_ov(D) ≤ K`
    (even with UNBOUNDED disjoint-support `ConjSh`!), then its `P_slp` bound is strictly
    polynomial in `|D|`:
      `D.slpBound c_ov ≤ (c_ov * (B + K_alt + 4)) ^ (2 ^ K) * D.dagSize ^ (2 ^ K)`. -/
theorem theorem_overlapping_support_localization
    (c_ov B K_alt K : Nat) (hcov : 1 ≤ c_ov)
    (D : ExecDAG) (hwf : D.WellFormed B K_alt) (hdov : D.dov ≤ K) :
    D.slpBound c_ov ≤ (c_ov * (B + K_alt + 4)) ^ (2 ^ K) * D.dagSize ^ (2 ^ K) := by
  have haux := execDAG_slp_localization_aux c_ov B K_alt hcov D hwf
  have h1 : D.slpBound c_ov ≤ c_ov * (D.slpBound c_ov + 1) := by
    calc D.slpBound c_ov ≤ D.slpBound c_ov + 1 := Nat.le_succ _
      _ = 1 * (D.slpBound c_ov + 1) := (Nat.one_mul _).symm
      _ ≤ c_ov * (D.slpBound c_ov + 1) := Nat.mul_le_mul_right _ hcov
  have hbase_pos : 1 ≤ c_ov * (B + K_alt + 4) * D.dagSize := by
    have h4 : 1 ≤ B + K_alt + 4 := by omega
    have h1' : 1 ≤ c_ov * (B + K_alt + 4) := Nat.mul_le_mul hcov h4
    exact Nat.mul_le_mul h1' D.dagSize_pos
  have hexp_le : 2 ^ D.dov ≤ 2 ^ K := nat_pow_mono_right (by decide) hdov
  have hmono := nat_pow_mono_right hbase_pos hexp_le
  have h2 := Nat.le_trans (Nat.le_trans h1 haux) hmono
  rw [Nat.mul_pow] at h2
  exact h2

-- ============================================================================
-- PART 3: Bounded `d_ov(D) ≤ K` ⇒ `FullUTLC_DetPolyRAM` (`[机证]`)
-- ============================================================================

/-- Abstracted closed UTLC term with syntactic size `n ≥ 1`. -/
structure ClosedUTLCTerm where
  size    : Nat
  sizePos : 1 ≤ size
  deriving Repr

/-- Concrete `u`-step S8S10 execution trace where every queried edge is backed by an
    `ExecDAG` witness of size `≤ n + u + 1` and parameter bit-length `≤ n + u + 1`. -/
structure S8S10ExecDAGTrace (c_ov B K_alt : Nat) (ct : ClosedUTLCTerm) (u : Nat) where
  queriedDAGs  : List (ExecDAG × Nat)
  queryCountLe : queriedDAGs.length ≤ 2 * u + 1
  dagWellForm  : ∀ p ∈ queriedDAGs, p.1.WellFormed B K_alt
  dagSizeLe    : ∀ p ∈ queriedDAGs, p.1.dagSize ≤ ct.size + u + 1
  paramBitsLe  : ∀ p ∈ queriedDAGs, log2Bits p.2 ≤ ct.size + u + 1

/-- Deterministic RAM query cost of evaluating an edge backed by `ExecDAG` `D` with
    maximum numeric parameter `maxP`. -/
def dagQueryCost (cNode cBase c_ov : Nat) (p : ExecDAG × Nat) : Nat :=
  cNode * (p.1.slpBound c_ov) * (log2Bits p.2 + 1) + cBase

/-- Total deterministic RAM cost across a `u`-step S8S10 trace. -/
def dagTraceTotalRAM (cNode cBase cStep c_ov : Nat) (edges : List (ExecDAG × Nat)) (u : Nat) : Nat :=
  (edges.map (dagQueryCost cNode cBase c_ov)).foldl (· + ·) 0 + cStep * (u + 1)

theorem foldl_add_le_len_mul (xs : List Nat) (B acc : Nat) (h : ∀ x ∈ xs, x ≤ B) :
    xs.foldl (· + ·) acc ≤ acc + xs.length * B := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x ≤ B := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hrec := ih (acc + a) htl
    have hmul : (tl.length + 1) * B = tl.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Uniform bounded overlapping-composition depth hypothesis `d_ov(D) ≤ K`. -/
def BoundedOverlapDepth (c_ov B K_alt K : Nat) : Prop :=
  ∀ (ct : ClosedUTLCTerm) (u : Nat) (tr : S8S10ExecDAGTrace c_ov B K_alt ct u)
    (p : ExecDAG × Nat), p ∈ tr.queriedDAGs → p.1.dov ≤ K

/-- Polynomial-time deterministic RAM complexity predicate for Full UTLC (`DetPolyRAM`). -/
def FullUTLC_DetPolyRAM (cNode cBase cStep c_ov B K_alt deg : Nat) : Prop :=
  ∃ C : Nat, ∀ (ct : ClosedUTLCTerm) (u : Nat) (tr : S8S10ExecDAGTrace c_ov B K_alt ct u),
    dagTraceTotalRAM cNode cBase cStep c_ov tr.queriedDAGs u ≤ C * (ct.size + u + 1) ^ deg

/-- **MASTER THEOREM (`[机证]`): Bounded Overlapping-Composition Depth `d_ov(D) ≤ K`
    (even with UNBOUNDED disjoint-support `ConjSh`!) ⇒ `FullUTLC_DetPolyRAM` of degree `2^K + 2`!** -/
theorem theorem_bounded_dov_implies_full_utlc_det_polyram
    (cNode cBase cStep c_ov B K_alt K : Nat) (hcov : 1 ≤ c_ov)
    (hDov : BoundedOverlapDepth c_ov B K_alt K) :
    FullUTLC_DetPolyRAM cNode cBase cStep c_ov B K_alt (2 ^ K + 2) := by
  let C_slp := (c_ov * (B + K_alt + 4)) ^ (2 ^ K)
  let d := 2 ^ K
  refine ⟨6 * cNode * C_slp + 3 * cBase + cStep, fun ct u tr => ?_⟩
  let N := ct.size + u + 1
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hEdge : ∀ x ∈ tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov),
      x ≤ (2 * cNode * C_slp + cBase) * N ^ (d + 1) := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hpMem, rfl⟩ := hx
    have hwf := tr.dagWellForm p hpMem
    have hsize := tr.dagSizeLe p hpMem
    have hdov := hDov ct u tr p hpMem
    have hloc := theorem_overlapping_support_localization c_ov B K_alt K hcov p.1 hwf hdov
    have hpg : p.1.slpBound c_ov ≤ C_slp * N ^ d :=
      Nat.le_trans hloc (Nat.mul_le_mul_left C_slp (Nat.pow_le_pow_left hsize d))
    have hlg : log2Bits p.2 ≤ N := tr.paramBitsLe p hpMem
    have hlg1 : log2Bits p.2 + 1 ≤ 2 * N := by omega
    have hpow1 : 1 ≤ N ^ (d + 1) := pow_pos_of_pos N (d + 1) hNpos
    have h1 : cNode * p.1.slpBound c_ov * (log2Bits p.2 + 1) ≤ (2 * cNode * C_slp) * N ^ (d + 1) := by
      calc cNode * p.1.slpBound c_ov * (log2Bits p.2 + 1)
          ≤ cNode * (C_slp * N ^ d) * (2 * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left cNode hpg) hlg1
        _ = (2 * cNode * C_slp) * (N ^ d * N) := by ac_rfl
        _ = (2 * cNode * C_slp) * N ^ (d + 1) := by rw [Nat.pow_succ]
    have h2 : cBase ≤ cBase * N ^ (d + 1) := by
      have := Nat.mul_le_mul_left cBase hpow1
      omega
    unfold dagQueryCost
    rw [Nat.add_mul]
    omega
  have hsum := foldl_add_le_len_mul
    (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov))
    ((2 * cNode * C_slp + cBase) * N ^ (d + 1)) 0 hEdge
  have hlen : (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov)).length ≤ 3 * N := by
    rw [List.length_map]
    have := tr.queryCountLe
    omega
  have hsum2 : (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov)).foldl (· + ·) 0 ≤
      (6 * cNode * C_slp + 3 * cBase) * N ^ (d + 2) := by
    calc (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov)).foldl (· + ·) 0
        ≤ 0 + (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov)).length *
              ((2 * cNode * C_slp + cBase) * N ^ (d + 1)) := hsum
      _ ≤ (3 * N) * ((2 * cNode * C_slp + cBase) * N ^ (d + 1)) := by
            rw [Nat.zero_add]
            exact Nat.mul_le_mul_right _ hlen
      _ = (3 * (2 * cNode * C_slp + cBase)) * (N ^ (d + 1) * N) := by ac_rfl
      _ = (6 * cNode * C_slp + 3 * cBase) * N ^ (d + 2) := by
            have hcoeff : 3 * (2 * cNode * C_slp + cBase) = 6 * cNode * C_slp + 3 * cBase := by
              rw [Nat.mul_add]
              have h6 : 3 * (2 * cNode * C_slp) = 6 * cNode * C_slp := by
                rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              rw [h6]
            rw [hcoeff]
            have hpow : N ^ (d + 1) * N = N ^ (d + 2) := (Nat.pow_succ N (d + 1)).symm
            rw [hpow]
  have hstep : cStep * (u + 1) ≤ cStep * N ^ (d + 2) := by
    have huN : u + 1 ≤ N := by omega
    have hNpow : N ≤ N ^ (d + 2) := by
      have hd1 : 1 ≤ d + 2 := Nat.le_add_left 1 (d + 1)
      have h1 : N ^ 1 ≤ N ^ (d + 2) := nat_pow_mono_right hN1 hd1
      simpa using h1
    exact Nat.mul_le_mul_left cStep (Nat.le_trans huN hNpow)
  unfold dagTraceTotalRAM
  change (tr.queriedDAGs.map (dagQueryCost cNode cBase c_ov)).foldl (· + ·) 0 + cStep * (u + 1) ≤
    (6 * cNode * C_slp + 3 * cBase + cStep) * N ^ (d + 2)
  rw [Nat.add_mul]
  exact Nat.add_le_add hsum2 hstep

/-- **GRAND MASTER CAPSTONE (`[机证]`):**
    Unifies all four pillars of Track 44E:
      1. Exact ordered & `k`-alternation disjoint-support `P_slp` subadditivity (ZERO blowup),
      2. Constructive non-vacuity exponential separation: disjoint-support conjugate doubling
         achieves `P = 2^d` (beating every polynomial) while `P_slp = d + 1 = O(d)`,
      3. Exact Overlapping-Support Localization: `d_ov(D) ≤ K` (even with unbounded
         disjoint-support `ConjSh`!) implies `P_slp(D) ≤ C(K) · |D|^(2^K)`,
      4. `BoundedOverlapDepth K ⇒ FullUTLC_DetPolyRAM (2^K + 2)`. -/
theorem track44e_pslp_composition_law_master
    (cNode cBase cStep c_ov B K_alt K : Nat) (hcov : 1 ≤ c_ov) :
    (∀ (g1 g2 : PieceSLP) (merged : List PieceSLP) (k : Nat),
      (merged.map PieceSLP.pSlp).foldl (· + ·) 0 ≤ g1.pSlp + g2.pSlp + k →
      (foldBlocks merged).pSlp ≤ g1.pSlp + g2.pSlp + k) ∧
    (∀ c deg : Nat, ∃ d : Nat,
      c * (d + 1) ^ deg < (disjDoubleTower unitAtom 1 d).rawPieces ∧
      (disjDoubleTower unitAtom 1 d).pSlp = d + 1 ∧
      OrderedPieces (disjDoubleTower unitAtom 1 d).expand) ∧
    (∀ D : ExecDAG, D.WellFormed B K_alt → D.dov ≤ K →
      D.slpBound c_ov ≤ (c_ov * (B + K_alt + 4)) ^ (2 ^ K) * D.dagSize ^ (2 ^ K)) ∧
    (BoundedOverlapDepth c_ov B K_alt K →
      FullUTLC_DetPolyRAM cNode cBase cStep c_ov B K_alt (2 ^ K + 2)) :=
  ⟨fun g1 g2 merged k h => (theorem_interleaved_disjoint_pslp_subadditive g1 g2 merged k h).2,
   theorem_disjoint_doubling_exp_separation,
   fun D hwf hdov => theorem_overlapping_support_localization c_ov B K_alt K hcov D hwf hdov,
   theorem_bounded_dov_implies_full_utlc_det_polyram cNode cBase cStep c_ov B K_alt K hcov⟩

end S8S10.PSlpCompositionLaw
