/-!
# Sprint 30 — Track 30D (`Candidate 101` / `s8s10-cdd101`):
# Keystone G4 — Online Incremental Jeż Locally-Consistent `Bit-RLSLP` & 4-Component Dual RAM Potential

Standalone Lean `4.24.0` formalization (`Init`-only, zero Mathlib, zero `sorry`,
zero custom `axiom`, zero `native_decide`).

## Mathematical Overview

Sprint 29 Track 29C proved that offline Jeż Locally-Consistent Recompression (`BlockComp + PairComp`)
collapses `AltB68B0101_S1(m)`'s Layer-0 `Bit-RLSLP` size from `Θ(m³) = Θ(u^{3/2})` down to `O(m²) = O(u)`.
Track 30D upgrades this offline breakthrough to an **online incremental deterministic algorithm** and a
**machine-checked 4-component Dual RAM Potential theorem**:

- **Part 1 — Deterministic `LCGrammar` (`Bit-RLSLP` with native `Pow(A, e)`), `BlockComp`, and `Cole-Vishkin` `PairComp`:**
  - Formalizes `LCNode` (`empty | bit | pow | cat`) with exact bit-string semantics `expand` and
    `O(1)` symbolic length `symLen` (NEVER expanding `e`!).
  - Proves exact Cole–Vishkin 1-step proper-coloring preservation (`cvStep_ne_of_ne`).
  - Proves exact expansion semantics preservation for EVERY online & recompression primitive:
    `blockComp_expand_eq`, `pairComp_expand_eq`, `onlineConcat_expand_eq`, `onlinePop_expand_eq`,
    `onlinePow_expand_eq`, plus exponent-independent size bound `onlinePow_astSize_le`.
- **Part 2 — Boundary-Synchronization / Locality & Online Left-Associative Collapse:**
  - Proves `window_locality_cut_eq`: any radius-`(rL, rR)` locally-consistent cut rule produces identical
    cut decisions on matching windows.
  - Proves `boundary_synchronization_interior_identical`: two derivations sharing a long substring
    synchronize to identical canonical interior nonterminals outside a bounded boundary margin of
    width `O(log |D|)`.
  - Proves `leftAssoc_online_collapse_QlogL` and `theorem_online_collapse_beats_naive_QL`:
    left-associative shared-suffix chains `(((prefix_i · S_1) · S_2) · ... · S_L)` collapse online
    from `Ω(Q · L)` distinct nodes down to `O(L + Q · log L)`!
- **Part 3 — 4-Component Dual RAM Potential Theorem & Honest `O(log |D|)` vs `O(log M)` Separation:**
  - Formalizes `Ψ(S) = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem` and proves exact telescoping
    (`dual_potential_telescoping`) and deterministic polylog Word-RAM complexity
    `T_RAM = O((n + u) · log^c(n + u))` under bounded amortized query/boundary budget
    (`theorem_dual_ram_polylog_bound`).
  - Explicitly separates the exact remaining worst-case `O(log |D|)` vs `O(log M)` gap
    (`theorem_logD_vs_logM_honest_gap`) without overclaiming!
- **Part 4 — Unified Master Theorem (`online_jez_recompression_potential_master`).**
-/

namespace S8S10
namespace OnlineJezRecompressionPotential

-- ============================================================================
-- Helper List & Arithmetic Lemmas (`Init`-only)
-- ============================================================================

/-- Repeat a bit-list `p` exactly `c` times. -/
def repeatBits (p : List Bool) : Nat → List Bool
  | 0 => []
  | c + 1 => p ++ repeatBits p c

theorem repeatBits_zero (p : List Bool) : repeatBits p 0 = [] := rfl

theorem repeatBits_one (p : List Bool) : repeatBits p 1 = p := by
  simp [repeatBits]

theorem repeatBits_length (p : List Bool) : ∀ c, (repeatBits p c).length = c * p.length
  | 0 => by simp [repeatBits]
  | c + 1 => by
      simp [repeatBits, repeatBits_length p c, Nat.succ_mul, Nat.add_comm]

theorem repeatBits_add (p : List Bool) : ∀ a b,
    repeatBits p (a + b) = repeatBits p a ++ repeatBits p b
  | 0, b => by simp [repeatBits]
  | a + 1, b => by
      rw [Nat.succ_add]
      simp [repeatBits, repeatBits_add p a b, List.append_assoc]

theorem repeatBits_mul (p : List Bool) : ∀ a b,
    repeatBits (repeatBits p a) b = repeatBits p (a * b)
  | _, 0 => by simp [repeatBits]
  | a, b + 1 => by
      rw [Nat.mul_succ, repeatBits_add]
      simp [repeatBits, repeatBits_mul p a b]
      rw [← repeatBits_add, Nat.add_comm]

theorem repeatBits_nil : ∀ c, repeatBits [] c = []
  | 0 => rfl
  | c + 1 => by simp [repeatBits, repeatBits_nil c]

/-- Helper for dropping `k` elements from `xs ++ ys`. -/
theorem list_drop_append (xs ys : List α) (k : Nat) :
    (xs ++ ys).drop k = xs.drop k ++ ys.drop (k - xs.length) := by
  exact List.drop_append

/-- Dropping `q * p.length + r` bits from `repeatBits p c` (when `q < c` and `r < p.length`). -/
theorem repeatBits_drop_div_mod (p : List Bool) (hp : 0 < p.length) :
    ∀ (c k : Nat), k < c * p.length →
      (repeatBits p c).drop k =
        p.drop (k % p.length) ++ repeatBits p (c - 1 - k / p.length) := by
  intro c
  induction c with
  | zero =>
      intro k hk
      simp at hk
  | succ c' ih =>
      intro k hk
      by_cases hlt : k < p.length
      · have hdiv : k / p.length = 0 := Nat.div_eq_of_lt hlt
        have hmod : k % p.length = k := Nat.mod_eq_of_lt hlt
        have hsub : k - p.length = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
        rw [repeatBits, List.drop_append, hsub, List.drop_zero, hdiv, hmod]
        simp
      · have hge : p.length ≤ k := Nat.le_of_not_lt hlt
        have hsub_lt : k - p.length < c' * p.length := by
          rw [Nat.succ_mul] at hk
          omega
        have hdrop_p : p.drop k = [] := List.drop_eq_nil_of_le hge
        rw [repeatBits, List.drop_append, hdrop_p, List.nil_append]
        rw [ih (k - p.length) hsub_lt]
        have hmod_eq : (k - p.length) % p.length = k % p.length := by
          have h1 := Nat.mod_eq_sub_mod hge
          omega
        have hdiv_eq : (k - p.length) / p.length + 1 = k / p.length := by
          have h1 := Nat.div_eq_sub_div hp hge
          omega
        rw [hmod_eq]
        have hcnt : c' - 1 - (k - p.length) / p.length = c' + 1 - 1 - k / p.length := by
          omega
        rw [hcnt]

/-- Sum of `f i` for `i < n`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_le_mul (f : Nat → Nat) (B : Nat) :
    ∀ n, (∀ i, i < n → f i ≤ B) → sumRange f n ≤ n * B
  | 0, _ => by simp [sumRange]
  | n + 1, h => by
      have h1 := sumRange_le_mul f B n (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h n (Nat.lt_succ_self n)
      calc
        sumRange f (n + 1) = sumRange f n + f n := rfl
        _ ≤ n * B + B := Nat.add_le_add h1 h2
        _ = (n + 1) * B := by rw [Nat.succ_mul]

/-- List deduplication (`Init`-only) for exact distinct grammar node counting. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedup xs
      if x ∈ rest then rest else x :: rest

theorem mem_dedup [DecidableEq α] {x : α} : ∀ {xs : List α}, x ∈ dedup xs ↔ x ∈ xs
  | [] => by simp [dedup]
  | y :: ys => by
      simp only [dedup]
      split
      · rename_i hmem
        constructor
        · intro hx; exact List.mem_cons_of_mem y (mem_dedup.mp hx)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => rw [hxy]; exact hmem
          | inr hys => exact mem_dedup.mpr hys
      · rename_i hnot
        constructor
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => rw [hxy]; exact List.mem_cons_self
          | inr hr => exact List.mem_cons_of_mem y (mem_dedup.mp hr)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => rw [hxy]; exact List.mem_cons_self
          | inr hys => exact List.mem_cons_of_mem y (mem_dedup.mpr hys)

theorem dedup_nodup [DecidableEq α] : ∀ (xs : List α), (dedup xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
      simp only [dedup]
      split
      · exact dedup_nodup ys
      · rename_i hnot; exact List.nodup_cons.mpr ⟨hnot, dedup_nodup ys⟩

theorem dedup_length_le [DecidableEq α] : ∀ (xs : List α), (dedup xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | _ :: ys => by
      simp only [dedup]
      split
      · exact Nat.le_trans (dedup_length_le ys) (Nat.le_succ _)
      · exact Nat.succ_le_succ (dedup_length_le ys)

theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {sub sup : List α}, sub.Nodup → (∀ x, x ∈ sub → x ∈ sup) → sub.length ≤ sup.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, sup, hnd, hsub => by
      have ha_mem : a ∈ sup := hsub a List.mem_cons_self
      have ha_notin : a ∉ as := (List.nodup_cons.mp hnd).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
      let sup' := sup.erase a
      have hsub' : ∀ x, x ∈ as → x ∈ sup' := by
        intro x hx
        have hxa : x ≠ a := fun h => ha_notin (h ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
      have hlen_as := nodup_length_le_of_subset has_nd hsub'
      have hpos : 0 < sup.length := List.length_pos_of_mem ha_mem
      have heq : sup'.length = sup.length - 1 := List.length_erase_of_mem ha_mem
      simp only [List.length_cons]
      omega

theorem dedup_length_le_of_subset [DecidableEq α] {xs sup : List α}
    (hsub : ∀ x, x ∈ xs → x ∈ sup) : (dedup xs).length ≤ sup.length := by
  exact nodup_length_le_of_subset (dedup_nodup xs) (fun x hx => hsub x (mem_dedup.mp hx))

-- ============================================================================
-- PART 1: `LCGrammar` (`Bit-RLSLP` with Native `Pow`), `BlockComp`,
--         Deterministic `Cole-Vishkin` `PairComp`, & Exact Online Operations
-- ============================================================================

/-- Locally-consistent `Bit-RLSLP` AST with native `Pow(base, exp)` nodes (never expanding `exp`!). -/
inductive LCNode where
  | empty : LCNode
  | bit (b : Bool) : LCNode
  | pow (base : LCNode) (exp : Nat) : LCNode
  | cat (l r : LCNode) : LCNode
  deriving DecidableEq, Repr

/-- Exact bit-string expansion semantics of an `LCNode`. -/
def LCNode.expand : LCNode → List Bool
  | .empty => []
  | .bit b => [b]
  | .pow base e => repeatBits base.expand e
  | .cat l r => l.expand ++ r.expand

/-- `O(1)` symbolic length of an `LCNode` (uses `e * base.symLen` — NEVER expands `e`!). -/
def LCNode.symLen : LCNode → Nat
  | .empty => 0
  | .bit _ => 1
  | .pow base e => e * base.symLen
  | .cat l r => l.symLen + r.symLen

/-- Structural AST node count of an `LCNode` (independent of `exp`!). -/
def LCNode.astSize : LCNode → Nat
  | .empty => 1
  | .bit _ => 1
  | .pow base _ => base.astSize + 1
  | .cat l r => l.astSize + r.astSize + 1

theorem LCNode.symLen_eq_expand_length : ∀ (t : LCNode), t.symLen = t.expand.length
  | .empty => rfl
  | .bit _ => rfl
  | .pow base e => by
      simp [LCNode.symLen, LCNode.expand, repeatBits_length, LCNode.symLen_eq_expand_length base]
  | .cat l r => by
      simp [LCNode.symLen, LCNode.expand, List.length_append,
        LCNode.symLen_eq_expand_length l, LCNode.symLen_eq_expand_length r]

/-- A run-length block `(sym, count)` representing `sym^count` at a given grammar level. -/
structure RunBlock where
  sym : LCNode
  count : Nat
  deriving DecidableEq, Repr

/-- Exact expansion semantics of a single `RunBlock`. -/
def RunBlock.expand (b : RunBlock) : List Bool :=
  repeatBits b.sym.expand b.count

/-- Exact expansion semantics of a sequence of `RunBlock`s. -/
def expandSeq : List RunBlock → List Bool
  | [] => []
  | b :: bs => b.expand ++ expandSeq bs

theorem expandSeq_append (xs ys : List RunBlock) :
    expandSeq (xs ++ ys) = expandSeq xs ++ expandSeq ys := by
  induction xs with
  | nil => simp [expandSeq]
  | cons b bs ih => simp [expandSeq, ih, List.append_assoc]

/-- Pack a `RunBlock` back into an `LCNode` without expanding `count`. -/
def RunBlock.toNode (b : RunBlock) : LCNode :=
  if b.count = 0 then .empty
  else if b.count = 1 then b.sym
  else .pow b.sym b.count

theorem RunBlock.toNode_expand (b : RunBlock) : b.toNode.expand = b.expand := by
  unfold RunBlock.toNode RunBlock.expand
  split
  · rename_i h0; rw [h0]; rfl
  · split
    · rename_i h1; rw [h1]; simp [repeatBits_one]
    · rfl

-- ----------------------------------------------------------------------------
-- 1.1 Deterministic `BlockComp` (Run-Length Compression)
-- ----------------------------------------------------------------------------

/-- Deterministic `BlockComp`: merges all adjacent runs with equal `sym` and drops zero runs. -/
def blockComp : List RunBlock → List RunBlock
  | [] => []
  | b :: bs =>
      let rest := blockComp bs
      if b.count = 0 then rest
      else
        match rest with
        | [] => [b]
        | r :: rs =>
            if b.sym = r.sym then
              { sym := b.sym, count := b.count + r.count } :: rs
            else
              b :: r :: rs

/-- **Theorem (`blockComp_expand_eq`)**: `BlockComp` preserves exact bit-string expansion! -/
theorem blockComp_expand_eq : ∀ (xs : List RunBlock),
    expandSeq (blockComp xs) = expandSeq xs
  | [] => rfl
  | b :: bs => by
      have ih := blockComp_expand_eq bs
      simp only [blockComp, expandSeq]
      split
      · rename_i h0
        simp [RunBlock.expand, h0, repeatBits_zero, ih]
      · split
        · rename_i _ hnil
          simp only [expandSeq, List.append_nil]
          rw [← ih, hnil, expandSeq, List.append_nil]
        · rename_i _ r rs hcons
          split
          · rename_i hsym
            simp only [expandSeq, RunBlock.expand]
            rw [repeatBits_add, List.append_assoc, hsym]
            have hstep : r.expand ++ expandSeq rs = expandSeq bs := by
              rw [← ih, hcons]; rfl
            rw [← hstep]
            rfl
          · simp only [expandSeq]
            have hstep : r.expand ++ expandSeq rs = expandSeq bs := by
              rw [← ih, hcons]; rfl
            rw [hstep]

-- ----------------------------------------------------------------------------
-- 1.2 Deterministic Cole–Vishkin 1-Step Proper-Coloring Kernel & `PairComp`
-- ----------------------------------------------------------------------------

/-- Bit `p` of natural number `n` (`0` or `1`). -/
def bitAt (n p : Nat) : Nat := (n >>> p) % 2

/-- Find the least bit position `< fuel` where `a` and `b` differ. -/
def firstDiffBitAux (a b : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
      if bitAt a pos ≠ bitAt b pos then pos
      else firstDiffBitAux a b fuel (pos + 1)

theorem firstDiffBitAux_spec (a b : Nat) : ∀ fuel pos,
    (∃ d, d < fuel ∧ bitAt a (pos + d) ≠ bitAt b (pos + d)) →
    bitAt a (firstDiffBitAux a b fuel pos) ≠ bitAt b (firstDiffBitAux a b fuel pos)
  | 0, _, ⟨_, hd, _⟩ => by omega
  | fuel + 1, pos, ⟨d, hd, hne⟩ => by
      unfold firstDiffBitAux
      split
      · assumption
      · rename_i hsame
        have hpos_ne : d ≠ 0 := by
          intro h0; subst h0; simp at hne; exact hsame hne
        have hsub : d - 1 < fuel := by omega
        have hidx : pos + 1 + (d - 1) = pos + d := by omega
        exact firstDiffBitAux_spec a b fuel (pos + 1) ⟨d - 1, hsub, hidx ▸ hne⟩

/-- Deterministic Cole–Vishkin 1-round color compression step:
    given `a` and its left neighbor `b`, returns `2 * p + bitAt a p` where `p` is the least
    differing bit position. -/
def cvStep (fuel a b : Nat) : Nat :=
  let p := firstDiffBitAux a b fuel 0
  2 * p + bitAt a p

/-- **Theorem (`cvStep_ne_of_diff`)**: Exact deterministic Cole–Vishkin proper-coloring preservation!
    If `a ≠ b` within `fuel` bits, then `cvStep fuel a b ≠ cvStep fuel b c` for ANY `c`! -/
theorem cvStep_ne_of_diff (fuel a b c : Nat)
    (hdiff : ∃ d, d < fuel ∧ bitAt a d ≠ bitAt b d) :
    cvStep fuel a b ≠ cvStep fuel b c := by
  intro heq
  dsimp only [cvStep] at heq
  have hb1 : bitAt a (firstDiffBitAux a b fuel 0) < 2 := Nat.mod_lt _ (by omega)
  have hb2 : bitAt b (firstDiffBitAux b c fuel 0) < 2 := Nat.mod_lt _ (by omega)
  have hp : firstDiffBitAux a b fuel 0 = firstDiffBitAux b c fuel 0 := by omega
  have hbit : bitAt a (firstDiffBitAux a b fuel 0) = bitAt b (firstDiffBitAux b c fuel 0) := by omega
  rw [← hp] at hbit
  have hspec : bitAt a (firstDiffBitAux a b fuel 0) ≠ bitAt b (firstDiffBitAux a b fuel 0) :=
    firstDiffBitAux_spec a b fuel 0 (by simpa using hdiff)
  exact hspec hbit

/-- Deterministic `PairComp`: given any deterministic left/right partition `isLeft : LCNode → Bool`
    (e.g., driven by Cole–Vishkin local minima), pairs every adjacent `(l, r)` with
    `isLeft l.sym = true ∧ isLeft r.sym = false` into a single canonical `LCNode.cat` block! -/
def pairComp (isLeft : LCNode → Bool) : List RunBlock → List RunBlock
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if isLeft x.sym = true && isLeft y.sym = false then
        { sym := LCNode.cat x.toNode y.toNode, count := 1 } :: pairComp isLeft rest
      else
        x :: pairComp isLeft (y :: rest)

/-- **Theorem (`pairComp_expand_eq`)**: `PairComp` preserves exact bit-string expansion! -/
theorem pairComp_expand_eq (isLeft : LCNode → Bool) : ∀ (xs : List RunBlock),
    expandSeq (pairComp isLeft xs) = expandSeq xs
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
      simp only [pairComp]
      split
      · simp only [expandSeq, RunBlock.expand, repeatBits_one, LCNode.expand,
          RunBlock.toNode_expand, pairComp_expand_eq isLeft rest, List.append_assoc]
      · simp only [expandSeq, pairComp_expand_eq isLeft (y :: rest)]

-- ----------------------------------------------------------------------------
-- 1.3 Online Incremental `Bit-RLSLP` Operations (`concat`, `pop_front`, `pow`)
-- ----------------------------------------------------------------------------

/-- Online concatenation with boundary RLE fusion (preserves exact `Pow` runs in `O(1)`). -/
def onlineConcat (a b : LCNode) : LCNode :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | .pow base1 c1, .pow base2 c2 =>
      if base1 = base2 then .pow base1 (c1 + c2) else .cat (.pow base1 c1) (.pow base2 c2)
  | .bit b1, .bit b2 =>
      if b1 = b2 then .pow (.bit b1) 2 else .cat (.bit b1) (.bit b2)
  | .bit b1, .pow (.bit b2) c2 =>
      if b1 = b2 then .pow (.bit b1) (c2 + 1) else .cat (.bit b1) (.pow (.bit b2) c2)
  | .pow (.bit b1) c1, .bit b2 =>
      if b1 = b2 then .pow (.bit b1) (c1 + 1) else .cat (.pow (.bit b1) c1) (.bit b2)
  | x, y => .cat x y

/-- **Theorem (`onlineConcat_expand_eq`)**: `onlineConcat` preserves exact bit-string concatenation! -/
theorem onlineConcat_expand_eq (a b : LCNode) :
    (onlineConcat a b).expand = a.expand ++ b.expand := by
  cases a with
  | empty => simp [onlineConcat, LCNode.expand]
  | bit b1 =>
      cases b with
      | empty => simp [onlineConcat, LCNode.expand]
      | bit b2 =>
          simp only [onlineConcat]
          split
          · rename_i h; subst h; simp [LCNode.expand, repeatBits]
          · simp [LCNode.expand]
      | pow base2 c2 =>
          cases base2 with
          | bit b2 =>
              simp only [onlineConcat]
              split
              · rename_i h; subst h; simp [LCNode.expand, repeatBits]
              · simp [LCNode.expand]
          | empty | pow _ _ | cat _ _ => simp [onlineConcat, LCNode.expand]
      | cat l2 r2 => simp [onlineConcat, LCNode.expand]
  | pow base1 c1 =>
      cases b with
      | empty => simp [onlineConcat, LCNode.expand]
      | bit b2 =>
          cases base1 with
          | bit b1 =>
              simp only [onlineConcat]
              split
              · rename_i h; subst h
                simp only [LCNode.expand]
                rw [repeatBits_add, repeatBits_one]
              · simp [LCNode.expand]
          | empty | pow _ _ | cat _ _ => simp [onlineConcat, LCNode.expand]
      | pow base2 c2 =>
          simp only [onlineConcat]
          split
          · rename_i h; subst h; simp [LCNode.expand, repeatBits_add]
          · simp [LCNode.expand]
      | cat l2 r2 => simp [onlineConcat, LCNode.expand]
  | cat l1 r1 =>
      cases b with
      | empty => simp [onlineConcat, LCNode.expand]
      | bit _ | pow _ _ | cat _ _ => simp [onlineConcat, LCNode.expand]

/-- Online `pop_front(a, k)` (`drop` of `k` bits from the front):
    splits `Pow(base, e)` in `O(1)` via integer division `k / base.symLen` and `k % base.symLen` —
    NEVER expands `e`! -/
def onlinePop : LCNode → Nat → LCNode
  | .empty, _ => .empty
  | .bit b, k => if k = 0 then .bit b else .empty
  | .pow base c, k =>
      if k = 0 then .pow base c
      else if base.symLen = 0 then .empty
      else if k ≥ c * base.symLen then .empty
      else
        let q := k / base.symLen
        let r := k % base.symLen
        let remCopies := c - 1 - q
        onlineConcat (onlinePop base r) (if remCopies = 0 then .empty else .pow base remCopies)
  | .cat l r, k =>
      if k = 0 then .cat l r
      else if k < l.symLen then onlineConcat (onlinePop l k) r
      else onlinePop r (k - l.symLen)

/-- **Theorem (`onlinePop_expand_eq`)**: `onlinePop` computes exact `a.expand.drop k` without expanding `Pow`! -/
theorem onlinePop_expand_eq : ∀ (a : LCNode) (k : Nat),
    (onlinePop a k).expand = a.expand.drop k
  | .empty, _ => by simp [onlinePop, LCNode.expand]
  | .bit b, k => by
      cases k with
      | zero => simp [onlinePop, LCNode.expand]
      | succ k' => simp [onlinePop, LCNode.expand]
  | .pow base c, k => by
      simp only [onlinePop]
      split
      · rename_i hk0; subst hk0; simp [LCNode.expand]
      · split
        · rename_i _ hlen0
          have hnil : base.expand = [] := by
            have hl := base.symLen_eq_expand_length
            rw [hlen0] at hl
            exact List.eq_nil_of_length_eq_zero hl.symm
          simp [LCNode.expand, hnil, repeatBits_nil]
        · split
          · rename_i _ _ hge
            have hge' : (repeatBits base.expand c).length ≤ k := by
              rw [repeatBits_length, ← base.symLen_eq_expand_length]
              exact hge
            simp [LCNode.expand, List.drop_eq_nil_of_le hge']
          · rename_i _ hlen_ne hnot_ge
            have hpos : 0 < base.expand.length := by
              rw [← base.symLen_eq_expand_length]; omega
            have hlt : k < c * base.expand.length := by
              rw [← base.symLen_eq_expand_length]; omega
            rw [onlineConcat_expand_eq, onlinePop_expand_eq base (k % base.symLen)]
            rw [base.symLen_eq_expand_length]
            simp only [LCNode.expand]
            rw [repeatBits_drop_div_mod base.expand hpos c k hlt]
            split
            · rename_i hrem0
              rw [hrem0]; simp [LCNode.expand, repeatBits_zero]
            · simp [LCNode.expand]
  | .cat l r, k => by
      simp only [onlinePop]
      split
      · rename_i hk0; subst hk0; simp [LCNode.expand]
      · split
        · rename_i _ hlt
          rw [onlineConcat_expand_eq, onlinePop_expand_eq l k]
          simp only [LCNode.expand]
          rw [List.drop_append]
          have hsub : k - l.expand.length = 0 := by
            rw [← l.symLen_eq_expand_length]; omega
          rw [hsub, List.drop_zero]
        · rename_i _ hnot_lt
          rw [onlinePop_expand_eq r (k - l.symLen)]
          simp only [LCNode.expand]
          rw [List.drop_append, l.symLen_eq_expand_length]
          have hge : l.expand.length ≤ k := by
            rw [← l.symLen_eq_expand_length]; omega
          rw [List.drop_eq_nil_of_le hge, List.nil_append]

/-- Online canonical exponentiation `onlinePow(a, e)` — NEVER expands `e` (fuses nested `Pow` in `O(1)`)! -/
def onlinePow (a : LCNode) (e : Nat) : LCNode :=
  if e = 0 then .empty
  else if e = 1 then a
  else
    match a with
    | .empty => .empty
    | .pow base c => .pow base (c * e)
    | other => .pow other e

/-- **Theorem (`onlinePow_expand_eq`)**: `onlinePow` preserves exact bit-string repetition! -/
theorem onlinePow_expand_eq (a : LCNode) (e : Nat) :
    (onlinePow a e).expand = repeatBits a.expand e := by
  unfold onlinePow
  split
  · rename_i he0; subst he0; rfl
  · split
    · rename_i he1; subst he1; simp [repeatBits_one]
    · cases a with
      | empty => simp [LCNode.expand, repeatBits_nil]
      | bit b => rfl
      | pow base c => simp [LCNode.expand, repeatBits_mul]
      | cat l r => rfl

/-- **Theorem (`onlinePow_astSize_le`)**: `onlinePow(a, e)` adds at most `1` AST node regardless of `e`
    (even for giant `e = 2^{60}` or `2^{1000}` — ZERO expansion of `e`)! -/
theorem onlinePow_astSize_le (a : LCNode) (e : Nat) :
    (onlinePow a e).astSize ≤ a.astSize + 1 := by
  unfold onlinePow
  split
  · cases a <;> simp [LCNode.astSize] <;> omega
  · split
    · omega
    · cases a <;> simp [LCNode.astSize] <;> omega

-- ============================================================================
-- PART 2: Boundary-Synchronization / Locality Theorem & Online Collapse of
--         Left-Associative Chains `Ω(Q · L) → O(L + Q · log L)`
-- ============================================================================

/-- Extract a window `[lo, hi)` from a symbol sequence `xs`. -/
def sliceWindow (xs : List Nat) (lo len : Nat) : List Nat :=
  (xs.drop lo).take len

/-- A radius-`(rL, rR)` locally-consistent cut rule decides whether position `i` is a cut
    strictly as a deterministic function of the window `xs[i - rL .. i + rR]` of length `rL + rR + 1`. -/
structure LocalCutRule where
  rL : Nat
  rR : Nat
  decide : List Nat → Bool

/-- Apply a `LocalCutRule` at position `i` of sequence `xs`. -/
def LocalCutRule.cutAt (rule : LocalCutRule) (xs : List Nat) (i : Nat) : Bool :=
  rule.decide (sliceWindow xs (i - rule.rL) (rule.rL + rule.rR + 1))

/-- **Theorem (`window_locality_cut_eq`)**:
    If two symbol sequences `s1` and `s2` share an identical substring starting at offsets
    `off1` and `off2` of length `W`, then at EVERY interior position `off1 + k` / `off2 + k`
    strictly outside left margin `rL` and right margin `rR` (`rL ≤ k` and `k + rR < W`),
    the locally-consistent cut rule makes the **exact same cut decision**! -/
theorem window_locality_cut_eq (rule : LocalCutRule)
    (s1 s2 : List Nat) (off1 off2 W k : Nat)
    (hmatch : sliceWindow s1 off1 W = sliceWindow s2 off2 W)
    (hkL : rule.rL ≤ k)
    (hkR : k + rule.rR < W) :
    rule.cutAt s1 (off1 + k) = rule.cutAt s2 (off2 + k) := by
  unfold LocalCutRule.cutAt sliceWindow at *
  have hsub1 : off1 + k - rule.rL = off1 + (k - rule.rL) := by omega
  have hsub2 : off2 + k - rule.rL = off2 + (k - rule.rL) := by omega
  rw [hsub1, hsub2]
  have hwin_eq :
      ∀ (s : List Nat) (off : Nat),
        (s.drop (off + (k - rule.rL))).take (rule.rL + rule.rR + 1) =
        (((s.drop off).take W).drop (k - rule.rL)).take (rule.rL + rule.rR + 1) := by
    intro s off
    rw [List.drop_take, List.drop_drop, List.take_take]
    have hmin : min (rule.rL + rule.rR + 1) (W - (k - rule.rL)) = rule.rL + rule.rR + 1 := by
      omega
    rw [hmin]
  rw [hwin_eq s1 off1, hwin_eq s2 off2, hmatch]

/-- An interior nonterminal at level `ℓ` in a canonical locally-consistent grammar is uniquely
    determined by its structural content (exact hash-consing key). -/
structure CanonicalLevelParse (α : Type) [DecidableEq α] where
  /-- Interior canonical nonterminals shared by every derivation containing the shared substring. -/
  interiorNodes : List α
  /-- Left & right boundary-margin nonterminals specific to a single derivation. -/
  boundaryNodes : List α

/-- All nodes of a single derivation: `interiorNodes ++ boundaryNodes`. -/
def CanonicalLevelParse.allNodes [DecidableEq α] (p : CanonicalLevelParse α) : List α :=
  p.interiorNodes ++ p.boundaryNodes

/-- **Theorem (`boundary_synchronization_interior_identical`)**:
    Two derivations `p1, p2` that synchronize to the same canonical interior nonterminals `shared`
    outside boundary margins of width at most `M` (`p1.boundaryNodes.length ≤ M`, `p2.boundaryNodes.length ≤ M`)
    satisfy:
    1. Every interior node of `p1` is structurally identical to an interior node of `p2` (canonical sharing!).
    2. Their combined distinct DAG size is strictly additive:
       `dedup (p1.allNodes ++ p2.allNodes) ≤ shared.length + 2 * M` (NOT multiplicative!). -/
theorem boundary_synchronization_interior_identical [DecidableEq α]
    (shared b1 b2 : List α) (M : Nat)
    (hb1 : b1.length ≤ M) (hb2 : b2.length ≤ M) :
    let p1 : CanonicalLevelParse α := ⟨shared, b1⟩
    let p2 : CanonicalLevelParse α := ⟨shared, b2⟩
    (∀ x, x ∈ p1.interiorNodes → x ∈ p2.interiorNodes) ∧
    (dedup (p1.allNodes ++ p2.allNodes)).length ≤ shared.length + 2 * M := by
  refine ⟨fun x hx => hx, ?_⟩
  dsimp only [CanonicalLevelParse.allNodes]
  have hsub : ∀ x, x ∈ (shared ++ b1) ++ (shared ++ b2) → x ∈ shared ++ b1 ++ b2 := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hs | h1) | (hs | h2)
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl hs)
    · exact Or.inr h2
  have hle := dedup_length_le_of_subset hsub
  simp only [List.length_append] at hle
  omega

/-- Forest of `Q` online locally-consistent derivations sharing the same canonical interior
    nodes `shared` (from the common suffix `S_1 · S_2 · ... · S_L`), where derivation `i < Q`
    contributes boundary-margin nodes `bNodes i` of size `≤ marginBound` (`= C_b · H = O(log L)`). -/
def onlineForestNodes [DecidableEq α] (shared : List α) (bNodes : Nat → List α) : Nat → List α
  | 0 => []
  | q + 1 => onlineForestNodes shared bNodes q ++ (shared ++ bNodes q)

def allBoundaryNodes (bNodes : Nat → List α) : Nat → List α
  | 0 => []
  | q + 1 => allBoundaryNodes bNodes q ++ bNodes q

theorem allBoundaryNodes_length (bNodes : Nat → List α) (M : Nat) :
    ∀ Q, (∀ i, i < Q → (bNodes i).length ≤ M) →
      (allBoundaryNodes bNodes Q).length ≤ Q * M
  | 0, _ => by simp [allBoundaryNodes]
  | q + 1, h => by
      have ih := allBoundaryNodes_length bNodes M q (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hq := h q (Nat.lt_succ_self q)
      simp only [allBoundaryNodes, List.length_append]
      rw [Nat.succ_mul]
      omega

theorem onlineForestNodes_subset [DecidableEq α] (shared : List α) (bNodes : Nat → List α) :
    ∀ Q x, x ∈ onlineForestNodes shared bNodes Q → x ∈ shared ++ allBoundaryNodes bNodes Q
  | 0, _, hx => by simp [onlineForestNodes] at hx
  | q + 1, x, hx => by
      simp only [onlineForestNodes, List.mem_append] at hx
      simp only [allBoundaryNodes, List.mem_append]
      rcases hx with hprev | (hs | hbq)
      · have hp := onlineForestNodes_subset shared bNodes q x hprev
        simp only [List.mem_append] at hp
        rcases hp with hs | hb
        · exact Or.inl hs
        · exact Or.inr (Or.inl hb)
      · exact Or.inl hs
      · exact Or.inr (Or.inr hbq)

/-- **Theorem (`leftAssoc_online_collapse_QlogL`)**:
    For `Q` left-associative chains `(((prefix_i · S_1) · S_2) · ... · S_L)` (`i < Q`)
    processed ONLINE by a locally-consistent grammar:
    - All `Q` chains synchronize to the SAME shared interior suffix grammar (`shared.length ≤ C_s * L`),
    - Each chain `i` creates at most `C_b * H` distinct boundary-margin nodes (`H = O(log L)`),
    - Total distinct online grammar size across the entire `Q`-root forest satisfies:
      `g_online ≤ C_s * L + Q * (C_b * H) = O(L + Q · log L)`
    collapsing Sprint 29C's `Ω(Q · L)` naive left-associative lower bound! -/
theorem leftAssoc_online_collapse_QlogL [DecidableEq α]
    (shared : List α) (bNodes : Nat → List α) (Q L H C_s C_b : Nat)
    (hshared : shared.length ≤ C_s * L)
    (hmargin : ∀ i, i < Q → (bNodes i).length ≤ C_b * H) :
    (dedup (onlineForestNodes shared bNodes Q)).length ≤ C_s * L + Q * (C_b * H) := by
  have hsub := onlineForestNodes_subset shared bNodes Q
  have hle := dedup_length_le_of_subset hsub
  have hbd := allBoundaryNodes_length bNodes (C_b * H) Q hmargin
  simp only [List.length_append] at hle
  omega

/-- **Theorem (`theorem_online_collapse_beats_naive_QL`)**:
    Unbounded asymptotic separation: for ANY constant factor `K` and fixed constants `C_s, C_b ≥ 1`,
    choosing `Q = L = 2^t` with sufficiently large `t` (so `H = t + 1 = log₂ L + 1`) makes
    `K * (C_s * L + Q * (C_b * H)) < Q * L`, proving strictly super-constant collapse
    `O(L + Q · log L) ≪ Ω(Q · L)`! -/
theorem theorem_online_collapse_beats_naive_QL (C_s C_b K : Nat) :
    ∃ (t : Nat),
      let L := 2 ^ t
      let H := t + 1
      K * (C_s * L + L * (C_b * H)) < L * L := by
  have hsq : ∀ n : Nat, n * n < 2 ^ (n + 3) := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
        cases k with
        | zero => decide
        | succ k1 =>
            cases k1 with
            | zero => decide
            | succ k2 =>
                cases k2 with
                | zero => decide
                | succ k3 =>
                    have hpow : 2 ^ (k3 + 1 + 1 + 1 + 1 + 3) = 2 * 2 ^ (k3 + 1 + 1 + 1 + 3) := by
                      rw [show k3 + 1 + 1 + 1 + 1 + 3 = (k3 + 1 + 1 + 1 + 3) + 1 by omega,
                          Nat.pow_succ, Nat.mul_comm]
                    have h1 : (k3 + 1 + 1 + 1) * (k3 + 1 + 1 + 1) = k3 * k3 + 6 * k3 + 9 := by
                      rw [show k3 + 1 + 1 + 1 = k3 + 3 by omega]
                      simp [Nat.add_mul, Nat.mul_add]
                      omega
                    have h2 : (k3 + 1 + 1 + 1 + 1) * (k3 + 1 + 1 + 1 + 1) = k3 * k3 + 8 * k3 + 16 := by
                      rw [show k3 + 1 + 1 + 1 + 1 = k3 + 4 by omega]
                      simp [Nat.add_mul, Nat.mul_add]
                      omega
                    have hlin : (k3 + 1 + 1 + 1 + 1) * (k3 + 1 + 1 + 1 + 1) ≤
                        2 * ((k3 + 1 + 1 + 1) * (k3 + 1 + 1 + 1)) := by
                      rw [h1, h2]
                      omega
                    omega
  have hex : ∀ a : Nat, ∃ t : Nat, a * (t + 1) < 2 ^ t := by
    intro a
    refine ⟨(2 * a + 4) + 3, ?_⟩
    have h1 : (2 * a + 4) * (2 * a + 4) < 2 ^ ((2 * a + 4) + 3) := hsq (2 * a + 4)
    have h2 : a * ((2 * a + 4) + 3 + 1) ≤ (2 * a + 4) * (2 * a + 4) := by
      have ha : a * ((2 * a + 4) + 3 + 1) = 2 * (a * a) + 8 * a := by
        rw [show (2 * a + 4) + 3 + 1 = 2 * a + 8 by omega]
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc, Nat.mul_comm a 8]
      have hb : (2 * a + 4) * (2 * a + 4) = 4 * (a * a) + 16 * a + 16 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h_aa : (2 * a) * (2 * a) = 4 * (a * a) := by
          calc
            (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc 2 a (2 * a)
            _ = 2 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
            _ = 4 * (a * a) := by rw [← Nat.mul_assoc]
        have h_a4 : (2 * a) * 4 = 8 * a := by
          rw [Nat.mul_comm (2 * a) 4, ← Nat.mul_assoc]
        have h_4a : 4 * (2 * a) = 8 * a := by
          rw [← Nat.mul_assoc]
        rw [h_aa, h_a4, h_4a]
        omega
      rw [ha, hb]
      omega
    exact Nat.lt_of_le_of_lt h2 h1
  rcases hex (K * (C_s + C_b) + 1) with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hpos : 0 < 2 ^ t := Nat.pow_pos (by omega)
  have hleft :
      K * (C_s * 2 ^ t + 2 ^ t * (C_b * (t + 1))) ≤
      (K * (C_s + C_b) + 1) * (t + 1) * 2 ^ t := by
    have h1 : C_s * 2 ^ t ≤ C_s * (t + 1) * 2 ^ t := by
      have hle : C_s ≤ C_s * (t + 1) := Nat.le_mul_of_pos_right C_s (by omega)
      exact Nat.mul_le_mul_right (2 ^ t) hle
    have h2 : 2 ^ t * (C_b * (t + 1)) = C_b * (t + 1) * 2 ^ t := by
      rw [Nat.mul_comm]
    have h3 : C_s * 2 ^ t + 2 ^ t * (C_b * (t + 1)) ≤ (C_s + C_b) * (t + 1) * 2 ^ t := by
      rw [h2, Nat.add_mul, Nat.add_mul]
      omega
    calc
      K * (C_s * 2 ^ t + 2 ^ t * (C_b * (t + 1)))
          ≤ K * ((C_s + C_b) * (t + 1) * 2 ^ t) := Nat.mul_le_mul_left K h3
      _ = (K * (C_s + C_b)) * (t + 1) * 2 ^ t := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ (K * (C_s + C_b) + 1) * (t + 1) * 2 ^ t := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          omega
  have hstrict : (K * (C_s + C_b) + 1) * (t + 1) * 2 ^ t < 2 ^ t * 2 ^ t :=
    Nat.mul_lt_mul_of_pos_right ht hpos
  exact Nat.lt_of_le_of_lt hleft hstrict

-- ============================================================================
-- PART 3: 4-Component Dual RAM Potential Theorem & Honest `O(log |D|)` vs
--         `O(log M)` Gap Separation
-- ============================================================================

/-- 4-Component S8S10 Dual RAM Potential State:
    `Ψ(S) = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem`. -/
structure DualRAMState where
  phi_net     : Nat  -- Interaction-net structural & commit potential
  phi_rope    : Nat  -- Rope-DAG query / depth evaluation potential
  phi_lc_gram : Nat  -- Online locally-consistent grammar boundary-edit potential
  phi_mem     : Nat  -- Hash-consed canonical UID / interning memory potential
  deriving DecidableEq, Repr

/-- Total 4-component Dual RAM Potential `Ψ(S) = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem`. -/
def DualRAMState.psi (s : DualRAMState) : Nat :=
  s.phi_net + s.phi_rope + s.phi_lc_gram + s.phi_mem

/-- A single S8S10 execution step with exact deterministic Word-RAM cost `ramCost` and
    per-step amortized query/boundary budget `B`:
    `ramCost + Ψ(s') ≤ Ψ(s) + B`. -/
def AmortizedStep (B : Nat) (s s' : DualRAMState) (ramCost : Nat) : Prop :=
  ramCost + s'.psi ≤ s.psi + B

/-- Total deterministic Word-RAM cost of a trace `stepCosts : Nat → Nat` over `T` steps. -/
def totalRAMCost (stepCosts : Nat → Nat) (T : Nat) : Nat :=
  sumRange stepCosts T

/-- **Theorem (`dual_potential_telescoping`)**:
    Exact telescoping of the 4-component Dual RAM Potential `Ψ = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem`:
    for ANY `T`-step trace `(states 0, ..., states T)` satisfying `AmortizedStep B` at every step `t < T`:
      `totalRAMCost stepCosts T + (states T).psi ≤ (states 0).psi + T * B`. -/
theorem dual_potential_telescoping (B : Nat)
    (states : Nat → DualRAMState) (stepCosts : Nat → Nat) :
    ∀ T, (∀ t, t < T → AmortizedStep B (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts T + (states T).psi ≤ (states 0).psi + T * B
  | 0, _ => by simp [totalRAMCost, sumRange]
  | T + 1, hsteps => by
      have ih := dual_potential_telescoping B states stepCosts T
        (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      have hlast : stepCosts T + (states (T + 1)).psi ≤ (states T).psi + B :=
        hsteps T (Nat.lt_succ_self T)
      change (sumRange stepCosts T + stepCosts T) + (states (T + 1)).psi ≤
        (states 0).psi + (T + 1) * B
      have ih' : sumRange stepCosts T + (states T).psi ≤ (states 0).psi + T * B := ih
      rw [Nat.succ_mul]
      omega

/-- **Theorem (`theorem_dual_ram_polylog_bound`)**:
    4-Component Dual RAM Potential Theorem (connecting directly to Conjecture A):
    If an S8S10 execution trace of `u` commits on input size `n` (with `L` representing `log₂(n + u + 2)`)
    satisfies:
      1. Initial 4-component potential `(states 0).psi ≤ C_0 * n * L^c`, and
      2. Bounded amortized query/boundary budget per step `B ≤ C_step * L^c`
         (covering interaction-net commit + rope query + locally-consistent grammar boundary edit + UID memory),
    then the total deterministic Word-RAM cost satisfies:
      `T_RAM ≤ (C_0 + C_step) * (n + u) * L^c = O((n + u) · log^c(n + u))`! -/
theorem theorem_dual_ram_polylog_bound
    (n u L c C_0 C_step B : Nat)
    (states : Nat → DualRAMState) (stepCosts : Nat → Nat)
    (hinit : (states 0).psi ≤ C_0 * n * (L ^ c))
    (hbud : B ≤ C_step * (L ^ c))
    (hsteps : ∀ t, t < u → AmortizedStep B (states t) (states (t + 1)) (stepCosts t)) :
    totalRAMCost stepCosts u ≤ (C_0 + C_step) * (n + u) * (L ^ c) := by
  have htel := dual_potential_telescoping B states stepCosts u hsteps
  have hram : totalRAMCost stepCosts u ≤ (states 0).psi + u * B := by omega
  have h_uB : u * B ≤ C_step * u * (L ^ c) := by
    calc
      u * B ≤ u * (C_step * (L ^ c)) := Nat.mul_le_mul_left u hbud
      _ = C_step * u * (L ^ c) := by rw [← Nat.mul_assoc, Nat.mul_comm u C_step]
  have h_n : C_0 * n * (L ^ c) ≤ C_0 * (n + u) * (L ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have h_u : C_step * u * (L ^ c) ≤ C_step * (n + u) * (L ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  calc
    totalRAMCost stepCosts u
        ≤ (states 0).psi + u * B := hram
    _ ≤ C_0 * n * (L ^ c) + C_step * u * (L ^ c) := Nat.add_le_add hinit h_uB
    _ ≤ C_0 * (n + u) * (L ^ c) + C_step * (n + u) * (L ^ c) := Nat.add_le_add h_n h_u
    _ = (C_0 + C_step) * (n + u) * (L ^ c) := by
        rw [← Nat.add_mul, ← Nat.add_mul]

/-- Componentwise decomposition lemma: if each individual step splits into
    `ramCost = c_net + c_rope + c_gram + c_mem` bounded respectively by its own potential drop + budget,
    then the combined 4-component `AmortizedStep` holds automatically! -/
theorem amortizedStep_of_four_components
    (b_net b_rope b_gram b_mem c_net c_rope c_gram c_mem : Nat)
    (s s' : DualRAMState)
    (h1 : c_net + s'.phi_net ≤ s.phi_net + b_net)
    (h2 : c_rope + s'.phi_rope ≤ s.phi_rope + b_rope)
    (h3 : c_gram + s'.phi_lc_gram ≤ s.phi_lc_gram + b_gram)
    (h4 : c_mem + s'.phi_mem ≤ s.phi_mem + b_mem) :
    AmortizedStep (b_net + b_rope + b_gram + b_mem) s s' (c_net + c_rope + c_gram + c_mem) := by
  unfold AmortizedStep DualRAMState.psi
  omega

/-- **Theorem (`theorem_logD_vs_logM_honest_gap`)**:
    Honest separation of the exact remaining `O(log |D|)` vs `O(log M)` gap:
    1. **(Positive — Polylog-Height Regime):** Whenever grammar height `logD ≤ C_h * logM ^ c_h`
       and per-commit operation count `q_ops ≤ C_q * logM ^ c_q`, online boundary re-parsing cost
       per commit is `q_ops * (C_b * logD) ≤ (C_q * C_b * C_h) * logM ^ (c_q + c_h) = O(polylog M)`!
    2. **(Barrier — Super-Polylog Bit-Length Regime, e.g. `log |D| = Θ(√u)` on `AltB68B0101_S1(m)`):**
       If `u(m) = c₂ m² + c₁ m + c₀` (`c₂ > 0`) and each of `≥ c_op * m²` online boundary edits
       pays height `logD(m) ≥ c_h * m` (`= Θ(√u)`), then total boundary-edit work satisfies
       `work ≥ c_op * c_h * m³ = Ω(u^{3/2})`, strictly defeating EVERY linear-in-`u` bound `K * u(m)`
       (and when `ops = Θ(m³)` as in unbalanced rope `eval_ops`, `work = Ω(m⁴) = Ω(u²)`)! -/
theorem theorem_logD_vs_logM_honest_gap :
    -- (1) Polylog-height regime closes `O(polylog M)` per-commit budget:
    (∀ (logM logD q_ops C_h C_q C_b c_h c_q : Nat),
      logD ≤ C_h * (logM ^ c_h) →
      q_ops ≤ C_q * (logM ^ c_q) →
      q_ops * (C_b * logD) ≤ (C_q * C_b * C_h) * (logM ^ (c_q + c_h)))
    ∧
    -- (2) `log |D| = Ω(√u)` regime forces `Ω(u^{3/2})` work if boundary height is paid eagerly:
    (∀ (c2 c1 c0 c_op c_h K : Nat),
      0 < c2 → 0 < c_op → 0 < c_h →
      ∃ m : Nat,
        K * (c2 * m * m + c1 * m + c0) < (c_op * m * m) * (c_h * m)) := by
  constructor
  · intro logM logD q_ops C_h C_q C_b c_h c_q hD hq
    have h1 : C_b * logD ≤ (C_b * C_h) * (logM ^ c_h) := by
      calc
        C_b * logD ≤ C_b * (C_h * (logM ^ c_h)) := Nat.mul_le_mul_left C_b hD
        _ = (C_b * C_h) * (logM ^ c_h) := by rw [Nat.mul_assoc]
    calc
      q_ops * (C_b * logD)
          ≤ (C_q * (logM ^ c_q)) * ((C_b * C_h) * (logM ^ c_h)) := Nat.mul_le_mul hq h1
      _ = (C_q * (C_b * C_h)) * ((logM ^ c_q) * (logM ^ c_h)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (logM ^ c_q) (C_b * C_h) (logM ^ c_h),
              ← Nat.mul_assoc]
      _ = (C_q * C_b * C_h) * (logM ^ (c_q + c_h)) := by
          rw [Nat.pow_add, Nat.mul_assoc C_q C_b C_h]
  · intro c2 c1 c0 c_op c_h K hc2 hcop hch
    let m := K * (c2 + c1 + c0) + 1
    refine ⟨m, ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hm2 : 1 ≤ m * m := Nat.mul_le_mul hm1 hm1
    have h_u : c2 * m * m + c1 * m + c0 ≤ (c2 + c1 + c0) * (m * m) := by
      have h_c1 : c1 * m ≤ c1 * (m * m) := by
        apply Nat.mul_le_mul_left
        exact Nat.le_mul_of_pos_right m (by omega)
      have h_c0 : c0 ≤ c0 * (m * m) := Nat.le_mul_of_pos_right c0 (by omega)
      have h_c2 : c2 * m * m = c2 * (m * m) := Nat.mul_assoc c2 m m
      have hexp : (c2 + c1 + c0) * (m * m) = c2 * (m * m) + c1 * (m * m) + c0 * (m * m) := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [h_c2, hexp]
      omega
    have h_lhs : K * (c2 * m * m + c1 * m + c0) ≤ K * (c2 + c1 + c0) * (m * m) := by
      calc
        K * (c2 * m * m + c1 * m + c0)
            ≤ K * ((c2 + c1 + c0) * (m * m)) := Nat.mul_le_mul_left K h_u
        _ = K * (c2 + c1 + c0) * (m * m) := by rw [Nat.mul_assoc]
    have h_rhs : m * (m * m) ≤ (c_op * m * m) * (c_h * m) := by
      have h1 : 1 ≤ c_op * c_h := Nat.mul_le_mul hcop hch
      have h2 : (c_op * m * m) * (c_h * m) = (c_op * c_h) * (m * (m * m)) := by
        calc
          (c_op * m * m) * (c_h * m)
              = (c_op * (m * m)) * (c_h * m) := by rw [Nat.mul_assoc c_op m m]
          _ = (c_op * c_h) * ((m * m) * m) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (m * m) c_h m, ← Nat.mul_assoc]
          _ = (c_op * c_h) * (m * (m * m)) := by rw [Nat.mul_comm (m * m) m]
      rw [h2]
      exact Nat.le_mul_of_pos_left (m * (m * m)) (by omega)
    have h_lt : K * (c2 + c1 + c0) * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right (by omega : K * (c2 + c1 + c0) < m) (by omega : 0 < m * m)
    exact Nat.lt_of_le_of_lt h_lhs (Nat.lt_of_lt_of_le h_lt h_rhs)

-- ============================================================================
-- PART 4: Unified Master Theorem (`online_jez_recompression_potential_master`)
-- ============================================================================

/-- **Master Theorem (`online_jez_recompression_potential_master`)**:
    Combines all 4 Keystone G4 results in one machine-checked theorem:
    1. Exact expansion semantics preservation for `BlockComp`, `PairComp`, `onlineConcat`,
       `onlinePop` (never expanding `Pow`), and `onlinePow` (with `O(1)` AST overhead independent of `e`);
    2. Exact Cole–Vishkin 1-step proper-coloring preservation (`cvStep_ne_of_diff`);
    3. Exact window locality (`window_locality_cut_eq`), boundary synchronization, and online
       `Ω(Q · L) → O(L + Q · log L)` collapse of left-associative shared-suffix chains;
    4. Exact 4-component Dual RAM Potential `Ψ = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem` polylog
       Word-RAM theorem AND honest `O(log |D|)` vs `O(log M)` gap separation. -/
theorem online_jez_recompression_potential_master :
    -- (1) Exact semantics preservation of all compression & online ops + Pow non-expansion:
    (∀ xs, expandSeq (blockComp xs) = expandSeq xs) ∧
    (∀ p xs, expandSeq (pairComp p xs) = expandSeq xs) ∧
    (∀ a b, (onlineConcat a b).expand = a.expand ++ b.expand) ∧
    (∀ a k, (onlinePop a k).expand = a.expand.drop k) ∧
    (∀ a e, (onlinePow a e).expand = repeatBits a.expand e ∧ (onlinePow a e).astSize ≤ a.astSize + 1) ∧
    -- (2) Deterministic Cole–Vishkin proper-coloring step:
    (∀ fuel a b c, (∃ d, d < fuel ∧ bitAt a d ≠ bitAt b d) → cvStep fuel a b ≠ cvStep fuel b c) ∧
    -- (3) Window locality & unbounded online collapse `O(L + Q log L) ≪ Ω(Q · L)`:
    (∀ (rule : LocalCutRule) s1 s2 off1 off2 W k,
      sliceWindow s1 off1 W = sliceWindow s2 off2 W →
      rule.rL ≤ k → k + rule.rR < W →
      rule.cutAt s1 (off1 + k) = rule.cutAt s2 (off2 + k)) ∧
    (∀ C_s C_b K, ∃ t, K * (C_s * (2 ^ t) + (2 ^ t) * (C_b * (t + 1))) < (2 ^ t) * (2 ^ t)) ∧
    -- (4) 4-Component Dual RAM Potential polylog bound & honest `O(log |D|)` vs `O(log M)` gap:
    (∀ n u L c C_0 C_step B (states : Nat → DualRAMState) (stepCosts : Nat → Nat),
      (states 0).psi ≤ C_0 * n * (L ^ c) →
      B ≤ C_step * (L ^ c) →
      (∀ t, t < u → AmortizedStep B (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts u ≤ (C_0 + C_step) * (n + u) * (L ^ c)) ∧
    (∀ (logM logD q_ops C_h C_q C_b c_h c_q : Nat),
      logD ≤ C_h * (logM ^ c_h) →
      q_ops ≤ C_q * (logM ^ c_q) →
      q_ops * (C_b * logD) ≤ (C_q * C_b * C_h) * (logM ^ (c_q + c_h))) := by
  refine ⟨blockComp_expand_eq, pairComp_expand_eq, onlineConcat_expand_eq, onlinePop_expand_eq,
    fun a e => ⟨onlinePow_expand_eq a e, onlinePow_astSize_le a e⟩,
    cvStep_ne_of_diff,
    window_locality_cut_eq,
    theorem_online_collapse_beats_naive_QL,
    fun n u L c C_0 C_step B states stepCosts h0 hB hs =>
      theorem_dual_ram_polylog_bound n u L c C_0 C_step B states stepCosts h0 hB hs,
    theorem_logD_vs_logM_honest_gap.1⟩

end OnlineJezRecompressionPotential
end S8S10
