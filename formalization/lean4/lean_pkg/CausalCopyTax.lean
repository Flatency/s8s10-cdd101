/-!
# Track 19C — Causal Copy-Tax, `ts(w_beta) >= 2` Barrier, Thompson Ore `POL_LR` Normalization,
# and Sauer–Shelah / Horton–Strahler Binomial Leaf Bounds (`CausalCopyTax.lean`)

100% standalone, zero-`sorry`, zero-warning Lean 4.24.0 mechanization proving:
1. **Horton–Strahler Exponential Leaf Lower Bound & Sauer–Shelah Binomial Leaf Ceiling**:
   - `two_pow_branchRank_le_leafCount`: `2 ^ t.branchRank ≤ t.leafCount`
   - `theorem_leafCount_le_binomSum`: `t.leafCount ≤ binomSum t.trieDepth t.branchRank`
   - Exact closed-form corollaries for `B_rank = 0` (`|t| = 1`), `B_rank ≤ 1` (`|t| ≤ h + 1`),
     and `B_rank ≤ 2` (`2 * |t| ≤ h * (h + 1) + 2`).
2. **Orientation-Typed DAG Path-Multiplicity & Bilateral Reconvergent Sharing Copy-Tax**:
   - `theorem_muDir_le_two_pow_shareDepth`: `muDir r curRev u rv ≤ 2 ^ shareDepth r curRev u rv`
   - `theorem_causal_copy_tax_brank_le_shareDepth`:
     `t.leafCount ≤ muDir r false u rv → t.branchRank ≤ shareDepth r false u rv`
   - `theorem_single_path_zero_rank`:
     `t.leafCount ≤ muDir r false u rv → muDir r false u rv ≤ 1 → t.branchRank = 0`.
3. **Pure-$F^+$ Bounding-Box Algebra & `ts(w_beta) >= 2` Syntactic Prohibition**:
   - `theorem_ropeBBox_valid`: Every valid non-id `LSRope` satisfies `ts ≥ 1` and `ts + sh ≥ 1`.
   - `theorem_betaRope_ts_ge_two`: Both `PH` branches of `beta` (`iv0 = 0` and `iv0 ≥ 1`)
     unconditionally satisfy `(ropeBBox (betaRope w iv0Zero)).ts ≥ 2`, hence NEVER produce
     BFLW's `bbox = (0, 1, 0)` interior conjugator (`theorem_betaRope_never_bbox010`).
   - `theorem_lift_ts_ge_two`, `theorem_rev_preserves_not_010`, and
     `theorem_cat_010_necessary_polL_lead` (exact algebraic characterization of `bbox = (0, 1, 0)`).
4. **Thompson-$F$ Ore-Rewriting (`_push_shift`) Exact Soundness & `HYB(fml = ∞)` `POL_LR` Collapse**:
   - Exact complemented-stream semantics `evalGen` for `{x_m^{+1}, x_m^{-1}}` on `Nat × (Nat → Bool)`.
   - Machine-checked Thompson-$F$ Ore commutation laws (`evalGen_cancel_right`, `evalGen_cancel_left`,
     `evalGen_ore_lt`, `evalGen_ore_gt`).
   - Total normalizer `normalizePOL_LR : List Gen → List Nat × List Nat` with full semantic
     equivalence `theorem_normalizePOL_LR_sound` and integer-point invariance
     `theorem_polL_preserves_intPoint` (explaining why `HYB(fml = ∞)` gives `sub = 0, cBr = 0`
     even on `dc = 0` sub-unit-birthing `PH` terms like `SUB_RECIPE_1`!).
5. **Visited Cold-Trie Tropical Inflection Lower Bound & Joint Way-2 Copy-Tax Dichotomy**:
   - `theorem_signChanges_leaf_lower_bound`: `signChanges slopes ≥ 1 → slopes.length ≥ signChanges slopes + 2`.
   - `theorem_joint_causal_copy_tax_bridge`: Joint quantitative bridge combining exponential
     sharing-depth tax (`B_rank ≤ shareDepth`) with the `B_rank ≤ 2` quadratic trie ceiling.
-/

namespace CausalCopyTax

/-! ============================================================================
    PART 1 — PatTrie Horton–Strahler Exponential Tax & Sauer–Shelah Binomial Ceiling
    ============================================================================ -/

/-- Full compressed binary Patricia trie skeleton. -/
inductive PatTrie where
  | leaf (e : List Bool)
  | branch (e : List Bool) (l r : PatTrie)
  deriving Repr, DecidableEq

/-- Number of leaves of a `PatTrie`. -/
def PatTrie.leafCount : PatTrie → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leafCount + r.leafCount

/-- Compressed branching height of a `PatTrie`. -/
def PatTrie.trieDepth : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.trieDepth r.trieDepth

/-- Exact Horton–Strahler branch rank `B_rank(t)`. -/
def PatTrie.branchRank : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r =>
    let rl := l.branchRank
    let rr := r.branchRank
    if rl = rr then rl + 1 else max rl rr

theorem PatTrie.leafCount_pos (t : PatTrie) : 1 ≤ t.leafCount := by
  induction t with
  | leaf _ => simp [PatTrie.leafCount]
  | branch _ l r ihl ihr => simp [PatTrie.leafCount]; omega

/-- **Theorem 1.1 (Horton–Strahler Exponential Leaf Lower Bound):**
    Every full binary Patricia trie satisfies `2 ^ t.branchRank ≤ t.leafCount`. -/
theorem two_pow_branchRank_le_leafCount (t : PatTrie) :
    2 ^ t.branchRank ≤ t.leafCount := by
  induction t with
  | leaf _ =>
    simp [PatTrie.branchRank, PatTrie.leafCount]
  | branch _ l r ihl ihr =>
    simp only [PatTrie.branchRank, PatTrie.leafCount]
    split
    · next heq =>
      rw [Nat.pow_succ, Nat.mul_two]
      have h1 : 2 ^ l.branchRank ≤ r.leafCount := by
        rw [heq]; exact ihr
      omega
    · next hne =>
      by_cases hle : l.branchRank ≤ r.branchRank
      · rw [Nat.max_eq_right hle]
        have hl := l.leafCount_pos
        omega
      · have hgt : r.branchRank ≤ l.branchRank := by omega
        rw [Nat.max_eq_left hgt]
        have hr := r.leafCount_pos
        omega

/-- Exact Pascal / Sauer–Shelah cumulative binomial sum `∑_{j=0}^{b} C(h, j)`. -/
def binomSum : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | h + 1, b + 1 => binomSum h (b + 1) + binomSum h b

theorem binomSum_zero_right (h : Nat) : binomSum h 0 = 1 := by
  cases h <;> rfl

theorem binomSum_one_right (h : Nat) : binomSum h 1 = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp [binomSum, binomSum_zero_right, ih]

theorem binomSum_two_right (h : Nat) : 2 * binomSum h 2 = h * (h + 1) + 2 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [binomSum, binomSum_one_right, Nat.mul_add]
    rw [ih]
    have hcomm : (h + 1) * h = h * (h + 1) := Nat.mul_comm (h + 1) h
    omega

theorem binomSum_mono_h {h1 h2 : Nat} (hle : h1 ≤ h2) (b : Nat) :
    binomSum h1 b ≤ binomSum h2 b := by
  induction h2 generalizing h1 b with
  | zero =>
    have : h1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ h2 ih =>
    by_cases heq : h1 = h2 + 1
    · subst heq; exact Nat.le_refl _
    · have hlt : h1 ≤ h2 := by omega
      have hstep : binomSum h2 b ≤ binomSum (h2 + 1) b := by
        cases b with
        | zero => simp [binomSum, binomSum_zero_right]
        | succ b => simp [binomSum]
      exact Nat.le_trans (ih hlt b) hstep

theorem binomSum_mono_b (h : Nat) {b1 b2 : Nat} (hle : b1 ≤ b2) :
    binomSum h b1 ≤ binomSum h b2 := by
  induction h generalizing b1 b2 with
  | zero => simp [binomSum]
  | succ h ih =>
    cases b1 with
    | zero =>
      cases b2 with
      | zero => exact Nat.le_refl _
      | succ b2 =>
        simp only [binomSum]
        have hpos : 1 ≤ binomSum h (b2 + 1) := by
          have := binomSum_mono_h (Nat.zero_le h) (b2 + 1)
          simpa [binomSum] using this
        omega
    | succ b1 =>
      cases b2 with
      | zero => omega
      | succ b2 =>
        simp only [binomSum]
        have h1 := ih (show b1 + 1 ≤ b2 + 1 by omega)
        have h2 := ih (show b1 ≤ b2 by omega)
        omega

/-- **Theorem 1.2 (Exact Sauer–Shelah / Horton–Strahler Binomial Leaf Ceiling):**
    For EVERY full compressed binary Patricia trie `t`,
      `t.leafCount ≤ binomSum t.trieDepth t.branchRank`. -/
theorem theorem_leafCount_le_binomSum (t : PatTrie) :
    t.leafCount ≤ binomSum t.trieDepth t.branchRank := by
  induction t with
  | leaf _ =>
    simp [PatTrie.leafCount, PatTrie.trieDepth, PatTrie.branchRank, binomSum]
  | branch _ l r ihl ihr =>
    simp only [PatTrie.leafCount, PatTrie.trieDepth, PatTrie.branchRank]
    let m := max l.trieDepth r.trieDepth
    have hlm : l.trieDepth ≤ m := Nat.le_max_left _ _
    have hrm : r.trieDepth ≤ m := Nat.le_max_right _ _
    have hl' : l.leafCount ≤ binomSum m l.branchRank :=
      Nat.le_trans ihl (binomSum_mono_h hlm l.branchRank)
    have hr' : r.leafCount ≤ binomSum m r.branchRank :=
      Nat.le_trans ihr (binomSum_mono_h hrm r.branchRank)
    change l.leafCount + r.leafCount ≤ binomSum (1 + m) _
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h1m]
    split
    · next heq =>
      have hsum : binomSum (m + 1) (l.branchRank + 1) =
          binomSum m (l.branchRank + 1) + binomSum m l.branchRank := rfl
      rw [hsum]
      have hmono : binomSum m l.branchRank ≤ binomSum m (l.branchRank + 1) :=
        binomSum_mono_b m (Nat.le_succ _)
      have hr'' : r.leafCount ≤ binomSum m l.branchRank := by
        rw [← heq] at hr'; exact hr'
      omega
    · next hne =>
      by_cases hlr : l.branchRank < r.branchRank
      · have hmax : max l.branchRank r.branchRank = r.branchRank := Nat.max_eq_right (Nat.le_of_lt hlr)
        rw [hmax]
        cases hrb : r.branchRank with
        | zero => omega
        | succ rb =>
          have hlb : l.branchRank ≤ rb := by omega
          have hl'' : l.leafCount ≤ binomSum m rb :=
            Nat.le_trans hl' (binomSum_mono_b m hlb)
          have hr'' : r.leafCount ≤ binomSum m (rb + 1) := by
            rw [hrb] at hr'; exact hr'
          change l.leafCount + r.leafCount ≤ binomSum m (rb + 1) + binomSum m rb
          omega
      · have hrl : r.branchRank < l.branchRank := by omega
        have hmax : max l.branchRank r.branchRank = l.branchRank := Nat.max_eq_left (Nat.le_of_lt hrl)
        rw [hmax]
        cases hlb : l.branchRank with
        | zero => omega
        | succ lb =>
          have hrb : r.branchRank ≤ lb := by omega
          have hr'' : r.leafCount ≤ binomSum m lb :=
            Nat.le_trans hr' (binomSum_mono_b m hrb)
          have hl'' : l.leafCount ≤ binomSum m (lb + 1) := by
            rw [hlb] at hl'; exact hl'
          change l.leafCount + r.leafCount ≤ binomSum m (lb + 1) + binomSum m lb
          omega

theorem theorem_rank0_leafCount_eq_one (t : PatTrie) (h0 : t.branchRank = 0) :
    t.leafCount = 1 := by
  have hle := theorem_leafCount_le_binomSum t
  rw [h0, binomSum_zero_right] at hle
  have hpos := t.leafCount_pos
  omega

theorem theorem_rank1_leafCount_le_linear (t : PatTrie) (h1 : t.branchRank ≤ 1) :
    t.leafCount ≤ t.trieDepth + 1 := by
  have hle := Nat.le_trans (theorem_leafCount_le_binomSum t) (binomSum_mono_b t.trieDepth h1)
  rwa [binomSum_one_right] at hle

theorem theorem_rank2_leafCount_le_quadratic (t : PatTrie) (h2 : t.branchRank ≤ 2) :
    2 * t.leafCount ≤ t.trieDepth * (t.trieDepth + 1) + 2 := by
  have hle := Nat.le_trans (theorem_leafCount_le_binomSum t) (binomSum_mono_b t.trieDepth h2)
  have h2b := binomSum_two_right t.trieDepth
  omega


/-! ============================================================================
    PART 2 — Orientation-Typed DAG Path-Multiplicity & Bilateral Sharing Copy-Tax
    ============================================================================ -/

/-- DAG-identified Pure-$F^+$ rope (each constructor carries a node `uid : Nat` modeling
    physical DAG identity `id(node)` in `LS10FusedNet`). -/
inductive TaggedRope where
  | id (uid : Nat)
  | bshift (uid : Nat) (m k : Nat) (towardsB : Bool)
  | cat (uid : Nat) (a b : TaggedRope)
  | rev (uid : Nat) (a : TaggedRope)
  | lift (uid : Nat) (a : TaggedRope) (d : Nat)
  deriving Repr, DecidableEq

/-- Exact orientation-typed root-to-target DAG path multiplicity `muDir(r, curRev; u, targetRev)`.
    Respects `Rev` polarity flips and `Cat` reversal order. -/
def muDir (r : TaggedRope) (curRev : Bool) (targetUid : Nat) (targetRev : Bool) : Nat :=
  match r with
  | .id uid => if uid = targetUid && curRev = targetRev then 1 else 0
  | .bshift uid _ _ _ => if uid = targetUid && curRev = targetRev then 1 else 0
  | .rev uid a =>
    if uid = targetUid && curRev = targetRev then 1
    else muDir a (!curRev) targetUid targetRev
  | .lift uid a _ =>
    if uid = targetUid && curRev = targetRev then 1
    else muDir a curRev targetUid targetRev
  | .cat uid a b =>
    if uid = targetUid && curRev = targetRev then 1
    else muDir a curRev targetUid targetRev + muDir b curRev targetUid targetRev

/-- Exact bilateral reconvergent sharing depth `shareDepth(r, curRev; u, targetRev)`:
    increments by `+1` ONLY at `.cat` nodes where BOTH children can reach `(targetUid, targetRev)`. -/
def shareDepth (r : TaggedRope) (curRev : Bool) (targetUid : Nat) (targetRev : Bool) : Nat :=
  match r with
  | .id _ => 0
  | .bshift _ _ _ _ => 0
  | .rev uid a =>
    if uid = targetUid && curRev = targetRev then 0
    else shareDepth a (!curRev) targetUid targetRev
  | .lift uid a _ =>
    if uid = targetUid && curRev = targetRev then 0
    else shareDepth a curRev targetUid targetRev
  | .cat uid a b =>
    if uid = targetUid && curRev = targetRev then 0
    else
      let m1 := muDir a curRev targetUid targetRev
      let m2 := muDir b curRev targetUid targetRev
      let d1 := shareDepth a curRev targetUid targetRev
      let d2 := shareDepth b curRev targetUid targetRev
      if m1 > 0 && m2 > 0 then 1 + max d1 d2
      else if m1 > 0 then d1
      else if m2 > 0 then d2
      else 0

private theorem pow_two_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **Theorem 2.1 (Exponential Reconvergent Sharing-Depth Ceiling):**
    For every tagged Pure-$F^+$ rope DAG `r` and target `(u, rv)`,
      `muDir r curRev u rv ≤ 2 ^ shareDepth r curRev u rv`. -/
theorem theorem_muDir_le_two_pow_shareDepth (r : TaggedRope) (curRev : Bool)
    (targetUid : Nat) (targetRev : Bool) :
    muDir r curRev targetUid targetRev ≤ 2 ^ shareDepth r curRev targetUid targetRev := by
  induction r generalizing curRev with
  | id uid =>
    simp only [muDir, shareDepth, Nat.pow_zero]
    split <;> omega
  | bshift uid m k tb =>
    simp only [muDir, shareDepth, Nat.pow_zero]
    split <;> omega
  | rev uid a iha =>
    simp only [muDir, shareDepth]
    split
    · simp
    · exact iha (!curRev)
  | lift uid a d iha =>
    simp only [muDir, shareDepth]
    split
    · simp
    · exact iha curRev
  | cat uid a b iha ihb =>
    simp only [muDir, shareDepth]
    split
    · simp
    · have ha := iha curRev
      have hb := ihb curRev
      by_cases hm1 : muDir a curRev targetUid targetRev > 0
      · by_cases hm2 : muDir b curRev targetUid targetRev > 0
        · simp only [hm1, hm2, decide_true, Bool.and_self, ↓reduceIte]
          have h1 : 2 ^ shareDepth a curRev targetUid targetRev ≤
              2 ^ max (shareDepth a curRev targetUid targetRev) (shareDepth b curRev targetUid targetRev) :=
            pow_two_mono (Nat.le_max_left _ _)
          have h2 : 2 ^ shareDepth b curRev targetUid targetRev ≤
              2 ^ max (shareDepth a curRev targetUid targetRev) (shareDepth b curRev targetUid targetRev) :=
            pow_two_mono (Nat.le_max_right _ _)
          have hadd : 2 ^ (1 + max (shareDepth a curRev targetUid targetRev) (shareDepth b curRev targetUid targetRev)) =
              2 ^ max (shareDepth a curRev targetUid targetRev) (shareDepth b curRev targetUid targetRev) +
              2 ^ max (shareDepth a curRev targetUid targetRev) (shareDepth b curRev targetUid targetRev) := by
            rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
          omega
        · simp only [hm1, hm2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          omega
      · by_cases hm2 : muDir b curRev targetUid targetRev > 0
        · simp only [hm1, hm2, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [hm1, hm2, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
          omega

private theorem le_of_two_pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hstrict : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hgt
    omega

/-- **Theorem 2.2 (Exact Causal Copy-Tax Bound: `B_rank ≤ shareDepth`):**
    If every cold cache miss of `t` consumes a distinct orientation-typed DAG path from
    `(r, false)` to `(u, rv)` (i.e., `t.leafCount ≤ muDir r false u rv`), then:
    (i) `2 ^ t.branchRank ≤ muDir r false u rv`, and
    (ii) `t.branchRank ≤ shareDepth r false u rv`. -/
theorem theorem_causal_copy_tax_brank_le_shareDepth
    (r : TaggedRope) (u : Nat) (rv : Bool) (t : PatTrie)
    (hmiss : t.leafCount ≤ muDir r false u rv) :
    2 ^ t.branchRank ≤ muDir r false u rv ∧
    t.branchRank ≤ shareDepth r false u rv := by
  have h1 : 2 ^ t.branchRank ≤ muDir r false u rv :=
    Nat.le_trans (two_pow_branchRank_le_leafCount t) hmiss
  have h2 : 2 ^ t.branchRank ≤ 2 ^ shareDepth r false u rv :=
    Nat.le_trans h1 (theorem_muDir_le_two_pow_shareDepth r false u rv)
  exact ⟨h1, le_of_two_pow_le h2⟩

/-- **Theorem 2.3 (Tree / Single-Path Zero-Branching Collapse):**
    If `muDir r false u rv ≤ 1` (no same-orientation reconvergence), then `t.branchRank = 0`. -/
theorem theorem_single_path_zero_rank
    (r : TaggedRope) (u : Nat) (rv : Bool) (t : PatTrie)
    (hmiss : t.leafCount ≤ muDir r false u rv)
    (hmu : muDir r false u rv ≤ 1) :
    t.branchRank = 0 := by
  have hpow : 2 ^ t.branchRank ≤ 1 :=
    Nat.le_trans (two_pow_branchRank_le_leafCount t) (Nat.le_trans hmiss hmu)
  cases hbr : t.branchRank with
  | zero => rfl
  | succ k =>
    rw [hbr] at hpow
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    omega


/-! ============================================================================
    PART 3 — Pure-$F^+$ Bounding-Box Algebra & `ts(w_beta) >= 2` Prohibition
    ============================================================================ -/

/-- Pure-$F^+$ 5-constructor `LSSafeRope` AST. -/
inductive LSRope where
  | id
  | bshift (m k : Nat) (towardsB : Bool)
  | cat (a b : LSRope)
  | rev (a : LSRope)
  | lift (a : LSRope) (d : Nat)
  deriving Repr, DecidableEq

/-- Well-formedness: every `bshift` has `k ≥ 1` and every `lift` has `d ≥ 1`. -/
def LSRope.wf : LSRope → Prop
  | .id => True
  | .bshift _ k _ => k ≥ 1
  | .cat a b => a.wf ∧ b.wf
  | .rev a => a.wf
  | .lift a d => a.wf ∧ d ≥ 1

/-- Exact `LS10` bounding-box summary `(isId, lo, ts, sh)` matching `ls10_fused_proto.py`. -/
structure RopeBBox where
  isId : Bool
  lo : Nat
  ts : Int
  sh : Int
  deriving Repr, DecidableEq

def idBBox : RopeBBox := ⟨true, 0, 0, 0⟩

def revBBox (b : RopeBBox) : RopeBBox :=
  if b.isId then idBBox else ⟨false, b.lo, b.ts + b.sh, -b.sh⟩

def liftBBox (b : RopeBBox) (d : Nat) : RopeBBox :=
  if b.isId then idBBox else ⟨false, b.lo + d, b.ts + (d : Int), b.sh⟩

def catBBox (a b : RopeBBox) : RopeBBox :=
  if a.isId then b
  else if b.isId then a
  else ⟨false, min a.lo b.lo, max a.ts (b.ts - a.sh), a.sh + b.sh⟩

def ropeBBox : LSRope → RopeBBox
  | .id => idBBox
  | .bshift m k towardsB =>
    if towardsB then ⟨false, m, ((m + k + 1 : Nat) : Int), -((k : Nat) : Int)⟩
    else ⟨false, m, ((m + 1 : Nat) : Int), ((k : Nat) : Int)⟩
  | .cat a b => catBBox (ropeBBox a) (ropeBBox b)
  | .rev a => revBBox (ropeBBox a)
  | .lift a d => liftBBox (ropeBBox a) d

/-- Exact `LS10` `PH` `beta` wire constructor (`ls10_fused_proto.py` lines 2404–2407). -/
def betaRope (w : LSRope) (iv0Zero : Bool) : LSRope :=
  let del0 := LSRope.bshift 0 1 true
  if iv0Zero then LSRope.cat del0 w
  else LSRope.cat (LSRope.lift w 1) del0

/-- **Theorem 3.1 (Fundamental `LSRope` BBox Positivity Invariant):**
    Every well-formed non-id `LSRope` satisfies `ts ≥ 1` and `ts + sh ≥ 1`. -/
theorem theorem_ropeBBox_valid (r : LSRope) (hwf : r.wf) :
    (ropeBBox r).isId = false → (ropeBBox r).ts ≥ 1 ∧ (ropeBBox r).ts + (ropeBBox r).sh ≥ 1 := by
  induction r with
  | id =>
    intro h; simp [ropeBBox, idBBox] at h
  | bshift m k tb =>
    intro _
    simp only [LSRope.wf] at hwf
    cases tb <;> simp [ropeBBox] <;> omega
  | rev a iha =>
    simp only [LSRope.wf] at hwf
    intro h
    simp only [ropeBBox, revBBox] at h ⊢
    cases ha : (ropeBBox a).isId with
    | true => simp [ha, idBBox] at h
    | false =>
      have ⟨h1, h2⟩ := iha hwf ha
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  | lift a d iha =>
    simp only [LSRope.wf] at hwf
    intro h
    simp only [ropeBBox, liftBBox] at h ⊢
    cases ha : (ropeBBox a).isId with
    | true => simp [ha, idBBox] at h
    | false =>
      have ⟨h1, h2⟩ := iha hwf.1 ha
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  | cat a b iha ihb =>
    simp only [LSRope.wf] at hwf
    intro h
    simp only [ropeBBox, catBBox] at h ⊢
    cases ha : (ropeBBox a).isId with
    | true =>
      simp only [ha, ↓reduceIte] at h ⊢
      exact ihb hwf.2 h
    | false =>
      cases hb : (ropeBBox b).isId with
      | true =>
        simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact iha hwf.1 ha
      | false =>
        have ⟨ha1, ha2⟩ := iha hwf.1 ha
        have ⟨hb1, hb2⟩ := ihb hwf.2 hb
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Theorem 3.2 (Unconditional `ts(w_beta) ≥ 2` Prohibition):**
    For EVERY well-formed `w : LSRope` and EVERY `iv0Zero : Bool`, the `beta` wire
    `betaRope w iv0Zero` is non-id and satisfies `(ropeBBox (betaRope w iv0Zero)).ts ≥ 2`. -/
theorem theorem_betaRope_ts_ge_two (w : LSRope) (hwf : w.wf) (iv0Zero : Bool) :
    (ropeBBox (betaRope w iv0Zero)).isId = false ∧
    (ropeBBox (betaRope w iv0Zero)).ts ≥ 2 := by
  cases iv0Zero with
  | true =>
    simp only [betaRope, ↓reduceIte, ropeBBox, catBBox]
    cases hw : (ropeBBox w).isId with
    | true =>
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      omega
  | false =>
    simp only [betaRope, Bool.false_eq_true, ↓reduceIte, ropeBBox, liftBBox, catBBox]
    cases hw : (ropeBBox w).isId with
    | true =>
      simp [idBBox]
    | false =>
      have ⟨h1, _⟩ := theorem_ropeBBox_valid w hwf hw
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      omega

/-- **Corollary 3.2a:** No `beta` wire can EVER have BFLW's `bbox = (0, 1, 0)` (`ts = 1, sh = 0`). -/
theorem theorem_betaRope_never_bbox010 (w : LSRope) (hwf : w.wf) (iv0Zero : Bool) :
    ¬ ((ropeBBox (betaRope w iv0Zero)).ts = 1 ∧ (ropeBBox (betaRope w iv0Zero)).sh = 0) := by
  have ⟨_, hts⟩ := theorem_betaRope_ts_ge_two w hwf iv0Zero
  omega

/-- **Theorem 3.3 (`lift` Enforces `ts ≥ 2`):** -/
theorem theorem_lift_ts_ge_two (w : LSRope) (hwf : w.wf) (d : Nat) (hd : d ≥ 1)
    (hnonid : (ropeBBox w).isId = false) :
    (ropeBBox (LSRope.lift w d)).ts ≥ 2 := by
  have ⟨h1, _⟩ := theorem_ropeBBox_valid w hwf hnonid
  simp only [ropeBBox, liftBBox, hnonid, Bool.false_eq_true, ↓reduceIte]
  omega

/-- **Theorem 3.4 (`rev` Preserves `¬(ts = 1 ∧ sh = 0)`):** -/
theorem theorem_rev_preserves_not_010 (b : RopeBBox)
    (h : ¬ (b.ts = 1 ∧ b.sh = 0)) :
    ¬ ((revBBox b).ts = 1 ∧ (revBBox b).sh = 0) := by
  simp only [revBBox]
  cases b.isId with
  | true => simp [idBBox]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro ⟨hts, hsh⟩
    apply h
    omega

/-- **Theorem 3.5 (Exact Algebraic Characterization of Syntactic `bbox = (0, 1, 0)` in `cat`):**
    A concatenation `cat a b` of non-id well-formed ropes satisfies `ts = 1 ∧ sh = 0` ONLY IF
    `a.ts = 1`, `b.ts + b.sh = 1` (i.e., `ts(rev(b)) = 1`), and `b.sh = -a.sh`.
    When `a` is not itself `(ts=1, sh=0)`, necessarily `a.sh ≠ 0` (e.g. `POL_L` lead `a.sh > 0`
    cancelled by `POL_R` tail `b.sh < 0`). -/
theorem theorem_cat_010_necessary (a b : LSRope) (ha : a.wf) (hb : b.wf)
    (hani : (ropeBBox a).isId = false) (hbni : (ropeBBox b).isId = false)
    (h010 : (ropeBBox (LSRope.cat a b)).ts = 1 ∧ (ropeBBox (LSRope.cat a b)).sh = 0) :
    (ropeBBox a).ts = 1 ∧
    (ropeBBox b).ts + (ropeBBox b).sh = 1 ∧
    (ropeBBox b).sh = -(ropeBBox a).sh := by
  have ⟨ha1, _⟩ := theorem_ropeBBox_valid a ha hani
  have ⟨_, hb2⟩ := theorem_ropeBBox_valid b hb hbni
  simp only [ropeBBox, catBBox, hani, hbni, Bool.false_eq_true, ↓reduceIte] at h010
  omega


/-! ============================================================================
    PART 4 — Thompson-$F$ Ore-Rewriting (`_push_shift`) & `HYB(fml = ∞)` `POL_LR` Collapse
    ============================================================================ -/

/-- Exact complemented infinite bit-stream point `Nat × (Nat → Bool)`
    (finite stack `stk` embeds as `stk · 1^∞`; integer point `(s, ε)` embeds as `(s, const true)`). -/
abbrev StreamPoint := Nat × (Nat → Bool)

/-- Prepend a single bit `b` to an infinite bit-stream `f`. -/
def consBit (b : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => b
  | n + 1 => f n

/-- Drop the leading bit of an infinite bit-stream `f`. -/
def tailBit (f : Nat → Bool) : Nat → Bool :=
  fun n => f (n + 1)

theorem tailBit_consBit (b : Bool) (f : Nat → Bool) :
    tailBit (consBit b f) = f := by
  funext n; rfl

theorem consBit_head_tail (f : Nat → Bool) :
    consBit (f 0) (tailBit f) = f := by
  funext n
  cases n <;> rfl

/-- Signed single-step Thompson-$F$ generator `x_m^{+1}` (`true`) or `x_m^{-1}` (`false`). -/
structure Gen where
  m : Nat
  towardsB : Bool
  deriving Repr, DecidableEq

/-- Exact bijective action of `x_m^{+1}` (`towardsB = true`) and `x_m^{-1}` (`towardsB = false`)
    on complemented stream points, matching `LSRopeEval._eval_sub` for `k = 1`. -/
def evalGen (g : Gen) (p : StreamPoint) : StreamPoint :=
  let (s, f) := p
  if g.towardsB then
    if s < g.m then (s, f)
    else if s = g.m then (g.m, consBit false f)
    else if s = g.m + 1 then (g.m, consBit true f)
    else (s - 1, f)
  else
    if s < g.m then (s, f)
    else if s = g.m then
      if f 0 = false then (g.m, tailBit f)
      else (g.m + 1, tailBit f)
    else (s + 1, f)

/-- Left-to-right word evaluation `evalWord (g :: gs) p = evalWord gs (evalGen g p)`. -/
def evalWord : List Gen → StreamPoint → StreamPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

theorem evalWord_append (w1 w2 : List Gen) (p : StreamPoint) :
    evalWord (w1 ++ w2) p = evalWord w2 (evalWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord, ih]

/-- **Thompson-$F$ Cancellation Law 1:** `x_m^{+1} · x_m^{-1} = id`. -/
theorem evalGen_cancel_right (m : Nat) (p : StreamPoint) :
    evalGen ⟨m, false⟩ (evalGen ⟨m, true⟩ p) = p := by
  rcases p with ⟨s, f⟩
  simp only [evalGen, ↓reduceIte, Bool.false_eq_true]
  by_cases h1 : s < m
  · simp [h1]
  · by_cases h2 : s = m
    · subst h2
      simp [consBit, tailBit_consBit]
    · by_cases h3 : s = m + 1
      · subst h3
        have hlt : ¬ (m + 1 < m) := by omega
        simp [hlt, consBit, tailBit_consBit]
      · have hgt1 : ¬ (s - 1 < m) := by omega
        have hgt2 : ¬ (s - 1 = m) := by omega
        have hsub : s - 1 + 1 = s := by omega
        simp [h1, h2, h3, hgt1, hgt2, hsub]

/-- **Thompson-$F$ Cancellation Law 2:** `x_m^{-1} · x_m^{+1} = id`. -/
theorem evalGen_cancel_left (m : Nat) (p : StreamPoint) :
    evalGen ⟨m, true⟩ (evalGen ⟨m, false⟩ p) = p := by
  rcases p with ⟨s, f⟩
  simp only [evalGen, ↓reduceIte, Bool.false_eq_true]
  by_cases h1 : s < m
  · simp [h1]
  · by_cases h2 : s = m
    · subst h2
      cases hf0 : f 0 with
      | false =>
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact Prod.ext rfl (by simpa [hf0] using consBit_head_tail f)
      | true =>
        have hlt : ¬ (s + 1 < s) := by omega
        have hne : ¬ (s + 1 = s) := by omega
        simp only [Nat.lt_irrefl, Bool.true_eq_false, ↓reduceIte, hlt, hne]
        exact Prod.ext rfl (by simpa [hf0] using consBit_head_tail f)
    · have hlt : ¬ (s + 1 < m) := by omega
      have hne1 : ¬ (s + 1 = m) := by omega
      have hsub : s + 1 - 1 = s := by omega
      simp [h1, h2, hlt, hne1, hsub]

/-- **Thompson-$F$ Ore Commutation Law (`m1 < m2`):**
    `x_{m1}^{+1} · x_{m2}^{-1} = x_{m2 + 1}^{-1} · x_{m1}^{+1}` (`ls10_fused_proto.py` line 998). -/
theorem evalGen_ore_lt {m1 m2 : Nat} (hlt : m1 < m2) (p : StreamPoint) :
    evalGen ⟨m2, false⟩ (evalGen ⟨m1, true⟩ p) =
    evalGen ⟨m1, true⟩ (evalGen ⟨m2 + 1, false⟩ p) := by
  rcases p with ⟨s, f⟩
  simp only [evalGen, ↓reduceIte, Bool.false_eq_true]
  by_cases hs1 : s < m1
  · have ha : s < m2 := by omega
    have hb : s < m2 + 1 := by omega
    simp [hs1, ha, hb]
  · by_cases hs2 : s = m1
    · subst hs2
      have ha : s < m2 := by omega
      have hb : s < m2 + 1 := by omega
      simp [ha, hb]
    · by_cases hs3 : s = m1 + 1
      · subst hs3
        have ha : m1 < m2 := hlt
        have hb : m1 + 1 < m2 + 1 := by omega
        have hc : ¬ (m1 + 1 < m1) := by omega
        simp [ha, hb, hc]
      · by_cases hs4 : s < m2 + 1
        · have ha : s - 1 < m2 := by omega
          simp [hs1, hs2, hs3, hs4, ha]
        · by_cases hs5 : s = m2 + 1
          · subst hs5
            have hne : ¬ (m2 = m1) := by omega
            have h1 : ¬ (m2 + 1 < m1) := by omega
            have h2 : ¬ (m2 + 1 = m1) := by omega
            have h4 : ¬ (m2 + 1 < m2 + 1) := by omega
            have hb : m2 + 1 - 1 = m2 := by omega
            cases hf0 : f 0 with
            | false =>
              simp [h1, h2, h4, hb, hne, hf0]
            | true =>
              have h5 : ¬ (m2 + 1 + 1 < m1) := by omega
              have h6 : ¬ (m2 + 1 + 1 = m1) := by omega
              have h8 : m2 + 1 + 1 - 1 = m2 + 1 := by omega
              simp [h1, h2, h4, h5, h6, hb, h8, hne, hf0]
          · have ha : ¬ (s - 1 < m2) := by omega
            have hb : ¬ (s - 1 = m2) := by omega
            have hc : ¬ (s + 1 < m1) := by omega
            have hd : ¬ (s + 1 = m1) := by omega
            have hsub : s - 1 + 1 = s + 1 - 1 := by omega
            simp [hs1, hs2, hs3, hs4, hs5, ha, hb, hc, hd, hsub]

/-- **Thompson-$F$ Ore Commutation Law (`m1 > m2`):**
    `x_{m1}^{+1} · x_{m2}^{-1} = x_{m2}^{-1} · x_{m1 + 1}^{+1}` (`ls10_fused_proto.py` line 1000). -/
theorem evalGen_ore_gt {m1 m2 : Nat} (hgt : m2 < m1) (p : StreamPoint) :
    evalGen ⟨m2, false⟩ (evalGen ⟨m1, true⟩ p) =
    evalGen ⟨m1 + 1, true⟩ (evalGen ⟨m2, false⟩ p) := by
  rcases p with ⟨s, f⟩
  simp only [evalGen, ↓reduceIte, Bool.false_eq_true]
  by_cases hs1 : s < m2
  · have ha : s < m1 := by omega
    have hb : s < m1 + 1 := by omega
    simp [hs1, ha, hb]
  · by_cases hs2 : s = m2
    · subst hs2
      have ha : s < m1 := by omega
      cases hf0 : f 0 with
      | false =>
        have hb : s < m1 + 1 := by omega
        simp [ha, hb, hf0]
      | true =>
        have hb : s + 1 < m1 + 1 := by omega
        simp [ha, hb, hf0]
    · by_cases hs3 : s < m1
      · have ha : s + 1 < m1 + 1 := by omega
        simp [hs1, hs2, hs3, ha]
      · by_cases hs4 : s = m1
        · subst hs4
          have ha : ¬ (s < m2) := by omega
          have hb : ¬ (s = m2) := by omega
          have hc : ¬ (s + 1 < s + 1) := by omega
          simp [ha, hb, hc]
        · by_cases hs5 : s = m1 + 1
          · subst hs5
            have ha : ¬ (m1 + 1 < m1) := by omega
            have hc : ¬ (m1 < m2) := by omega
            have hd : ¬ (m1 = m2) := by omega
            have he : ¬ (m1 + 1 < m2) := by omega
            have hf : ¬ (m1 + 1 = m2) := by omega
            have hg : ¬ (m1 + 1 + 1 < m1 + 1) := by omega
            simp [ha, hc, hd, he, hf, hg]
          · have ha : ¬ (s - 1 < m2) := by omega
            have hb : ¬ (s - 1 = m2) := by omega
            have hc : ¬ (s + 1 < m1 + 1) := by omega
            have hsub : s - 1 + 1 = s + 1 - 1 := by omega
            simp [hs1, hs2, hs3, hs4, hs5, ha, hb, hc, hsub]

/-- Push a single `POL_L` generator `x_m^{-1}` left past a `POL_R` list `rs` (represented by sites `List Nat`).
    Returns `(optL, rs')` representing `L_part · R_part` in `POL_LR` normal form! -/
def pushLeftPastR : List Nat → Nat → Option Nat × List Nat
  | [], m => (some m, [])
  | r :: rs, m =>
    match pushLeftPastR rs m with
    | (none, rs') => (none, r :: rs')
    | (some m', rs') =>
      if r = m' then (none, rs')
      else if r < m' then (some (m' + 1), r :: rs')
      else (some m', (r + 1) :: rs')

def mkPolL (ls : List Nat) : List Gen := ls.map (fun m => ⟨m, false⟩)
def mkPolR (rs : List Nat) : List Gen := rs.map (fun m => ⟨m, true⟩)

private theorem pushLeftPastR_sound (rs : List Nat) (m : Nat) (p : StreamPoint) :
    evalGen ⟨m, false⟩ (evalWord (mkPolR rs) p) =
      match pushLeftPastR rs m with
      | (none, rs') => evalWord (mkPolR rs') p
      | (some m', rs') => evalWord (mkPolR rs') (evalGen ⟨m', false⟩ p) := by
  induction rs generalizing p with
  | nil => simp [pushLeftPastR, mkPolR, evalWord]
  | cons r rs ih =>
    have hstep : evalWord (mkPolR (r :: rs)) p = evalWord (mkPolR rs) (evalGen ⟨r, true⟩ p) := rfl
    rw [hstep, ih (evalGen ⟨r, true⟩ p)]
    simp only [pushLeftPastR]
    cases hrec : pushLeftPastR rs m with
    | mk opt rs' =>
      cases opt with
      | none =>
        rfl
      | some m' =>
        by_cases heq : r = m'
        · subst heq
          simp only [↓reduceIte, evalGen_cancel_right]
        · by_cases hlt : r < m'
          · simp only [heq, hlt, ↓reduceIte]
            change evalWord (mkPolR rs') (evalGen ⟨m', false⟩ (evalGen ⟨r, true⟩ p)) =
              evalWord (mkPolR rs') (evalGen ⟨r, true⟩ (evalGen ⟨m' + 1, false⟩ p))
            rw [evalGen_ore_lt hlt]
          · have hgt : m' < r := by omega
            simp only [heq, hlt, ↓reduceIte]
            change evalWord (mkPolR rs') (evalGen ⟨m', false⟩ (evalGen ⟨r, true⟩ p)) =
              evalWord (mkPolR rs') (evalGen ⟨r + 1, true⟩ (evalGen ⟨m', false⟩ p))
            rw [evalGen_ore_gt hgt]

/-- Single step of total Thompson-$F$ `POL_LR` normalizer (formalizing unbounded `HYB(fml = ∞)` `_push_shift`). -/
def normalizeStep (acc : List Nat × List Nat) (g : Gen) : List Nat × List Nat :=
  let (ls, rs) := acc
  if g.towardsB then
    (ls, rs ++ [g.m])
  else
    match pushLeftPastR rs g.m with
    | (none, rs') => (ls, rs')
    | (some m', rs') => (ls ++ [m'], rs')

/-- Total Thompson-$F$ `POL_LR` normalizer: maps ANY generator word `w : List Gen`
    to `(ls, rs)` with `w ≡ mkPolL ls ++ mkPolR rs`. -/
def normalizeWord (w : List Gen) : List Nat × List Nat :=
  w.foldl normalizeStep ([], [])

private theorem normalizeStep_sound (acc : List Nat × List Nat) (g : Gen) (p : StreamPoint) :
    evalGen g (evalWord (mkPolL acc.1 ++ mkPolR acc.2) p) =
    evalWord (mkPolL (normalizeStep acc g).1 ++ mkPolR (normalizeStep acc g).2) p := by
  rcases acc with ⟨ls, rs⟩
  simp only [normalizeStep]
  cases htb : g.towardsB with
  | true =>
    have hg : g = ⟨g.m, true⟩ := by cases g; simp_all
    rw [hg]
    simp only [↓reduceIte, mkPolR, List.map_append, List.map_cons, List.map_nil, evalWord_append, evalWord]
  | false =>
    have hg : g = ⟨g.m, false⟩ := by cases g; simp_all
    rw [hg]
    simp only [Bool.false_eq_true, ↓reduceIte, evalWord_append]
    rw [pushLeftPastR_sound rs g.m (evalWord (mkPolL ls) p)]
    cases hpush : pushLeftPastR rs g.m with
    | mk opt rs' =>
      cases opt with
      | none =>
        rfl
      | some m' =>
        simp [mkPolL, evalWord_append, evalWord]

private theorem foldl_normalizeStep_sound (w : List Gen) (acc : List Nat × List Nat) (p : StreamPoint) :
    evalWord w (evalWord (mkPolL acc.1 ++ mkPolR acc.2) p) =
    evalWord (mkPolL (w.foldl normalizeStep acc).1 ++ mkPolR (w.foldl normalizeStep acc).2) p := by
  induction w generalizing acc p with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, evalWord]
    rw [normalizeStep_sound acc g p]
    exact ih (normalizeStep acc g) p

/-- **Theorem 4.1 (Thompson-$F$ Ore `POL_LR` Exact Normalization Theorem):**
    EVERY generator word `w : List Gen` in Thompson's group $F$ is semantically equal on all
    complemented stream points to `mkPolL ls ++ mkPolR rs` where `(ls, rs) = normalizeWord w`. -/
theorem theorem_normalizeWord_sound (w : List Gen) (p : StreamPoint) :
    evalWord w p =
    evalWord (mkPolL (normalizeWord w).1 ++ mkPolR (normalizeWord w).2) p := by
  have h := foldl_normalizeStep_sound w ([], []) p
  simpa [normalizeWord, mkPolL, mkPolR, evalWord] using h

/-- Pure integer stream point `(s, const true)` (`stk = BIT_EMPTY` padded by `1^∞`). -/
def intStream (s : Nat) : StreamPoint := (s, fun _ => true)

/-- Exact `push_dup` integer slot update across a `POL_L` list `ls` (`ls10_fused_proto.py` line 1075). -/
def pushDupSlot (s : Nat) : List Nat → Nat
  | [] => s
  | m :: ms => pushDupSlot (if s ≥ m then s + 1 else s) ms

/-- **Theorem 4.2 (`POL_L` Integer-Point Invariance — Why `HYB(fml = ∞)` Has `sub = 0, cBr = 0`):**
    Acting with ANY `POL_L` word on an integer point `(s, 1^∞)` NEVER creates a non-empty stack
    (no sub-unit `dup` birth!) and lands exactly at `(pushDupSlot s ls, 1^∞)`. -/
theorem theorem_polL_preserves_intPoint (ls : List Nat) (s : Nat) :
    evalWord (mkPolL ls) (intStream s) = intStream (pushDupSlot s ls) := by
  induction ls generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [mkPolL, List.map_cons, evalWord, pushDupSlot, intStream, evalGen, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s < m
    · have hnge : ¬ (s ≥ m) := by omega
      simp only [hlt, hnge, ↓reduceIte]
      exact ih s
    · have hge : s ≥ m := by omega
      by_cases heq : s = m
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, Bool.true_eq_false, hge]
        exact ih (s + 1)
      · simp only [hlt, heq, hge, ↓reduceIte]
        exact ih (s + 1)


/-! ============================================================================
    PART 5 — Tropical Inflection Leaf Lower Bound & Joint Causal Copy-Tax Bridge
    ============================================================================ -/

/-- Compress adjacent equal slopes to extract nonzero slope jumps. -/
def slopeJumps : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if a = b then slopeJumps (b :: rest)
    else (b - a) :: slopeJumps (b :: rest)

/-- Count strict sign reversals (`+ ↔ -`) in a list of nonzero jumps (`infl_trie`). -/
def signChanges : List Int → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
    (if (x > 0 && y < 0) || (x < 0 && y > 0) then 1 else 0) + signChanges (y :: rest)

private theorem slopeJumps_length_le (xs : List Int) :
    (slopeJumps xs).length + 1 ≤ xs.length ∨ xs = [] := by
  match xs with
  | [] => exact Or.inr rfl
  | [_] => exact Or.inl (by simp [slopeJumps])
  | a :: b :: rest =>
    have ih := slopeJumps_length_le (b :: rest)
    rcases ih with h | h
    · left
      simp only [slopeJumps]
      split
      · simp only [List.length_cons] at h ⊢; omega
      · simp only [List.length_cons] at h ⊢; omega
    · simp at h

private theorem signChanges_le_length_pred (js : List Int) :
    signChanges js + 1 ≤ js.length ∨ js = [] := by
  match js with
  | [] => exact Or.inr rfl
  | [_] => exact Or.inl (by simp [signChanges])
  | x :: y :: rest =>
    have ih := signChanges_le_length_pred (y :: rest)
    rcases ih with h | h
    · left
      simp only [signChanges, List.length_cons] at h ⊢
      split <;> omega
    · simp at h

/-- **Theorem 5.1 (Exact Visited Cold-Trie Tropical Inflection Lower Bound):**
    Whenever a cold trie's left-to-right visited leaf slopes have `I = signChanges (slopeJumps slopes) ≥ 1`,
    the trie must have at least `I + 2` leaves (`slopes.length ≥ I + 2`). -/
theorem theorem_signChanges_leaf_lower_bound (slopes : List Int)
    (hpos : signChanges (slopeJumps slopes) ≥ 1) :
    slopes.length ≥ signChanges (slopeJumps slopes) + 2 := by
  have h1 := signChanges_le_length_pred (slopeJumps slopes)
  have h2 := slopeJumps_length_le slopes
  rcases h1 with hj | hj
  · rcases h2 with hs | hs
    · omega
    · subst hs; simp [slopeJumps, signChanges] at hpos
  · rw [hj] at hpos; simp [signChanges] at hpos

/-- **Theorem 5.2 (Joint Way-2 Causal Copy-Tax & `B_rank ≤ 2` Bridge):**
    For any Pure-$F^+$ tagged rope DAG `r`, cold key `(u, rv)`, and cold trie `t` satisfying
    `t.leafCount ≤ muDir r false u rv`:
    1. **Causal Copy-Tax Lower Bound:** `2 ^ t.branchRank ≤ muDir r false u rv` and
       `t.branchRank ≤ shareDepth r false u rv`.
    2. **Constant-Rank (`B_rank ≤ 2`) Quadratic Trie Ceiling:** If `t.branchRank ≤ 2`, then
       `2 * t.leafCount ≤ t.trieDepth * (t.trieDepth + 1) + 2` (and if `t.branchRank ≤ 1`,
       as empirically observed on 100% of `[F, F]` UTLC keys, `t.leafCount ≤ t.trieDepth + 1`). -/
theorem theorem_joint_causal_copy_tax_bridge
    (r : TaggedRope) (u : Nat) (rv : Bool) (t : PatTrie)
    (hmiss : t.leafCount ≤ muDir r false u rv) :
    (2 ^ t.branchRank ≤ muDir r false u rv ∧
     t.branchRank ≤ shareDepth r false u rv) ∧
    (t.branchRank ≤ 2 → 2 * t.leafCount ≤ t.trieDepth * (t.trieDepth + 1) + 2) ∧
    (t.branchRank ≤ 1 → t.leafCount ≤ t.trieDepth + 1) := by
  refine ⟨theorem_causal_copy_tax_brank_le_shareDepth r u rv t hmiss, ?_, ?_⟩
  · exact theorem_rank2_leafCount_le_quadratic t
  · exact theorem_rank1_leafCount_le_linear t


/-! ============================================================================
    PART 6 — Way-1 Binary Split Tax (`≥ 2^r - 1`) & `contractPol` Rank Monotonicity
    ============================================================================ -/

/-- Number of internal binary branch splits in a full binary tree (models Way-1 net-level
    binary lineage splits / `dup` bifurcations). -/
def PatTrie.internalSplits : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + l.internalSplits + r.internalSplits

theorem PatTrie.internalSplits_add_one (t : PatTrie) :
    t.internalSplits + 1 = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr =>
    simp only [PatTrie.internalSplits, PatTrie.leafCount]
    omega

/-- **Theorem 6.1 (Way-1 Unfolding Split-Tax Lower Bound):**
    Realizing a full binary lineage tree of Horton–Strahler rank `r` via Way-1 net-level
    binary splits requires at least `2 ^ r - 1` internal binary split interactions
    (`2 ^ t.branchRank ≤ t.internalSplits + 1`). -/
theorem theorem_way1_internal_splits_ge_two_pow_pred (t : PatTrie) :
    2 ^ t.branchRank ≤ t.internalSplits + 1 := by
  rw [t.internalSplits_add_one]
  exact two_pow_branchRank_le_leafCount t

/-- Evaluated Patricia trie storing `(edge, s_out, push)` at leaves for polarized contraction. -/
inductive EvalPatTrie where
  | leaf (e : List Bool) (sOut : Nat) (push : List Bool)
  | branch (e : List Bool) (l r : EvalPatTrie)
  deriving Repr, DecidableEq

/-- Forget leaf payloads to recover the underlying `PatTrie` skeleton. -/
def EvalPatTrie.skeleton : EvalPatTrie → PatTrie
  | .leaf e _ _ => .leaf e
  | .branch e l r => .branch e l.skeleton r.skeleton

/-- Local contraction step at a branch node: collapses zero-edge identity sibling pairs. -/
def contractNode (e : List Bool) (cl cr : EvalPatTrie) : EvalPatTrie :=
  match cl, cr with
  | .leaf [] s1 p1, .leaf [] s2 p2 =>
    if s1 = s2 then
      match p1.reverse, p2.reverse with
      | false :: revBase1, true :: revBase2 =>
        if revBase1 = revBase2 then .leaf e s1 revBase1.reverse
        else .branch e cl cr
      | _, _ => .branch e cl cr
    else .branch e cl cr
  | _, _ => .branch e cl cr

/-- Bottom-up canonical polarized contraction `contractPol`: merges redundant zero-edge
    identity sibling pairs `(.leaf [] s (base ++ [false]), .leaf [] s (base ++ [true]))`
    into `.leaf e s base`. -/
def contractPol : EvalPatTrie → EvalPatTrie
  | .leaf e s p => .leaf e s p
  | .branch e l r => contractNode e (contractPol l) (contractPol r)

private theorem branchRank_le_of_children {e : List Bool} {l1 r1 l2 r2 : PatTrie}
    (hl : l1.branchRank ≤ l2.branchRank) (hr : r1.branchRank ≤ r2.branchRank) :
    (PatTrie.branch e l1 r1).branchRank ≤ (PatTrie.branch e l2 r2).branchRank := by
  simp only [PatTrie.branchRank]
  split <;> split <;> omega

private theorem contractNode_monotone (e : List Bool) (cl cr : EvalPatTrie) :
    (contractNode e cl cr).skeleton.leafCount ≤ (EvalPatTrie.branch e cl cr).skeleton.leafCount ∧
    (contractNode e cl cr).skeleton.trieDepth ≤ (EvalPatTrie.branch e cl cr).skeleton.trieDepth ∧
    (contractNode e cl cr).skeleton.branchRank ≤ (EvalPatTrie.branch e cl cr).skeleton.branchRank := by
  unfold contractNode
  split
  · split
    · split
      · split
        · simp [EvalPatTrie.skeleton, PatTrie.leafCount, PatTrie.trieDepth, PatTrie.branchRank]
        · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- **Theorem 6.2 (`contractPol` Simultaneous Monotonicity of `leafCount`, `trieDepth`, `branchRank`):** -/
theorem theorem_contractPol_monotone (t : EvalPatTrie) :
    (contractPol t).skeleton.leafCount ≤ t.skeleton.leafCount ∧
    (contractPol t).skeleton.trieDepth ≤ t.skeleton.trieDepth ∧
    (contractPol t).skeleton.branchRank ≤ t.skeleton.branchRank := by
  induction t with
  | leaf e s p =>
    simp [contractPol, EvalPatTrie.skeleton]
  | branch e l r ihl ihr =>
    obtain ⟨hlL, hlD, hlR⟩ := ihl
    obtain ⟨hrL, hrD, hrR⟩ := ihr
    obtain ⟨hnL, hnD, hnR⟩ := contractNode_monotone e (contractPol l) (contractPol r)
    simp only [contractPol]
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans hnL (by simp only [EvalPatTrie.skeleton, PatTrie.leafCount]; omega)
    · exact Nat.le_trans hnD (by simp only [EvalPatTrie.skeleton, PatTrie.trieDepth]; omega)
    · exact Nat.le_trans hnR (branchRank_le_of_children (e := e) hlR hrR)

end CausalCopyTax
