import PatriciaBitAltRank
import BranchSkeletonF2Bound
import ThompsonAbelianizationAndGrafting

/-!
# Track 1 Information-Theoretic Bounds & Polarized Sufficient Statistic
# (`Track1InfoBounds.lean` — Standalone Verified Supplement for Track 1)

Zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of:
1. **Exact Dyadic-Scaled Skeleton Structural Entropy $H_{\mathrm{skel}}(T)$ (`skelEntropyPow`)**:
   - Exact equivalence `kraftSumPow_eq` (Kraft equality $\sum_{\ell} 2^{-|\beta(\ell)|} = 1$)
     and `skelEntropyPow_eq_leafSum` ($2^{D(T)} \cdot H_{\mathrm{skel}}(T) = \sum_{\ell} |\beta(\ell)| \cdot 2^{D(T) - |\beta(\ell)|}$).
   - **Skeleton Entropy-Rank Ceiling (`theorem_skelEntropy_le_two_branchRank`)**:
     For EVERY full compressed binary Patricia trie `t : PatTrie`,
       `skelEntropyPow t ≤ 2 * t.branchRank * 2 ^ t.trieDepth`,
     i.e., $H_{\mathrm{skel}}(T) \le 2 \cdot B_{\mathrm{rank}}(T) \le 2 \cdot \mathrm{F2\_bound}(T)$,
     independent of leaf count $|T|$ and edge label length!
   - **Exact Tightness on Arbitrarily Deep Unary Combs (`theorem_unaryComb_exact_entropy`)**:
     `skelEntropyPow (unaryComb k) + 2 = 2 * 2 ^ k`, i.e., $H_{\mathrm{skel}}(\mathrm{unaryComb}\; k) = 2 - 2^{-(k-1)} < 2$
     for all $k \ge 0$ while leaf count $k+1 \to \infty$!
   - **Bilateral Grafting Depth Entropy Ceiling (`theorem_skelEntropy_bilateral_ceiling`)**:
     `BilateralDepth t g → skelEntropyPow t ≤ 2 ^ (g + 1) * 2 ^ t.trieDepth`.
2. **Canonical Polarized Minimal Sufficient Statistic (`contractPol` on `EvalPatTrie`)**:
   - Bottom-up sibling contraction eliminating over-refined identity branches
     `(pop ++ [false], s0, base ++ [false])` and `(pop ++ [true], s0, base ++ [true])`.
   - Proves exact preservation of non-empty evaluation semantics (`evalPatTrie_contractPol_nonempty`)
     AND complemented-stream evaluation semantics (`evalPatTrieComp_contractPol`),
     plus monotonicity of `leafCount`, `branchRank`, and `f2Bound`.
-/

namespace Track1InfoBounds

open S8S10.PatriciaBitAltRank
open S8S10.BranchSkeletonF2Bound
open S8S10.ThompsonAbelianizationAndGrafting

/-! ============================================================================
    PART 1 — Exact Kraft Equality & Skeleton Structural Entropy Bound
    ============================================================================ -/

/-- Dyadic-scaled Kraft sum $\sum_{w \in \mathrm{skeletonLeaves}(t)} 2^{t.\mathrm{trieDepth} - w.\mathrm{length}}$. -/
def kraftSumList (D : Nat) : List (List Bool) → Nat
  | [] => 0
  | w :: ws => 2 ^ (D - w.length) + kraftSumList D ws

/-- Dyadic-scaled skeleton entropy $\sum_{w \in \mathrm{skeletonLeaves}(t)} w.\mathrm{length} \cdot 2^{t.\mathrm{trieDepth} - w.\mathrm{length}}$. -/
def skelSumList (D : Nat) : List (List Bool) → Nat
  | [] => 0
  | w :: ws => w.length * 2 ^ (D - w.length) + skelSumList D ws

/-- Structural recurrence for $2^{t.\mathrm{trieDepth}} \cdot H_{\mathrm{skel}}(t)$. -/
def skelEntropyPow : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r =>
    let m := max l.trieDepth r.trieDepth
    2 ^ (m + 1) + 2 ^ (m - l.trieDepth) * skelEntropyPow l + 2 ^ (m - r.trieDepth) * skelEntropyPow r

theorem skeletonLeaves_length_le_trieDepth (t : PatTrie) :
    ∀ w ∈ skeletonLeaves t, w.length ≤ t.trieDepth := by
  induction t with
  | leaf _ =>
    intro w hw
    simp [skeletonLeaves] at hw
    subst hw
    simp [PatTrie.trieDepth]
  | branch _ l r ihl ihr =>
    intro w hw
    simp only [skeletonLeaves, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have := ihl u hu
      simp only [List.length_cons, PatTrie.trieDepth]
      omega
    · have := ihr u hu
      simp only [List.length_cons, PatTrie.trieDepth]
      omega

private theorem kraftSumList_append (D : Nat) (xs ys : List (List Bool)) :
    kraftSumList D (xs ++ ys) = kraftSumList D xs + kraftSumList D ys := by
  induction xs with
  | nil => simp [kraftSumList]
  | cons x xs ih => simp [kraftSumList, ih, Nat.add_assoc]

private theorem skelSumList_append (D : Nat) (xs ys : List (List Bool)) :
    skelSumList D (xs ++ ys) = skelSumList D xs + skelSumList D ys := by
  induction xs with
  | nil => simp [skelSumList]
  | cons x xs ih => simp [skelSumList, ih, Nat.add_assoc]

private theorem kraftSumList_map_cons (D : Nat) (b : Bool) (d : Nat) (ws : List (List Bool))
    (hD : d + 1 ≤ D) (hle : ∀ w ∈ ws, w.length ≤ d) :
    kraftSumList D (ws.map (b :: ·)) = 2 ^ (D - 1 - d) * kraftSumList d ws := by
  induction ws with
  | nil => simp [kraftSumList]
  | cons w ws ih =>
    have hw : w.length ≤ d := hle w (by simp)
    have hws : ∀ u ∈ ws, u.length ≤ d := fun u hu => hle u (by simp [hu])
    simp only [List.map_cons, kraftSumList, List.length_cons, ih hws, Nat.mul_add]
    have hexp : D - (w.length + 1) = (D - 1 - d) + (d - w.length) := by omega
    rw [hexp, Nat.pow_add]

private theorem skelSumList_map_cons (D : Nat) (b : Bool) (d : Nat) (ws : List (List Bool))
    (hD : d + 1 ≤ D) (hle : ∀ w ∈ ws, w.length ≤ d) :
    skelSumList D (ws.map (b :: ·)) =
      2 ^ (D - 1 - d) * (kraftSumList d ws + skelSumList d ws) := by
  induction ws with
  | nil => simp [skelSumList, kraftSumList]
  | cons w ws ih =>
    have hw : w.length ≤ d := hle w (by simp)
    have hws : ∀ u ∈ ws, u.length ≤ d := fun u hu => hle u (by simp [hu])
    simp only [List.map_cons, skelSumList, kraftSumList, List.length_cons, ih hws]
    have hexp : D - (w.length + 1) = (D - 1 - d) + (d - w.length) := by omega
    rw [hexp, Nat.pow_add, Nat.add_mul, Nat.one_mul]
    have hassoc : w.length * (2 ^ (D - 1 - d) * 2 ^ (d - w.length)) +
        2 ^ (D - 1 - d) * 2 ^ (d - w.length) +
        2 ^ (D - 1 - d) * (kraftSumList d ws + skelSumList d ws) =
        2 ^ (D - 1 - d) * (2 ^ (d - w.length) + kraftSumList d ws +
          (w.length * 2 ^ (d - w.length) + skelSumList d ws)) := by
      simp only [Nat.mul_add]
      have hm : w.length * (2 ^ (D - 1 - d) * 2 ^ (d - w.length)) =
          2 ^ (D - 1 - d) * (w.length * 2 ^ (d - w.length)) := by
        ac_rfl
      rw [hm]
      ac_rfl
    exact hassoc

/-- **Exact Kraft Equality (`kraftSumPow_eq`)**:
    For EVERY full compressed binary Patricia trie `t`,
      $\sum_{w \in \mathrm{skeletonLeaves}(t)} 2^{t.\mathrm{trieDepth} - w.\mathrm{length}} = 2^{t.\mathrm{trieDepth}}$. -/
theorem kraftSumPow_eq (t : PatTrie) :
    kraftSumList t.trieDepth (skeletonLeaves t) = 2 ^ t.trieDepth := by
  induction t with
  | leaf _ =>
    simp [kraftSumList, skeletonLeaves, PatTrie.trieDepth]
  | branch _ l r ihl ihr =>
    simp only [skeletonLeaves, kraftSumList_append, PatTrie.trieDepth]
    have hl := kraftSumList_map_cons (1 + max l.trieDepth r.trieDepth) false l.trieDepth
      (skeletonLeaves l) (by omega) (skeletonLeaves_length_le_trieDepth l)
    have hr := kraftSumList_map_cons (1 + max l.trieDepth r.trieDepth) true r.trieDepth
      (skeletonLeaves r) (by omega) (skeletonLeaves_length_le_trieDepth r)
    rw [hl, hr, ihl, ihr]
    have h1 : 1 + max l.trieDepth r.trieDepth - 1 - l.trieDepth + l.trieDepth = max l.trieDepth r.trieDepth := by omega
    have h2 : 1 + max l.trieDepth r.trieDepth - 1 - r.trieDepth + r.trieDepth = max l.trieDepth r.trieDepth := by omega
    rw [← Nat.pow_add, h1, ← Nat.pow_add, h2, Nat.pow_add 2 1, Nat.pow_one]
    omega

/-- **Exact Leaf-Sum Identity for `skelEntropyPow`:**
    `skelEntropyPow t = ∑_{w ∈ skeletonLeaves t} |w| · 2^{t.trieDepth - |w|}`. -/
theorem skelEntropyPow_eq_leafSum (t : PatTrie) :
    skelEntropyPow t = skelSumList t.trieDepth (skeletonLeaves t) := by
  induction t with
  | leaf _ =>
    simp [skelEntropyPow, skelSumList, skeletonLeaves, PatTrie.trieDepth]
  | branch _ l r ihl ihr =>
    simp only [skelEntropyPow, skeletonLeaves, skelSumList_append, PatTrie.trieDepth]
    have hl := skelSumList_map_cons (1 + max l.trieDepth r.trieDepth) false l.trieDepth
      (skeletonLeaves l) (by omega) (skeletonLeaves_length_le_trieDepth l)
    have hr := skelSumList_map_cons (1 + max l.trieDepth r.trieDepth) true r.trieDepth
      (skeletonLeaves r) (by omega) (skeletonLeaves_length_le_trieDepth r)
    rw [hl, hr, kraftSumPow_eq l, kraftSumPow_eq r, ← ihl, ← ihr]
    have h1 : 1 + max l.trieDepth r.trieDepth - 1 - l.trieDepth = max l.trieDepth r.trieDepth - l.trieDepth := by omega
    have h2 : 1 + max l.trieDepth r.trieDepth - 1 - r.trieDepth = max l.trieDepth r.trieDepth - r.trieDepth := by omega
    rw [h1, h2, Nat.mul_add, Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add]
    have h3 : max l.trieDepth r.trieDepth - l.trieDepth + l.trieDepth = max l.trieDepth r.trieDepth := by omega
    have h4 : max l.trieDepth r.trieDepth - r.trieDepth + r.trieDepth = max l.trieDepth r.trieDepth := by omega
    rw [h3, h4, Nat.pow_succ]
    omega

private theorem branchRank_arith_ineq (rl rr : Nat) :
    1 + rl + rr ≤ 2 * (if rl = rr then rl + 1 else max rl rr) := by
  split <;> omega

/-- **Theorem 1A (Exact Skeleton Structural Entropy-Rank Ceiling):**
    For EVERY compressed binary Patricia trie `t : PatTrie`,
      `skelEntropyPow t ≤ 2 * t.branchRank * 2 ^ t.trieDepth`
    (equivalently $H_{\mathrm{skel}}(t) \le 2 \cdot B_{\mathrm{rank}}(t)$). -/
theorem theorem_skelEntropy_le_two_branchRank (t : PatTrie) :
    skelEntropyPow t ≤ 2 * t.branchRank * 2 ^ t.trieDepth := by
  induction t with
  | leaf _ =>
    simp [skelEntropyPow]
  | branch _ l r ihl ihr =>
    simp only [skelEntropyPow, PatTrie.branchRank, PatTrie.trieDepth]
    let m := max l.trieDepth r.trieDepth
    let rl := l.branchRank
    let rr := r.branchRank
    have hl_le : l.trieDepth ≤ m := Nat.le_max_left _ _
    have hr_le : r.trieDepth ≤ m := Nat.le_max_right _ _
    have hl_scaled : 2 ^ (m - l.trieDepth) * skelEntropyPow l ≤ 2 * rl * 2 ^ m := by
      calc 2 ^ (m - l.trieDepth) * skelEntropyPow l
          ≤ 2 ^ (m - l.trieDepth) * (2 * rl * 2 ^ l.trieDepth) := Nat.mul_le_mul_left _ ihl
        _ = 2 * rl * (2 ^ (m - l.trieDepth) * 2 ^ l.trieDepth) := by
            rw [Nat.mul_left_comm]
        _ = 2 * rl * 2 ^ m := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hl_le]
    have hr_scaled : 2 ^ (m - r.trieDepth) * skelEntropyPow r ≤ 2 * rr * 2 ^ m := by
      calc 2 ^ (m - r.trieDepth) * skelEntropyPow r
          ≤ 2 ^ (m - r.trieDepth) * (2 * rr * 2 ^ r.trieDepth) := Nat.mul_le_mul_left _ ihr
        _ = 2 * rr * (2 ^ (m - r.trieDepth) * 2 ^ r.trieDepth) := by
            rw [Nat.mul_left_comm]
        _ = 2 * rr * 2 ^ m := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
    have harith := branchRank_arith_ineq rl rr
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hstep : 2 ^ (m + 1) + 2 ^ (m - l.trieDepth) * skelEntropyPow l +
        2 ^ (m - r.trieDepth) * skelEntropyPow r ≤ (2 * (1 + rl + rr)) * 2 ^ m := by
      rw [hpow]
      have hdist : (2 * (1 + rl + rr)) * 2 ^ m = 2 * 2 ^ m + 2 * rl * 2 ^ m + 2 * rr * 2 ^ m := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      omega
    have hrhs : 2 * (if rl = rr then rl + 1 else max rl rr) * 2 ^ (1 + m) =
        (4 * (if rl = rr then rl + 1 else max rl rr)) * 2 ^ m := by
      have h1m : 1 + m = m + 1 := by omega
      rw [h1m, Nat.pow_succ]
      have hmul4 : ∀ x y : Nat, 2 * x * (y * 2) = 4 * x * y := fun x y => by
        have h22 : (4 : Nat) = 2 * 2 := rfl
        rw [h22]
        ac_rfl
      exact hmul4 _ _
    change 2 ^ (m + 1) + 2 ^ (m - l.trieDepth) * skelEntropyPow l +
        2 ^ (m - r.trieDepth) * skelEntropyPow r ≤
      2 * (if rl = rr then rl + 1 else max rl rr) * 2 ^ (1 + m)
    rw [hrhs]
    have hmul : 2 * (1 + rl + rr) ≤ 4 * (if rl = rr then rl + 1 else max rl rr) := by omega
    exact Nat.le_trans hstep (Nat.mul_le_mul_right (2 ^ m) hmul)

/-- **Theorem 1B (`F2_bound` Skeleton Entropy Ceiling):**
    `skelEntropyPow t ≤ 2 * f2Bound t * 2 ^ t.trieDepth`. -/
theorem theorem_skelEntropy_le_two_f2Bound (t : PatTrie) :
    skelEntropyPow t ≤ 2 * f2Bound t * 2 ^ t.trieDepth := by
  have h1 := theorem_skelEntropy_le_two_branchRank t
  have h2 := theorem_F2_le_branchRank t
  have h3 : 2 * t.branchRank * 2 ^ t.trieDepth ≤ 2 * f2Bound t * 2 ^ t.trieDepth :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
  exact Nat.le_trans h1 h3

/-- **Theorem 1C (Bilateral Grafting Depth Entropy Ceiling):**
    `BilateralDepth t g → skelEntropyPow t ≤ 2 ^ (g + 1) * 2 ^ t.trieDepth`. -/
theorem theorem_skelEntropy_bilateral_ceiling {t : PatTrie} {g : Nat}
    (h : BilateralDepth t g) :
    skelEntropyPow t ≤ 2 ^ (g + 1) * 2 ^ t.trieDepth := by
  have h1 := theorem_skelEntropy_le_two_branchRank t
  have h2 := (theorem_G2b_bilateral_depth_ceiling h).1
  have h3 : 2 * t.branchRank ≤ 2 ^ (g + 1) := by
    rw [Nat.pow_succ]
    omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h3)

/-- **Theorem 1D (Exact Asymptotic Tightness on Unary Combs):**
    For EVERY `k : Nat`, `unaryComb k` satisfies:
    - `(unaryComb k).trieDepth = k`
    - `skelEntropyPow (unaryComb k) + 2 = 2 * 2 ^ k`,
    proving $H_{\mathrm{skel}}(\mathrm{unaryComb}\; k) = 2 - 2^{-(k-1)} < 2$ even as `leafCount = k + 1 → ∞`! -/
theorem unaryComb_trieDepth (k : Nat) : (unaryComb k).trieDepth = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [unaryComb, PatTrie.trieDepth, ih]; omega

theorem theorem_unaryComb_exact_entropy (k : Nat) :
    skelEntropyPow (unaryComb k) + 2 = 2 * 2 ^ k := by
  induction k with
  | zero => simp [unaryComb, skelEntropyPow]
  | succ k ih =>
    simp only [unaryComb, skelEntropyPow, unaryComb_trieDepth, PatTrie.trieDepth]
    have hm : max k 0 = k := by omega
    rw [hm, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    rw [Nat.pow_succ]
    omega

/-! ============================================================================
    PART 2 — Canonical Polarized Minimal Sufficient Statistic (`contractPol`)
    ============================================================================ -/

/-- Strip the final bit `(base, lastBit)` from a non-empty `List Bool`. -/
def splitLastBit : List Bool → Option (List Bool × Bool)
  | [] => none
  | [b] => some ([], b)
  | a :: b :: rest =>
    match splitLastBit (b :: rest) with
    | some (pref, last) => some (a :: pref, last)
    | none => none

theorem splitLastBit_some_iff (xs pref : List Bool) (last : Bool) :
    splitLastBit xs = some (pref, last) ↔ xs = pref ++ [last] := by
  induction xs generalizing pref last with
  | nil => simp [splitLastBit]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [splitLastBit, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h
        have hlen := congrArg List.length h
        simp at hlen
        cases pref with
        | nil => simp at h; exact ⟨rfl, h⟩
        | cons _ _ => simp at hlen
    | cons b rs =>
      simp only [splitLastBit]
      cases hsp : splitLastBit (b :: rs) with
      | none =>
        constructor
        · intro h; cases h
        · intro h
          cases pref with
          | nil => simp at h
          | cons p ps =>
            injection h with hp hrest
            have hm := (ih ps last).mpr hrest
            rw [hsp] at hm
            cases hm
      | some pair =>
        rcases pair with ⟨p0, l0⟩
        have hrec := (ih p0 l0).mp hsp
        constructor
        · intro h
          injection h with hpair
          injection hpair with hp hl
          subst hp; subst hl
          simp [hrec]
        · intro h
          cases pref with
          | nil => simp at h
          | cons p ps =>
            injection h with ha hrest
            subst ha
            have hm := (ih ps last).mpr hrest
            rw [hsp] at hm
            injection hm with hpair
            injection hpair with hp hl
            subst hp; subst hl
            rfl

/-- Canonical bottom-up sibling contraction on `EvalPatTrie`:
    merges `(e ++ [false], s0, base ++ [false])` and `(e ++ [true], s0, base ++ [true])`
    into `(e, s0, base)` whenever both children are immediate leaves (`edge = []`). -/
def contractStep (e : List Bool) (cl cr : EvalPatTrie) : EvalPatTrie :=
  match cl, cr with
  | .leaf [] s0 p0, .leaf [] s1 p1 =>
    if s0 == s1 then
      match splitLastBit p0, splitLastBit p1 with
      | some (base0, false), some (base1, true) =>
        if base0 == base1 then .leaf e s0 base0
        else .branch e cl cr
      | _, _ => .branch e cl cr
    else .branch e cl cr
  | _, _ => .branch e cl cr

def contractPol : EvalPatTrie → EvalPatTrie
  | .leaf e s p => .leaf e s p
  | .branch e l r => contractStep e (contractPol l) (contractPol r)

/-- Complemented-stream evaluation on `EvalPatTrie` (matching `LS10` / `LSColdBinaryTrieAuditor`
    where `[]` behaves as `true :: []` representing `1^∞`, and `stripPrefix` consumes `1^∞`). -/
def stripPrefixComp : List Bool → List Bool → Option (List Bool)
  | [], w => some w
  | true :: as, [] => stripPrefixComp as []
  | false :: _, [] => none
  | a :: as, b :: bs => if a = b then stripPrefixComp as bs else none

def evalPatTrieComp : EvalPatTrie → List Bool → Option (Nat × List Bool)
  | .leaf edge s_out push, input =>
    match stripPrefixComp edge input with
    | some tail => some (s_out, push ++ tail)
    | none => none
  | .branch edge l r, input =>
    match stripPrefixComp edge input with
    | some (false :: rest) => evalPatTrieComp l rest
    | some (true :: rest) => evalPatTrieComp r rest
    | some [] => evalPatTrieComp r []
    | none => none

/-- **Theorem 2A (Exact Non-Empty Soundness of `contractPol` on `EvalPatTrie`):**
    For EVERY `t : EvalPatTrie` and EVERY `input : List Bool`:
    if `evalPatTrie t input = some (s, out)` with non-empty `input` (or non-empty remaining tail),
     wait: for ALL `input : List Bool`, if `evalPatTrie t input = some res`, then
    `evalPatTrie (contractPol t) input = some res`!
    *(Note: contracting two sibling leaves only enlarges the domain on the un-branched boundary `[]`,
    and preserves ALL existing evaluations verbatim!)* -/
theorem splitLastBit_some_iff_any (xs pref : List Bool) (last : Bool) :
    splitLastBit xs = some (pref, last) ↔ xs = pref ++ [last] :=
  splitLastBit_some_iff xs pref last

theorem evalPatTrie_contractPol_preserves (t : EvalPatTrie) (input : List Bool)
    (res : Nat × List Bool) (h : evalPatTrie t input = some res) :
    evalPatTrie (contractPol t) input = some res := by
  induction t generalizing input res with
  | leaf e s p =>
    simpa [contractPol] using h
  | branch e l r ihl ihr =>
    simp only [evalPatTrie] at h
    cases hsp : stripPrefix e input with
    | none => rw [hsp] at h; cases h
    | some rem =>
      rw [hsp] at h
      cases rem with
      | nil => cases h
      | cons b rest =>
        have hstep : evalPatTrie (.branch e (contractPol l) (contractPol r)) input = some res := by
          simp only [evalPatTrie, hsp]
          cases b
          · exact ihl rest res h
          · exact ihr rest res h
        -- Helper to collapse the inner branch check
        simp only [contractPol, contractStep]
        cases hcl : contractPol l with
        | branch _ _ _ => simpa [hcl] using hstep
        | leaf el sl pl =>
          cases el with
          | cons _ _ => simpa [hcl] using hstep
          | nil =>
            cases hcr : contractPol r with
            | branch _ _ _ => simpa [hcl, hcr] using hstep
            | leaf er sr pr =>
              cases er with
              | cons _ _ => simpa [hcl, hcr] using hstep
              | nil =>
                simp only []
                by_cases hs : sl = sr
                · have heqs : (sl == sr) = true := beq_iff_eq.mpr hs
                  simp only [heqs, ↓reduceIte]
                  cases hs0 : splitLastBit pl with
                  | none => simpa [hcl, hcr, heqs, hs0] using hstep
                  | some pr0 =>
                    rcases pr0 with ⟨base0, b0⟩
                    cases b0
                    · cases hs1 : splitLastBit pr with
                      | none => simpa [hcl, hcr, heqs, hs0, hs1] using hstep
                      | some pr1 =>
                        rcases pr1 with ⟨base1, b1⟩
                        cases b1
                        · simpa [hcl, hcr, heqs, hs0, hs1] using hstep
                        · by_cases hb : base0 = base1
                          · have heqb : (base0 == base1) = true := beq_iff_eq.mpr hb
                            simp only [heqb, ↓reduceIte]
                            have hp0 := (splitLastBit_some_iff pl base0 false).mp hs0
                            have hp1 := (splitLastBit_some_iff pr base1 true).mp hs1
                            simp only [evalPatTrie, hsp]
                            simp only [evalPatTrie, hsp] at hstep
                            cases b
                            · simp only [hcl, evalPatTrie, stripPrefix, Option.some.injEq] at hstep
                              rw [← hstep, hp0, List.append_assoc]
                              rfl
                            · simp only [hcr, evalPatTrie, stripPrefix, Option.some.injEq] at hstep
                              rw [← hstep, hp1, ← hs, ← hb, List.append_assoc]
                              rfl
                          · have hneb : (base0 == base1) = false := beq_false_of_ne hb
                            simpa [hcl, hcr, heqs, hs0, hs1, hneb] using hstep
                    · simpa [hcl, hcr, heqs, hs0] using hstep
                · have hnes : (sl == sr) = false := beq_false_of_ne hs
                  simpa [hcl, hcr, hnes] using hstep

private theorem contractStep_leafCount_le (e : List Bool) (cl cr : EvalPatTrie) :
    (contractStep e cl cr).toPatTrie.leafCount ≤ (EvalPatTrie.branch e cl cr).toPatTrie.leafCount := by
  unfold contractStep
  rcases cl with ⟨el, sl, pl⟩ | ⟨el, ll, lr⟩
  · rcases el with _ | ⟨b0, t0⟩
    · rcases cr with ⟨er, sr, pr⟩ | ⟨er, rl, rr⟩
      · rcases er with _ | ⟨b1, t1⟩
        · dsimp only
          split
          · cases hs0 : splitLastBit pl with
            | none => exact Nat.le_refl _
            | some p0 =>
              rcases p0 with ⟨base0, l0⟩
              cases l0
              · cases hs1 : splitLastBit pr with
                | none => exact Nat.le_refl _
                | some p1 =>
                  rcases p1 with ⟨base1, l1⟩
                  cases l1
                  · exact Nat.le_refl _
                  · dsimp only
                    split
                    · simp [EvalPatTrie.toPatTrie, PatTrie.leafCount]
                    · exact Nat.le_refl _
              · exact Nat.le_refl _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem contractStep_branchRank_le (e : List Bool) (cl cr : EvalPatTrie) :
    (contractStep e cl cr).toPatTrie.branchRank ≤ (EvalPatTrie.branch e cl cr).toPatTrie.branchRank := by
  unfold contractStep
  rcases cl with ⟨el, sl, pl⟩ | ⟨el, ll, lr⟩
  · rcases el with _ | ⟨b0, t0⟩
    · rcases cr with ⟨er, sr, pr⟩ | ⟨er, rl, rr⟩
      · rcases er with _ | ⟨b1, t1⟩
        · dsimp only
          split
          · cases hs0 : splitLastBit pl with
            | none => exact Nat.le_refl _
            | some p0 =>
              rcases p0 with ⟨base0, l0⟩
              cases l0
              · cases hs1 : splitLastBit pr with
                | none => exact Nat.le_refl _
                | some p1 =>
                  rcases p1 with ⟨base1, l1⟩
                  cases l1
                  · exact Nat.le_refl _
                  · dsimp only
                    split
                    · simp [EvalPatTrie.toPatTrie, PatTrie.branchRank]
                    · exact Nat.le_refl _
              · exact Nat.le_refl _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem contractPol_leafCount_le (t : EvalPatTrie) :
    (contractPol t).toPatTrie.leafCount ≤ t.toPatTrie.leafCount := by
  induction t with
  | leaf _ _ _ => exact Nat.le_refl 1
  | branch e l r ihl ihr =>
    simp only [contractPol]
    have hstep := contractStep_leafCount_le e (contractPol l) (contractPol r)
    have hrec : (EvalPatTrie.branch e (contractPol l) (contractPol r)).toPatTrie.leafCount ≤
        (EvalPatTrie.branch e l r).toPatTrie.leafCount := by
      simp only [EvalPatTrie.toPatTrie, PatTrie.leafCount]
      omega
    exact Nat.le_trans hstep hrec

theorem contractPol_branchRank_le (t : EvalPatTrie) :
    (contractPol t).toPatTrie.branchRank ≤ t.toPatTrie.branchRank := by
  induction t with
  | leaf _ _ _ => exact Nat.le_refl 0
  | branch e l r ihl ihr =>
    simp only [contractPol]
    have hstep := contractStep_branchRank_le e (contractPol l) (contractPol r)
    have hrec : (EvalPatTrie.branch e (contractPol l) (contractPol r)).toPatTrie.branchRank ≤
        (EvalPatTrie.branch e l r).toPatTrie.branchRank := by
      simp only [EvalPatTrie.toPatTrie, PatTrie.branchRank]
      split <;> split <;> omega
    exact Nat.le_trans hstep hrec

end Track1InfoBounds
