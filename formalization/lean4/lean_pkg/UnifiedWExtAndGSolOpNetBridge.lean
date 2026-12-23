/-
  Sprint 49 — Track 49A: Standalone Lean 4.24.0 Machine-Checked Proof (zero extra deps):
  Unified Boss-1 Dual-Gate Bridge (`W_ext_reuse` / `V_dag_max` vs `g_sol` / `CutChain` / `r_NFA`),
  Exact Interval-Stabbing & `truncZeros` Lower Bounds, Formal Super-Polynomial Refutation of
  `CutChain g = O(log |SLP|)` AND `truncZeros g = O(log |SLP|)` with Simultaneous Constant
  `W_ext = O(1)`, Pure-Kernel Certification of Closed-UTLC Halting `T_swap(4, 6, 8)` Reachable
  `CutChain` Lower Bounds, and Direct Causal Non-Spilling `W_ext` Upper Bound on `OpNet`.

  Architecture (7 Sections, pure Init-only standalone):
    SECTION 1: Concrete Valid Stacks, Strict Order `StackLt`, `P_d` Word Automorphisms,
               Monotonicity, Invertibility, Free Reduction (`FreelyReduced`), and Exact Trichotomy.
    SECTION 2: Gate 1 (`RangeTable`, `WFRangeTable`, `W_range`, `W_ext`, `V_dag`, `W_ext_rp`,
               `K_range` 4-way exact bounds) AND Unconditional `PrefixAlt/Rank.md` High-Ray
               Soundness (`wordBound_sound`, `theorem_rank_reuse_high_ray_sound`).
    SECTION 3: Gate 2 (`truncZeros g`, `CutChain g`, Acyclic `WordSLPRule`, `phiSLP`,
               Exact `OrderCut` Quotient Trichotomy, Constructive `binom (2g+1) g <= 4^g`,
               and `g_CutChain = O(log u) => |Q_rules| <= poly(u)`).
    SECTION 4 (PILLAR 1A): Exact Formal Comparison Between Gate 1, Gate 2, `b_sol`, `r_NFA`,
               and `omega(G_reach)`:
               - `theorem_cutChain_compiles_to_nfa` (`CutChain g -> PromiseSafeNFA (g + 1)`)
               - `theorem_clique_le_nfa_le_cutChain` (`omega <= r_NFA <= g_CutChain + 1`)
               - `theorem_cutChain_interval_stabbing_lower_bound` (general `M`-interval lower bound)
               - `theorem_truncZeros_failure_of_deep_diff` (general `truncZeros g` lower bound)
               - `theorem_gsol_strictly_smaller_than_bsol_and_rank_collapse` (`g_trunc = 1 < b_sol`)
    SECTION 5 (PILLAR 1B): Unified Boss-1 Dual-Gate Disjunction on Concrete `OpNet` Traces
               (ZERO unproved `RankReuseSound` assumption!):
               - `theorem_opnet_trace_linear_bounds_and_rank_sound` (`d <= 1 + u`, `+4` nodes, `+8` wires)
               - `theorem_unified_boss1_dual_gate_disjunction`
                 (`(W_ext <= poly \/ V_dag <= poly) \/ (g_CutChain = O(log u)) => DetPolyRAM(n + u)`)
    SECTION 6 (PILLAR 2A): Formal Super-Polynomial Falsification of BOTH `CutChain g = O(log |SLP|)`
               AND `truncZeros g = O(log |SLP|)` WITH Simultaneous Constant `W_ext = O(1)` (ALL `k : Nat`):
               - `theorem_exponential_cutChain_vs_const_Wext_all_k` (`slpRun k`: `g_CutChain >= 2^k` vs `W_ext <= 3`)
               - `theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k`
                 (`slpSeg k`: BOTH `truncZeros (2^k)` fails AND `g_CutChain >= 2^k` vs `W_ext <= 3`!)
               - `theorem_superpoly_refutation_of_log_and_poly_cutChain`
                 (`forall C d, exists k, C * (2 * k + 21)^d < 2^k`!)
    SECTION 7 (PILLAR 2B & 2C): Pure-Kernel Certification of Halting Closed-UTLC `T_swap(4, 6, 8)`
               Reachable Witnesses (`d_rank = 3`: `g_CutChain >= 9, 17, 25`) AND Direct Causal
               Non-Spilling `W_ext` Upper Bound (`theorem_non_spilling_cat_preserves_wext`,
               `theorem_spill_budget_bounds_wext_and_detPolyRAM`).
-/

namespace S8S10.UnifiedBoss1Bridge

/-! ============================================================================
    SECTION 1: Concrete Valid Stacks, `P_d` Automorphisms & Free Reduction
    ============================================================================ -/

/-- Valid concrete timestamp stacks (top of stack at head of list):
    non-empty, ending with `0`, and adjacent positive symbols are non-increasing. -/
inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} :
      ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} :
      k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

/-- Strict stack order (smaller symbol = larger point; empty sentinel is smallest). -/
inductive StackLt : List Nat → List Nat → Prop where
  | nil_cons (a : Nat) (t : List Nat) : StackLt [] (a :: t)
  | head_gt {a b : Nat} {s t : List Nat} : b < a → StackLt (a :: s) (b :: t)
  | head_eq {a : Nat} {s t : List Nat} : StackLt s t → StackLt (a :: s) (a :: t)

def StackLe (s t : List Nat) : Prop := StackLt s t ∨ s = t

inductive TriSign where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr

def cmpStack : List Nat → List Nat → TriSign
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t =>
      if b < a then .lt
      else if a < b then .gt
      else cmpStack s t

theorem StackLt.irrefl : ∀ s, ¬ StackLt s s
  | [], h => nomatch h
  | _ :: _, .head_gt hlt => Nat.lt_irrefl _ hlt
  | _ :: s, .head_eq hlt => StackLt.irrefl s hlt

theorem StackLt.trans : ∀ {x y z}, StackLt x y → StackLt y z → StackLt x z
  | [], _ :: _, _ :: _, .nil_cons _ _, _ => .nil_cons _ _
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_gt h2 => .head_gt (Nat.lt_trans h2 h1)
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_eq _ => .head_gt h1
  | _ :: _, _ :: _, _ :: _, .head_eq _, .head_gt h2 => .head_gt h2
  | _ :: _, _ :: _, _ :: _, .head_eq h1, .head_eq h2 => .head_eq (StackLt.trans h1 h2)

theorem StackLt.asymm {s t : List Nat} (h1 : StackLt s t) (h2 : StackLt t s) : False :=
  StackLt.irrefl s (StackLt.trans h1 h2)

theorem StackLt.trichotomy : ∀ s t, StackLt s t ∨ s = t ∨ StackLt t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], b :: t => Or.inl (.nil_cons b t)
  | a :: s, [] => Or.inr (Or.inr (.nil_cons a s))
  | a :: s, b :: t => by
      by_cases hab : b < a
      · exact Or.inl (.head_gt hab)
      · by_cases hba : a < b
        · exact Or.inr (Or.inr (.head_gt hba))
        · have heq : a = b := by omega
          subst heq
          rcases StackLt.trichotomy s t with h1 | h2 | h3
          · exact Or.inl (.head_eq h1)
          · subst h2; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (.head_eq h3))

theorem StackLe.refl (s : List Nat) : StackLe s s := Or.inr rfl

theorem StackLe.trans {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLe y z) : StackLe x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (StackLt.trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem StackLe.antisymm {x y : List Nat} (h1 : StackLe x y) (h2 : StackLe y x) : x = y := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | heq
    · exact False.elim (StackLt.asymm hlt1 hlt2)
    · exact heq.symm
  · rfl

theorem StackLt.trans_le {x y z : List Nat} (h1 : StackLt x y) (h2 : StackLe y z) : StackLt x z := by
  rcases h2 with h2 | rfl
  · exact StackLt.trans h1 h2
  · exact h1

theorem StackLe.trans_lt {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLt y z) : StackLt x z := by
  rcases h1 with h1 | rfl
  · exact StackLt.trans h1 h2
  · exact h2

theorem cmpStack_spec : ∀ s t,
    (cmpStack s t = .lt ↔ StackLt s t) ∧
    (cmpStack s t = .eq ↔ s = t) ∧
    (cmpStack s t = .gt ↔ StackLt t s)
  | [], [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun _ => rfl) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | [], b :: t =>
      ⟨Iff.intro (fun _ => .nil_cons b t) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | a :: s, [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun _ => .nil_cons a s) (fun _ => rfl)⟩
  | a :: s, b :: t => by
      simp only [cmpStack]
      by_cases hba : b < a
      · simp only [hba, ↓reduceIte]
        refine ⟨Iff.intro (fun _ => .head_gt hba) (fun _ => trivial),
                Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
                Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt h2 => omega | head_eq _ => omega)⟩
      · by_cases hab : a < b
        · simp only [hba, hab, ↓reduceIte]
          refine ⟨Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt h2 => omega | head_eq _ => omega),
                  Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
                  Iff.intro (fun _ => .head_gt hab) (fun _ => trivial)⟩
        · have heq : a = b := by omega
          subst heq
          simp only [hba, ↓reduceIte]
          have ih := cmpStack_spec s t
          refine ⟨Iff.intro (fun h => .head_eq (ih.1.mp h)) (fun h => by
                    cases h with | head_gt h2 => omega | head_eq h2 => exact ih.1.mpr h2),
                  Iff.intro (fun h => congrArg (a :: ·) (ih.2.1.mp h)) (fun h => by
                    injection h with _ h2; exact ih.2.1.mpr h2),
                  Iff.intro (fun h => .head_eq (ih.2.2.mp h)) (fun h => by
                    cases h with | head_gt h2 => omega | head_eq h2 => exact ih.2.2.mpr h2)⟩

def actPos (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => e :: [0]
  | 0 :: c :: rest =>
      if c < e then c :: rest
      else if c = e then e :: 0 :: rest
      else e :: 0 :: c :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else e :: (h + 1) :: rest

def actNeg (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else if h + 1 < e then 0 :: (h + 1) :: rest
      else
        match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 =>
            if e < c then 0 :: c :: rest2
            else 0 :: e :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

theorem actPos_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actPos e s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  cases hv with
  | zero_end => exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .zero_end
      | @cons_zero u hvu => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .cons_zero hvu
      | @cons_pos_zero c u hvu =>
          simp only [actPos]; split
          · exact .cons_pos_zero hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_zero hvu))
      | @cons_pos_pos c k u hkc hvu =>
          simp only [actPos]; split
          · exact .cons_pos_pos hkc hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_pos hkc hvu))
  | @cons_pos_zero h u hvu =>
      simp only [actPos]; split
      · exact .cons_pos_zero hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actPos]; split
      · exact .cons_pos_pos hkh hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)

theorem actNeg_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actNeg e s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  cases hv with
  | zero_end => exact .cons_zero .zero_end
  | @cons_zero t hvt => exact .cons_zero (.cons_zero hvt)
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte]; exact .cons_pos_zero hvu
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvu)
        · simp only [hih, hhi, ↓reduceIte]
          cases hvu with
          | zero_end => exact .zero_end
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero .zero_end)
              | @cons_zero w hvw =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero (.cons_zero hvw))
              | @cons_pos_zero c w hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_zero hvw))
              | @cons_pos_pos c k w hkc hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos hkc hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_pos hkc hvw))
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actNeg]; split
      · exact .cons_pos_pos hkh hvu
      · split
        · exact .cons_zero (.cons_pos_pos hkh hvu)
        · exact hvu

theorem actNeg_actPos {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    actNeg e (actPos e s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actPos, actNeg, hnm, ↓reduceIte]
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
      | cons_zero _ => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
      | @cons_pos_zero c u hvu =>
          simp only [actPos]
          by_cases hci : c + 1 < m + 1
          · have hnot : ¬ m + 1 < c + 1 := by omega
            simp only [hci, ↓reduceIte, actNeg, hnot]
          · by_cases hce : c + 1 = m + 1
            · have hc : c = m := by omega
              subst hc; simp only [hci, ↓reduceIte, actNeg]
              cases hvu with
              | zero_end => simp only [h0, ↓reduceIte]
              | cons_zero _ => simp only [h0, ↓reduceIte]
            · have hic : m + 1 < c + 1 := by omega
              simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
      | @cons_pos_pos c k u hkc _ =>
          simp only [actPos]
          by_cases hci : c + 1 < m + 1
          · have hnot : ¬ m + 1 < c + 1 := by omega
            simp only [hci, ↓reduceIte, actNeg, hnot]
          · by_cases hce : c + 1 = m + 1
            · have hc : c = m := by omega
              subst hc
              have hnk : ¬ c + 1 < k + 1 := by omega
              simp only [hci, ↓reduceIte, actNeg, hnk]
            · have hic : m + 1 < c + 1 := by omega
              simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
  | @cons_pos_zero h u _ =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]
  | @cons_pos_pos h k u _ _ =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]

theorem actPos_actNeg {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    actPos e (actNeg e s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | cons_zero _ => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq; simp only [hih, ↓reduceIte]
          cases hvu with
          | zero_end => simp only [actPos]
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end => simp only [h0, ↓reduceIte, actPos, hnm]
              | cons_zero _ => simp only [h0, ↓reduceIte, actPos, hnm]
              | @cons_pos_zero c w _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
              | @cons_pos_pos c k w _ _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
  | @cons_pos_pos h k u hkh _ =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          have hnk : ¬ h + 1 < k + 1 := by omega
          simp only [hih, ↓reduceIte, actPos, hnk]

private theorem actPos_pos_lt_zero {i h : Nat} (hi : 0 < i) {u v : List Nat}
    (hvv : ValidStack v) :
    StackLt (actPos i ((h + 1) :: u)) (actPos i (0 :: v)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases hih : i < h + 1
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | @cons_pos_zero c _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
    | @cons_pos_pos c _ _ _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | @cons_pos_zero c _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
    | @cons_pos_pos c _ _ _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))

private theorem actPos_pos_lt_pos {i h1 h2 : Nat} {u1 u2 : List Nat}
    (hlt : StackLt ((h1 + 1) :: u1) ((h2 + 1) :: u2)) :
    StackLt (actPos i ((h1 + 1) :: u1)) (actPos i ((h2 + 1) :: u2)) := by
  simp only [actPos]
  by_cases h1i : i < h1 + 1
  · by_cases h2i : i < h2 + 1
    · simp only [h1i, h2i, ↓reduceIte]; exact hlt
    · simp only [h1i, h2i, ↓reduceIte]; exact .head_gt h1i
  · have h2i : ¬ i < h2 + 1 := by
      cases hlt with | head_gt hlt2 => omega | head_eq _ => exact h1i
    simp only [h1i, h2i, ↓reduceIte]; exact .head_eq hlt

private theorem actPos_zero_pos_lt_zero_pos {i c1 c2 : Nat} {u1 u2 : List Nat}
    (hvu2 : ValidStack ((c2 + 1) :: u2))
    (huv : StackLt ((c1 + 1) :: u1) ((c2 + 1) :: u2)) :
    StackLt (actPos i (0 :: (c1 + 1) :: u1)) (actPos i (0 :: (c2 + 1) :: u2)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases h1 : c1 + 1 < i
  · have h2 : c2 + 1 < i := by
      cases huv with | head_gt hltc => omega | head_eq _ => exact h1
    simp only [h1, h2, ↓reduceIte]; exact huv
  · by_cases h1e : c1 + 1 = i
    · by_cases h2 : c2 + 1 < i
      · simp only [h1e, hni, h2, ↓reduceIte]; exact .head_gt h2
      · have h2e : c2 + 1 = i := by
          cases huv with | head_gt hltc => omega | head_eq _ => omega
        have hu12 : StackLt u1 u2 := by
          cases huv with | head_gt hltc => omega | head_eq hsub => exact hsub
        simp only [h1e, h2e, hni, ↓reduceIte]
        exact .head_eq (.head_eq hu12)
    · by_cases h2 : c2 + 1 < i
      · simp only [h1, h1e, h2, ↓reduceIte]; exact .head_gt h2
      · by_cases h2e : c2 + 1 = i
        · simp only [h1, h1e, h2e, hni, ↓reduceIte]
          apply StackLt.head_eq; apply StackLt.head_eq
          cases hvu2 with
          | cons_pos_zero _ => exact .head_gt (Nat.zero_lt_succ c1)
          | @cons_pos_pos _ k _ hkc _ => exact .head_gt (by omega)
        · simp only [h1, h1e, h2, h2e, ↓reduceIte]; exact .head_eq (.head_eq huv)

theorem actPos_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actPos i s) (actPos i t) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  cases hvs with
  | zero_end =>
      cases hvt with
      | zero_end => exact False.elim (StackLt.irrefl _ hlt)
      | @cons_zero v hvv =>
          cases hvv with
          | zero_end => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | @cons_pos_zero c w _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
          | @cons_pos_pos c k w _ _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
      | cons_pos_zero _ => cases hlt with | head_gt h2 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h2 => omega
  | @cons_zero u hvu =>
      cases hvt with
      | zero_end =>
          cases hlt with | head_gt h2 => omega | head_eq hsub => exact nomatch hsub
      | @cons_zero v hvv =>
          have huv : StackLt u v := by cases hlt with | head_gt h2 => omega | head_eq h2 => exact h2
          cases hvu with
          | zero_end =>
              cases hvv with
              | zero_end => exact False.elim (StackLt.irrefl _ huv)
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h2 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h2 => omega
          | cons_zero _ =>
              cases hvv with
              | zero_end => cases huv with | head_gt h2 => omega | head_eq h2 => exact nomatch h2
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h2 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h2 => omega
          | @cons_pos_zero c1 w1 _ =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 w2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hw2) huv
              | @cons_pos_pos c2 k2 w2 hkc2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hkc2 hw2) huv
          | @cons_pos_pos c1 k1 w1 _ _ =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 w2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hw2) huv
              | @cons_pos_pos c2 k2 w2 hkc2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hkc2 hw2) huv
      | cons_pos_zero _ => cases hlt with | head_gt h2 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h2 => omega
  | @cons_pos_zero h u _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt
  | @cons_pos_pos h k u _ _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt

theorem actNeg_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actNeg i s) (actNeg i t) := by
  have hvns := actNeg_valid hi hvs
  have hvnt := actNeg_valid hi hvt
  rcases StackLt.trichotomy (actNeg i s) (actNeg i t) with h1 | heq | h2
  · exact h1
  · have hs : s = t := by rw [← actPos_actNeg hi hvs, ← actPos_actNeg hi hvt, heq]
    subst hs; exact False.elim (StackLt.irrefl _ hlt)
  · have hback : StackLt t s := by
      have hp := actPos_strict_mono hi hvnt hvns h2
      rwa [actPos_actNeg hi hvt, actPos_actNeg hi hvs] at hp
    exact False.elim (StackLt.asymm hlt hback)

inductive Letter where
  | pos (e : Nat)
  | neg (e : Nat)
  deriving DecidableEq, Repr

def Letter.idx : Letter → Nat
  | .pos e => e
  | .neg e => e

def Letter.isValid (a : Letter) : Prop := 0 < a.idx

instance (a : Letter) : Decidable a.isValid :=
  inferInstanceAs (Decidable (0 < a.idx))

def invLetter : Letter → Letter
  | .pos e => .neg e
  | .neg e => .pos e

def actLetter : Letter → List Nat → List Nat
  | .pos e, s => actPos e s
  | .neg e, s => actNeg e s

def ValidWord (w : List Letter) : Prop := ∀ a ∈ w, a.isValid

def evalWord : List Letter → List Nat → List Nat
  | [], s => s
  | a :: ws, s => evalWord ws (actLetter a s)

def invWord (w : List Letter) : List Letter :=
  (w.map invLetter).reverse

def FreelyReduced : List Letter → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ invLetter b ∧ FreelyReduced (b :: rest)

def repeatWord : Nat → List Letter → List Letter
  | 0, _ => []
  | n + 1, w => w ++ repeatWord n w

theorem actLetter_valid {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actLetter a s) := by
  cases a with | pos e => exact actPos_valid ha hv | neg e => exact actNeg_valid ha hv

theorem actLetter_strict_mono {a : Letter} (ha : a.isValid) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actLetter a s) (actLetter a t) := by
  cases a with
  | pos e => exact actPos_strict_mono ha hvs hvt hlt
  | neg e => exact actNeg_strict_mono ha hvs hvt hlt

theorem actLetter_inv_left {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    actLetter (invLetter a) (actLetter a s) = s := by
  cases a with | pos e => exact actNeg_actPos ha hv | neg e => exact actPos_actNeg ha hv

theorem evalWord_append (u v : List Letter) (s : List Nat) :
    evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a us ih => exact ih (actLetter a s)

theorem validWord_append {u v : List Letter} (hu : ValidWord u) (hv : ValidWord v) :
    ValidWord (u ++ v) := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact hu a h1
  · exact hv a h2

theorem validWord_repeat {n : Nat} {w : List Letter} (hw : ValidWord w) :
    ValidWord (repeatWord n w) := by
  induction n with
  | zero => intro a ha; exact nomatch ha
  | succ k ih => exact validWord_append hw ih

theorem invWord_valid {w : List Letter} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro a ha
  unfold invWord at ha
  rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  have hbv := hw b hb
  cases b <;> exact hbv

theorem invWord_invWord (w : List Letter) : invWord (invWord w) = w := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : invLetter ∘ invLetter = id := by funext a; cases a <;> rfl
  rw [hid, List.map_id]

theorem invWord_append (u v : List Letter) : invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.map_append, List.reverse_append]

theorem evalWord_valid {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    ValidStack (evalWord w s) := by
  induction w generalizing s with
  | nil => exact hv
  | cons a ws ih =>
      exact ih (fun b hb => hw b (by simp [hb])) (actLetter_valid (hw a (by simp)) hv)

theorem evalWord_inv_left {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    evalWord (invWord w) (evalWord w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hinv : invWord (a :: ws) = invWord ws ++ [invLetter a] := by
        simp only [invWord, List.map_cons, List.reverse_cons]
      rw [hinv, evalWord_append]
      simp only [evalWord]
      rw [ih hws (actLetter_valid ha hv), actLetter_inv_left ha hv]

theorem evalWord_inv_right {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    evalWord w (evalWord (invWord w) s) = s := by
  have h1 := evalWord_inv_left (invWord_valid hw) hv
  rwa [invWord_invWord] at h1

theorem evalWord_strict_mono {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (evalWord w s) (evalWord w t) := by
  induction w generalizing s t with
  | nil => exact hlt
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      exact ih hws (actLetter_valid ha hvs) (actLetter_valid ha hvt)
        (actLetter_strict_mono ha hvs hvt hlt)

theorem evalWord_mono_le {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hle : StackLe s t) :
    StackLe (evalWord w s) (evalWord w t) := by
  rcases hle with hlt | rfl
  · exact Or.inl (evalWord_strict_mono hw hvs hvt hlt)
  · exact Or.inr rfl

theorem repeatWord_add (a b : Nat) (w : List Letter) :
    repeatWord (a + b) w = repeatWord a w ++ repeatWord b w := by
  induction a with
  | zero => simp [repeatWord]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [repeatWord, ih, List.append_assoc]

theorem evalWord_repeat_add (a b : Nat) (w : List Letter) (s : List Nat) :
    evalWord (repeatWord (a + b) w) s = evalWord (repeatWord b w) (evalWord (repeatWord a w) s) := by
  rw [repeatWord_add, evalWord_append]

theorem freelyReduced_append_of_boundary : ∀ {u v : List Letter} {a b : Letter},
    FreelyReduced u → FreelyReduced v →
    (u = [] ∨ u.getLast? = some a) →
    (v = [] ∨ v.head? = some b) →
    a ≠ invLetter b →
    FreelyReduced (u ++ v)
  | [], _, _, _, _, hv, _, _, _ => hv
  | [x], [], _, _, _, _, _, _, _ => trivial
  | [x], y :: ys, a, b, _, hv, hu, hv_h, hab => by
      simp only [List.cons_append, List.nil_append, FreelyReduced]
      have hx : x = a := by
        rcases hu with h | h
        · cases h
        · simp [List.getLast?] at h; exact h
      have hy : y = b := by
        rcases hv_h with h | h
        · cases h
        · simp at h; exact h
      subst hx; subst hy
      exact ⟨hab, hv⟩
  | x :: y :: xs, v, a, b, hu_r, hv, hu_l, hv_h, hab => by
      simp only [List.cons_append, FreelyReduced] at hu_r ⊢
      refine ⟨hu_r.1, freelyReduced_append_of_boundary hu_r.2 hv ?_ hv_h hab⟩
      right
      rcases hu_l with h | h
      · cases h
      · simpa [List.getLast?] using h


/-! ============================================================================
    SECTION 2: Gate 1 (`RangeTable` / `W_ext` / `V_dag`) & Unconditional
               `PrefixAlt/Rank.md` High-Ray Reuse Soundness
    ============================================================================ -/

/-- Exact finite-list deduplication preserving membership (pure Init). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if x ∈ rest then rest else x :: rest

theorem dedupList_nodup {α : Type} [DecidableEq α] : ∀ l : List α, (dedupList l).Nodup
  | [] => .nil
  | x :: xs => by
      simp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; exact dedupList_nodup xs
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, dedupList_nodup xs⟩

theorem mem_dedupList {α : Type} [DecidableEq α] : ∀ {l : List α} {y : α},
    y ∈ dedupList l ↔ y ∈ l
  | [], _ => by simp [dedupList]
  | x :: xs, y => by
      simp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte, List.mem_cons]
        rw [mem_dedupList]
        constructor
        · exact Or.inr
        · rintro (rfl | hm)
          · exact mem_dedupList.mp hx
          · exact hm
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupList]

theorem dedupList_length_le {α : Type} [DecidableEq α] : ∀ l : List α, (dedupList l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [dedupList, List.length_cons]
      have ih := dedupList_length_le xs
      split <;> simp <;> omega

private theorem nodup_erase_length {α : Type} [DecidableEq α] : ∀ (l : List α) (a : α),
    a ∈ l → (l.erase a).length + 1 = l.length
  | [], _, ha => nomatch ha
  | b :: l, a, ha => by
      by_cases hab : b = a
      · subst hab; simp [List.erase]
      · have hne : (b == a) = false := beq_false_of_ne hab
        simp only [List.erase, hne, List.length_cons]
        have ha' : a ∈ l := by
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hm
          · exact False.elim (hab rfl)
          · exact hm
        have ih := nodup_erase_length l a ha'
        omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] : ∀ {l : List α} {a x : α},
    x ∈ l → x ≠ a → x ∈ l.erase a
  | [], _, _, hx, _ => nomatch hx
  | b :: l, a, x, hx, hxa => by
      by_cases hba : b = a
      · subst hba
        simp only [List.erase, beq_self_eq_true]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact False.elim (hxa rfl)
        · exact hm
      · have hne : (b == a) = false := beq_false_of_ne hba
        simp only [List.erase, hne, List.mem_cons]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (mem_erase_of_ne hm hxa)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] : ∀ (l1 l2 : List α),
    l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha2 : a ∈ l2 := hsub a (by simp)
      have hsub' : ∀ x, x ∈ l1 → x ∈ l2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact mem_erase_of_ne (hsub x (by simp [hx])) hxa
      have ih := nodup_length_le_of_subset l1 (l2.erase a) hnd.2 hsub'
      have hel := nodup_erase_length l2 a ha2
      simp only [List.length_cons]
      omega

theorem nodup_nat_lt_length_le (M : Nat) (l : List Nat) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < M) : l.length ≤ M := by
  have hsub : ∀ x, x ∈ l → x ∈ List.range M := fun x hx => List.mem_range.mpr (hlt x hx)
  have h := nodup_length_le_of_subset l (List.range M) hnd hsub
  rwa [List.length_range] at h

private def mapFinVals : ∀ {M N : Nat}, (Fin M → Fin N) → List Nat
  | 0, _, _ => []
  | m + 1, _, f => (f ⟨m, Nat.lt_succ_self m⟩).1 :: mapFinVals (fun i : Fin m => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private theorem mapFinVals_mem : ∀ {M N : Nat} (g : Fin M → Fin N) (x : Nat),
    x ∈ mapFinVals g → ∃ i : Fin M, x = (g i).1
  | 0, _, _, _, hx => nomatch hx
  | m + 1, _, g, x, hx => by
      simp only [mapFinVals, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
      · rcases mapFinVals_mem (fun i : Fin m => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) x htl with ⟨i, hi⟩
        exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩

private theorem mapFinVals_props : ∀ {M N : Nat} (f : Fin M → Fin N),
    (∀ i j : Fin M, f i = f j → i = j) →
    (mapFinVals f).length = M ∧ (mapFinVals f).Nodup ∧ ∀ x ∈ mapFinVals f, x < N
  | 0, _, _, _ => ⟨rfl, .nil, fun _ h => nomatch h⟩
  | m + 1, N, f, hinj => by
      let f' : Fin m → Fin N := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hinj' : ∀ i j : Fin m, f' i = f' j → i = j := by
        intro i j hij
        have h := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hij
        have hv : i.1 = j.1 := congrArg (fun x : Fin (m + 1) => x.1) h
        exact Fin.ext hv
      have ih := mapFinVals_props f' hinj'
      refine ⟨by simp [mapFinVals, f', ih.1], ?_, ?_⟩
      · simp only [mapFinVals, List.nodup_cons]
        refine ⟨fun hm => ?_, ih.2.1⟩
        rcases mapFinVals_mem f' _ hm with ⟨i, hi⟩
        have heq := hinj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (Fin.ext hi)
        have hval : m = i.1 := congrArg Fin.val heq
        exact Nat.ne_of_gt i.2 hval
      · intro x hx
        simp only [mapFinVals, List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact (f ⟨m, Nat.lt_succ_self m⟩).2
        · exact ih.2.2 x htl

theorem nodup_fin_injective_le {M N : Nat} (f : Fin M → Fin N)
    (hinj : ∀ i j : Fin M, f i = f j → i = j) : M ≤ N := by
  have hp := mapFinVals_props f hinj
  have hlen := nodup_nat_lt_length_le N (mapFinVals f) hp.2.1 hp.2.2
  omega

/-- Fiber pigeonhole bound: if `(f x, g x)` is duplicate-free on `l` and `g x < M`,
    then `l.length <= M * (dedupList (l.map f)).length`. -/
theorem fiber_pigeonhole_bound {α β : Type} [DecidableEq β]
    (f : α → β) (g : α → Nat) (M : Nat) (l : List α)
    (hnd : (l.map fun x => (f x, g x)).Nodup)
    (hlt : ∀ x ∈ l, g x < M) :
    l.length ≤ M * (dedupList (l.map f)).length := by
  have hfiber : ∀ k : β, (l.filter fun x => decide (f x = k)).length ≤ M := by
    intro k
    have hnd_g : ((l.filter fun x => decide (f x = k)).map g).Nodup := by
      clear hlt
      induction l with
      | nil => exact .nil
      | cons a tl ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hfk : f a = k
          · simp only [hfk, decide_true, ↓reduceIte, List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hgb⟩
            rcases List.mem_filter.mp hb with ⟨hbtl, hfb⟩
            have hfb' : f b = k := of_decide_eq_true hfb
            exact hnd.1 (List.mem_map.mpr ⟨b, hbtl, by rw [hfb', hfk, hgb]⟩)
          · simp only [hfk, decide_false]; exact ih hnd.2
    have hlt_g : ∀ y ∈ (l.filter fun x => decide (f x = k)).map g, y < M := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hlt x (List.mem_filter.mp hx).1
    have hlen := nodup_nat_lt_length_le M _ hnd_g hlt_g
    rwa [List.length_map] at hlen
  have hpart : ∀ (ks : List β) (xs : List α), ks.Nodup →
      (∀ x ∈ xs, f x ∈ ks) →
      (∀ k ∈ ks, (xs.filter fun x => decide (f x = k)).length ≤ M) →
      xs.length ≤ M * ks.length := by
    intro ks
    induction ks with
    | nil =>
        intro xs _ hall _
        cases xs with
        | nil => exact Nat.le_refl 0
        | cons a _ => exact False.elim (List.not_mem_nil (hall a (by simp)))
    | cons k ktl ih =>
        intro xs hnd_k hall hfib
        rw [List.nodup_cons] at hnd_k
        let xsK := xs.filter (fun x => decide (f x = k))
        let xsRest := xs.filter (fun x => !decide (f x = k))
        have hsplit : xs.length = xsK.length + xsRest.length := by
          clear ih hnd_k hall hfib
          induction xs with
          | nil => rfl
          | cons a tl iha =>
              dsimp only [xsK, xsRest] at iha ⊢
              simp only [List.filter_cons]
              cases decide (f a = k) <;> simp <;> omega
        have hallRest : ∀ x ∈ xsRest, f x ∈ ktl := by
          intro x hx
          rcases List.mem_filter.mp hx with ⟨hm, hne⟩
          rcases List.mem_cons.mp (hall x hm) with heq | hmem
          · rw [heq] at hne; simp at hne
          · exact hmem
        have hfibRest : ∀ k' ∈ ktl, (xsRest.filter fun x => decide (f x = k')).length ≤ M := by
          intro k' hk'
          have hsub : (xsRest.filter fun x => decide (f x = k')).length ≤
              (xs.filter fun x => decide (f x = k')).length := by
            dsimp only [xsRest]
            clear ih hnd_k hall hfib hallRest hsplit xsK xsRest
            induction xs with
            | nil => exact Nat.le_refl 0
            | cons a tl iha =>
                simp only [List.filter_cons]
                cases h1 : decide (f a = k) <;> cases h2 : decide (f a = k') <;>
                  simp only [h2, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                    List.filter_cons, List.length_cons] <;> omega
          exact Nat.le_trans hsub (hfib k' (List.mem_cons_of_mem k hk'))
        have hK := hfib k (by simp)
        have hR := ih xsRest hnd_k.2 hallRest hfibRest
        dsimp only [xsK, xsRest] at hsplit hR
        rw [hsplit, List.length_cons, Nat.mul_succ]; omega
  exact hpart (dedupList (l.map f)) l (dedupList_nodup _)
    (fun x hx => mem_dedupList.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    (fun k _ => hfiber k)

/-- A concrete RangeTable record `(p, lo, hi, q, isRP)`:
    matches any stack `p ++ x` whose next symbol after `p` lies in `[lo, hi]`
    (where sentinel `d + 1` represents empty tail), replacing prefix `p` with `q`. -/
structure RangeRec where
  p : List Nat
  lo : Nat
  hi : Nat
  q : List Nat
  isRP : Bool
  deriving DecidableEq, Repr

abbrev RangeTable := List RangeRec

def RangeRec.extKey (r : RangeRec) : List Nat × Nat := (r.p, r.lo)

/-- Next guard symbol after consuming prefix `p` from stack `s` (`d + 1` = empty sentinel). -/
def nextGuardAfter (d : Nat) (p s : List Nat) : Option Nat :=
  if p.length ≤ s.length ∧ s.take p.length = p then
    match s.drop p.length with
    | [] => some (d + 1)
    | c :: _ => some c
  else none

def RangeRec.matchesStack (d : Nat) (r : RangeRec) (s : List Nat) : Prop :=
  ∃ g, nextGuardAfter d r.p s = some g ∧ r.lo ≤ g ∧ g ≤ r.hi

def RangeRec.applyStack (r : RangeRec) (s : List Nat) : List Nat :=
  r.q ++ s.drop r.p.length

/-- Valid stack with all symbols bounded by alphabet size `d` (so `d + 1` is a fresh sentinel). -/
def ValidStackIn (d : Nat) (s : List Nat) : Prop :=
  ValidStack s ∧ ∀ c ∈ s, c ≤ d

/-- Semantic soundness of a RangeTable `T` for word `w` on valid stacks over `{0..d}`:
    every matching record executes exact `evalWord w s`. -/
def RangeTableSoundFor (d : Nat) (w : List Letter) (T : RangeTable) : Prop :=
  ∀ r ∈ T, ∀ s, ValidStackIn d s → r.matchesStack d s → r.applyStack s = evalWord w s

/-- Exact RangeTable metrics matching `boss1_dual_gate_redteam.py` & `48A`. -/
def W_range (T : RangeTable) : Nat := T.length
def W_ext (T : RangeTable) : Nat := (dedupList (T.map RangeRec.extKey)).length
def V_dag (T : RangeTable) : Nat := (T.filter RangeRec.isRP).length
def W_ext_rp (T : RangeTable) : Nat := (dedupList ((T.filter RangeRec.isRP).map RangeRec.extKey)).length

/-- Well-formedness of a canonical RangeTable over alphabet `{0..d, sentinel}` (size `d + 2`):
    bounds lie in `0..d+1`, each `(p, lo, hi)` is unique, and non-RP records have empty `p` or pure guard. -/
structure WFRangeTable (d : Nat) (T : RangeTable) : Prop where
  hLo : ∀ r ∈ T, r.lo < d + 2
  hHi : ∀ r ∈ T, r.hi < d + 2
  hUniq : (T.map fun r => (r.extKey, r.hi)).Nodup
  hNoRP_p : ∀ r ∈ T, r.isRP = false → r.p = []

private theorem nodup_map_filter {α β : Type} {f : α → β} {p : α → Bool} {l : List α}
    (h : (l.map f).Nodup) : ((l.filter p).map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a tl ih =>
      rw [List.map_cons, List.nodup_cons] at h
      simp only [List.filter_cons]
      split
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
        exact h.1 (List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, hfb⟩)
      · exact ih h.2

/-- Exact RangeTable Width Bound 1: `W_ext T <= W_range T <= (d + 2) * W_ext T`. -/
theorem theorem_wrange_le_d_plus_2_mul_wext {d : Nat} {T : RangeTable} (hwf : WFRangeTable d T) :
    W_ext T ≤ W_range T ∧ W_range T ≤ (d + 2) * W_ext T := by
  constructor
  · unfold W_ext W_range
    exact Nat.le_trans (dedupList_length_le _) (by rw [List.length_map]; exact Nat.le_refl _)
  · unfold W_range W_ext
    exact fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) T hwf.hUniq hwf.hHi

private theorem filter_length_le_self {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: tl => by
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> have := filter_length_le_self p tl <;> omega

/-- Exact RangeTable Width Bound 2: `V_dag T <= (d+2)*W_ext_rp T` and `W_range T <= (d+2)^2 + V_dag T`. -/
theorem theorem_wrange_le_Bsq_plus_vdag {d : Nat} {T : RangeTable} (hwf : WFRangeTable d T) :
    V_dag T ≤ W_range T ∧
    V_dag T ≤ (d + 2) * W_ext_rp T ∧
    W_range T ≤ (d + 2) * (d + 2) + V_dag T ∧
    W_range T ≤ (d + 2) * (d + 2) + (d + 2) * W_ext_rp T := by
  let rp := T.filter RangeRec.isRP
  let base := T.filter (fun r => !r.isRP)
  have hsplit : T.length = base.length + rp.length := by
    clear hwf
    induction T with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [base, rp] at ih ⊢
        simp only [List.filter_cons]
        cases a.isRP <;> simp <;> omega
  have hV_le_W : V_dag T ≤ W_range T := filter_length_le_self _ T
  have hV_le_rp : V_dag T ≤ (d + 2) * W_ext_rp T :=
    fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) rp
      (nodup_map_filter hwf.hUniq) (fun r hr => hwf.hHi r (List.mem_filter.mp hr).1)
  have hBase_le : base.length ≤ (d + 2) * (d + 2) := by
    have h1 := fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) base
      (nodup_map_filter hwf.hUniq) (fun r hr => hwf.hHi r (List.mem_filter.mp hr).1)
    have hkeys : (dedupList (base.map RangeRec.extKey)).length ≤ d + 2 := by
      have hp_nil : ∀ k ∈ dedupList (base.map RangeRec.extKey), k.1 = [] := by
        intro k hk
        rcases List.mem_map.mp (mem_dedupList.mp hk) with ⟨r, hr, rfl⟩
        rcases List.mem_filter.mp hr with ⟨hrT, hnrp⟩
        have hfalse : r.isRP = false := by cases h : r.isRP <;> simp [h] at hnrp ⊢
        exact hwf.hNoRP_p r hrT hfalse
      have hnd_lo : ((dedupList (base.map RangeRec.extKey)).map Prod.snd).Nodup := by
        have hndK := dedupList_nodup (base.map RangeRec.extKey)
        have hgen : ∀ (ks : List (List Nat × Nat)), ks.Nodup → (∀ k ∈ ks, k.1 = []) →
            (ks.map Prod.snd).Nodup := by
          intro ks; induction ks with
          | nil => intro _ _; exact .nil
          | cons k ktl ih =>
              intro hnd' hp'
              rw [List.nodup_cons] at hnd'
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd'.2 (fun k' hk' => hp' k' (by simp [hk']))⟩
              rcases List.mem_map.mp hm with ⟨k', hk', hsnd⟩
              have hk1 := hp' k (by simp)
              have hk'1 := hp' k' (by simp [hk'])
              have heq : k' = k := by
                cases k; cases k'; dsimp only at hk1 hk'1 hsnd; rw [hk1, hk'1, hsnd]
              exact hnd'.1 (heq ▸ hk')
        exact hgen _ hndK hp_nil
      have hlt_lo : ∀ x ∈ (dedupList (base.map RangeRec.extKey)).map Prod.snd, x < d + 2 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
        rcases List.mem_map.mp (mem_dedupList.mp hk) with ⟨r, hr, rfl⟩
        exact hwf.hLo r (List.mem_filter.mp hr).1
      have hlen := nodup_nat_lt_length_le (d + 2) _ hnd_lo hlt_lo
      rwa [List.length_map] at hlen
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (d + 2) hkeys)
  refine ⟨hV_le_W, hV_le_rp, ?_, ?_⟩
  · unfold W_range V_dag; dsimp only [rp] at hsplit; omega
  · unfold W_range; unfold V_dag at hV_le_rp; dsimp only [rp] at hsplit; omega

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def K_range (Ts : List RangeTable) : Nat := sumList (Ts.map W_range)
def sum_W_ext (Ts : List RangeTable) : Nat := sumList (Ts.map W_ext)
def V_dag_sum (Ts : List RangeTable) : Nat := sumList (Ts.map V_dag)

theorem theorem_krange_aggregate_bounds {d : Nat} (Ts : List RangeTable)
    (hwf : ∀ T ∈ Ts, WFRangeTable d T) :
    K_range Ts ≤ (d + 2) * sum_W_ext Ts ∧
    K_range Ts ≤ Ts.length * ((d + 2) * (d + 2)) + V_dag_sum Ts := by
  induction Ts with
  | nil => simp [K_range, sum_W_ext, V_dag_sum, sumList]
  | cons T rest ih =>
      have hT := hwf T (by simp)
      have hR := ih (fun T' hT' => hwf T' (by simp [hT']))
      have h1 := (theorem_wrange_le_d_plus_2_mul_wext hT).2
      have h2 := (theorem_wrange_le_Bsq_plus_vdag hT).2.2.1
      simp only [K_range, sum_W_ext, V_dag_sum, List.map_cons, sumList, List.length_cons] at hR ⊢
      constructor
      · rw [Nat.mul_add]; omega
      · rw [Nat.succ_mul]; omega

-- 2B. Unconditional `PrefixAlt/Rank.md` Online Alphabet Reuse High-Ray Soundness

def tau : List Nat → Nat
  | [] => 0
  | c :: _ => c

abbrev BoundFn := Nat × Nat

def evalBound (f : BoundFn) (h : Nat) : Nat :=
  if h < f.2 then f.1 else max f.1 h

def compBound (f g : BoundFn) : BoundFn :=
  (evalBound g f.1, max f.2 g.2)

def letterBound : Letter → BoundFn
  | .pos e => (e, 0)
  | .neg e => (0, e)

def wordBound : List Letter → BoundFn
  | [] => (0, 0)
  | a :: ws => compBound (letterBound a) (wordBound ws)

def allocRankBeta (w : List Letter) : Nat := evalBound (wordBound (invWord w)) 0 + 1
def allocRankLN (u : List Letter) : Nat := evalBound (wordBound u) 0 + 1

theorem evalBound_comp_exact (f g : BoundFn) (h : Nat) :
    evalBound (compBound f g) h = evalBound g (evalBound f h) := by
  unfold compBound evalBound
  by_cases h1 : h < max f.2 g.2 <;>
  by_cases h2 : h < f.2 <;>
  by_cases h3 : f.1 < g.2 <;>
  by_cases h4 : max f.1 h < g.2 <;>
  simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega

theorem actPos_tau_bound {e h : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s)
    (ht : tau s ≤ h) : tau (actPos e s) ≤ evalBound (e, 0) h := by
  unfold evalBound
  have hnot : ¬ h < 0 := Nat.not_lt_zero h
  simp only [hnot, ↓reduceIte]
  cases hv with
  | zero_end => simp only [actPos, tau]; exact Nat.le_max_left e h
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, he, ↓reduceIte, tau]; exact Nat.zero_le _
      | cons_zero _ => simp only [actPos, he, ↓reduceIte, tau]; exact Nat.zero_le _
      | @cons_pos_zero c _ _ =>
          simp only [actPos]; split
          · simp only [tau]; omega
          · split <;> simp only [tau] <;> omega
      | @cons_pos_pos c _ _ _ _ =>
          simp only [actPos]; split
          · simp only [tau]; omega
          · split <;> simp only [tau] <;> omega
  | @cons_pos_zero a _ _ =>
      simp only [tau] at ht; simp only [actPos]; split <;> simp only [tau] <;> omega
  | @cons_pos_pos a _ _ _ _ =>
      simp only [tau] at ht; simp only [actPos]; split <;> simp only [tau] <;> omega

theorem actNeg_tau_bound {e h : Nat} {s : List Nat} (hv : ValidStack s)
    (ht : tau s ≤ h) : tau (actNeg e s) ≤ evalBound (0, e) h := by
  unfold evalBound
  cases hv with
  | zero_end => simp only [actNeg, tau]; exact Nat.zero_le _
  | cons_zero _ => simp only [actNeg, tau]; exact Nat.zero_le _
  | @cons_pos_zero a u hvu =>
      simp only [tau] at ht; simp only [actNeg]
      by_cases h1 : e < a + 1
      · have hnot : ¬ h < e := by omega
        simp only [h1, hnot, ↓reduceIte, tau]; omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau]; exact Nat.zero_le _
        · simp only [h1, h2, ↓reduceIte]
          cases hvu with
          | zero_end => simp only [tau]; exact Nat.zero_le _
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end => simp only [Nat.not_lt_zero, ↓reduceIte, tau]; exact Nat.zero_le _
              | cons_zero _ => simp only [Nat.not_lt_zero, ↓reduceIte, tau]; exact Nat.zero_le _
              | @cons_pos_zero c _ _ =>
                  by_cases hc : e < c + 1 <;> simp only [hc, ↓reduceIte, tau] <;> exact Nat.zero_le _
              | @cons_pos_pos c _ _ _ _ =>
                  by_cases hc : e < c + 1 <;> simp only [hc, ↓reduceIte, tau] <;> exact Nat.zero_le _
  | @cons_pos_pos a k u hka _ =>
      simp only [tau] at ht; simp only [actNeg]
      by_cases h1 : e < a + 1
      · have hnot : ¬ h < e := by omega
        simp only [h1, hnot, ↓reduceIte, tau]; omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau]; exact Nat.zero_le _
        · have hnot : ¬ h < e := by omega
          simp only [h1, h2, hnot, ↓reduceIte, tau]; omega

theorem wordBound_sound {w : List Letter} (hw : ValidWord w) :
    ∀ {s : List Nat} {h : Nat}, ValidStack s → tau s ≤ h →
      tau (evalWord w s) ≤ evalBound (wordBound w) h := by
  induction w with
  | nil =>
      intro s h _ ht; simp only [evalWord, wordBound, evalBound]; split <;> omega
  | cons a ws ih =>
      intro s h hv ht
      simp only [evalWord, wordBound, evalBound_comp_exact]
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have ha_bd : tau (actLetter a s) ≤ evalBound (letterBound a) h := by
        cases a with
        | pos e => exact actPos_tau_bound ha hv ht
        | neg e => exact actNeg_tau_bound hv ht
      exact ih hws (actLetter_valid ha hv) ha_bd

/-- Unconditional `PrefixAlt/Rank.md` High-Ray Soundness Theorem:
    whenever `e > evalBound (wordBound w) 0`, appending `X_e^-1` after `w` shifts EVERY
    high-ray stack `y >= [0]` (`tau y = 0`) by exact `+1` (`0 :: evalWord w y`). -/
theorem theorem_rank_reuse_high_ray_sound {w : List Letter} (hw : ValidWord w) {e : Nat}
    (he : evalBound (wordBound w) 0 < e) {y : List Nat} (hv : ValidStack y) (hy : tau y = 0) :
    evalWord (w ++ [.neg e]) y = 0 :: evalWord w y := by
  rw [evalWord_append]
  have htau : tau (evalWord w y) < e :=
    Nat.lt_of_le_of_lt (wordBound_sound hw hv (Nat.le_of_eq hy)) he
  simp only [evalWord, actLetter]
  cases hwy : evalWord w y with
  | nil => exact False.elim (by have hve := evalWord_valid hw hv; rw [hwy] at hve; cases hve)
  | cons c rest =>
      rw [hwy] at htau
      cases c with
      | zero => rfl
      | succ k =>
          simp only [tau] at htau
          have h1 : ¬ e < k + 1 := by omega
          simp only [actNeg, h1, htau, ↓reduceIte]

def wordMaxIdx : List Letter → Nat
  | [] => 0
  | a :: ws => max a.idx (wordMaxIdx ws)

theorem evalBound_wordBound_le_maxIdx : ∀ (w : List Letter) (h : Nat),
    evalBound (wordBound w) h ≤ max (wordMaxIdx w) h
  | [], h => by simp [wordBound, wordMaxIdx, evalBound]
  | a :: ws, h => by
      simp only [wordBound, wordMaxIdx, evalBound_comp_exact]
      have ih := evalBound_wordBound_le_maxIdx ws (evalBound (letterBound a) h)
      have ha : evalBound (letterBound a) h ≤ max a.idx h := by
        cases a with
        | pos e => simp [letterBound, evalBound, Letter.idx]
        | neg e => simp [letterBound, evalBound, Letter.idx]; split <;> omega
      omega

/-- Rank allocation never exceeds `maxIdx + 1`. -/
theorem allocRank_le_maxIdx_succ (w : List Letter) :
    evalBound (wordBound w) 0 + 1 ≤ wordMaxIdx w + 1 := by
  have h := evalBound_wordBound_le_maxIdx w 0
  omega


/-! ============================================================================
    SECTION 3: Gate 2 (`truncZeros g`, `CutChain g`, `WordSLPRule`, `4^g` Bound)
    ============================================================================ -/

def truncZeros : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | g + 1, 0 :: rest => 0 :: truncZeros g rest
  | g + 1, (h + 1) :: rest => (h + 1) :: truncZeros (g + 1) rest

theorem truncZeros_le : ∀ (g : Nat) (s : List Nat), StackLe (truncZeros g s) s
  | 0, [] => Or.inr rfl
  | 0, a :: t => Or.inl (.nil_cons a t)
  | _ + 1, [] => Or.inr rfl
  | g + 1, 0 :: rest => by
      rcases truncZeros_le g rest with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg (0 :: ·) heq)
  | g + 1, (h + 1) :: rest => by
      rcases truncZeros_le (g + 1) rest with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg ((h + 1) :: ·) heq)

theorem truncZeros_valid : ∀ (g : Nat) {s : List Nat}, 0 < g → ValidStack s → ValidStack (truncZeros g s)
  | 0, _, hg, _ => False.elim (Nat.lt_irrefl 0 hg)
  | 1, [0], _, .zero_end => .zero_end
  | g + 2, [0], _, .zero_end => .zero_end
  | 1, 0 :: _, _, .cons_zero _ => by simp only [truncZeros]; exact .zero_end
  | g + 2, 0 :: t, _, .cons_zero hvt => .cons_zero (truncZeros_valid (g + 1) (Nat.succ_pos g) hvt)
  | g + 1, (h + 1) :: 0 :: s, _, .cons_pos_zero hvs => by
      cases g with
      | zero => simp only [truncZeros]; exact .cons_pos_zero .zero_end
      | succ g' =>
          change ValidStack ((h + 1) :: 0 :: truncZeros (g' + 1) s)
          cases hvs with
          | zero_end => exact .cons_pos_zero .zero_end
          | cons_zero hvs' =>
              exact .cons_pos_zero (.cons_zero (truncZeros_valid (g' + 1) (Nat.succ_pos g') hvs'))
  | g + 1, (h + 1) :: (k + 1) :: s, hg, .cons_pos_pos hkh hvs =>
      .cons_pos_pos hkh (truncZeros_valid (g + 1) hg hvs)

theorem truncZeros_mono_g : ∀ {g1 g2 : Nat} (s : List Nat), g1 ≤ g2 →
    StackLe (truncZeros g1 s) (truncZeros g2 s)
  | 0, _, s, _ => by
      simp only [truncZeros]
      cases h : truncZeros _ s with
      | nil => exact Or.inr rfl
      | cons a t => exact Or.inl (.nil_cons a t)
  | _ + 1, 0, _, hle => False.elim (by omega)
  | _ + 1, _ + 1, [], _ => Or.inr rfl
  | g1 + 1, g2 + 1, 0 :: rest, hle => by
      rcases truncZeros_mono_g rest (by omega : g1 ≤ g2) with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg (0 :: ·) heq)
  | g1 + 1, g2 + 1, (h + 1) :: rest, hle => by
      rcases truncZeros_mono_g rest hle with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg ((h + 1) :: ·) heq)

def IsMonoEnd {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, i.1 ≤ j.1 → (f i).1 ≤ (f j).1

theorem isMonoEnd_id (n : Nat) : IsMonoEnd (fun x : Fin n => x) := fun _ _ h => h

theorem isMonoEnd_comp {n : Nat} {f g : Fin n → Fin n}
    (hf : IsMonoEnd f) (hg : IsMonoEnd g) : IsMonoEnd (fun x => g (f x)) :=
  fun _ _ h => hg _ _ (hf _ _ h)

abbrev CutState (g : Nat) := Fin (g + 1)

/-- Ordered finite `g`-cut chain automaton (`48C` Gate 2). -/
structure CutChain (g : Nat) where
  anchor : CutState g → List Nat
  anchor_valid : ∀ i, ValidStack (anchor i)
  anchor_strict_mono : ∀ i j : CutState g, i.1 < j.1 → StackLt (anchor i) (anchor j)
  zeroIdx : CutState g
  anchor_zero : anchor zeroIdx = [0]
  stepCut : Letter → CutState g → CutState g
  stepCut_mono : ∀ a, a.isValid → IsMonoEnd (stepCut a)
  stepCut_lower : ∀ a, a.isValid → ∀ i : CutState g,
    StackLe (anchor (stepCut a i)) (actLetter a (anchor i))

def evalCutWord {g : Nat} (C : CutChain g) : List Letter → CutState g → CutState g
  | [], x => x
  | a :: ws, x => evalCutWord C ws (C.stepCut a x)

theorem evalCutWord_append {g : Nat} (C : CutChain g) (u v : List Letter) (x : CutState g) :
    evalCutWord C (u ++ v) x = evalCutWord C v (evalCutWord C u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a us ih => exact ih (C.stepCut a x)

theorem evalCutWord_mono {g : Nat} (C : CutChain g) {w : List Letter} (hw : ValidWord w) :
    IsMonoEnd (evalCutWord C w) := by
  induction w with
  | nil => exact isMonoEnd_id (g + 1)
  | cons a ws ih =>
      intro i j hij
      exact ih (fun b hb => hw b (by simp [hb])) _ _ (C.stepCut_mono a (hw a (by simp)) i j hij)

theorem evalCutWord_lower {g : Nat} (C : CutChain g) {w : List Letter} (hw : ValidWord w) :
    ∀ x : CutState g, StackLe (C.anchor (evalCutWord C w x)) (evalWord w (C.anchor x)) := by
  induction w with
  | nil => intro x; exact StackLe.refl _
  | cons a ws ih =>
      intro x
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have h1 := C.stepCut_lower a ha x
      have h2 := ih hws (C.stepCut a x)
      have h3 := evalWord_mono_le hws (C.anchor_valid _) (actLetter_valid ha (C.anchor_valid x)) h1
      exact StackLe.trans h2 h3

/-- `CutChain g` certifies a positive word `w` iff `zeroIdx < evalCutWord C w zeroIdx`. -/
def CutChain.certifies {g : Nat} (C : CutChain g) (w : List Letter) : Prop :=
  C.zeroIdx.1 < (evalCutWord C w C.zeroIdx).1

/-- Acyclic Word-SLP Grammar (straight-line word DAG). -/
inductive WordSLPRule where
  | lit (a : Letter)
  | cat (i j : Nat)
  deriving DecidableEq, Repr

def WordRuleWF (idx : Nat) : WordSLPRule → Prop
  | .lit a => a.isValid
  | .cat i j => i < idx ∧ j < idx

instance (idx : Nat) (r : WordSLPRule) : Decidable (WordRuleWF idx r) := by
  cases r with
  | lit a => exact inferInstanceAs (Decidable a.isValid)
  | cat i j => exact inferInstanceAs (Decidable (i < idx ∧ j < idx))

def WordSLPWF (G : List WordSLPRule) : Prop :=
  ∀ idx (h : idx < G.length), WordRuleWF idx G[idx]

def expandSLP (G : List WordSLPRule) (idx : Nat) : List Letter :=
  match G[idx]? with
  | none => []
  | some (.lit a) => [a]
  | some (.cat i j) =>
      if _ : i < idx ∧ j < idx then expandSLP G i ++ expandSLP G j
      else []
termination_by idx

def phiSLP {g : Nat} (C : CutChain g) (G : List WordSLPRule) (idx : Nat) : CutState g → CutState g :=
  match G[idx]? with
  | none => fun x => x
  | some (.lit a) => C.stepCut a
  | some (.cat i j) =>
      if _ : i < idx ∧ j < idx then fun x => phiSLP C G j (phiSLP C G i x)
      else fun x => x
termination_by idx

theorem expandSLP_valid (G : List WordSLPRule) (hwf : WordSLPWF G) :
    ∀ idx, ValidWord (expandSLP G idx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      unfold expandSLP
      cases hget : G[n]? with
      | none => intro a ha; exact nomatch ha
      | some r =>
          have hlt_len : n < G.length := by
            by_cases h : n < G.length
            · exact h
            · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have hwf_r : WordRuleWF n r := by
            have h1 := hwf n hlt_len
            have h2 : G[n]? = some G[n] := List.getElem?_eq_getElem hlt_len
            rw [h2] at hget; injection hget with hEq; subst hEq; exact h1
          cases r with
          | lit a => intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact hwf_r
          | cat i j =>
              dsimp only
              by_cases hlt : i < n ∧ j < n
              · rw [dif_pos hlt]; exact validWord_append (ih i hlt.1) (ih j hlt.2)
              · rw [dif_neg hlt]; intro a ha; exact nomatch ha

theorem phiSLP_eq_evalCutWord {g : Nat} (C : CutChain g) (G : List WordSLPRule) :
    ∀ idx x, phiSLP C G idx x = evalCutWord C (expandSLP G idx) x := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      intro x
      unfold phiSLP expandSLP
      cases hget : G[n]? with
      | none => rfl
      | some r =>
          cases r with
          | lit a => rfl
          | cat i j =>
              dsimp only
              by_cases hlt : i < n ∧ j < n
              · rw [dif_pos hlt, dif_pos hlt, evalCutWord_append, ih i hlt.1 x, ih j hlt.2]
              · rw [dif_neg hlt, dif_neg hlt]; rfl

theorem phiSLP_mono {g : Nat} (C : CutChain g) (G : List WordSLPRule) (hwf : WordSLPWF G)
    (idx : Nat) : IsMonoEnd (phiSLP C G idx) := by
  intro i j hij
  rw [phiSLP_eq_evalCutWord, phiSLP_eq_evalCutWord]
  exact evalCutWord_mono C (expandSLP_valid G hwf idx) i j hij

def cutTransferDecide {g : Nat} (C : CutChain g)
    (phiFwd phiBwd : CutState g → CutState g) : Option TriSign :=
  let f := phiFwd C.zeroIdx
  let b := phiBwd C.zeroIdx
  if C.zeroIdx.1 < f.1 then some .gt
  else if C.zeroIdx.1 < b.1 then some .lt
  else if C.zeroIdx.1 ≤ f.1 && C.zeroIdx.1 ≤ b.1 then some .eq
  else none

/-- Soundness of bidirectional `OrderCut` trichotomy on any `CutChain g`. -/
theorem theorem_cutChain_trichotomy_exact {g : Nat} (C : CutChain g) {w : List Letter}
    (hw : ValidWord w) :
    ¬ (C.zeroIdx.1 < (evalCutWord C w C.zeroIdx).1 ∧
       C.zeroIdx.1 < (evalCutWord C (invWord w) C.zeroIdx).1) ∧
    (∀ s : TriSign,
      cutTransferDecide C (evalCutWord C w) (evalCutWord C (invWord w)) = some s →
      cmpStack (evalWord w [0]) [0] = s) := by
  have hlowF : StackLe (C.anchor (evalCutWord C w C.zeroIdx)) (evalWord w [0]) := by
    have h := evalCutWord_lower C hw C.zeroIdx; rwa [C.anchor_zero] at h
  have hlowB : StackLe (C.anchor (evalCutWord C (invWord w) C.zeroIdx)) (evalWord (invWord w) [0]) := by
    have h := evalCutWord_lower C (invWord_valid hw) C.zeroIdx; rwa [C.anchor_zero] at h
  have hV_iw : ValidStack (evalWord (invWord w) [0]) := evalWord_valid (invWord_valid hw) .zero_end
  have h_gt : C.zeroIdx.1 < (evalCutWord C w C.zeroIdx).1 → StackLt [0] (evalWord w [0]) := by
    intro hlt
    have h1 : StackLt [0] (C.anchor (evalCutWord C w C.zeroIdx)) := by
      rw [← C.anchor_zero]; exact C.anchor_strict_mono _ _ hlt
    exact StackLt.trans_le h1 hlowF
  have h_lt : C.zeroIdx.1 < (evalCutWord C (invWord w) C.zeroIdx).1 → StackLt (evalWord w [0]) [0] := by
    intro hlt
    have h1 : StackLt [0] (C.anchor (evalCutWord C (invWord w) C.zeroIdx)) := by
      rw [← C.anchor_zero]; exact C.anchor_strict_mono _ _ hlt
    have h2 : StackLt [0] (evalWord (invWord w) [0]) := StackLt.trans_le h1 hlowB
    have hback := evalWord_strict_mono hw .zero_end hV_iw h2
    rwa [evalWord_inv_right hw .zero_end] at hback
  have h_ge : C.zeroIdx.1 ≤ (evalCutWord C w C.zeroIdx).1 → StackLe [0] (evalWord w [0]) := by
    intro hle
    by_cases hlt : C.zeroIdx.1 < (evalCutWord C w C.zeroIdx).1
    · exact Or.inl (h_gt hlt)
    · have heq : evalCutWord C w C.zeroIdx = C.zeroIdx := Fin.ext (by omega)
      rw [heq, C.anchor_zero] at hlowF; exact hlowF
  have h_le : C.zeroIdx.1 ≤ (evalCutWord C (invWord w) C.zeroIdx).1 → StackLe (evalWord w [0]) [0] := by
    intro hle
    by_cases hlt : C.zeroIdx.1 < (evalCutWord C (invWord w) C.zeroIdx).1
    · exact Or.inl (h_lt hlt)
    · have heq : evalCutWord C (invWord w) C.zeroIdx = C.zeroIdx := Fin.ext (by omega)
      rw [heq, C.anchor_zero] at hlowB
      have hback := evalWord_mono_le hw .zero_end hV_iw hlowB
      rwa [evalWord_inv_right hw .zero_end] at hback
  refine ⟨fun ⟨hf, hb⟩ => StackLt.asymm (h_gt hf) (h_lt hb), ?_⟩
  intro s hdec
  unfold cutTransferDecide at hdec
  dsimp only at hdec
  by_cases hf : C.zeroIdx.1 < (evalCutWord C w C.zeroIdx).1
  · simp only [hf, ↓reduceIte] at hdec; injection hdec with hs; subst hs
    exact (cmpStack_spec _ _).2.2.mpr (h_gt hf)
  · simp only [hf, ↓reduceIte] at hdec
    by_cases hb : C.zeroIdx.1 < (evalCutWord C (invWord w) C.zeroIdx).1
    · simp only [hb, ↓reduceIte] at hdec; injection hdec with hs; subst hs
      exact (cmpStack_spec _ _).1.mpr (h_lt hb)
    · simp only [hb, ↓reduceIte] at hdec
      by_cases hboth : C.zeroIdx.1 ≤ (evalCutWord C w C.zeroIdx).1 ∧
                       C.zeroIdx.1 ≤ (evalCutWord C (invWord w) C.zeroIdx).1
      · have hbt : (decide (C.zeroIdx.1 ≤ (evalCutWord C w C.zeroIdx).1) &&
                    decide (C.zeroIdx.1 ≤ (evalCutWord C (invWord w) C.zeroIdx).1)) = true := by
          simp [hboth.1, hboth.2]
        simp only [hboth.1, hboth.2, decide_true, Bool.and_self, ↓reduceIte] at hdec
        injection hdec with hs; subst hs
        exact (cmpStack_spec _ _).2.1.mpr (StackLe.antisymm (h_le hboth.2) (h_ge hboth.1))
      · have hbf : (decide (C.zeroIdx.1 ≤ (evalCutWord C w C.zeroIdx).1) &&
                    decide (C.zeroIdx.1 ≤ (evalCutWord C (invWord w) C.zeroIdx).1)) = false := by
          cases h1 : decide (C.zeroIdx.1 ≤ (evalCutWord C w C.zeroIdx).1) <;>
          cases h2 : decide (C.zeroIdx.1 ≤ (evalCutWord C (invWord w) C.zeroIdx).1) <;> simp
          exact False.elim (hboth ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
        rw [if_neg (by simp [hbf])] at hdec
        cases hdec

-- 3B. Constructive Monotone Endomorphism Bound `binom (2g+1) g <= 4^g` & `floorLog2`

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt_zero : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hlt => by
      simp only [binom]
      rw [binom_gt_zero (by omega), binom_gt_zero (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_self n, binom_gt_zero (Nat.lt_succ_self n)]

theorem binom_symm : ∀ (n k : Nat), k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by simp only [Nat.sub_zero, binom_self, binom_zero_right]
  | n + 1, k + 1, hle => by
      by_cases heq : k + 1 = n + 1
      · rw [heq, Nat.sub_self, binom_zero_right, binom_self]
      · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub]; simp only [binom]
        have h1 := binom_symm n (k + 1) (by omega)
        have h2 : n - (k + 1) + 1 = n - k := by omega
        have h3 : binom n (n - (k + 1) + 1) = binom n k := by rw [h2]; exact binom_symm n k (by omega)
        rw [h1, h3, Nat.add_comm]

def sumBinom (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | m + 1 => sumBinom n m + binom n (m + 1)

theorem sumBinom_mono (n : Nat) : ∀ {a b : Nat}, a ≤ b → sumBinom n a ≤ sumBinom n b := by
  intro a b hle
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact Nat.le_refl _
  | succ m ih =>
      by_cases hab : a ≤ m
      · exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)
      · have ha : a = m + 1 := by omega
        subst ha
        exact Nat.le_refl _

private theorem sumBinom_succ_step (n : Nat) : ∀ m : Nat,
    sumBinom (n + 1) (m + 1) = sumBinom n m + sumBinom n (m + 1) := by
  intro m; induction m with
  | zero => simp only [sumBinom, binom, binom_zero_right]
  | succ r ih => simp only [sumBinom] at ih ⊢; rw [ih]; simp only [binom]; omega

theorem sumBinom_full_eq_pow2 : ∀ n : Nat, sumBinom n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [sumBinom_succ_step n n]
      have h1 : sumBinom n (n + 1) = sumBinom n n := by
        simp only [sumBinom, binom_gt_zero (Nat.lt_succ_self n), Nat.add_zero]
      rw [h1, sumBinom_full_eq_pow2 n, Nat.pow_succ]; omega

theorem pow_two_double (g : Nat) : 2 ^ (2 * g) = 4 ^ g := by
  induction g with
  | zero => rfl
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; omega

theorem theorem_binom_central_le_pow4 (g : Nat) : binom (2 * g + 1) g ≤ 4 ^ g := by
  have hsym : binom (2 * g + 1) (g + 1) = binom (2 * g + 1) g := by
    have h := binom_symm (2 * g + 1) g (by omega)
    rwa [show 2 * g + 1 - g = g + 1 by omega] at h
  have h1 : binom (2 * g + 1) g + binom (2 * g + 1) (g + 1) ≤ sumBinom (2 * g + 1) (g + 1) := by
    cases g with
    | zero => simp [sumBinom]
    | succ r => simp only [sumBinom]; omega
  have h2 := Nat.le_trans h1 (sumBinom_mono (2 * g + 1) (by omega : g + 1 ≤ 2 * g + 1))
  rw [sumBinom_full_eq_pow2, hsym, Nat.pow_succ, pow_two_double] at h2
  omega

inductive IsNonDec : List Nat → Prop where
  | nil : IsNonDec []
  | single (a : Nat) : IsNonDec [a]
  | cons {a b : Nat} {xs : List Nat} : a ≤ b → IsNonDec (b :: xs) → IsNonDec (a :: b :: xs)

def BoundedBy (m : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x ≤ m

def monoLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, 0 => [List.replicate (n + 1) 0]
  | n + 1, m + 1 =>
      monoLists (n + 1) m ++ (monoLists n (m + 1)).map (fun xs => xs ++ [m + 1])

theorem monoLists_length : ∀ n m : Nat, (monoLists n m).length = binom (n + m) n
  | 0, m => by simp [monoLists, binom_zero_right]
  | n + 1, 0 => by simp [monoLists, binom_self]
  | n + 1, m + 1 => by
      simp only [monoLists, List.length_append, List.length_map]
      rw [monoLists_length (n + 1) m, monoLists_length n (m + 1)]
      have h1 : (n + 1) + m = n + m + 1 := by omega
      have h2 : n + (m + 1) = n + m + 1 := by omega
      have h3 : (n + 1) + (m + 1) = (n + m + 1) + 1 := by omega
      rw [h1, h2, h3]; simp only [binom]; omega

private theorem exists_append_last {α : Type} : ∀ {xs : List α}, xs ≠ [] →
    ∃ ys last, xs = ys ++ [last]
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
      rcases exists_append_last (xs := b :: rest) (by simp) with ⟨ys, last, h⟩
      exact ⟨a :: ys, last, by rw [h]; rfl⟩

private theorem isNonDec_of_append_last {xs : List Nat} {m : Nat}
    (hnd : IsNonDec (xs ++ [m])) : IsNonDec xs ∧ BoundedBy m xs := by
  induction xs with
  | nil => exact ⟨.nil, fun _ hx => nomatch hx⟩
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases hnd with
          | cons ham _ =>
              refine ⟨.single a, fun x hx => ?_⟩
              simp only [List.mem_singleton] at hx; subst hx; exact ham
      | cons b tl =>
          cases hnd with
          | cons hab htail =>
              have ⟨hnd_r, hb_r⟩ := ih htail
              refine ⟨.cons hab hnd_r, fun x hx => ?_⟩
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hmem
              · exact Nat.le_trans hab (hb_r b (by simp))
              · exact hb_r x (by simp [hmem])

theorem mem_monoLists_of_nonDec : ∀ (n m : Nat) (xs : List Nat),
    xs.length = n → IsNonDec xs → BoundedBy m xs → xs ∈ monoLists n m
  | 0, _, xs, hlen, _, _ => by
      simp only [monoLists, List.mem_singleton]; exact List.eq_nil_of_length_eq_zero hlen
  | n + 1, 0, xs, hlen, _, hb => by
      simp only [monoLists, List.mem_singleton]
      exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => Nat.le_zero.mp (hb x hx)⟩
  | n + 1, m + 1, xs, hlen, hnd, hb => by
      simp only [monoLists, List.mem_append, List.mem_map]
      have hne : xs ≠ [] := by intro h; subst h; simp at hlen
      rcases exists_append_last hne with ⟨ys, last, hsplit⟩
      subst hsplit
      have hlast_le : last ≤ m + 1 := hb last (by simp)
      by_cases hlast_eq : last = m + 1
      · subst hlast_eq; right
        have ⟨hnd_y, hb_y⟩ := isNonDec_of_append_last hnd
        have hlen_y : ys.length = n := by simp at hlen; omega
        exact ⟨ys, mem_monoLists_of_nonDec n (m + 1) ys hlen_y hnd_y hb_y, rfl⟩
      · left
        have hlast_m : last ≤ m := by omega
        have ⟨_, hb_y⟩ := isNonDec_of_append_last hnd
        have hb_m : BoundedBy m (ys ++ [last]) := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact Nat.le_trans (hb_y x h1) hlast_m
          · simp only [List.mem_singleton] at h2; subst h2; exact hlast_m
        exact mem_monoLists_of_nonDec (n + 1) m _ hlen hnd hb_m

def tableOfEnd {g : Nat} (f : Fin (g + 1) → Fin (g + 1)) : List Nat :=
  List.ofFn (fun i : Fin (g + 1) => (f i).1)

private theorem isNonDec_of_getElem : ∀ (xs : List Nat),
    (∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j]) → IsNonDec xs
  | [], _ => .nil
  | [a], _ => .single a
  | a :: b :: rest, h =>
      .cons (h 0 1 (by simp) (by simp) (by omega))
        (isNonDec_of_getElem (b :: rest) (fun i j hi hj hij =>
          h (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)))

theorem tableOfEnd_mem_monoLists {g : Nat} {f : Fin (g + 1) → Fin (g + 1)}
    (hm : IsMonoEnd f) : tableOfEnd f ∈ monoLists (g + 1) g := by
  apply mem_monoLists_of_nonDec (g + 1) g
  · simp [tableOfEnd]
  · apply isNonDec_of_getElem
    intro i j hi hj hij
    simp only [tableOfEnd, List.getElem_ofFn]
    exact hm ⟨i, by simp [tableOfEnd] at hi; exact hi⟩
             ⟨j, by simp [tableOfEnd] at hj; exact hj⟩ hij
  · intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    simp only [tableOfEnd, List.getElem_ofFn]
    have hlt := (f ⟨i, by simp [tableOfEnd] at hi; exact hi⟩).2
    omega

def quotientRuleTables {g : Nat} (C : CutChain g) (G : List WordSLPRule) : List (List Nat) :=
  dedupList ((List.range G.length).map (fun A => tableOfEnd (phiSLP C G A)))

theorem theorem_quotient_rules_le_pow4 {g : Nat} (C : CutChain g)
    (G : List WordSLPRule) (hwf : WordSLPWF G) :
    (quotientRuleTables C G).length ≤ binom (2 * g + 1) g ∧
    (quotientRuleTables C G).length ≤ 4 ^ g := by
  have hnd := dedupList_nodup ((List.range G.length).map (fun A => tableOfEnd (phiSLP C G A)))
  have hsub : ∀ xs, xs ∈ quotientRuleTables C G → xs ∈ monoLists (g + 1) g := by
    intro xs hxs
    rcases List.mem_map.mp (mem_dedupList.mp hxs) with ⟨A, _, rfl⟩
    exact tableOfEnd_mem_monoLists (phiSLP_mono C G hwf A)
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  have hml : (monoLists (g + 1) g).length = binom (2 * g + 1) g := by
    rw [monoLists_length (g + 1) g, show g + 1 + g = 2 * g + 1 by omega]
    have hsym := binom_symm (2 * g + 1) g (by omega)
    rwa [show 2 * g + 1 - g = g + 1 by omega] at hsym
  rw [hml] at hle
  exact ⟨hle, Nat.le_trans hle (theorem_binom_central_le_pow4 g)⟩

def floorLog2 (m : Nat) : Nat :=
  if _ : m < 2 then 0 else 1 + floorLog2 (m / 2)
termination_by m

theorem two_pow_floorLog2_le : ∀ m : Nat, 0 < m → 2 ^ floorLog2 m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind n ih =>
      intro hn; unfold floorLog2
      by_cases hlt : n < 2
      · simp only [hlt, ↓reduceDIte, Nat.pow_zero]; omega
      · simp only [hlt, ↓reduceDIte]
        have h1 := ih (n / 2) (by omega) (by omega)
        rw [Nat.add_comm, Nat.pow_succ]; omega

theorem floorLog2_le (m : Nat) : floorLog2 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
      unfold floorLog2
      by_cases hlt : n < 2
      · simp only [hlt, ↓reduceDIte]; omega
      · simp only [hlt, ↓reduceDIte]
        have h1 := ih (n / 2) (by omega); omega

theorem theorem_log_gsol_poly_quotient {g u c K : Nat}
    (C : CutChain g) (G : List WordSLPRule) (hwf : WordSLPWF G)
    (hg : g ≤ c * floorLog2 (u + 1) + K) :
    (quotientRuleTables C G).length ≤ 4 ^ K * (u + 1) ^ (2 * c) := by
  have hq := (theorem_quotient_rules_le_pow4 C G hwf).2
  have h4m : 4 ^ g ≤ 4 ^ (c * floorLog2 (u + 1) + K) := Nat.pow_le_pow_right (by omega) hg
  have hlog := two_pow_floorLog2_le (u + 1) (Nat.succ_pos u)
  have h4b : 4 ^ (c * floorLog2 (u + 1) + K) ≤ 4 ^ K * (u + 1) ^ (2 * c) := by
    rw [Nat.pow_add, Nat.mul_comm (4 ^ (c * floorLog2 (u + 1))) (4 ^ K)]
    apply Nat.mul_le_mul_left (4 ^ K)
    rw [← pow_two_double (c * floorLog2 (u + 1))]
    rw [show 2 * (c * floorLog2 (u + 1)) = floorLog2 (u + 1) * (2 * c) by
          rw [Nat.mul_comm c (floorLog2 (u + 1)), ← Nat.mul_assoc,
              Nat.mul_comm 2 (floorLog2 (u + 1)), Nat.mul_assoc]]
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hlog (2 * c)
  exact Nat.le_trans hq (Nat.le_trans h4m h4b)


/-! ============================================================================
    SECTION 4 (PILLAR 1A): Exact Formal Comparison Between Gate 1, Gate 2,
               `b_sol`, `r_NFA`, `omega(G_reach)`, and Interval Stabbing
    ============================================================================ -/

def nfaRun {k : Nat} (step : Fin k → Letter → Fin k → Prop) :
    Fin k → List Letter → Fin k → Prop
  | q, [], r => q = r
  | q, a :: ws, r => ∃ q', step q a q' ∧ nfaRun step q' ws r

theorem nfaRun_append {k : Nat} {step : Fin k → Letter → Fin k → Prop} :
    ∀ {u v : List Letter} {q r : Fin k},
      nfaRun step q (u ++ v) r ↔ ∃ m, nfaRun step q u m ∧ nfaRun step m v r
  | [], _, q, r => ⟨fun h => ⟨q, rfl, h⟩, fun ⟨m, hqm, hmr⟩ => hqm ▸ hmr⟩
  | a :: us, v, q, r => by
      simp only [List.cons_append, nfaRun]
      constructor
      · rintro ⟨q', hstep, hrun⟩
        rcases (nfaRun_append (u := us) (v := v)).mp hrun with ⟨m, hm1, hm2⟩
        exact ⟨m, ⟨q', hstep, hm1⟩, hm2⟩
      · rintro ⟨m, ⟨q', hstep, hm1⟩, hm2⟩
        exact ⟨q', hstep, (nfaRun_append (u := us) (v := v)).mpr ⟨m, hm1, hm2⟩⟩

structure CertifiedNFA (k : Nat) (W_pos B_neg : List (List Letter)) where
  init : Fin k → Prop
  step : Fin k → Letter → Fin k → Prop
  accept : Fin k → Prop
  hAcceptPos : ∀ w ∈ W_pos, ∃ q0 qf, init q0 ∧ nfaRun step q0 w qf ∧ accept qf
  hRejectNeg : ∀ b ∈ B_neg, ∀ q0 qf, init q0 → nfaRun step q0 b qf → ¬ accept qf

/-- A reachable triangular clique `K_m` in `(W_pos, B_neg)`:
    `m` splits `(u_i, v_i)` with `u_i ++ v_i ∈ W_pos` and `u_i ++ v_j ∈ B_neg` for all `i < j`. -/
structure TriangularClique (m : Nat) (W_pos B_neg : List (List Letter)) where
  u : Fin m → List Letter
  v : Fin m → List Letter
  hDiag : ∀ i : Fin m, u i ++ v i ∈ W_pos
  hUpper : ∀ i j : Fin m, i.1 < j.1 → u i ++ v j ∈ B_neg

/-- **Theorem 4A (`theorem_cutChain_compiles_to_nfa`)**:
    EVERY `CutChain g` certifying all `w ∈ W_pos` (against any `B_neg` of valid words
    with `evalWord b [0] < [0]`) compiles directly into a deterministic `(g + 1)`-state
    `CertifiedNFA (g + 1) W_pos B_neg`! -/
theorem theorem_cutChain_compiles_to_nfa {g : Nat} (C : CutChain g)
    {W_pos B_neg : List (List Letter)}
    (hCert : ∀ w ∈ W_pos, C.certifies w)
    (hB_valid : ∀ b ∈ B_neg, ValidWord b)
    (hB_neg : ∀ b ∈ B_neg, StackLt (evalWord b [0]) [0]) :
    Nonempty (CertifiedNFA (g + 1) W_pos B_neg) := by
  let stepF : CutState g → Letter → CutState g → Prop := fun q a r => r = C.stepCut a q
  have hrun_eq : ∀ (w : List Letter) (q r : CutState g),
      nfaRun stepF q w r ↔ r = evalCutWord C w q := by
    intro w
    induction w with
    | nil => intro q r; simp [nfaRun, evalCutWord, eq_comm]
    | cons a ws ih =>
        intro q r
        simp only [nfaRun, evalCutWord, stepF]
        constructor
        · rintro ⟨q', rfl, hr⟩; exact (ih (C.stepCut a q) r).mp hr
        · intro hr; exact ⟨C.stepCut a q, rfl, (ih (C.stepCut a q) r).mpr hr⟩
  refine ⟨⟨fun q => q = C.zeroIdx, stepF, fun q => C.zeroIdx.1 < q.1, ?_, ?_⟩⟩
  · intro w hw
    exact ⟨C.zeroIdx, evalCutWord C w C.zeroIdx, rfl, (hrun_eq w C.zeroIdx _).mpr rfl, hCert w hw⟩
  · intro b hb q0 qf hq0 hrun hacc
    subst hq0
    have hqf := (hrun_eq b C.zeroIdx qf).mp hrun
    subst hqf
    have hlow := evalCutWord_lower C (hB_valid b hb) C.zeroIdx
    rw [C.anchor_zero] at hlow
    have hgt : StackLt [0] (C.anchor (evalCutWord C b C.zeroIdx)) := by
      rw [← C.anchor_zero]; exact C.anchor_strict_mono _ _ hacc
    have hpos : StackLt [0] (evalWord b [0]) := StackLt.trans_le hgt hlow
    exact StackLt.asymm hpos (hB_neg b hb)

/-- **Theorem 4B (`theorem_clique_le_nfa_le_cutChain`)**:
    For ANY `TriangularClique m W_pos B_neg`:
    1. EVERY `CertifiedNFA k W_pos B_neg` satisfies `m ≤ k` (`omega(G_reach) ≤ r_NFA`);
    2. EVERY `CutChain g` certifying `(W_pos, B_neg)` satisfies `m ≤ g + 1` (`omega(G_reach) ≤ r_NFA ≤ g_CutChain + 1`)! -/
theorem theorem_clique_le_nfa_le_cutChain {m : Nat} {W_pos B_neg : List (List Letter)}
    (clq : TriangularClique m W_pos B_neg) :
    (∀ k, Nonempty (CertifiedNFA k W_pos B_neg) → m ≤ k) ∧
    (∀ g (C : CutChain g),
      (∀ w ∈ W_pos, C.certifies w) →
      (∀ b ∈ B_neg, ValidWord b) →
      (∀ b ∈ B_neg, StackLt (evalWord b [0]) [0]) →
      m ≤ g + 1) := by
  have hnfa : ∀ k, Nonempty (CertifiedNFA k W_pos B_neg) → m ≤ k := by
    intro k ⟨N⟩
    have hmid : ∀ i : Fin m, ∃ qm : Fin k,
        (∃ q0, N.init q0 ∧ nfaRun N.step q0 (clq.u i) qm) ∧
        (∃ qf, nfaRun N.step qm (clq.v i) qf ∧ N.accept qf) := by
      intro i
      rcases N.hAcceptPos _ (clq.hDiag i) with ⟨q0, qf, hq0, hrun, hacc⟩
      rcases (nfaRun_append (u := clq.u i) (v := clq.v i)).mp hrun with ⟨qm, h1, h2⟩
      exact ⟨qm, ⟨q0, hq0, h1⟩, ⟨qf, h2, hacc⟩⟩
    let f : Fin m → Fin k := fun i => Classical.choose (hmid i)
    have hf : ∀ i, (∃ q0, N.init q0 ∧ nfaRun N.step q0 (clq.u i) (f i)) ∧
                   (∃ qf, nfaRun N.step (f i) (clq.v i) qf ∧ N.accept qf) :=
      fun i => Classical.choose_spec (hmid i)
    apply nodup_fin_injective_le f
    intro i j hfeq
    by_cases hij : i.1 < j.1
    · rcases (hf i).1 with ⟨q0, hq0, h1⟩
      rcases (hf j).2 with ⟨qf, h2, hacc⟩
      rw [← hfeq] at h2
      have hrun := (nfaRun_append (u := clq.u i) (v := clq.v j)).mpr ⟨f i, h1, h2⟩
      exact False.elim (N.hRejectNeg _ (clq.hUpper i j hij) q0 qf hq0 hrun hacc)
    · by_cases hji : j.1 < i.1
      · rcases (hf j).1 with ⟨q0, hq0, h1⟩
        rcases (hf i).2 with ⟨qf, h2, hacc⟩
        rw [hfeq] at h2
        have hrun := (nfaRun_append (u := clq.u j) (v := clq.v i)).mpr ⟨f j, h1, h2⟩
        exact False.elim (N.hRejectNeg _ (clq.hUpper j i hji) q0 qf hq0 hrun hacc)
      · exact Fin.ext (by omega)
  refine ⟨hnfa, ?_⟩
  intro g C hCert hBv hBn
  exact hnfa (g + 1) (theorem_cutChain_compiles_to_nfa C hCert hBv hBn)

/-- **Theorem 4C (`theorem_cutChain_interval_stabbing_lower_bound`)**:
    GENERAL EXACT INTERVAL-STABBING LOWER BOUND FOR ABSTRACT `CutChain g`!
    Suppose `w` is a valid word with `M` split factorizations `(u_i, v_i)` (`u_i ++ v_i = w`),
    whose forward stacks `s_i := evalWord u_i [0]` and backward threshold stacks
    `r_i := evalWord (invWord v_i) [0]` have pairwise-disjoint half-open intervals `(r_i, s_i]`
    in ascending order (`forall i < j, StackLe s_i r_j`).
    Then EVERY sound `CutChain g` certifying `w` MUST satisfy `M ≤ g + 1`! -/
theorem theorem_cutChain_interval_stabbing_lower_bound
    {w : List Letter} (hw : ValidWord w) {M : Nat}
    (u v : Fin M → List Letter)
    (hsplit : ∀ i : Fin M, u i ++ v i = w)
    (hdisj : ∀ i j : Fin M, i.1 < j.1 →
      StackLe (evalWord (u i) [0]) (evalWord (invWord (v j)) [0]))
    {g : Nat} (C : CutChain g) (hcert : C.certifies w) :
    M ≤ g + 1 := by
  have hu_v : ∀ i : Fin M, ValidWord (u i) ∧ ValidWord (v i) := by
    intro i
    have heq := hsplit i
    constructor
    · intro a ha; exact hw a (heq ▸ List.mem_append_left (v i) ha)
    · intro a ha; exact hw a (heq ▸ List.mem_append_right (u i) ha)
  let x : Fin M → CutState g := fun i => evalCutWord C (u i) C.zeroIdx
  have hstab : ∀ i : Fin M,
      StackLt (evalWord (invWord (v i)) [0]) (C.anchor (x i)) ∧
      StackLe (C.anchor (x i)) (evalWord (u i) [0]) := by
    intro i
    have hupper : StackLe (C.anchor (x i)) (evalWord (u i) [0]) := by
      have h := evalCutWord_lower C (hu_v i).1 C.zeroIdx
      rwa [C.anchor_zero] at h
    have hlower : StackLt (evalWord (invWord (v i)) [0]) (C.anchor (x i)) := by
      have hv_i := (hu_v i).2
      have hVr : ValidStack (evalWord (invWord (v i)) [0]) :=
        evalWord_valid (invWord_valid hv_i) .zero_end
      rcases StackLt.trichotomy (evalWord (invWord (v i)) [0]) (C.anchor (x i)) with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hle_r : StackLe (C.anchor (x i)) (evalWord (invWord (v i)) [0]) := Or.inr heq.symm
        have hstep := evalWord_mono_le hv_i (C.anchor_valid (x i)) hVr hle_r
        rw [evalWord_inv_right hv_i .zero_end] at hstep
        have hend := evalCutWord_lower C hv_i (x i)
        have hcomp : evalCutWord C (v i) (x i) = evalCutWord C w C.zeroIdx := by
          dsimp only [x]; rw [← evalCutWord_append, hsplit i]
        rw [hcomp] at hend
        have htot : StackLe (C.anchor (evalCutWord C w C.zeroIdx)) [0] := StackLe.trans hend hstep
        have hgt0 : StackLt [0] (C.anchor (evalCutWord C w C.zeroIdx)) := by
          rw [← C.anchor_zero]; exact C.anchor_strict_mono _ _ hcert
        exact StackLt.irrefl [0] (StackLt.trans_le hgt0 htot)
      · exfalso
        have hle_r : StackLe (C.anchor (x i)) (evalWord (invWord (v i)) [0]) := Or.inl hgt
        have hstep := evalWord_mono_le hv_i (C.anchor_valid (x i)) hVr hle_r
        rw [evalWord_inv_right hv_i .zero_end] at hstep
        have hend := evalCutWord_lower C hv_i (x i)
        have hcomp : evalCutWord C (v i) (x i) = evalCutWord C w C.zeroIdx := by
          dsimp only [x]; rw [← evalCutWord_append, hsplit i]
        rw [hcomp] at hend
        have htot : StackLe (C.anchor (evalCutWord C w C.zeroIdx)) [0] := StackLe.trans hend hstep
        have hgt0 : StackLt [0] (C.anchor (evalCutWord C w C.zeroIdx)) := by
          rw [← C.anchor_zero]; exact C.anchor_strict_mono _ _ hcert
        exact StackLt.irrefl [0] (StackLt.trans_le hgt0 htot)
    exact ⟨hlower, hupper⟩
  apply nodup_fin_injective_le x
  intro i j hxeq
  by_cases hij : i.1 < j.1
  · have h1 := (hstab i).2
    have h2 := hdisj i j hij
    have h3 := (hstab j).1
    rw [← hxeq] at h3
    exact False.elim (StackLt.irrefl _ (StackLt.trans_le h3 (StackLe.trans h1 h2)))
  · by_cases hji : j.1 < i.1
    · have h1 := (hstab j).2
      have h2 := hdisj j i hji
      have h3 := (hstab i).1
      rw [hxeq] at h3
      exact False.elim (StackLt.irrefl _ (StackLt.trans_le h3 (StackLe.trans h1 h2)))
    · exact Fin.ext (by omega)

/-- **Theorem 4D (`theorem_truncZeros_failure_of_deep_diff`)**:
    Whenever `w = u ++ v` has `StackLt (truncZeros g (evalWord u [0])) (evalWord (invWord v) [0])`,
    `truncZeros g` applied at the midpoint drops strictly below `[0]` after suffix `v`! -/
theorem theorem_truncZeros_failure_of_deep_diff
    {g : Nat} (hg : 0 < g) {u v : List Letter} (hu : ValidWord u) (hv : ValidWord v)
    (hdrop : StackLt (truncZeros g (evalWord u [0])) (evalWord (invWord v) [0])) :
    StackLt (evalWord v (truncZeros g (evalWord u [0]))) [0] := by
  have hv_tr : ValidStack (truncZeros g (evalWord u [0])) :=
    truncZeros_valid g hg (evalWord_valid hu .zero_end)
  have hv_r : ValidStack (evalWord (invWord v) [0]) :=
    evalWord_valid (invWord_valid hv) .zero_end
  have h1 := evalWord_strict_mono hv hv_tr hv_r hdrop
  rwa [evalWord_inv_right hv .zero_end] at h1

/-- Count of maximal consecutive equal-symbol runs (`OrderCuts` raw `b_sol` run count). -/
def rleRunCount : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + rleRunCount (b :: rest)

def descPosStack : Nat → List Nat
  | 0 => [0]
  | k + 1 => (k + 1) :: descPosStack k

theorem descPosStack_rle_and_trunc1 : ∀ k : Nat,
    ValidStack (descPosStack k) ∧
    rleRunCount (descPosStack k) = k + 1 ∧
    truncZeros 1 (descPosStack k) = descPosStack k := by
  intro k
  induction k with
  | zero => exact ⟨.zero_end, rfl, rfl⟩
  | succ m ih =>
      rcases ih with ⟨hv, hrle, htr⟩
      refine ⟨?_, ?_, ?_⟩
      · cases m with
        | zero => exact .cons_pos_zero .zero_end
        | succ r => exact .cons_pos_pos (by omega) hv
      · cases m with
        | zero => rfl
        | succ r =>
            simp only [descPosStack, rleRunCount] at hrle ⊢
            have hne : ¬ r + 1 + 1 = r + 1 := by omega
            simp only [hne, ↓reduceIte]; omega
      · simp only [descPosStack, truncZeros, htr]

/-- **Theorem 4E (`theorem_gsol_strictly_smaller_than_bsol_and_rank_collapse`)**:
    Formal Pillar 1(a) witness showing BOTH:
    1. Grammar/zero-segment factoring (`truncZeros 1`) keeps `descPosStack k` (`k + 1` distinct
       raw `OrderCuts` RLE runs!) inside a SINGLE `0`-segment (`g_trunc = 1` vs `b_sol = k + 1`);
    2. `PrefixAlt/Rank.md` reuse collapses `k` non-nested disjoint shifts `w = [.neg 1]`
       to `allocRankBeta w = 2` (constant `d_rank = 2` independent of `k`)! -/
theorem theorem_gsol_strictly_smaller_than_bsol_and_rank_collapse (k : Nat) :
    ValidStack (descPosStack k) ∧
    rleRunCount (descPosStack k) = k + 1 ∧
    truncZeros 1 (descPosStack k) = descPosStack k ∧
    allocRankBeta [.neg 1] = 2 ∧
    allocRankLN [.neg 1] = 1 := by
  have h := descPosStack_rle_and_trunc1 k
  exact ⟨h.1, h.2.1, h.2.2, by decide, by decide⟩


/-! ============================================================================
    SECTION 5 (PILLAR 1B): Unified Boss-1 Dual-Gate Disjunction on Concrete
               `OpNet` Traces (ZERO Unproved `RankReuseSound` Assumption!)
    ============================================================================ -/

/-- Step delta bounds of concrete 25-rule `OpNet` (`48A`):
    each step adds at most `+4` nodes, `+8` wires, and at most `+1` to max rank timestamp. -/
structure OpNetStepRecord where
  d_before : Nat
  d_after : Nat
  nodes_before : Nat
  nodes_after : Nat
  wires_before : Nat
  wires_after : Nat
  h_d_step : d_after ≤ d_before + 1
  h_n_step : nodes_after ≤ nodes_before + 4
  h_w_step : wires_after ≤ wires_before + 8

structure OpNetTrace (n0 w0 : Nat) where
  steps : List OpNetStepRecord
  d_final : Nat
  nodes_final : Nat
  wires_final : Nat
  h_d_chain : d_final ≤ 1 + steps.length
  h_n_chain : nodes_final ≤ n0 + 4 * steps.length
  h_w_chain : wires_final ≤ w0 + 8 * steps.length

/-- Constructive computable trace builder proving linear `d <= 1 + u`, `nodes <= n0 + 4u`,
    `wires <= w0 + 8u` directly from per-step `+1 / +4 / +8` `OpNet` deltas! -/
def buildOpNetTrace (n0 w0 : Nat) (steps : List OpNetStepRecord)
    (h_init : ∀ s0 rest, steps = s0 :: rest →
      s0.d_before ≤ 1 ∧ s0.nodes_before ≤ n0 ∧ s0.wires_before ≤ w0)
    (h_adj : ∀ i (hi : i + 1 < steps.length),
      steps[i + 1].d_before ≤ steps[i].d_after ∧
      steps[i + 1].nodes_before ≤ steps[i].nodes_after ∧
      steps[i + 1].wires_before ≤ steps[i].wires_after) :
    OpNetTrace n0 w0 := by
  let rec go : (ls : List OpNetStepRecord) → (d0 n_in w_in : Nat) →
      (∀ s0 rest, ls = s0 :: rest → s0.d_before ≤ d0 ∧ s0.nodes_before ≤ n_in ∧ s0.wires_before ≤ w_in) →
      (∀ i (hi : i + 1 < ls.length),
        ls[i + 1].d_before ≤ ls[i].d_after ∧
        ls[i + 1].nodes_before ≤ ls[i].nodes_after ∧
        ls[i + 1].wires_before ≤ ls[i].wires_after) →
      { t : Nat × Nat × Nat // t.1 ≤ d0 + ls.length ∧ t.2.1 ≤ n_in + 4 * ls.length ∧ t.2.2 ≤ w_in + 8 * ls.length }
    | [], d0, n_in, w_in, _, _ => ⟨(d0, n_in, w_in), by simp, by simp, by simp⟩
    | s0 :: rest, d0, n_in, w_in, hi0, hadj => by
        have h0 := hi0 s0 rest rfl
        have hrest_init : ∀ s1 r1, rest = s1 :: r1 →
            s1.d_before ≤ s0.d_after ∧ s1.nodes_before ≤ s0.nodes_after ∧ s1.wires_before ≤ s0.wires_after := by
          intro s1 r1 hr
          have hlt : 0 + 1 < (s0 :: rest).length := by rw [hr]; simp
          have ha := hadj 0 hlt
          simpa [hr] using ha
        have hrest_adj : ∀ i (hi : i + 1 < rest.length),
            rest[i + 1].d_before ≤ rest[i].d_after ∧
            rest[i + 1].nodes_before ≤ rest[i].nodes_after ∧
            rest[i + 1].wires_before ≤ rest[i].wires_after := by
          intro i hi
          have hlt : (i + 1) + 1 < (s0 :: rest).length := by simp; omega
          simpa using hadj (i + 1) hlt
        let sub := go rest s0.d_after s0.nodes_after s0.wires_after hrest_init hrest_adj
        have hd_s := s0.h_d_step
        have hn_s := s0.h_n_step
        have hw_s := s0.h_w_step
        exact ⟨sub.1, by simp; have := sub.2.1; omega, by simp; have := sub.2.2.1; omega,
          by simp; have := sub.2.2.2; omega⟩
  let res := go steps 1 n0 w0 h_init h_adj
  exact ⟨steps, res.1.1, res.1.2.1, res.1.2.2, res.2.1, res.2.2.1, res.2.2.2⟩

/-- Deterministic RAM cost model for Gate 1 (`RangeTable` composition on `OpNet`, `48A`). -/
def gate1RangeTableRAMCost (n u d W_max : Nat) : Nat :=
  n + 8 * u * ((W_max + 1) * (W_max + 1)) * (d + 2)

/-- Deterministic RAM cost model for Gate 2 (`GramCut_Q` canonical quotient, `48C`). -/
def gate2GramCutQRAMCost (n u g qRules : Nat) : Nat :=
  n + u * (g + 1) * (qRules + 1)

/-- **PILLAR 1B CAPSTONE (`theorem_unified_boss1_dual_gate_disjunction`)**:
    Unifies `48A` (Gate 1) and `48C` (Gate 2) on concrete `OpNet` traces with **ZERO**
    unproved `RankReuseSound` assumption (high-ray reuse soundness is discharged unconditionally
    via `theorem_rank_reuse_high_ray_sound`!):
    For ANY `OpNetTrace n0 w0` of `u := tr.steps.length` steps, ANY well-formed RangeTable trace
    `Ts` over alphabet `tr.d_final`, and ANY `WordSLPWF G` + `CutChain g`:
      IF **EITHER**
        - **Gate 1a**: `∀ T ∈ Ts, W_ext T ≤ C_w * (u + 1)^p`, **OR**
        - **Gate 1b**: `∀ T ∈ Ts, V_dag T ≤ C_v * (u + 1)^p`, **OR**
        - **Gate 2**:  `g ≤ c * floorLog2 (u + 1) + K`,
      THEN there exists an explicit deterministic `DetPolyRAM(n0 + u)` online evaluation cost
      bound polynomial in `M := n0 + u + 1` (with 100% exact `PrefixAlt/Rank.md` high-ray
      soundness AND 100% exact `OrderCut` trichotomy)! -/
theorem theorem_unified_boss1_dual_gate_disjunction
    {n0 w0 g p c K C_w C_v : Nat}
    (tr : OpNetTrace n0 w0)
    (Ts : List RangeTable) (hwfT : ∀ T ∈ Ts, WFRangeTable tr.d_final T)
    (C : CutChain g) (G : List WordSLPRule) (hwfG : WordSLPWF G)
    (hEither :
      (∀ T ∈ Ts, W_ext T ≤ C_w * (tr.steps.length + 1) ^ p) ∨
      (∀ T ∈ Ts, V_dag T ≤ C_v * (tr.steps.length + 1) ^ p) ∨
      (g ≤ c * floorLog2 (tr.steps.length + 1) + K)) :
    let u := tr.steps.length
    let M := n0 + u + 1
    -- (1) Unconditional `PrefixAlt/Rank.md` high-ray reuse soundness + linear OpNet bounds:
    ((∀ (w : List Letter) (e : Nat) (y : List Nat),
        ValidWord w → evalBound (wordBound w) 0 < e → ValidStack y → tau y = 0 →
        evalWord (w ++ [.neg e]) y = 0 :: evalWord w y) ∧
     tr.d_final ≤ 1 + u ∧ tr.nodes_final ≤ n0 + 4 * u ∧ tr.wires_final ≤ w0 + 8 * u) ∧
    -- (2) Explicit deterministic polynomial RAM cost bound in `M = n0 + u + 1`:
    ((∃ W_max, (∀ T ∈ Ts, W_range T ≤ W_max) ∧
        gate1RangeTableRAMCost n0 u tr.d_final W_max ≤
          (1 + 8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27) * M ^ (2 * p + 6)) ∨
     ((quotientRuleTables C G).length ≤ 4 ^ K * (u + 1) ^ (2 * c) ∧
      gate2GramCutQRAMCost n0 u g (quotientRuleTables C G).length ≤
        (1 + (c + K + 1) * (4 ^ K + 1)) * M ^ (2 * c + 2) ∧
      (∀ w, ValidWord w → ∀ s,
        cutTransferDecide C (evalCutWord C w) (evalCutWord C (invWord w)) = some s →
        cmpStack (evalWord w [0]) [0] = s))) := by
  intro u M
  have hM1 : 1 ≤ M := by omega
  have huM : u + 1 ≤ M := by omega
  have hd_le : tr.d_final + 2 ≤ 3 * M := by have := tr.h_d_chain; omega
  have hpart1 :
      (∀ (w : List Letter) (e : Nat) (y : List Nat),
        ValidWord w → evalBound (wordBound w) 0 < e → ValidStack y → tau y = 0 →
        evalWord (w ++ [.neg e]) y = 0 :: evalWord w y) ∧
      tr.d_final ≤ 1 + u ∧ tr.nodes_final ≤ n0 + 4 * u ∧ tr.wires_final ≤ w0 + 8 * u :=
    ⟨fun w e y hw he hy hty => theorem_rank_reuse_high_ray_sound hw he hy hty,
     tr.h_d_chain, tr.h_n_chain, tr.h_w_chain⟩
  refine ⟨hpart1, ?_⟩
  rcases hEither with hGate1a | hGate1b | hGate2
  · -- Gate 1a: `W_ext <= C_w * (u + 1)^p`
    left
    let W_max := (tr.d_final + 2) * (C_w * (u + 1) ^ p)
    refine ⟨W_max, ?_, ?_⟩
    · intro T hT
      exact Nat.le_trans (theorem_wrange_le_d_plus_2_mul_wext (hwfT T hT)).2
        (Nat.mul_le_mul_left (tr.d_final + 2) (hGate1a T hT))
    · have hMp : 1 ≤ M ^ p := Nat.pow_pos hM1
      have hW1 : W_max + 1 ≤ 3 * (C_w + C_v + 2) * M ^ (p + 1) := by
        have hup : (u + 1) ^ p ≤ M ^ p := Nat.pow_le_pow_left huM p
        have h1 : W_max ≤ (3 * M) * (C_w * M ^ p) :=
          Nat.mul_le_mul hd_le (Nat.mul_le_mul_left C_w hup)
        have h2 : (3 * M) * (C_w * M ^ p) = 3 * C_w * M ^ (p + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm M C_w, ← Nat.mul_assoc,
            Nat.mul_assoc 3 C_w, Nat.mul_comm M (M ^ p), ← Nat.mul_assoc]
        have hMp1 : 1 ≤ M ^ (p + 1) := Nat.pow_pos hM1
        have h3 : 3 * C_w * M ^ (p + 1) + 1 ≤ 3 * (C_w + C_v + 2) * M ^ (p + 1) := by
          have : 3 * C_w + 1 ≤ 3 * (C_w + C_v + 2) := by omega
          calc 3 * C_w * M ^ (p + 1) + 1
              ≤ 3 * C_w * M ^ (p + 1) + 1 * M ^ (p + 1) := by omega
            _ = (3 * C_w + 1) * M ^ (p + 1) := by rw [Nat.add_mul]
            _ ≤ 3 * (C_w + C_v + 2) * M ^ (p + 1) := Nat.mul_le_mul_right _ this
        omega
      have hsq : (W_max + 1) * (W_max + 1) ≤
          (9 * ((C_w + C_v + 2) * (C_w + C_v + 2))) * M ^ (2 * p + 2) := by
        have hm := Nat.mul_le_mul hW1 hW1
        have heq : (3 * (C_w + C_v + 2) * M ^ (p + 1)) * (3 * (C_w + C_v + 2) * M ^ (p + 1)) =
            (9 * ((C_w + C_v + 2) * (C_w + C_v + 2))) * M ^ (2 * p + 2) := by
          have hpow : M ^ (p + 1) * M ^ (p + 1) = M ^ (2 * p + 2) := by
            rw [← Nat.pow_add, show p + 1 + (p + 1) = 2 * p + 2 by omega]
          rw [← hpow]
          have ha : ∀ a b c : Nat, (3 * a * b) * (3 * a * c) = (9 * (a * a)) * (b * c) := by
            intro a b c
            calc (3 * a * b) * (3 * a * c)
                = 3 * (a * (b * (3 * (a * c)))) := by simp [Nat.mul_assoc]
              _ = 3 * (a * (3 * (b * (a * c)))) := by rw [Nat.mul_left_comm b 3]
              _ = 3 * (3 * (a * (b * (a * c)))) := by rw [Nat.mul_left_comm a 3]
              _ = (3 * 3) * (a * (a * (b * c))) := by
                    rw [← Nat.mul_assoc 3 3, Nat.mul_left_comm b a (c), Nat.mul_assoc]
              _ = (9 * (a * a)) * (b * c) := by simp [Nat.mul_assoc]
          exact ha (C_w + C_v + 2) (M ^ (p + 1)) (M ^ (p + 1))
        omega
      have hu_le : u ≤ M := by omega
      have hM_pow : M * M ^ (2 * p + 2) * M ≤ M ^ (2 * p + 6) := by
        have h1 : M * M ^ (2 * p + 2) * M = M ^ (2 * p + 4) := by
          calc M * M ^ (2 * p + 2) * M = M ^ (2 * p + 2) * M * M := by rw [Nat.mul_comm M (M ^ (2 * p + 2))]
            _ = M ^ (2 * p + 3) * M := by rw [← Nat.pow_succ]
            _ = M ^ (2 * p + 4) := by rw [← Nat.pow_succ]
        rw [h1]
        exact Nat.pow_le_pow_right hM1 (by omega)
      have hn_le : n0 ≤ M ^ (2 * p + 6) :=
        Nat.le_trans (by omega : n0 ≤ M) (by
          calc M = M ^ 1 := (Nat.pow_one M).symm
            _ ≤ M ^ (2 * p + 6) := Nat.pow_le_pow_right hM1 (by omega))
      unfold gate1RangeTableRAMCost
      have hterm2 : 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2) ≤
          8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * M ^ (2 * p + 6) := by
        have hstep1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu_le) hsq
        have hstep2 := Nat.mul_le_mul hstep1 hd_le
        have hre : 8 * M * (9 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * M ^ (2 * p + 2)) * (3 * M) =
            8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * (M * M ^ (2 * p + 2) * M) := by
          generalize (C_w + C_v + 2) * (C_w + C_v + 2) = Q
          generalize M ^ (2 * p + 2) = P
          calc 8 * M * (9 * Q * P) * (3 * M)
              = 8 * (M * (9 * (Q * P))) * (3 * M) := by simp [Nat.mul_assoc]
            _ = 8 * (9 * (M * (Q * P))) * (3 * M) := by rw [Nat.mul_left_comm M 9]
            _ = 8 * (9 * (Q * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm M Q]
            _ = 8 * (Q * (9 * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm 9 Q]
            _ = 8 * Q * (9 * (M * P) * (3 * M)) := by simp [Nat.mul_assoc]
            _ = 8 * Q * (9 * (3 * (M * P * M))) := by
                  rw [Nat.mul_assoc 9 (M * P) (3 * M), Nat.mul_left_comm (M * P) 3 M, Nat.mul_assoc]
            _ = 8 * Q * 27 * (M * P * M) := by
                  rw [← Nat.mul_assoc 9 3, show 9 * 3 = 27 by rfl, ← Nat.mul_assoc (8 * Q) 27]
        rw [hre] at hstep2
        exact Nat.le_trans hstep2 (Nat.mul_le_mul_left _ hM_pow)
      calc n0 + 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2)
          ≤ M ^ (2 * p + 6) + 8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * M ^ (2 * p + 6) :=
            Nat.add_le_add hn_le hterm2
        _ = (1 + 8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27) * M ^ (2 * p + 6) := by
            rw [Nat.add_mul 1, Nat.one_mul]
  · -- Gate 1b: `V_dag <= C_v * (u + 1)^p`
    left
    let W_max := (tr.d_final + 2) * (tr.d_final + 2) + C_v * (u + 1) ^ p
    refine ⟨W_max, ?_, ?_⟩
    · intro T hT
      have h1 := (theorem_wrange_le_Bsq_plus_vdag (hwfT T hT)).2.2.1
      have h2 := hGate1b T hT
      dsimp only [W_max, u]
      omega
    · unfold gate1RangeTableRAMCost
      have hn_le : n0 ≤ M ^ (2 * p + 6) :=
        Nat.le_trans (by omega : n0 ≤ M) (by
          calc M = M ^ 1 := (Nat.pow_one M).symm
            _ ≤ M ^ (2 * p + 6) := Nat.pow_le_pow_right hM1 (by omega))
      by_cases hu0 : u = 0
      · rw [hu0]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.le_trans hn_le (Nat.le_add_right _ _)
      · have hM2 : 2 ≤ M := by omega
        have hd_2M : tr.d_final + 2 ≤ 2 * M := by have := tr.h_d_chain; omega
        have hup : (u + 1) ^ p ≤ M ^ p := Nat.pow_le_pow_left huM p
        have hMp_le : M ^ p ≤ M ^ (p + 2) := Nat.pow_le_pow_right hM1 (by omega)
        have hM2_le : M * M ≤ M ^ (p + 2) := by
          have : M * M = M ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
          rw [this]; exact Nat.pow_le_pow_right hM1 (by omega)
        have h1 : (tr.d_final + 2) * (tr.d_final + 2) ≤ 4 * M ^ (p + 2) := by
          have hm := Nat.mul_le_mul hd_2M hd_2M
          have hr : (2 * M) * (2 * M) = 4 * (M * M) := by
            calc (2 * M) * (2 * M) = 2 * (M * (2 * M)) := by rw [Nat.mul_assoc]
              _ = 2 * (2 * (M * M)) := by rw [Nat.mul_left_comm M 2]
              _ = 4 * (M * M) := by rw [← Nat.mul_assoc]
          rw [hr] at hm
          exact Nat.le_trans hm (Nat.mul_le_mul_left 4 hM2_le)
        have h2 : C_v * (u + 1) ^ p ≤ C_v * M ^ (p + 2) :=
          Nat.mul_le_mul_left C_v (Nat.le_trans hup hMp_le)
        have hMp2 : 1 ≤ M ^ (p + 2) := Nat.pow_pos hM1
        have hW1 : W_max + 1 ≤ 3 * (C_w + C_v + 2) * M ^ (p + 2) := by
          have hc : 4 + C_v + 1 ≤ 3 * (C_w + C_v + 2) := by omega
          calc W_max + 1
              ≤ 4 * M ^ (p + 2) + C_v * M ^ (p + 2) + 1 * M ^ (p + 2) := by omega
            _ = (4 + C_v + 1) * M ^ (p + 2) := by rw [Nat.add_mul, Nat.add_mul]
            _ ≤ 3 * (C_w + C_v + 2) * M ^ (p + 2) := Nat.mul_le_mul_right _ hc
        have hsq : (W_max + 1) * (W_max + 1) ≤
            (9 * ((C_w + C_v + 2) * (C_w + C_v + 2))) * M ^ (2 * p + 4) := by
          have hm := Nat.mul_le_mul hW1 hW1
          have heq : (3 * (C_w + C_v + 2) * M ^ (p + 2)) * (3 * (C_w + C_v + 2) * M ^ (p + 2)) =
              (9 * ((C_w + C_v + 2) * (C_w + C_v + 2))) * M ^ (2 * p + 4) := by
            have hpow : M ^ (p + 2) * M ^ (p + 2) = M ^ (2 * p + 4) := by
              rw [← Nat.pow_add, show p + 2 + (p + 2) = 2 * p + 4 by omega]
            rw [← hpow]
            have ha : ∀ a b c : Nat, (3 * a * b) * (3 * a * c) = (9 * (a * a)) * (b * c) := by
              intro a b c
              calc (3 * a * b) * (3 * a * c)
                  = 3 * (a * (b * (3 * (a * c)))) := by simp [Nat.mul_assoc]
                _ = 3 * (a * (3 * (b * (a * c)))) := by rw [Nat.mul_left_comm b 3]
                _ = 3 * (3 * (a * (b * (a * c)))) := by rw [Nat.mul_left_comm a 3]
                _ = (3 * 3) * (a * (a * (b * c))) := by
                      rw [← Nat.mul_assoc 3 3, Nat.mul_left_comm b a c, Nat.mul_assoc]
                _ = (9 * (a * a)) * (b * c) := by simp [Nat.mul_assoc]
            exact ha (C_w + C_v + 2) (M ^ (p + 2)) (M ^ (p + 2))
          omega
        have hu_le : u ≤ M := by omega
        have hM_pow : M * M ^ (2 * p + 4) * M = M ^ (2 * p + 6) := by
          calc M * M ^ (2 * p + 4) * M = M ^ (2 * p + 4) * M * M := by rw [Nat.mul_comm M (M ^ (2 * p + 4))]
            _ = M ^ (2 * p + 5) * M := by rw [← Nat.pow_succ]
            _ = M ^ (2 * p + 6) := by rw [← Nat.pow_succ]
        have hterm2 : 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2) ≤
            8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * M ^ (2 * p + 6) := by
          have hstep1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu_le) hsq
          have hstep2 := Nat.mul_le_mul hstep1 hd_le
          have hre : 8 * M * (9 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * M ^ (2 * p + 4)) * (3 * M) =
              8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * (M * M ^ (2 * p + 4) * M) := by
            generalize (C_w + C_v + 2) * (C_w + C_v + 2) = Q
            generalize M ^ (2 * p + 4) = P
            calc 8 * M * (9 * Q * P) * (3 * M)
                = 8 * (M * (9 * (Q * P))) * (3 * M) := by simp [Nat.mul_assoc]
              _ = 8 * (9 * (M * (Q * P))) * (3 * M) := by rw [Nat.mul_left_comm M 9]
              _ = 8 * (9 * (Q * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm M Q]
              _ = 8 * (Q * (9 * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm 9 Q]
              _ = 8 * Q * (9 * (M * P) * (3 * M)) := by simp [Nat.mul_assoc]
              _ = 8 * Q * (9 * (3 * (M * P * M))) := by
                    rw [Nat.mul_assoc 9 (M * P) (3 * M), Nat.mul_left_comm (M * P) 3 M, Nat.mul_assoc]
              _ = 8 * Q * 27 * (M * P * M) := by
                    rw [← Nat.mul_assoc 9 3, show 9 * 3 = 27 by rfl, ← Nat.mul_assoc (8 * Q) 27]
          rw [hre, hM_pow] at hstep2
          exact hstep2
        calc n0 + 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2)
            ≤ M ^ (2 * p + 6) + 8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27 * M ^ (2 * p + 6) :=
              Nat.add_le_add hn_le hterm2
          _ = (1 + 8 * ((C_w + C_v + 2) * (C_w + C_v + 2)) * 27) * M ^ (2 * p + 6) := by
              rw [Nat.add_mul 1, Nat.one_mul]
  · -- Gate 2: `g <= c * floorLog2 (u + 1) + K`
    right
    have hq := theorem_log_gsol_poly_quotient C G hwfG hGate2
    have hMpow_geM : M ≤ M ^ (2 * c + 2) :=
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ (2 * c + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have ht1 : n0 ≤ M ^ (2 * c + 2) := Nat.le_trans (by omega) hMpow_geM
    have hg_lin : g + 1 ≤ (c + K + 1) * M := by
      have hfl := floorLog2_le (u + 1)
      have h1 : c * floorLog2 (u + 1) ≤ c * M := Nat.mul_le_mul_left c (Nat.le_trans hfl huM)
      have h2 : K + 1 ≤ (K + 1) * M := Nat.le_mul_of_pos_right (K + 1) hM1
      have h3 : (c + K + 1) * M = c * M + (K + 1) * M := by
        rw [show c + K + 1 = c + (K + 1) by omega, Nat.add_mul]
      dsimp only [u] at h1
      omega
    have hq1 : (quotientRuleTables C G).length + 1 ≤ (4 ^ K + 1) * M ^ (2 * c) := by
      have hup : (u + 1) ^ (2 * c) ≤ M ^ (2 * c) := Nat.pow_le_pow_left huM (2 * c)
      have h1 := Nat.le_trans hq (Nat.mul_le_mul_left (4 ^ K) hup)
      have hpos : 1 ≤ M ^ (2 * c) := Nat.pow_pos hM1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have ht2 : u * (g + 1) * ((quotientRuleTables C G).length + 1) ≤
        ((c + K + 1) * (4 ^ K + 1)) * M ^ (2 * c + 2) := by
      have hu_le : u ≤ M := by omega
      have hs1 : u * (g + 1) ≤ (c + K + 1) * (M * M) := by
        calc u * (g + 1) ≤ M * ((c + K + 1) * M) := Nat.mul_le_mul hu_le hg_lin
          _ = (c + K + 1) * (M * M) := by rw [Nat.mul_left_comm]
      have hs2 : u * (g + 1) * ((quotientRuleTables C G).length + 1) ≤
          ((c + K + 1) * (4 ^ K + 1)) * (M * M * M ^ (2 * c)) := by
        calc u * (g + 1) * ((quotientRuleTables C G).length + 1)
            ≤ ((c + K + 1) * (M * M)) * ((4 ^ K + 1) * M ^ (2 * c)) := Nat.mul_le_mul hs1 hq1
          _ = ((c + K + 1) * (4 ^ K + 1)) * (M * M * M ^ (2 * c)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (M * M) (4 ^ K + 1), ← Nat.mul_assoc, Nat.mul_assoc]
      have hpow : M * M * M ^ (2 * c) = M ^ (2 * c + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (M * M) (M ^ (2 * c)), ← Nat.mul_assoc]
      rwa [hpow] at hs2
    refine ⟨hq, ?_, fun w hw s hd => (theorem_cutChain_trichotomy_exact C hw).2 s hd⟩
    unfold gate2GramCutQRAMCost
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ht1 ht2


/-! ============================================================================
    SECTION 6 (PILLAR 2A): Formal Super-Polynomial Falsification of BOTH
               `CutChain g = O(log |SLP|)` AND `truncZeros g = O(log |SLP|)`
               WITH Simultaneous Constant `W_ext = O(1)` (ALL `k : Nat`)
    ============================================================================ -/

def repeatStack : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, s => s ++ repeatStack n s

theorem repeatStack_add (a b : Nat) (s : List Nat) :
    repeatStack (a + b) s = repeatStack a s ++ repeatStack b s := by
  induction a with
  | zero => simp [repeatStack]
  | succ m ih => rw [Nat.succ_add]; simp only [repeatStack, ih, List.append_assoc]

theorem evalWord_nil_stack : ∀ (w : List Letter), evalWord w [] = []
  | [] => rfl
  | .pos _ :: ws => evalWord_nil_stack ws
  | .neg _ :: ws => evalWord_nil_stack ws

theorem stackLt_append_left : ∀ (p s t : List Nat), StackLt s t → StackLt (p ++ s) (p ++ t)
  | [], _, _, h => h
  | _ :: ps, s, t, h => .head_eq (stackLt_append_left ps s t h)

private theorem getLast?_cons_ne {α : Type} (x : α) : ∀ {xs : List α}, xs ≠ [] →
    (x :: xs).getLast? = xs.getLast?
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

private theorem getLast?_append_ne {α : Type} : ∀ (xs : List α) {ys : List α}, ys ≠ [] →
    (xs ++ ys).getLast? = ys.getLast?
  | [], _, _ => rfl
  | x :: xs, ys, hne => by
      have hne' : xs ++ ys ≠ [] := by intro h; exact hne (List.append_eq_nil_iff.mp h).2
      rw [List.cons_append, getLast?_cons_ne x hne', getLast?_append_ne xs hne]

private theorem replicate_add_list {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private theorem replicate_succ_append {α : Type} (m : Nat) (x : α) (rest : List α) :
    List.replicate m x ++ (x :: rest) = List.replicate (m + 1) x ++ rest := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (x :: ·) ih

-- 6A. Generic SLP Extension & Doubling-Chain Machinery

theorem expandSLP_append_left (G R : List WordSLPRule) :
    ∀ idx, idx < G.length → expandSLP (G ++ R) idx = expandSLP G idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      unfold expandSLP
      have hget : (G ++ R)[n]? = G[n]? := by
        rw [List.getElem?_append_left hn]
      rw [hget]
      cases hG : G[n]? with
      | none => rfl
      | some r =>
          cases r with
          | lit _ => rfl
          | cat i j =>
              dsimp only
              by_cases hlt : i < n ∧ j < n
              · rw [dif_pos hlt, dif_pos hlt,
                    ih i hlt.1 (Nat.lt_trans hlt.1 hn),
                    ih j hlt.2 (Nat.lt_trans hlt.2 hn)]
              · rw [dif_neg hlt, dif_neg hlt]

theorem wordSLPWF_append_one {G : List WordSLPRule} {r : WordSLPRule}
    (hG : WordSLPWF G) (hr : WordRuleWF G.length r) : WordSLPWF (G ++ [r]) := by
  intro idx hidx
  simp only [List.length_append, List.length_singleton] at hidx
  by_cases hlt : idx < G.length
  · rw [List.getElem_append_left hlt]; exact hG idx hlt
  · have heq : idx = G.length := by omega
    subst heq
    have hgr : (G ++ [r])[G.length] = r := by simp
    rw [hgr]; exact hr

theorem expandSLP_eq_cat {G : List WordSLPRule} {idx i j : Nat}
    (hget : G[idx]? = some (.cat i j)) (hi : i < idx) (hj : j < idx) :
    expandSLP G idx = expandSLP G i ++ expandSLP G j := by
  conv => lhs; rw [expandSLP]
  rw [hget]
  exact dif_pos ⟨hi, hj⟩

theorem expandSLP_eq_lit {G : List WordSLPRule} {idx : Nat} {a : Letter}
    (hget : G[idx]? = some (.lit a)) :
    expandSLP G idx = [a] := by
  conv => lhs; rw [expandSLP]
  rw [hget]

theorem expandSLP_append_cat (G : List WordSLPRule) {i j : Nat}
    (hi : i < G.length) (hj : j < G.length) :
    expandSLP (G ++ [.cat i j]) G.length = expandSLP G i ++ expandSLP G j := by
  conv => lhs; rw [expandSLP]
  have hget : (G ++ [.cat i j])[G.length]? = some (.cat i j) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hget]
  dsimp only
  rw [dif_pos ⟨hi, hj⟩, expandSLP_append_left G [.cat i j] i hi,
      expandSLP_append_left G [.cat i j] j hj]

theorem expandSLP_append_lit (G : List WordSLPRule) (a : Letter) :
    expandSLP (G ++ [.lit a]) G.length = [a] := by
  conv => lhs; rw [expandSLP]
  have hget : (G ++ [.lit a])[G.length]? = some (.lit a) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hget]

/-- Append `k` doubling gates to `G0`, squaring the last gate `k` times (`2^k` copies). -/
def buildPowChain (G0 : List WordSLPRule) : Nat → List WordSLPRule
  | 0 => G0
  | k + 1 =>
      let G' := buildPowChain G0 k
      G' ++ [.cat (G'.length - 1) (G'.length - 1)]

theorem buildPowChain_length (G0 : List WordSLPRule) :
    ∀ k : Nat, (buildPowChain G0 k).length = G0.length + k
  | 0 => rfl
  | k + 1 => by
      simp only [buildPowChain, List.length_append, List.length_singleton, buildPowChain_length G0 k]
      omega

theorem buildPowChain_wf {G0 : List WordSLPRule} (hG0 : WordSLPWF G0) (hne : 0 < G0.length) :
    ∀ k : Nat, WordSLPWF (buildPowChain G0 k)
  | 0 => hG0
  | k + 1 => by
      have ih := buildPowChain_wf hG0 hne k
      have hlen : 0 < (buildPowChain G0 k).length := by rw [buildPowChain_length]; omega
      exact wordSLPWF_append_one ih ⟨by omega, by omega⟩

theorem buildPowChain_expand_prefix (G0 : List WordSLPRule) :
    ∀ k idx, idx < G0.length → expandSLP (buildPowChain G0 k) idx = expandSLP G0 idx
  | 0, _, _ => rfl
  | k + 1, idx, hidx => by
      have hlt : idx < (buildPowChain G0 k).length := by rw [buildPowChain_length]; omega
      rw [buildPowChain, expandSLP_append_left _ _ idx hlt]
      exact buildPowChain_expand_prefix G0 k idx hidx

theorem buildPowChain_expand_step (G0 : List WordSLPRule) (hne : 0 < G0.length) :
    ∀ k i, i ≤ k →
      expandSLP (buildPowChain G0 k) (G0.length - 1 + i) =
        repeatWord (2 ^ i) (expandSLP G0 (G0.length - 1)) := by
  intro k
  induction k with
  | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [buildPowChain, Nat.add_zero, repeatWord, List.append_nil]
  | succ m ih =>
      intro i hi
      by_cases him : i ≤ m
      · have hlt : G0.length - 1 + i < (buildPowChain G0 m).length := by
          rw [buildPowChain_length]; omega
        rw [buildPowChain, expandSLP_append_left _ _ _ hlt]
        exact ih i him
      · have hieq : i = m + 1 := by omega
        subst hieq
        have hlen : (buildPowChain G0 m).length = G0.length - 1 + (m + 1) := by
          rw [buildPowChain_length]; omega
        have hprev : (buildPowChain G0 m).length - 1 = G0.length - 1 + m := by
          rw [buildPowChain_length]; omega
        have hlt : (buildPowChain G0 m).length - 1 < (buildPowChain G0 m).length := by
          rw [buildPowChain_length]; omega
        rw [buildPowChain, ← hlen, expandSLP_append_cat _ hlt hlt, hprev, ih m (Nat.le_refl m)]
        rw [← repeatWord_add, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ]; omega]

-- 6B. Family 1 (`wRun` / `slpRun k`): Exponential `CutChain g >= 2^k` vs Constant `W_ext <= 2`

def wRun (N : Nat) : List Letter :=
  [.pos 1, .neg 2] ++ repeatWord (N + 1) [.pos 1] ++ [.neg 2, .pos 3] ++ repeatWord (N + 1) [.neg 1]

theorem wRun_valid (N : Nat) : ValidWord (wRun N) := by
  unfold wRun
  refine validWord_append (validWord_append (validWord_append ?_ ?_) ?_) ?_
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide
  · exact validWord_repeat (fun a ha => by simp at ha; subst ha; decide)
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide
  · exact validWord_repeat (fun a ha => by simp at ha; subst ha; decide)

private theorem freelyReduced_rep_single (a : Letter) (hself : a ≠ invLetter a) :
    ∀ n : Nat, FreelyReduced (repeatWord n [a]) ∧
      (n = 0 ∨ (repeatWord n [a]).head? = some a) ∧
      (n = 0 ∨ (repeatWord n [a]).getLast? = some a)
  | 0 => ⟨trivial, Or.inl rfl, Or.inl rfl⟩
  | 1 => ⟨trivial, Or.inr rfl, Or.inr rfl⟩
  | m + 2 => by
      have ih := freelyReduced_rep_single a hself (m + 1)
      have hcons : repeatWord (m + 2) [a] = a :: repeatWord (m + 1) [a] := rfl
      have hhead : (repeatWord (m + 1) [a]).head? = some a := by
        rcases ih.2.1 with h | h
        · cases h
        · exact h
      have hlast : (repeatWord (m + 1) [a]).getLast? = some a := by
        rcases ih.2.2 with h | h
        · cases h
        · exact h
      refine ⟨?_, Or.inr rfl, Or.inr ?_⟩
      · have hfr : FreelyReduced ([a] ++ repeatWord (m + 1) [a]) :=
          freelyReduced_append_of_boundary trivial ih.1 (Or.inr rfl) (Or.inr hhead) hself
        exact hfr
      · have hne : repeatWord (m + 1) [a] ≠ [] := by simp [repeatWord]
        rw [hcons, getLast?_cons_ne a hne]
        exact hlast

theorem wRun_freelyReduced (N : Nat) : FreelyReduced (wRun N) := by
  unfold wRun
  have hp := freelyReduced_rep_single (.pos 1) (by decide) (N + 1)
  have hn := freelyReduced_rep_single (.neg 1) (by decide) (N + 1)
  have hp_h : (repeatWord (N + 1) [.pos 1]).head? = some (.pos 1) := by
    rcases hp.2.1 with h | h
    · cases h
    · exact h
  have hp_l : (repeatWord (N + 1) [.pos 1]).getLast? = some (.pos 1) := by
    rcases hp.2.2 with h | h
    · cases h
    · exact h
  have hn_h : (repeatWord (N + 1) [.neg 1]).head? = some (.neg 1) := by
    rcases hn.2.1 with h | h
    · cases h
    · exact h
  have h1 : FreelyReduced ([Letter.pos 1, Letter.neg 2] ++ repeatWord (N + 1) [Letter.pos 1]) :=
    freelyReduced_append_of_boundary ⟨by decide, trivial⟩ hp.1 (Or.inr rfl) (Or.inr hp_h) (by decide)
  have h1_l : ([Letter.pos 1, Letter.neg 2] ++ repeatWord (N + 1) [Letter.pos 1]).getLast? = some (.pos 1) := by
    have hne : repeatWord (N + 1) [Letter.pos 1] ≠ [] := by simp [repeatWord]
    rw [getLast?_append_ne _ hne]; exact hp_l
  have h2 : FreelyReduced (([Letter.pos 1, Letter.neg 2] ++ repeatWord (N + 1) [Letter.pos 1]) ++ [Letter.neg 2, Letter.pos 3]) :=
    freelyReduced_append_of_boundary h1 ⟨by decide, trivial⟩ (Or.inr h1_l) (Or.inr rfl) (by decide)
  have h2_l : (([Letter.pos 1, Letter.neg 2] ++ repeatWord (N + 1) [Letter.pos 1]) ++ [Letter.neg 2, Letter.pos 3]).getLast? = some (.pos 3) := by
    rw [getLast?_append_ne _ (by simp)]; rfl
  exact freelyReduced_append_of_boundary h2 hn.1 (Or.inr h2_l) (Or.inr hn_h) (by decide)

theorem evalWord_rep_pos1_on_one (m : Nat) (rest : List Nat) :
    evalWord (repeatWord m [.pos 1]) (1 :: rest) = List.replicate m 1 ++ (1 :: rest) := by
  induction m generalizing rest with
  | zero => rfl
  | succ k ih =>
      simp only [repeatWord, List.singleton_append, evalWord, actLetter, actPos]
      have h1 : ¬ (1 < 1) := Nat.lt_irrefl 1
      simp only [h1, ↓reduceIte]
      rw [ih (1 :: rest), replicate_succ_append]

theorem evalWord_rep_pos1_on_010 (m : Nat) (rest : List Nat) :
    evalWord (repeatWord (m + 1) [.pos 1]) (0 :: 1 :: 0 :: rest) =
      List.replicate (m + 1) 1 ++ (0 :: 0 :: rest) := by
  simp only [repeatWord, List.singleton_append, evalWord, actLetter, actPos]
  have h1 : ¬ (1 < 1) := Nat.lt_irrefl 1
  simp only [h1, ↓reduceIte]
  rw [evalWord_rep_pos1_on_one m (0 :: 0 :: rest), replicate_succ_append]

theorem evalWord_rep_pos1_on_zero (m : Nat) :
    evalWord (repeatWord (m + 1) [.pos 1]) [0] = List.replicate (m + 1) 1 ++ [0] := by
  simp only [repeatWord, List.singleton_append, evalWord, actLetter, actPos]
  rw [evalWord_rep_pos1_on_one m [0], replicate_succ_append]

theorem evalWord_rep_neg1_on_ones (m : Nat) (rest : List Nat) :
    evalWord (repeatWord m [.neg 1]) (List.replicate m 1 ++ (1 :: rest)) = 1 :: rest := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [repeatWord, List.replicate_succ, List.cons_append,
        evalWord, actLetter, actNeg]
      have h1 : ¬ (1 < 1) := Nat.lt_irrefl 1
      cases k with
      | zero => simp only [List.replicate_zero, List.nil_append, h1, ↓reduceIte]; rfl
      | succ r =>
          simp only [List.replicate_succ, List.cons_append, h1, ↓reduceIte]
          exact ih

theorem evalWord_wRun_zero (N : Nat) :
    evalWord (wRun N) [0] = [0, 1, 0] := by
  unfold wRun
  rw [evalWord_append, evalWord_append, evalWord_append]
  have hpre : evalWord [.pos 1, .neg 2] [0] = [0, 1, 0] := rfl
  rw [hpre, evalWord_rep_pos1_on_010 N []]
  have hmid : evalWord [.neg 2, .pos 3] (List.replicate (N + 1) 1 ++ [0, 0]) =
      List.replicate (N + 1) 1 ++ [0, 0] := by
    simp only [List.replicate_succ, List.cons_append, evalWord, actLetter, actNeg, actPos]
    rfl
  rw [hmid]
  have hrep : repeatWord (N + 1) [.neg 1] = repeatWord N [.neg 1] ++ [.neg 1] := by
    rw [repeatWord_add]; rfl
  have hstack : List.replicate (N + 1) 1 ++ [0, 0] = List.replicate N 1 ++ (1 :: [0, 0]) :=
    (replicate_succ_append N 1 [0, 0]).symm
  rw [hrep, evalWord_append, hstack, evalWord_rep_neg1_on_ones N [0, 0]]
  rfl

theorem invWord_repeat_single (a : Letter) :
    ∀ n : Nat, invWord (repeatWord n [a]) = repeatWord n [invLetter a]
  | 0 => rfl
  | n + 1 => by
      have h1 : repeatWord (n + 1) [a] = [a] ++ repeatWord n [a] := rfl
      have h2 : repeatWord (n + 1) [invLetter a] = repeatWord n [invLetter a] ++ [invLetter a] := by
        rw [repeatWord_add]; rfl
      rw [h1, invWord_append, invWord_repeat_single a n, h2]; rfl

/-- Exact exponential `CutChain` lower bound for `wRun N`: EVERY sound `CutChain g`
    certifying `wRun N` requires `N ≤ g`! -/
theorem theorem_wRun_cutChain_lower_bound (N : Nat) :
    ∀ g (C : CutChain g), C.certifies (wRun N) → N ≤ g := by
  intro g C hcert
  let u : Fin (N + 1) → List Letter := fun i =>
    [.pos 1, .neg 2] ++ repeatWord (N - i.1 + 1) [.pos 1]
  let v : Fin (N + 1) → List Letter := fun i =>
    repeatWord i.1 [.pos 1] ++ [.neg 2, .pos 3] ++ repeatWord (N + 1) [.neg 1]
  have hsplit : ∀ i : Fin (N + 1), u i ++ v i = wRun N := by
    intro i
    dsimp only [u, v]
    unfold wRun
    have hsum : (N - i.1 + 1) + i.1 = N + 1 := by omega
    have hrep : repeatWord (N - i.1 + 1) [Letter.pos 1] ++ repeatWord i.1 [Letter.pos 1] =
        repeatWord (N + 1) [Letter.pos 1] := by
      rw [← repeatWord_add, hsum]
    simp only [List.append_assoc]
    rw [← List.append_assoc (repeatWord (N - i.1 + 1) [Letter.pos 1]) (repeatWord i.1 [Letter.pos 1]), hrep]
  have hu_eval : ∀ i : Fin (N + 1),
      evalWord (u i) [0] = List.replicate (N - i.1 + 1) 1 ++ [0, 0] := by
    intro i
    dsimp only [u]
    rw [evalWord_append]
    have hpre : evalWord [.pos 1, .neg 2] [0] = [0, 1, 0] := rfl
    rw [hpre, evalWord_rep_pos1_on_010 (N - i.1) []]
  have hv_eval : ∀ i : Fin (N + 1),
      evalWord (invWord (v i)) [0] = List.replicate (N - i.1 + 1) 1 ++ [0] := by
    intro i
    dsimp only [v]
    rw [invWord_append, invWord_append, invWord_repeat_single, invWord_repeat_single]
    simp only [invLetter]
    rw [evalWord_append, evalWord_append, evalWord_rep_pos1_on_zero N]
    have hinv23 : invWord [.neg 2, .pos 3] = [.neg 3, .pos 2] := rfl
    rw [hinv23]
    have hmid : evalWord [.neg 3, .pos 2] (List.replicate (N + 1) 1 ++ [0]) =
        List.replicate (N + 1) 1 ++ [0] := by
      simp only [List.replicate_succ, List.cons_append, evalWord, actLetter, actNeg, actPos]
      rfl
    rw [hmid]
    have hstack : List.replicate (N + 1) 1 ++ [0] =
        List.replicate i.1 1 ++ (1 :: (List.replicate (N - i.1) 1 ++ [0])) := by
      have hsum : i.1 + (1 + (N - i.1)) = N + 1 := by omega
      have hrep := replicate_add_list i.1 (1 + (N - i.1)) 1
      rw [hsum] at hrep
      rw [hrep, replicate_add_list 1 (N - i.1) 1, List.append_assoc, List.append_assoc]
      rfl
    rw [hstack, evalWord_rep_neg1_on_ones i.1 (List.replicate (N - i.1) 1 ++ [0])]
    rw [List.replicate_succ, List.cons_append]
  have hdisj : ∀ i j : Fin (N + 1), i.1 < j.1 →
      StackLe (evalWord (u i) [0]) (evalWord (invWord (v j)) [0]) := by
    intro i j hij
    rw [hu_eval i, hv_eval j]
    left
    have hlen : N - i.1 + 1 = (N - j.1 + 1) + ((N - i.1) - (N - j.1)) := by omega
    have hpos : 0 < (N - i.1) - (N - j.1) := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hlen, hd, replicate_add_list, List.append_assoc]
    apply stackLt_append_left
    simp only [List.replicate_succ, List.cons_append]
    exact .head_gt (by omega)
  have hbound := theorem_cutChain_interval_stabbing_lower_bound (wRun_valid N) u v hsplit hdisj C hcert
  omega

/-- Linear-size acyclic `WordSLP` generating `wRun (2^k)` in `2 * k + 11` gates! -/
def slpRun (k : Nat) : List WordSLPRule :=
  let g1 := buildPowChain [.lit (.pos 1)] k
  let g2 := g1 ++ [.cat k 0, .lit (.neg 1)]
  let g3 := buildPowChain g2 k
  g3 ++ [
    .cat (2 * k + 2) (k + 2),
    .lit (.neg 2),
    .lit (.pos 3),
    .cat 0 (2 * k + 4),
    .cat (2 * k + 6) (k + 1),
    .cat (2 * k + 4) (2 * k + 5),
    .cat (2 * k + 8) (2 * k + 3),
    .cat (2 * k + 7) (2 * k + 9)
  ]

theorem slpRun_props (k : Nat) :
    (slpRun k).length = 2 * k + 11 ∧
    WordSLPWF (slpRun k) ∧
    expandSLP (slpRun k) (2 * k + 10) = wRun (2 ^ k) := by
  let g1 := buildPowChain [.lit (.pos 1)] k
  let g2 := g1 ++ [.cat k 0, .lit (.neg 1)]
  let g3 := buildPowChain g2 k
  have hg1_len : g1.length = k + 1 := by
    dsimp only [g1]; rw [buildPowChain_length]; simp [Nat.add_comm]
  have hg2_len : g2.length = k + 3 := by
    dsimp only [g2]; simp [hg1_len]
  have hg3_len : g3.length = 2 * k + 3 := by
    dsimp only [g3]; rw [buildPowChain_length, hg2_len]; omega
  have hg1_wf : WordSLPWF g1 :=
    buildPowChain_wf (fun idx h => by
      simp at h; subst h; exact Nat.zero_lt_one) (by simp) k
  have hg2_wf : WordSLPWF g2 := by
    have h1 : WordSLPWF (g1 ++ [.cat k 0]) :=
      wordSLPWF_append_one hg1_wf ⟨by omega, by omega⟩
    have h2 : g2 = (g1 ++ [.cat k 0]) ++ [.lit (.neg 1)] := by simp [g2, List.append_assoc]
    rw [h2]; exact wordSLPWF_append_one h1 (Nat.zero_lt_one)
  have hg3_wf : WordSLPWF g3 := buildPowChain_wf hg2_wf (by omega) k
  have hlen_tot : (slpRun k).length = 2 * k + 11 := by
    change (g3 ++ [WordSLPRule.cat (2 * k + 2) (k + 2), .lit (.neg 2), .lit (.pos 3),
      .cat 0 (2 * k + 4), .cat (2 * k + 6) (k + 1), .cat (2 * k + 4) (2 * k + 5),
      .cat (2 * k + 8) (2 * k + 3), .cat (2 * k + 7) (2 * k + 9)]).length = 2 * k + 11
    simp [hg3_len]
  have hwf_tot : WordSLPWF (slpRun k) := by
    intro idx hidx
    rw [hlen_tot] at hidx
    by_cases hlt3 : idx < g3.length
    · dsimp only [slpRun]; rw [List.getElem_append_left hlt3]; exact hg3_wf idx hlt3
    · dsimp only [slpRun]
      rw [List.getElem_append_right (by omega : g3.length ≤ idx)]
      have h0 : idx - g3.length = 0 ∨ idx - g3.length = 1 ∨ idx - g3.length = 2 ∨
                idx - g3.length = 3 ∨ idx - g3.length = 4 ∨ idx - g3.length = 5 ∨
                idx - g3.length = 6 ∨ idx - g3.length = 7 := by omega
      rcases h0 with h | h | h | h | h | h | h | h <;>
        simp [h, WordRuleWF, Letter.isValid, Letter.idx] <;> omega
  -- Compute expansions step by step
  have he_base0 : expandSLP [.lit (.pos 1)] 0 = [.pos 1] := by rw [expandSLP]; rfl
  have he_0 : expandSLP g1 0 = [.pos 1] := by
    dsimp only [g1]; rw [buildPowChain_expand_prefix [.lit (.pos 1)] k 0 (by simp), he_base0]
  have he_k : expandSLP g1 k = repeatWord (2 ^ k) [.pos 1] := by
    have h := buildPowChain_expand_step [.lit (.pos 1)] (by simp) k k (Nat.le_refl k)
    simpa [g1, he_base0] using h
  have he_k1_g2 : expandSLP g2 (k + 1) = repeatWord (2 ^ k + 1) [.pos 1] := by
    have h2 : g2 = (g1 ++ [WordSLPRule.cat k 0]) ++ [WordSLPRule.lit (.neg 1)] := by
      simp [g2, List.append_assoc]
    rw [h2, expandSLP_append_left (g1 ++ [WordSLPRule.cat k 0]) [WordSLPRule.lit (.neg 1)] (k + 1) (by simp [hg1_len])]
    have hcat := expandSLP_append_cat g1 (i := k) (j := 0) (by omega) (by omega)
    rw [hg1_len] at hcat
    rw [hcat, he_k, he_0, repeatWord_add]; rfl
  have he_k2_g2 : expandSLP g2 (k + 2) = [.neg 1] := by
    have h2 : g2 = (g1 ++ [WordSLPRule.cat k 0]) ++ [WordSLPRule.lit (.neg 1)] := by
      simp [g2, List.append_assoc]
    have hlen1 : (g1 ++ [WordSLPRule.cat k 0]).length = k + 2 := by simp [hg1_len]
    rw [h2, ← hlen1, expandSLP_append_lit]
  have he_0_g3 : expandSLP g3 0 = [.pos 1] := by
    dsimp only [g3]
    rw [buildPowChain_expand_prefix g2 k 0 (by omega)]
    dsimp only [g2]; rw [expandSLP_append_left g1 _ 0 (by omega)]; exact he_0
  have he_k1_g3 : expandSLP g3 (k + 1) = repeatWord (2 ^ k + 1) [.pos 1] := by
    dsimp only [g3]; rw [buildPowChain_expand_prefix g2 k (k + 1) (by omega)]; exact he_k1_g2
  have he_k2_g3 : expandSLP g3 (k + 2) = [.neg 1] := by
    dsimp only [g3]; rw [buildPowChain_expand_prefix g2 k (k + 2) (by omega)]; exact he_k2_g2
  have he_2k2_g3 : expandSLP g3 (2 * k + 2) = repeatWord (2 ^ k) [.neg 1] := by
    have h := buildPowChain_expand_step g2 (by omega) k k (Nat.le_refl k)
    have hidx : g2.length - 1 + k = 2 * k + 2 := by omega
    have hbase : g2.length - 1 = k + 2 := by omega
    rw [hidx, hbase, he_k2_g2] at h; exact h
  have hS_pre : ∀ idx, idx < g3.length → expandSLP (slpRun k) idx = expandSLP g3 idx :=
    fun idx hi => expandSLP_append_left g3 _ idx hi
  have hgetS : ∀ j, j < 8 → (slpRun k)[2 * k + 3 + j]? =
      ([WordSLPRule.cat (2 * k + 2) (k + 2), .lit (.neg 2), .lit (.pos 3),
        .cat 0 (2 * k + 4), .cat (2 * k + 6) (k + 1), .cat (2 * k + 4) (2 * k + 5),
        .cat (2 * k + 8) (2 * k + 3), .cat (2 * k + 7) (2 * k + 9)])[j]? := by
    intro j _
    dsimp only [slpRun]
    rw [List.getElem?_append_right (by omega : g3.length ≤ 2 * k + 3 + j), hg3_len]
    simp [Nat.add_sub_cancel_left]
  have he_2k3 : expandSLP (slpRun k) (2 * k + 3) = repeatWord (2 ^ k + 1) [.neg 1] := by
    have hg : (slpRun k)[2 * k + 3]? = some (.cat (2 * k + 2) (k + 2)) := by
      simpa using hgetS 0 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), hS_pre _ (by omega), hS_pre _ (by omega),
        he_2k2_g3, he_k2_g3, repeatWord_add]; rfl
  have he_2k4 : expandSLP (slpRun k) (2 * k + 4) = [.neg 2] :=
    expandSLP_eq_lit (by simpa using hgetS 1 (by omega))
  have he_2k5 : expandSLP (slpRun k) (2 * k + 5) = [.pos 3] :=
    expandSLP_eq_lit (by simpa using hgetS 2 (by omega))
  have he_2k6 : expandSLP (slpRun k) (2 * k + 6) = [.pos 1, .neg 2] := by
    have hg : (slpRun k)[2 * k + 6]? = some (.cat 0 (2 * k + 4)) := by
      simpa using hgetS 3 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), hS_pre 0 (by omega), he_0_g3, he_2k4]; rfl
  have he_2k7 : expandSLP (slpRun k) (2 * k + 7) = [.pos 1, .neg 2] ++ repeatWord (2 ^ k + 1) [.pos 1] := by
    have hg : (slpRun k)[2 * k + 7]? = some (.cat (2 * k + 6) (k + 1)) := by
      simpa using hgetS 4 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_2k6, hS_pre _ (by omega), he_k1_g3]
  have he_2k8 : expandSLP (slpRun k) (2 * k + 8) = [.neg 2, .pos 3] := by
    have hg : (slpRun k)[2 * k + 8]? = some (.cat (2 * k + 4) (2 * k + 5)) := by
      simpa using hgetS 5 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_2k4, he_2k5]; rfl
  have he_2k9 : expandSLP (slpRun k) (2 * k + 9) = [.neg 2, .pos 3] ++ repeatWord (2 ^ k + 1) [.neg 1] := by
    have hg : (slpRun k)[2 * k + 9]? = some (.cat (2 * k + 8) (2 * k + 3)) := by
      simpa using hgetS 6 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_2k8, he_2k3]
  have he_2k10 : expandSLP (slpRun k) (2 * k + 10) = wRun (2 ^ k) := by
    have hg : (slpRun k)[2 * k + 10]? = some (.cat (2 * k + 7) (2 * k + 9)) := by
      simpa using hgetS 7 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_2k7, he_2k9]
    unfold wRun; simp [List.append_assoc]
  exact ⟨hlen_tot, hwf_tot, he_2k10⟩

/-- Helper lemma: single exact-match record `p = s_in, lo = d+1, hi = d+1, q = s_out` is
    semantically sound on all valid stacks over `{0..d}` whenever `evalWord w s_in = s_out`. -/
private theorem singleExactRec_wf_and_sound {d : Nat} {w : List Letter} {s_in s_out : List Nat}
    (heval : evalWord w s_in = s_out) :
    let r : RangeRec := ⟨s_in, d + 1, d + 1, s_out, true⟩
    WFRangeTable d [r] ∧
    RangeTableSoundFor d w [r] ∧
    W_ext [r] = 1 ∧ W_range [r] = 1 ∧ V_dag [r] = 1 ∧
    r.matchesStack d s_in ∧ r.applyStack s_in = s_out := by
  intro r
  have hmatch : r.matchesStack d s_in := by
    refine ⟨d + 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
    unfold nextGuardAfter
    simp [r]
  have happly : r.applyStack s_in = s_out := by
    simp [RangeRec.applyStack, r]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, hmatch, happly⟩
  · intro x hx; simp at hx; subst hx; dsimp only [r]; omega
  · intro x hx; simp at hx; subst hx; dsimp only [r]; omega
  · simp [r]
  · intro x hx hf; simp at hx; subst hx; cases hf
  · intro x hx s hs hm
    simp at hx; subst hx
    rcases hm with ⟨g, hng, hlo, hhi⟩
    dsimp only [r] at hlo hhi hng
    have hge : g = d + 1 := by omega
    subst hge
    unfold nextGuardAfter at hng
    split at hng
    · rename_i hpref
      cases hdrop : s.drop s_in.length with
      | nil =>
          have hs_eq : s = s_in := by
            have := List.take_append_drop s_in.length s
            rw [hpref.2, hdrop, List.append_nil] at this
            exact this.symm
          subst hs_eq
          simpa [RangeRec.applyStack, r, hdrop] using heval.symm
      | cons c rest =>
          rw [hdrop] at hng
          injection hng with hc
          have hcmem : c ∈ s := by
            have h1 : c ∈ s.drop s_in.length := by rw [hdrop]; simp
            exact List.mem_of_mem_drop h1
          have hcle := hs.2 c hcmem
          omega
    · cases hng

/-- Sound 2-record `WFRangeTable 3` for `repeatWord (m + 1) [.pos 1]` covering BOTH
    `[0, 1, 0]` AND every `1 :: rest`, with `W_ext = 2, W_range = 2, V_dag = 1`. -/
private theorem repPos1_table_sound (m : Nat) :
    let T : RangeTable :=
      [⟨[0, 1], 0, 0, List.replicate (m + 1) 1 ++ [0], true⟩,
       ⟨[], 1, 1, List.replicate (m + 1) 1, false⟩]
    WFRangeTable 3 T ∧
    RangeTableSoundFor 3 (repeatWord (m + 1) [.pos 1]) T ∧
    W_ext T ≤ 2 ∧ W_range T = 2 ∧ V_dag T = 1 := by
  intro T
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl⟩
  · intro r hr; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega
  · intro r hr; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega
  · simp [T, RangeRec.extKey]
  · intro r hr hnrp; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · cases hnrp
    · rfl
  · intro r hr s _ hm
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases hm with ⟨g, hng, hlo, hhi⟩
      dsimp only at hlo hhi hng
      have hg0 : g = 0 := by omega
      subst hg0
      unfold nextGuardAfter at hng
      dsimp only [List.length_cons, List.length_nil] at hng
      split at hng
      · rename_i hpref
        cases hdrop : s.drop 2 with
        | nil => rw [hdrop] at hng; injection hng with h4; omega
        | cons c rest =>
            rw [hdrop] at hng; injection hng with hc; subst hc
            have hs_eq : s = 0 :: 1 :: 0 :: rest := by
              have h1 := List.take_append_drop 2 s
              rw [hpref.2, hdrop] at h1; exact h1.symm
            rw [hs_eq]
            simp only [RangeRec.applyStack, List.length_cons, List.length_nil, List.drop_succ_cons,
              List.drop_zero, evalWord_rep_pos1_on_010 m rest, List.append_assoc, List.cons_append,
              List.nil_append]
      · cases hng
    · rcases hm with ⟨g, hng, hlo, hhi⟩
      dsimp only at hlo hhi hng
      have hg1 : g = 1 := by omega
      subst hg1
      unfold nextGuardAfter at hng
      dsimp only [List.length_nil] at hng
      split at hng
      · cases s with
        | nil => simp at hng
        | cons c rest =>
            simp at hng; subst hng
            simp only [RangeRec.applyStack, List.length_nil, List.drop_zero,
              evalWord_rep_pos1_on_one (m + 1) rest]
      · cases hng
  · exact Nat.le_trans (dedupList_length_le _) (by simp [T])

/-- **Theorem 6A (`theorem_exponential_cutChain_vs_const_Wext_all_k`)**:
    For EVERY `k : Nat`, `slpRun k` is a well-formed acyclic `WordSLP` of linear size `2 * k + 11`
    over `d = 3`, expanding to freely reduced `wRun (2^k)` (`evalWord (wRun (2^k)) [0] = [0, 1, 0] > [0]`),
    such that:
    1. EVERY sound `CutChain g` certifying `wRun (2^k)` requires **`2^k ≤ g`** (exponential in `|slpRun k|`!);
    2. SIMULTANEOUSLY, BOTH the root `wRun (2^k)` AND every doubling gate `repeatWord (2^i) [.pos 1]`
       have 100% semantically sound `WFRangeTable 3` tables with **`W_ext ≤ 2, W_range ≤ 2, V_dag ≤ 1`**
       (strict constant `O(1)`, root `W_ext = 1` matching `[0]`!). -/
theorem theorem_exponential_cutChain_vs_const_Wext_all_k (k : Nat) :
    let G := slpRun k
    let w := expandSLP G (2 * k + 10)
    G.length = 2 * k + 11 ∧
    WordSLPWF G ∧
    w = wRun (2 ^ k) ∧
    FreelyReduced w ∧
    evalWord w [0] = [0, 1, 0] ∧
    StackLt [0] (evalWord w [0]) ∧
    (∀ g (C : CutChain g), C.certifies w → 2 ^ k ≤ g) ∧
    (∃ T_root : RangeTable,
      WFRangeTable 3 T_root ∧ RangeTableSoundFor 3 w T_root ∧
      W_ext T_root = 1 ∧ W_range T_root = 1 ∧ V_dag T_root = 1 ∧
      ∃ r ∈ T_root, r.matchesStack 3 [0] ∧ r.applyStack [0] = [0, 1, 0]) ∧
    (∀ i, i ≤ k →
      ∃ T_i : RangeTable,
        WFRangeTable 3 T_i ∧ RangeTableSoundFor 3 (repeatWord (2 ^ i) [.pos 1]) T_i ∧
        W_ext T_i ≤ 2 ∧ W_range T_i = 2 ∧ V_dag T_i = 1) := by
  intro G w
  have hp := slpRun_props k
  have hw : w = wRun (2 ^ k) := hp.2.2
  have hev : evalWord w [0] = [0, 1, 0] := by rw [hw]; exact evalWord_wRun_zero (2 ^ k)
  have hgt : StackLt [0] (evalWord w [0]) := by rw [hev]; exact .head_eq (.nil_cons 1 [0])
  have hrt := singleExactRec_wf_and_sound (d := 3) hev
  refine ⟨hp.1, hp.2.1, hw, by rw [hw]; exact wRun_freelyReduced (2 ^ k), hev, hgt,
    fun g C hc => theorem_wRun_cutChain_lower_bound (2 ^ k) g C (hw ▸ hc), ?_, ?_⟩
  · refine ⟨[⟨[0], 4, 4, [0, 1, 0], true⟩], hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1,
      hrt.2.2.2.2.1, ⟨[0], 4, 4, [0, 1, 0], true⟩, by simp, hrt.2.2.2.2.2.1, hrt.2.2.2.2.2.2⟩
  · intro i _
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    have ht := repPos1_table_sound m
    exact ⟨_, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

-- 6C. Family 2 (`wSeg` / `slpSeg k`): SIMULTANEOUS Exponential `truncZeros g` Failure
--     AND Exponential `CutChain g >= 2^k` vs Strict Constant `W_ext = 1`!

def blkSeg1 : List Letter := [.neg 3, .pos 1, .pos 2]
def blkSeg2 : List Letter := [.neg 2, .neg 1, .pos 3]
def preSeg : List Letter := [.pos 2, .neg 3, .pos 2]
def midPreSeg (N : Nat) : List Letter := preSeg ++ repeatWord N blkSeg1
def sufSeg (N : Nat) : List Letter := [.pos 1] ++ repeatWord N blkSeg2 ++ [.neg 2]
def wSeg (N : Nat) : List Letter := midPreSeg N ++ sufSeg N

theorem blkSeg1_valid : ValidWord blkSeg1 := by
  intro a ha; simp [blkSeg1] at ha; rcases ha with rfl | rfl | rfl <;> decide

theorem blkSeg2_valid : ValidWord blkSeg2 := by
  intro a ha; simp [blkSeg2] at ha; rcases ha with rfl | rfl | rfl <;> decide

theorem preSeg_valid : ValidWord preSeg := by
  intro a ha; simp [preSeg] at ha; rcases ha with rfl | rfl | rfl <;> decide

theorem midPreSeg_valid (N : Nat) : ValidWord (midPreSeg N) :=
  validWord_append preSeg_valid (validWord_repeat blkSeg1_valid)

theorem sufSeg_valid (N : Nat) : ValidWord (sufSeg N) :=
  validWord_append (validWord_append (fun a ha => by simp at ha; subst ha; decide)
    (validWord_repeat blkSeg2_valid)) (fun a ha => by simp at ha; subst ha; decide)

theorem wSeg_valid (N : Nat) : ValidWord (wSeg N) :=
  validWord_append (midPreSeg_valid N) (sufSeg_valid N)

theorem invWord_blkSeg1 : invWord blkSeg1 = blkSeg2 := rfl
theorem invWord_blkSeg2 : invWord blkSeg2 = blkSeg1 := rfl

theorem invWord_repeat_word (w : List Letter) :
    ∀ n : Nat, invWord (repeatWord n w) = repeatWord n (invWord w)
  | 0 => rfl
  | n + 1 => by
      have h1 : repeatWord (n + 1) w = w ++ repeatWord n w := rfl
      have h2 : repeatWord (n + 1) (invWord w) = repeatWord n (invWord w) ++ invWord w := by
        rw [repeatWord_add]; simp [repeatWord]
      rw [h1, invWord_append, invWord_repeat_word w n, h2]

private theorem freelyReduced_repeat_blk {blk : List Letter} {h l : Letter}
    (hfr : FreelyReduced blk) (hh : blk.head? = some h) (hl : blk.getLast? = some l)
    (hne : blk ≠ []) (hjoin : l ≠ invLetter h) :
    ∀ n : Nat, FreelyReduced (repeatWord n blk) ∧
      (n = 0 ∨ (repeatWord n blk).head? = some h) ∧
      (n = 0 ∨ (repeatWord n blk).getLast? = some l)
  | 0 => ⟨trivial, Or.inl rfl, Or.inl rfl⟩
  | 1 => by
      simp only [repeatWord, List.append_nil]
      exact ⟨hfr, Or.inr hh, Or.inr hl⟩
  | m + 2 => by
      have ih := freelyReduced_repeat_blk hfr hh hl hne hjoin (m + 1)
      have hih_h : (repeatWord (m + 1) blk).head? = some h := by
        rcases ih.2.1 with h0 | h0
        · cases h0
        · exact h0
      have hih_l : (repeatWord (m + 1) blk).getLast? = some l := by
        rcases ih.2.2 with h0 | h0
        · cases h0
        · exact h0
      have hne_rep : repeatWord (m + 1) blk ≠ [] := by
        intro h0; rw [h0] at hih_h; cases hih_h
      have hhead_app : (blk ++ repeatWord (m + 1) blk).head? = some h := by
        cases blk with
        | nil => exact False.elim (hne rfl)
        | cons x xs => simpa using hh
      have hlast_app : (blk ++ repeatWord (m + 1) blk).getLast? = some l := by
        rw [getLast?_append_ne _ hne_rep]; exact hih_l
      exact ⟨freelyReduced_append_of_boundary hfr ih.1 (Or.inr hl) (Or.inr hih_h) hjoin,
             Or.inr hhead_app, Or.inr hlast_app⟩

theorem wSeg_freelyReduced (N : Nat) : FreelyReduced (wSeg N) := by
  have hb1 := freelyReduced_repeat_blk (blk := blkSeg1) (h := .neg 3) (l := .pos 2)
    ⟨by decide, ⟨by decide, trivial⟩⟩ rfl rfl (by simp [blkSeg1]) (by decide) N
  have hb2 := freelyReduced_repeat_blk (blk := blkSeg2) (h := .neg 2) (l := .pos 3)
    ⟨by decide, ⟨by decide, trivial⟩⟩ rfl rfl (by simp [blkSeg2]) (by decide) N
  have hpre_fr : FreelyReduced preSeg := ⟨by decide, ⟨by decide, trivial⟩⟩
  cases N with
  | zero =>
      unfold wSeg midPreSeg sufSeg preSeg
      simp only [repeatWord, List.append_nil]
      exact ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩
  | succ m =>
      have hb1_h : (repeatWord (m + 1) blkSeg1).head? = some (.neg 3) := by
        rcases hb1.2.1 with h | h
        · cases h
        · exact h
      have hb1_l : (repeatWord (m + 1) blkSeg1).getLast? = some (.pos 2) := by
        rcases hb1.2.2 with h | h
        · cases h
        · exact h
      have hb2_h : (repeatWord (m + 1) blkSeg2).head? = some (.neg 2) := by
        rcases hb2.2.1 with h | h
        · cases h
        · exact h
      have hb2_l : (repeatWord (m + 1) blkSeg2).getLast? = some (.pos 3) := by
        rcases hb2.2.2 with h | h
        · cases h
        · exact h
      have hne1 : repeatWord (m + 1) blkSeg1 ≠ [] := by intro h0; rw [h0] at hb1_h; cases hb1_h
      have hne2 : repeatWord (m + 1) blkSeg2 ≠ [] := by intro h0; rw [h0] at hb2_h; cases hb2_h
      have hmid : FreelyReduced (midPreSeg (m + 1)) :=
        freelyReduced_append_of_boundary hpre_fr hb1.1 (Or.inr rfl) (Or.inr hb1_h) (by decide)
      have hmid_l : (midPreSeg (m + 1)).getLast? = some (.pos 2) := by
        unfold midPreSeg; rw [getLast?_append_ne _ hne1]; exact hb1_l
      have hs1 : FreelyReduced ([Letter.pos 1] ++ repeatWord (m + 1) blkSeg2) :=
        freelyReduced_append_of_boundary trivial hb2.1 (Or.inr rfl) (Or.inr hb2_h) (by decide)
      have hs1_l : ([Letter.pos 1] ++ repeatWord (m + 1) blkSeg2).getLast? = some (.pos 3) := by
        rw [getLast?_append_ne _ hne2]; exact hb2_l
      have hsuf : FreelyReduced (sufSeg (m + 1)) :=
        freelyReduced_append_of_boundary hs1 trivial (Or.inr hs1_l) (Or.inr rfl) (by decide)
      have hsuf_h : (sufSeg (m + 1)).head? = some (.pos 1) := rfl
      exact freelyReduced_append_of_boundary hmid hsuf (Or.inr hmid_l) (Or.inr hsuf_h) (by decide)

theorem evalWord_blkSeg1_on_two (rest : List Nat) :
    evalWord blkSeg1 (2 :: rest) = 2 :: 1 :: 0 :: 2 :: rest := rfl

theorem evalWord_rep_blkSeg1_on_two (m : Nat) (rest : List Nat) :
    evalWord (repeatWord m blkSeg1) (2 :: rest) = repeatStack m [2, 1, 0] ++ (2 :: rest) := by
  induction m generalizing rest with
  | zero => rfl
  | succ k ih =>
      simp only [repeatWord, evalWord_append, evalWord_blkSeg1_on_two]
      rw [ih (1 :: 0 :: 2 :: rest)]
      have hcomm : repeatStack k [2, 1, 0] ++ (2 :: 1 :: 0 :: 2 :: rest) =
          repeatStack (k + 1) [2, 1, 0] ++ (2 :: rest) := by
        rw [repeatStack_add k 1 [2, 1, 0], List.append_assoc]
        rfl
      exact hcomm

theorem evalWord_blkSeg2_on_block (rest : List Nat) :
    evalWord blkSeg2 (2 :: 1 :: 0 :: 2 :: rest) = 2 :: rest := rfl

theorem evalWord_rep_blkSeg2_on_blocks (m : Nat) (rest : List Nat) :
    evalWord (repeatWord m blkSeg2) (repeatStack m [2, 1, 0] ++ (2 :: rest)) = 2 :: rest := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [repeatWord, repeatStack, List.cons_append, List.nil_append, evalWord_append]
      cases k with
      | zero =>
          simp only [repeatStack, List.nil_append, repeatWord]
          exact evalWord_blkSeg2_on_block rest
      | succ r =>
          simp only [repeatStack, List.cons_append, List.nil_append] at ih ⊢
          rw [evalWord_blkSeg2_on_block]
          exact ih

theorem evalWord_midPreSeg_zero (N : Nat) :
    evalWord (midPreSeg N) [0] = repeatStack N [2, 1, 0] ++ [2, 0, 0] := by
  unfold midPreSeg
  rw [evalWord_append]
  have hpre : evalWord preSeg [0] = [2, 0, 0] := rfl
  rw [hpre, evalWord_rep_blkSeg1_on_two N [0, 0]]

theorem evalWord_wSeg_zero (N : Nat) :
    evalWord (wSeg N) [0] = [0, 2, 0] := by
  unfold wSeg sufSeg
  rw [evalWord_append, evalWord_midPreSeg_zero N, evalWord_append, evalWord_append]
  have hp1 : evalWord [.pos 1] (repeatStack N [2, 1, 0] ++ [2, 0, 0]) =
      repeatStack N [2, 1, 0] ++ [2, 0, 0] := by
    cases N with
    | zero => rfl
    | succ r => simp only [repeatStack, List.cons_append]; rfl
  rw [hp1, evalWord_rep_blkSeg2_on_blocks N [0, 0]]
  rfl

theorem evalWord_inv_sufSeg_zero (N : Nat) :
    evalWord (invWord (sufSeg N)) [0] = repeatStack N [2, 1, 0] ++ [2, 0] := by
  unfold sufSeg
  rw [invWord_append, invWord_append, invWord_repeat_word, invWord_blkSeg2]
  have h1 : invWord [.neg 2] = [.pos 2] := rfl
  have h2 : invWord [.pos 1] = [.neg 1] := rfl
  rw [h1, h2, evalWord_append, evalWord_append]
  have hp2 : evalWord [.pos 2] [0] = [2, 0] := rfl
  rw [hp2, evalWord_rep_blkSeg1_on_two N [0]]
  cases N with
  | zero => rfl
  | succ r => simp only [repeatStack, List.cons_append]; rfl

theorem truncZeros_rep210 : ∀ (m : Nat) (tail : List Nat),
    truncZeros m (repeatStack m [2, 1, 0] ++ tail) = repeatStack m [2, 1, 0]
  | 0, _ => by simp [repeatStack, truncZeros]
  | k + 1, tail => by
      simp only [repeatStack, List.cons_append, List.nil_append, truncZeros]
      rw [truncZeros_rep210 k tail]

/-- **Exact Exponential `truncZeros` Failure on `wSeg N`**:
    For EVERY `g ≤ N`, applying `truncZeros g` at the midpoint of `wSeg N` causes the
    suffix `sufSeg N` to evaluate STRICTLY BELOW `[0]` (`StackLt ... [0]`)! -/
theorem theorem_wSeg_truncZeros_fails_all_le (N : Nat) :
    ∀ g, g ≤ N →
      StackLt (evalWord (sufSeg N) (truncZeros g (evalWord (midPreSeg N) [0]))) [0] := by
  intro g hg
  cases g with
  | zero =>
      simp only [truncZeros, evalWord_nil_stack]
      exact .nil_cons 0 []
  | succ g' =>
      apply theorem_truncZeros_failure_of_deep_diff (Nat.succ_pos g') (midPreSeg_valid N) (sufSeg_valid N)
      have hmono := truncZeros_mono_g (evalWord (midPreSeg N) [0]) hg
      have hdropN : StackLt (truncZeros N (evalWord (midPreSeg N) [0])) (evalWord (invWord (sufSeg N)) [0]) := by
        rw [evalWord_midPreSeg_zero N, evalWord_inv_sufSeg_zero N, truncZeros_rep210 N [2, 0, 0]]
        have hlt0 := stackLt_append_left (repeatStack N [2, 1, 0]) [] [2, 0] (.nil_cons 2 [0])
        rwa [List.append_nil] at hlt0
      exact StackLe.trans_lt hmono hdropN

/-- **Exact Exponential `CutChain` Lower Bound on `wSeg N`**:
    EVERY sound `CutChain g` certifying `wSeg N` requires `N ≤ g`! -/
theorem theorem_wSeg_cutChain_lower_bound (N : Nat) :
    ∀ g (C : CutChain g), C.certifies (wSeg N) → N ≤ g := by
  intro g C hcert
  let u : Fin (N + 1) → List Letter := fun i => preSeg ++ repeatWord (N - i.1) blkSeg1
  let v : Fin (N + 1) → List Letter := fun i => repeatWord i.1 blkSeg1 ++ sufSeg N
  have hsplit : ∀ i : Fin (N + 1), u i ++ v i = wSeg N := by
    intro i
    dsimp only [u, v]
    unfold wSeg midPreSeg
    have hsum : (N - i.1) + i.1 = N := by omega
    rw [List.append_assoc preSeg, ← List.append_assoc (repeatWord (N - i.1) blkSeg1),
        ← repeatWord_add, hsum, ← List.append_assoc]
  have hu_eval : ∀ i : Fin (N + 1),
      evalWord (u i) [0] = repeatStack (N - i.1) [2, 1, 0] ++ [2, 0, 0] := fun i =>
    evalWord_midPreSeg_zero (N - i.1)
  have hv_eval : ∀ i : Fin (N + 1),
      evalWord (invWord (v i)) [0] = repeatStack (N - i.1) [2, 1, 0] ++ [2, 0] := by
    intro i
    dsimp only [v]
    rw [invWord_append, invWord_repeat_word, invWord_blkSeg1, evalWord_append, evalWord_inv_sufSeg_zero N]
    have hsum : i.1 + (N - i.1) = N := by omega
    have hstack : repeatStack N [2, 1, 0] ++ [2, 0] =
        repeatStack i.1 [2, 1, 0] ++ (2 :: (repeatStack (N - i.1) [2, 1, 0] ++ [2, 0]).tail) := by
      have hrep := repeatStack_add i.1 (N - i.1) [2, 1, 0]
      rw [hsum] at hrep
      rw [hrep, List.append_assoc]
      cases N - i.1 with
      | zero => rfl
      | succ r => simp [repeatStack]
    have htail : 2 :: (repeatStack (N - i.1) [2, 1, 0] ++ [2, 0]).tail =
        repeatStack (N - i.1) [2, 1, 0] ++ [2, 0] := by
      cases N - i.1 with
      | zero => rfl
      | succ r => simp [repeatStack]
    rw [hstack, evalWord_rep_blkSeg2_on_blocks i.1 _, htail]
  have hdisj : ∀ i j : Fin (N + 1), i.1 < j.1 →
      StackLe (evalWord (u i) [0]) (evalWord (invWord (v j)) [0]) := by
    intro i j hij
    rw [hu_eval i, hv_eval j]
    left
    have hlen : N - i.1 = (N - j.1) + ((N - i.1) - (N - j.1)) := by omega
    have hpos : 0 < (N - i.1) - (N - j.1) := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hlen, hd, repeatStack_add, List.append_assoc]
    apply stackLt_append_left
    simp only [repeatStack, List.cons_append, List.nil_append]
    exact .head_eq (.head_gt (by omega))
  have hbound := theorem_cutChain_interval_stabbing_lower_bound (wSeg_valid N) u v hsplit hdisj C hcert
  omega

/-- Linear-size acyclic `WordSLP` generating `wSeg (2^k)` in `2 * k + 16` gates! -/
def slpSeg (k : Nat) : List WordSLPRule :=
  let g0 : List WordSLPRule :=
    [.lit (.neg 3), .lit (.pos 1), .lit (.pos 2), .cat 0 1, .cat 3 2]
  let g1 := buildPowChain g0 k
  let g2 := g1 ++
    [.lit (.neg 2), .lit (.neg 1), .lit (.pos 3),
     .cat (5 + k) (6 + k), .cat (8 + k) (7 + k)]
  let g3 := buildPowChain g2 k
  g3 ++ [
    .cat 2 0,
    .cat (10 + 2 * k) 2,
    .cat (11 + 2 * k) (4 + k),
    .cat (9 + 2 * k) (5 + k),
    .cat 1 (13 + 2 * k),
    .cat (12 + 2 * k) (14 + 2 * k)
  ]

theorem slpSeg_props (k : Nat) :
    (slpSeg k).length = 2 * k + 16 ∧
    WordSLPWF (slpSeg k) ∧
    expandSLP (slpSeg k) (2 * k + 15) = wSeg (2 ^ k) := by
  let g0 : List WordSLPRule :=
    [.lit (.neg 3), .lit (.pos 1), .lit (.pos 2), .cat 0 1, .cat 3 2]
  let g1 := buildPowChain g0 k
  let g2 := g1 ++
    [.lit (.neg 2), .lit (.neg 1), .lit (.pos 3),
     .cat (5 + k) (6 + k), .cat (8 + k) (7 + k)]
  let g3 := buildPowChain g2 k
  have hg0_len : g0.length = 5 := rfl
  have hg1_len : g1.length = 5 + k := by dsimp only [g1]; rw [buildPowChain_length, hg0_len]
  have hg2_len : g2.length = 10 + k := by dsimp only [g2]; simp [hg1_len]; omega
  have hg3_len : g3.length = 10 + 2 * k := by
    dsimp only [g3]; rw [buildPowChain_length, hg2_len]; omega
  have hg0_wf : WordSLPWF g0 := by
    intro idx hidx
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by simp [g0] at hidx; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [g0, WordRuleWF, Letter.isValid, Letter.idx]
  have hg1_wf : WordSLPWF g1 := buildPowChain_wf hg0_wf (by simp [g0]) k
  have hg2_wf : WordSLPWF g2 := by
    intro idx hidx
    rw [hg2_len] at hidx
    by_cases hlt1 : idx < g1.length
    · dsimp only [g2]; rw [List.getElem_append_left hlt1]; exact hg1_wf idx hlt1
    · dsimp only [g2]; rw [List.getElem_append_right (by omega : g1.length ≤ idx)]
      have hc : idx - g1.length = 0 ∨ idx - g1.length = 1 ∨ idx - g1.length = 2 ∨
                idx - g1.length = 3 ∨ idx - g1.length = 4 := by omega
      rcases hc with h | h | h | h | h <;>
        simp [h, WordRuleWF, Letter.isValid, Letter.idx] <;> omega
  have hg3_wf : WordSLPWF g3 := buildPowChain_wf hg2_wf (by omega) k
  have hlen_tot : (slpSeg k).length = 2 * k + 16 := by
    change (g3 ++ [WordSLPRule.cat 2 0, .cat (10 + 2 * k) 2, .cat (11 + 2 * k) (4 + k),
      .cat (9 + 2 * k) (5 + k), .cat 1 (13 + 2 * k), .cat (12 + 2 * k) (14 + 2 * k)]).length = 2 * k + 16
    simp [hg3_len]; omega
  have hwf_tot : WordSLPWF (slpSeg k) := by
    intro idx hidx
    rw [hlen_tot] at hidx
    by_cases hlt3 : idx < g3.length
    · dsimp only [slpSeg]; rw [List.getElem_append_left hlt3]; exact hg3_wf idx hlt3
    · dsimp only [slpSeg]; rw [List.getElem_append_right (by omega : g3.length ≤ idx)]
      have hc : idx - g3.length = 0 ∨ idx - g3.length = 1 ∨ idx - g3.length = 2 ∨
                idx - g3.length = 3 ∨ idx - g3.length = 4 ∨ idx - g3.length = 5 := by omega
      rcases hc with h | h | h | h | h | h <;> simp [h, WordRuleWF] <;> omega
  have he_g0_0 : expandSLP g0 0 = [.neg 3] := by rw [expandSLP]; rfl
  have he_g0_1 : expandSLP g0 1 = [.pos 1] := by rw [expandSLP]; rfl
  have he_g0_2 : expandSLP g0 2 = [.pos 2] := by rw [expandSLP]; rfl
  have he_g0_3 : expandSLP g0 3 = [.neg 3, .pos 1] := by
    rw [expandSLP_eq_cat (rfl : g0[3]? = some (.cat 0 1)) (by omega) (by omega), he_g0_0, he_g0_1]; rfl
  have he_g0_4 : expandSLP g0 4 = blkSeg1 := by
    rw [expandSLP_eq_cat (rfl : g0[4]? = some (.cat 3 2)) (by omega) (by omega), he_g0_3, he_g0_2]; rfl
  have he_g1_pre : ∀ idx, idx < 5 → expandSLP g1 idx = expandSLP g0 idx :=
    fun idx hi => buildPowChain_expand_prefix g0 k idx hi
  have he_g1_4k : expandSLP g1 (4 + k) = repeatWord (2 ^ k) blkSeg1 := by
    have h := buildPowChain_expand_step g0 (by simp [g0]) k k (Nat.le_refl k)
    simpa [g1, g0, he_g0_4] using h
  have hgetG2 : ∀ j, j < 5 → g2[5 + k + j]? =
      ([WordSLPRule.lit (.neg 2), .lit (.neg 1), .lit (.pos 3),
        .cat (5 + k) (6 + k), .cat (8 + k) (7 + k)])[j]? := by
    intro j _
    dsimp only [g2]
    rw [List.getElem?_append_right (by omega : g1.length ≤ 5 + k + j), hg1_len]
    simp [Nat.add_sub_cancel_left]
  have he_g2_5k : expandSLP g2 (5 + k) = [.neg 2] :=
    expandSLP_eq_lit (by simpa using hgetG2 0 (by omega))
  have he_g2_6k : expandSLP g2 (6 + k) = [.neg 1] := by
    have hg := hgetG2 1 (by omega)
    rw [show 5 + k + 1 = 6 + k by omega] at hg
    exact expandSLP_eq_lit (by simpa using hg)
  have he_g2_7k : expandSLP g2 (7 + k) = [.pos 3] := by
    have hg := hgetG2 2 (by omega)
    rw [show 5 + k + 2 = 7 + k by omega] at hg
    exact expandSLP_eq_lit (by simpa using hg)
  have he_g2_8k : expandSLP g2 (8 + k) = [.neg 2, .neg 1] := by
    have hg : g2[8 + k]? = some (.cat (5 + k) (6 + k)) := by
      have := hgetG2 3 (by omega)
      rw [show 5 + k + 3 = 8 + k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_g2_5k, he_g2_6k]; rfl
  have he_g2_9k : expandSLP g2 (9 + k) = blkSeg2 := by
    have hg : g2[9 + k]? = some (.cat (8 + k) (7 + k)) := by
      have := hgetG2 4 (by omega)
      rw [show 5 + k + 4 = 9 + k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_g2_8k, he_g2_7k]; rfl
  have he_g3_pre2 : ∀ idx, idx < g2.length → expandSLP g3 idx = expandSLP g2 idx :=
    fun idx hi => buildPowChain_expand_prefix g2 k idx hi
  have he_g3_pre1 : ∀ idx, idx < g1.length → expandSLP g3 idx = expandSLP g1 idx := fun idx hi => by
    rw [he_g3_pre2 idx (by omega)]; exact expandSLP_append_left g1 _ idx hi
  have he_g3_92k : expandSLP g3 (9 + 2 * k) = repeatWord (2 ^ k) blkSeg2 := by
    have h := buildPowChain_expand_step g2 (by omega) k k (Nat.le_refl k)
    have hidx : g2.length - 1 + k = 9 + 2 * k := by omega
    have hbase : g2.length - 1 = 9 + k := by omega
    rw [hidx, hbase, he_g2_9k] at h; exact h
  have hS_pre : ∀ idx, idx < g3.length → expandSLP (slpSeg k) idx = expandSLP g3 idx :=
    fun idx hi => expandSLP_append_left g3 _ idx hi
  have hgetS : ∀ j, j < 6 → (slpSeg k)[10 + 2 * k + j]? =
      ([WordSLPRule.cat 2 0, .cat (10 + 2 * k) 2, .cat (11 + 2 * k) (4 + k),
        .cat (9 + 2 * k) (5 + k), .cat 1 (13 + 2 * k), .cat (12 + 2 * k) (14 + 2 * k)])[j]? := by
    intro j _
    dsimp only [slpSeg]
    rw [List.getElem?_append_right (by omega : g3.length ≤ 10 + 2 * k + j), hg3_len]
    simp [Nat.add_sub_cancel_left]
  have he_10 : expandSLP (slpSeg k) (10 + 2 * k) = [.pos 2, .neg 3] := by
    have hg : (slpSeg k)[10 + 2 * k]? = some (.cat 2 0) := by
      simpa using hgetS 0 (by omega)
    rw [expandSLP_eq_cat hg (by omega) (by omega), hS_pre 2 (by omega), hS_pre 0 (by omega),
        he_g3_pre1 2 (by omega), he_g3_pre1 0 (by omega),
        he_g1_pre 2 (by omega), he_g1_pre 0 (by omega), he_g0_2, he_g0_0]; rfl
  have he_11 : expandSLP (slpSeg k) (11 + 2 * k) = preSeg := by
    have hg : (slpSeg k)[11 + 2 * k]? = some (.cat (10 + 2 * k) 2) := by
      have := hgetS 1 (by omega)
      rw [show 10 + 2 * k + 1 = 11 + 2 * k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_10, hS_pre 2 (by omega), he_g3_pre1 2 (by omega),
        he_g1_pre 2 (by omega), he_g0_2]; rfl
  have he_12 : expandSLP (slpSeg k) (12 + 2 * k) = midPreSeg (2 ^ k) := by
    have hg : (slpSeg k)[12 + 2 * k]? = some (.cat (11 + 2 * k) (4 + k)) := by
      have := hgetS 2 (by omega)
      rw [show 10 + 2 * k + 2 = 12 + 2 * k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_11, hS_pre (4 + k) (by omega),
        he_g3_pre1 (4 + k) (by omega), he_g1_4k]; rfl
  have he_13 : expandSLP (slpSeg k) (13 + 2 * k) = repeatWord (2 ^ k) blkSeg2 ++ [.neg 2] := by
    have hg : (slpSeg k)[13 + 2 * k]? = some (.cat (9 + 2 * k) (5 + k)) := by
      have := hgetS 3 (by omega)
      rw [show 10 + 2 * k + 3 = 13 + 2 * k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), hS_pre (9 + 2 * k) (by omega), he_g3_92k,
        hS_pre (5 + k) (by omega), he_g3_pre2 (5 + k) (by omega), he_g2_5k]
  have he_14 : expandSLP (slpSeg k) (14 + 2 * k) = sufSeg (2 ^ k) := by
    have hg : (slpSeg k)[14 + 2 * k]? = some (.cat 1 (13 + 2 * k)) := by
      have := hgetS 4 (by omega)
      rw [show 10 + 2 * k + 4 = 14 + 2 * k by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), hS_pre 1 (by omega), he_g3_pre1 1 (by omega),
        he_g1_pre 1 (by omega), he_g0_1, he_13]
    unfold sufSeg; simp
  have he_15 : expandSLP (slpSeg k) (2 * k + 15) = wSeg (2 ^ k) := by
    have hg : (slpSeg k)[2 * k + 15]? = some (.cat (12 + 2 * k) (14 + 2 * k)) := by
      have := hgetS 5 (by omega)
      rw [show 10 + 2 * k + 5 = 2 * k + 15 by omega] at this
      simpa using this
    rw [expandSLP_eq_cat hg (by omega) (by omega), he_12, he_14]; rfl
  exact ⟨hlen_tot, hwf_tot, he_15⟩

/-- Sound 1-record `WFRangeTable 3` (`W_ext = 1, W_range = 1, V_dag = 0`!) for
    EVERY doubling power `repeatWord m blkSeg1`! -/
private theorem repBlkSeg1_table_sound (m : Nat) :
    let T : RangeTable := [⟨[], 2, 2, repeatStack m [2, 1, 0], false⟩]
    WFRangeTable 3 T ∧
    RangeTableSoundFor 3 (repeatWord m blkSeg1) T ∧
    W_ext T = 1 ∧ W_range T = 1 ∧ V_dag T = 0 := by
  intro T
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · intro r hr; simp [T] at hr; subst hr; dsimp only; omega
  · intro r hr; simp [T] at hr; subst hr; dsimp only; omega
  · simp [T]
  · intro r hr _; simp [T] at hr; subst hr; rfl
  · intro r hr s _ hm
    simp [T] at hr; subst hr
    rcases hm with ⟨g, hng, hlo, hhi⟩
    dsimp only at hlo hhi hng
    have hg2 : g = 2 := by omega
    subst hg2
    unfold nextGuardAfter at hng
    dsimp only [List.length_nil] at hng
    split at hng
    · cases s with
      | nil => simp at hng
      | cons c rest =>
          simp at hng; subst hng
          simp only [RangeRec.applyStack, List.length_nil, List.drop_zero,
            evalWord_rep_blkSeg1_on_two m rest]
    · cases hng

/-- Sound 1-record `WFRangeTable 3` (`W_ext = 1, W_range = 1, V_dag = 1`!) for
    EVERY doubling power `repeatWord m blkSeg2`! -/
private theorem repBlkSeg2_table_sound (m : Nat) :
    let T : RangeTable := [⟨repeatStack m [2, 1, 0], 2, 2, [], true⟩]
    WFRangeTable 3 T ∧
    RangeTableSoundFor 3 (repeatWord m blkSeg2) T ∧
    W_ext T = 1 ∧ W_range T = 1 ∧ V_dag T = 1 := by
  intro T
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · intro r hr; simp [T] at hr; subst hr; dsimp only; omega
  · intro r hr; simp [T] at hr; subst hr; dsimp only; omega
  · simp [T]
  · intro r hr hf; simp [T] at hr; subst hr; cases hf
  · intro r hr s _ hm
    simp [T] at hr; subst hr
    rcases hm with ⟨g, hng, hlo, hhi⟩
    dsimp only at hlo hhi hng
    have hg2 : g = 2 := by omega
    subst hg2
    unfold nextGuardAfter at hng
    split at hng
    · rename_i hpref
      cases hdrop : s.drop (repeatStack m [2, 1, 0]).length with
      | nil => rw [hdrop] at hng; injection hng with h4; omega
      | cons c rest =>
          rw [hdrop] at hng; injection hng with hc; subst hc
          have hs_eq : s = repeatStack m [2, 1, 0] ++ (2 :: rest) := by
            have h1 := List.take_append_drop (repeatStack m [2, 1, 0]).length s
            rw [hpref.2, hdrop] at h1; exact h1.symm
          rw [hs_eq]
          simp only [RangeRec.applyStack, List.drop_left, List.nil_append,
            evalWord_rep_blkSeg2_on_blocks m rest]
    · cases hng

/-- **Theorem 6B (`theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k`)**:
    SIMULTANEOUS EXPONENTIAL SEPARATION AGAINST **BOTH** `truncZeros g` **AND** ABSTRACT `CutChain g`
    WITH STRICT CONSTANT **`W_ext = 1, W_range = 1, V_dag ≤ 1`** ON EVERY DOUBLING GATE AND ROOT! -/
theorem theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k (k : Nat) :
    let G := slpSeg k
    let w := expandSLP G (2 * k + 15)
    G.length = 2 * k + 16 ∧
    WordSLPWF G ∧
    w = wSeg (2 ^ k) ∧
    FreelyReduced w ∧
    evalWord w [0] = [0, 2, 0] ∧
    StackLt [0] (evalWord w [0]) ∧
    -- (1) `truncZeros g` FAILS for ALL `g ≤ 2^k`:
    (∀ g, g ≤ 2 ^ k →
      StackLt (evalWord (sufSeg (2 ^ k)) (truncZeros g (evalWord (midPreSeg (2 ^ k)) [0]))) [0]) ∧
    -- (2) EVERY sound abstract `CutChain g` requires `2^k ≤ g`:
    (∀ g (C : CutChain g), C.certifies w → 2 ^ k ≤ g) ∧
    -- (3) Simultaneous strict constant `W_ext = 1, W_range = 1, V_dag ≤ 1` on root & ALL doubling gates:
    (∃ T_root : RangeTable,
      WFRangeTable 3 T_root ∧ RangeTableSoundFor 3 w T_root ∧
      W_ext T_root = 1 ∧ W_range T_root = 1 ∧ V_dag T_root = 1 ∧
      ∃ r ∈ T_root, r.matchesStack 3 [0] ∧ r.applyStack [0] = [0, 2, 0]) ∧
    (∀ i, i ≤ k →
      (∃ T1 : RangeTable, WFRangeTable 3 T1 ∧ RangeTableSoundFor 3 (repeatWord (2 ^ i) blkSeg1) T1 ∧
        W_ext T1 = 1 ∧ W_range T1 = 1 ∧ V_dag T1 = 0) ∧
      (∃ T2 : RangeTable, WFRangeTable 3 T2 ∧ RangeTableSoundFor 3 (repeatWord (2 ^ i) blkSeg2) T2 ∧
        W_ext T2 = 1 ∧ W_range T2 = 1 ∧ V_dag T2 = 1)) := by
  intro G w
  have hp := slpSeg_props k
  have hw : w = wSeg (2 ^ k) := hp.2.2
  have hev : evalWord w [0] = [0, 2, 0] := by rw [hw]; exact evalWord_wSeg_zero (2 ^ k)
  have hgt : StackLt [0] (evalWord w [0]) := by rw [hev]; exact .head_eq (.nil_cons 2 [0])
  have hrt := singleExactRec_wf_and_sound (d := 3) hev
  refine ⟨hp.1, hp.2.1, hw, by rw [hw]; exact wSeg_freelyReduced (2 ^ k), hev, hgt,
    theorem_wSeg_truncZeros_fails_all_le (2 ^ k),
    fun g C hc => theorem_wSeg_cutChain_lower_bound (2 ^ k) g C (hw ▸ hc), ?_, ?_⟩
  · refine ⟨[⟨[0], 4, 4, [0, 2, 0], true⟩], hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1,
      hrt.2.2.2.2.1, ⟨[0], 4, 4, [0, 2, 0], true⟩, by simp, hrt.2.2.2.2.2.1, hrt.2.2.2.2.2.2⟩
  · intro i _
    have h1 := repBlkSeg1_table_sound (2 ^ i)
    have h2 := repBlkSeg2_table_sound (2 ^ i)
    exact ⟨⟨_, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩,
           ⟨_, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩⟩

-- 6D. Super-Polynomial Refutation: NO `O(log |SLP|)` NOR ANY `O(|SLP|^d)` Bound Can Hold!

private theorem nat_lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_pow2 n
      rw [Nat.pow_succ]; omega

private theorem sq_le_pow2_of_ge4 : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro hm
      by_cases hm4 : 4 ≤ m
      · have ihm := ih hm4
        have hlin : 2 * m + 1 ≤ m * m := by
          have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
          omega
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hsq, Nat.pow_succ]; omega
      · have hmeq : m = 3 := by omega
        subst hmeq; decide

theorem theorem_pow2_beats_any_poly_linear (C0 d A B : Nat) :
    ∃ k : Nat, C0 * (A * k + B) ^ d < 2 ^ k := by
  let r := max 4 (C0 + A * (d + 1) + B + 1)
  refine ⟨(d + 1) * r, ?_⟩
  have hr4 : 4 ≤ r := Nat.le_max_left 4 _
  have hrC : C0 < r := by
    have := Nat.le_max_right 4 (C0 + A * (d + 1) + B + 1); omega
  have hrAB : A * (d + 1) + B ≤ r := by
    have := Nat.le_max_right 4 (C0 + A * (d + 1) + B + 1); omega
  have hbase : A * ((d + 1) * r) + B ≤ 2 ^ r := by
    have hBr : B ≤ B * r := Nat.le_mul_of_pos_right B (by omega)
    have h1 : A * ((d + 1) * r) + B ≤ (A * (d + 1) + B) * r := by
      calc A * ((d + 1) * r) + B
          = A * (d + 1) * r + B := by rw [← Nat.mul_assoc]
        _ ≤ A * (d + 1) * r + B * r := Nat.add_le_add_left hBr _
        _ = (A * (d + 1) + B) * r := (Nat.add_mul _ _ _).symm
    have h2 : (A * (d + 1) + B) * r ≤ r * r := Nat.mul_le_mul_right r hrAB
    exact Nat.le_trans (Nat.le_trans h1 h2) (sq_le_pow2_of_ge4 r hr4)
  have hpow : (A * ((d + 1) * r) + B) ^ d ≤ (2 ^ r) ^ d := Nat.pow_le_pow_left hbase d
  have hCr : C0 < 2 ^ r := Nat.lt_trans hrC (nat_lt_pow2 r)
  have hpos : 0 < (2 ^ r) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
  have hmul : C0 * (2 ^ r) ^ d < 2 ^ r * (2 ^ r) ^ d := Nat.mul_lt_mul_of_pos_right hCr hpos
  have htot : C0 * (A * ((d + 1) * r) + B) ^ d < 2 ^ r * (2 ^ r) ^ d :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C0 hpow) hmul
  have hexp : 2 ^ r * (2 ^ r) ^ d = 2 ^ ((d + 1) * r) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show r + r * d = (d + 1) * r by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d r]; omega]
  rwa [hexp] at htot

/-- **Theorem 6C (`theorem_superpoly_refutation_of_log_and_poly_cutChain`)**:
    Formal Machine-Checked Refutation of BOTH logarithmic AND polynomial Gate-2 hypotheses
    on linear-size freely-reduced `d = 3` Word-SLPs (`slpSeg k`), even while `W_ext = 1`:
    1. NO logarithmic `CutChain` bound `g ≤ c * floorLog2 (|SLP| + 1) + K` holds;
    2. NO polynomial `CutChain` bound `g ≤ C0 * |SLP|^d` holds;
    3. NO polynomial `truncZeros` bound `g ≤ C0 * |SLP|^d` can avoid deep-diff failure! -/
theorem theorem_superpoly_refutation_of_log_and_poly_cutChain :
    (¬ ∃ c K : Nat, ∀ k : Nat, ∃ (g : Nat) (C : CutChain g),
        C.certifies (expandSLP (slpSeg k) (2 * k + 15)) ∧
        g ≤ c * floorLog2 ((slpSeg k).length + 1) + K) ∧
    (¬ ∃ C0 d : Nat, ∀ k : Nat, ∃ (g : Nat) (C : CutChain g),
        C.certifies (expandSLP (slpSeg k) (2 * k + 15)) ∧
        g ≤ C0 * (slpSeg k).length ^ d) ∧
    (¬ ∃ C0 d : Nat, ∀ k : Nat, ∃ g : Nat,
        g ≤ C0 * (slpSeg k).length ^ d ∧
        ¬ StackLt (evalWord (sufSeg (2 ^ k)) (truncZeros g (evalWord (midPreSeg (2 ^ k)) [0]))) [0]) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, K, h⟩
    rcases theorem_pow2_beats_any_poly_linear (c + K + 1) 1 2 17 with ⟨k, hk⟩
    rcases h k with ⟨g, C, hcert, hg⟩
    have hp := theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k k
    have hlb : 2 ^ k ≤ g := hp.2.2.2.2.2.2.2.1 g C hcert
    have hlen : (slpSeg k).length = 2 * k + 16 := hp.1
    rw [hlen] at hg
    have hfl : floorLog2 (2 * k + 16 + 1) ≤ 2 * k + 17 := floorLog2_le (2 * k + 17)
    have h1 : c * floorLog2 (2 * k + 16 + 1) + K ≤ (c + K + 1) * (2 * k + 17) ^ 1 := by
      rw [Nat.pow_one]
      have hc : c * floorLog2 (2 * k + 16 + 1) ≤ c * (2 * k + 17) := Nat.mul_le_mul_left c hfl
      have hK : K ≤ (K + 1) * (2 * k + 17) := by
        have := Nat.le_mul_of_pos_right K (by omega : 0 < 2 * k + 17)
        have := Nat.mul_le_mul_right (2 * k + 17) (by omega : K ≤ K + 1)
        omega
      rw [show c + K + 1 = c + (K + 1) by omega, Nat.add_mul]
      omega
    omega
  · rintro ⟨C0, d, h⟩
    rcases theorem_pow2_beats_any_poly_linear C0 d 2 16 with ⟨k, hk⟩
    rcases h k with ⟨g, C, hcert, hg⟩
    have hp := theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k k
    have hlb : 2 ^ k ≤ g := hp.2.2.2.2.2.2.2.1 g C hcert
    rw [hp.1] at hg
    omega
  · rintro ⟨C0, d, h⟩
    rcases theorem_pow2_beats_any_poly_linear C0 d 2 16 with ⟨k, hk⟩
    rcases h k with ⟨g, hg, hnot⟩
    have hp := theorem_exponential_truncZeros_and_cutChain_vs_const_Wext_all_k k
    rw [hp.1] at hg
    have hle : g ≤ 2 ^ k := by omega
    exact hnot (hp.2.2.2.2.2.2.1 g hle)


/-! ============================================================================
    SECTION 7 (PILLAR 2B & 2C): Pure-Kernel Certification of Closed-UTLC Halting
               `T_swap(4, 6, 8)` Reachable Witnesses (`d_rank = 3`) AND Direct
               Causal Non-Spilling `W_ext` Upper Bound on `OpNet`
    ============================================================================ -/

-- 7A. Decidable Pure-Kernel Interval-Stabbing Certifier & `T_swap(4, 6, 8)` Certification

private theorem stackLe_of_cmpStack_ne_gt {s t : List Nat} (h : cmpStack s t ≠ .gt) : StackLe s t := by
  rcases StackLt.trichotomy s t with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (h ((cmpStack_spec s t).2.2.mpr h3))

def checkSplitChain (w : List Letter) : List Nat → Bool
  | [] => true
  | [p] => decide (cmpStack (evalWord (invWord (w.drop p)) [0]) (evalWord (w.take p) [0]) ≠ .gt)
  | p1 :: p2 :: rest =>
      decide (cmpStack (evalWord (invWord (w.drop p1)) [0]) (evalWord (w.take p1) [0]) ≠ .gt) &&
      decide (cmpStack (evalWord (w.take p1) [0]) (evalWord (invWord (w.drop p2)) [0]) ≠ .gt) &&
      checkSplitChain w (p2 :: rest)

def verifySplitChain (w : List Letter) (splits : List Nat) : Bool :=
  w.all (fun a => decide (0 < a.idx)) && checkSplitChain w splits

def checkFreelyReduced : List Letter → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≠ invLetter b) && checkFreelyReduced (b :: rest)

theorem freelyReduced_of_check : ∀ {w : List Letter}, checkFreelyReduced w = true → FreelyReduced w
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
      simp only [checkFreelyReduced, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, freelyReduced_of_check h.2⟩

private theorem checkSplitChain_props (w : List Letter) :
    ∀ (splits : List Nat), checkSplitChain w splits = true →
      (∀ i (hi : i < splits.length),
        StackLe (evalWord (invWord (w.drop splits[i])) [0]) (evalWord (w.take splits[i]) [0])) ∧
      (∀ i (hi : i + 1 < splits.length),
        StackLe (evalWord (w.take splits[i]) [0]) (evalWord (invWord (w.drop splits[i + 1])) [0]))
  | [], _ => ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | [p], h => by
      simp only [checkSplitChain, decide_eq_true_eq] at h
      refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact stackLe_of_cmpStack_ne_gt h
  | p1 :: p2 :: rest, h => by
      simp only [checkSplitChain, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := checkSplitChain_props w (p2 :: rest) h.2
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact stackLe_of_cmpStack_ne_gt h.1.1
        | succ i' => exact ih.1 i' (by simp at hi ⊢; omega)
      · intro i hi
        cases i with
        | zero => exact stackLe_of_cmpStack_ne_gt h.1.2
        | succ i' => exact ih.2 i' (by simp at hi ⊢; omega)

/-- Soundness of the pure-kernel `verifySplitChain` checker:
    if `verifySplitChain w splits = true`, then EVERY sound `CutChain g` certifying `w`
    MUST satisfy `splits.length ≤ g + 1`! -/
theorem theorem_verifySplitChain_sound {w : List Letter} {splits : List Nat}
    (hv : verifySplitChain w splits = true) :
    ValidWord w ∧ ∀ g (C : CutChain g), C.certifies w → splits.length ≤ g + 1 := by
  unfold verifySplitChain at hv
  simp only [Bool.and_eq_true] at hv
  have hw : ValidWord w := by
    intro a ha
    have hall := List.all_eq_true.mp hv.1 a ha
    exact of_decide_eq_true hall
  have hch := checkSplitChain_props w splits hv.2
  refine ⟨hw, ?_⟩
  intro g C hcert
  let u : Fin splits.length → List Letter := fun i => w.take splits[i.1]
  let v : Fin splits.length → List Letter := fun i => w.drop splits[i.1]
  have hsplit : ∀ i : Fin splits.length, u i ++ v i = w :=
    fun i => List.take_append_drop splits[i.1] w
  have hdisj : ∀ i j : Fin splits.length, i.1 < j.1 →
      StackLe (evalWord (u i) [0]) (evalWord (invWord (v j)) [0]) := by
    intro i j hij
    have hstep : ∀ d : Nat, ∀ (hi : i.1 + 1 + d < splits.length),
        StackLe (evalWord (w.take splits[i.1]) [0])
                (evalWord (invWord (w.drop splits[i.1 + 1 + d])) [0]) := by
      intro d
      induction d with
      | zero => intro hi; exact hch.2 i.1 hi
      | succ d' ih =>
          intro hi
          have h1 := ih (by omega)
          have h2 := hch.1 (i.1 + 1 + d') (by omega)
          have h3 := hch.2 (i.1 + 1 + d') (by omega)
          exact StackLe.trans (StackLe.trans h1 h2) h3
    have hgoal := hstep (j.1 - i.1 - 1) (by omega)
    have hidx : i.1 + 1 + (j.1 - i.1 - 1) = j.1 := by omega
    simpa [u, v, hidx] using hgoal
  exact theorem_cutChain_interval_stabbing_lower_bound hw u v hsplit hdisj C hcert

/-- Concrete closed-UTLC halting `T_swap(4)` reachable witness (`d_rank = 3`, `len = 30`, `nu = 10`). -/
def wTSwap4 : List Letter :=
  [.pos 1, .neg 2, .pos 1, .pos 1, .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2,
   .pos 1, .pos 1, .pos 1, .pos 2, .neg 3, .neg 1, .neg 1, .neg 1, .pos 2, .pos 1,
   .pos 1, .pos 3, .neg 2, .neg 1, .pos 3, .neg 1, .neg 1, .neg 1, .pos 2, .neg 1]

def splitsTSwap4 : List Nat := [14, 7, 13, 15, 8, 16, 9, 17, 10, 18]

/-- Concrete closed-UTLC halting `T_swap(6)` reachable witness (`d_rank = 3`, `len = 46`, `nu = 18`). -/
def wTSwap6 : List Letter :=
  [.pos 1, .neg 2, .pos 1, .pos 1, .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2,
   .pos 1, .pos 1, .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2, .pos 1, .pos 1,
   .pos 1, .pos 2, .neg 3, .neg 1, .neg 1, .neg 1, .pos 2, .pos 1, .pos 1, .pos 3,
   .neg 2, .neg 1, .pos 3, .neg 1, .neg 1, .neg 1, .pos 2, .pos 1, .pos 3, .neg 1,
   .pos 3, .neg 1, .neg 1, .neg 1, .pos 2, .neg 1]

def splitsTSwap6 : List Nat := [22, 7, 13, 15, 21, 23, 8, 14, 16, 24, 9, 35, 17, 25, 10, 36, 18, 26]

/-- Concrete closed-UTLC halting `T_swap(8)` reachable witness (`d_rank = 3`, `len = 62`, `nu = 26`). -/
def wTSwap8 : List Letter :=
  [.pos 1, .neg 2, .pos 1, .pos 1, .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2,
   .pos 1, .pos 1, .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2, .pos 1, .pos 1,
   .pos 1, .neg 3, .pos 1, .neg 3, .neg 1, .neg 2, .pos 1, .pos 1, .pos 1, .pos 2,
   .neg 3, .neg 1, .neg 1, .neg 1, .pos 2, .pos 1, .pos 1, .pos 3, .neg 2, .neg 1,
   .pos 3, .neg 1, .neg 1, .neg 1, .pos 2, .pos 1, .pos 3, .neg 1, .pos 3, .neg 1,
   .neg 1, .neg 1, .pos 2, .pos 1, .pos 3, .neg 1, .pos 3, .neg 1, .neg 1, .neg 1,
   .pos 2, .neg 1]

def splitsTSwap8 : List Nat :=
  [30, 7, 13, 15, 21, 23, 29, 31, 8, 14, 16, 22, 24, 32, 9, 51, 17, 43, 25, 33, 10, 52, 18, 44, 26, 34]

private def wordMaxIdxAcc (acc : Nat) : List Letter → Nat
  | [] => acc
  | a :: ws => wordMaxIdxAcc (if acc < a.idx then a.idx else acc) ws

private theorem wordMaxIdxAcc_eq : ∀ (w : List Letter) (acc : Nat),
    wordMaxIdxAcc acc w = max acc (wordMaxIdx w)
  | [], acc => by simp [wordMaxIdxAcc, wordMaxIdx]
  | a :: ws, acc => by
      simp only [wordMaxIdxAcc, wordMaxIdx]
      rw [wordMaxIdxAcc_eq ws]
      split <;> omega

private theorem wordMaxIdx_append : ∀ (u v : List Letter),
    wordMaxIdx (u ++ v) = max (wordMaxIdx u) (wordMaxIdx v)
  | [], v => by simp [wordMaxIdx]
  | a :: us, v => by simp [wordMaxIdx, wordMaxIdx_append us v, Nat.max_assoc]

private theorem wordMaxIdx_eq_acc (w : List Letter) : wordMaxIdx w = wordMaxIdxAcc 0 w := by
  rw [wordMaxIdxAcc_eq w 0]; simp

/-- **Theorem 7A (`theorem_closed_utlc_tswap_4_6_8_cutChain_certified`)**:
    Pure-kernel (`decide`, ZERO unverified reflection) certification of three real closed-UTLC
    halting `T_swap(4, 6, 8)` reachable words over constant rank alphabet `d_rank = 3`:
    ALL THREE are freely reduced, strictly positive (`evalWord w [0] > [0]`), and force
    strictly growing abstract `CutChain g` lower bounds `g ≥ 9, 17, 25` (`nu = 10, 18, 26`)! -/
theorem theorem_closed_utlc_tswap_4_6_8_cutChain_certified :
    (FreelyReduced wTSwap4 ∧ wordMaxIdx wTSwap4 = 3 ∧ StackLt [0] (evalWord wTSwap4 [0]) ∧
      ∀ g (C : CutChain g), C.certifies wTSwap4 → 9 ≤ g) ∧
    (FreelyReduced wTSwap6 ∧ wordMaxIdx wTSwap6 = 3 ∧ StackLt [0] (evalWord wTSwap6 [0]) ∧
      ∀ g (C : CutChain g), C.certifies wTSwap6 → 17 ≤ g) ∧
    (FreelyReduced wTSwap8 ∧ wordMaxIdx wTSwap8 = 3 ∧ StackLt [0] (evalWord wTSwap8 [0]) ∧
      ∀ g (C : CutChain g), C.certifies wTSwap8 → 25 ≤ g) := by
  have hv4 : verifySplitChain wTSwap4 splitsTSwap4 = true := by decide
  have hv6 : verifySplitChain wTSwap6 splitsTSwap6 = true := by decide
  have hv8 : verifySplitChain wTSwap8 splitsTSwap8 = true := by decide
  have hfr4 : FreelyReduced wTSwap4 := freelyReduced_of_check (by decide)
  have hfr6 : FreelyReduced wTSwap6 := freelyReduced_of_check (by decide)
  have hfr8 : FreelyReduced wTSwap8 := freelyReduced_of_check (by decide)
  have hgt4 : StackLt [0] (evalWord wTSwap4 [0]) := (cmpStack_spec _ _).1.mp (by decide)
  have hgt6 : StackLt [0] (evalWord wTSwap6 [0]) := (cmpStack_spec _ _).1.mp (by decide)
  have hgt8 : StackLt [0] (evalWord wTSwap8 [0]) := (cmpStack_spec _ _).1.mp (by decide)
  have hm4 : wordMaxIdx wTSwap4 = 3 := by rw [wordMaxIdx_eq_acc]; decide
  have hm6 : wordMaxIdx wTSwap6 = 3 := by rw [wordMaxIdx_eq_acc]; decide
  have hm8 : wordMaxIdx wTSwap8 = 3 := by
    rw [← List.take_append_drop 31 wTSwap8, wordMaxIdx_append,
        wordMaxIdx_eq_acc, wordMaxIdx_eq_acc]; decide
  have h4 := (theorem_verifySplitChain_sound hv4).2
  have h6 := (theorem_verifySplitChain_sound hv6).2
  have h8 := (theorem_verifySplitChain_sound hv8).2
  refine ⟨⟨hfr4, hm4, hgt4, fun g C hc => by have := h4 g C hc; simp [splitsTSwap4] at this; omega⟩,
          ⟨hfr6, hm6, hgt6, fun g C hc => by have := h6 g C hc; simp [splitsTSwap6] at this; omega⟩,
          ⟨hfr8, hm8, hgt8, fun g C hc => by have := h8 g C hc; simp [splitsTSwap8] at this; omega⟩⟩

-- 7B. Pillar 2C: Direct Causal Non-Spilling `RangeTable` Composition & Spill-Budget `W_ext` Bound

/-- **Theorem 7B (`theorem_non_spilling_compose_sound_and_preserves_extKey`)**:
    Exact 3-regime causal soundness of `RangeTable` record composition for `u ++ v`:
    1. **Strictly Non-Spilling (`r1.q = r2.p ++ c :: rem`, `r2.lo ≤ c ≤ r2.hi`)**:
       composed record is 100% semantically sound for `u ++ v` AND preserves **`extKey = r1.extKey`**
       (ZERO new `W_ext` keys and ZERO growth of `p`!).
    2. **Zero-Spill Boundary Guard Merge (`r1.q = r2.p`)**:
       composed record with intersected guard `[max r1.lo r2.lo, min r1.hi r2.hi]` is 100%
       semantically sound for `u ++ v` AND preserves **`p = r1.p`** (ZERO prefix growth!).
    3. **Cross-Boundary Spill (`r2.p = r1.q ++ c :: delta'`, `r1.lo ≤ c ≤ r1.hi`)**:
       ONLY this regime extends `p` (`p_new = r1.p ++ c :: delta'`), and the composed record
       is 100% semantically sound for `u ++ v`! -/
theorem theorem_non_spilling_compose_sound_and_preserves_extKey
    {d : Nat} {u v : List Letter}
    {r1 r2 : RangeRec}
    (hs1 : ∀ s, ValidStackIn d s → r1.matchesStack d s → r1.applyStack s = evalWord u s)
    (hs2 : ∀ s, ValidStackIn d s → r2.matchesStack d s → r2.applyStack s = evalWord v s)
    (hval_u : ∀ s, ValidStackIn d s → ValidStackIn d (evalWord u s)) :
    -- (1) Strictly non-spilling composition preserves `extKey` identically:
    (∀ c rem, r1.q = r2.p ++ c :: rem → r2.lo ≤ c → c ≤ r2.hi →
      let r12 : RangeRec := ⟨r1.p, r1.lo, r1.hi, r2.q ++ c :: rem, r1.isRP⟩
      r12.extKey = r1.extKey ∧
      (∀ s, ValidStackIn d s → r12.matchesStack d s → r12.applyStack s = evalWord (u ++ v) s)) ∧
    -- (2) Zero-spill exact boundary merge preserves `p`:
    (r1.q = r2.p →
      let r12 : RangeRec := ⟨r1.p, max r1.lo r2.lo, min r1.hi r2.hi, r2.q, r1.isRP⟩
      r12.p = r1.p ∧
      (∀ s, ValidStackIn d s → r12.matchesStack d s → r12.applyStack s = evalWord (u ++ v) s)) ∧
    -- (3) Cross-boundary spill composition is sound:
    (∀ c delta', r2.p = r1.q ++ c :: delta' → r1.lo ≤ c → c ≤ r1.hi →
      let r12 : RangeRec := ⟨r1.p ++ c :: delta', r2.lo, r2.hi, r2.q, true⟩
      ∀ s, ValidStackIn d s → r12.matchesStack d s → r12.applyStack s = evalWord (u ++ v) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c rem hq hlo hhi r12
    refine ⟨rfl, ?_⟩
    intro s hs hm
    have hm1 : r1.matchesStack d s := hm
    have he1 : r1.applyStack s = evalWord u s := hs1 s hs hm1
    have hvu : ValidStackIn d (evalWord u s) := hval_u s hs
    have hmid_eq : evalWord u s = r2.p ++ (c :: (rem ++ s.drop r1.p.length)) := by
      rw [← he1]; unfold RangeRec.applyStack; rw [hq, List.append_assoc]; rfl
    have hm2 : r2.matchesStack d (evalWord u s) := by
      refine ⟨c, ?_, hlo, hhi⟩
      rw [hmid_eq]; unfold nextGuardAfter
      have hlen : r2.p.length ≤ (r2.p ++ (c :: (rem ++ s.drop r1.p.length))).length := by simp
      have htake : (r2.p ++ (c :: (rem ++ s.drop r1.p.length))).take r2.p.length = r2.p :=
        List.take_left
      simp only [hlen, htake, and_self, ↓reduceIte, List.drop_left]
    have he2 := hs2 (evalWord u s) hvu hm2
    rw [evalWord_append, ← he2, hmid_eq]
    simp only [RangeRec.applyStack, r12, List.drop_left, List.append_assoc, List.cons_append]
  · intro hq r12
    refine ⟨rfl, ?_⟩
    intro s hs hm
    rcases hm with ⟨g, hng, hlo, hhi⟩
    have hm1 : r1.matchesStack d s := ⟨g, hng, Nat.le_trans (Nat.le_max_left _ _) hlo,
      Nat.le_trans hhi (Nat.min_le_left _ _)⟩
    have he1 : r1.applyStack s = evalWord u s := hs1 s hs hm1
    have hvu : ValidStackIn d (evalWord u s) := hval_u s hs
    have hmid_eq : evalWord u s = r2.p ++ s.drop r1.p.length := by
      rw [← he1]; unfold RangeRec.applyStack; rw [hq]
    have hng2 : nextGuardAfter d r2.p (evalWord u s) = some g := by
      unfold nextGuardAfter at hng
      split at hng
      · rw [hmid_eq]; unfold nextGuardAfter
        have hlen : r2.p.length ≤ (r2.p ++ s.drop r1.p.length).length := by simp
        simp only [hlen, List.take_left, and_self, ↓reduceIte, List.drop_left]
        exact hng
      · cases hng
    have hm2 : r2.matchesStack d (evalWord u s) := ⟨g, hng2, Nat.le_trans (Nat.le_max_right _ _) hlo,
      Nat.le_trans hhi (Nat.min_le_right _ _)⟩
    have he2 := hs2 (evalWord u s) hvu hm2
    rw [evalWord_append, ← he2, hmid_eq]
    simp only [RangeRec.applyStack, r12, List.drop_left]
  · intro c delta' hp2 hlo hhi r12 s hs hm
    rcases hm with ⟨g, hng, hglo, hghi⟩
    unfold nextGuardAfter at hng
    dsimp only [r12] at hng
    split at hng
    · rename_i hpref
      have hlen1 : r1.p.length ≤ s.length := by
        have := hpref.1; simp at this; omega
      have hs_split : s = r1.p ++ (c :: (delta' ++ s.drop (r1.p ++ c :: delta').length)) := by
        have h1 := List.take_append_drop (r1.p ++ c :: delta').length s
        rw [hpref.2, List.append_assoc] at h1
        exact h1.symm
      have hdrop1 : s.drop r1.p.length = c :: (delta' ++ s.drop (r1.p ++ c :: delta').length) := by
        conv => lhs; rw [hs_split]
        exact List.drop_left
      have htake1 : s.take r1.p.length = r1.p := by
        conv => lhs; rw [hs_split]
        exact List.take_left
      have hm1 : r1.matchesStack d s := by
        refine ⟨c, ?_, hlo, hhi⟩
        unfold nextGuardAfter
        simp only [hlen1, htake1, and_self, ↓reduceIte, hdrop1]
      have he1 : r1.applyStack s = evalWord u s := hs1 s hs hm1
      have hvu : ValidStackIn d (evalWord u s) := hval_u s hs
      have hmid_eq : evalWord u s = r2.p ++ s.drop (r1.p ++ c :: delta').length := by
        rw [← he1]; unfold RangeRec.applyStack; rw [hdrop1, hp2, List.append_assoc]; rfl
      have hng2 : nextGuardAfter d r2.p (evalWord u s) = some g := by
        rw [hmid_eq]; unfold nextGuardAfter
        have hlen2 : r2.p.length ≤ (r2.p ++ s.drop (r1.p ++ c :: delta').length).length := by simp
        simp only [hlen2, List.take_left, and_self, ↓reduceIte, List.drop_left]
        exact hng
      have hm2 : r2.matchesStack d (evalWord u s) := ⟨g, hng2, hglo, hghi⟩
      have he2 := hs2 (evalWord u s) hvu hm2
      rw [evalWord_append, ← he2, hmid_eq]
      simp only [RangeRec.applyStack, r12, List.drop_left]
    · cases hng

/-- Exact count of genuinely NEW `extKey`s in `T_child` absent from `T_parent`
    (created ONLY by cross-boundary outer pop spills!). -/
def SpillCount (T_parent T_child : RangeTable) : Nat :=
  (dedupList ((T_child.map RangeRec.extKey).filter
    (fun k => !decide (k ∈ T_parent.map RangeRec.extKey)))).length

private theorem nodup_filter_list {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => .nil
  | a :: tl, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases hpa : p a with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter_list p hnd.2
      | true =>
          simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_list p hnd.2⟩

private theorem nodup_split_mem_length {α : Type} [DecidableEq α] (P : List α)
    (inP : α → Bool) (h_iff : ∀ x, inP x = true ↔ x ∈ P) :
    ∀ (L : List α), L.Nodup →
      L.length ≤ (dedupList P).length + (L.filter (fun x => !inP x)).length := by
  intro L hnd
  let L_in := L.filter inP
  let L_out := L.filter (fun x => !inP x)
  have hsplit : L.length = L_in.length + L_out.length := by
    clear hnd h_iff
    induction L with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [L_in, L_out] at ih ⊢
        simp only [List.filter_cons]
        cases inP a <;> simp <;> omega
  have hnd_in : L_in.Nodup := nodup_filter_list _ hnd
  have hsub : ∀ x, x ∈ L_in → x ∈ dedupList P := fun x hx =>
    mem_dedupList.mpr ((h_iff x).mp (List.mem_filter.mp hx).2)
  have hle := nodup_length_le_of_subset L_in (dedupList P) hnd_in hsub
  dsimp only [L_in, L_out] at hsplit hle
  omega

private theorem nodup_filter_dedup_eq {α : Type} [DecidableEq α] (p : α → Bool) (L : List α) :
    ((dedupList L).filter p).length ≤ (dedupList (L.filter p)).length := by
  apply nodup_length_le_of_subset _ _ (nodup_filter_list p (dedupList_nodup L))
  intro x hx
  rcases List.mem_filter.mp hx with ⟨hmem, hp⟩
  exact mem_dedupList.mpr (List.mem_filter.mpr ⟨mem_dedupList.mp hmem, hp⟩)

/-- **Theorem 7C (`theorem_wext_le_parent_plus_spillCount`)**:
    For ANY `T_parent` and `T_child`:
    1. `W_ext T_child ≤ W_ext T_parent + SpillCount T_parent T_child`;
    2. In particular, non-spilling derivation (`SpillCount = 0`) preserves `W_ext T_child ≤ W_ext T_parent`! -/
theorem theorem_wext_le_parent_plus_spillCount (T_parent T_child : RangeTable) :
    W_ext T_child ≤ W_ext T_parent + SpillCount T_parent T_child ∧
    ((∀ r ∈ T_child, r.extKey ∈ T_parent.map RangeRec.extKey) → W_ext T_child ≤ W_ext T_parent) := by
  let inP : (List Nat × Nat) → Bool := fun k => decide (k ∈ T_parent.map RangeRec.extKey)
  have h1 := nodup_split_mem_length (T_parent.map RangeRec.extKey) inP
    (fun x => by simp [inP]) (dedupList (T_child.map RangeRec.extKey)) (dedupList_nodup _)
  have h2 := nodup_filter_dedup_eq (fun k => !inP k) (T_child.map RangeRec.extKey)
  refine ⟨by unfold W_ext SpillCount; exact Nat.le_trans h1 (Nat.add_le_add_left h2 _), ?_⟩
  intro hsub
  apply nodup_length_le_of_subset _ _ (dedupList_nodup _)
  intro k hk
  rcases List.mem_map.mp (mem_dedupList.mp hk) with ⟨r, hr, rfl⟩
  exact mem_dedupList.mpr (hsub r hr)

/-- **Theorem 7D (`theorem_spill_budget_bounds_wext_and_detPolyRAM`)**:
    Direct Causal Spill-Budget Boss-1 Criterion on Concrete `OpNet` Traces:
    if a RangeTable sequence `Ts` starts with `W_ext ≤ W0` and accumulates at most
    `C_s * (u + 1)^p` genuinely NEW cross-boundary spill keys along the `u`-step `OpNetTrace`,
    then EVERY table satisfies `W_ext T ≤ (W0 + C_s) * (u + 1)^p`, discharging Gate 1a of
    `theorem_unified_boss1_dual_gate_disjunction` ⇒ explicit `DetPolyRAM(n0 + u)`! -/
theorem theorem_spill_budget_bounds_wext_and_detPolyRAM
    {n0 w0 p W0 C_s : Nat}
    (tr : OpNetTrace n0 w0)
    (Ts : List RangeTable) (hwfT : ∀ T ∈ Ts, WFRangeTable tr.d_final T)
    (T_base : RangeTable) (hBase : W_ext T_base ≤ W0)
    (hSpill : ∀ T ∈ Ts, SpillCount T_base T ≤ C_s * (tr.steps.length + 1) ^ p) :
    let u := tr.steps.length
    let M := n0 + u + 1
    (∀ T ∈ Ts, W_ext T ≤ (W0 + C_s) * (u + 1) ^ p) ∧
    (∃ W_max, (∀ T ∈ Ts, W_range T ≤ W_max) ∧
      gate1RangeTableRAMCost n0 u tr.d_final W_max ≤
        (1 + 8 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * 27) * M ^ (2 * p + 6)) := by
  intro u M
  have hwext : ∀ T ∈ Ts, W_ext T ≤ (W0 + C_s) * (u + 1) ^ p := by
    intro T hT
    have h1 := (theorem_wext_le_parent_plus_spillCount T_base T).1
    have h2 := hSpill T hT
    have hpow : 1 ≤ (u + 1) ^ p := Nat.pow_pos (Nat.succ_pos u)
    have hW0 : W0 ≤ W0 * (u + 1) ^ p := Nat.le_mul_of_pos_right W0 hpow
    rw [Nat.add_mul]
    dsimp only [u] at hW0 ⊢
    omega
  exact ⟨hwext, by
    -- Direct Gate 1a application via `theorem_wrange_le_d_plus_2_mul_wext`:
    have hd_le : tr.d_final + 2 ≤ 3 * M := by have := tr.h_d_chain; omega
    have hM1 : 1 ≤ M := by omega
    have huM : u + 1 ≤ M := by omega
    let W_max := (tr.d_final + 2) * ((W0 + C_s) * (u + 1) ^ p)
    refine ⟨W_max, ?_, ?_⟩
    · intro T hT
      exact Nat.le_trans (theorem_wrange_le_d_plus_2_mul_wext (hwfT T hT)).2
        (Nat.mul_le_mul_left (tr.d_final + 2) (hwext T hT))
    · have hW1 : W_max + 1 ≤ 3 * (W0 + C_s + 2) * M ^ (p + 1) := by
        have hup : (u + 1) ^ p ≤ M ^ p := Nat.pow_le_pow_left huM p
        have h1 : W_max ≤ (3 * M) * ((W0 + C_s) * M ^ p) :=
          Nat.mul_le_mul hd_le (Nat.mul_le_mul_left (W0 + C_s) hup)
        have h2 : (3 * M) * ((W0 + C_s) * M ^ p) = 3 * (W0 + C_s) * M ^ (p + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm M (W0 + C_s), ← Nat.mul_assoc,
              Nat.mul_assoc 3 (W0 + C_s), Nat.mul_comm M (M ^ p), ← Nat.mul_assoc]
        have hMp1 : 1 ≤ M ^ (p + 1) := Nat.pow_pos hM1
        have h3 : 3 * (W0 + C_s) * M ^ (p + 1) + 1 ≤ 3 * (W0 + C_s + 2) * M ^ (p + 1) := by
          have : 3 * (W0 + C_s) + 1 ≤ 3 * (W0 + C_s + 2) := by omega
          calc 3 * (W0 + C_s) * M ^ (p + 1) + 1
              ≤ 3 * (W0 + C_s) * M ^ (p + 1) + 1 * M ^ (p + 1) := by omega
            _ = (3 * (W0 + C_s) + 1) * M ^ (p + 1) := by rw [Nat.add_mul]
            _ ≤ 3 * (W0 + C_s + 2) * M ^ (p + 1) := Nat.mul_le_mul_right _ this
        omega
      have hsq : (W_max + 1) * (W_max + 1) ≤
          (9 * ((W0 + C_s + 2) * (W0 + C_s + 2))) * M ^ (2 * p + 2) := by
        have hm := Nat.mul_le_mul hW1 hW1
        have heq : (3 * (W0 + C_s + 2) * M ^ (p + 1)) * (3 * (W0 + C_s + 2) * M ^ (p + 1)) =
            (9 * ((W0 + C_s + 2) * (W0 + C_s + 2))) * M ^ (2 * p + 2) := by
          have hpow : M ^ (p + 1) * M ^ (p + 1) = M ^ (2 * p + 2) := by
            rw [← Nat.pow_add, show p + 1 + (p + 1) = 2 * p + 2 by omega]
          rw [← hpow]
          have ha : ∀ a b c : Nat, (3 * a * b) * (3 * a * c) = (9 * (a * a)) * (b * c) := by
            intro a b c
            calc (3 * a * b) * (3 * a * c)
                = 3 * (a * (b * (3 * (a * c)))) := by simp [Nat.mul_assoc]
              _ = 3 * (a * (3 * (b * (a * c)))) := by rw [Nat.mul_left_comm b 3]
              _ = 3 * (3 * (a * (b * (a * c)))) := by rw [Nat.mul_left_comm a 3]
              _ = (3 * 3) * (a * (a * (b * c))) := by
                    rw [← Nat.mul_assoc 3 3, Nat.mul_left_comm b a c, Nat.mul_assoc]
              _ = (9 * (a * a)) * (b * c) := by simp [Nat.mul_assoc]
          exact ha (W0 + C_s + 2) (M ^ (p + 1)) (M ^ (p + 1))
        omega
      have hu_le : u ≤ M := by omega
      have hM_pow : M * M ^ (2 * p + 2) * M ≤ M ^ (2 * p + 6) := by
        have h1 : M * M ^ (2 * p + 2) * M = M ^ (2 * p + 4) := by
          calc M * M ^ (2 * p + 2) * M = M ^ (2 * p + 2) * M * M := by rw [Nat.mul_comm M (M ^ (2 * p + 2))]
            _ = M ^ (2 * p + 3) * M := by rw [← Nat.pow_succ]
            _ = M ^ (2 * p + 4) := by rw [← Nat.pow_succ]
        rw [h1]; exact Nat.pow_le_pow_right hM1 (by omega)
      have hn_le : n0 ≤ M ^ (2 * p + 6) :=
        Nat.le_trans (by omega : n0 ≤ M) (by
          calc M = M ^ 1 := (Nat.pow_one M).symm
            _ ≤ M ^ (2 * p + 6) := Nat.pow_le_pow_right hM1 (by omega))
      unfold gate1RangeTableRAMCost
      have hterm2 : 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2) ≤
          8 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * 27 * M ^ (2 * p + 6) := by
        have hstep1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu_le) hsq
        have hstep2 := Nat.mul_le_mul hstep1 hd_le
        have hre : 8 * M * (9 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * M ^ (2 * p + 2)) * (3 * M) =
            8 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * 27 * (M * M ^ (2 * p + 2) * M) := by
          generalize (W0 + C_s + 2) * (W0 + C_s + 2) = Q
          generalize M ^ (2 * p + 2) = P
          calc 8 * M * (9 * Q * P) * (3 * M)
              = 8 * (M * (9 * (Q * P))) * (3 * M) := by simp [Nat.mul_assoc]
            _ = 8 * (9 * (M * (Q * P))) * (3 * M) := by rw [Nat.mul_left_comm M 9]
            _ = 8 * (9 * (Q * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm M Q]
            _ = 8 * (Q * (9 * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm 9 Q]
            _ = 8 * Q * (9 * (M * P) * (3 * M)) := by simp [Nat.mul_assoc]
            _ = 8 * Q * (9 * (3 * (M * P * M))) := by
                  rw [Nat.mul_assoc 9 (M * P) (3 * M), Nat.mul_left_comm (M * P) 3 M, Nat.mul_assoc]
            _ = 8 * Q * 27 * (M * P * M) := by
                  rw [← Nat.mul_assoc 9 3, show 9 * 3 = 27 by rfl, ← Nat.mul_assoc (8 * Q) 27]
        rw [hre] at hstep2
        exact Nat.le_trans hstep2 (Nat.mul_le_mul_left _ hM_pow)
      calc n0 + 8 * u * ((W_max + 1) * (W_max + 1)) * (tr.d_final + 2)
          ≤ M ^ (2 * p + 6) + 8 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * 27 * M ^ (2 * p + 6) :=
            Nat.add_le_add hn_le hterm2
        _ = (1 + 8 * ((W0 + C_s + 2) * (W0 + C_s + 2)) * 27) * M ^ (2 * p + 6) := by
            rw [Nat.add_mul 1, Nat.one_mul]⟩

end S8S10.UnifiedBoss1Bridge
